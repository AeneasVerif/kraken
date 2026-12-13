/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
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
# FrameCalc WP Proofs: Remaining `Core/Name.lean` Functions (`ProofsCoreAlgName2.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proofs for:
`lk_name_cmp`, `lk_name_lt`, `lk_string_append`, `lk_name_append_after`,
`lk_name_append_index_after`, and `lk_name_append`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open scoped LeanQbe.T.FC

public section

/-! ## 1. Root-to-Leaf Lexicographical `LkName` Order & `lk_name_cmp` / `lk_name_lt` -/

/-- Single hierarchical component of an `LkName` (ordered `.num < .str`, matching `lk_name_cmp`). -/
inductive LkNameComp where | num (n : Nat) | str (s : List UInt8) deriving DecidableEq, Repr
/-- Root-to-leaf component list of an `LkName`. -/
@[expose] def lkNameToComponents : LkName → List LkNameComp
  | .anonymous => [] | .str pre s => lkNameToComponents pre ++ [.str s]
  | .num pre n => lkNameToComponents pre ++ [.num n]
/-- Non-anonymous ancestor spine of an `LkName`, ordered from root to leaf. -/
@[expose] def lkNameSpine : LkName → List LkName
  | .anonymous => [] | n@(.str pre _) => lkNameSpine pre ++ [n]
  | n@(.num pre _) => lkNameSpine pre ++ [n]
/-- Leaf component of a non-anonymous `LkName`. -/
@[expose] def lkNameLeafComp : LkName → LkNameComp
  | .anonymous => .num 0 | .str _ s => .str s | .num _ k => .num k
/-- Component ordering: `.num < .str`, numeric `compare` on `.num`, UTF-8 `lkBytesCmp` on `.str`. -/
@[expose] def lkNameCompCmp : LkNameComp → LkNameComp → Ordering
  | .num n1, .num n2 => compare n1 n2 | .num _, .str _ => .lt
  | .str _, .num _ => .gt | .str s1, .str s2 => lkBytesCmp s1 s2
/-- Lexicographical ordering on root-to-leaf component lists. -/
@[expose] def lkNameCompListCmp : List LkNameComp → List LkNameComp → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | c1 :: cs1, c2 :: cs2 => match lkNameCompCmp c1 c2 with
    | .eq => lkNameCompListCmp cs1 cs2 | ord => ord
/-- Exact root-to-leaf lexicographical ordering computed by `Core/Name.lean:lk_name_cmp`. -/
@[expose] def lkNameLexCmp (a b : LkName) : Ordering :=
  lkNameCompListCmp (lkNameToComponents a) (lkNameToComponents b)
theorem lkNameSpine_length (n : LkName) : (lkNameSpine n).length = lkNameDepth n := by
  induction n <;> simp [lkNameSpine, lkNameDepth, *]
theorem lkNameToComponents_eq_map_spine (n : LkName) :
    lkNameToComponents n = (lkNameSpine n).map lkNameLeafComp := by
  induction n <;> simp [lkNameToComponents, lkNameSpine, lkNameLeafComp, *]
theorem lkNameToComponents_length (n : LkName) : (lkNameToComponents n).length = lkNameDepth n := by
  rw [lkNameToComponents_eq_map_spine, List.length_map, lkNameSpine_length]
private theorem lkBytesCmp_refl' (xs : List UInt8) : lkBytesCmp xs xs = .eq := by
  induction xs with | nil => rfl | cons x _ ih => simp [lkBytesCmp, ih]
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
          have : ¬ x.toNat < y.toNat := hlt; have : ¬ y.toNat < x.toNat := hgt
          change x.toNat = y.toNat; omega))
        subst hxy; rw [lkBytesCmp_eq_iff xs ys]
        exact ⟨fun h => congrArg (x :: ·) h, (fun h => by injection h)⟩

private theorem lkNameCompCmp_refl : ∀ c, lkNameCompCmp c c = .eq
  | .num _ => by simp [lkNameCompCmp, compare, compareOfLessAndEq]
  | .str s => lkBytesCmp_refl' s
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
theorem lkNameLexCmp_refl (n : LkName) : lkNameLexCmp n n = .eq := by
  unfold lkNameLexCmp
  induction lkNameToComponents n with
  | nil => rfl | cons _ _ ih => simp [lkNameCompListCmp, lkNameCompCmp_refl, ih]
private theorem lkNameCompListCmp_eq_of_prefix_eq :
    ∀ (xs ys : List LkNameComp) (i : Nat), i ≤ xs.length → i ≤ ys.length →
      (∀ k, k < i → ∀ (hk1 : k < xs.length) (hk2 : k < ys.length), xs[k] = ys[k]) →
      lkNameCompListCmp xs ys = lkNameCompListCmp (xs.drop i) (ys.drop i)
  | _, _, 0, _, _, _ => by simp
  | [], _, _ + 1, h1, _, _ => by simp at h1
  | _, [], _ + 1, _, h2, _ => by simp at h2
  | x :: xs, y :: ys, i + 1, h1, h2, hpre => by
    have hxy : x = y := hpre 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    subst hxy; simp only [List.drop_succ_cons, lkNameCompListCmp, lkNameCompCmp_refl]
    exact lkNameCompListCmp_eq_of_prefix_eq xs ys i (Nat.le_of_succ_le_succ h1)
      (Nat.le_of_succ_le_succ h2) fun k hk1 hk2 hk3 =>
      hpre (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2) (Nat.succ_lt_succ hk3)
private theorem lkNameLexCmp_of_prefix_eq {na nb : LkName}
    (hpre : ∀ j, j < min (lkNameDepth na) (lkNameDepth nb) →
      ∀ (hj2 : j < (lkNameToComponents na).length) (hj3 : j < (lkNameToComponents nb).length),
      (lkNameToComponents na)[j] = (lkNameToComponents nb)[j]) :
    lkNameLexCmp na nb = if lkNameDepth na < lkNameDepth nb then .lt
      else if lkNameDepth nb < lkNameDepth na then .gt else .eq := by
  have hLa := lkNameToComponents_length na; have hLb := lkNameToComponents_length nb
  unfold lkNameLexCmp
  rw [lkNameCompListCmp_eq_of_prefix_eq _ _ (min (lkNameDepth na) (lkNameDepth nb))
    (by omega) (by omega) hpre]
  by_cases hlt : lkNameDepth na < lkNameDepth nb
  · rw [ite_eq_left hlt, Nat.min_eq_left (by omega), ← hLa, List.drop_length, hLa,
      List.drop_eq_getElem_cons (by omega)]; rfl
  · rw [ite_eq_right hlt]
    by_cases hgt : lkNameDepth nb < lkNameDepth na
    · rw [ite_eq_left hgt, Nat.min_eq_right (by omega), ← hLb, List.drop_length, hLb,
        List.drop_eq_getElem_cons (by omega)]; rfl
    · rw [ite_eq_right hgt, Nat.min_eq_left (by omega), ← hLa, List.drop_length, hLa,
        show lkNameDepth na = (lkNameToComponents nb).length by omega, List.drop_length]; rfl
private theorem lkNameLexCmp_of_first_diff {na nb : LkName} {k : Nat}
    (hkA : k < lkNameDepth na) (hkB : k < lkNameDepth nb)
    (hpre : ∀ j, j < k → ∀ (hj2 : j < (lkNameToComponents na).length)
      (hj3 : j < (lkNameToComponents nb).length),
      (lkNameToComponents na)[j] = (lkNameToComponents nb)[j])
    {ord : Ordering} (hordNe : ord ≠ .eq)
    (hdiff : lkNameCompCmp
      (lkNameLeafComp ((lkNameSpine na)[k]'(by rw [lkNameSpine_length]; exact hkA)))
      (lkNameLeafComp ((lkNameSpine nb)[k]'(by rw [lkNameSpine_length]; exact hkB))) = ord) :
    lkNameLexCmp na nb = ord := by
  have hLa := lkNameToComponents_length na; have hLb := lkNameToComponents_length nb
  unfold lkNameLexCmp
  rw [lkNameCompListCmp_eq_of_prefix_eq _ _ k (by omega) (by omega) hpre,
    List.drop_eq_getElem_cons (l := lkNameToComponents na) (by omega),
    List.drop_eq_getElem_cons (l := lkNameToComponents nb) (by omega)]
  unfold lkNameCompListCmp
  cases ord with
  | eq => exact absurd rfl hordNe
  | lt | gt => simp [lkNameToComponents_eq_map_spine, hdiff]
private theorem lkNameSpine_take_step {na cn pre : LkName} {i : Nat}
    (hpre : lkNameSpine cn = (lkNameSpine na).take i) (hdepth : lkNameDepth cn = i)
    (hstep : lkNameSpine cn = lkNameSpine pre ++ [cn] ∧ lkNameDepth cn = lkNameDepth pre + 1) :
    0 < i ∧ i - 1 < (lkNameSpine na).length ∧
    (lkNameSpine na)[i - 1]'(by
      have hlen : ((lkNameSpine na).take i).length = i := by rw [← hpre, lkNameSpine_length, hdepth]
      rw [List.length_take] at hlen; omega) = cn ∧
    lkNameSpine pre = (lkNameSpine na).take (i - 1) ∧ lkNameDepth pre = i - 1 := by
  have hlen : ((lkNameSpine na).take i).length = i := by rw [← hpre, lkNameSpine_length, hdepth]
  rw [List.length_take] at hlen
  have hlt : i - 1 < (lkNameSpine na).length := by omega
  have hpreLen : (lkNameSpine pre).length = i - 1 := by rw [lkNameSpine_length]; omega
  have hget : (lkNameSpine na)[i - 1]'hlt = cn := by
    have h1 : ((lkNameSpine na).take i)[i - 1]'(by rw [List.length_take]; omega) =
        (lkNameSpine na)[i - 1]'hlt := List.getElem_take
    rw [← h1]
    have h2 : (lkNameSpine pre ++ [cn])[i - 1]'(by simp [hpreLen]) = cn := by
      rw [List.getElem_append_right (by omega)]; simp [hpreLen]
    have h3 : (lkNameSpine na).take i = lkNameSpine pre ++ [cn] := hpre.symm.trans hstep.1
    conv => lhs; simp only [h3]
    exact h2
  have htk : lkNameSpine pre = (lkNameSpine na).take (i - 1) := by
    rw [← show ((lkNameSpine na).take i).take (i - 1) = (lkNameSpine na).take (i - 1) by
          rw [List.take_take, Nat.min_eq_left (by omega)],
      ← hpre, hstep.1, List.take_append_of_le_length (by omega), ← hpreLen, List.take_length]
  exact ⟨by omega, hlt, hget, htk, by omega⟩
private theorem lkNameSpine_ne_anon : ∀ {n x : LkName}, x ∈ lkNameSpine n → x ≠ .anonymous
  | .anonymous, _, h => by simp [lkNameSpine] at h
  | .str pre _, _, h | .num pre _, _, h => by
    simp only [lkNameSpine, List.mem_append, List.mem_singleton] at h
    rcases h with h1 | rfl
    · exact lkNameSpine_ne_anon h1
    · intro h; cases h

/-- Constructor tag (`0 = anon`, `1 = str`, `2 = num`) of `LkName`. -/
@[expose] def lkNameTag : LkName → BitVec 32
  | .anonymous => 0#32 | .str _ _ => 1#32 | .num _ _ => 2#32

private theorem lkNameMemAt_tag_lift {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') {n : LkName} {p : BitVec 64}
    (hn : lkNameMemAt NatAt mR n p) {Q : Post [i32]} {X : XPost}
    (hQ : Q (lkNameTag n, ()) m') : lkObjTagSpec (p, ()) m' Q X := by
  dsimp only [lkObjTagSpec]
  cases n with
  | anonymous => subst hn; rw [ite_eq_left (by decide)]; exact hQ
  | str pre s =>
    rcases hn with ⟨hns, hdr, pp, vp, R, htag, hm, _, _⟩; rw [ite_eq_right (by simp [hns])]
    exact ⟨hdr, _, sep_eq_lift (by fperm hm : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
      (cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) vp ⋆
       cell64 (p + 24#64) (LkName.str pre s).hash ⋆ R)) mR) hF, by rw [htag]; exact hQ⟩
  | num pre k =>
    rcases hn with ⟨hns, hdr, pp, vp, R, htag, hm, _, _⟩; rw [ite_eq_right (by simp [hns])]
    exact ⟨hdr, _, sep_eq_lift (by fperm hm : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
      (cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) vp ⋆
       cell64 (p + 24#64) (LkName.num pre k).hash ⋆ R)) mR) hF, by rw [htag]; exact hQ⟩
private theorem lkStringMemAt_det' {p : BitVec 64} {sa sb : List UInt8} {m : Mem 64}
    (hsa : lkStringMemAt p sa m) (hsb : lkStringMemAt p sb m) : sa = sb := by
  rcases hsa with ⟨hla, F1, hm1⟩; rcases hsb with ⟨hlb, F2, hm2⟩
  have hsz := Option.some.inj ((loadVal_cell64 (by fperm hm1 : (cell64 (p + 8#64)
    (BitVec.ofNat 64 (sa.length + 1)) ⋆ (bytes (p + 32#64) sa ⋆ F1)) m)).symm.trans (loadVal_cell64
    (by fperm hm2 : (cell64 (p + 8#64) (BitVec.ofNat 64 (sb.length + 1)) ⋆
      (bytes (p + 32#64) sb ⋆ F2)) m)))
  have hlen : sa.length = sb.length := by
    have ht := congrArg BitVec.toNat hsz
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hla, Nat.mod_eq_of_lt hlb] at ht
    omega
  exact List.ext_getElem hlen fun k hk1 hk2 => by
    obtain ⟨_, hc1⟩ := bytes_get_cell hk1 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sa.length + 1)) ⋆ F1) (by fperm hm1)
    obtain ⟨_, hc2⟩ := bytes_get_cell hk2 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sb.length + 1)) ⋆ F2) (by fperm hm2)
    exact UInt8.eq_of_toBitVec_eq (Option.some.inj
      ((loadVal_cell (by decide) hc1).symm.trans (loadVal_cell (by decide) hc2)))
private theorem lkStringMemAt_lift' {F : Mem 64 → Prop} {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m')
    {p : BitVec 64} {bs : List UInt8} (hs : lkStringMemAt p bs mR) : lkStringMemAt p bs m' := by
  rcases hs with ⟨hl, R, hm⟩
  refine ⟨hl, R ⋆ F, ?_⟩
  have hm' := sep_eq_lift (by fperm hm :
    ((cell64 (p + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ bytes (p + 32#64) bs) ⋆ R) mR) hF
  fperm hm'
private theorem lkNameMemAt_ctor0_lift {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') {n : LkName} {p : BitVec 64} (hne : n ≠ .anonymous)
    (hn : lkNameMemAt NatAt mR n p) {Q : Post [i64]} {X : XPost}
    (hQ : ∀ pp pre, lkNameSpine n = lkNameSpine pre ++ [n] → lkNameDepth n = lkNameDepth pre + 1 →
      lkNameMemAt NatAt mR pre pp → Q (pp, ()) m') :
    lkCtorGetSpec (p, (0 : BitVec 32), ()) m' Q X := by
  cases n with
  | anonymous => exact absurd rfl hne
  | str pre _ | num pre _ =>
    rcases hn with ⟨_, _, pp, _, _, _, hm, hpre, _⟩
    exact lkCtorGet0_bin_lift hm hF (hQ pp pre rfl rfl hpre)
private theorem lkNameMemAt_isScalar_false {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    {n : LkName} {p : BitVec 64} (hne : n ≠ .anonymous) (hn : lkNameMemAt NatAt m n p) :
    isTaggedScalar p = false := by
  cases n with | anonymous => exact absurd rfl hne | str _ _ | num _ _ => exact hn.1
private theorem lkNameLexCmp_anon_left {nb : LkName} (hne : nb ≠ .anonymous) :
    lkNameLexCmp .anonymous nb = .lt := by
  unfold lkNameLexCmp; cases nb with
  | anonymous => exact absurd rfl hne
  | str pre _ | num pre _ => simp [lkNameToComponents]; cases lkNameToComponents pre <;> rfl
private theorem lkNameLexCmp_anon_right {na : LkName} (hne : na ≠ .anonymous) :
    lkNameLexCmp na .anonymous = .gt := by
  unfold lkNameLexCmp; cases na with
  | anonymous => exact absurd rfl hne
  | str pre _ | num pre _ => simp [lkNameToComponents]; cases lkNameToComponents pre <;> rfl
private theorem lkNameMemAt_str_cmp_call {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') {pa pb : BitVec 64} {preA preB : LkName}
    {sA sB : List UInt8} (ha : lkNameMemAt NatAt mR (.str preA sA) pa)
    (hb : lkNameMemAt NatAt mR (.str preB sB) pb) :
    ∃ (spa spb : BitVec 64),
      (∀ Q1 X1, Q1 (spa, ()) m' → lkCtorGetSpec (pa, (1 : BitVec 32), ()) m' Q1 X1) ∧
      (∀ Q2 X2, Q2 (spb, ()) m' → lkCtorGetSpec (pb, (1 : BitVec 32), ()) m' Q2 X2) ∧
      (∀ Q3 X3, Q3 (lkOrdToU32 (lkBytesCmp sA sB), ()) m' →
        lkStringCmpSpec (spa, spb, ()) m' Q3 X3) := by
  rcases ha with ⟨_, _, _, spa, _, _, hma, _, hsa⟩; rcases hb with ⟨_, _, _, spb, _, _, hmb, _, hsb⟩
  refine ⟨spa, spb, fun _ _ h => lkCtorGet1_bin_lift hma hF h,
    fun _ _ h => lkCtorGet1_bin_lift hmb hF h, fun _ _ hQ => ?_⟩
  dsimp only [lkStringCmpSpec]
  by_cases hsp : spa = spb
  · rw [ite_eq_left hsp]; rcases lkStringMemAt_det' hsa (hsp ▸ hsb) with rfl
    rwa [lkBytesCmp_refl'] at hQ
  · rw [ite_eq_right hsp]
    exact ⟨sA, sB, lkStringMemAt_lift' hF hsa, lkStringMemAt_lift' hF hsb, hQ⟩
private theorem lkNameMemAt_num_cmp_call {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') (hCompat : LkNatPairCompat NatAt mR)
    {pool pa pb : BitVec 64} {preA preB : LkName} {kA kB : Nat}
    (ha : lkNameMemAt NatAt mR (.num preA kA) pa) (hb : lkNameMemAt NatAt mR (.num preB kB) pb) :
    ∃ (npa npb : BitVec 64),
      (∀ Q1 X1, Q1 (npa, ()) m' → lkCtorGetSpec (pa, (1 : BitVec 32), ()) m' Q1 X1) ∧
      (∀ Q2 X2, Q2 (npb, ()) m' → lkCtorGetSpec (pb, (1 : BitVec 32), ()) m' Q2 X2) ∧
      (∀ Q3 X3, Q3 (lkOrdToU32 (compare kA kB), ()) m' →
        lkNatCmpSpec (pool, npa, npb, ()) m' Q3 X3) := by
  have hCompat' := lkNatPairCompat_lift_m hF hCompat
  rcases ha with ⟨_, _, _, npa, _, _, hma, _, hna⟩; rcases hb with ⟨_, _, _, npb, _, _, hmb, _, hnb⟩
  obtain ⟨Rnat, hnatm⟩ := hCompat'.1 npa npb kA kB hna hnb
  refine ⟨npa, npb, fun _ _ h => lkCtorGet1_bin_lift hma hF h,
    fun _ _ h => lkCtorGet1_bin_lift hmb hF h, fun _ _ hQ => ?_⟩
  dsimp only [lkNatCmpSpec]
  by_cases hnp : npa = npb
  · rw [ite_eq_left hnp]; rcases hCompat.2 npa kA kB hna (hnp ▸ hnb) with rfl
    rwa [show compare kA kA = .eq by simp [compare, compareOfLessAndEq]] at hQ
  · rw [ite_eq_right hnp]; exact ⟨kA, kB, Rnat, hnatm, hQ⟩
private theorem lkNameLexCmp_depth1 {na nb : LkName}
    (ha : lkNameDepth na = 1) (hb : lkNameDepth nb = 1) :
    lkNameLexCmp na nb = lkNameCompCmp (lkNameLeafComp na) (lkNameLeafComp nb) := by
  have h0 : ∀ p, lkNameDepth p = 0 → p = .anonymous := fun p hp => by
    cases p <;> simp [lkNameDepth] at hp; rfl
  cases na <;> cases nb <;> simp [lkNameDepth] at ha hb
  · rename_i _ sa _ sb; rw [h0 _ ha, h0 _ hb]; unfold lkNameLexCmp
    simp [lkNameToComponents, lkNameCompListCmp, lkNameLeafComp, lkNameCompCmp]
    cases lkBytesCmp sa sb <;> rfl
  · rw [h0 _ ha, h0 _ hb]; rfl
  · rw [h0 _ ha, h0 _ hb]; rfl
  · rename_i _ ka _ kb; rw [h0 _ ha, h0 _ hb]; unfold lkNameLexCmp
    simp [lkNameToComponents, lkNameCompListCmp, lkNameLeafComp, lkNameCompCmp]
    cases compare ka kb <;> rfl
private theorem bv64_ult_true {a b : BitVec 64} (h : a.toNat < b.toNat) : a.ult b = true := by
  unfold BitVec.ult; exact decide_eq_true h
private theorem bv64_ult_false {a b : BitVec 64} (h : ¬ a.toNat < b.toNat) : a.ult b = false := by
  unfold BitVec.ult; exact decide_eq_false h
private theorem bv64_ule_true {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : a.ule b = true := by
  unfold BitVec.ule; exact decide_eq_true h
private theorem bv64_ule_false {a b : BitVec 64} (h : ¬ a.toNat ≤ b.toNat) : a.ule b = false := by
  unfold BitVec.ule; exact decide_eq_false h
private theorem lkName_cmp_alloc_prep {rt raw : BitVec 64} {regs1 : List RegionEntry}
    {live0 : AllocMap} {tot ac1 : Nat} {mR m1 : Mem 64}
    (hcapLe : 8 * tot ≤ ac1) (hfit : raw.toNat + ac1 < 2 ^ 64)
    (hm1 : (MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆ region raw ac1 ⋆ Eq mR) m1) :
    ∃ ws0 : List (BitVec 64), ws0.length = tot ∧
      (array64 raw ws0 ⋆ (region (raw + BitVec.ofNat 64 (8 * tot)) (ac1 - 8 * tot) ⋆
        MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆ Eq mR)) m1 := by
  rw [region_split_at (p := raw) (a := 8 * tot) hcapLe (by omega)] at hm1
  obtain ⟨ws0, h1⟩ := sep_ex_l.mp (sep_mono (P' := fun m' => ∃ ws : List (BitVec 64),
    ws.length = tot ∧ array64 raw ws m') (fun _ hx => region_to_array64 tot (by omega) hx)
    (by fperm hm1 : (region raw (8 * tot) ⋆
      (region (raw + BitVec.ofNat 64 (8 * tot)) (ac1 - 8 * tot) ⋆
        MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆ Eq mR)) m1))
  obtain ⟨hl, hm⟩ := sep_pure_l.mp h1; exact ⟨ws0, hl, hm⟩
private theorem lkName_cmp_free_spec {rt raw : BitVec 64} {regs1 : List RegionEntry}
    {live0 : AllocMap} {tot ac1 : Nat} {wsB : List (BitVec 64)} {mR m3 : Mem 64}
    {Q : Post []} {X : XPost} (hraw0 : raw ≠ 0#64) (hlive1 : live0 raw = none)
    (hwsBL : wsB.length = tot) (hcapLe : 8 * tot ≤ ac1) (hfit : raw.toNat + ac1 < 2 ^ 64)
    (hm3 : (array64 raw wsB ⋆ (region (raw + BitVec.ofNat 64 (8 * tot)) (ac1 - 8 * tot) ⋆
      MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆ Eq mR)) m3)
    (hCont : ∀ regs2 m4, SameRegionsGeom regs1 regs2 →
      (MultiHeapInv rt regs2 live0 ⋆ Eq mR) m4 → Q () m4) :
    c0MheapFreeSpec (rt, raw, ()) m3 Q X := by
  have h1 := sep_mono (P' := region raw (8 * tot))
    (fun _ hx => by rw [← hwsBL]; exact array64_to_region (by omega) hx) hm3
  have h2 : ((region raw (8 * tot) ⋆ region (raw + BitVec.ofNat 64 (8 * tot)) (ac1 - 8 * tot)) ⋆
      (MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆ Eq mR)) m3 := by fperm h1
  rw [← region_split_at (p := raw) (a := 8 * tot) hcapLe (by omega)] at h2
  have herase : (AllocMap.insert live0 raw ac1).erase raw = live0 := by
    funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = raw <;> simp [hq, hlive1]
  dsimp only [c0MheapFreeSpec]; refine ⟨regs1, AllocMap.insert live0 raw ac1, Eq mR, ?_⟩
  rw [ite_eq_right hraw0]
  refine ⟨ac1, by simp [AllocMap.insert], by fperm h2, fun regs2 m4 hg hm4 => ?_⟩
  rw [herase] at hm4; exact hCont regs2 m4 hg hm4
private theorem lkName_cmp_step_inv {na0 nb0 : LkName} {k : Nat}
    (hkA : k < lkNameDepth na0) (hkB : k < lkNameDepth nb0)
    (hpre : ∀ j, j < k → ∀ (hj2 : j < (lkNameToComponents na0).length)
      (hj3 : j < (lkNameToComponents nb0).length),
      (lkNameToComponents na0)[j] = (lkNameToComponents nb0)[j]) :
    let snA := (lkNameSpine na0)[k]'(by rw [lkNameSpine_length]; exact hkA)
    let snB := (lkNameSpine nb0)[k]'(by rw [lkNameSpine_length]; exact hkB)
    let r := lkOrdToU32 (lkNameCompCmp (lkNameLeafComp snA) (lkNameLeafComp snB))
    (r ≠ 1#32 ∧ r = lkOrdToU32 (lkNameLexCmp na0 nb0)) ∨
    (r = 1#32 ∧ ∀ j, j < k + 1 → ∀ (hj2 : j < (lkNameToComponents na0).length)
      (hj3 : j < (lkNameToComponents nb0).length),
      (lkNameToComponents na0)[j] = (lkNameToComponents nb0)[j]) := by
  dsimp only
  cases hord : lkNameCompCmp
      (lkNameLeafComp ((lkNameSpine na0)[k]'(by rw [lkNameSpine_length]; exact hkA)))
      (lkNameLeafComp ((lkNameSpine nb0)[k]'(by rw [lkNameSpine_length]; exact hkB))) with
  | eq =>
    right; have hceq := (lkNameCompCmp_eq_iff _ _).mp hord
    refine ⟨rfl, fun j hjk hj2 hj3 => ?_⟩
    by_cases hje : j = k
    · subst hje; simp only [lkNameToComponents_eq_map_spine, List.getElem_map]; exact hceq
    · exact hpre j (by omega) hj2 hj3
  | lt | gt =>
    left; exact ⟨by decide, by rw [lkNameLexCmp_of_first_diff hkA hkB hpre (by decide) hord]⟩
private theorem lkName_fill_inv_upd {NatAt : BitVec 64 → Nat → Prop} {mR : Mem 64}
    {na0 cna : LkName} {cura : BitVec 64} {ws : List (BitVec 64)} {off i tot : Nat}
    (hwsL : ws.length = tot) (hhi : off + lkNameDepth na0 ≤ tot) (hipos : 0 < i)
    (hiLe : i ≤ lkNameDepth na0)
    (hget : (lkNameSpine na0)[i - 1]'(by rw [lkNameSpine_length]; omega) = cna)
    (hcur : lkNameMemAt NatAt mR cna cura)
    (hfa : ∀ j, i ≤ j → ∀ (hj : j < lkNameDepth na0), lkNameMemAt NatAt mR
      ((lkNameSpine na0)[j]'(by rw [lkNameSpine_length]; exact hj)) (ws.getD (off + j) 0#64)) :
    ∀ j, i - 1 ≤ j → ∀ (hj : j < lkNameDepth na0), lkNameMemAt NatAt mR
      ((lkNameSpine na0)[j]'(by rw [lkNameSpine_length]; exact hj))
      ((ws.set (off + (i - 1)) cura).getD (off + j) 0#64) := by
  intro j hji hj; have hlen : (ws.set (off + (i - 1)) cura).length = tot := by simp [hwsL]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  by_cases hjEq : j = i - 1
  · subst hjEq; simp only [List.getElem_set_self]; rw [hget]; exact hcur
  · rw [List.getElem_set_ne (by omega)]; have h := hfa j (by omega) hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
private theorem lkName_fill_preserve_prefix {NatAt : BitVec 64 → Nat → Prop} {mR : Mem 64}
    {na0 : LkName} {v : BitVec 64} {ws : List (BitVec 64)} {idx tot : Nat}
    (hwsL : ws.length = tot) (hidx : lkNameDepth na0 ≤ idx) (hidxLt : idx < tot)
    (hfa : ∀ j (hj : j < lkNameDepth na0), lkNameMemAt NatAt mR
      ((lkNameSpine na0)[j]'(by rw [lkNameSpine_length]; exact hj)) (ws.getD j 0#64)) :
    ∀ j (hj : j < lkNameDepth na0), lkNameMemAt NatAt mR
      ((lkNameSpine na0)[j]'(by rw [lkNameSpine_length]; exact hj))
      ((ws.set idx v).getD j 0#64) := by
  intro j hj; have hlen : (ws.set idx v).length = tot := by simp [hwsL]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getElem_set_ne (by omega)]
  have h := hfa j hj
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
private theorem getElem_eq_getD_of_eq {ws : List (BitVec 64)} {i j : Nat}
    (hij : i = j) (hi : i < ws.length) : ws[i]'hi = ws.getD j 0#64 := by
  subst hij; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
private abbrev mkOp2 {a b c : Ty} (code : OpCode [a, b] [c]) (x : Arg Val a) (y : Arg Val b) :
    Op Val [c] := { sig := [a, b], code := code, args := (x, y, ()) }
private abbrev mkCmp (op : CmpOp) (t : Ty) (x y : Arg Val t) (hm : Ty.bool = t.mask := by rfl) :
    Op Val [Ty.bool] := mkOp2 (OpCode.cmp op t Ty.bool hm) x y

private theorem lk_name_cmp_cmp_loop (Γ : Env)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hStrCmp : Γ.Has "lk_string_cmp" lkStringCmpSpec)
    (hNatCmp : Γ.Has "lk_nat_cmp" lkNatCmpSpec)
    {NatAt : BitVec 64 → Nat → Prop} {rt pool raw : BitVec 64} {na0 nb0 : LkName}
    {regs0 regs1 : List RegionEntry} {live0 : AllocMap} {ac1 : Nat} {wsB : List (BitVec 64)}
    {mR m3 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hgeom1 : SameRegionsGeom regs0 regs1) (hraw0 : raw ≠ 0#64) (hlive1 : live0 raw = none)
    (htotLe : lkNameDepth na0 + lkNameDepth nb0 ≤ 0x0FFFFFFF)
    (hcapLe : 8 * (lkNameDepth na0 + lkNameDepth nb0) ≤ ac1) (hfit1 : raw.toNat + ac1 < 2 ^ 64)
    (hwsBL : wsB.length = lkNameDepth na0 + lkNameDepth nb0)
    (hCompat : LkNatPairCompat NatAt mR) (hDet : LkNameMemDet NatAt mR)
    (hfaB : ∀ j (hj : j < lkNameDepth na0), lkNameMemAt NatAt mR
      ((lkNameSpine na0)[j]'(by rw [lkNameSpine_length]; exact hj)) (wsB.getD j 0#64))
    (hfbB : ∀ j (hj : j < lkNameDepth nb0), lkNameMemAt NatAt mR
      ((lkNameSpine nb0)[j]'(by rw [lkNameSpine_length]; exact hj))
      (wsB.getD (lkNameDepth na0 + j) 0#64))
    (hm3 : (array64 raw wsB ⋆
      (region (raw + BitVec.ofNat 64 (8 * (lkNameDepth na0 + lkNameDepth nb0)))
        (ac1 - 8 * (lkNameDepth na0 + lkNameDepth nb0)) ⋆
       MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆ Eq mR)) m3)
    (hQ0 : ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom regs0 regs' → (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' →
      (res = lkOrdToU32 (lkNameLexCmp na0 nb0) ∨ res = 3#32) → Q (res, ()) m') :
    let la := lkNameDepth na0; let lb := lkNameDepth nb0; let n := min la lb
    let laB := BitVec.ofNat 64 la; let lbB := BitVec.ofNat 64 lb
    wp Γ Q X (Expr.group (sig := [[i32, i64]]) (fun Js => Blocks.cons (fun (resV, kV, ()) =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var raw, ())
          fun _ => Expr.let_ (mkCmp CmpOp.ne i32 (Arg.var resV) (Arg.imm 1)) fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.var resV, ()))
              (Expr.let_ (mkCmp CmpOp.ult i64 (Arg.var laB) (Arg.var lbB)) fun p =>
                Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
                  (Expr.let_ (mkCmp CmpOp.ugt i64 (Arg.var laB) (Arg.var lbB)) fun p =>
                    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 2, ()))
                      (Expr.ret (Arg.imm 1, ()))))) Blocks.nil) fun Js_1 =>
      Expr.let_ (mkCmp CmpOp.ult i64 (Arg.var kV) (Arg.var (BitVec.ofNat 64 n))) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.let_ (mkCmp CmpOp.eq i32 (Arg.var resV) (Arg.imm 1)) fun p =>
          Expr.jnz (Arg.var p.fst) (
            Expr.let_ (mkOp2 (OpCode.mul i64) (Arg.var kV) (Arg.imm 8)) fun p =>
            Expr.let_ (mkOp2 (OpCode.add i64) (Arg.var raw) (Arg.var p.fst)) fun p =>
            Expr.load i64 (Arg.var p.fst) fun ld =>
            Expr.let_ (mkOp2 (OpCode.add i64) (Arg.var laB) (Arg.var kV)) fun p =>
            Expr.let_ (mkOp2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 8)) fun p =>
            Expr.let_ (mkOp2 (OpCode.add i64) (Arg.var raw) (Arg.var p.fst)) fun p =>
            Expr.load i64 (Arg.var p.fst) fun ld_1 =>
            Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun (rV, ()) =>
              Expr.let_ (mkOp2 (OpCode.add i64) (Arg.var kV) (Arg.imm 1)) fun p_2 =>
                Expr.jump Js.fst (Arg.var rV, Arg.var p_2.fst, ())) Blocks.nil) fun Js =>
            Expr.let_ (mkCmp CmpOp.ne i64 (Arg.var ld) (Arg.var ld_1)) fun p =>
            Expr.jnz (Arg.var p.fst) (
              Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var ld, ()) fun (taV, ()) =>
              Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var ld_1, ()) fun (tbV, ()) =>
              Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun (rV, ()) =>
                Expr.jump Js.fst (Arg.var rV, ())) Blocks.nil) fun Js =>
              Expr.let_ (mkCmp CmpOp.ne i32 (Arg.var taV) (Arg.var tbV)) fun p_3 =>
              Expr.jnz (Arg.var p_3.fst)
                (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun (rV, ()) =>
                  Expr.jump Js.fst (Arg.var rV, ())) Blocks.nil) fun Js =>
                  Expr.let_ (mkCmp CmpOp.eq i32 (Arg.var taV) (Arg.imm 2)) fun p =>
                    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 0, ()))
                      (Expr.jump Js.fst (Arg.imm 2, ())))
                (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun (rV, ()) =>
                  Expr.jump Js.fst (Arg.var rV, ())) Blocks.nil) fun Js =>
                  Expr.let_ (mkCmp CmpOp.eq i32 (Arg.var taV) (Arg.imm 1)) fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                      (Arg.var ld, Arg.imm 1, ()) fun (sA, ()) =>
                      Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                        (Arg.var ld_1, Arg.imm 1, ()) fun (sB, ()) =>
                        Expr.call (as := [i64, i64]) (bs := [i32]) "lk_string_cmp"
                          (Arg.var sA, Arg.var sB, ()) fun (rV, ()) =>
                          Expr.jump Js.fst (Arg.var rV, ()))
                    (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                      (Arg.var ld, Arg.imm 1, ()) fun (kA, ()) =>
                      Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                        (Arg.var ld_1, Arg.imm 1, ()) fun (kB, ()) =>
                        Expr.call (as := [i64, i64, i64]) (bs := [i32]) "lk_nat_cmp"
                          (Arg.var pool, Arg.var kA, Arg.var kB, ()) fun (rV, ()) =>
                          Expr.jump Js.fst (Arg.var rV, ())))
            ) (Expr.jump Js.fst (Arg.var resV, ()))
          ) (Expr.jump Js_1.fst ())) (Expr.jump Js_1.fst ())) Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.imm 1, Arg.imm 0, ())) m3 := by
  dsimp only
  let la := lkNameDepth na0; let lb := lkNameDepth nb0; let n := min la lb
  have hlaTn := bv64_ofNat_toNat_of_lt (k := la) (by omega)
  have hlbTn := bv64_ofNat_toNat_of_lt (k := lb) (by omega)
  have hnTn := bv64_ofNat_toNat_of_lt (k := n) (by omega)
  refine wp_while_record (ts := [i32, i64]) (α := BitVec 32 × BitVec 64)
    (fun s => (s.1, s.2, ())) (fun s => n - s.2.toNat)
    (fun s => s.2.toNat ≤ n ∧ ((s.1 ≠ 1#32 ∧ s.1 = lkOrdToU32 (lkNameLexCmp na0 nb0)) ∨
      (s.1 = 1#32 ∧ ∀ j, j < s.2.toNat → ∀ (hj2 : j < (lkNameToComponents na0).length)
        (hj3 : j < (lkNameToComponents nb0).length),
        (lkNameToComponents na0)[j] = (lkNameToComponents nb0)[j]))) (fun _ => Eq m3) emp
    (fun _ hLc => hLc (1#32, 0#64) m3 ⟨Nat.zero_le _, Or.inr ⟨rfl, fun _ h => by simp at h⟩⟩
      (by rw [sep_emp]))
    fun _ ⟨res, k⟩ m4 ⟨hkLe, hinv⟩ hm4 ihC => ?_
  rw [sep_emp] at hm4; subst hm4; dsimp only [Blocks.get] at hkLe hinv ⊢
  refine wp_join_state0 (α := Unit) (fun _ m' => m3 = m' ∧ (res ≠ 1#32 ∨ k.toNat = n)) ?_ ?_
  · rintro _ _ _ ⟨rfl, hexit⟩; clear ihC; dsimp only [Blocks.get]
    apply wp_call_of_spec; apply hFree
    refine lkName_cmp_free_spec hraw0 hlive1 hwsBL hcapLe hfit1 hm3 fun regs2 m4 hgeom2 hm4 => ?_
    have hgeom02 := SameRegionsGeom.trans hgeom1 hgeom2
    rcases hinv with ⟨hrne, hreq⟩ | ⟨rfl, hpreEq⟩
    · have hQ4 := hQ0 res regs2 m4 hgeom02 hm4 (Or.inl hreq); sym => fsteps; tactic => exact hQ4
    · have hkn : k.toNat = n := hexit.resolve_left (by decide)
      have hlex := lkNameLexCmp_of_prefix_eq (fun j hj => hpreEq j (by omega))
      by_cases hlt : la < lb
      · have hult := bv64_ult_true (a := BitVec.ofNat 64 la) (b := BitVec.ofNat 64 lb) (by omega)
        have hQ4 := hQ0 0#32 regs2 m4 hgeom02 hm4 (Or.inl (by rw [hlex, ite_eq_left hlt]; rfl))
        sym => fsteps; tactic => exact hQ4
      · have hult := bv64_ult_false (a := BitVec.ofNat 64 la) (b := BitVec.ofNat 64 lb) (by omega)
        by_cases hgt : lb < la
        · have hugt := bv64_ult_true (a := BitVec.ofNat 64 lb) (b := BitVec.ofNat 64 la) (by omega)
          have hQ4 := hQ0 2#32 regs2 m4 hgeom02 hm4
            (Or.inl (by rw [hlex, ite_eq_right hlt, ite_eq_left hgt]; rfl))
          sym => fsteps; tactic => exact hQ4
        · have hugt := bv64_ult_false (a := BitVec.ofNat 64 lb) (b := BitVec.ofNat 64 la) (by omega)
          have hQ4 := hQ0 1#32 regs2 m4 hgeom02 hm4
            (Or.inl (by rw [hlex, ite_eq_right hlt, ite_eq_right hgt]; rfl))
          sym => fsteps; tactic => exact hQ4
  · intro _ hJx
    by_cases hklt : k.toNat < n
    · have hultK := bv64_ult_true (a := k) (b := BitVec.ofNat 64 n) (by omega)
      rcases hinv with ⟨hrne, _⟩ | ⟨rfl, hpreEq⟩
      · have hJx' := hJx () m3 ⟨rfl, Or.inl hrne⟩; clear ihC; sym => fsteps; tactic => exact hJx'
      · have hkA : k.toNat < la := by dsimp [n] at hklt; omega
        have hkB : k.toNat < lb := by dsimp [n] at hklt; omega
        have hmulKa : (k * 8#64).toNat / 8 = k.toNat := bv64_mul8_div8 (by omega)
        have hmulKb : ((BitVec.ofNat 64 la + k) * 8#64).toNat / 8 = la + k.toNat := by
          rw [bv64_add_mul8_div8 (by rw [hlaTn]; omega), hlaTn]
        have hk1 : (k + 1#64).toNat = k.toNat + 1 := bv64_add1_toNat (by omega)
        let snA := (lkNameSpine na0)[k.toNat]'(by rw [lkNameSpine_length]; exact hkA)
        let snB := (lkNameSpine nb0)[k.toNat]'(by rw [lkNameSpine_length]; exact hkB)
        have hsnA_ne : snA ≠ .anonymous := lkNameSpine_ne_anon (List.getElem_mem _)
        have hsnB_ne : snB ≠ .anonymous := lkNameSpine_ne_anon (List.getElem_mem _)
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v) (fun v m' => m3 = m' ∧
            v = lkOrdToU32 (lkNameCompCmp (lkNameLeafComp snA) (lkNameLeafComp snB))) ?_ ?_
          · rintro _ _ _ ⟨rfl, rfl⟩
            have hih := ihC (_, k + 1#64) m3 (by dsimp only; rw [hk1]; omega)
              ⟨by rw [hk1]; omega, by rw [hk1]; exact lkName_cmp_step_inv hkA hkB hpreEq⟩
              (by rw [sep_emp])
            clear ihC; sym => fsteps
          · intro Js hJs; clear ihC
            have hha : lkNameMemAt NatAt mR snA
                (wsB[(k * 8#64).toNat / 8]'(by rw [hmulKa]; omega)) :=
              (getElem_eq_getD_of_eq (ws := wsB) hmulKa (by rw [hmulKa]; omega)).symm ▸
                hfaB k.toNat hkA
            have hhb : lkNameMemAt NatAt mR snB
                (wsB[((BitVec.ofNat 64 la + k) * 8#64).toNat / 8]'(by rw [hmulKb]; omega)) :=
              (getElem_eq_getD_of_eq (ws := wsB) hmulKb (by rw [hmulKb]; omega)).symm ▸
                hfbB k.toNat hkB
            by_cases hpEq : wsB[(k * 8#64).toNat / 8]'(by rw [hmulKa]; omega) =
                wsB[((BitVec.ofNat 64 la + k) * 8#64).toNat / 8]'(by rw [hmulKb]; omega)
            · have hJs1 : Js (1#32, ()) m3 := hJs 1#32 m3
                ⟨rfl, by rw [hDet snA snB _ hha (hpEq ▸ hhb), lkNameCompCmp_refl]; rfl⟩
              sym => fsteps; tactic => exact hJs1
            · have hm3_R : ((array64 raw wsB ⋆
                  region (raw + BitVec.ofNat 64 (8 * (lkNameDepth na0 + lkNameDepth nb0)))
                    (ac1 - 8 * (lkNameDepth na0 + lkNameDepth nb0)) ⋆
                  MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1)) ⋆ Eq mR) m3 := by
                fperm hm3
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                refine lkNameMemAt_tag_lift hm3_R hha ?_
                apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                refine lkNameMemAt_tag_lift hm3_R hhb ?_
                cases hA : snA with
                | anonymous => exact absurd hA hsnA_ne
                | str _ sA =>
                  dsimp only [lkNameTag]
                  cases hB : snB with
                  | anonymous => exact absurd hB hsnB_ne
                  | num _ _ =>
                    dsimp only [lkNameTag]; have hJs' := hJs 2#32 m3 ⟨rfl, by rw [hA, hB]; rfl⟩
                    sym => fsteps; tactic => exact hJs'
                  | str _ sB =>
                    dsimp only [lkNameTag]
                    have hJs' := hJs (lkOrdToU32 (lkBytesCmp sA sB)) m3 ⟨rfl, by rw [hA, hB]; rfl⟩
                    obtain ⟨_, _, hg1, hg2, hsc⟩ :=
                      lkNameMemAt_str_cmp_call hm3_R (hA ▸ hha) (hB ▸ hhb)
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hGet; refine hg1 _ _ ?_
                      apply wp_call_of_spec; apply hGet; refine hg2 _ _ ?_
                      apply wp_call_of_spec; apply hStrCmp; refine hsc _ _ ?_
                      sym => fsteps; tactic => exact hJs'
                | num _ kA =>
                  dsimp only [lkNameTag]
                  cases hB : snB with
                  | anonymous => exact absurd hB hsnB_ne
                  | str _ _ =>
                    dsimp only [lkNameTag]; have hJs' := hJs 0#32 m3 ⟨rfl, by rw [hA, hB]; rfl⟩
                    sym => fsteps; tactic => exact hJs'
                  | num _ kB =>
                    dsimp only [lkNameTag]
                    have hJs' := hJs (lkOrdToU32 (compare kA kB)) m3 ⟨rfl, by rw [hA, hB]; rfl⟩
                    obtain ⟨_, _, hg1, hg2, hnc⟩ :=
                      lkNameMemAt_num_cmp_call (pool := pool) hm3_R hCompat (hA ▸ hha) (hB ▸ hhb)
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hGet; refine hg1 _ _ ?_
                      apply wp_call_of_spec; apply hGet; refine hg2 _ _ ?_
                      apply wp_call_of_spec; apply hNatCmp; refine hnc _ _ ?_
                      sym => fsteps; tactic => exact hJs'
    · have hultK := bv64_ult_false (a := k) (b := BitVec.ofNat 64 n) (by omega)
      have hJx' := hJx () m3 ⟨rfl, Or.inr (by omega)⟩
      clear ihC; sym => fsteps; tactic => exact hJx'

@[expose] def lkNameCmpSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (na nb : LkName) (regs : List RegionEntry) (live : AllocMap)
      (mR : Mem 64), (MultiHeapInv rt regs live ⋆ Eq mR) m ∧ LkNatPairCompat NatAt mR ∧
      LkNameMemDet NatAt mR ∧ lkNameMemAt NatAt mR na a ∧ lkNameMemAt NatAt mR nb b ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64), SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = lkOrdToU32 (lkNameLexCmp na nb) ∨ res = 3#32) → Q (res, ()) m'

theorem lk_name_cmp_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hStrCmp : Γ.Has "lk_string_cmp" lkStringCmpSpec)
    (hNatCmp : Γ.Has "lk_nat_cmp" lkNatCmpSpec) :
    ∀ xs m Q X, lkNameCmpSpec xs m Q X → Func.wp Γ lk_name_cmp.body xs m Q X := by
  dsimp [lk_name_cmp]
  rintro ⟨rt, pool, a0, b0, ⟨⟩⟩ m0 Q X
    ⟨NatAt, na0, nb0, regs0, live0, mR, hm0, hCompat, hDet, ha0, hb0, hQ0⟩
  unfold Func.wp lk_name_cmp_body
  have hQ0_same : ∀ res, (res = lkOrdToU32 (lkNameLexCmp na0 nb0) ∨ res = 3#32) →
      Q (res, ()) m0 := fun res hres => hQ0 res regs0 m0 (SameRegionsGeom.refl regs0) hm0 hres
  by_cases hab0 : a0 = b0
  · rcases hDet na0 nb0 a0 ha0 (hab0 ▸ hb0) with rfl; subst hab0
    have hQ := hQ0_same 1#32 (Or.inl (by rw [lkNameLexCmp_refl]; rfl))
    sym => fsteps; tactic => exact hQ
  · by_cases hnaA : na0 = .anonymous
    · subst hnaA; subst ha0
      have hnbNe : nb0 ≠ .anonymous := fun h => by subst h; subst hb0; exact hab0 rfl
      have handb := (isTaggedScalar_false_iff_and1_eq b0).mp (lkNameMemAt_isScalar_false hnbNe hb0)
      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
      have hQ := hQ0_same 0#32 (Or.inl (by rw [lkNameLexCmp_anon_left hnbNe]; rfl))
      sym => fsteps; tactic => exact hQ
    · by_cases hnbA : nb0 = .anonymous
      · subst hnbA; subst hb0
        have handa := (isTaggedScalar_false_iff_and1_eq a0).mp (lkNameMemAt_isScalar_false hnaA ha0)
        have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
        have hQ := hQ0_same 2#32 (Or.inl (by rw [lkNameLexCmp_anon_right hnaA]; rfl))
        sym => fsteps; tactic => exact hQ
      · have handa := (isTaggedScalar_false_iff_and1_eq a0).mp (lkNameMemAt_isScalar_false hnaA ha0)
        have handb := (isTaggedScalar_false_iff_and1_eq b0).mp (lkNameMemAt_isScalar_false hnbA hb0)
        let la := lkNameDepth na0; let lb := lkNameDepth nb0
        have hlaPos : 0 < la := by cases na0 <;> simp [la, lkNameDepth] at hnaA ⊢
        have hlbPos : 0 < lb := by cases nb0 <;> simp [lb, lkNameDepth] at hnbA ⊢
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
            (fun v m' => v = 0#32 ∧ m0 = m') ?_
            (fun _ hJ1 => by have h := hJ1 0#32 m0 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact h)
          rintro _J1 _ _ ⟨rfl, rfl⟩
          refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
            (fun v m' => v = 0#32 ∧ m0 = m') ?_
            (fun _ hJ2 => by have h := hJ2 0#32 m0 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact h)
          rintro _J2 _ _ ⟨rfl, rfl⟩
          refine wp_join_state0 (α := Unit) (fun _ m' => m0 = m') ?_
            (fun _ hJ3 => by have h := hJ3 () m0 rfl; sym => fsteps; tactic => exact h)
          rintro _J3 _ _ rfl
          apply FC.Head.head_wp_cmp_ne rfl rfl; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          apply FC.Head.head_wp_cmp_ne rfl rfl
          exact ⟨fun h => absurd h (by decide), fun _ => by
            refine wp_join_state0 (α := Unit) (fun _ m' => m0 = m') ?_ ?_
            · rintro _Jg _ _ rfl; dsimp only [Blocks.get]
              refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkName)
                (fun s => (s.1, s.2.1, ())) (fun s => lkNameDepth s.2.2)
                (fun s => s.1.toNat + lkNameDepth s.2.2 = la ∧ s.1.toNat ≤ 0x0FFFFFFF ∧
                  lkNameMemAt NatAt mR s.2.2 s.2.1) (fun _ => Eq m0) emp
                (fun _ hL1 => hL1 (0#64, a0, na0) m0 ⟨by simp [la], by simp, ha0⟩ (by rw [sep_emp]))
                fun _ ⟨laC, curA, cnA⟩ m1 ⟨hsumA, hlaLe, hcurA⟩ hm1 ih1 => ?_
              rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hsumA hlaLe hcurA ⊢
              by_cases hcnA : cnA = .anonymous
              · subst hcnA; subst hcurA
                have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
                have hlaDep : la ≤ 0x0FFFFFFF := by simp [lkNameDepth] at hsumA; omega
                rcases (BitVec.eq_of_toNat_eq (by
                  simp [lkNameDepth] at hsumA; rw [bv64_ofNat_toNat_of_lt (by omega), hsumA]) :
                  laC = BitVec.ofNat 64 la) with rfl
                clear ih1; sym => fsteps_nogrp; ftactic =>
                  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkName)
                    (fun s => (s.1, s.2.1, ())) (fun s => lkNameDepth s.2.2)
                    (fun s => s.2.1.toNat + lkNameDepth s.2.2 = lb ∧ s.2.1.toNat ≤ 0x0FFFFFFF ∧
                      lkNameMemAt NatAt mR s.2.2 s.1) (fun _ => Eq m0) emp
                    (fun _ hL2 => hL2 (b0, 0#64, nb0) m0 ⟨by simp [lb], by simp, hb0⟩
                      (by rw [sep_emp]))
                    fun _ ⟨curB, lbC, cnB⟩ m2 ⟨hsumB, hlbLe, hcurB⟩ hm2 ih2 => ?_
                  rw [sep_emp] at hm2; subst hm2; dsimp only [Blocks.get] at hsumB hlbLe hcurB ⊢
                  by_cases hcnB : cnB = .anonymous
                  · subst hcnB; subst hcurB
                    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
                    have hlbDep : lb ≤ 0x0FFFFFFF := by simp [lkNameDepth] at hsumB; omega
                    rcases (BitVec.eq_of_toNat_eq (by
                      simp [lkNameDepth] at hsumB; rw [bv64_ofNat_toNat_of_lt (by omega), hsumB]) :
                      lbC = BitVec.ofNat 64 lb) with rfl
                    clear ih2
                    have hlaTn := bv64_ofNat_toNat_of_lt (k := la) (by omega)
                    have hlbTn := bv64_ofNat_toNat_of_lt (k := lb) (by omega)
                    let tot := la + lb
                    have htotTn : (BitVec.ofNat 64 la + BitVec.ofNat 64 lb).toNat = tot := by
                      rw [bv64_add_toNat (by rw [hlaTn, hlbTn]; omega), hlaTn, hlbTn]
                    by_cases htotBig : 0x0FFFFFFF < tot
                    · have hugt := bv64_ult_true (a := 0x0FFFFFFF#64)
                        (b := BitVec.ofNat 64 la + BitVec.ofNat 64 lb)
                        (by rw [htotTn]; change 0x0FFFFFFF < tot; exact htotBig)
                      have hQ := hQ0_same 3#32 (Or.inr rfl); sym => fsteps; tactic => exact hQ
                    · have hugt := bv64_ult_false (a := 0x0FFFFFFF#64)
                        (b := BitVec.ofNat 64 la + BitVec.ofNat 64 lb)
                        (by rw [htotTn]; change ¬ 0x0FFFFFFF < tot; exact htotBig)
                      have hshl : ((BitVec.ofNat 64 la + BitVec.ofNat 64 lb) <<<
                          (3 : BitVec 64)).toNat = 8 * tot := by
                        rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                          show (3 : BitVec 64).toNat = 3 from rfl, htotTn, Nat.shiftLeft_eq,
                          Nat.mul_comm _ 8, Nat.mod_eq_of_lt (by omega)]
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hMalloc
                        dsimp only [vals, Arg.val, c0MheapMallocSpec]
                        refine ⟨regs0, live0, Eq mR, hm0, ?_⟩
                        rintro raw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, ac1, hgeom1, hraw0, _, hac1,
                          _, _, _, hfit1, hlive1, hm1⟩)
                        · have hQ := hQ0 3#32 regs0 m1 (SameRegionsGeom.refl regs0) hm1 (Or.inr rfl)
                          sym => fsteps; tactic => exact hQ
                        · have hcapLe : 8 * tot ≤ ac1 := by
                            change ((BitVec.ofNat 64 la + BitVec.ofNat 64 lb) <<<
                              (3 : BitVec 64)).toNat ≤ ac1 at hac1; rwa [hshl] at hac1
                          obtain ⟨ws0, hws0L, hm1_arr⟩ := lkName_cmp_alloc_prep hcapLe hfit1 hm1
                          let Fbuf : Mem 64 → Prop :=
                            region (raw + BitVec.ofNat 64 (8 * tot)) (ac1 - 8 * tot) ⋆
                            MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆ Eq mR
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_while_record (ts := [i64, i64])
                              (α := BitVec 64 × BitVec 64 × LkName × List (BitVec 64))
                              (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
                              (fun s => let (cur, i, cn, ws) := s
                                i.toNat ≤ la ∧ ws.length = tot ∧ lkNameDepth cn = i.toNat ∧
                                lkNameSpine cn = (lkNameSpine na0).take i.toNat ∧
                                lkNameMemAt NatAt mR cn cur ∧
                                ∀ j, i.toNat ≤ j → ∀ (hj : j < la), lkNameMemAt NatAt mR
                                  ((lkNameSpine na0)[j]'(by rw [lkNameSpine_length]; exact hj))
                                  (ws.getD j 0#64)) (fun s => array64 raw s.2.2.2) Fbuf
                              (fun _ hLa => hLa (a0, BitVec.ofNat 64 la, na0, ws0) m1
                                ⟨by rw [hlaTn]; exact Nat.le_refl _, hws0L, by rw [hlaTn],
                                  by rw [hlaTn]; dsimp [la]; rw [← lkNameSpine_length na0,
                                    List.take_length],
                                  ha0, fun j hji hj => by rw [hlaTn] at hji; omega⟩ hm1_arr)
                              fun _ ⟨cura, ia, cna, ws⟩ m2
                                ⟨hiaLe, hwsL, hdepA, htkA, hcurA, hfa⟩ hm2 ihA => ?_
                            dsimp only [Blocks.get] at *
                            by_cases hiapos : 0 < ia.toNat
                            · have hultA := bv64_ult_true (a := 0#64) (b := ia) hiapos
                              have hiaSub : (ia - 1#64).toNat = ia.toNat - 1 :=
                                bv64_sub_toNat (by change 1 ≤ _; omega)
                              have hmulA : ((ia - 1#64) * 8#64).toNat / 8 = ia.toNat - 1 := by
                                rw [bv64_mul8_div8 (by rw [hiaSub]; omega), hiaSub]
                              have hcnaNe : cna ≠ .anonymous := fun h => by
                                subst h; simp [lkNameDepth] at hdepA; omega
                              sym => fsteps_nogrp; ftactic =>
                                rename_i m3 pk hpk _ hm3; rw [hmulA] at hpk; subst hpk
                                apply wp_call_of_spec; apply hGet
                                have hm3_R : ((array64 raw (ws.set (ia.toNat - 1) cura) ⋆
                                    region (raw + BitVec.ofNat 64 (8 * tot)) (ac1 - 8 * tot) ⋆
                                    MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1)) ⋆
                                    Eq mR) m3 := by dsimp only [Fbuf] at hm3; fperm hm3
                                refine lkNameMemAt_ctor0_lift hm3_R hcnaNe hcurA
                                  fun pp pre hsp hdp hpre => ?_
                                have hst := lkNameSpine_take_step htkA hdepA ⟨hsp, hdp⟩
                                exact ihA (pp, ia - 1#64, pre, ws.set (ia.toNat - 1) cura) m3
                                  (by dsimp only; rw [hiaSub]; omega)
                                  ⟨by rw [hiaSub]; omega, by simp [hwsL],
                                   by rw [hiaSub]; exact hst.2.2.2.2,
                                   by rw [hiaSub]; exact hst.2.2.2.1, hpre,
                                   (by
                                     simpa [hiaSub] using lkName_fill_inv_upd (off := 0) hwsL
                                       (by omega) hiapos hiaLe hst.2.2.1 hcurA
                                       (by simpa using hfa))⟩ hm3
                            · have hultA := bv64_ult_false (a := 0#64) (b := ia) hiapos
                              have hfa_all : ∀ j (hj : j < la), lkNameMemAt NatAt mR
                                  ((lkNameSpine na0)[j]'(by rw [lkNameSpine_length]; exact hj))
                                  (ws.getD j 0#64) := fun j hj => hfa j (by omega) hj
                              clear ihA; sym => fsteps_nogrp; ftactic =>
                                refine wp_while_record (ts := [i64, i64])
                                  (α := BitVec 64 × BitVec 64 × LkName × List (BitVec 64))
                                  (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
                                  (fun s => let (cur, i, cn, wsB) := s
                                    i.toNat ≤ lb ∧ wsB.length = tot ∧ lkNameDepth cn = i.toNat ∧
                                    lkNameSpine cn = (lkNameSpine nb0).take i.toNat ∧
                                    lkNameMemAt NatAt mR cn cur ∧
                                    (∀ j (hj : j < la), lkNameMemAt NatAt mR
                                      ((lkNameSpine na0)[j]'(by rw [lkNameSpine_length]; exact hj))
                                      (wsB.getD j 0#64)) ∧
                                    (∀ j, i.toNat ≤ j → ∀ (hj : j < lb), lkNameMemAt NatAt mR
                                      ((lkNameSpine nb0)[j]'(by rw [lkNameSpine_length]; exact hj))
                                      (wsB.getD (la + j) 0#64)))
                                  (fun s => array64 raw s.2.2.2) Fbuf
                                  (fun _ hLb => hLb (b0, BitVec.ofNat 64 lb, nb0, ws) m2
                                    ⟨by rw [hlbTn]; exact Nat.le_refl _, hwsL, by rw [hlbTn],
                                      by rw [hlbTn]; dsimp [lb]; rw [← lkNameSpine_length nb0,
                                        List.take_length],
                                      hb0, hfa_all, fun j hji hj => by rw [hlbTn] at hji; omega⟩
                                    hm2)
                                  fun _ ⟨curb, ib, cnb, wsB⟩ m3
                                    ⟨hibLe, hwsBL, hdepB, htkB, hcurB, hfaB, hfbB⟩ hm3 ihB => ?_
                                dsimp only [Blocks.get] at *
                                by_cases hibpos : 0 < ib.toNat
                                · have hultB := bv64_ult_true (a := 0#64) (b := ib) hibpos
                                  have hibSub : (ib - 1#64).toNat = ib.toNat - 1 :=
                                    bv64_sub_toNat (by change 1 ≤ _; omega)
                                  have hmulB : ((BitVec.ofNat 64 la + (ib - 1#64)) * 8#64).toNat / 8
                                      = la + (ib.toNat - 1) := by
                                    rw [bv64_add_mul8_div8 (by rw [hlaTn, hibSub]; omega),
                                      hlaTn, hibSub]
                                  have hcnbNe : cnb ≠ .anonymous := fun h => by
                                    subst h; simp [lkNameDepth] at hdepB; omega
                                  sym => fsteps_nogrp; ftactic =>
                                    rename_i m4 pk hpk _ hm4; rw [hmulB] at hpk; subst hpk
                                    apply wp_call_of_spec; apply hGet
                                    have hm4_R : ((array64 raw
                                        (wsB.set (la + (ib.toNat - 1)) curb) ⋆
                                        region (raw + BitVec.ofNat 64 (8 * tot)) (ac1 - 8 * tot) ⋆
                                        MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1)) ⋆
                                        Eq mR) m4 := by dsimp only [Fbuf] at hm4; fperm hm4
                                    refine lkNameMemAt_ctor0_lift hm4_R hcnbNe hcurB
                                      fun pp pre hsp hdp hpre => ?_
                                    have hst := lkNameSpine_take_step htkB hdepB ⟨hsp, hdp⟩
                                    exact ihB (pp, ib - 1#64, pre,
                                        wsB.set (la + (ib.toNat - 1)) curb) m4
                                      (by dsimp only; rw [hibSub]; omega)
                                      ⟨by rw [hibSub]; omega, by simp [hwsBL],
                                       by rw [hibSub]; exact hst.2.2.2.2,
                                       by rw [hibSub]; exact hst.2.2.2.1, hpre,
                                       lkName_fill_preserve_prefix hwsBL (by omega) (by omega) hfaB,
                                       (by
                                         rw [hibSub]
                                         exact lkName_fill_inv_upd (off := la) hwsBL
                                           (by omega) hibpos hibLe hst.2.2.1 hcurB hfbB)⟩ hm4
                                · have hultB := bv64_ult_false (a := 0#64) (b := ib) hibpos
                                  have hfbB_all : ∀ j (hj : j < lb), lkNameMemAt NatAt mR
                                      ((lkNameSpine nb0)[j]'(by rw [lkNameSpine_length]; exact hj))
                                      (wsB.getD (la + j) 0#64) := fun j hj => hfbB j (by omega) hj
                                  clear ihB; let n := min la lb; sym => fsteps_nogrp; ftactic =>
                                    refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                                      (fun v m' => v = BitVec.ofNat 64 n ∧ m3 = m') ?_ ?_
                                    · rintro _Jn _ _ ⟨rfl, rfl⟩
                                      exact lk_name_cmp_cmp_loop Γ hFree hTag hGet hStrCmp hNatCmp
                                        hgeom1 hraw0 hlive1 (by omega) hcapLe hfit1 hwsBL
                                        hCompat hDet hfaB hfbB_all hm3 hQ0
                                    · intro _ hJn
                                      by_cases hltL : la < lb
                                      · have hultL := bv64_ult_true (a := BitVec.ofNat 64 la)
                                          (b := BitVec.ofNat 64 lb) (by omega)
                                        have hJ := hJn (BitVec.ofNat 64 la) m3
                                          ⟨by dsimp [n]; rw [Nat.min_eq_left (by omega)], rfl⟩
                                        sym => fsteps; tactic => exact hJ
                                      · have hultL := bv64_ult_false (a := BitVec.ofNat 64 la)
                                          (b := BitVec.ofNat 64 lb) (by omega)
                                        have hJ := hJn (BitVec.ofNat 64 lb) m3
                                          ⟨by dsimp [n]; rw [Nat.min_eq_right (by omega)], rfl⟩
                                        sym => fsteps; tactic => exact hJ
                  · have handc := (isTaggedScalar_false_iff_and1_eq curB).mp
                      (lkNameMemAt_isScalar_false hcnB hcurB)
                    by_cases hbig : 0x0FFFFFFF ≤ lbC.toNat
                    · have hule := bv64_ule_true (a := 0x0FFFFFFF#64) (b := lbC) hbig
                      have hQ := hQ0_same 3#32 (Or.inr rfl); clear ih2
                      sym => fsteps; tactic => exact hQ
                    · have hule := bv64_ule_false (a := 0x0FFFFFFF#64) (b := lbC) hbig
                      have hlb1 : (lbC + 1#64).toNat = lbC.toNat + 1 := bv64_add1_toNat (by omega)
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hGet
                        refine lkNameMemAt_ctor0_lift hm0 hcnB hcurB fun pp pre _ _ hpre =>
                          ih2 (pp, lbC + 1#64, pre) m0 (by dsimp only; omega)
                            ⟨by dsimp only; rw [hlb1]; omega, by dsimp only; rw [hlb1]; omega, hpre⟩
                            (by rw [sep_emp])
              · have handc := (isTaggedScalar_false_iff_and1_eq curA).mp
                  (lkNameMemAt_isScalar_false hcnA hcurA)
                by_cases hbig : 0x0FFFFFFF ≤ laC.toNat
                · have hule := bv64_ule_true (a := 0x0FFFFFFF#64) (b := laC) hbig
                  have hQ := hQ0_same 3#32 (Or.inr rfl); clear ih1
                  sym => fsteps; tactic => exact hQ
                · have hule := bv64_ule_false (a := 0x0FFFFFFF#64) (b := laC) hbig
                  have hla1 : (laC + 1#64).toNat = laC.toNat + 1 := bv64_add1_toNat (by omega)
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hGet
                    refine lkNameMemAt_ctor0_lift hm0 hcnA hcurA fun pp pre _ _ hpre =>
                      ih1 (laC + 1#64, pp, pre) m0 (by dsimp only; omega)
                        ⟨by dsimp only; rw [hla1]; omega, by dsimp only; rw [hla1]; omega, hpre⟩
                        (by rw [sep_emp])
            · intro _ hJg
              apply wp_call_of_spec; apply hGet
              refine lkNameMemAt_ctor0_lift hm0 hnaA ha0 fun ppa preA _ hdpA hppa => ?_
              by_cases hpaAnon : preA = .anonymous
              · subst hpaAnon; subst hppa
                apply FC.Head.head_wp_and rfl rfl; apply FC.Head.head_wp_cmp_ne rfl rfl
                refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                apply wp_call_of_spec; apply hGet
                refine lkNameMemAt_ctor0_lift hm0 hnbA hb0 fun ppb preB _ hdpB hppb => ?_
                by_cases hpbAnon : preB = .anonymous
                · subst hpbAnon; subst hppb
                  have hlex := lkNameLexCmp_depth1 hdpA hdpB; clear hJg
                  apply FC.Head.head_wp_and rfl rfl; apply FC.Head.head_wp_cmp_ne rfl rfl
                  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                  refine lkNameMemAt_tag_lift hm0 ha0 ?_
                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                  refine lkNameMemAt_tag_lift hm0 hb0 ?_
                  cases na0 with
                  | anonymous => exact absurd rfl hnaA
                  | str _ sA =>
                    dsimp only [lkNameTag]
                    cases nb0 with
                    | anonymous => exact absurd rfl hnbA
                    | num _ _ =>
                      dsimp only [lkNameTag]; have hQ := hQ0_same 2#32 (Or.inl (by rw [hlex]; rfl))
                      sym => fsteps; tactic => exact hQ
                    | str _ sB =>
                      dsimp only [lkNameTag]
                      have hQ := hQ0_same (lkOrdToU32 (lkBytesCmp sA sB))
                        (Or.inl (by rw [hlex]; rfl))
                      obtain ⟨_, _, hg1, hg2, hsc⟩ := lkNameMemAt_str_cmp_call hm0 ha0 hb0
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hGet; refine hg1 _ _ ?_
                        apply wp_call_of_spec; apply hGet; refine hg2 _ _ ?_
                        apply wp_call_of_spec; apply hStrCmp; exact hsc _ _ hQ
                  | num _ kA =>
                    dsimp only [lkNameTag]
                    cases nb0 with
                    | anonymous => exact absurd rfl hnbA
                    | str _ _ =>
                      dsimp only [lkNameTag]; have hQ := hQ0_same 0#32 (Or.inl (by rw [hlex]; rfl))
                      sym => fsteps; tactic => exact hQ
                    | num _ kB =>
                      dsimp only [lkNameTag]
                      have hQ := hQ0_same (lkOrdToU32 (compare kA kB)) (Or.inl (by rw [hlex]; rfl))
                      obtain ⟨_, _, hg1, hg2, hnc⟩ :=
                        lkNameMemAt_num_cmp_call (pool := pool) hm0 hCompat ha0 hb0
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hGet; refine hg1 _ _ ?_
                        apply wp_call_of_spec; apply hGet; refine hg2 _ _ ?_
                        apply wp_call_of_spec; apply hNatCmp; exact hnc _ _ hQ
                · have handp := (isTaggedScalar_false_iff_and1_eq ppb).mp
                    (lkNameMemAt_isScalar_false hpbAnon hppb)
                  have hJg' := hJg () m0 rfl; sym => fsteps; tactic => exact hJg'
              · have handp := (isTaggedScalar_false_iff_and1_eq ppa).mp
                  (lkNameMemAt_isScalar_false hpaAnon hppa)
                have hJg' := hJg () m0 rfl; sym => fsteps; tactic => exact hJg'
          ⟩

@[expose] def lkNameLtSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (na nb : LkName) (regs : List RegionEntry) (live : AllocMap)
      (mR : Mem 64), (MultiHeapInv rt regs live ⋆ Eq mR) m ∧ LkNatPairCompat NatAt mR ∧
      LkNameMemDet NatAt mR ∧ lkNameMemAt NatAt mR na a ∧ lkNameMemAt NatAt mR nb b ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64), SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if lkNameLexCmp na nb == .lt then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m'

theorem lk_name_lt_wp (Γ : Env) (hCmp : Γ.Has "lk_name_cmp" lkNameCmpSpec) :
    ∀ xs m Q X, lkNameLtSpec xs m Q X → Func.wp Γ lk_name_lt.body xs m Q X := by
  dsimp [lk_name_lt]
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X ⟨NatAt, na, nb, regs, live, mR, hm, hCompat, hDet, ha, hb, hQ⟩
  unfold Func.wp lk_name_lt_body
  apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val, lkNameCmpSpec]
  refine ⟨NatAt, na, nb, regs, live, mR, hm, hCompat, hDet, ha, hb,
    fun res regs' m' hgeom hm' hr => ?_⟩
  rcases hr with rfl | rfl
  · cases hord : lkNameLexCmp na nb with
    | lt =>
      dsimp only [lkOrdToU32]; have hQ1 := hQ 1#32 regs' m' hgeom hm' (Or.inl (by simp [hord]))
      sym => fsteps; tactic => exact hQ1
    | eq | gt =>
      dsimp only [lkOrdToU32]; have hQ0 := hQ 0#32 regs' m' hgeom hm' (Or.inl (by simp [hord]))
      sym => fsteps; tactic => exact hQ0
  · have hQ2 := hQ 2#32 regs' m' hgeom hm' (Or.inr rfl); sym => fsteps; tactic => exact hQ2

/-! ## 2. `lk_string_append` (`lkStringAppendSpec`, `lk_string_append_wp`) -/
/-- Full read-only view of an `LkString` (`m_size = bs.length + 1`, `m_length = ulen`, `bs`). -/
@[expose] def lkStringFullAt (o : BitVec 64) (bs : List UInt8) (ulen : BitVec 64)
    (m : Mem 64) : Prop :=
  bs.length + 1 < 2 ^ 64 ∧ ∃ F : Mem 64 → Prop,
    (cell64 (o + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
      cell64 (o + 24#64) ulen ⋆ bytes (o + 32#64) bs ⋆ F) m
private theorem byte_step_append {dst : BitVec 64} {bs : List UInt8} {i : BitVec 64}
    (hi : i.toNat < bs.length) (_hfit : bs.length ≤ 2 ^ 64) :
    (bytes dst (bs.take i.toNat) ⋆ cell (t := i8) (dst + i) bs[i.toNat].toBitVec) =
      bytes dst (bs.take (i.toNat + 1)) := by
  have htake : bs.take (i.toNat + 1) = bs.take i.toNat ++ [bs[i.toNat]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  have hcell : cell (t := i8) (dst + i) bs[i.toNat].toBitVec =
      bytes (dst + BitVec.ofNat 64 (bs.take i.toNat).length) [bs[i.toNat]'hi] := by
    rw [List.length_take_of_le (by omega), show BitVec.ofNat 64 i.toNat = i by simp]
    funext m'; unfold cell bytes; dsimp only [Ty.bytes, Ty.size, toBits, scalarToBytes]
    have hto : ∀ x : BitVec 8,
        Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [UInt8.ofBitVec x] := by decide
    have hto' : Int.toBytes 1 (BitVec.setWidth 8 bs[i.toNat].toBitVec).toInt = [bs[i.toNat]] := by
      simpa using hto bs[i.toNat].toBitVec
    rw [hto']
  rw [hcell]; unfold bytes
  rw [htake, eq_append_At dst (bs.take i.toNat) [bs[i.toNat]'hi]
    (by rw [List.length_take_of_le (by omega), List.length_singleton]; omega)]
private theorem region_byte_split {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 0 < n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ bOld : BitVec 8, (cell (t := i8) p bOld ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m := by
  rw [region_split_at (a := 1) hpos hfit] at hm
  exact sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (by fperm hm : (region p 1 ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m))
private theorem loadVal_i8_from_eq {base : BitVec 64} {bs : List UInt8} {i : BitVec 64}
    {F R : Mem 64 → Prop} {mR m : Mem 64} (hi : i.toNat < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hB : (bytes base bs ⋆ R) mR) (hF : (F ⋆ Eq mR) m) :
    loadVal m i8 (base + i) = some bs[i.toNat].toBitVec := by
  obtain ⟨_, hc⟩ := bytes_get_cell hi hfit (sep_eq_lift hB hF)
  rw [show BitVec.ofNat 64 i.toNat = i by simp] at hc; exact loadVal_cell (by decide) hc
private theorem byte_copy_store_prep {dst addr : BitVec 64} {bs : List UInt8} {i : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (haddr : addr = dst + i)
    (hm : ((bytes dst (bs.take i.toNat) ⋆ region (dst + i) (bs.length - i.toNat)) ⋆ F) m) :
    storeOk m i8 addr ∧ ((bytes dst (bs.take (i.toNat + 1)) ⋆
      region (dst + (i + 1#64)) (bs.length - (i.toNat + 1))) ⋆ F)
      (storeMem m i8 addr bs[i.toNat].toBitVec) := by
  subst haddr
  obtain ⟨_, hm'⟩ := region_byte_split (by omega) (by omega)
    (by fperm hm :
      (region (dst + i) (bs.length - i.toNat) ⋆ (bytes dst (bs.take i.toNat) ⋆ F)) m)
  rw [show bs.length - i.toNat - 1 = bs.length - (i.toNat + 1) by omega] at hm'
  obtain ⟨hok, hst⟩ := store_cell (t := i8) bs[i.toNat].toBitVec (by decide) hm'
  refine ⟨hok, ?_⟩
  rw [← byte_step_append hi hfit, show dst + (i + 1#64) = dst + i + 1#64 by bv_omega]; fperm hst

@[expose] def lkStringAppendSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, a, b, ()) m Q _ =>
    ∃ (bsA bsB : List UInt8) (ulenA ulenB : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m ∧
      lkStringFullAt a bsA ulenA mR ∧ lkStringFullAt b bsB ulenB mR ∧
      if 0x0FFFFFFF < bsA.length ∨ 0x0FFFFFFF - bsA.length < bsB.length then Q (0#64, ()) m
      else
        let sz := bsA.length + bsB.length + 1; let total := 32 + sz
        ∀ p m', ((p = 0#64 ∧ MultiMayOom regs total ∧
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m') ∨
           (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧ p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧
              isTaggedScalar p = false ∧ total ≤ cap ∧ cap = allocCap total ∧
              16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LkHeapObj.atPtr p
                 { hdr := lkMkStringHdr, cap := cap,
                   pay := .string sz sz (ulenA + ulenB).toNat ((bsA ++ bsB) ++ [0]) } ⋆
               Eq mR) m')) → Q (p, ()) m'

private theorem bv64_sub1_of_lt {n : Nat} (hlt : n + 1 < 2 ^ 64) :
    (0#64 : BitVec 64).ult (BitVec.ofNat 64 (n + 1)) = true ∧
    BitVec.ofNat 64 (n + 1) - (1 : BitVec 64) = BitVec.ofNat 64 n := by
  have h1 := bv64_ofNat_toNat_of_lt hlt; have h0 := bv64_ofNat_toNat_of_lt (k := n) (by omega)
  refine ⟨by unfold BitVec.ult; rw [h1]; simp, BitVec.eq_of_toNat_eq ?_⟩
  rw [bv64_sub_toNat (by rw [h1]; change 1 ≤ _; omega), h1, h0]; change n + 1 - 1 = n; omega

theorem lk_string_append_wp (Γ : Env)
    (hStrSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hStrLen : Γ.Has "lk_string_len" lkStringLenSpec)
    (hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringSpec) :
    ∀ xs m Q X, lkStringAppendSpec xs m Q X → Func.wp Γ lk_string_append.body xs m Q X := by
  dsimp [lk_string_append]
  rintro ⟨rt, a, b, ⟨⟩⟩ m Q X
    ⟨bsA, bsB, ulenA, ulenB, regs, live, rm, mR, hm, ⟨hla, Fa, hma⟩, ⟨hlb, Fb, hmb⟩, hbr⟩
  unfold Func.wp lk_string_append_body
  obtain ⟨hsaPos, hlaSub⟩ := bv64_sub1_of_lt hla; obtain ⟨hsbPos, hlbSub⟩ := bv64_sub1_of_lt hlb
  have hlaTn := bv64_ofNat_toNat_of_lt (k := bsA.length) (by omega)
  have hlbTn := bv64_ofNat_toNat_of_lt (k := bsB.length) (by omega)
  have hmR : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m := by fperm hm
  apply wp_call_of_spec; apply hStrSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
  refine ⟨BitVec.ofNat 64 (bsA.length + 1), _, sep_eq_lift (by fperm hma : (cell64 (a + 8#64)
    (BitVec.ofNat 64 (bsA.length + 1)) ⋆ (cell64 (a + 24#64) ulenA ⋆ bytes (a + 32#64) bsA ⋆ Fa))
    mR) hmR, ?_⟩
  apply wp_call_of_spec; apply hStrSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
  refine ⟨BitVec.ofNat 64 (bsB.length + 1), _, sep_eq_lift (by fperm hmb : (cell64 (b + 8#64)
    (BitVec.ofNat 64 (bsB.length + 1)) ⋆ (cell64 (b + 24#64) ulenB ⋆ bytes (b + 32#64) bsB ⋆ Fb))
    mR) hmR, ?_⟩
  refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
    (fun v m1 => v = BitVec.ofNat 64 bsA.length ∧ m = m1) ?_ (fun _ hJ1 => by
      have h := hJ1 (BitVec.ofNat 64 bsA.length) m ⟨rfl, rfl⟩
      sym => fsteps; tactic => rw [hlaSub]; exact h)
  rintro _J1 _ _ ⟨rfl, rfl⟩
  refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
    (fun v m1 => v = BitVec.ofNat 64 bsB.length ∧ m = m1) ?_ (fun _ hJ2 => by
      have h := hJ2 (BitVec.ofNat 64 bsB.length) m ⟨rfl, rfl⟩
      sym => fsteps; tactic => rw [hlbSub]; exact h)
  rintro _J2 _ _ ⟨rfl, rfl⟩
  by_cases hbad : 0x0FFFFFFF < bsA.length ∨ 0x0FFFFFFF - bsA.length < bsB.length
  · rw [ite_eq_left hbad] at hbr
    by_cases h1 : 0x0FFFFFFF < bsA.length
    · have hugt := bv64_ult_true (a := 0x0FFFFFFF#64) (b := BitVec.ofNat 64 bsA.length)
        (by rw [hlaTn]; change 0x0FFFFFFF < _; exact h1)
      sym => fsteps
    · have h2 : 0x0FFFFFFF - bsA.length < bsB.length := hbad.resolve_left h1
      have hugt1 := bv64_ult_false (a := 0x0FFFFFFF#64) (b := BitVec.ofNat 64 bsA.length)
        (by rw [hlaTn]; change ¬ 0x0FFFFFFF < _; exact h1)
      have hsub : (0x0FFFFFFF#64 - BitVec.ofNat 64 bsA.length).toNat = 0x0FFFFFFF - bsA.length := by
        rw [bv64_sub_toNat (by rw [hlaTn]; change _ ≤ 0x0FFFFFFF; omega), hlaTn]; rfl
      have hugt2 := bv64_ult_true (a := 0x0FFFFFFF#64 - BitVec.ofNat 64 bsA.length)
        (b := BitVec.ofNat 64 bsB.length) (by rw [hsub, hlbTn]; exact h2)
      sym => fsteps
  · rw [ite_eq_right hbad] at hbr
    have hleA : bsA.length ≤ 0x0FFFFFFF := by omega
    have hleB : bsB.length ≤ 0x0FFFFFFF - bsA.length := by omega
    have hugt1 := bv64_ult_false (a := 0x0FFFFFFF#64) (b := BitVec.ofNat 64 bsA.length)
      (by rw [hlaTn]; change ¬ 0x0FFFFFFF < _; omega)
    have hsub : (0x0FFFFFFF#64 - BitVec.ofNat 64 bsA.length).toNat = 0x0FFFFFFF - bsA.length := by
      rw [bv64_sub_toNat (by rw [hlaTn]; change _ ≤ 0x0FFFFFFF; omega), hlaTn]; rfl
    have hugt2 := bv64_ult_false (a := 0x0FFFFFFF#64 - BitVec.ofNat 64 bsA.length)
      (b := BitVec.ofNat 64 bsB.length) (by rw [hsub, hlbTn]; omega)
    have htotTn : (BitVec.ofNat 64 bsA.length + BitVec.ofNat 64 bsB.length).toNat =
        bsA.length + bsB.length := by
      rw [bv64_add_toNat (by rw [hlaTn, hlbTn]; omega), hlaTn, hlbTn]
    have hszTn : (BitVec.ofNat 64 bsA.length + BitVec.ofNat 64 bsB.length +
        (1 : BitVec 64)).toNat = bsA.length + bsB.length + 1 := by
      rw [bv64_add_toNat (by rw [htotTn]; change _ + 1 < _; omega), htotTn]; rfl
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hStrLen; dsimp only [vals, Arg.val, lkStringLenSpec]
      refine ⟨ulenA, _, sep_eq_lift (by fperm hma : (cell64 (a + 24#64) ulenA ⋆
        (cell64 (a + 8#64) (BitVec.ofNat 64 (bsA.length + 1)) ⋆ bytes (a + 32#64) bsA ⋆ Fa)) mR)
        hmR, ?_⟩
      apply wp_call_of_spec; apply hStrLen; dsimp only [vals, Arg.val, lkStringLenSpec]
      refine ⟨ulenB, _, sep_eq_lift (by fperm hmb : (cell64 (b + 24#64) ulenB ⋆
        (cell64 (b + 8#64) (BitVec.ofNat 64 (bsB.length + 1)) ⋆ bytes (b + 32#64) bsB ⋆ Fb)) mR)
        hmR, ?_⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val, lkAllocStringSpec]
        rw [ite_eq_right (by rw [hszTn]; omega)]
        refine ⟨regs, live, rm, Eq mR, hm, fun p m1 hres => ?_⟩
        rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hp_sc, htot_le, hcap_ac,
           hcap16, hcap_al, hp_fit, hnone, hm1⟩
        · have hQ0 := hbr 0#64 m1 (Or.inl ⟨rfl, by rwa [hszTn] at hoom, hm1⟩)
          sym => fsteps; tactic => exact hQ0
        · rw [hszTn, Nat.add_sub_cancel] at hm1; rw [hszTn] at htot_le hcap_ac
          let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
          let Fbody : Mem 64 → Prop :=
            MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
            LeanObjHdr.bytesRep.atPtr p lkMkStringHdr ⋆
            cell64 (p + 8#64) (BitVec.ofNat 64 bsA.length + BitVec.ofNat 64 bsB.length + 1#64) ⋆
            cell64 (p + 16#64) (BitVec.ofNat 64 bsA.length + BitVec.ofNat 64 bsB.length + 1#64) ⋆
            cell64 (p + 24#64) (ulenA + ulenB) ⋆
            cell (t := i8) (p + 32#64 + BitVec.ofNat 64 (bsA.length + bsB.length)) 0#8 ⋆
            region (p + BitVec.ofNat 64 (32 + (bsA.length + bsB.length + 1)))
              (cap - (32 + (bsA.length + bsB.length + 1)))
          let Fbase : Mem 64 → Prop := Fbody ⋆ Eq mR
          have hFbase_mR : ∀ (A B C : Mem 64 → Prop) m', ((A ⋆ B) ⋆ (C ⋆ Fbase)) m' →
              ∃ G', (G' ⋆ Eq mR) m' := fun A B C _ hm' =>
            ⟨A ⋆ B ⋆ C ⋆ Fbody, by dsimp only [Fbase] at hm'; fperm hm'⟩
          rw [show region (p + 32#64) (bsA.length + bsB.length) = (region (p + 32#64) bsA.length ⋆
            region (p + 32#64 + BitVec.ofNat 64 bsA.length) bsB.length) by
            simpa [Nat.add_sub_cancel_left] using region_split_at (p := p + 32#64)
              (a := bsA.length) (b := bsA.length + bsB.length) (Nat.le_add_right _ _) (by omega)]
            at hm1
          have hm1_a : (region (p + 32#64) bsA.length ⋆
              (region (p + 32#64 + BitVec.ofNat 64 bsA.length) bsB.length ⋆ Fbase)) m1 := by
            dsimp only [Fbase, Fbody]; fperm hm1
          have hsrcA : (bytes (a + 32#64) bsA ⋆ (cell64 (a + 8#64)
            (BitVec.ofNat 64 (bsA.length + 1)) ⋆ cell64 (a + 24#64) ulenA ⋆ Fa)) mR := by fperm hma
          have hsrcB : (bytes (b + 32#64) bsB ⋆ (cell64 (b + 8#64)
            (BitVec.ofNat 64 (bsB.length + 1)) ⋆ cell64 (b + 24#64) ulenB ⋆ Fb)) mR := by fperm hmb
          sym => fsteps_nogrp; ftactic =>
            refine wp_while_record (ts := [i64]) (α := BitVec 64)
              (fun i => (i, ())) (fun i => bsA.length - i.toNat) (fun i => i.toNat ≤ bsA.length)
              (fun i => bytes (p + 32#64) (bsA.take i.toNat) ⋆
                region (p + 32#64 + i) (bsA.length - i.toNat))
              (region (p + 32#64 + BitVec.ofNat 64 bsA.length) bsB.length ⋆ Fbase)
              (fun _ hL => hL 0#64 m1 (Nat.zero_le _) (by
                rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, BitVec.add_zero,
                  Nat.sub_zero, bytes_nil, emp_sep]; exact hm1_a))
              fun _ i m2 hiLe hm2 ih1 => ?_
            dsimp only [Blocks.get] at hiLe hm2 ⊢
            by_cases hilt1 : i.toNat < bsA.length
            · have hult1 := bv64_ult_true (a := i) (b := BitVec.ofNat 64 bsA.length) (by omega)
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
              obtain ⟨_, hm2_mR⟩ := hFbase_mR _ _ _ m2 hm2
              have hld := loadVal_i8_from_eq (base := a + 32#64) hilt1 (by omega) hsrcA hm2_mR
              apply FC.Head.head_wp_cmp_ult rfl rfl
              refine ⟨fun _ => ?_, fun hf => absurd (hult1.symm.trans hf) (by decide)⟩
              apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
              apply FC.Head.head_wp_load rfl hld
              apply FC.Head.head_wp_store rfl rfl (byte_copy_store_prep hilt1 (by omega) rfl hm2)
              intro m2' hst'; apply FC.Head.head_wp_add rfl rfl
              exact ih1 (i + 1#64) m2' (by rw [hi1]; omega) (by rw [hi1]; omega)
                (by rw [hi1]; exact hst')
            · have hult1 := bv64_ult_false (a := i) (b := BitVec.ofNat 64 bsA.length) (by omega)
              rw [show i.toNat = bsA.length by omega, Nat.sub_self, region_zero, sep_emp,
                List.take_length] at hm2
              clear ih1; apply FC.Head.head_wp_cmp_ult rfl rfl
              refine ⟨fun ht => absurd (ht.symm.trans hult1) (by decide), fun _ => ?_⟩
              refine wp_while_record (ts := [i64]) (α := BitVec 64)
                (fun i => (i, ())) (fun i => bsB.length - i.toNat) (fun i => i.toNat ≤ bsB.length)
                (fun i => bytes (p + 32#64 + BitVec.ofNat 64 bsA.length) (bsB.take i.toNat) ⋆
                  region (p + 32#64 + BitVec.ofNat 64 bsA.length + i) (bsB.length - i.toNat))
                (bytes (p + 32#64) bsA ⋆ Fbase)
                (fun _ hL => hL 0#64 m2 (Nat.zero_le _) (by
                  rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, BitVec.add_zero,
                    Nat.sub_zero, bytes_nil, emp_sep]; fperm hm2))
                fun _ i m3 hiLe hm3 ih => ?_
              dsimp only [Blocks.get] at hiLe hm3 ⊢
              by_cases hilt : i.toNat < bsB.length
              · have hult := bv64_ult_true (a := i) (b := BitVec.ofNat 64 bsB.length) (by omega)
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
                obtain ⟨_, hm3_mR⟩ := hFbase_mR _ _ _ m3 hm3
                have hld := loadVal_i8_from_eq (base := b + 32#64) hilt (by omega) hsrcB hm3_mR
                apply FC.Head.head_wp_cmp_ult rfl rfl
                refine ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
                apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_load rfl hld
                apply FC.Head.head_wp_store rfl rfl (byte_copy_store_prep hilt (by omega)
                  (by bv_omega : p + 32#64 + (BitVec.ofNat 64 bsA.length + i) = _) hm3)
                intro m3' hst'; apply FC.Head.head_wp_add rfl rfl
                exact ih (i + 1#64) m3' (by rw [hi1]; omega) (by rw [hi1]; omega)
                  (by rw [hi1]; exact hst')
              · have hult := bv64_ult_false (a := i) (b := BitVec.ofNat 64 bsB.length) (by omega)
                rw [show i.toNat = bsB.length by omega, Nat.sub_self, region_zero, sep_emp,
                  List.take_length] at hm3
                apply FC.Head.head_wp_cmp_ult rfl rfl
                refine ⟨fun ht => absurd (ht.symm.trans hult) (by decide), fun _ => ?_⟩
                apply FC.Head.head_wp_ret rfl
                refine hbr p m3 (Or.inr ⟨regs', cap, hgeom, hp_ne, hp_al, hp_sc, htot_le, hcap_ac,
                  hcap16, hcap_al, hp_fit, hnone, ?_⟩)
                unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only
                have hcatAB : bytes (p + 32#64) (bsA ++ bsB) = (bytes (p + 32#64) bsA ⋆
                    bytes (p + 32#64 + BitVec.ofNat 64 bsA.length) bsB) :=
                  eq_append_At (p + 32#64) bsA bsB (by omega)
                have hcatNul : bytes (p + 32#64) ((bsA ++ bsB) ++ [0]) =
                    (bytes (p + 32#64) (bsA ++ bsB) ⋆ cell (t := i8)
                      (p + 32#64 + BitVec.ofNat 64 (bsA.length + bsB.length)) 0#8) := by
                  unfold bytes; rw [eq_append_At (p + 32#64) (bsA ++ bsB) [0] (by simp; omega),
                    List.length_append]; rfl
                have hszBv : BitVec.ofNat 64 (bsA.length + bsB.length + 1) =
                    BitVec.ofNat 64 bsA.length + BitVec.ofNat 64 bsB.length + 1#64 :=
                  BitVec.eq_of_toNat_eq (by
                    change _ = (BitVec.ofNat 64 bsA.length + BitVec.ofNat 64 bsB.length +
                      (1 : BitVec 64)).toNat; rw [hszTn, bv64_ofNat_toNat_of_lt (by omega)])
                rw [List.length_append, List.length_append, List.length_singleton, hcatNul, hcatAB,
                  hszBv, BitVec.ofNat_toNat 64 _]; dsimp only [Fbase, Fbody, rm'] at hm3; fperm hm3

/-! ## 3. `LkNameWorldOps`, `lk_name_append_after`, & `lk_name_append_index_after` -/

/-- `Name`, `String`, & `Nat` capability bundle over `LkBaseWorld` for `lk_name_append*`. -/
structure LkNameWorldOps {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ) where
  RealS : σ → List UInt8 → BitVec 64 → Prop
  RealNat : σ → Nat → BitVec 64 → Prop
  valid_of_realS : ∀ {s bs p}, RealS s bs p → W.ValidObj s p
  valid_of_realNat : ∀ {s k p}, RealNat s k p → W.ValidObj s p
  realS_mono : ∀ {s1 s2 bs p}, W.Step s1 s2 → RealS s1 bs p → RealS s2 bs p
  realNat_mono : ∀ {s1 s2 k p}, W.Step s1 s2 → RealNat s1 k p → RealNat s2 k p
  name_anon_iff : ∀ {s nm p}, W.RealN s nm p →
    (p = 1#64 ↔ nm = .anonymous) ∧ (isTaggedScalar p = true ↔ nm = .anonymous)
  name_ne_zero : ∀ {s nm p}, W.RealN s nm p → p ≠ 0#64
  name_tag_ok : ∀ {s ext nm p F m Q X}, W.RealN s nm p → (W.Inv s ext ⋆ F) m →
    Q (lkNameTag nm, ()) m → lkObjTagSpec (p, ()) m Q X
  name_str_pre_ok : ∀ {s ext pre bs p F m Q X}, W.RealN s (.str pre bs) p → (W.Inv s ext ⋆ F) m →
    (∀ pp, W.RealN s pre pp → Q (pp, ()) m) → lkCtorGetSpec (p, 0#32, ()) m Q X
  name_str_val_ok : ∀ {s ext pre bs p F m Q X}, W.RealN s (.str pre bs) p → (W.Inv s ext ⋆ F) m →
    (∀ sp, RealS s bs sp → Q (sp, ()) m) → lkCtorGetSpec (p, 1#32, ()) m Q X
  name_num_pre_ok : ∀ {s ext pre k p F m Q X}, W.RealN s (.num pre k) p → (W.Inv s ext ⋆ F) m →
    (∀ pp, W.RealN s pre pp → Q (pp, ()) m) → lkCtorGetSpec (p, 0#32, ()) m Q X
  name_num_val_ok : ∀ {s ext pre k p F m Q X}, W.RealN s (.num pre k) p → (W.Inv s ext ⋆ F) m →
    (∀ kp, RealNat s k kp → Q (kp, ()) m) → lkCtorGetSpec (p, 1#32, ()) m Q X
  string_append_ok : ∀ {s ext bsA bsB pa pb F m Q X},
    RealS s bsA pa → RealS s bsB pb → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ RealS s' (bsA ++ bsB) r)) → Q (r, ()) m') →
    lkStringAppendSpec (rt, pa, pb, ()) m Q X
  alloc_string_ok : ∀ {s ext sz ulen F m Q X},
    0 < sz.toNat → sz.toNat ≤ 0x10000000 → (W.Inv s ext ⋆ F) m →
    (∀ p m', ((p = 0#64 ∧ (W.Inv s ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ ∃ Staged : Mem 64 → Prop, (region (p + 32#64) (sz.toNat - 1) ⋆ Staged ⋆ F) m' ∧
          ∀ (bs : List UInt8) m'', bs.length = sz.toNat - 1 →
            (bytes (p + 32#64) bs ⋆ Staged ⋆ F) m'' →
            ∃ s', W.Step s s' ∧ RealS s' bs p ∧ (W.Inv s' ext ⋆ F) m'')) → Q (p, ()) m') →
    lkAllocStringSpec (rt, sz, sz, ulen, ()) m Q X
  name_mk_str_ok : ∀ {s ext pre bs pp sp F m Q X},
    W.RealN s pre pp → RealS s bs sp → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealN s' (.str pre bs) r)) → Q (r, ()) m') →
    lkNameMkStrSpec (rt, pp, sp, ()) m Q X
  name_mk_num_ok : ∀ {s ext pre k pp kp F m Q X},
    W.RealN s pre pp → RealNat s k kp → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealN s' (.num pre k) r)) → Q (r, ()) m') →
    lkNameMkNumSpec (rt, pp, kp, ()) m Q X

@[expose] def lkNameAppendAfterSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, n, suf, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (ops : LkNameWorldOps W) (s : σ)
      (ext : AllocMap) (nm : LkName) (bs : List UInt8) (F : Mem 64 → Prop),
      W.RealN s nm n ∧ ops.RealS s bs suf ∧ (W.Inv s ext ⋆ F) m ∧
      ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealN s' (nm.appendAfter bs) r)) → Q (r, ()) m'

theorem lk_name_append_after_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrApp : Γ.Has "lk_string_append" lkStringAppendSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec) :
    ∀ xs m Q X, lkNameAppendAfterSpec xs m Q X → Func.wp Γ lk_name_append_after.body xs m Q X := by
  dsimp [lk_name_append_after]
  rintro ⟨rt, n, suf, ⟨⟩⟩ m Q X ⟨pool, σ, W, ops, s0, ext, nm, bs, F, hnm, hbs, hm, hQ⟩
  unfold Func.wp lk_name_append_after_body
  refine wp_join_state0 (α := Unit) (fun _ m' => m = m' ∧ ∀ pre s, nm ≠ .str pre s) ?_ ?_
  · rintro _J _ _ ⟨rfl, hnotStr⟩; dsimp only [Blocks.get]
    have happ : nm.appendAfter bs = .str nm bs := by
      cases nm with | anonymous | num _ _ => rfl | str pre s => exact absurd rfl (hnotStr pre s)
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine W.inc_ok (W.valid_of_realN hnm) hm fun s1 m1 hst1 hm1 => ?_
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine W.inc_ok (ops.valid_of_realS (ops.realS_mono hst1 hbs)) hm1 fun s2 m2 hst2 hm2 => ?_
    have h02 := W.step_trans hst1 hst2
    apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val]
    refine ops.name_mk_str_ok (W.realN_mono h02 hnm) (ops.realS_mono h02 hbs) hm2
      fun r s3 m3 hst3 hm3 hr => by rw [happ] at hQ; exact hQ r s3 m3 (W.step_trans h02 hst3) hm3 hr
  · intro _ hJ
    cases nm with
    | anonymous =>
      rcases (ops.name_anon_iff hnm).1.mpr rfl with rfl
      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
      have hJ' := hJ () m ⟨rfl, fun _ _ h => by cases h⟩; sym => fsteps; tactic => exact hJ'
    | num _ _ =>
      have hand := (isTaggedScalar_false_iff_and1_eq n).mp
        (Bool.eq_false_iff.mpr fun h => by cases (ops.name_anon_iff hnm).2.mp h)
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ops.name_tag_ok hnm hm ?_; dsimp only [lkNameTag]
        have hJ' := hJ () m ⟨rfl, fun _ _ h => by cases h⟩; sym => fsteps; tactic => exact hJ'
    | str _ _ =>
      have hand := (isTaggedScalar_false_iff_and1_eq n).mp
        (Bool.eq_false_iff.mpr fun h => by cases (ops.name_anon_iff hnm).2.mp h)
      clear hJ; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ops.name_tag_ok hnm hm ?_; dsimp only [lkNameTag]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ops.name_str_pre_ok hnm hm fun pp hpp => ?_
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ops.name_str_val_ok hnm hm fun sp hsp => ?_
          apply wp_call_of_spec; apply hStrApp; dsimp only [vals, Arg.val]
          refine ops.string_append_ok hsp hbs hm fun ns s1 m1 hst1 hm1 hns => ?_
          rcases hns with rfl | ⟨_, hnsR⟩
          · have hQ0 := hQ 0#64 s1 m1 hst1 hm1 (Or.inl rfl); sym => fsteps; tactic => exact hQ0
          · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine W.inc_ok (W.valid_of_realN (W.realN_mono hst1 hpp)) hm1
                fun s2 m2 hst2 hm2 => ?_
              have h02 := W.step_trans hst1 hst2
              apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val]
              refine ops.name_mk_str_ok (W.realN_mono h02 hpp) (ops.realS_mono hst2 hnsR) hm2
                fun r s3 m3 hst3 hm3 hr => hQ r s3 m3 (W.step_trans h02 hst3) hm3 hr

/-- Exact ASCII decimal byte representation of a natural number (`0 ↦ ['0']`, `42 ↦ ['4', '2']`). -/
@[expose] def lkNatDecBytes (n : Nat) : List UInt8 :=
  if n < 10 then [UInt8.ofNat (48 + n)]
  else lkNatDecBytes (n / 10) ++ [UInt8.ofNat (48 + n % 10)]

/-- Exact `k`-digit base-10 suffix of `v` (for backwards digit-writing loop invariants). -/
@[expose] def lkNatDecSuffix (v : Nat) : Nat → List UInt8
  | 0 => [] | k + 1 => lkNatDecSuffix (v / 10) k ++ [UInt8.ofNat (48 + v % 10)]

private theorem lkNatDecBytes_pos (n : Nat) : 0 < (lkNatDecBytes n).length := by
  unfold lkNatDecBytes; split <;> simp
private theorem lkNatDecBytes_div10 {n : Nat} (h : 0 < n / 10) :
    (lkNatDecBytes n).length = (lkNatDecBytes (n / 10)).length + 1 := by
  conv => lhs; unfold lkNatDecBytes
  rw [ite_eq_right (by omega : ¬ (n < 10))]; simp
private theorem lkNatDecBytes_lt_pow :
    ∀ (k n : Nat), 0 < k → n < 10 ^ k → (lkNatDecBytes n).length ≤ k
  | 0, _, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, n, _, hlt => by unfold lkNatDecBytes; rw [ite_eq_left (by omega)]; simp
  | k + 2, n, _, hlt => by
    unfold lkNatDecBytes; by_cases h10 : n < 10
    · rw [ite_eq_left h10]; simp
    · rw [ite_eq_right h10]; simp only [List.length_append, List.length_singleton]
      have hdiv : n / 10 < 10 ^ (k + 1) := by rw [Nat.pow_succ] at hlt; omega
      have := lkNatDecBytes_lt_pow (k + 1) (n / 10) (by omega) hdiv; omega
private theorem lkNatDecBytes_le20 {n : Nat} (h : n < 2 ^ 64) : (lkNatDecBytes n).length ≤ 20 :=
  lkNatDecBytes_lt_pow 20 n (by decide) (Nat.lt_trans h (by decide))
private theorem lkNatDecSuffix_eq_bytes :
    ∀ (n : Nat), lkNatDecSuffix n (lkNatDecBytes n).length = lkNatDecBytes n := fun n => by
  refine Nat.strongRecOn n fun n ih => ?_
  conv => lhs; unfold lkNatDecBytes
  conv => rhs; unfold lkNatDecBytes
  by_cases h10 : n < 10
  · rw [ite_eq_left h10]; simp [lkNatDecSuffix, Nat.mod_eq_of_lt h10]
  · rw [ite_eq_right h10]; simp only [List.length_append, List.length_singleton, lkNatDecSuffix]
    rw [ih (n / 10) (by omega)]
private theorem region_byte_split_last {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 0 < n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ bOld : BitVec 8,
      (cell (t := i8) (p + BitVec.ofNat 64 (n - 1)) bOld ⋆ (region p (n - 1) ⋆ F)) m := by
  rw [show region p n = (region p (n - 1) ⋆ region (p + BitVec.ofNat 64 (n - 1)) 1) by
    simpa [show n - (n - 1) = 1 by omega] using
      region_split_at (p := p) (a := n - 1) (b := n) (by omega) hfit] at hm
  exact sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx) (by fperm hm
    : (region (p + BitVec.ofNat 64 (n - 1)) 1 ⋆ (region p (n - 1) ⋆ F)) m))
private theorem byte_step_prepend {a : BitVec 64} {b : UInt8} {bs : List UInt8}
    (hfit : bs.length + 1 ≤ 2 ^ 64) :
    (cell (t := i8) a b.toBitVec ⋆ bytes (a + 1#64) bs) = bytes a (b :: bs) := by
  have hcell : cell (t := i8) a b.toBitVec = bytes a [b] := by
    funext m'; unfold cell bytes; dsimp only [Ty.bytes, Ty.size, toBits, scalarToBytes]
    have hto : ∀ x : BitVec 8,
        Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [UInt8.ofBitVec x] := by decide
    have hto' : Int.toBytes 1 (BitVec.setWidth 8 b.toBitVec).toInt = [b] := by
      simpa using hto b.toBitVec
    rw [hto']
  rw [hcell]; unfold bytes
  rw [show b :: bs = [b] ++ bs from rfl, eq_append_At a [b] bs (by simp; omega)]; rfl
private theorem bv64_digit_trunc (v : BitVec 64) :
    ((48#64 + v % 10#64).setWidth 8) = (UInt8.ofNat (48 + v.toNat % 10)).toBitVec := by
  have hm : (v % 10#64).toNat = v.toNat % 10 := by rw [BitVec.toNat_umod]; rfl
  have hadd : (48#64 + v % 10#64).toNat = 48 + v.toNat % 10 := by
    rw [bv64_add_toNat (by rw [hm]; change 48 + _ < _; omega), hm]; rfl
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hadd]; rfl

@[expose] def lkNameAppendIndexAfterSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, n, idx, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkNameWorldOps W) (s : σ)
      (ext : AllocMap) (nm : LkName) (F : Mem 64 → Prop),
      W.RealN s nm n ∧ (W.Inv s ext ⋆ F) m ∧ ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧
          W.RealN s' (nm.appendAfter ((95 : UInt8) :: lkNatDecBytes idx.toNat)) r)) → Q (r, ()) m'

theorem lk_name_append_index_after_wp (Γ : Env)
    (hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hAppAfter : Γ.Has "lk_name_append_after" lkNameAppendAfterSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkNameAppendIndexAfterSpec xs m Q X →
      Func.wp Γ lk_name_append_index_after.body xs m Q X := by
  dsimp [lk_name_append_index_after]
  rintro ⟨rt, n, idx, ⟨⟩⟩ m Q X ⟨pool, σ, W, ops, s0, ext, nm, F, hnm, hm, hQ⟩
  unfold Func.wp lk_name_append_index_after_body
  let dNat := (lkNatDecBytes idx.toNat).length
  have hdPos := lkNatDecBytes_pos idx.toNat; have hdLe := lkNatDecBytes_le20 idx.isLt
  have hdiv0 : (idx / 10#64).toNat = idx.toNat / 10 := by rw [BitVec.toNat_udiv]; rfl
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ())) (fun s => s.2.toNat)
      (fun s => (s.2.toNat = 0 → s.1.toNat = dNat) ∧
        (0 < s.2.toNat → s.1.toNat + (lkNatDecBytes s.2.toNat).length = dNat)) (fun _ => Eq m) emp
      (fun _ hL1 => hL1 (1#64, idx / 10#64) m
        ⟨fun h0 => by
           rw [hdiv0] at h0; dsimp [dNat]; unfold lkNatDecBytes
           rw [ite_eq_left (by omega : idx.toNat < 10)]; rfl,
         fun hp => by
           rw [hdiv0] at hp ⊢; have := lkNatDecBytes_div10 hp; dsimp [dNat]; change 1 + _ = _
           omega⟩ (by rw [sep_emp]))
      fun _ ⟨d, t⟩ m1 ⟨ht0, htp⟩ hm1 ih1 => ?_
    rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at ht0 htp ⊢
    by_cases htpos : 0 < t.toNat
    · have hult := bv64_ult_true (a := 0#64) (b := t) htpos
      have hdt := htp htpos; have hd1 : (d + 1#64).toNat = d.toNat + 1 := bv64_add1_toNat (by omega)
      have htdiv : (t / 10#64).toNat = t.toNat / 10 := by rw [BitVec.toNat_udiv]; rfl
      have hih := ih1 (d + 1#64, t / 10#64) m (by dsimp only; rw [htdiv]; omega)
        ⟨fun h0 => by
           rw [htdiv] at h0; have hlen1 : (lkNatDecBytes t.toNat).length = 1 := by
             unfold lkNatDecBytes; rw [ite_eq_left (by omega)]; rfl
           rw [hd1]; omega,
         fun hp => by rw [htdiv] at hp ⊢; have := lkNatDecBytes_div10 hp; rw [hd1]; omega⟩
        (by rw [sep_emp])
      clear ih1; sym => fsteps
    · have hult := bv64_ult_false (a := 0#64) (b := t) htpos
      have hdEq : d = BitVec.ofNat 64 dNat := BitVec.eq_of_toNat_eq
        (by rw [bv64_ofNat_toNat_of_lt (by omega), ht0 (by omega)])
      clear ih1; subst hdEq
      have hdTn := bv64_ofNat_toNat_of_lt (k := dNat) (by omega)
      have hszTn : (BitVec.ofNat 64 dNat + (2 : BitVec 64)).toNat = dNat + 2 := by
        rw [bv64_add_toNat (by rw [hdTn]; change _ + 2 < _; omega), hdTn]; rfl
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val]
        refine ops.alloc_string_ok (by rw [hszTn]; omega) (by rw [hszTn]; omega) hm
          fun suf m1 hres => ?_
        rcases hres with ⟨rfl, hm1⟩ | ⟨_, Staged, hm1, hCommit⟩
        · have hQ0 := hQ 0#64 s0 m1 (W.step_refl s0) hm1 (Or.inl rfl)
          sym => fsteps; tactic => exact hQ0
        · rw [hszTn, show dNat + 2 - 1 = dNat + 1 by omega] at hm1
          obtain ⟨_, hm1'⟩ := region_byte_split (by omega) (by omega)
            (by fperm hm1 : (region (suf + 32#64) (dNat + 1) ⋆ (Staged ⋆ F)) m1)
          rw [show dNat + 1 - 1 = dNat by omega, show suf + 32#64 + 1#64 = suf + 33#64 by bv_omega]
            at hm1'
          sym => fsteps_nogrp; ftactic =>
            rename_i _ _ m2 _ _ _ _ hm2
            let Fdig : Mem 64 → Prop := cell (t := i8) (suf + 32#64) 95#8 ⋆ Staged ⋆ F
            have hm2_d : (region (suf + 33#64) dNat ⋆ Fdig) m2 := by dsimp only [Fdig]; fperm hm2
            refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List UInt8)
              (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
              (fun s => s.2.1.toNat ≤ dNat ∧ s.2.2.length = dNat - s.2.1.toNat ∧
                lkNatDecSuffix s.1.toNat s.2.1.toNat ++ s.2.2 = lkNatDecBytes idx.toNat)
              (fun s => region (suf + 33#64) s.2.1.toNat ⋆ bytes (suf + 33#64 + s.2.1) s.2.2) Fdig
              (fun _ hL2 => hL2 (idx, BitVec.ofNat 64 dNat, []) m2
                ⟨by rw [hdTn]; exact Nat.le_refl _, by rw [hdTn]; simp,
                  by rw [hdTn]; simp [dNat, lkNatDecSuffix_eq_bytes]⟩
                (by rw [hdTn, bytes_nil, sep_emp]; exact hm2_d))
              fun _ ⟨v, pos, written⟩ m3 ⟨hposLe, hwLen, hsufEq⟩ hm3 ih2 => ?_
            dsimp only [Blocks.get] at hposLe hwLen hsufEq hm3 ⊢
            by_cases hposP : 0 < pos.toNat
            · have hultP := bv64_ult_true (a := 0#64) (b := pos) hposP
              have hposSub : (pos - 1#64).toNat = pos.toNat - 1 :=
                bv64_sub_toNat (by change 1 ≤ _; omega)
              have hvdiv : (v / 10#64).toNat = v.toNat / 10 := by rw [BitVec.toNat_udiv]; rfl
              obtain ⟨bOld, hm3'⟩ := region_byte_split_last hposP (by omega)
                (by fperm hm3 : (region (suf + 33#64) pos.toNat ⋆
                  (bytes (suf + 33#64 + pos) written ⋆ Fdig)) m3)
              have haddr : suf + 32#64 + pos = suf + 33#64 + BitVec.ofNat 64 (pos.toNat - 1) := by
                rw [show BitVec.ofNat 64 (pos.toNat - 1) = pos - 1#64 from BitVec.eq_of_toNat_eq
                  (by rw [bv64_ofNat_toNat_of_lt (by omega), hposSub])]; bv_omega
              have hcellM : (cell (t := i8) (suf + 32#64 + pos) bOld ⋆
                  (region (suf + 33#64) (pos.toNat - 1) ⋆
                   bytes (suf + 33#64 + pos) written ⋆ Fdig)) m3 := by rw [haddr]; fperm hm3'
              let dig : UInt8 := UInt8.ofNat (48 + v.toNat % 10)
              apply FC.Head.head_wp_cmp_ugt rfl rfl
              refine ⟨fun _ => ?_, fun hf => absurd (hultP.symm.trans hf) (by decide)⟩
              apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_urem rfl rfl (by decide)
              apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_trunc rfl (by decide)
              apply FC.Head.head_wp_store rfl rfl
                (store_cell (t := i8) ((48#64 + v % 10#64).setWidth 8) (by decide) hcellM)
              intro m4 hm4
              apply FC.Head.head_wp_udiv rfl rfl (by decide); apply FC.Head.head_wp_sub rfl rfl
              refine ih2 (v / 10#64, pos - 1#64, dig :: written) m4
                (by dsimp only; rw [hposSub]; omega)
                ⟨by rw [hposSub]; omega, by simp [hwLen, hposSub]; omega, ?_⟩ ?_
              · rw [hvdiv, hposSub]
                rw [show pos.toNat = (pos.toNat - 1) + 1 by omega] at hsufEq
                simpa [lkNatDecSuffix, dig, List.append_assoc] using hsufEq
              · dsimp only; rw [bv64_digit_trunc] at hm4; rw [hposSub]
                rw [show suf + 33#64 + (pos - 1#64) = suf + 32#64 + pos by bv_omega,
                  ← byte_step_prepend (by omega),
                  show suf + 32#64 + pos + 1#64 = suf + 33#64 + pos by bv_omega]; fperm hm4
            · have hultP := bv64_ult_false (a := 0#64) (b := pos) hposP
              have hpos0 : pos.toNat = 0 := by omega
              rcases (BitVec.eq_of_toNat_eq hpos0 : pos = 0#64) with rfl
              rcases (by rw [hpos0] at hsufEq; simpa [lkNatDecSuffix] using hsufEq :
                written = lkNatDecBytes idx.toNat) with rfl
              clear ih2
              rw [show (0#64 : BitVec 64).toNat = 0 from rfl, region_zero, BitVec.add_zero,
                emp_sep] at hm3
              have hfullBytes : (bytes (suf + 32#64) ((95 : UInt8) :: lkNatDecBytes idx.toNat) ⋆
                  Staged ⋆ F) m3 := by
                rw [← byte_step_prepend (b := 95) (by omega),
                  show suf + 32#64 + 1#64 = suf + 33#64 by bv_omega]
                dsimp only [Fdig] at hm3; fperm hm3
              obtain ⟨s1, hst1, hsufR, hm3'⟩ :=
                hCommit ((95 : UInt8) :: lkNatDecBytes idx.toNat) m3
                  (by rw [hszTn]; simp [dNat]) hfullBytes
              apply FC.Head.head_wp_cmp_ugt rfl rfl
              refine ⟨fun ht => absurd (ht.symm.trans hultP) (by decide), fun _ => ?_⟩
              apply wp_call_of_spec; apply hAppAfter
              dsimp only [vals, Arg.val, lkNameAppendAfterSpec]
              refine ⟨pool, σ, W, ops, s1, ext, nm, (95 : UInt8) :: lkNatDecBytes idx.toNat, F,
                W.realN_mono hst1 hnm, hsufR, hm3', fun r s2 m4 hst2 hm4 hr => ?_⟩
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine W.dec_ok (ops.valid_of_realS (ops.realS_mono hst2 hsufR)) hm4
                fun _ s3 m5 hst3 hm5 => FC.Head.head_wp_ret rfl
                  (hQ r s3 m5 (W.step_trans (W.step_trans hst1 hst2) hst3) hm5
                    (hr.elim Or.inl fun ⟨h0, hN⟩ => Or.inr ⟨h0, W.realN_mono hst3 hN⟩))

/-! ## 4. `lk_name_append` (`lkNameAppendSpec`, `lk_name_append_wp`) -/

private theorem lkName_appendCore_anon_left (nb : LkName) :
    LkName.anonymous.appendCore nb = nb := by induction nb <;> simp [LkName.appendCore, *]
/-- Reverse spine-stack fold matching `lk_name_append` (`st` stores bottom=`b`..top=`root`). -/
@[expose] def lkNameFoldRev (acc : LkName) : List (BitVec 64 × LkName) → LkName
  | [] => acc | (_, .str _ s) :: rest => .str (lkNameFoldRev acc rest) s
  | (_, .num _ k) :: rest => .num (lkNameFoldRev acc rest) k
  | (_, .anonymous) :: rest => lkNameFoldRev acc rest
private theorem lkNameFoldRev_append_str (acc : LkName) (st : List (BitVec 64 × LkName))
    (p : BitVec 64) (pre : LkName) (s : List UInt8) :
    lkNameFoldRev acc (st ++ [(p, .str pre s)]) = lkNameFoldRev (.str acc s) st := by
  induction st with
  | nil => rfl | cons x _ ih => rcases x with ⟨_, ln⟩; cases ln <;> simp [lkNameFoldRev, ih]
private theorem lkNameFoldRev_append_num (acc : LkName) (st : List (BitVec 64 × LkName))
    (p : BitVec 64) (pre : LkName) (k : Nat) :
    lkNameFoldRev acc (st ++ [(p, .num pre k)]) = lkNameFoldRev (.num acc k) st := by
  induction st with
  | nil => rfl | cons x _ ih => rcases x with ⟨_, ln⟩; cases ln <;> simp [lkNameFoldRev, ih]
private theorem allocMap_insert_erase_self {ext : AllocMap} {p : BitVec 64} {c : Nat}
    (hnone : ext p = none) : (AllocMap.insert ext p c).erase p = ext := by
  funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = p <;> simp [hq, hnone]
private theorem lkWorldStackFreeSpec {rt pool stk : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) {s : σ} {ext : AllocMap} {rawCap : Nat}
    {bs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hstk0 : stk ≠ 0#64) (hext : ext stk = none) (hlen : bs.length = rawCap)
    (hm : (W.Inv s (AllocMap.insert ext stk rawCap) ⋆ bytes stk bs ⋆ F) m)
    (hCont : ∀ m', (W.Inv s ext ⋆ F) m' → Q () m') : c0MheapFreeSpec (rt, stk, ()) m Q X := by
  refine W.free_ok hstk0 (by simp [AllocMap.insert]) (bytes_to_region_sep hlen hm) fun m' hm' => ?_
  rw [allocMap_insert_erase_self hext] at hm'; exact hCont m' hm'
private theorem lkWorldStackPopPrep {rt pool stk top : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) {s : σ} {ext : AllocMap} {rawCap : Nat}
    {st : List (BitVec 64 × LkName)} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (htopPos : 0 < top.toNat) (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 61)
    (htotLen : 8 * st.length + tail.length = rawCap) (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm : (W.Inv s (AllocMap.insert ext stk rawCap) ⋆
      bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ F) m) :
    ∃ (stInit : List (BitVec 64 × LkName)) (nodeP : BitVec 64) (nodeN : LkName),
      st = stInit ++ [(nodeP, nodeN)] ∧ (top - 1#64).toNat = stInit.length ∧
      loadVal m i64 (stk + ((top - 1#64) * (8 : BitVec 64))) = some nodeP ∧
      8 * stInit.length + (Int.toBytes 8 nodeP.toInt ++ tail).length = rawCap ∧
      (bytes64 (stInit.map Prod.fst) ++ (Int.toBytes 8 nodeP.toInt ++ tail)).length = rawCap ∧
      (W.Inv s (AllocMap.insert ext stk rawCap) ⋆ (bytes stk (bytes64 (stInit.map Prod.fst) ++
        (Int.toBytes 8 nodeP.toInt ++ tail)) ⋆ F)) m := by
  obtain ⟨stInit, ⟨nodeP, nodeN⟩, hstEq⟩ :=
    list_exists_snoc (xs := st) (fun h => by subst h; simp at hstlen; omega)
  subst hstEq
  have hinitLen : stInit.length = top.toNat - 1 := by simp at hstlen; omega
  have htopSub : (top - 1#64).toNat = stInit.length := by
    rw [bv64_sub_toNat (by change 1 ≤ _; omega), show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have haddr : stk + ((top - 1#64) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (stInit.map Prod.fst).length) := by
    rw [bv64_mul8_eq (top - 1#64) (by rw [htopSub]; omega), htopSub, List.length_map]
  have hm_st : (bytes stk (bytes64 ((stInit.map Prod.fst) ++ [nodeP]) ++ tail) ⋆
      (W.Inv s (AllocMap.insert ext stk rawCap) ⋆ F)) m := by
    simpa [List.map_append] using (by fperm hm : (bytes stk
      (bytes64 ((stInit ++ [(nodeP, nodeN)]).map Prod.fst) ++ tail) ⋆
      (W.Inv s (AllocMap.insert ext stk rawCap) ⋆ F)) m)
  have hfit' : 8 * (stInit.map Prod.fst).length + 8 + tail.length ≤ 2 ^ 64 := by
    rw [List.length_map]; simp only [List.length_append, List.length_singleton] at htotLen; omega
  have hm_pop := bytes_u64_pop_split (stk := stk) (x := nodeP) (xs := stInit.map Prod.fst)
    (tail := tail) (F := W.Inv s (AllocMap.insert ext stk rawCap) ⋆ F) (by omega) hm_st
  have hpop := bytes_u64_pop_merge (stk := stk) (x := nodeP) (xs := stInit.map Prod.fst)
    (tail := tail) (F := W.Inv s (AllocMap.insert ext stk rawCap) ⋆ F) (by omega) hm_pop
  have htailLen' : 8 * stInit.length + (Int.toBytes 8 nodeP.toInt ++ tail).length = rawCap := by
    rw [List.length_append, Int.toBytes_length]
    simp only [List.length_append, List.length_singleton] at htotLen; omega
  refine ⟨stInit, nodeP, nodeN, rfl, htopSub, haddr ▸ loadVal_cell64 hm_pop, htailLen',
    by rw [List.length_append, bytes64_length, List.length_map]; omega, by fperm hpop⟩

@[expose] def lkNameAppendSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, a, b, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkNameWorldOps W)
      (s : σ) (ext : AllocMap) (na nb : LkName) (F : Mem 64 → Prop),
      W.RealN s na a ∧ W.RealN s nb b ∧ (W.Inv s ext ⋆ F) m ∧
      ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealN s' (na.appendCore nb) r)) → Q (r, ()) m'

theorem lk_name_append_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec)
    (hMkNum : Γ.Has "lk_name_mk_num" lkNameMkNumSpec) :
    ∀ xs m Q X, lkNameAppendSpec xs m Q X → Func.wp Γ lk_name_append.body xs m Q X := by
  dsimp [lk_name_append]
  rintro ⟨rt, a, b, ⟨⟩⟩ m0 Q X ⟨pool, σ, W, ops, s0, ext, na, nb, F, ha, hb, hm0, hQ0⟩
  unfold Func.wp lk_name_append_body
  by_cases hb1 : b = 1#64
  · rcases (ops.name_anon_iff hb).1.mp hb1 with rfl; subst hb1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine W.inc_ok (W.valid_of_realN ha) hm0 fun s1 m1 hst1 hm1 => ?_
      have ha1 := W.realN_mono hst1 ha
      have hQ1 := hQ0 a s1 m1 hst1 hm1 (Or.inr ⟨ops.name_ne_zero ha1, ha1⟩)
      sym => fsteps; tactic => exact hQ1
  · by_cases ha1 : a = 1#64
    · rcases (ops.name_anon_iff ha).1.mp ha1 with rfl; subst ha1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine W.inc_ok (W.valid_of_realN hb) hm0 fun s1 m1 hst1 hm1 => ?_
        have hb' := W.realN_mono hst1 hb
        have hQ1 := hQ0 b s1 m1 hst1 hm1
          (Or.inr ⟨ops.name_ne_zero hb', by rw [lkName_appendCore_anon_left]; exact hb'⟩)
        sym => fsteps; tactic => exact hQ1
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        refine W.malloc_ok hm0 fun raw m1 hres => ?_
        rcases hres with ⟨rfl, hm1⟩ | ⟨ac1, hraw0, hac1, _, hfit1, hext1, hm1⟩
        · have hQ1 := hQ0 0#64 s0 m1 (W.step_refl s0) hm1 (Or.inl rfl)
          sym => fsteps; tactic => exact hQ1
        · have hcap1_le : 128 ≤ ac1 := by
            simpa [show ((16 : BitVec 64) <<< (3 : BitVec 64)).toNat = 128 by decide] using hac1
          obtain ⟨bs1, hbs1L, hm1r⟩ := region_sep_unpack (by fperm hm1 :
            (region raw ac1 ⋆ (W.Inv s0 (AllocMap.insert ext raw ac1) ⋆ F)) m1)
          have hm1' : (W.Inv s0 (AllocMap.insert ext raw ac1) ⋆
              bytes raw (bytes64 [] ++ bs1) ⋆ F) m1 := by fperm hm1r
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state (ts := [i64, i64, i64, i64, i32])
              (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
                List (BitVec 64 × LkName) × Nat × List UInt8)
              (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
              (fun s m2 => let (_, stk, top, _, oom, st, rawCap, tail) := s
                stk ≠ 0#64 ∧ ext stk = none ∧ st.length = top.toNat ∧ top.toNat < 2 ^ 61 ∧
                8 * st.length + tail.length = rawCap ∧ stk.toNat + rawCap < 2 ^ 64 ∧
                (W.Inv s0 (AllocMap.insert ext stk rawCap) ⋆
                  bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ F) m2 ∧
                (oom = 1#32 ∨ (oom = 0#32 ∧ (∀ e ∈ st, e.2 ≠ .anonymous ∧ W.RealN s0 e.2 e.1) ∧
                  lkNameFoldRev na st = na.appendCore nb))) ?_ ?_
            · rintro _J ⟨_, stk, top0, _, oom, st0, rawCap, tail0⟩ m2
                ⟨hstk0, hext, hstlen0, htopLt0, htotLen0, hfit0, hm2, hoomOr⟩
              dsimp only [Blocks.get]
              rcases hoomOr with rfl | ⟨rfl, hstMem0, hfold0⟩
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                  refine lkWorldStackFreeSpec W (s := s0) (F := F) hstk0 hext
                    (by rw [List.length_append, bytes64_length, List.length_map]; omega) hm2
                    fun m3 hm3 => ?_
                  have hQ3 := hQ0 0#64 s0 m3 (W.step_refl s0) hm3 (Or.inl rfl)
                  sym => fsteps; tactic => exact hQ3
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                  refine W.inc_ok (F := bytes stk (bytes64 (st0.map Prod.fst) ++ tail0) ⋆ F)
                    (W.valid_of_realN ha) (by fperm hm2) fun s1 m3 hst1 hm3 => ?_
                  refine wp_while_record (ts := [i64, i64])
                    (α := BitVec 64 × BitVec 64 × σ × LkName × List (BitVec 64 × LkName) ×
                      List UInt8) (fun s => (s.1, s.2.1, ())) (fun s => s.1.toNat)
                    (fun s => let (top, acc, sw, accN, st, tail) := s
                      W.Step s0 sw ∧ st.length = top.toNat ∧ top.toNat < 2 ^ 61 ∧
                      8 * st.length + tail.length = rawCap ∧ W.RealN sw accN acc ∧
                      (∀ e ∈ st, e.2 ≠ .anonymous ∧ W.RealN sw e.2 e.1) ∧
                      lkNameFoldRev accN st = na.appendCore nb)
                    (fun s => let (_, _, sw, _, st, tail) := s
                      W.Inv sw (AllocMap.insert ext stk rawCap) ⋆
                        bytes stk (bytes64 (st.map Prod.fst) ++ tail)) F
                    (fun _ hL2 => hL2 (top0, a, s1, na, st0, tail0) m3
                      ⟨hst1, hstlen0, htopLt0, htotLen0, W.realN_mono hst1 ha,
                        fun e he => ⟨(hstMem0 e he).1, W.realN_mono hst1 (hstMem0 e he).2⟩, hfold0⟩
                      (by fperm hm3))
                    fun _L2 ⟨top, acc, sw, accN, st, tail⟩ m4
                      ⟨hsw, hstlen, htopLt, htotLen, haccR, hstMem, hfold⟩ hm4 ih2 => ?_
                  dsimp only [Blocks.get] at hsw hstlen htopLt htotLen haccR hstMem hfold hm4 ⊢
                  by_cases htopPos : 0 < top.toNat
                  · have hult := bv64_ult_true (a := 0#64) (b := top) htopPos
                    obtain ⟨stInit, nodeP, nodeN, hstEq, htopSub, hld, htailLen', hlenBs',
                      hpopMem⟩ := lkWorldStackPopPrep W (s := sw) (F := F) htopPos hstlen htopLt
                        htotLen hfit0 (by fperm hm4)
                    subst hstEq
                    have ⟨hnodeNe, hnodeR⟩ := hstMem (nodeP, nodeN) (by simp)
                    let Fpop : Mem 64 → Prop := bytes stk
                      (bytes64 (stInit.map Prod.fst) ++ (Int.toBytes 8 nodeP.toInt ++ tail)) ⋆ F
                    let nextN : LkName := match nodeN with
                      | .str _ sN => .str accN sN | .num _ kN => .num accN kN | .anonymous => accN
                    have hfold' : lkNameFoldRev nextN stInit = na.appendCore nb := by
                      cases nodeN with
                      | anonymous => exact absurd rfl hnodeNe
                      | str _ _ => simpa [nextN, lkNameFoldRev_append_str] using hfold
                      | num _ _ => simpa [nextN, lkNameFoldRev_append_num] using hfold
                    apply FC.Head.head_wp_cmp_ugt rfl rfl
                    refine ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                    apply FC.Head.head_wp_sub rfl rfl; apply FC.Head.head_wp_mul rfl rfl
                    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_load rfl hld
                    let Pnxt : BitVec 64 → Mem 64 → Prop := fun nxt m6 =>
                      ∃ s3, W.Step sw s3 ∧ (W.Inv s3 (AllocMap.insert ext stk rawCap) ⋆ Fpop) m6 ∧
                        (nxt = 0#64 ∨ (nxt ≠ 0#64 ∧ W.RealN s3 nextN nxt))
                    have hJnCont : ∀ (_ : Cont [i64]) nxt m6, Pnxt nxt m6 →
                        wp Γ Q X (Expr.let_ (mkCmp CmpOp.eq i64 (Arg.var nxt) (Arg.imm 0)) fun p =>
                          Expr.jnz (Arg.var p.fst)
                            (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                              (Arg.var rt, Arg.var stk, ()) fun _ =>
                                Expr.ret (rs := [i64]) (Arg.imm 0, ()))
                            (Expr.jump _L2 (Arg.var (top - 1#64), Arg.var nxt, ()))) m6 := by
                      rintro _ nxt m6 ⟨s3, hst3, hm6, hnxt⟩; have h03 := W.step_trans hsw hst3
                      apply FC.Head.head_wp_cmp_eq rfl rfl
                      rcases hnxt with rfl | ⟨hnxt0, hnxtR⟩
                      · refine ⟨fun _ => ?_, fun h => by simp [Arg.val] at h⟩
                        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                        refine lkWorldStackFreeSpec W (s := s3) (F := F) hstk0 hext hlenBs'
                          (by dsimp only [Fpop] at hm6; fperm hm6) fun m7 hm7 =>
                          FC.Head.head_wp_ret rfl (hQ0 0#64 s3 m7 h03 hm7 (Or.inl rfl))
                      · refine ⟨fun h => by simp [Arg.val] at h; exact absurd h hnxt0, fun _ => ?_⟩
                        exact ih2 (top - 1#64, nxt, s3, nextN, stInit,
                            Int.toBytes 8 nodeP.toInt ++ tail) m6
                          (by dsimp only; rw [htopSub]; simp at hstlen; omega)
                          ⟨h03, htopSub.symm, by rw [htopSub]; omega, htailLen', hnxtR,
                            fun e he => ⟨(hstMem e (List.mem_append_left _ he)).1,
                              W.realN_mono hst3 (hstMem e (List.mem_append_left _ he)).2⟩,
                            hfold'⟩ (by dsimp only [Fpop] at hm6; fperm hm6)
                    cases nodeN with
                    | anonymous => exact absurd rfl hnodeNe
                    | str _ _ =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine ops.name_str_val_ok (F := Fpop) hnodeR hpopMem fun _ hpartR => ?_
                      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                      refine W.inc_ok (F := Fpop) (ops.valid_of_realS hpartR) hpopMem
                        fun s2 m5 hst2 hm5 =>
                        wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v) Pnxt hJnCont
                          fun _ hJn => by
                            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                            refine ops.name_tag_ok (F := Fpop) (W.realN_mono hst2 hnodeR) hm5 ?_
                            dsimp only [lkNameTag]; sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val]
                              exact ops.name_mk_str_ok (F := Fpop) (W.realN_mono hst2 haccR)
                                (ops.realS_mono hst2 hpartR) hm5 fun nxt s3 m6 hst3 hm6 hr =>
                                hJn nxt m6 ⟨s3, W.step_trans hst2 hst3, hm6, hr⟩
                    | num _ _ =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine ops.name_num_val_ok (F := Fpop) hnodeR hpopMem fun _ hpartR => ?_
                      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                      refine W.inc_ok (F := Fpop) (ops.valid_of_realNat hpartR) hpopMem
                        fun s2 m5 hst2 hm5 =>
                        wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v) Pnxt hJnCont
                          fun _ hJn => by
                            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                            refine ops.name_tag_ok (F := Fpop) (W.realN_mono hst2 hnodeR) hm5 ?_
                            dsimp only [lkNameTag]; sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hMkNum; dsimp only [vals, Arg.val]
                              exact ops.name_mk_num_ok (F := Fpop) (W.realN_mono hst2 haccR)
                                (ops.realNat_mono hst2 hpartR) hm5 fun nxt s3 m6 hst3 hm6 hr =>
                                hJn nxt m6 ⟨s3, W.step_trans hst2 hst3, hm6, hr⟩
                  · have hult := bv64_ult_false (a := 0#64) (b := top) htopPos
                    rcases (List.eq_nil_of_length_eq_zero (by omega) : st = []) with rfl
                    rcases (by simpa [lkNameFoldRev] using hfold : accN = na.appendCore nb) with rfl
                    clear ih2; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                      refine lkWorldStackFreeSpec W (s := sw) (F := F) hstk0 hext
                        (by simpa using htotLen) (by fperm hm4) fun m5 hm5 => ?_
                      have hQ5 := hQ0 acc sw m5 hsw hm5 (Or.inr ⟨ops.name_ne_zero haccR, haccR⟩)
                      sym => fsteps; tactic => exact hQ5
            · intro _ hJ
              refine wp_while_record (ts := [i64, i64, i64, i64])
                (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                  LkName × List (BitVec 64 × LkName) × Nat × List UInt8)
                (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
                (fun s => lkNameDepth s.2.2.2.2.1)
                (fun s => let (cap, stk, top, cur, cn, st, rawCap, tail) := s
                  stk ≠ 0#64 ∧ ext stk = none ∧ st.length = top.toNat ∧ top.toNat ≤ cap.toNat ∧
                  0 < cap.toNat ∧ cap.toNat ≤ 0x02000000 ∧ 8 * cap.toNat ≤ rawCap ∧
                  8 * st.length + tail.length = rawCap ∧ stk.toNat + rawCap < 2 ^ 64 ∧
                  W.RealN s0 cn cur ∧ (∀ e ∈ st, e.2 ≠ .anonymous ∧ W.RealN s0 e.2 e.1) ∧
                  lkNameFoldRev (na.appendCore cn) st = na.appendCore nb)
                (fun s => let (_, stk, _, _, _, st, rawCap, tail) := s
                  W.Inv s0 (AllocMap.insert ext stk rawCap) ⋆
                    bytes stk (bytes64 (st.map Prod.fst) ++ tail)) F
                (fun _ hL1 => hL1 (16#64, raw, 0#64, b, nb, [], ac1, bs1) m1
                  ⟨hraw0, hext1, rfl, by decide, by decide, by decide, hcap1_le,
                    by simp [hbs1L], hfit1, hb, fun _ h => by simp at h, rfl⟩ (by fperm hm1'))
                fun _L1 ⟨cap, stk, top, cur, cn, st, rawCap, tail⟩ m2
                  ⟨hstk0, hext, hstlen, htopLe, hcapPos, hcapLe, hrawCap, htotLen, hfit, hcn,
                   hstMem, hfold⟩ hm2 ih1 => ?_
              dsimp only [Blocks.get] at hm2 ⊢
              have hlenBs : (bytes64 (st.map Prod.fst) ++ tail).length = rawCap := by
                rw [List.length_append, bytes64_length, List.length_map]; omega
              by_cases hcur1 : cur = 1#64
              · rcases (ops.name_anon_iff hcn).1.mp hcur1 with rfl; subst hcur1
                have hJ' := hJ (cap, stk, top, 1#64, 0#32, st, rawCap, tail) m2
                  ⟨hstk0, hext, hstlen, by omega, htotLen, hfit, by fperm hm2,
                    Or.inr ⟨rfl, hstMem, by simpa [LkName.appendCore] using hfold⟩⟩
                clear ih1; sym => fsteps; tactic => exact hJ'
              · have hcnNe : cn ≠ .anonymous := fun h => hcur1 ((ops.name_anon_iff hcn).1.mpr h)
                sym => fsteps_nogrp; ftactic =>
                  refine wp_join_state (ts := [i64, i64, i32])
                    (α := BitVec 64 × BitVec 64 × BitVec 32 × Nat × List UInt8)
                    (fun s => (s.1, s.2.1, s.2.2.1, ()))
                    (fun s m3 => let (cap', stk', _, rawCap', tail') := s
                      stk' ≠ 0#64 ∧ ext stk' = none ∧ top.toNat < cap'.toNat ∧ 0 < cap'.toNat ∧
                      cap'.toNat ≤ 0x02000000 ∧ 8 * cap'.toNat ≤ rawCap' ∧
                      8 * st.length + tail'.length = rawCap' ∧ stk'.toNat + rawCap' < 2 ^ 64 ∧
                      (W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆
                        bytes stk' (bytes64 (st.map Prod.fst) ++ tail') ⋆ F) m3) ?_ ?_
                  · rintro _Jg ⟨cap', stk', _, rawCap', tail'⟩ m3
                      ⟨hstk0', hext', htopLt', hcapPos', hcapLe', hrawCap', htotLen', hfit', hm3⟩
                    dsimp only [Blocks.get]
                    obtain ⟨_, hm3_sp⟩ := bytes_u64_push_split (stk := stk') (xs := st.map Prod.fst)
                      (tail := tail') (F := W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆ F)
                      (by omega) (by rw [List.length_map]; omega) (by fperm hm3)
                    have haddr : stk' + (top * (8 : BitVec 64)) =
                        stk' + BitVec.ofNat 64 (8 * (st.map Prod.fst).length) := by
                      rw [bv64_mul8_eq top (by omega), ← hstlen, List.length_map]
                    apply FC.Head.head_wp_mul rfl rfl; apply FC.Head.head_wp_add rfl rfl
                    apply FC.Head.head_wp_store rfl rfl (store_cell64 cur (haddr ▸ hm3_sp))
                    intro m4 hm4
                    have hm4' : (W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆
                        (bytes stk' (bytes64 ((st ++ [(cur, cn)]).map Prod.fst) ++
                          tail'.drop 8) ⋆ F)) m4 := by
                      dsimp only [Arg.val] at hm4; rw [haddr] at hm4
                      have h1 := bytes_u64_push_merge (stk := stk') (x := cur)
                        (xs := st.map Prod.fst) (tail' := tail'.drop 8)
                        (F := W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆ F)
                        (by rw [List.length_map, List.length_drop]; omega) hm4
                      simpa [List.map_append] using (by fperm h1 :
                        (W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆
                          (bytes stk' (bytes64 (st.map Prod.fst ++ [cur]) ++ tail'.drop 8) ⋆ F)) m4)
                    have htop1 : (top + 1#64).toNat = top.toNat + 1 := bv64_add1_toNat (by omega)
                    have hPush : ∀ pre pp, lkNameDepth pre < lkNameDepth cn → W.RealN s0 pre pp →
                        lkNameFoldRev (na.appendCore pre) (st ++ [(cur, cn)]) = na.appendCore nb →
                        _L1 (cap', stk', top + 1#64, pp, ()) m4 := fun pre pp hdp hpp hfl =>
                      ih1 (cap', stk', top + 1#64, pp, pre, st ++ [(cur, cn)], rawCap',
                          tail'.drop 8) m4 hdp
                        ⟨hstk0', hext', by simp [htop1, hstlen], by rw [htop1]; omega,
                         hcapPos', hcapLe', hrawCap', by simp [List.length_drop]; omega, hfit', hpp,
                         fun e he => by
                           rcases List.mem_append.mp he with h1 | h2
                           · exact hstMem e h1
                           · simp at h2; subst h2; exact ⟨hcnNe, hcn⟩, hfl⟩ (by fperm hm4')
                    apply FC.Head.head_wp_add rfl rfl
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                    cases cn with
                    | anonymous => exact absurd rfl hcnNe
                    | str pre _ =>
                      exact ops.name_str_pre_ok hcn hm4' fun pp hpp => hPush pre pp
                        (by simp [lkNameDepth]) hpp (by rw [lkNameFoldRev_append_str]; exact hfold)
                    | num pre _ =>
                      exact ops.name_num_pre_ok hcn hm4' fun pp hpp => hPush pre pp
                        (by simp [lkNameDepth]) hpp (by rw [lkNameFoldRev_append_num]; exact hfold)
                  · intro _ hJg
                    by_cases hfull : top = cap
                    · subst hfull
                      obtain ⟨hncap, hncapUleF, hnewSz, hnewSzNe⟩ :=
                        lkStackReallocArith hcapPos hcapLe
                      by_cases htooBig : 0x01000000 < (top <<< (1 : BitVec 64)).toNat
                      · have hbig := bv64_ult_true (a := 0x01000000#64)
                          (b := top <<< (1 : BitVec 64)) htooBig
                        have hJ' := hJ (top, stk, top, cur, 1#32, st, rawCap, tail) m2
                          ⟨hstk0, hext, hstlen, by omega, htotLen, hfit, by fperm hm2, Or.inl rfl⟩
                        clear ih1; sym => fsteps; tactic => exact hJ'
                      · have hbig := bv64_ult_false (a := 0x01000000#64)
                          (b := top <<< (1 : BitVec 64)) htooBig
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                          refine W.realloc_ok (s := s0) (ext := AllocMap.insert ext stk rawCap)
                            (F := F) (by simp [AllocMap.insert]) hlenBs hnewSzNe
                            (by fperm hm2) fun np m3 hres => ?_
                          rcases hres with ⟨rfl, hm3⟩ |
                            ⟨newCap, bs', hnp0, hnewLe, _, hfit', hext', hbsLen', hpre', hm3⟩
                          · have hJ' := hJ (top, stk, top, cur, 1#32, st, rawCap, tail) m3
                              ⟨hstk0, hext, hstlen, by omega, htotLen, hfit, hm3, Or.inl rfl⟩
                            clear ih1; sym => fsteps; tactic => exact hJ'
                          · rw [allocMap_insert_erase_self hext] at hext' hm3
                            have hnewLe' : 8 * (2 * top.toNat) ≤ newCap := by
                              change ((top <<< (1 : BitVec 64)) <<< (3 : BitVec 64)).toNat ≤
                                newCap at hnewLe; rwa [hnewSz] at hnewLe
                            rw [bytes_u64_realloc_eq hpre' (by rw [List.length_map]; omega) (by
                              change _ ≤ ((top <<< (1 : BitVec 64)) <<< (3 : BitVec 64)).toNat
                              rw [hnewSz, List.length_map]; omega)] at hm3
                            have hJg' := hJg (top <<< (1 : BitVec 64), np, 0#32, newCap,
                                bs'.drop (8 * (st.map Prod.fst).length)) m3
                              ⟨hnp0, hext', by rw [hncap]; omega, by rw [hncap]; omega,
                               by rw [hncap]; omega, by rw [hncap]; omega,
                               by simp [List.length_drop, hbsLen']; omega, hfit', hm3⟩
                            sym => fsteps; tactic => exact hJg'
                    · have htopLt : top.toNat < cap.toNat := by
                        have : top.toNat ≠ cap.toNat := fun h => hfull (BitVec.eq_of_toNat_eq h)
                        omega
                      have hJg' := hJg (cap, stk, 0#32, rawCap, tail) m2
                        ⟨hstk0, hext, htopLt, hcapPos, hcapLe, hrawCap, htotLen, hfit,
                          by fperm hm2⟩
                      sym => fsteps; tactic => exact hJg'

/-! ## 5. `XFree` Proofs -/

theorem lkNameCmpSpec_xfree : lkNameCmpSpec.XFree := by xfree
theorem lkNameLtSpec_xfree : lkNameLtSpec.XFree := by xfree
theorem lkStringAppendSpec_xfree : lkStringAppendSpec.XFree := by xfree
theorem lkNameAppendAfterSpec_xfree : lkNameAppendAfterSpec.XFree := by xfree
theorem lkNameAppendIndexAfterSpec_xfree : lkNameAppendIndexAfterSpec.XFree := by xfree
theorem lkNameAppendSpec_xfree : lkNameAppendSpec.XFree := by xfree

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
