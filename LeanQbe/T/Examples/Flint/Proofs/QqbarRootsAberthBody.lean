/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmCore
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation

/-!
# FrameCalc WP Proofs for `qqbar_swap_elem` (Fn 14) & `qqbar_roots_fmpq_poly` (Fn 15)

Verified FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 14: `qqbar_swap_elem` (`qqbarSwapElemSpec`)
- Fn 15: `qqbar_roots_fmpq_poly` (`qqbarRootsFmpqPolyFullSpec`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

private theorem qa_mul8_le64 {n : Nat} (h : n < 2 ^ 58) : 8 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide))
private theorem qa_mul8_lt64 {n : Nat} (h : n < 2 ^ 54) : 8 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem qa_mul80_lt64 {n : Nat} (h : n < 2 ^ 54) : 80 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem qa_mul104_lt64 {n : Nat} (h : n < 2 ^ 54) : 104 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem qa_add1_lt54 {x : BitVec 64} {n : Nat} (hle : x.toNat ≤ n) (hn : n < 2 ^ 54) :
    (x + 1#64).toNat = x.toNat + 1 :=
  q_bv64_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt hle hn)) (by decide))
private theorem qa_sub_succ_lt {n k : Nat} (h : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self k)
private theorem qa_creal_mul_zero (c : CReal) : c * (0 : CReal) = 0 := by
  have hz : c * 0 + c * 0 = c * 0 := by rw [← CReal.mul_add, CReal.add_zero]
  simpa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] using congrArg (· + -(c * 0)) hz

private theorem qa_bv64_mul_const {x : BitVec 64} {c : Nat} (hc : c * x.toNat < 2 ^ 64)
    (hc64 : c < 2 ^ 64) : x * BitVec.ofNat 64 c = BitVec.ofNat 64 (c * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mul_comm, Nat.mod_eq_of_lt hc]

private theorem qa_bv64_sub_mul_const {a b : BitVec 64} {c : Nat}
    (hle : b.toNat ≤ a.toNat) (hc : c * (a.toNat - b.toNat) < 2 ^ 64) (hc64 : c < 2 ^ 64) :
    (a - b) * BitVec.ofNat 64 c = BitVec.ofNat 64 (c * (a.toNat - b.toNat)) := by
  have hsub : (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)
  simpa only [hsub] using qa_bv64_mul_const (x := a - b) (c := c) (by rwa [hsub]) hc64

private theorem qa_withDom_isoArr_mono {st1 st2 : PoolState} {p : BitVec 64}
    {rs : List (FmpzPoly × CComplex)} {d : BitVec 64 → Prop} (hExt : st1.Extends st2) :
    ∀ m, WithDom (QqbarIsoArrayAt st1 p rs) d m → WithDom (QqbarIsoArrayAt st2 p rs) d m :=
  fun _ ⟨h1, h2⟩ => ⟨QqbarIsoArrayAt.mono hExt h1, h2⟩

private theorem qa_withDom_isoTail_mono {st1 st2 : PoolState} {p p2 : BitVec 64}
    {rs : List (FmpzPoly × CComplex)} {n : Nat} {d : BitVec 64 → Prop} (hExt : st1.Extends st2) :
    ∀ m, WithDom (QqbarIsoArrayAt st1 p rs ⋆ QqbarHdrSlotsAt p2 n) d m →
      WithDom (QqbarIsoArrayAt st2 p rs ⋆ QqbarHdrSlotsAt p2 n) d m :=
  fun _ ⟨h1, h2⟩ => ⟨sep_mono (fun _ h => QqbarIsoArrayAt.mono hExt h) h1, h2⟩

private theorem qa_or3_comm23 {a b c : Prop} : (a ∨ b ∨ c) ↔ (a ∨ c ∨ b) :=
  ⟨fun | .inl h => .inl h | .inr (.inl h) => .inr (.inr h) | .inr (.inr h) => .inr (.inl h),
   fun | .inl h => .inl h | .inr (.inl h) => .inr (.inr h) | .inr (.inr h) => .inr (.inl h)⟩

private theorem qa_conserves_or_right {ar0 ar1 : ArenaState} {d0 d1 c : BitVec 64 → Prop}
    (h : ar0.Conserves ar1 d0 d1) :
    ar0.Conserves ar1 (fun k => d0 k ∨ c k) (fun k => d1 k ∨ c k) := fun k => by
  have hk := h k
  exact ⟨fun | .inl (.inl a) => (hk.mp (.inl a)).imp .inl id
             | .inl (.inr b) => .inl (.inr b)
             | .inr r => (hk.mp (.inr r)).imp .inl id,
         fun | .inl (.inl a) => (hk.mpr (.inl a)).imp .inl id
             | .inl (.inr b) => .inl (.inr b)
             | .inr r => (hk.mpr (.inr r)).imp .inl id⟩

private theorem qa_cells3_to_region24 {p a b c : BitVec 64} {m : Mem 64}
    (h : (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) m) : region p 24 m := by
  have ha : array64 p [a, b, c] m := by simp only [array64]; exact fperm!% h
  simpa using array64_to_region (by simp) ha

private theorem qa_acbArray_tail_to_slots {st : PoolState} {boxes : BitVec 64}
    {vs : List AcbVal} {n d : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : vs.length = n) (hnLe : n ≤ d)
    (hm : (AcbArrayAt st boxes vs ⋆ AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * n)) (d - n) ⋆ R) m) :
    (AcbSlotsAt boxes d ⋆ R) m := by
  fsep_apply [acbArrayAt_to_slots] at hm; rw [hLen] at hm
  have hAll := (acbSlotsAt_append (p := boxes) (n1 := n) (n2 := d - n) (m := m)).mp (fperm% hm)
  rwa [Nat.add_sub_cancel' hnLe] at hAll

private theorem qa_collapse_iso_slot_tail_to_any {st : PoolState} {rootsPtr : BitVec 64}
    {rs : List (FmpzPoly × CComplex)} {n cap : Nat}
    {dArr dSlot dTail dAll : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : rs.length = n) (hnLt : n < cap)
    (hdEq : ∀ k, dAll k ↔ dArr k ∨ dSlot k ∨ dTail k)
    (hm : (WithDom (QqbarIsoArrayAt st rootsPtr rs) dArr ⋆
      WithDom (QqbarSlot (rootsPtr + BitVec.ofNat 64 (104 * n))) dSlot ⋆
      WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * n) + 104#64) (cap - n - 1))
        dTail ⋆ R) m) :
    (WithDom (QqbarAnySlotsAt rootsPtr cap) dAll ⋆ R) m := by
  have h0 : ((WithDom (QqbarIsoArrayAt st rootsPtr rs) dArr ⋆
      (WithDom (QqbarSlot (rootsPtr + BitVec.ofNat 64 (104 * n))) dSlot ⋆
       WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * n) + 104#64) (cap - n - 1))
         dTail)) ⋆ R) m := fperm% hm
  obtain ⟨m1, m2, hu12, hd12, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, huab, hdab, ⟨ha, hda⟩, hb⟩ := sep_iff.mp h1
  obtain ⟨mb1, mb2, hub, hdb, ⟨hb1, hdb1⟩, ⟨hb2, hdb2⟩⟩ := sep_iff.mp hb
  have hTailA : QqbarAnySlotsAt (rootsPtr + BitVec.ofNat 64 (104 * n)) (cap - n) mb := by
    rw [(Nat.sub_add_cancel (Nat.sub_pos_of_lt hnLt)).symm]
    exact sep_iff.mpr ⟨mb1, mb2, hub, hdb, Or.inl hb1, qqbarHdrSlotsAt_to_anySlots hb2⟩
  have hPreA : QqbarAnySlotsAt rootsPtr n ma := by
    have := qqbarIsoArrayAt_to_anySlots ha; rwa [hLen] at this
  have hAp := (qqbarAnySlotsAt_append rootsPtr n (cap - n) (R := emp) (m := m1)).mp
    (fperm% (sep_iff.mpr ⟨ma, mb, huab, hdab, hPreA, hTailA⟩))
  rw [Nat.add_sub_cancel' (Nat.le_of_lt hnLt)] at hAp
  refine sep_iff.mpr ⟨m1, m2, hu12, hd12, ⟨fperm% hAp, fun k => ?_⟩, hR⟩
  rw [hdEq k, ← huab, union_eq, mem_union_iff, ← hub, union_eq, mem_union_iff,
    hda k, hdb1 k, hdb2 k]

public section

/-! ## Private `WithDom`, Swap, & Math Certification Helpers -/

theorem qa_acbAt_memDom {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hm : AcbAt st p v m) : MemDom (inRange p 80) m :=
  region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hm))

theorem qa_fmpzPolyAt_memDom {p cPtr : BitVec 64} {P : FmpzPoly}
    {hs tail : List (BitVec 64)} {m : Mem 64}
    (hlt : hs.length + tail.length < 2 ^ 58)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
      array64 cPtr (hs ++ tail)) m) :
    MemDom (fun k => inRange p 24 k ∨ inRange cPtr (8 * (hs.length + tail.length)) k) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 (hs.length + tail.length))) ⋆
      array64 cPtr (hs ++ tail)) m := fperm% hm
  obtain ⟨mH, mA, hu, _, hH, hA⟩ := sep_iff.mp h0
  have hHr : region p 24 mH := qa_cells3_to_region24 hH
  have hAr : region cPtr (8 * (hs.length + tail.length)) mA := by
    have hlen : (hs ++ tail).length = hs.length + tail.length := List.length_append
    simpa [hlen] using array64_to_region (hlen.symm ▸ qa_mul8_le64 hlt) hA
  intro k
  rw [← hu, union_eq, mem_union_iff, region_to_memDom (by decide) hHr k,
    region_to_memDom (qa_mul8_le64 hlt) hAr k]

theorem qa_withDom_sep_pack {P Q : Mem 64 → Prop} {d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom P d1 ⋆ WithDom Q d2 ⋆ R) m) :
    (WithDom (P ⋆ Q) (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have h0 : ((WithDom P d1 ⋆ WithDom Q d2) ⋆ R) m := fperm% hm
  obtain ⟨m1, m2, hu, hd, h12, hR⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, huab, hdab, ⟨hP, hda⟩, ⟨hQ, hdb⟩⟩ := sep_iff.mp h12
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨sep_iff.mpr ⟨ma, mb, huab, hdab, hP, hQ⟩, fun k => ?_⟩, hR⟩
  rw [← huab, union_eq, mem_union_iff, hda k, hdb k]

theorem qa_withDom_iff {P : Mem 64 → Prop} {d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hiff : ∀ k, d1 k ↔ d2 k)
    (hm : (WithDom P d1 ⋆ R) m) : (WithDom P d2 ⋆ R) m :=
  sep_mono (P := WithDom P d1) (P' := WithDom P d2)
    (fun _ ⟨hP, hd⟩ => ⟨hP, fun k => (hd k).trans (hiff k)⟩) hm

theorem qa_qqbarIso_ne_of_sep {st : PoolState} {aPtr bPtr : BitVec 64}
    {Pa Pb : FmpzPoly} {za zb : CComplex} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarIsoAt st aPtr Pa za ⋆ QqbarIsoAt st bPtr Pb zb ⋆ R) m) : aPtr ≠ bPtr := by
  intro heq; subst heq
  have hm0 : (QqbarIsoAt st aPtr Pa za ⋆ (QqbarIsoAt st aPtr Pb zb ⋆ R)) m := fperm% hm
  obtain ⟨m1, m2, hu, hd, ⟨_, _, _, _, _, hA⟩, hR1⟩ := sep_iff.mp hm0
  obtain ⟨m2a, m2b, hu2, hd2, ⟨_, _, _, _, _, hB⟩, hR2⟩ := sep_iff.mp hR1
  obtain ⟨ma, mb, hua, hda, ⟨_, cA, _, _, _, _, _, hcA⟩, hmb⟩ := sep_iff.mp hA
  obtain ⟨mc, md, huc, hdc, ⟨_, cB, _, _, _, _, _, hcB⟩, hmd⟩ := sep_iff.mp hB
  have h1 := sep_iff.mpr ⟨ma, mb, hua, hda, hcA, hmb⟩
  have h2 := sep_iff.mpr ⟨m2a, m2b, hu2, hd2, sep_iff.mpr ⟨mc, md, huc, hdc, hcB, hmd⟩, hR2⟩
  have hflat := sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩
  exact cell64_sep_ne (fperm% hflat : (cell64 aPtr cA ⋆ cell64 aPtr cB ⋆ _) m) rfl

theorem qa_evalQPolyC_const_ne_zero {P : FmpqPoly}
    (hNorm : qPolyIsNormal P) (hLen : P.length = 1) (z : CComplex) :
    evalQPolyC P z ≠ (0, 0) := by
  cases hP : P with
  | nil => rw [hP] at hLen; simp at hLen
  | cons c0 tl =>
    cases tl with
    | nil =>
      have hne : c0 ≠ 0 := by
        have h1 := qPolyIsNormal_last_ne_zero hNorm (by rw [hP]; simp)
        simpa [hP] using h1
      intro h0
      unfold evalQPolyC at h0
      have hfst := congrArg Prod.fst h0
      change CReal.ofRat c0 + (z.1 * 0 - z.2 * 0) = 0 at hfst
      have hc0 : CReal.ofRat c0 = CReal.ofRat 0 := by
        rw [qa_creal_mul_zero, qa_creal_mul_zero, CReal.sub_eq_add_neg,
          CReal.add_neg_cancel, CReal.add_zero] at hfst; exact hfst
      exact hne (CReal.ofRat_inj.mp hc0)
    | cons _ _ => rw [hP] at hLen; simp at hLen

theorem qa_realRootCert_to_merge_hyps {P : FmpqPoly} {ivals : List (Rat × Rat)}
    {roots : List (FmpzPoly × CComplex)} (hCert : RealRootCert P ivals roots) :
    (roots.map Prod.snd).Nodup ∧
    (∀ z ∈ roots.map Prod.snd, evalQPolyC P z = (0, 0) ∧ z.2 = 0) ∧
    (∀ r : CReal, evalQPolyC P (r, 0) = (0, 0) → (r, 0) ∈ roots.map Prod.snd) := by
  obtain ⟨_, _, _, _, _, _, hLenEq, _, hEach, _, hDist, hComp⟩ := hCert
  refine ⟨?_, ?_, ?_⟩
  · have haux : ∀ (l : List (FmpzPoly × CComplex)),
        (∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j → (l[i]'hi).2 ≠ (l[j]'hj).2) →
        (l.map Prod.snd).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro hd
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih fun i j hi hj hne =>
          hd (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
            (fun e => hne (Nat.succ.inj e))⟩
        obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        exact hd 0 (k + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hk)
          (Nat.zero_ne_add_one k) heq.symm
    exact haux roots hDist
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have h1 := hEach i hi (hLenEq.symm ▸ hi)
    exact ⟨h1.2.2.1, h1.2.2.2.1⟩
  · intro r hr
    obtain ⟨i, hi, heq⟩ := hComp r hr
    exact List.mem_map.mpr ⟨roots[i]'hi, List.getElem_mem hi, heq⟩

theorem qa_list_swap_adj_perm {α : Type _} (l : List α) {i : Nat}
    (h1 : i + 1 < l.length) :
    let a := l[i]'(Nat.lt_of_succ_lt h1)
    let b := l[i + 1]'h1
    List.Perm l (l.take i ++ [b, a] ++ l.drop (i + 2)) := by
  intro a b
  have hsplit : l = l.take i ++ [a, b] ++ l.drop (i + 2) := by
    have hD : l.drop i = a :: b :: l.drop (i + 2) := by
      rw [List.drop_eq_getElem_cons (Nat.lt_of_succ_lt h1),
          List.drop_eq_getElem_cons h1]
    calc l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
      _ = l.take i ++ (a :: b :: l.drop (i + 2)) := by rw [hD]
      _ = l.take i ++ [a, b] ++ l.drop (i + 2) := by simp [List.append_assoc]
  have hp :=
    (List.Perm.append_left (l.take i) (List.Perm.swap b a [])).append_right (l.drop (i + 2))
  simpa only [← hsplit, List.append_assoc] using hp

theorem qa_nodup_of_disj_boxes {boxes : List AcbVal} {zs : List CComplex}
    (hlen : boxes.length = zs.length)
    (hmem : ∀ (i : Nat) (hi : i < boxes.length), (boxes[i]'hi).contains (zs[i]'(hlen ▸ hi)))
    (hdisj : ∀ (i j : Nat) (hi : i < boxes.length) (hj : j < boxes.length),
      i ≠ j → ∀ w : CComplex, ¬ ((boxes[i]'hi).contains w ∧ (boxes[j]'hj).contains w)) :
    zs.Nodup := by
  have hdist : ∀ (i j : Nat) (hi : i < zs.length) (hj : j < zs.length),
      i ≠ j → zs[i]'hi ≠ zs[j]'hj := by
    intro i j hi hj hne heq
    have hiB : i < boxes.length := hlen.symm ▸ hi
    have hjB : j < boxes.length := hlen.symm ▸ hj
    have h1 := hmem i hiB; have h2 := hmem j hjB; rw [← heq] at h2
    exact hdisj i j hiB hjB hne (zs[i]'hi) ⟨h1, h2⟩
  have haux : ∀ (l : List CComplex),
      (∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j → l[i]'hi ≠ l[j]'hj) →
      l.Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a as ih =>
      intro hd
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih fun i j hi hj hne =>
        hd (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (fun e => hne (Nat.succ.inj e))⟩
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hm
      exact hd 0 (k + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hk)
        (Nat.zero_ne_add_one k) heq.symm
  exact haux zs hdist

theorem qa_conserves_bump {ar0 : ArenaState} {al : Nat} {d : BitVec 64 → Prop}
    (hd : ∀ k, d k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k) :
    ar0.Conserves (ar0.bump al) (fun _ => False) d := by
  intro k
  have hdel : ar0.Delta (ar0.bump al) k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k := by
    simp only [ArenaState.Delta, ArenaState.bump, Nat.add_sub_cancel_left]
  simp only [false_or, hd k, hdel]; exact or_comm

/-! ## Fn 14: `qqbar_swap_elem` -/

/-! ## Shared `QqbarIsoAt` Slot-Init & Arena Conservation Helpers (Fns 12 & 15) -/

theorem qa_qqbarHdrSlotsAt_split_one {p : BitVec 64} {n : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : 1 ≤ n)
    (hm : (WithDom (QqbarHdrSlotsAt p n) d ⋆ R) m) :
    ∃ dH dTail : BitVec 64 → Prop, (∀ k, d k ↔ dH k ∨ dTail k) ∧
      (WithDom (QqbarHdrSlot p) dH ⋆
       WithDom (QqbarHdrSlotsAt (p + 104#64) (n - 1)) dTail ⋆ R) m := by
  obtain ⟨m1, m2, hu12, hd12, ⟨hS, hdom⟩, hR⟩ := sep_iff.mp hm
  rw [(Nat.sub_add_cancel hn).symm] at hS
  obtain ⟨mH, mT, huHT, hdHT, hH, hT⟩ := sep_iff.mp hS
  refine ⟨fun k => k ∈ mH, fun k => k ∈ mT, fun k => ?_, ?_⟩
  · rw [← hdom k, ← huHT, union_eq, mem_union_iff]
  · have h1 : (WithDom (QqbarHdrSlot p) (fun k => k ∈ mH) ⋆
        WithDom (QqbarHdrSlotsAt (p + 104#64) (n - 1)) (fun k => k ∈ mT)) m1 :=
      sep_iff.mpr ⟨mH, mT, huHT, hdHT, ⟨hH, fun _ => Iff.rfl⟩, ⟨hT, fun _ => Iff.rfl⟩⟩
    exact fperm% (sep_iff.mpr ⟨m1, m2, hu12, hd12, h1, hR⟩)

theorem qa_qqbarIsoTail_to_anySlots {st : PoolState} {p : BitVec 64}
    {rs : List (FmpzPoly × CComplex)} {cap : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hle : rs.length ≤ cap)
    (hm : (WithDom (QqbarIsoArrayAt st p rs ⋆
      QqbarHdrSlotsAt (p + BitVec.ofNat 64 (104 * rs.length)) (cap - rs.length)) d ⋆ R) m) :
    (WithDom (QqbarAnySlotsAt p cap) d ⋆ R) m := by
  refine sep_mono (P := WithDom (QqbarIsoArrayAt st p rs ⋆
      QqbarHdrSlotsAt (p + BitVec.ofNat 64 (104 * rs.length)) (cap - rs.length)) d)
    (P' := WithDom (QqbarAnySlotsAt p cap) d) (fun m1 ⟨h1, hdom⟩ => ⟨?_, hdom⟩) hm
  obtain ⟨ma, mb, hu, hd, ha, hb⟩ := sep_iff.mp h1
  have h0 : (QqbarAnySlotsAt p rs.length ⋆
      QqbarAnySlotsAt (p + BitVec.ofNat 64 (104 * rs.length)) (cap - rs.length)) m1 :=
    sep_iff.mpr ⟨ma, mb, hu, hd, qqbarIsoArrayAt_to_anySlots ha, qqbarHdrSlotsAt_to_anySlots hb⟩
  have hApp := (qqbarAnySlotsAt_append p rs.length (cap - rs.length) (R := emp) (m := m1)).mp
    (fperm% h0)
  rw [Nat.add_sub_cancel' hle] at hApp
  exact fperm% hApp

theorem qa_qqbarEmptySlot_split {p : BitVec 64} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarEmptySlot p) d ⋆ R) m) :
    (∀ k, d k ↔ inRange p 24 k ∨ inRange (p + 24#64) 80 k) ∧
    (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hE, hdom⟩, hR⟩ := sep_iff.mp hm
  unfold QqbarEmptySlot at hE
  obtain ⟨mP, mA, huPA, hdPA, ⟨cPtr, hcP⟩, hAcb⟩ := sep_iff.mp hE
  have hPr : region p 24 mP := qa_cells3_to_region24 hcP
  have hAr : region (p + 24#64) 80 mA := q_acbSlot_to_region80 hAcb
  have hdEq : ∀ k, d k ↔ inRange p 24 k ∨ inRange (p + 24#64) 80 k := fun k => by
    rw [← hdom k, ← huPA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hPr k, region_to_memDom (by decide) hAr k]
  have hBuf : FmpzPolyBufAt p 0 [] mP :=
    ⟨cPtr, Nat.zero_le _, by decide, by unfold array64; exact fperm% hcP⟩
  have hW : (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64)) m1 :=
    sep_iff.mpr ⟨mP, mA, huPA, hdPA, ⟨hBuf, region_to_memDom (by decide) hPr⟩, hAcb⟩
  exact ⟨hdEq, fperm% (sep_iff.mpr ⟨m1, m2, hu, hd, hW, hR⟩)⟩

theorem qa_qqbarEmptySlot_to_anySlot {p : BitVec 64} {dP : BitVec 64 → Prop}
    {n : Nat} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyBufAt p n ws) dP ⋆ AcbSlot (p + 24#64) ⋆ R) m) :
    (WithDom (QqbarSlot p) (fun k => dP k ∨ inRange (p + 24#64) 80 k) ⋆ R) m := by
  have h0 : ((WithDom (FmpzPolyBufAt p n ws) dP ⋆ AcbSlot (p + 24#64)) ⋆ R) m := fperm% hm
  obtain ⟨m1, m2, hu, hd, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨mP, mA, huPA, hdPA, ⟨hBuf, hdP⟩, hAcb⟩ := sep_iff.mp h1
  have hAr : region (p + 24#64) 80 mA := q_acbSlot_to_region80 hAcb
  have hSlot : QqbarSlot p m1 :=
    sep_iff.mpr ⟨mP, mA, huPA, hdPA, ⟨ws.length, n, ws, rfl, hBuf⟩, hAcb⟩
  have hDom : MemDom (fun k => dP k ∨ inRange (p + 24#64) 80 k) m1 := fun k => by
    rw [← huPA, union_eq, mem_union_iff, hdP k, region_to_memDom (by decide) hAr k]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hSlot, hDom⟩, hR⟩

theorem qa_fmpzPolyBufAt_unpack {p : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyBufAt p n ws) d ⋆ R) m) :
    ∃ cPtr : BitVec 64, n ≤ ws.length ∧ ws.length < 2 ^ 58 ∧
      (∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * ws.length) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨⟨cPtr, hle, hlt, hsep⟩, hdom⟩, hR⟩ := sep_iff.mp hm
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 cPtr ws) m1 := fperm% hsep
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h0
  have hHr : region p 24 mH := qa_cells3_to_region24 hH
  have hAr : region cPtr (8 * ws.length) mA := array64_to_region (qa_mul8_le64 hlt) hA
  have hdEq : ∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * ws.length) k := fun k => by
    rw [← hdom k, ← huHA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hHr k, region_to_memDom (qa_mul8_le64 hlt) hAr k]
  exact ⟨cPtr, hle, hlt, hdEq, fperm% (sep_iff.mpr ⟨m1, m2, hu, hd, hsep, hR⟩)⟩

theorem qa_pack_qqbarIsoAt_withDom {st : PoolState} {p cPtr : BitVec 64}
    {P : FmpzPoly} {ws : List (BitVec 64)} {enc : AcbVal} {z0 : CComplex}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hNorm : zPolyIsNormal P) (hPne : P ≠ []) (hle : P.length ≤ ws.length)
    (hlt : ws.length < 2 ^ 58) (hden : BigIntListDenotes st (ws.take P.length) P)
    (hRoot : evalZPolyC P z0 = (0, 0)) (hCont : enc.contains z0)
    (hUni : ∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = z0)
    (hdP : ∀ k, dP k ↔ inRange p 24 k ∨ inRange cPtr (8 * ws.length) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆
      AcbAt st (p + 24#64) enc ⋆ R) m) :
    (WithDom (QqbarIsoAt st p P z0) (fun k => dP k ∨ inRange (p + 24#64) 80 k) ⋆ R) m := by
  have h0 : (((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆
      AcbAt st (p + 24#64) enc) ⋆ R) m := fperm% hm
  obtain ⟨m1, m2, hu, hd, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨mP, mA, huPA, hdPA, hPsep, hAcb⟩ := sep_iff.mp h1
  have htl : (ws.take P.length).length = P.length := by simp [hle]
  have hsum : (ws.take P.length).length + (ws.drop P.length).length = ws.length := by
    rw [← List.length_append, List.take_append_drop]
  have hPsep' : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ((ws.take P.length).length + (ws.drop P.length).length)) ⋆
      array64 cPtr (ws.take P.length ++ ws.drop P.length)) mP := by
    rw [hsum, List.take_append_drop]; exact hPsep
  have hDomP : MemDom dP mP := fun k => by
    rw [hdP k, ← hsum]; exact qa_fmpzPolyAt_memDom (hsum.symm ▸ hlt) hPsep' k
  have hDomA : MemDom (inRange (p + 24#64) 80) mA := qa_acbAt_memDom hAcb
  have hIso : QqbarIsoAt st p P z0 m1 :=
    ⟨enc, hPne, hRoot, hCont, hUni,
      sep_iff.mpr ⟨mP, mA, huPA, hdPA,
        ⟨hNorm, cPtr, ws.take P.length, ws.drop P.length, htl,
          hsum.symm ▸ hlt, hden, hPsep'⟩, hAcb⟩⟩
  have hDom : MemDom (fun k => dP k ∨ inRange (p + 24#64) 80 k) m1 := fun k => by
    rw [← huPA, union_eq, mem_union_iff, hDomP k, hDomA k]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hIso, hDom⟩, hR⟩

theorem qa_conserves_sub_step {ar0 ar1 ar2 : ArenaState}
    {d0 dRest dSlot dSlot' : BitVec 64 → Prop}
    (hExt01 : ar0.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC01 : ar0.Conserves ar1 d0 (fun k => dRest k ∨ dSlot k))
    (hC12 : ar1.Conserves ar2 dSlot dSlot') :
    ar0.Conserves ar2 d0 (fun k => dRest k ∨ dSlot' k) := by
  have hC12' : ar1.Conserves ar2 (fun k => dRest k ∨ dSlot k) (fun k => dRest k ∨ dSlot' k) := by
    intro k; simp only [or_assoc, ← hC12 k]
  exact ArenaState.Conserves.trans hExt01 hExt12 hwf2 hC01 hC12'

theorem qa_conserves_rhs_iff {ar0 ar1 : ArenaState} {d0 d1 d2 : BitVec 64 → Prop}
    (hc : ar0.Conserves ar1 d0 d1) (hiff : ∀ k, d1 k ↔ d2 k) :
    ar0.Conserves ar1 d0 d2 := fun k => by rw [← hiff k]; exact hc k

theorem qa_qqbarCtx_release_frame {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar0 ar1 : ArenaState} {dDead : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf1 : ar1.Wf) (hExt : ar0.clearRetired.Extends ar1)
    (hCons : ar0.clearRetired.Conserves ar1 (fun _ => False) dDead)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
      MemDom dDead ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 scrPtr scrCap ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (fperm% hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆ _) m)
  have hcov : ∀ k, (dDead k ∨ ar1.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) k := fun k => by
    have hc := hCons k; unfold ArenaState.Delta ArenaState.clearRetired at hc
    simp only [false_or] at hc; exact hc
  obtain ⟨hs, mRel⟩ := flintPolyCtxPtrs_release_frame (ctx := polyPtr) (pool := poolPtr)
    (arena := arenaPtr) (ar0 := ar0) (arF := ar1) hwf1 hExt.1 hExt.2.1 hExt.2.2.1 hcov
    (fperm% [FlintPolyCtxPtrs] hu :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar1 ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
         region scrPtr scrCap ⋆ R)) m)
  exact ⟨hs, qqbarCtxPtrs_pack h1 h2 h3 (fperm% [FlintPolyCtxPtrs] mRel :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar0 ⋆ region scrPtr scrCap ⋆ _) _)⟩

theorem qa_qqbarCtx_enter_frame {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ R) m) :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆
     MemDom ar.retired ⋆ R) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack hm
  have hE := flintPolyCtxPtrs_enter_frame (fperm% [FlintPolyCtxPtrs] hu :
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆ _) m)
  exact fperm% (qqbarCtxPtrs_pack h1 h2 h3 (fperm% [FlintPolyCtxPtrs] hE :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar.clearRetired ⋆ region scrPtr scrCap ⋆ (MemDom ar.retired ⋆ R)) m))

theorem qa_region_to_array64_sep (n : Nat) (p : BitVec 64) (hlt : n < 2 ^ 58)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 p ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨ws, hlen, harr⟩ := region_to_array64 (k := n) (qa_mul8_le64 hlt) h1
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, harr, h2⟩⟩

theorem qa_array64_to_region_sep {p : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hlt : ws.length < 2 ^ 58)
    (hm : (array64 p ws ⋆ R) m) : (region p (8 * ws.length) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, array64_to_region (qa_mul8_le64 hlt) h1, h2⟩

theorem qa_fmpzPolyBufAt_pack_atCap {st : PoolState} {p cPtr : BitVec 64}
    {P : FmpzPoly} {hs : List (BitVec 64)} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNorm : zPolyIsNormal P) (hlen : hs.length = P.length) (hlt : P.length < 2 ^ 58)
    (hden : BigIntListDenotes st hs P)
    (hd : ∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * P.length) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.length) ⋆ array64 cPtr hs ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st p P P.length) d ⋆ R) m := by
  exact q_fmpzPolyAtCap_withDom_pack (st := st) (p := p) (cPtr := cPtr) (P := P) (hs := hs)
    (tail := []) (alloc := P.length) (d := d) (m := m) hNorm hlen (by simp [hlen]) hlt hden hd
    (by rw [List.append_nil]; exact hm)

/-! ## Fn 15: `qqbar_roots_fmpq_poly` -/

theorem qa_bigIntListDenotes_take_set {st : PoolState} {ws : List (BitVec 64)}
    {cs : FmpzPoly} {i : Nat} {h : BitVec 64}
    (hi : i < cs.length) (hw : i < ws.length)
    (hprev : BigIntListDenotes st (ws.take i) (cs.take i))
    (hcur : BigInt.Denotes st h (cs[i]'hi)) :
    BigIntListDenotes st ((ws.set i h).take (i + 1)) (cs.take (i + 1)) := by
  have h1 : (ws.set i h).take (i + 1) = ws.take i ++ [h] := by
    rw [List.take_succ_eq_append_getElem ((List.length_set ..).symm ▸ hw), List.getElem_set_self]
    have htakeEq : (ws.set i h).take i = ws.take i := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp only [List.getElem_take, List.getElem_set]
      have hne : i ≠ k :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le (List.length_take ▸ hk1) (Nat.min_le_left _ _))
      simp [hne]
    rw [htakeEq]
  have h2 : cs.take (i + 1) = cs.take i ++ [cs[i]'hi] := List.take_succ_eq_append_getElem hi
  rw [h1, h2]
  exact BigIntListDenotes.append hprev ⟨hcur, trivial⟩

theorem qa_perm_append_drop {α : Type _} {l dropped kept : List α} {x : α}
    (h : List.Perm l (dropped ++ kept)) :
    List.Perm (l ++ [x]) ((dropped ++ [x]) ++ kept) := by
  have h1 : List.Perm (l ++ [x]) ((dropped ++ kept) ++ [x]) := h.append_right [x]
  have h2 : List.Perm (kept ++ [x]) ([x] ++ kept) := List.perm_append_comm
  have h3 : List.Perm (dropped ++ (kept ++ [x])) (dropped ++ ([x] ++ kept)) :=
    List.Perm.append_left dropped h2
  simpa only [List.append_assoc] using h1.trans (by simpa only [List.append_assoc] using h3)

theorem qa_perm_append_keep {α : Type _} {l dropped kept : List α} {x : α}
    (h : List.Perm l (dropped ++ kept)) :
    List.Perm (l ++ [x]) (dropped ++ (kept ++ [x])) := by
  simpa only [List.append_assoc] using h.append_right [x]

theorem qa_acb_set_shift_call {rs : List Ty} {Γ : Env}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    {st : PoolState} {boxes : BitVec 64} {keptBoxes : List AcbVal} {allBoxes : List AcbVal}
    {mIdx kIdx d : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [] → Expr Val Cont rs}
    (hwf : st.Wf) (hmLen : keptBoxes.length = mIdx) (hmk : mIdx ≤ kIdx) (hkd : kIdx < d)
    (halLen : allBoxes.length = d)
    (hm : (AcbArrayAt st boxes keptBoxes ⋆
      AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * mIdx)) (kIdx - mIdx) ⋆
      AcbAt st (boxes + BitVec.ofNat 64 (80 * kIdx)) (allBoxes[kIdx]'(halLen.symm ▸ hkd)) ⋆ R) m)
    (hK : ∀ m' : Mem 64,
      (AcbArrayAt st boxes (keptBoxes ++ [allBoxes[kIdx]'(halLen.symm ▸ hkd)]) ⋆
       AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (mIdx + 1))) (kIdx - mIdx) ⋆ R) m' →
        wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var (boxes + BitVec.ofNat 64 (80 * mIdx)),
       Arg.var (boxes + BitVec.ofNat 64 (80 * kIdx)), ()) k) m := by
  have hkdB : kIdx < allBoxes.length := halLen.symm ▸ hkd
  by_cases heq : mIdx = kIdx
  · subst heq
    rw [Nat.sub_self] at hm; unfold AcbSlotsAt at hm
    refine wp_call_spec hAcbSet (Or.inr ?_); dsimp only [vals, Arg.val]
    refine ⟨st, allBoxes[mIdx]'hkdB, _, rfl, hwf, by fperm hm, fun m' hm' => ?_⟩
    have hApp := (acbArrayAt_append_one (st := st) (vs := keptBoxes)
      (v := allBoxes[mIdx]'hkdB) (p := boxes) (R := R) (m := m')).mp
      (by rw [hmLen]; exact fperm% hm')
    exact hK m' (by rw [Nat.sub_self]; unfold AcbSlotsAt; exact fperm% hApp)
  · have hlt : mIdx < kIdx := Nat.lt_of_le_of_ne hmk heq
    have hsubPos : 1 ≤ kIdx - mIdx := Nat.sub_pos_of_lt hlt
    have hsl : AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * mIdx)) (kIdx - mIdx) =
        (AcbSlot (boxes + BitVec.ofNat 64 (80 * mIdx)) ⋆
         AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (mIdx + 1))) (kIdx - mIdx - 1)) := by
      have hn : kIdx - mIdx = (kIdx - mIdx - 1) + 1 := (Nat.sub_add_cancel hsubPos).symm
      conv => lhs; rw [hn]
      change AcbSlot (boxes + BitVec.ofNat 64 (80 * mIdx)) ⋆
        AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * mIdx) + 80#64) (kIdx - mIdx - 1) = _
      rw [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
        ← BitVec.ofNat_add, Nat.mul_succ]
    rw [hsl] at hm
    refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
    refine ⟨st, allBoxes[kIdx]'hkdB, _, hwf, by fperm hm, fun m' hm' => ?_⟩
    have hApp := (acbArrayAt_append_one (st := st) (vs := keptBoxes)
      (v := allBoxes[kIdx]'hkdB) (p := boxes)
      (R := AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (mIdx + 1))) (kIdx - mIdx - 1) ⋆
        AcbAt st (boxes + BitVec.ofNat 64 (80 * kIdx)) (allBoxes[kIdx]'hkdB) ⋆ R)
      (m := m')).mp (by rw [hmLen]; exact fperm% hm')
    fsep_apply [q_acbAt_to_slot] at hApp
    have hSlMerge := (acbSlotsAt_append (p := boxes + BitVec.ofNat 64 (80 * (mIdx + 1)))
      (n1 := kIdx - mIdx - 1) (n2 := 1)
      (R := AcbArrayAt st boxes (keptBoxes ++ [allBoxes[kIdx]'hkdB]) ⋆ R) (m := m')).mp (by
        have ha : boxes + BitVec.ofNat 64 (80 * (mIdx + 1)) +
          BitVec.ofNat 64 (80 * (kIdx - mIdx - 1)) =
            boxes + BitVec.ofNat 64 (80 * kIdx) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
          rw [← Nat.mul_add, Nat.sub_sub, Nat.add_sub_cancel' hlt]
        rw [ha]; simp only [AcbSlotsAt]; exact fperm% hApp)
    rw [Nat.sub_add_cancel hsubPos] at hSlMerge
    exact hK m' (fperm% hSlMerge)

theorem qa_qqbarEmptySlot_to_buf {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarEmptySlot p ⋆ R) m) :
    (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hE, hR⟩ := sep_iff.mp hm
  unfold QqbarEmptySlot at hE
  obtain ⟨mP, mA, huPA, hdPA, ⟨cPtr, hcP⟩, hAcb⟩ := sep_iff.mp hE
  have hPr : region p 24 mP := qa_cells3_to_region24 hcP
  have hBuf : WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) mP :=
    ⟨⟨cPtr, Nat.zero_le _, by decide, by simp only [array64]; exact fperm% hcP⟩,
      region_to_memDom (by decide) hPr⟩
  have h1 : (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64)) m1 :=
    sep_iff.mpr ⟨mP, mA, huPA, hdPA, hBuf, hAcb⟩
  exact fperm% (sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR⟩)

theorem qa_withDom_sep_split {P Q R : Mem 64 → Prop} {d : BitVec 64 → Prop} {m : Mem 64}
    (hm : (WithDom (P ⋆ Q) d ⋆ R) m) :
    ∃ dP dQ : BitVec 64 → Prop,
      (WithDom P dP ⋆ WithDom Q dQ ⋆ R) m ∧ ∀ k, d k ↔ dP k ∨ dQ k := by
  obtain ⟨m1, m2, hu12, hd12, ⟨hPQ, hdom⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨mP, mQ, huPQ, hdPQ, hP, hQ⟩ := sep_iff.mp hPQ
  refine ⟨fun k => k ∈ mP, fun k => k ∈ mQ, ?_, fun k => ?_⟩
  · have h1 : (WithDom P (fun k => k ∈ mP) ⋆ WithDom Q (fun k => k ∈ mQ)) m1 :=
      sep_iff.mpr ⟨mP, mQ, huPQ, hdPQ, ⟨hP, fun _ => Iff.rfl⟩, ⟨hQ, fun _ => Iff.rfl⟩⟩
    exact fperm% (sep_iff.mpr ⟨m1, m2, hu12, hd12, h1, hR⟩)
  · rw [← hdom k, ← huPQ, union_eq, mem_union_iff]

theorem qa_qqbarIsoArrayAt_split_adj_eq {st : PoolState} (rs : List (FmpzPoly × CComplex))
    (p : BitVec 64) (i : Nat) (hi : i + 1 < rs.length) :
    QqbarIsoArrayAt st p rs =
      (QqbarIsoArrayAt st p (rs.take i) ⋆
       ((QqbarIsoAt st (p + BitVec.ofNat 64 (104 * i)) (rs[i]'(Nat.lt_of_succ_lt hi)).1
         (rs[i]'(Nat.lt_of_succ_lt hi)).2 ⋆
         QqbarIsoAt st (p + BitVec.ofNat 64 (104 * i) + 104#64) (rs[i + 1]'hi).1 (rs[i + 1]'hi).2) ⋆
        QqbarIsoArrayAt st (p + BitVec.ofNat 64 (104 * (i + 2))) (rs.drop (i + 2)))) := by
  funext m; apply propext
  have h := qqbarIsoArrayAt_split_adj (st := st) rs p i hi (R := emp) (m := m)
  have h104 : p + BitVec.ofNat 64 (104 * (i + 1)) = p + BitVec.ofNat 64 (104 * i) + 104#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  rw [h104] at h
  exact ⟨fun hm => fperm% (h.mp (fperm% hm)), fun hm => fperm% (h.mpr (fperm% hm))⟩

theorem qa_append_iso_withDom {st : PoolState} {p : BitVec 64}
    {rs : List (FmpzPoly × CComplex)} {r : FmpzPoly × CComplex}
    {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarIsoArrayAt st p rs) d1 ⋆
      WithDom (QqbarIsoAt st (p + BitVec.ofNat 64 (104 * rs.length)) r.1 r.2) d2 ⋆ R) m) :
    (WithDom (QqbarIsoArrayAt st p (rs ++ [r])) (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have hP1 := qa_withDom_sep_pack hm
  exact sep_mono (fun m0 ⟨h1, h2⟩ => ⟨fperm%
    ((qqbarIsoArrayAt_append_one rs p r (R := emp) (m := m0)).mp (fperm% h1)), h2⟩) hP1


/-! ## Factored Phase Helpers for `qqbar_roots_fmpq_poly` -/

@[expose] def QaRootsPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr pPtr : BitVec 64)
    (scrCap cap : Nat) (st : PoolState) (ar : ArenaState) (P : FmpqPoly)
    (dRoots : BitVec 64 → Prop) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRoots' : BitVec 64 → Prop)
    (m' : Mem 64),
    st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRoots dRoots' →
    (cnt ≠ qqbarErrCount →
      ∀ roots : List (FmpzPoly × CComplex),
        P ≠ [] → roots.length = cnt.toNat → cnt.toNat ≤ cap →
        ComplexRootsCert P roots →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
         WithDom (QqbarIsoArrayAt st' rootsPtr roots ⋆
           QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * cnt.toNat)) (cap - cnt.toNat))
           dRoots' ⋆
         FmpqPolyAt st' pPtr P ⋆ R) m' → Q (cnt, ()) m') ∧
    (cnt = qqbarErrCount →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
       WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots' ⋆
       FmpqPolyAt st' pPtr P ⋆ R) m' → Q (qqbarErrCount, ()) m')

@[expose] def qaSortRootsExpr (ctxPtr arbPtr rootsPtr dBv : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var (dBv), ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst) (Expr.group (sig := [[i64]]) (fun Js_1 =>
    Blocks.cons (fun p_2 => Expr.group (sig := [[]]) (fun _Js_2 => Blocks.cons (fun _p_3 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
      args := (Arg.var p_2.fst, Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_2.fst, Arg.imm 104,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p_2.fst, Arg.imm 1,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_3.fst, Arg.imm 104,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p_4.fst,
      ()) } fun p_5 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_cmp_root_order" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.var p_5.fst, ()) fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_6 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var p_6.fst, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p_2.fst, Arg.imm 1,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 104,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_2.fst, Arg.imm 104,
      ()) } fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p_7.fst,
      ()) } fun p_8 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_swap_elem" (Arg.var arbPtr,
    Arg.var p.fst, Arg.var p_8.fst, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 18446744073709551615, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p_2.fst, Arg.imm 1,
      ()) } fun p =>
    Expr.jump Js_1.fst (Arg.var p.fst, ()))) (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.var p.fst, ())) (Expr.ret (Arg.var (dBv), ()))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 1, ())

theorem qa_sort_roots_wp {Γ : Env}
    (hCmpOrd : Γ.Has "qqbar_cmp_root_order" qqbarCmpRootOrderSpec)
    (hSwap : Γ.Has "qqbar_swap_elem" qqbarSwapElemSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr pPtr : BitVec 64}
    {scrCap cap d : Nat} {st st12 : PoolState} {ar ar12 : ArenaState}
    {P : FmpqPoly} {allRoots0 : List (FmpzPoly × CComplex)}
    {dRoots dRoots12 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mS0 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hPne : P ≠ []) (hd1 : 1 ≤ d) (hdCap : d ≤ cap) (hcapLt : cap < 2 ^ 54)
    (hdBv : (BitVec.ofNat 64 d).toNat = d)
    (hallLen0 : allRoots0.length = d) (hCert0 : ComplexRootsCert P allRoots0)
    (hwf12 : st12.Wf) (hExt012 : st.Extends st12)
    (har12 : ar12.Wf) (hExtAr012 : ar.Extends ar12)
    (hCons012 : ar.Conserves ar12 dRoots dRoots12)
    (hmR : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st12 ar12 scrPtr scrCap ⋆
      WithDom (QqbarIsoArrayAt st12 rootsPtr allRoots0 ⋆
        QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d)) dRoots12 ⋆
      FmpqPolyAt st12 pPtr P ⋆ R) mS0)
    (hQ : QaRootsPost ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr pPtr
      scrCap cap st ar P dRoots R Q) :
    wp Γ Q X (qaSortRootsExpr ctxPtr arbPtr rootsPtr (BitVec.ofNat 64 d)) mS0 := by
  let sortHeap (stX : PoolState) (rsX : List (FmpzPoly × CComplex)) : Mem 64 → Prop :=
    QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar12 scrPtr scrCap ⋆
    WithDom (QqbarIsoArrayAt stX rootsPtr rsX ⋆
      QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d)) dRoots12 ⋆
    FmpqPolyAt stX pPtr P ⋆ R
  unfold qaSortRootsExpr
  refine wp_loop_vars1 (fun idx => d - idx.toNat) (fun idx mIdx =>
    ∃ (stS : PoolState) (rsS : List (FmpzPoly × CComplex)),
      1 ≤ idx.toNat ∧ idx.toNat ≤ d ∧ rsS.length = d ∧
      ComplexRootsCert P rsS ∧ stS.Wf ∧ st.Extends stS ∧ sortHeap stS rsS mIdx) ?_ ?_
  · rintro _ idx mIdx hBackIdx ⟨stS, rsS, hidx1, hidxLe, hrsLen, hCertS, hwfS, hExt0S, hmIdx⟩
    fguard_split hidxLt hidxGe; rotate_left
    · have hdNeErr : BitVec.ofNat 64 d ≠ qqbarErrCount := by
        intro h0; have := congrArg BitVec.toNat h0
        rw [hdBv] at this; unfold qqbarErrCount at this
        exact Nat.ne_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hdCap hcapLt) (by decide)) this
      fsteps_straight
      exact (hQ (BitVec.ofNat 64 d) stS ar12 dRoots12 mIdx hwfS hExt0S har12
        hExtAr012 hCons012).1 hdNeErr rsS hPne (by rw [hdBv]; exact hrsLen)
        (by rw [hdBv]; exact hdCap) hCertS (by rw [hdBv]; exact fperm% [sortHeap] hmIdx)
    have hidxNat : idx.toNat < d := by rw [hdBv] at hidxLt; exact hidxLt
    refine wp_loop_vars1 (fun j => j.toNat) (fun j mJ =>
      ∃ (stJ : PoolState) (rsJ : List (FmpzPoly × CComplex)),
        j.toNat ≤ idx.toNat ∧ rsJ.length = d ∧
        ComplexRootsCert P rsJ ∧ stJ.Wf ∧ st.Extends stJ ∧ sortHeap stJ rsJ mJ) ?_ ?_
    · rintro _ j mJ hBackJ ⟨stJ, rsJ, hjLe, hrsJLen, hCertJ, hwfJ, hExt0J, hmJ⟩
      refine wp_join0 (fun mExJ =>
        ∃ (stE : PoolState) (rsE : List (FmpzPoly × CComplex)),
          rsE.length = d ∧ ComplexRootsCert P rsE ∧ stE.Wf ∧ st.Extends stE ∧
          sortHeap stE rsE mExJ) ?_ ?_
      · rintro _ mExJ ⟨stE, rsE, hrsELen, hCertE, hwfE, hExt0E, hmExJ⟩
        have hidx1' := qa_add1_lt54 (Nat.le_trans hidxLe hdCap) hcapLt
        fsteps_straight
        exact hBackIdx (idx + 1#64) mExJ (hidx1' ▸ qa_sub_succ_lt hidxNat)
          ⟨stE, rsE, hidx1' ▸ Nat.le_add_left 1 _, hidx1' ▸ hidxNat,
           hrsELen, hCertE, hwfE, hExt0E, hmExJ⟩
      · intro _ hJ24
        fguard_split hjGt0 hjEq0; rotate_left
        · fsteps_straight; exact hJ24 mJ ⟨stJ, rsJ, hrsJLen, hCertJ, hwfJ, hExt0J, hmJ⟩
        have hjPos : 0 < j.toNat := hjGt0
        have hjLtD : j.toNat < d := Nat.lt_of_le_of_lt hjLe hidxNat
        have hjLt54 : j.toNat < 2 ^ 54 :=
          Nat.lt_trans hjLtD (Nat.lt_of_le_of_lt hdCap hcapLt)
        have hj1Lt : j.toNat - 1 + 1 < rsJ.length :=
          (Nat.sub_add_cancel hjPos).symm ▸ hrsJLen.symm ▸ hjLtD
        have hjm1Lt : j.toNat - 1 < rsJ.length := Nat.lt_of_succ_lt hj1Lt
        have hjm1 : (j - 1) * 104 = BitVec.ofNat 64 (104 * (j.toNat - 1)) :=
          qa_bv64_sub_mul_const (a := j) (b := 1#64) (c := 104)
            hjPos (qa_mul104_lt64 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjLt54)) (by decide)
        have hj104 : j * 104 = BitVec.ofNat 64 (104 * j.toNat) :=
          qa_bv64_mul_const (x := j) (c := 104) (qa_mul104_lt64 hjLt54) (by decide)
        obtain ⟨dArrJ, dTailJ, hmJ1, hdJ⟩ := qa_withDom_sep_split (by fperm [sortHeap] hmJ :
          (WithDom (QqbarIsoArrayAt stJ rootsPtr rsJ ⋆
            QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d)) dRoots12 ⋆ _) mJ)
        have hAdj := qa_qqbarIsoArrayAt_split_adj_eq (st := stJ) rsJ rootsPtr (j.toNat - 1) hj1Lt
        have hStepJ : rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1)) + 104#64 =
            rootsPtr + BitVec.ofNat 64 (104 * j.toNat) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hjPos]
        rw [hAdj, hStepJ] at hmJ1
        obtain ⟨dPre, dMidPost, hmJ2, hdA1⟩ := qa_withDom_sep_split (by fperm hmJ1 :
          (WithDom (QqbarIsoArrayAt stJ rootsPtr (rsJ.take (j.toNat - 1)) ⋆ _) dArrJ ⋆ _) mJ)
        obtain ⟨dPairJ, dPost, hmJ3, hdA2⟩ := qa_withDom_sep_split (by fperm hmJ2 :
          (WithDom ((QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1)))
            (rsJ[j.toNat - 1]'hjm1Lt).1 (rsJ[j.toNat - 1]'hjm1Lt).2 ⋆
            QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * j.toNat))
            (rsJ[j.toNat - 1 + 1]'hj1Lt).1 (rsJ[j.toNat - 1 + 1]'hj1Lt).2) ⋆ _) dMidPost ⋆ _) mJ)
        obtain ⟨dX1, dX2, hmJ4, hdPair12⟩ := qa_withDom_sep_split (by fperm hmJ3 :
          (WithDom (QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1))) _ _ ⋆
            QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * j.toNat)) _ _) dPairJ ⋆ _) mJ)
        have hnePair : rootsPtr + BitVec.ofNat 64 (104 * j.toNat) ≠
            rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1)) := by
          have h1 := withDom_elim (by fperm hmJ4 :
            (WithDom (QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * j.toNat)) _ _) dX2 ⋆ _) mJ)
          have h2 := withDom_elim (by fperm h1 :
            (WithDom (QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1))) _ _)
              dX1 ⋆ _) mJ)
          exact qa_qqbarIso_ne_of_sep (by fperm h2 :
            (QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * j.toNat)) _ _ ⋆
             QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1))) _ _ ⋆ _) mJ)
        fsteps_straight; rw [hj104, hjm1]
        refine wp_call_spec hCmpOrd ?_; dsimp only [vals, Arg.val]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, stJ, ar12,
          (rsJ[j.toNat - 1 + 1]'hj1Lt).1, (rsJ[j.toNat - 1]'hjm1Lt).1,
          (rsJ[j.toNat - 1 + 1]'hj1Lt).2, (rsJ[j.toNat - 1]'hjm1Lt).2,
          dX2, dX1, _, hwfJ, har12,
          by unfold QqbarCmpPairDom; simp only [hnePair, ↓reduceIte]; exact fperm% hmJ4,
          fun rcC stC mC hwfC hExtJC _ hmC => ?_⟩
        unfold QqbarCmpPairDom at hmC; simp only [hnePair, ↓reduceIte] at hmC
        have hExt0C := PoolState.Extends.trans hExt0J hExtJC
        fsep_apply! [qa_withDom_isoArr_mono hExtJC, FmpqPolyAt.mono hExtJC] at hmC
        have hPairPack := qa_withDom_iff (fun k => (hdPair12 k).symm)
          (qa_withDom_sep_pack (fperm% hmC :
            (WithDom (QqbarIsoAt stC (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1))) _ _) dX1 ⋆
             WithDom (QqbarIsoAt stC (rootsPtr + BitVec.ofNat 64 (104 * j.toNat)) _ _) dX2 ⋆ _) mC))
        let repackSame : ∀ {mX : Mem 64},
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stC ar12 scrPtr scrCap ⋆
             WithDom (QqbarIsoArrayAt stC rootsPtr (rsJ.take (j.toNat - 1))) dPre ⋆
             WithDom (QqbarIsoAt stC (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1)))
               (rsJ[j.toNat - 1]'hjm1Lt).1 (rsJ[j.toNat - 1]'hjm1Lt).2 ⋆
               QqbarIsoAt stC (rootsPtr + BitVec.ofNat 64 (104 * j.toNat))
               (rsJ[j.toNat - 1 + 1]'hj1Lt).1 (rsJ[j.toNat - 1 + 1]'hj1Lt).2) dPairJ ⋆
             WithDom (QqbarIsoArrayAt stC (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1 + 2)))
               (rsJ.drop (j.toNat - 1 + 2))) dPost ⋆
             WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d)) dTailJ ⋆
             FmpqPolyAt stC pPtr P ⋆ R) mX → sortHeap stC rsJ mX := fun {mX} hmX => by
          have h1 := qa_withDom_iff (fun k => (hdA2 k).symm)
            (qa_withDom_sep_pack (fperm% hmX : (WithDom _ dPairJ ⋆ WithDom _ dPost ⋆ _) mX))
          have h2 := qa_withDom_iff (fun k => (hdA1 k).symm)
            (qa_withDom_sep_pack (fperm% h1 : (WithDom _ dPre ⋆ WithDom _ dMidPost ⋆ _) mX))
          have h3 := sep_mono (P := WithDom _ dArrJ)
            (P' := WithDom (QqbarIsoArrayAt stC rootsPtr rsJ) dArrJ)
            (fun _ ⟨hm1, hd1⟩ => ⟨by
              rw [qa_qqbarIsoArrayAt_split_adj_eq (st := stC) rsJ rootsPtr (j.toNat - 1) hj1Lt,
                hStepJ]
              exact fperm% hm1, hd1⟩) h2
          have hAll := qa_withDom_iff (fun k => (hdJ k).symm)
            (qa_withDom_sep_pack (fperm% h3 : (WithDom _ dArrJ ⋆ WithDom _ dTailJ ⋆ _) mX))
          exact fperm% [sortHeap] hAll
        fguard_split hcmpNeg hcmpGe0; rotate_left
        · fsteps_straight
          exact hJ24 mC ⟨stC, rsJ, hrsJLen, hCertJ, hwfC, hExt0C, repackSame (fperm% hPairPack)⟩
        -- Call `qqbar_swap_elem(ac, &roots_out[j - 1], &roots_out[j])`
        have hArbC := qqbarCtxPtrs_to_arbCtx (fperm% hPairPack :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stC ar12 scrPtr scrCap ⋆ _) mC)
        fsteps_straight; rw [hjm1, hj104]
        refine wp_call_spec hSwap ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr, scrCap, stC,
          (rsJ[j.toNat - 1]'hjm1Lt).1, (rsJ[j.toNat - 1 + 1]'hj1Lt).1,
          (rsJ[j.toNat - 1]'hjm1Lt).2, (rsJ[j.toNat - 1 + 1]'hj1Lt).2,
          dPairJ, _, hwfC, by fperm hArbC, fun rcSw mSw _ => ⟨?_, ?_⟩⟩
        · rintro rfl hmSw
          have hctxSw := qqbarCtxPtrs_of_arbCtx (by fperm hmSw)
          let aEl := rsJ[j.toNat - 1]'hjm1Lt
          let bEl := rsJ[j.toNat - 1 + 1]'hj1Lt
          let rsSw := rsJ.take (j.toNat - 1) ++ [bEl, aEl] ++ rsJ.drop (j.toNat - 1 + 2)
          have hPermSw : List.Perm rsJ rsSw := qa_list_swap_adj_perm rsJ hj1Lt
          have hSwLen : rsSw.length = d := hPermSw.length_eq.symm.trans hrsJLen
          have hSwEqJ : rsSw.length = rsJ.length := hPermSw.length_eq.symm
          have hCertSw : ComplexRootsCert P rsSw := complexRootsCert_of_perm hPermSw hCertJ
          have h1 := qa_withDom_iff (fun k => (hdA2 k).symm)
            (qa_withDom_sep_pack (fperm% hctxSw : (WithDom _ dPairJ ⋆ WithDom _ dPost ⋆ _) mSw))
          have h2 := qa_withDom_iff (fun k => (hdA1 k).symm)
            (qa_withDom_sep_pack (fperm% h1 : (WithDom _ dPre ⋆ WithDom _ dMidPost ⋆ _) mSw))
          have h3 := sep_mono (P := WithDom _ dArrJ)
            (P' := WithDom (QqbarIsoArrayAt stC rootsPtr rsSw) dArrJ)
            (fun _ ⟨hm1, hd1⟩ => ⟨by
              have htkL : (rsJ.take (j.toNat - 1)).length = j.toNat - 1 :=
                List.length_take_of_le (Nat.le_of_lt hjm1Lt)
              have hll : (rsJ.take (j.toNat - 1) ++ [bEl, aEl]).length = j.toNat - 1 + 2 := by
                rw [List.length_append, htkL]; rfl
              have hSplitSw := qa_qqbarIsoArrayAt_split_adj_eq (st := stC) rsSw rootsPtr
                (j.toNat - 1) (hSwEqJ.symm ▸ hj1Lt)
              have htk : rsSw.take (j.toNat - 1) = rsJ.take (j.toNat - 1) := by
                dsimp only [rsSw]
                rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq htkL.symm),
                  List.take_take, Nat.min_self]
              have hdp : rsSw.drop (j.toNat - 1 + 2) = rsJ.drop (j.toNat - 1 + 2) := by
                dsimp only [rsSw]
                rw [List.drop_append, hll, Nat.sub_self, List.drop_zero,
                  List.drop_eq_nil_of_le (Nat.le_of_eq hll), List.nil_append]
              have hge1 : rsSw[j.toNat - 1]'(hSwEqJ.symm ▸ hjm1Lt) = bEl := by
                dsimp only [rsSw]
                rw [List.getElem_append_left (hll.symm ▸ Nat.lt_add_of_pos_right (by decide)),
                  List.getElem_append_right (Nat.le_of_eq htkL)]
                simp only [htkL, Nat.sub_self, List.getElem_cons_zero]
              have hge2 : rsSw[j.toNat - 1 + 1]'(hSwEqJ.symm ▸ hj1Lt) = aEl := by
                dsimp only [rsSw]
                rw [List.getElem_append_left (hll.symm ▸ Nat.add_lt_add_left (by decide) _),
                  List.getElem_append_right (htkL.symm ▸ Nat.le_succ _)]
                simp only [htkL, Nat.add_sub_cancel_left, List.getElem_cons_succ,
                  List.getElem_cons_zero]
              rw [hSplitSw, htk, hdp, hge1, hge2, hStepJ]; exact fperm% hm1, hd1⟩) h2
          have hSwArr := qa_withDom_iff (fun k => (hdJ k).symm)
            (qa_withDom_sep_pack (fperm% h3 : (WithDom _ dArrJ ⋆ WithDom _ dTailJ ⋆ _) mSw))
          fguard
          have hjm1ToNat : (j - 1#64).toNat = j.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le
              (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ j.toNat from hjPos))]; rfl
          fsteps_straight
          exact hBackJ (j - 1#64) mSw (hjm1ToNat.symm ▸ Nat.sub_lt hjPos (by decide))
            ⟨stC, rsSw, hjm1ToNat.symm ▸ Nat.le_trans (Nat.sub_le _ _) hjLe, hSwLen, hCertSw,
             hwfC, hExt0C, fperm% [sortHeap] hSwArr⟩
        · rintro rfl hmSw
          have hctxSw := qqbarCtxPtrs_of_arbCtx (by fperm hmSw)
          have hAllBack := repackSame (fperm% hctxSw)
          have hAny := qa_qqbarIsoTail_to_anySlots (hrsJLen.symm ▸ hdCap)
            (by dsimp only [sortHeap] at hAllBack; rw [← hrsJLen] at hAllBack
                exact fperm% hAllBack :
              (WithDom (QqbarIsoArrayAt stC rootsPtr rsJ ⋆
                QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * rsJ.length))
                  (cap - rsJ.length)) dRoots12 ⋆ _) mSw)
          fguard; fsteps_straight
          exact (hQ qqbarErrCount stC ar12 dRoots12 mSw hwfC hExt0C har12
            hExtAr012 hCons012).2 rfl (fperm% hAny)
    · intro _ hJ; fsteps_straight
      exact hJ idx mIdx ⟨stS, rsS, Nat.le_refl _, hrsLen, hCertS, hwfS, hExt0S, hmIdx⟩
  · intro _ hJ; fsteps_straight
    exact hJ 1#64 mS0 ⟨st12, allRoots0, by decide, hd1, hallLen0, hCert0,
      hwf12, hExt012, fperm% [sortHeap] hmR⟩

@[expose] def qaInitComplexElemExpr {rs : List Ty}
    (ctxPtr arenaPtr pbuf boxes slotPtr iL k plenBv : BitVec 64)
    (JBackK : Cont [i64, i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64]]) (fun _Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var k, Arg.imm 1,
      ()) } fun p_1 =>
    Expr.jump JBackK (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p_1.fst,
    ())) Blocks.nil) fun Js =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_fit_length" (Arg.var arenaPtr,
    Arg.var slotPtr, Arg.var (plenBv), ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var iL, Arg.imm 0, ()))
    (Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var (plenBv), ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst) (Expr.load i64 (Arg.var slotPtr) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_2.fst,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pbuf, Arg.var p_4.fst,
      ()) } fun p_5 => Expr.load i64 (Arg.var p_5.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p_3.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p => Expr.jump Js_1.fst (Arg.var p.fst, ()))) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var slotPtr, Arg.imm 8,
      ()) } fun p_2 => Expr.store (t := i64) (Arg.var (plenBv)) (Arg.var p_2.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var slotPtr, Arg.imm 24,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 80,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var boxes, Arg.var p_4.fst,
      ()) } fun p_5 =>
    Expr.call (as := [i64, i64]) (bs := []) "acb_set" (Arg.var p_3.fst, Arg.var p_5.fst,
    ()) fun _p_6 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_simplify_poly" (Arg.var ctxPtr,
    Arg.var slotPtr, ()) fun p_7 =>
    Expr.jump Js.fst (Arg.var p.fst, Arg.var p_7.fst, ())))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ()))

private theorem qa_init_complex_elem_wp {rs : List Ty} {Γ : Env}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr pPtr pbuf boxes
      nr iL k : BitVec 64}
    {scrCap cap plen d : Nat} {st stL : PoolState} {ar arL : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly} {wsPb : List (BitVec 64)}
    {realRoots cPre : List (FmpzPoly × CComplex)}
    {keptBoxes : List AcbVal} {keptZs : List CComplex}
    {dRoots dRootsL dArrL dSlot dTail2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mIn : Mem 64} {Q : Post rs} {X : XPost}
    {JBackK : Cont [i64, i64, i64]}
    (_hd1 : 1 ≤ d) (hdCap : d ≤ cap) (hcapLt : cap < 2 ^ 54)
    (_hPlenLt : P.length < 2 ^ 54) (hPsfNorm : zPolyIsNormal Psf) (hPsfNe : Psf ≠ [])
    (_hPsfLeP : Psf.length ≤ P.length) (hplenEq : plen = Psf.length) (_hdEq : d = plen - 1)
    (hplenBv : (BitVec.ofNat 64 plen).toNat = plen)
    (hwsL : wsPb.length = plen) (hrrLen : realRoots.length = nr.toNat)
    (hnrLt : nr.toNat < d) (hkNat : k.toNat < d - nr.toNat)
    (hk80 : k * 80 = BitVec.ofNat 64 (80 * k.toNat))
    (hkbL : keptBoxes.length = d - nr.toNat) (hkzL : keptZs.length = d - nr.toNat)
    (hcpL : cPre.length = k.toNat) (hcpMap : cPre.map Prod.snd = keptZs.take k.toNat)
    (hAllNd : (realRoots.map Prod.snd ++ keptZs).Nodup)
    (hAllLen : (realRoots.map Prod.snd ++ keptZs).length = d)
    (hAllMem : ∀ z ∈ realRoots.map Prod.snd ++ keptZs, evalQPolyC P z = (0, 0))
    (hAllComp : ∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots.map Prod.snd ++ keptZs)
    (hkbCert : ∀ (idx : Nat) (hidx : idx < keptBoxes.length),
      let b := keptBoxes[idx]'hidx
      let z := keptZs[idx]'(hkzL.symm ▸ hkbL ▸ hidx)
      b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
      ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z)
    (hdenPbL : BigIntListDenotes stL wsPb Psf)
    (hwfL : stL.Wf) (hExt0L : st.Extends stL) (harL : arL.Wf) (hExtAr0L : ar.Extends arL)
    (hCons0L : ar.Conserves arL dRoots dRootsL)
    (hdRL : ∀ k0, dRootsL k0 ↔ dArrL k0 ∨ dSlot k0 ∨ dTail2 k0)
    (hdSlotEq : ∀ k0, dSlot k0 ↔
      inRange (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat))) 24 k0 ∨
      inRange (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat)) + 24#64) 80 k0)
    (hmBuf : (WithDom (FmpzPolyBufAt (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat))) 0 [])
        (inRange (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat))) 24) ⋆
      AcbSlot (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat)) + 24#64) ⋆
      WithDom (QqbarHdrSlotsAt
        (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat)) + 104#64)
        (cap - (nr.toNat + k.toNat) - 1)) dTail2 ⋆
      WithDom (QqbarIsoArrayAt stL rootsPtr (realRoots ++ cPre)) dArrL ⋆
      QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arL
        (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
        (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
      AcbArrayAt stL boxes keptBoxes ⋆
      AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (d - nr.toNat))) (d - (d - nr.toNat)) ⋆
      FmpqPolyAt stL pPtr P ⋆ R) mIn)
    (hBackK : ∀ i' ok' k' mK, (d - nr.toNat) - k'.toNat < (d - nr.toNat) - k.toNat →
      (∃ (stK : PoolState) (arK : ArenaState) (dRootsK : BitVec 64 → Prop),
        (ok' = 0#64 ∨ ok' = 1#64) ∧ k'.toNat ≤ d - nr.toNat ∧
        stK.Wf ∧ st.Extends stK ∧ arK.Wf ∧ ar.Extends arK ∧
        ar.Conserves arK dRoots dRootsK ∧
        (ok' = 1#64 → ∃ (keptBoxes' : List AcbVal) (keptZs' : List CComplex)
            (cPre' : List (FmpzPoly × CComplex))
            (hkb' : keptBoxes'.length = d - nr.toNat) (hkz' : keptZs'.length = d - nr.toNat),
          cPre'.length = k'.toNat ∧ cPre'.map Prod.snd = keptZs'.take k'.toNat ∧
          (realRoots.map Prod.snd ++ keptZs').Nodup ∧
          (realRoots.map Prod.snd ++ keptZs').length = d ∧
          (∀ z ∈ realRoots.map Prod.snd ++ keptZs', evalQPolyC P z = (0, 0)) ∧
          (∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots.map Prod.snd ++ keptZs') ∧
          (∀ (idx : Nat) (hidx : idx < keptBoxes'.length),
            let b := keptBoxes'[idx]'hidx
            let z := keptZs'[idx]'(hkz'.symm ▸ hkb' ▸ hidx)
            b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
            ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
          BigIntListDenotes stK wsPb Psf ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
           AcbArrayAt stK boxes keptBoxes' ⋆
           AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (d - nr.toNat))) (d - (d - nr.toNat)) ⋆
           WithDom (QqbarIsoArrayAt stK rootsPtr (realRoots ++ cPre') ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k'.toNat)))
               (cap - (nr.toNat + k'.toNat))) dRootsK ⋆
           FmpqPolyAt stK pPtr P ⋆ R) mK) ∧
        (ok' = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
           AcbSlotsAt boxes d ⋆
           WithDom (QqbarAnySlotsAt rootsPtr cap) dRootsK ⋆
           FmpqPolyAt stK pPtr P ⋆ R) mK)) → JBackK (i', ok', k', ()) mK) :
    wp Γ Q X (qaInitComplexElemExpr ctxPtr arenaPtr pbuf boxes
      (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat))) iL k
      (BitVec.ofNat 64 plen) JBackK) mIn := by
  have hkKb : k.toNat < keptBoxes.length := hkbL.symm ▸ hkNat
  have hkKz : k.toNat < keptZs.length := hkzL.symm ▸ hkNat
  have hnrkLtD : nr.toNat + k.toNat < d := by
    have := Nat.add_lt_add_left hkNat nr.toNat
    rwa [Nat.add_sub_cancel' (Nat.le_of_lt hnrLt)] at this
  have hnrkLtCap : nr.toNat + k.toNat < cap := Nat.lt_of_lt_of_le hnrkLtD hdCap
  have hplen54 : plen < 2 ^ 54 := hplenEq.symm ▸ Nat.lt_of_le_of_lt _hPsfLeP _hPlenLt
  let slotPtr : BitVec 64 := rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat))
  let ctxAt (stX : PoolState) (arX : ArenaState) : Mem 64 → Prop :=
    QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX arX
      (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) (scrCap - (8 * plen + 80 * d))
  unfold qaInitComplexElemExpr
  refine wp_join_vars2 (fun _ okN mN =>
    ∃ (stN : PoolState) (arN : ArenaState) (dRootsN : BitVec 64 → Prop),
      (okN = 0#64 ∨ okN = 1#64) ∧ stN.Wf ∧ st.Extends stN ∧
      arN.Wf ∧ ar.Extends arN ∧ ar.Conserves arN dRoots dRootsN ∧
      (okN = 1#64 → ∃ Pnew : FmpzPoly,
        BigIntListDenotes stN wsPb Psf ∧
        (ctxAt stN arN ⋆ array64 pbuf wsPb ⋆ AcbArrayAt stN boxes keptBoxes ⋆
         AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (d - nr.toNat))) (d - (d - nr.toNat)) ⋆
         WithDom (QqbarIsoArrayAt stN rootsPtr
           (realRoots ++ (cPre ++ [(Pnew, keptZs[k.toNat]'hkKz)])) ⋆
           QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + (k.toNat + 1))))
             (cap - (nr.toNat + (k.toNat + 1)))) dRootsN ⋆
         FmpqPolyAt stN pPtr P ⋆ R) mN) ∧
      (okN = 0#64 →
        (ctxAt stN arN ⋆ array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
         WithDom (QqbarAnySlotsAt rootsPtr cap) dRootsN ⋆
         FmpqPolyAt stN pPtr P ⋆ R) mN)) ?_ ?_
  · rintro _ iN okN mN ⟨stN, arN, dRootsN, hokN01, hwfN, hExt0N,
      harN, hExtAr0N, hCons0N, hNOk, hNFl⟩
    have hk1 := qa_add1_lt54
      (Nat.le_trans (Nat.le_of_lt hkNat) (Nat.le_trans (Nat.sub_le _ _) hdCap)) hcapLt
    fsteps_straight
    refine hBackK iN okN (k + 1#64) mN (hk1 ▸ qa_sub_succ_lt hkNat)
      ⟨stN, arN, dRootsN, hokN01, hk1 ▸ hkNat,
       hwfN, hExt0N, harN, hExtAr0N, hCons0N, fun h1 => ?_, fun h0 => fperm% [ctxAt] (hNFl h0)⟩
    obtain ⟨Pnew, hdenPbN, hmNOk⟩ := hNOk h1
    refine ⟨keptBoxes, keptZs, cPre ++ [(Pnew, keptZs[k.toNat]'hkKz)],
      hkbL, hkzL, by simp [hcpL, hk1], ?_, hAllNd, hAllLen, hAllMem,
      hAllComp, hkbCert, hdenPbN, by rw [hk1]; exact fperm% [ctxAt] hmNOk⟩
    rw [List.map_append, hcpMap, List.map_singleton, hk1, List.take_succ_eq_append_getElem hkKz]
  · intro _ hJ26
    obtain ⟨h1L, h2L, h3L, huBuf⟩ := qqbarCtxPtrs_unpack (fperm% hmBuf :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arL _ _ ⋆ _) mIn)
    refine wp_call_spec hFitLen ?_; dsimp only [vals, Arg.val]
    refine ⟨arL, 0, [], inRange slotPtr 24, _, harL, fperm% huBuf,
      fun rcF arF wsF dPolyF mF _ harF hExtLF hConsLF _ => ⟨?_, ?_⟩⟩
    · rintro rfl _ hplenWs _ hmF
      have hExtAr0F := ArenaState.Extends.trans hExtAr0L hExtLF
      have hctxF := qqbarCtxPtrs_pack h1L h2L h3L (fperm% hmF :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * d))) ⋆
         BiPool.At poolPtr stL ⋆ FlintArenaAt arenaPtr arF ⋆
         region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
           (scrCap - (8 * plen + 80 * d)) ⋆ _) mF)
      fguard
      obtain ⟨cSl, _, hwsFLt, hdPolyF, hmFl⟩ := qa_fmpzPolyBufAt_unpack (fperm% hctxF :
        (WithDom (FmpzPolyBufAt slotPtr 0 wsF) dPolyF ⋆ _) mF)
      rw [hplenBv] at hplenWs
      let cpRest : Mem 64 → Prop :=
        ctxAt stL arF ⋆ cell64 slotPtr cSl ⋆ cell64 (slotPtr + 8#64) 0#64 ⋆
        cell64 (slotPtr + 16#64) (BitVec.ofNat 64 wsF.length) ⋆ AcbSlot (slotPtr + 24#64) ⋆
        array64 pbuf wsPb ⋆ AcbArrayAt stL boxes keptBoxes ⋆
        AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (d - nr.toNat))) (d - (d - nr.toNat)) ⋆
        WithDom (QqbarIsoArrayAt stL rootsPtr (realRoots ++ cPre)) dArrL ⋆
        WithDom (QqbarHdrSlotsAt (slotPtr + 104#64) (cap - (nr.toNat + k.toNat) - 1)) dTail2 ⋆
        FmpqPolyAt stL pPtr P ⋆ R
      refine wp_loop_vars1 (fun i => plen - i.toNat) (fun i mCp =>
        ∃ wsC : List (BitVec 64), i.toNat ≤ plen ∧ wsC.length = wsF.length ∧
          wsC.take i.toNat = wsPb.take i.toNat ∧ (array64 cSl wsC ⋆ cpRest) mCp) ?_ ?_
      · rintro _ i mCp hBackCp ⟨wsC, hiLe, hwsCL, htkC, hmCp⟩
        fguard_split hiltC higeC
        · have hiNat : i.toNat < plen := by rw [hplenBv] at hiltC; exact hiltC
          have hiPb : i.toNat < wsPb.length := hwsL.symm ▸ hiNat
          have hiWsC : i.toNat < wsC.length := hwsCL.symm ▸ Nat.lt_of_lt_of_le hiNat hplenWs
          have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) :=
            qa_bv64_mul_const (x := i) (c := 8)
              (qa_mul8_lt64 (Nat.lt_trans hiNat hplen54)) (by decide)
          have hldCSl : loadVal mCp i64 slotPtr = some cSl :=
            loadVal_cell64 (fperm% [cpRest] hmCp)
          have hldPb : loadVal mCp i64 (pbuf + BitVec.ofNat 64 (8 * i.toNat)) =
              some (wsPb[i.toNat]'hiPb) := loadVal_array64 hiPb (fperm% [cpRest] hmCp)
          obtain ⟨hsSt, hmSt⟩ := store_array64 (wsPb[i.toNat]'hiPb) hiWsC
            (fperm% hmCp : (array64 cSl wsC ⋆ _) mCp)
          refine ⟨cSl, hldCSl, ?_⟩; fsteps_straight; rw [hi8]
          refine ⟨wsPb[i.toNat]'hiPb, hldPb, hsSt, ?_⟩
          have hi1 := qa_add1_lt54 hiLe hplen54
          have htk' := q_list_take_set_eq htkC hiPb rfl hiWsC
          dsimp only [lift2, Arg.val]; fsteps_straight
          exact hBackCp (i + 1#64) _ (hi1 ▸ qa_sub_succ_lt hiNat)
            ⟨wsC.set i.toNat (wsPb[i.toNat]'hiPb),
              hi1 ▸ hiNat, by simp [hwsCL], by rw [hi1]; exact htk', fperm% hmSt⟩
        · have hiEq : i.toNat = plen := Nat.le_antisymm hiLe (hplenBv ▸ higeC)
          rw [hiEq, List.take_of_length_le (l := wsPb) (Nat.le_of_eq hwsL)] at htkC
          obtain ⟨hsLen, mL1⟩ := store_cell64 (BitVec.ofNat 64 plen)
            (fperm% [cpRest] hmCp : (cell64 (slotPtr + 8#64) 0#64 ⋆ _) mCp)
          fsteps_straight; refine ⟨hsLen, ?_⟩; dsimp only [lift2, Arg.val]
          generalize storeMem mCp i64 (slotPtr + 8#64) (BitVec.ofNat 64 plen) = memL1 at mL1 ⊢
          have mL1Sp := (acbArrayAt_split_at (st := stL) keptBoxes boxes k.toNat
            hkKb (m := memL1)).mp (fperm% mL1)
          fsteps_straight; rw [hk80]
          refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
          refine ⟨stL, keptBoxes[k.toNat]'hkKb, _, hwfL, by fperm mL1Sp, fun mS1 hmS1 => ?_⟩
          have hkbBack := (acbArrayAt_split_at (st := stL) keptBoxes boxes k.toNat
            hkKb (m := mS1)).mpr (by fperm hmS1)
          have hCertK := hkbCert k.toNat hkKb
          have hdenWsC : BigIntListDenotes stL (wsC.take plen) Psf := by rw [htkC]; exact hdenPbL
          have hIsoPack := qa_pack_qqbarIsoAt_withDom
            (p := slotPtr) (cPtr := cSl) (P := Psf) (ws := wsC)
            (enc := keptBoxes[k.toNat]'hkKb) (z0 := keptZs[k.toNat]'hkKz)
            (dP := dPolyF) (m := mS1) hPsfNorm hPsfNe
            (hplenEq ▸ hwsCL.symm ▸ hplenWs) (hwsCL.symm ▸ hwsFLt)
            (by rw [← hplenEq]; exact hdenWsC) hCertK.2.1 hCertK.1 hCertK.2.2
            (by rw [hwsCL]; exact hdPolyF)
            (by rw [hwsCL, ← hplenEq]; exact fperm% hkbBack)
          let dSlotF : BitVec 64 → Prop := fun k0 => dPolyF k0 ∨ inRange (slotPtr + 24#64) 80 k0
          have hConsSlotF : arL.Conserves arF dSlot dSlotF := fun k0 => by
            rw [hdSlotEq k0]; exact qa_conserves_or_right hConsLF k0
          have hCons0F : ar.Conserves arF dRoots (fun k0 => (dArrL k0 ∨ dTail2 k0) ∨ dSlotF k0) :=
            qa_conserves_sub_step hExtAr0L hExtLF harF
              (qa_conserves_rhs_iff hCons0L fun k0 =>
                (hdRL k0).trans (qa_or3_comm23.trans or_assoc.symm))
              hConsSlotF
          refine wp_call_spec hSimplify ?_; dsimp only [vals, Arg.val]
          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr,
            scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d),
            scrCap - (8 * plen + 80 * d), stL, arF, Psf,
            keptZs[k.toNat]'hkKz, dSlotF, _, hwfL, harF, by fperm [ctxAt] hIsoPack,
            fun rcS stS arS dSlotS mS2 _ hwfS hExtLS harS hExtFS hConsFS => ⟨?_, ?_⟩⟩
          · rintro rfl Pnew hmS2
            have hExt0S := PoolState.Extends.trans hExt0L hExtLS
            have hExtAr0S := ArenaState.Extends.trans hExtAr0F hExtFS
            have hCons0S := qa_conserves_sub_step hExtAr0F hExtFS harS hCons0F hConsFS
            fsep_apply! [AcbArrayAt.mono hExtLS, qa_withDom_isoArr_mono hExtLS,
              FmpqPolyAt.mono hExtLS] at hmS2
            have hAppW := qa_append_iso_withDom (rs := realRoots ++ cPre)
              (r := (Pnew, keptZs[k.toNat]'hkKz))
              (by rw [List.length_append, hrrLen, hcpL]; exact fperm% hmS2 :
                (WithDom (QqbarIsoArrayAt stS rootsPtr (realRoots ++ cPre)) dArrL ⋆
                 WithDom (QqbarIsoAt stS (rootsPtr +
                   BitVec.ofNat 64 (104 * (realRoots ++ cPre).length))
                   Pnew (keptZs[k.toNat]'hkKz)) dSlotS ⋆ _) mS2)
            rw [List.append_assoc] at hAppW
            have hStep104 : slotPtr + 104#64 =
                rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + (k.toNat + 1))) := by
              dsimp only [slotPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
            have hSub104 : cap - (nr.toNat + k.toNat) - 1 = cap - (nr.toNat + (k.toNat + 1)) := by
              rw [Nat.sub_sub, Nat.add_assoc]
            rw [hStep104, hSub104] at hAppW
            have hAllPack := qa_withDom_sep_pack (by fperm hAppW :
              (WithDom (QqbarIsoArrayAt stS rootsPtr
                (realRoots ++ (cPre ++ [(Pnew, keptZs[k.toNat]'hkKz)])))
                (fun k0 => dArrL k0 ∨ dSlotS k0) ⋆
               WithDom (QqbarHdrSlotsAt (rootsPtr +
                 BitVec.ofNat 64 (104 * (nr.toNat + (k.toNat + 1))))
                 (cap - (nr.toNat + (k.toNat + 1)))) dTail2 ⋆ _) mS2)
            fsteps_straight
            exact hJ26 i 1#64 mS2 ⟨stS, arS, fun k0 => (dArrL k0 ∨ dSlotS k0) ∨ dTail2 k0,
              Or.inr rfl, hwfS, hExt0S, harS, hExtAr0S,
              qa_conserves_rhs_iff hCons0S
                (fun _ => or_assoc.trans (qa_or3_comm23.trans or_assoc.symm)),
              fun _ => ⟨Pnew, BigIntListDenotes.mono hExtLS hdenPbL, fperm% [ctxAt] hAllPack⟩,
              fun h => absurd h (by decide)⟩
          · rintro rfl hmS2
            have hExt0S := PoolState.Extends.trans hExt0L hExtLS
            have hExtAr0S := ArenaState.Extends.trans hExtAr0F hExtFS
            have hCons0S := qa_conserves_sub_step hExtAr0F hExtFS harS hCons0F hConsFS
            fsep_apply [FmpqPolyAt.mono hExtLS] at hmS2
            have hBxAll := qa_acbArray_tail_to_slots hkbL (Nat.sub_le _ _) (fperm% hmS2)
            have hAnyAll := qa_collapse_iso_slot_tail_to_any (by simp [hrrLen, hcpL]) hnrkLtCap
              (dAll := fun k0 => dArrL k0 ∨ dSlotS k0 ∨ dTail2 k0) (fun _ => Iff.rfl)
              (fperm% hBxAll)
            fsteps_straight
            exact hJ26 i 0#64 mS2 ⟨stS, arS, fun k0 => dArrL k0 ∨ dSlotS k0 ∨ dTail2 k0,
              Or.inl rfl, hwfS, hExt0S, harS, hExtAr0S,
              qa_conserves_rhs_iff hCons0S (fun _ => or_assoc.trans qa_or3_comm23),
              fun h => absurd h (by decide), fun _ => fperm% [ctxAt] hAnyAll⟩
      · intro _ hJ; fsteps_straight
        exact hJ 0#64 mF ⟨wsF, Nat.zero_le _, rfl, by simp, fperm% [cpRest, ctxAt] hmFl⟩
    · rintro rfl _ _ hmF
      have hctxF := qqbarCtxPtrs_pack h1L h2L h3L (fperm% hmF :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * d))) ⋆
         BiPool.At poolPtr stL ⋆ FlintArenaAt arenaPtr arL ⋆
         region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
           (scrCap - (8 * plen + 80 * d)) ⋆ _) mF)
      have hSl0' := qa_withDom_iff (fun k0 => (hdSlotEq k0).symm)
        (qa_qqbarEmptySlot_to_anySlot (fperm% hctxF :
          (WithDom (FmpzPolyBufAt slotPtr 0 []) (inRange slotPtr 24) ⋆
           AcbSlot (slotPtr + 24#64) ⋆ _) mF))
      have hBxAll := qa_acbArray_tail_to_slots hkbL (Nat.sub_le _ _) (fperm% hSl0')
      have hAnyAll := qa_collapse_iso_slot_tail_to_any (by simp [hrrLen, hcpL]) hnrkLtCap
        (dAll := dRootsL) hdRL (fperm% hBxAll)
      fguard; fsteps_straight
      exact hJ26 iL 0#64 mF ⟨stL, arL, dRootsL, Or.inl rfl, hwfL, hExt0L,
        harL, hExtAr0L, hCons0L, fun h => absurd h (by decide), fun _ => fperm% [ctxAt] hAnyAll⟩

@[expose] def qaInitComplexLoopExpr {rs : List Ty}
    (ctxPtr arenaPtr pbuf boxes rootsPtr nr i14 ok18 plenBv ncBv : BitVec 64)
    (J12 : Cont [i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64, i64]]) (fun Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p.snd.snd.fst, Arg.var (ncBv), ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p.snd.fst, Arg.imm 0, ()) } fun p_2 =>
    Expr.jnz (Arg.var p_2.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var nr, Arg.var p.snd.snd.fst,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_3.fst, Arg.imm 104,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p_4.fst,
      ()) } fun p_5 =>
    Expr.call (as := [i64]) (bs := []) "qqbar_init" (Arg.var p_5.fst, ()) fun _p_6 =>
    qaInitComplexElemExpr ctxPtr arenaPtr pbuf boxes p_5.fst p.fst p.snd.snd.fst plenBv Js.fst)
    (Expr.jump J12 (Arg.var p.fst, Arg.var p.snd.fst, ())))
    (Expr.jump J12 (Arg.var p.fst, Arg.var p.snd.fst, ()))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.var i14, Arg.var ok18, Arg.imm 0, ())

theorem qa_init_complex_loop_wp {rs : List Ty} {Γ : Env}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr pPtr pbuf boxes
      nr i14 ok18 : BitVec 64}
    {scrCap cap plen d : Nat} {st st14 : PoolState} {ar ar3 : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly} {wsPb : List (BitVec 64)}
    {realRoots : List (FmpzPoly × CComplex)}
    {dRoots dRoots3 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m15 : Mem 64} {Q : Post rs} {X : XPost}
    {J12 : Cont [i64, i64]}
    (hd1 : 1 ≤ d) (hdCap : d ≤ cap) (hcapLt : cap < 2 ^ 54)
    (hPlenLt : P.length < 2 ^ 54) (hPsfNorm : zPolyIsNormal Psf) (hPsfNe : Psf ≠ [])
    (hPsfLeP : Psf.length ≤ P.length) (hplenEq : plen = Psf.length) (hdEq : d = plen - 1)
    (hplenBv : (BitVec.ofNat 64 plen).toNat = plen)
    (hwsL : wsPb.length = plen) (hrrLen : realRoots.length = nr.toNat)
    (hnrLt : nr.toNat < d)
    (hncBv : (BitVec.ofNat 64 (d - nr.toNat)).toNat = d - nr.toNat)
    (hok18 : ok18 = 0#64 ∨ ok18 = 1#64)
    (hwf14 : st14.Wf) (hExt014 : st.Extends st14) (har3 : ar3.Wf) (hExtAr03 : ar.Extends ar3)
    (hCons03 : ar.Conserves ar3 dRoots dRoots3)
    (hOk18 : ok18 = 1#64 → ∃ (keptBoxes : List AcbVal) (keptZs : List CComplex)
      (hkb : keptBoxes.length = d - nr.toNat) (hkz : keptZs.length = d - nr.toNat),
      (realRoots.map Prod.snd ++ keptZs).Nodup ∧
      (realRoots.map Prod.snd ++ keptZs).length = d ∧
      (∀ z ∈ realRoots.map Prod.snd ++ keptZs, evalQPolyC P z = (0, 0)) ∧
      (∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots.map Prod.snd ++ keptZs) ∧
      (∀ (idx : Nat) (hidx : idx < keptBoxes.length),
        let b := keptBoxes[idx]'hidx
        let z := keptZs[idx]'(hkz.symm ▸ hkb ▸ hidx)
        b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
        ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
      BigIntListDenotes st14 wsPb Psf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar3
        (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
        (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
       AcbArrayAt st14 boxes keptBoxes ⋆
       AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (d - nr.toNat))) (d - (d - nr.toNat)) ⋆
       WithDom (QqbarIsoArrayAt st14 rootsPtr realRoots ⋆
         QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat)) (cap - nr.toNat))
         dRoots3 ⋆
       FmpqPolyAt st14 pPtr P ⋆ R) m15)
    (hFl18 : ok18 = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar3
        (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
        (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
       AcbSlotsAt boxes d ⋆
       WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots3 ⋆
       FmpqPolyAt st14 pPtr P ⋆ R) m15)
    (hJ12 : ∀ i' ok12 m12,
      (∃ (st12 : PoolState) (ar12 : ArenaState) (dRoots12 : BitVec 64 → Prop),
        (ok12 = 0#64 ∨ ok12 = 1#64) ∧ st12.Wf ∧ st.Extends st12 ∧
        ar12.Wf ∧ ar.Extends ar12 ∧ ar.Conserves ar12 dRoots dRoots12 ∧
        (ok12 = 1#64 → ∃ allRoots : List (FmpzPoly × CComplex),
          allRoots.length = d ∧ ComplexRootsCert P allRoots ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st12 ar12
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆
           array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
           WithDom (QqbarIsoArrayAt st12 rootsPtr allRoots ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d)) dRoots12 ⋆
           FmpqPolyAt st12 pPtr P ⋆ R) m12) ∧
        (ok12 = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st12 ar12
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆
           array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
           WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots12 ⋆
           FmpqPolyAt st12 pPtr P ⋆ R) m12)) → J12 (i', ok12, ()) m12) :
    wp Γ Q X (qaInitComplexLoopExpr ctxPtr arenaPtr pbuf boxes rootsPtr nr i14 ok18
      (BitVec.ofNat 64 plen) (BitVec.ofNat 64 (d - nr.toNat)) J12) m15 := by
  let ctxAt (stX : PoolState) (arX : ArenaState) : Mem 64 → Prop :=
    QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX arX
      (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) (scrCap - (8 * plen + 80 * d))
  unfold qaInitComplexLoopExpr
  refine wp_loop_vars3 (fun _ _ k => (d - nr.toNat) - k.toNat)
    (fun _ okL k mL =>
      ∃ (stL : PoolState) (arL : ArenaState) (dRootsL : BitVec 64 → Prop),
        (okL = 0#64 ∨ okL = 1#64) ∧ k.toNat ≤ d - nr.toNat ∧
        stL.Wf ∧ st.Extends stL ∧ arL.Wf ∧ ar.Extends arL ∧
        ar.Conserves arL dRoots dRootsL ∧
        (okL = 1#64 → ∃ (keptBoxes : List AcbVal) (keptZs : List CComplex)
            (cPre : List (FmpzPoly × CComplex))
            (hkb : keptBoxes.length = d - nr.toNat) (hkz : keptZs.length = d - nr.toNat),
          cPre.length = k.toNat ∧ cPre.map Prod.snd = keptZs.take k.toNat ∧
          (realRoots.map Prod.snd ++ keptZs).Nodup ∧
          (realRoots.map Prod.snd ++ keptZs).length = d ∧
          (∀ z ∈ realRoots.map Prod.snd ++ keptZs, evalQPolyC P z = (0, 0)) ∧
          (∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots.map Prod.snd ++ keptZs) ∧
          (∀ (idx : Nat) (hidx : idx < keptBoxes.length),
            let b := keptBoxes[idx]'hidx
            let z := keptZs[idx]'(hkz.symm ▸ hkb ▸ hidx)
            b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
            ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
          BigIntListDenotes stL wsPb Psf ∧
          (ctxAt stL arL ⋆ array64 pbuf wsPb ⋆ AcbArrayAt stL boxes keptBoxes ⋆
           AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (d - nr.toNat))) (d - (d - nr.toNat)) ⋆
           WithDom (QqbarIsoArrayAt stL rootsPtr (realRoots ++ cPre) ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat)))
               (cap - (nr.toNat + k.toNat))) dRootsL ⋆
           FmpqPolyAt stL pPtr P ⋆ R) mL) ∧
        (okL = 0#64 →
          (ctxAt stL arL ⋆ array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
           WithDom (QqbarAnySlotsAt rootsPtr cap) dRootsL ⋆
           FmpqPolyAt stL pPtr P ⋆ R) mL)) ?_ ?_
  · rintro _ iL okL k mL hBackK ⟨stL, arL, dRootsL, hokL01, hkLe,
      hwfL, hExt0L, harL, hExtAr0L, hCons0L, hOkL, hFlL⟩
    fguard_split hkLt hkGe; rotate_left
    · have hkEq : k.toNat = d - nr.toNat := Nat.le_antisymm hkLe (hncBv ▸ hkGe)
      have hnrkD : nr.toNat + k.toNat = d := hkEq.symm ▸ Nat.add_sub_cancel' (Nat.le_of_lt hnrLt)
      fsteps_straight
      rcases hokL01 with rfl | rfl
      · exact hJ12 iL 0#64 mL ⟨stL, arL, dRootsL, Or.inl rfl, hwfL, hExt0L,
          harL, hExtAr0L, hCons0L, fun h => absurd h (by decide),
          fun _ => fperm% [ctxAt] (hFlL rfl)⟩
      · obtain ⟨kb, kz, cPre, hkbL, hkzL, hcpL, hcpMap, hAllNd, hAllLen,
          hAllMem, hAllComp, _, _, hmL1⟩ := hOkL rfl
        have hBxAll := qa_acbArray_tail_to_slots hkbL (Nat.sub_le _ _) (fperm% [ctxAt] hmL1)
        rw [hnrkD] at hBxAll
        have hMapEq : (realRoots ++ cPre).map Prod.snd = realRoots.map Prod.snd ++ kz := by
          rw [List.map_append, hcpMap, hkEq, List.take_of_length_le (Nat.le_of_eq hkzL)]
        have hlenSum : (realRoots ++ cPre).length = d := by
          rw [List.length_append, hrrLen, hcpL, hnrkD]
        have hCertFinal : ComplexRootsCert P (realRoots ++ cPre) :=
          complexRootsCert_of_nodup
            (hlenSum.symm ▸ hdEq.symm ▸ hplenEq.symm ▸ Nat.sub_le_sub_right hPsfLeP 1)
            (fun r hr => hAllMem r.2 (hMapEq ▸ List.mem_map_of_mem hr))
            (hMapEq ▸ hAllNd) (fun z hz => hMapEq ▸ hAllComp z hz)
        exact hJ12 iL 1#64 mL ⟨stL, arL, dRootsL, Or.inr rfl, hwfL, hExt0L,
          harL, hExtAr0L, hCons0L,
          fun _ => ⟨realRoots ++ cPre, hlenSum, hCertFinal, fperm% hBxAll⟩,
          fun h => absurd h (by decide)⟩
    fguard_split hokLNz hokLZ; rotate_left
    · fsteps_straight; rw [hokLZ]
      exact hJ12 iL 0#64 mL ⟨stL, arL, dRootsL, Or.inl rfl, hwfL, hExt0L,
        harL, hExtAr0L, hCons0L, fun h => absurd h (by decide),
        fun _ => fperm% [ctxAt] (hFlL hokLZ)⟩
    have hkNat : k.toNat < d - nr.toNat := by rw [hncBv] at hkLt; exact hkLt
    have hokL1 : okL = 1#64 := hokL01.resolve_left hokLNz
    obtain ⟨keptBoxes, keptZs, cPre, hkbL, hkzL, hcpL, hcpMap,
      hAllNd, hAllLen, hAllMem, hAllComp, hkbCert, hdenPbL, hmL1⟩ := hOkL hokL1
    have hnrkLtD : nr.toNat + k.toNat < d := by
      have := Nat.add_lt_add_left hkNat nr.toNat
      rwa [Nat.add_sub_cancel' (Nat.le_of_lt hnrLt)] at this
    have hnrkLtCap : nr.toNat + k.toNat < cap := Nat.lt_of_lt_of_le hnrkLtD hdCap
    have hnrk54 : nr.toNat + k.toNat < 2 ^ 54 := Nat.lt_trans hnrkLtCap hcapLt
    have hnrk : (nr + k) * 104 = BitVec.ofNat 64 (104 * (nr.toNat + k.toNat)) := by
      have hadd : (nr + k).toNat = nr.toNat + k.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans hnrk54 (by decide))]
      have h := qa_bv64_mul_const (x := nr + k) (c := 104)
        (hadd.symm ▸ qa_mul104_lt64 hnrk54) (by decide)
      rwa [hadd] at h
    have hk80 : k * 80 = BitVec.ofNat 64 (80 * k.toNat) :=
      qa_bv64_mul_const (x := k) (c := 80)
        (qa_mul80_lt64 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hnrk54)) (by decide)
    obtain ⟨dArrL, dTailL, hm1, hdRL⟩ := qa_withDom_sep_split (fperm% [ctxAt] hmL1 :
      (WithDom (QqbarIsoArrayAt stL rootsPtr (realRoots ++ cPre) ⋆
        QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat)))
          (cap - (nr.toNat + k.toNat))) dRootsL ⋆ _) mL)
    obtain ⟨dSlot, dTail2, hdTL, hm2⟩ := qa_qqbarHdrSlotsAt_split_one
      (Nat.sub_pos_of_lt hnrkLtCap) (fperm% hm1 :
      (WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat)))
        (cap - (nr.toNat + k.toNat))) dTailL ⋆ _) mL)
    let slotPtr : BitVec 64 := rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat))
    obtain ⟨mSl, mRestSl, huSl, hdSl, ⟨hHdrSl, hdomSl⟩, hRestSl⟩ := sep_iff.mp
      (fperm% hm2 : (WithDom (QqbarHdrSlot slotPtr) dSlot ⋆ _) mL)
    fsteps_straight; rw [hnrk]
    refine wp_call_spec hQqbarInit ?_; dsimp only [vals, Arg.val]
    refine ⟨_, sep_iff.mpr ⟨mSl, mRestSl, huSl, hdSl, hHdrSl, hRestSl⟩, fun mIn hmIn => ?_⟩
    have hdSlotEq : ∀ k0, dSlot k0 ↔ inRange slotPtr 24 k0 ∨ inRange (slotPtr + 24#64) 80 k0 := by
      obtain ⟨ma, mb, hua, _, ⟨w0, w1, w2, hH⟩, hAcb⟩ := sep_iff.mp hHdrSl
      have hHr : region slotPtr 24 ma := qa_cells3_to_region24 hH
      have hAr : region (slotPtr + 24#64) 80 mb := q_acbSlot_to_region80 hAcb
      intro k0; rw [← hdomSl k0, ← hua, union_eq, mem_union_iff,
        region_to_memDom (by decide) hHr k0, region_to_memDom (by decide) hAr k0]
    have hmBuf := qa_qqbarEmptySlot_to_buf hmIn
    exact qa_init_complex_elem_wp hAcbSet hFitLen hSimplify hd1 hdCap hcapLt hPlenLt
      hPsfNorm hPsfNe hPsfLeP hplenEq hdEq hplenBv hwsL hrrLen hnrLt hkNat hk80 hkbL
      hkzL hcpL hcpMap hAllNd hAllLen hAllMem hAllComp hkbCert hdenPbL hwfL hExt0L
      harL hExtAr0L hCons0L (fun k0 => by rw [hdRL k0, hdTL k0]) hdSlotEq
      (fperm% hmBuf)
      (fun i' ok' k' mK hlt ⟨stK, arK, dRootsK, h1, h2, h3, h4, h5, h6, h7, hOk, hFl⟩ =>
        hBackK i' ok' k' mK hlt ⟨stK, arK, dRootsK, h1, h2, h3, h4, h5, h6, h7,
          fun ho => by
            obtain ⟨kb', kz', cp', hA, hB, hC, hD, hE, hF, hG, hH, hI, hJ, hM⟩ := hOk ho
            exact ⟨kb', kz', cp', hA, hB, hC, hD, hE, hF, hG, hH, hI, hJ, fperm% [ctxAt] hM⟩,
          fun hf => fperm% [ctxAt] (hFl hf)⟩)
  · intro _ hJ; fsteps_straight
    refine hJ i14 ok18 0#64 m15 ⟨st14, ar3, dRoots3, hok18, Nat.zero_le _,
      hwf14, hExt014, har3, hExtAr03, hCons03, fun h1 => ?_, fun h0 => fperm% [ctxAt] (hFl18 h0)⟩
    obtain ⟨kb, kz, hkbL, hkzL, hNd, hAl, hAm, hAc, hkbC, hden14, hm18⟩ := hOk18 h1
    exact ⟨kb, kz, [], hkbL, hkzL, rfl, rfl, hNd, hAl, hAm, hAc, hkbC, hden14, by
      simp only [List.append_nil]; exact fperm% [ctxAt] hm18⟩

@[expose] def qaFilterAberthLoopExpr {rs : List Ty}
    (arbPtr boxes ps nr iC okInit dBv : BitVec 64)
    (J14 : Cont [i64, i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64, i64]]) (fun Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p.snd.snd.fst, Arg.var (dBv), ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_2 =>
    Expr.jnz (Arg.var p_2.fst) (Expr.group (sig := [[i64, i64]]) (fun _Js_1 =>
    Blocks.cons (fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.snd.snd.fst, Arg.imm 1,
      ()) } fun p =>
    Expr.jump Js.fst (Arg.var p_3.fst, Arg.var p_3.snd.fst, Arg.var p.fst,
    ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.snd.snd.fst, Arg.imm 80,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var boxes, Arg.var p_3.fst,
      ()) } fun p_4 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_poly_cert_real" (Arg.var arbPtr,
    Arg.var p_4.fst, Arg.var ps, ()) fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_5.fst,
      Arg.imm 0, ()) } fun p_6 =>
    Expr.jnz (Arg.var p_6.fst) (Expr.group (sig := [[i64, i64]]) (fun _Js_1 =>
    Blocks.cons (fun p =>
    Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
      args := (Arg.var p.snd.fst, Arg.var (dBv), ()) } fun p_7 =>
    Expr.jnz (Arg.var p_7.fst) (Expr.jump Js.fst (Arg.imm 0, Arg.var p.snd.fst, ()))
    (Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p.snd.fst, Arg.var nr,
      ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_8.fst, Arg.imm 80,
      ()) } fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var boxes, Arg.var p_9.fst,
      ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.snd.snd.fst, Arg.imm 80,
      ()) } fun p_11 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var boxes, Arg.var p_11.fst,
      ()) } fun p_12 =>
    Expr.call (as := [i64, i64]) (bs := []) "acb_set" (Arg.var p_10.fst, Arg.var p_12.fst,
    ()) fun _p_13 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.snd.fst, Arg.imm 1,
      ()) } fun p_14 =>
    Expr.jump Js.fst (Arg.var p.fst, Arg.var p_14.fst, ())))
    (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())))
    (Expr.jump J14 (Arg.var iC, Arg.var p.fst, Arg.var p.snd.fst, ())))
    (Expr.jump J14 (Arg.var iC, Arg.var p.fst, Arg.var p.snd.fst, ()))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.var okInit, Arg.var nr, Arg.imm 0, ())

private theorem qa_filter_aberth_loop_wp {rs : List Ty} {Γ : Env}
    (hCertReal : Γ.Has "qqbar_poly_cert_real" qqbarPolyCertRealSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr pPtr pbuf boxes ps
      nr iC : BitVec 64}
    {scrCap cap plen d : Nat} {st stAb : PoolState} {ar3 ar4 : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly} {wsPb : List (BitVec 64)}
    {realRoots : List (FmpzPoly × CComplex)}
    {allBoxes : List AcbVal} {allZs : List CComplex}
    {dRoots3 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mAb : Mem 64}
    {Q : Post rs} {X : XPost} {J14 : Cont [i64, i64, i64]}
    (hdCap : d ≤ cap) (hcapLt : cap < 2 ^ 54) (hPsfNe : Psf ≠ [])
    (hdBv : (BitVec.ofNat 64 d).toNat = d)
    (hrrLen : realRoots.length = nr.toNat) (hnrLt : nr.toNat < d) (hnrCap : nr.toNat ≤ cap)
    (habL : allBoxes.length = d) (hazL : allZs.length = d)
    (hazNd : allZs.Nodup) (hazMem : ∀ z ∈ allZs, evalZPolyC Psf z = (0, 0))
    (habCert : ∀ (idx : Nat) (hidx : idx < allBoxes.length),
      let b := allBoxes[idx]'hidx
      let z := allZs[idx]'(hazL.symm ▸ habL ▸ hidx)
      b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
      ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z)
    (hdenPbAb : BigIntListDenotes stAb wsPb Psf)
    (hwfAb : stAb.Wf) (hExt0Ab : st.Extends stAb)
    (har4 : ar4.Wf) (hExtAr34 : ar3.clearRetired.Extends ar4)
    (hCons34 : ar3.clearRetired.Conserves ar4 (fun _ => False) (inRange ps (24 + 8 * plen)))
    (hmAb2 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stAb ar4
      (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
      (scrCap - (8 * plen + 80 * d)) ⋆
      AcbArrayAt stAb boxes allBoxes ⋆
      WithDom (FmpzPolyAtCap stAb ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆
      MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
      WithDom (QqbarIsoArrayAt stAb rootsPtr realRoots ⋆
        QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat)) (cap - nr.toNat))
        dRoots3 ⋆
      FmpqPolyAt stAb pPtr P ⋆ R) mAb)
    (hJ14 : ∀ i' ok14 outCnt m14,
      (∃ (st14 : PoolState) (ar14 : ArenaState) (dDead2 : BitVec 64 → Prop),
        (ok14 = 0#64 ∨ ok14 = 1#64) ∧ st14.Wf ∧ st.Extends st14 ∧
        ar14.Wf ∧ ar3.clearRetired.Extends ar14 ∧
        ar3.clearRetired.Conserves ar14 (fun _ => False) dDead2 ∧
        (ok14 = 1#64 → ∃ (keptBoxes : List AcbVal) (keptZs droppedZs allZs' : List CComplex)
          (_ : nr.toNat ≤ outCnt.toNat) (_ : outCnt.toNat ≤ d)
          (hkb : keptBoxes.length = outCnt.toNat - nr.toNat)
          (hkz : keptZs.length = outCnt.toNat - nr.toNat),
          allZs'.Nodup ∧ allZs'.length = d ∧
          (∀ z ∈ allZs', evalZPolyC Psf z = (0, 0)) ∧
          List.Perm allZs' (droppedZs ++ keptZs) ∧
          (∀ z ∈ droppedZs, z.2 = 0) ∧
          (∀ (idx : Nat) (hidx : idx < keptBoxes.length),
            let b := keptBoxes[idx]'hidx
            let z := keptZs[idx]'(hkz.symm ▸ hkb ▸ hidx)
            b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
            ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
          BigIntListDenotes st14 wsPb Psf ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar14
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆
           MemDom dDead2 ⋆ MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
           AcbArrayAt st14 boxes keptBoxes ⋆
           AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (outCnt.toNat - nr.toNat)))
             (d - (outCnt.toNat - nr.toNat)) ⋆
           WithDom (QqbarIsoArrayAt st14 rootsPtr realRoots ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat))
               (cap - nr.toNat)) dRoots3 ⋆
           FmpqPolyAt st14 pPtr P ⋆ R) m14) ∧
        (ok14 = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar14
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆
           MemDom dDead2 ⋆ MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
           AcbSlotsAt boxes d ⋆
           WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots3 ⋆
           FmpqPolyAt st14 pPtr P ⋆ R) m14)) → J14 (i', ok14, outCnt, ()) m14) :
    wp Γ Q X (qaFilterAberthLoopExpr arbPtr boxes ps nr iC 1#64 (BitVec.ofNat 64 d) J14) mAb := by
  let ctxAt (stX : PoolState) : Mem 64 → Prop :=
    QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar4
      (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) (scrCap - (8 * plen + 80 * d))
  let filterInv (kLim : Nat) (okX ocX : BitVec 64) (mX : Mem 64) : Prop :=
    ∃ stX : PoolState, (okX = 0#64 ∨ okX = 1#64) ∧ stX.Wf ∧ st.Extends stX ∧
      (okX = 1#64 → ∃ (keptB : List AcbVal) (keptZ dropZ : List CComplex)
        (_ : nr.toNat ≤ ocX.toNat) (_ : ocX.toNat ≤ d)
        (_ : ocX.toNat - nr.toNat ≤ kLim)
        (hkb : keptB.length = ocX.toNat - nr.toNat)
        (hkz : keptZ.length = ocX.toNat - nr.toNat),
        List.Perm (allZs.take kLim) (dropZ ++ keptZ) ∧
        (∀ z ∈ dropZ, z.2 = 0) ∧
        (∀ (idx : Nat) (hidx : idx < keptB.length),
          let b := keptB[idx]'hidx
          let z := keptZ[idx]'(hkz.symm ▸ hkb ▸ hidx)
          b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
          ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
        BigIntListDenotes stX wsPb Psf ∧
        (ctxAt stX ⋆ AcbArrayAt stX boxes keptB ⋆
         AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (ocX.toNat - nr.toNat)))
           (kLim - (ocX.toNat - nr.toNat)) ⋆
         AcbArrayAt stX (boxes + BitVec.ofNat 64 (80 * kLim)) (allBoxes.drop kLim) ⋆
         WithDom (FmpzPolyAtCap stX ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆
         MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
         WithDom (QqbarIsoArrayAt stX rootsPtr realRoots ⋆
           QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat))
             (cap - nr.toNat)) dRoots3 ⋆
         FmpqPolyAt stX pPtr P ⋆ R) mX) ∧
      (okX = 0#64 →
        (ctxAt stX ⋆ AcbSlotsAt boxes d ⋆
         WithDom (FmpzPolyAtCap stX ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆
         MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
         WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots3 ⋆
         FmpqPolyAt stX pPtr P ⋆ R) mX)
  unfold qaFilterAberthLoopExpr
  refine wp_loop_vars3 (fun _ _ kF => d - kF.toNat)
    (fun okF ocF kF mF => kF.toNat ≤ d ∧ filterInv kF.toNat okF ocF mF) ?_ ?_
  · rintro _ okF ocF kF mF hBackF ⟨hkFLe, stF, hokF01, hwfF, hExt0F, hOkF, hFlF⟩
    fguard_split hkFLt hkFGe; rotate_left
    · have hkFEq : kF.toNat = d := Nat.le_antisymm hkFLe (hdBv ▸ hkFGe)
      fsteps_straight
      rcases hokF01 with rfl | rfl
      · have hDead2 := withDom_toMemDom (fperm% [ctxAt] (hFlF rfl) :
          (WithDom (FmpzPolyAtCap stF ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆ _) mF)
        exact hJ14 iC 0#64 ocF mF ⟨stF, ar4, inRange ps (24 + 8 * plen),
          Or.inl rfl, hwfF, hExt0F, har4, hExtAr34, hCons34,
          fun h => absurd h (by decide), fun _ => fperm% hDead2⟩
      · obtain ⟨keptB, keptZ, dropZ, hnrOc, hocD, _, hkbL, hkzL, hPermF,
          hdzF, hkbC, hdenF, hmF1⟩ := hOkF rfl
        rw [hkFEq, List.take_of_length_le (Nat.le_of_eq hazL)] at hPermF
        rw [hkFEq, List.drop_of_length_le (Nat.le_of_eq habL)] at hmF1
        simp only [AcbArrayAt] at hmF1
        have hDead2 := withDom_toMemDom (fperm% [ctxAt] hmF1 :
          (WithDom (FmpzPolyAtCap stF ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆ _) mF)
        exact hJ14 iC 1#64 ocF mF ⟨stF, ar4, inRange ps (24 + 8 * plen),
          Or.inr rfl, hwfF, hExt0F, har4, hExtAr34, hCons34,
          fun _ => ⟨keptB, keptZ, dropZ, allZs, hnrOc, hocD, hkbL, hkzL,
            hazNd, hazL, hazMem, hPermF, hdzF, hkbC, hdenF, fperm% hDead2⟩,
          fun h => absurd h (by decide)⟩
    fguard_split hokFNz hokFZ; rotate_left
    · have hDead2 := withDom_toMemDom (fperm% [ctxAt] (hFlF hokFZ) :
        (WithDom (FmpzPolyAtCap stF ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆ _) mF)
      fsteps_straight; rw [hokFZ]
      exact hJ14 iC 0#64 ocF mF ⟨stF, ar4, inRange ps (24 + 8 * plen),
        Or.inl rfl, hwfF, hExt0F, har4, hExtAr34, hCons34,
        fun h => absurd h (by decide), fun _ => fperm% hDead2⟩
    have hkFNat : kF.toNat < d := by rw [hdBv] at hkFLt; exact hkFLt
    have hokF1 : okF = 1#64 := hokF01.resolve_left hokFNz
    obtain ⟨keptB, keptZ, dropZ, hnrOc, hocD, hocK, hkbL, hkzL,
      hPermF, hdzF, hkbC, hdenF, hmF1⟩ := hOkF hokF1
    have hd54 : d < 2 ^ 54 := Nat.lt_of_le_of_lt hdCap hcapLt
    have hkFB : kF.toNat < allBoxes.length := habL.symm ▸ hkFNat
    have hkFZ : kF.toNat < allZs.length := hazL.symm ▸ hkFNat
    have hkF80 : kF * 80 = BitVec.ofNat 64 (80 * kF.toNat) :=
      qa_bv64_mul_const (x := kF) (c := 80) (qa_mul80_lt64 (Nat.lt_trans hkFNat hd54)) (by decide)
    have hDropEq : allBoxes.drop kF.toNat =
        allBoxes[kF.toNat]'hkFB :: allBoxes.drop (kF.toNat + 1) :=
      List.drop_eq_getElem_cons hkFB
    rw [hDropEq] at hmF1; simp only [AcbArrayAt] at hmF1
    have hStepK80 : boxes + BitVec.ofNat 64 (80 * kF.toNat) + 80#64 =
        boxes + BitVec.ofNat 64 (80 * (kF.toNat + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    rw [hStepK80] at hmF1
    refine wp_join_vars2 (filterInv (kF.toNat + 1)) ?_ ?_
    · rintro _ okN ocN mN hInv
      have hkF1 := qa_add1_lt54 hkFLe hd54
      fsteps_straight
      exact hBackF okN ocN (kF + 1#64) mN (hkF1 ▸ qa_sub_succ_lt hkFNat)
        ⟨hkF1 ▸ hkFNat, by rw [hkF1]; exact hInv⟩
    · intro _ hJ24f
      have hArbF := qqbarCtxPtrs_to_arbCtx (fperm% [ctxAt] hmF1 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar4 _ _ ⋆ _) mF)
      have hCertFk := habCert kF.toNat hkFB
      fsteps_straight; rw [hkF80]
      refine wp_call_spec hCertReal ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d),
        scrCap - (8 * plen + 80 * d), stF, Psf, plen, inRange ps (24 + 8 * plen),
        allBoxes[kF.toNat]'hkFB, allZs[kF.toNat]'hkFZ, _, hwfF, hPsfNe,
        hCertFk.2.1, hCertFk.1, hCertFk.2.2, by fperm hArbF,
        fun rcR stR vz' mR hrcR01 hwfR hExtFR hContR hUniR hRealR hmR => ?_⟩
      have hExt0R := PoolState.Extends.trans hExt0F hExtFR
      have hctxR := qqbarCtxPtrs_of_arbCtx (by fperm hmR)
      fsep_apply! [AcbArrayAt.mono hExtFR, qa_withDom_isoTail_mono hExtFR,
        FmpqPolyAt.mono hExtFR] at hctxR
      fguard_split hcrZ hcrNz
      · -- `cert_real == 0`: keep box!
        refine wp_join_vars2 (filterInv (kF.toNat + 1))
          (fun _ okN ocN mN hInv => hJ24f okN ocN mN hInv) ?_
        intro _ hJ26f
        fguard_split hocGeD hocLtD
        · fsep_apply! [acbArrayAt_to_slots, q_acbAt_to_slot] at hctxR
          rw [hkbL, List.length_drop, habL] at hctxR
          have hA1 := (acbSlotsAt_append (p := boxes) (n1 := ocF.toNat - nr.toNat)
            (n2 := kF.toNat - (ocF.toNat - nr.toNat)) (m := mR)).mp (fperm% hctxR)
          rw [Nat.add_sub_cancel' hocK] at hA1
          have hA2 := (acbSlotsAt_append (p := boxes + BitVec.ofNat 64 (80 * kF.toNat))
            (n1 := 1) (n2 := d - (kF.toNat + 1)) (m := mR)).mp (by
              simp only [AcbSlotsAt]; rw [show BitVec.ofNat 64 (80 * 1) = 80#64 from rfl, hStepK80]
              exact fperm% hA1)
          rw [Nat.add_comm 1, ← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hkFNat)] at hA2
          have hBxAll := (acbSlotsAt_append (p := boxes) (n1 := kF.toNat)
            (n2 := d - kF.toNat) (m := mR)).mp (fperm% hA2)
          rw [Nat.add_sub_cancel' hkFLe] at hBxAll
          have hAny := qa_qqbarIsoTail_to_anySlots (hrrLen.symm ▸ hnrCap)
            (by rw [← hrrLen] at hBxAll; exact fperm% hBxAll :
              (WithDom (QqbarIsoArrayAt stR rootsPtr realRoots ⋆
                QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
                  (cap - realRoots.length)) dRoots3 ⋆ _) mR)
          fsteps_straight
          exact hJ26f 0#64 ocF mR ⟨stR, Or.inl rfl, hwfR, hExt0R,
            fun h => absurd h (by decide), fun _ => fperm% [ctxAt] hAny⟩
        · have hocNatLt : ocF.toNat < d := by rw [hdBv] at hocLtD; exact hocLtD
          have hSub80 : (ocF - nr) * 80 = BitVec.ofNat 64 (80 * (ocF.toNat - nr.toNat)) :=
            qa_bv64_sub_mul_const (a := ocF) (b := nr) (c := 80) hnrOc
              (qa_mul80_lt64 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans hocNatLt hd54)))
              (by decide)
          let allB' := allBoxes.set kF.toNat vz'
          have hElB' : allB'[kF.toNat]'(by simp [allB', habL]; exact hkFNat) = vz' := by
            simp [allB']
          fsteps_straight; rw [hSub80, hkF80]
          refine qa_acb_set_shift_call hAcbSet (allBoxes := allB') hwfR hkbL hocK hkFNat
            (by simp [allB', habL]) (by rw [hElB']; exact fperm% hctxR) (fun mSet hmSet => ?_)
          rw [hElB'] at hmSet
          have hoc1 := qa_add1_lt54 hocD hd54
          have hocSub1 : (ocF + 1#64).toNat - nr.toNat = (ocF.toNat - nr.toNat) + 1 := by
            rw [hoc1, Nat.sub_add_comm hnrOc]
          fsteps_straight; rw [hokF1]
          refine hJ26f 1#64 (ocF + 1#64) mSet ⟨stR, Or.inr rfl, hwfR, hExt0R, fun _ => ?_,
            fun h => absurd h (by decide)⟩
          refine ⟨keptB ++ [vz'], keptZ ++ [allZs[kF.toNat]'hkFZ], dropZ,
            hoc1 ▸ Nat.le_trans hnrOc (Nat.le_succ _), hoc1 ▸ hocNatLt,
            hocSub1.symm ▸ Nat.add_le_add_right hocK 1,
            by rw [List.length_append, List.length_singleton, hkbL, hocSub1],
            by rw [List.length_append, List.length_singleton, hkzL, hocSub1],
            by rw [List.take_succ_eq_append_getElem hkFZ]; exact qa_perm_append_keep hPermF,
            hdzF, ?_, BigIntListDenotes.mono hExtFR hdenF, ?_⟩
          · intro idx hidx
            simp only [List.length_append, List.length_singleton] at hidx
            by_cases hiOld : idx < keptB.length
            · simp only [List.getElem_append_left hiOld,
                List.getElem_append_left (hkzL.symm ▸ hkbL ▸ hiOld)]
              exact hkbC idx hiOld
            · have hiEq : idx = keptB.length :=
                Nat.le_antisymm (Nat.le_of_lt_succ hidx) (Nat.not_lt.mp hiOld)
              subst hiEq
              have hbz : keptB.length = keptZ.length := hkbL.trans hkzL.symm
              simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem_cons_zero]
              rw [List.getElem_append_right (Nat.le_of_eq hbz.symm)]
              simp only [hbz, Nat.sub_self, List.getElem_cons_zero]
              exact ⟨hContR, hCertFk.2.1, hUniR⟩
          · rw [hocSub1, Nat.add_sub_add_right]; exact fperm% [ctxAt] hmSet
      · -- `cert_real == 1`: drop box (certified real!)
        have hRealZ : (allZs[kF.toNat]'hkFZ).2 = 0 := (hRealR (hrcR01.resolve_left hcrNz)).1
        fsep_apply [q_acbAt_to_slot] at hctxR
        have hSlMerge := (acbSlotsAt_append
          (p := boxes + BitVec.ofNat 64 (80 * (ocF.toNat - nr.toNat)))
          (n1 := kF.toNat - (ocF.toNat - nr.toNat)) (n2 := 1) (m := mR)).mp (by
            have ha : boxes + BitVec.ofNat 64 (80 * (ocF.toNat - nr.toNat)) +
                BitVec.ofNat 64 (80 * (kF.toNat - (ocF.toNat - nr.toNat))) =
                boxes + BitVec.ofNat 64 (80 * kF.toNat) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
              rw [← Nat.mul_add, Nat.add_sub_cancel' hocK]
            rw [ha]; simp only [AcbSlotsAt]; exact fperm% hctxR)
        rw [← Nat.sub_add_comm hocK] at hSlMerge
        fsteps_straight; rw [hokF1]
        refine hJ24f 1#64 ocF mR ⟨stR, Or.inr rfl, hwfR, hExt0R, fun _ => ?_,
          fun h => absurd h (by decide)⟩
        exact ⟨keptB, keptZ, dropZ ++ [allZs[kF.toNat]'hkFZ],
          hnrOc, hocD, Nat.le_trans hocK (Nat.le_succ _), hkbL, hkzL,
          by rw [List.take_succ_eq_append_getElem hkFZ]; exact qa_perm_append_drop hPermF,
          fun z hz => by
            rcases List.mem_append.mp hz with h1 | h2
            · exact hdzF z h1
            · simp at h2; subst h2; exact hRealZ,
          hkbC, BigIntListDenotes.mono hExtFR hdenF, fperm% [ctxAt] hSlMerge⟩
  · intro _ hJ; fsteps_straight
    exact hJ 1#64 nr 0#64 mAb ⟨Nat.zero_le _, stAb, Or.inr rfl, hwfAb, hExt0Ab,
      fun _ => ⟨[], [], [], Nat.le_refl _, Nat.le_of_lt hnrLt,
        Nat.sub_self nr.toNat ▸ Nat.zero_le (0#64 : BitVec 64).toNat,
        by simp, by simp,
        by simp, fun _ h => absurd h (by simp), fun _ hi => absurd hi (by simp),
        hdenPbAb, by
          simp only [AcbArrayAt, AcbSlotsAt, show (0#64 : BitVec 64).toNat = 0 from rfl,
            Nat.sub_self, Nat.mul_zero, List.drop_zero, BitVec.add_zero]
          exact fperm% [ctxAt] hmAb2⟩,
      fun h => absurd h (by decide)⟩

@[expose] def qaRunAberthBranchExpr {rs : List Ty}
    (arbPtr pbuf boxes ps i nr plenBv dBv : BitVec 64)
    (J14 : Cont [i64, i64, i64]) : Expr Val Cont rs :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var ps,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump J14 (Arg.var i, Arg.imm 0, Arg.var nr, ()))
    (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var (plenBv), ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst) (Expr.load i64 (Arg.var ps) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_2.fst,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pbuf, Arg.var p_4.fst,
      ()) } fun p_5 => Expr.load i64 (Arg.var p_5.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p_3.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p => Expr.jump Js.fst (Arg.var p.fst, ()))) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ps, Arg.imm 8,
      ()) } fun p_2 =>
    Expr.store (t := i64) (Arg.var (plenBv)) (Arg.var p_2.fst)
    (Expr.call (as := [i64, i64,
    i64]) (bs := [i64]) "qqbar_aberth_isolate_all" (Arg.var arbPtr, Arg.var boxes, Arg.var ps,
    ()) fun p_3 =>
    qaFilterAberthLoopExpr arbPtr boxes ps nr p.fst p_3.fst dBv J14))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ()))

theorem qa_run_aberth_branch_wp {rs : List Ty} {Γ : Env}
    (hAberth : Γ.Has "qqbar_aberth_isolate_all" qqbarAberthIsolateAllSpec)
    (hCertReal : Γ.Has "qqbar_poly_cert_real" qqbarPolyCertRealSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr pPtr pbuf boxes ps
      i nr : BitVec 64}
    {scrCap cap plen d : Nat} {st st3 : PoolState} {ar3 ar4 : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly} {wsPb : List (BitVec 64)}
    {realRoots : List (FmpzPoly × CComplex)}
    {dRoots3 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m7 : Mem 64}
    {Q : Post rs} {X : XPost} {J14 : Cont [i64, i64, i64]}
    (hdCap : d ≤ cap) (hcapLt : cap < 2 ^ 54)
    (hPlenLt : P.length < 2 ^ 54) (hPsfNorm : zPolyIsNormal Psf) (hPsfNe : Psf ≠ [])
    (hPsfLeP : Psf.length ≤ P.length) (hplenEq : plen = Psf.length) (hdEq : d = plen - 1)
    (hplenBv : (BitVec.ofNat 64 plen).toNat = plen)
    (hdBv : (BitVec.ofNat 64 d).toNat = d)
    (hwsL : wsPb.length = plen) (hrrLen : realRoots.length = nr.toNat)
    (hnrLt : nr.toNat < d) (hnrCap : nr.toNat ≤ cap)
    (hdenPb3 : BigIntListDenotes st3 wsPb Psf)
    (hwf3 : st3.Wf) (hExt03 : st.Extends st3)
    (har4 : ar4.Wf) (hExtAr34 : ar3.clearRetired.Extends ar4)
    (h1_6 : scrCap - (8 * plen + 80 * d) < 2 ^ 58)
    (h2_6 : 0 < (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)).toNat)
    (h3_6 : (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)).toNat +
      (scrCap - (8 * plen + 80 * d)) < 2 ^ 64)
    (hpsRes : (ps = 0#64 ∧ ar3.clearRetired.Conserves ar4 (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arenaPtr ar4 ⋆
         (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
          cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
          cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) ⋆
          cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * d))) ⋆
          BiPool.At poolPtr st3 ⋆
          region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) (scrCap - (8 * plen + 80 * d)) ⋆
          MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
          WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
            QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
              (cap - realRoots.length)) dRoots3 ⋆
          FmpqPolyAt st3 pPtr P ⋆ R)) m7) ∨
      (ps = ar3.clearRetired.bufPtr + BitVec.ofNat 64 ar3.clearRetired.top ∧ ps ≠ 0#64 ∧
        ar4 = ar3.clearRetired.bump (24 + 8 * (if (BitVec.ofNat 64 plen).toNat = 0 then 1
          else (BitVec.ofNat 64 plen).toNat)) ∧
        ∃ ws : List (BitVec 64),
          ws.length = (if (BitVec.ofNat 64 plen).toNat = 0 then 1
            else (BitVec.ofNat 64 plen).toNat) ∧
          (FlintArenaAt arenaPtr ar4 ⋆
           WithDom (FmpzPolyBufAt ps 0 ws)
             (inRange ps (24 + 8 * (if (BitVec.ofNat 64 plen).toNat = 0 then 1
               else (BitVec.ofNat 64 plen).toNat))) ⋆
           (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
            cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
            cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) ⋆
            cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * d))) ⋆
            BiPool.At poolPtr st3 ⋆
            region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) (scrCap - (8 * plen + 80 * d)) ⋆
            MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆ AcbSlotsAt boxes d ⋆
            WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
              QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
                (cap - realRoots.length)) dRoots3 ⋆
            FmpqPolyAt st3 pPtr P ⋆ R)) m7))
    (hJ14 : ∀ i' ok14 outCnt m14,
      (∃ (st14 : PoolState) (ar14 : ArenaState) (dDead2 : BitVec 64 → Prop),
        (ok14 = 0#64 ∨ ok14 = 1#64) ∧ st14.Wf ∧ st.Extends st14 ∧
        ar14.Wf ∧ ar3.clearRetired.Extends ar14 ∧
        ar3.clearRetired.Conserves ar14 (fun _ => False) dDead2 ∧
        (ok14 = 1#64 → ∃ (keptBoxes : List AcbVal) (keptZs droppedZs allZs' : List CComplex)
          (_ : nr.toNat ≤ outCnt.toNat) (_ : outCnt.toNat ≤ d)
          (hkb : keptBoxes.length = outCnt.toNat - nr.toNat)
          (hkz : keptZs.length = outCnt.toNat - nr.toNat),
          allZs'.Nodup ∧ allZs'.length = d ∧
          (∀ z ∈ allZs', evalZPolyC Psf z = (0, 0)) ∧
          List.Perm allZs' (droppedZs ++ keptZs) ∧
          (∀ z ∈ droppedZs, z.2 = 0) ∧
          (∀ (idx : Nat) (hidx : idx < keptBoxes.length),
            let b := keptBoxes[idx]'hidx
            let z := keptZs[idx]'(hkz.symm ▸ hkb ▸ hidx)
            b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
            ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
          BigIntListDenotes st14 wsPb Psf ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar14
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆
           MemDom dDead2 ⋆ MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
           AcbArrayAt st14 boxes keptBoxes ⋆
           AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (outCnt.toNat - nr.toNat)))
             (d - (outCnt.toNat - nr.toNat)) ⋆
           WithDom (QqbarIsoArrayAt st14 rootsPtr realRoots ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat))
               (cap - nr.toNat)) dRoots3 ⋆
           FmpqPolyAt st14 pPtr P ⋆ R) m14) ∧
        (ok14 = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st14 ar14
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆
           MemDom dDead2 ⋆ MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
           AcbSlotsAt boxes d ⋆
           WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots3 ⋆
           FmpqPolyAt st14 pPtr P ⋆ R) m14)) → J14 (i', ok14, outCnt, ()) m14) :
    wp Γ Q X (qaRunAberthBranchExpr arbPtr pbuf boxes ps i nr
      (BitVec.ofNat 64 plen) (BitVec.ofNat 64 d) J14) m7 := by
  unfold qaRunAberthBranchExpr
  fguard_split hps0 hpsNz
  · rcases hpsRes with ⟨_, hcons4, hm7⟩ | ⟨_, hne, _⟩
    · have hctx7 := qqbarCtxPtrs_pack h1_6 h2_6 h3_6 (fperm% hm7 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * d))) ⋆
         BiPool.At poolPtr st3 ⋆ FlintArenaAt arenaPtr ar4 ⋆
         region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
           (scrCap - (8 * plen + 80 * d)) ⋆ _) m7)
      have hAny := qa_qqbarIsoTail_to_anySlots (by rw [hrrLen]; exact hnrCap)
        (fperm% hctx7 : (WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
          QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
            (cap - realRoots.length)) dRoots3 ⋆ _) m7)
      fsteps_straight
      exact hJ14 i 0#64 nr m7 ⟨st3, ar4, fun _ => False, Or.inl rfl,
        hwf3, hExt03, har4, hExtAr34, hcons4,
        fun h => absurd h (by decide), fun _ => by rw [memDom_empty]; exact fperm% hAny⟩
    · exact absurd hps0 hne
  · rcases hpsRes with ⟨h0, _⟩ | ⟨hpsEq, _, har4Eq, wsPs, hwsPsLen, hm7⟩
    · exact absurd h0 hpsNz
    · have hplen54 : plen < 2 ^ 54 := hplenEq.symm ▸ Nat.lt_of_le_of_lt hPsfLeP hPlenLt
      have hplnz : plen ≠ 0 := hplenEq.symm ▸ List.length_pos_iff.mpr hPsfNe |> Nat.ne_of_gt
      rw [hplenBv] at har4Eq hwsPsLen hm7
      simp only [hplnz, ↓reduceIte] at har4Eq hwsPsLen hm7
      have hCons34 : ar3.clearRetired.Conserves ar4 (fun _ => False)
          (inRange ps (24 + 8 * plen)) := by
        rw [har4Eq]; exact qa_conserves_bump (fun k0 => by rw [hpsEq])
      have hctx7 := qqbarCtxPtrs_pack h1_6 h2_6 h3_6 (fperm% hm7 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * d))) ⋆
         BiPool.At poolPtr st3 ⋆ FlintArenaAt arenaPtr ar4 ⋆
         region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
           (scrCap - (8 * plen + 80 * d)) ⋆ _) m7)
      obtain ⟨cPs, _, hwsPsLt, hdPs, hmPsU⟩ := qa_fmpzPolyBufAt_unpack (fperm% hctx7 :
        (WithDom (FmpzPolyBufAt ps 0 wsPs) (inRange ps (24 + 8 * plen)) ⋆ _) m7)
      let cpRest : Mem 64 → Prop :=
        QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar4
          (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) (scrCap - (8 * plen + 80 * d)) ⋆
        cell64 ps cPs ⋆ cell64 (ps + 8#64) 0#64 ⋆
        cell64 (ps + 16#64) (BitVec.ofNat 64 plen) ⋆ MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
        AcbSlotsAt boxes d ⋆
        WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
          QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat)) (cap - nr.toNat)) dRoots3 ⋆
        FmpqPolyAt st3 pPtr P ⋆ R
      refine wp_loop_vars1 (fun iC => plen - iC.toNat) (fun iC mC =>
        ∃ wsC : List (BitVec 64), iC.toNat ≤ plen ∧ wsC.length = plen ∧
          wsC.take iC.toNat = wsPb.take iC.toNat ∧ (array64 cPs wsC ⋆ cpRest) mC) ?_ ?_
      · rintro _ iC mC hBackC ⟨wsC, hiCLe, hwsCL, htkC, hmC⟩
        fguard_split hiCLt hiCGe
        · have hiCNat : iC.toNat < plen := by rw [hplenBv] at hiCLt; exact hiCLt
          have hiPb : iC.toNat < wsPb.length := hwsL.symm ▸ hiCNat
          have hiWsC : iC.toNat < wsC.length := hwsCL.symm ▸ hiCNat
          have hiC8 : iC * 8 = BitVec.ofNat 64 (8 * iC.toNat) :=
            qa_bv64_mul_const (x := iC) (c := 8)
              (qa_mul8_lt64 (Nat.lt_trans hiCNat hplen54)) (by decide)
          have hldCPs : loadVal mC i64 ps = some cPs := loadVal_cell64 (fperm% [cpRest] hmC)
          have hldPb : loadVal mC i64 (pbuf + BitVec.ofNat 64 (8 * iC.toNat)) =
              some (wsPb[iC.toNat]'hiPb) := loadVal_array64 hiPb (fperm% [cpRest] hmC)
          obtain ⟨hsSt, hmSt⟩ := store_array64 (wsPb[iC.toNat]'hiPb) hiWsC
            (fperm% hmC : (array64 cPs wsC ⋆ _) mC)
          refine ⟨cPs, hldCPs, ?_⟩; fsteps_straight; rw [hiC8]
          refine ⟨wsPb[iC.toNat]'hiPb, hldPb, hsSt, ?_⟩
          have hiC1 := qa_add1_lt54 hiCLe hplen54
          have htk' := q_list_take_set_eq htkC hiPb rfl hiWsC
          dsimp only [lift2, Arg.val]; fsteps_straight
          exact hBackC (iC + 1#64) _ (hiC1 ▸ qa_sub_succ_lt hiCNat)
            ⟨wsC.set iC.toNat (wsPb[iC.toNat]'hiPb),
              hiC1 ▸ hiCNat, by simp [hwsCL], by rw [hiC1]; exact htk', fperm% hmSt⟩
        · have hiCEq : iC.toNat = plen := Nat.le_antisymm hiCLe (hplenBv ▸ hiCGe)
          rw [hiCEq, List.take_of_length_le (Nat.le_of_eq hwsCL),
            List.take_of_length_le (Nat.le_of_eq hwsL)] at htkC
          rw [htkC] at hmC
          obtain ⟨hsLenP, mPs1⟩ := store_cell64 (BitVec.ofNat 64 plen)
            (fperm% [cpRest] hmC : (cell64 (ps + 8#64) 0#64 ⋆ _) mC)
          fsteps_straight; refine ⟨hsLenP, ?_⟩; dsimp only [lift2, Arg.val]
          generalize storeMem mC i64 (ps + 8#64) (BitVec.ofNat 64 plen) = memPs1 at mPs1 ⊢
          have hPsPack := qa_fmpzPolyBufAt_pack_atCap (st := st3) (p := ps)
            (cPtr := cPs) (P := Psf) (hs := wsPb) (d := inRange ps (24 + 8 * plen))
            hPsfNorm (by rw [← hplenEq]; exact hwsL)
            (hplenEq ▸ Nat.lt_trans hplen54 (by decide)) hdenPb3
            (by rw [← hplenEq]; rw [hwsPsLen] at hdPs; exact hdPs)
            (by rw [← hplenEq]; exact fperm% mPs1 :
              (cell64 ps cPs ⋆ cell64 (ps + 8#64) (BitVec.ofNat 64 Psf.length) ⋆
               cell64 (ps + 16#64) (BitVec.ofNat 64 Psf.length) ⋆ array64 cPs wsPb ⋆ _) memPs1)
          rw [← hplenEq] at hPsPack
          have hArbPs := qqbarCtxPtrs_to_arbCtx (fperm% hPsPack :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar4 _ _ ⋆ _) memPs1)
          refine wp_call_spec hAberth ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d),
            scrCap - (8 * plen + 80 * d), st3, Psf, plen, inRange ps (24 + 8 * plen), _,
            hwf3, hPsfNe, by rw [← hplenEq, ← hdEq]; fperm hArbPs,
            fun okAb stAb mAb hokAb01 hwfAb hExt3Ab => ?_⟩
          have hExt0Ab := PoolState.Extends.trans hExt03 hExt3Ab
          refine ⟨?_, ?_⟩
          · rintro rfl allBoxes allZs habL hazL _ habCert habDisj hmAb
            have hctxAb := qqbarCtxPtrs_of_arbCtx (by fperm hmAb)
            fsep_apply [qa_withDom_isoTail_mono hExt3Ab, FmpqPolyAt.mono hExt3Ab] at hctxAb
            have habD : allBoxes.length = d := habL.trans (hdEq ▸ hplenEq ▸ rfl)
            have hazD : allZs.length = d := hazL.trans (hdEq ▸ hplenEq ▸ rfl)
            have hazNd : allZs.Nodup := qa_nodup_of_disj_boxes (habL.trans hazL.symm)
              (fun i hi => (habCert i hi).1) habDisj
            have hazMem : ∀ z ∈ allZs, evalZPolyC Psf z = (0, 0) := fun z hz => by
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
              exact (habCert idx (habL.symm ▸ hazL ▸ hidx)).2.1
            exact qa_filter_aberth_loop_wp hCertReal hAcbSet hdCap hcapLt hPsfNe hdBv hrrLen
              hnrLt hnrCap habD hazD hazNd hazMem habCert
              (BigIntListDenotes.mono hExt3Ab hdenPb3) hwfAb hExt0Ab har4 hExtAr34
              hCons34 (fperm% hctxAb) hJ14
          · rintro rfl hmAb
            rw [← hplenEq, ← hdEq] at hmAb
            have hctxAb := qqbarCtxPtrs_of_arbCtx (by fperm hmAb)
            fsep_apply [FmpqPolyAt.mono hExt3Ab] at hctxAb
            have hAnyAb := qa_qqbarIsoTail_to_anySlots (st := st3) (by rw [hrrLen]; exact hnrCap)
              (by rw [← hrrLen] at hctxAb; exact fperm% hctxAb :
                (WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
                  QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
                    (cap - realRoots.length)) dRoots3 ⋆ _) mAb)
            refine wp_loop_vars3 (fun _ _ kF => d - kF.toNat)
              (fun okF _ _ mF => okF = 0#64 ∧ mAb = mF) ?_ ?_
            · rintro _ okF ocF kF _ _ ⟨rfl, rfl⟩
              have hDead2 := withDom_toMemDom (fperm% hAnyAb :
                (WithDom (FmpzPolyAtCap stAb ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆ _) mAb)
              fguard_split hkFLt hkFGe
              · fguard; fsteps_straight
                exact hJ14 iC 0#64 ocF mAb ⟨stAb, ar4, inRange ps (24 + 8 * plen),
                  Or.inl rfl, hwfAb, hExt0Ab, har4, hExtAr34, hCons34,
                  fun h => absurd h (by decide), fun _ => fperm% hDead2⟩
              · fsteps_straight
                exact hJ14 iC 0#64 ocF mAb ⟨stAb, ar4, inRange ps (24 + 8 * plen),
                  Or.inl rfl, hwfAb, hExt0Ab, har4, hExtAr34, hCons34,
                  fun h => absurd h (by decide), fun _ => fperm% hDead2⟩
            · intro _ hJ; fsteps_straight; exact hJ 0#64 nr 0#64 mAb ⟨rfl, rfl⟩
      · intro _ hJ; fsteps_straight
        exact hJ 0#64 m7 ⟨wsPs, Nat.zero_le _, hwsPsLen, by simp,
          by rw [hwsPsLen, hrrLen] at hmPsU; exact fperm% [cpRest] hmPsU⟩

end

end LeanQbe.T.Examples.Flint.Proofs
