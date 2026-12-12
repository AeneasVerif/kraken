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
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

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
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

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
      array64 cPtr (hs ++ tail)) m := by framecalc using hm
  obtain ⟨mH, mA, hu, _, hH, hA⟩ := sep_iff.mp h0
  have hHr : region p 24 mH := by
    have ha : array64 p [cPtr, BitVec.ofNat 64 P.length,
        BitVec.ofNat 64 (hs.length + tail.length)] mH := by unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) ha
  have hAr : region cPtr (8 * (hs.length + tail.length)) mA := by
    have hlen : (hs ++ tail).length = hs.length + tail.length := List.length_append
    simpa [hlen] using array64_to_region (by simp; omega) hA
  intro k
  rw [← hu, union_eq, mem_union_iff, region_to_memDom (by decide) hHr k,
    region_to_memDom (by omega) hAr k]

theorem qa_withDom_sep_pack {P Q : Mem 64 → Prop} {d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom P d1 ⋆ WithDom Q d2 ⋆ R) m) :
    (WithDom (P ⋆ Q) (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have h0 : ((WithDom P d1 ⋆ WithDom Q d2) ⋆ R) m := by framecalc using hm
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
  have hm0 : (QqbarIsoAt st aPtr Pa za ⋆ (QqbarIsoAt st aPtr Pb zb ⋆ R)) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, ⟨_, _, _, _, _, hA⟩, hR1⟩ := sep_iff.mp hm0
  obtain ⟨m2a, m2b, hu2, hd2, ⟨_, _, _, _, _, hB⟩, hR2⟩ := sep_iff.mp hR1
  obtain ⟨ma, mb, hua, hda, ⟨_, cA, _, _, _, _, _, hcA⟩, hmb⟩ := sep_iff.mp hA
  obtain ⟨mc, md, huc, hdc, ⟨_, cB, _, _, _, _, _, hcB⟩, hmd⟩ := sep_iff.mp hB
  have h1 := sep_iff.mpr ⟨ma, mb, hua, hda, hcA, hmb⟩
  have h2 := sep_iff.mpr ⟨m2a, m2b, hu2, hd2, sep_iff.mpr ⟨mc, md, huc, hdc, hcB, hmd⟩, hR2⟩
  have hflat := sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩
  exact cell64_sep_ne (by framecalc using hflat : (cell64 aPtr cA ⋆ cell64 aPtr cB ⋆ _) m) rfl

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
      have hc0 : CReal.ofRat c0 = CReal.ofRat 0 := by grind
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
          hd (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)⟩
        obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        exact hd 0 (k + 1) (by simp) (by simp; omega) (by omega) heq.symm
    exact haux roots hDist
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have h1 := hEach i hi (by omega)
    exact ⟨h1.2.2.1, h1.2.2.2.1⟩
  · intro r hr
    obtain ⟨i, hi, heq⟩ := hComp r hr
    exact List.mem_map.mpr ⟨roots[i]'hi, List.getElem_mem hi, heq⟩

theorem qa_list_swap_adj_perm {α : Type _} (l : List α) {i : Nat}
    (h1 : i + 1 < l.length) :
    let a := l[i]'(by omega)
    let b := l[i + 1]'h1
    List.Perm l (l.take i ++ [b, a] ++ l.drop (i + 2)) := by
  intro a b
  have hsplit : l = l.take i ++ [a, b] ++ l.drop (i + 2) := by
    have hD : l.drop i = a :: b :: l.drop (i + 2) := by
      rw [List.drop_eq_getElem_cons (by omega : i < l.length),
          List.drop_eq_getElem_cons h1]
    calc l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
      _ = l.take i ++ (a :: b :: l.drop (i + 2)) := by rw [hD]
      _ = l.take i ++ [a, b] ++ l.drop (i + 2) := by simp [List.append_assoc]
  have hp :=
    (List.Perm.append_left (l.take i) (List.Perm.swap b a [])).append_right (l.drop (i + 2))
  simpa only [← hsplit, List.append_assoc] using hp

theorem qa_nodup_of_disj_boxes {boxes : List AcbVal} {zs : List CComplex}
    (hlen : boxes.length = zs.length)
    (hmem : ∀ (i : Nat) (hi : i < boxes.length), (boxes[i]'hi).contains (zs[i]'(by omega)))
    (hdisj : ∀ (i j : Nat) (hi : i < boxes.length) (hj : j < boxes.length),
      i ≠ j → ∀ w : CComplex, ¬ ((boxes[i]'hi).contains w ∧ (boxes[j]'hj).contains w)) :
    zs.Nodup := by
  have hdist : ∀ (i j : Nat) (hi : i < zs.length) (hj : j < zs.length),
      i ≠ j → zs[i]'hi ≠ zs[j]'hj := by
    intro i j hi hj hne heq
    have hiB : i < boxes.length := by omega
    have hjB : j < boxes.length := by omega
    have h1 := hmem i hiB
    have h2 := hmem j hjB
    rw [← heq] at h2
    exact hdisj i j hiB hjB hne (zs[i]'hi) ⟨h1, h2⟩
  have haux : ∀ (l : List CComplex),
      (∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j → l[i]'hi ≠ l[j]'hj) →
      l.Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a as ih =>
      intro hd
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih fun i j hi hj hne =>
        hd (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)⟩
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hm
      exact hd 0 (k + 1) (by simp) (by simp; omega) (by omega) heq.symm
  exact haux zs hdist

theorem qa_conserves_bump {ar0 : ArenaState} {al : Nat} {d : BitVec 64 → Prop}
    (hd : ∀ k, d k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k) :
    ar0.Conserves (ar0.bump al) (fun _ => False) d := by
  intro k
  have hr1 : (ar0.bump al).retired k ↔ ar0.retired k := Iff.rfl
  have hdel : ar0.Delta (ar0.bump al) k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k := by
    simp only [ArenaState.Delta, ArenaState.bump]; rw [show ar0.top + al - ar0.top = al by omega]
  have hdk := hd k; grind

/-! ## Fn 14: `qqbar_swap_elem` -/

/-! ## Shared `QqbarIsoAt` Slot-Init & Arena Conservation Helpers (Fns 12 & 15) -/

theorem qa_qqbarHdrSlotsAt_split_one {p : BitVec 64} {n : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : 1 ≤ n)
    (hm : (WithDom (QqbarHdrSlotsAt p n) d ⋆ R) m) :
    ∃ dH dTail : BitVec 64 → Prop, (∀ k, d k ↔ dH k ∨ dTail k) ∧
      (WithDom (QqbarHdrSlot p) dH ⋆
       WithDom (QqbarHdrSlotsAt (p + 104#64) (n - 1)) dTail ⋆ R) m := by
  obtain ⟨m1, m2, hu12, hd12, ⟨hS, hdom⟩, hR⟩ := sep_iff.mp hm
  rw [show n = (n - 1) + 1 by omega] at hS
  obtain ⟨mH, mT, huHT, hdHT, hH, hT⟩ := sep_iff.mp hS
  refine ⟨fun k => k ∈ mH, fun k => k ∈ mT, fun k => ?_, ?_⟩
  · rw [← hdom k, ← huHT, union_eq, mem_union_iff]
  · have h1 : (WithDom (QqbarHdrSlot p) (fun k => k ∈ mH) ⋆
        WithDom (QqbarHdrSlotsAt (p + 104#64) (n - 1)) (fun k => k ∈ mT)) m1 :=
      sep_iff.mpr ⟨mH, mT, huHT, hdHT, ⟨hH, fun _ => Iff.rfl⟩, ⟨hT, fun _ => Iff.rfl⟩⟩
    have h2 := sep_iff.mpr ⟨m1, m2, hu12, hd12, h1, hR⟩
    framecalc using h2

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
  have ha' := qqbarIsoArrayAt_to_anySlots ha
  have hb' := qqbarHdrSlotsAt_to_anySlots hb
  have h0 : (QqbarAnySlotsAt p rs.length ⋆
      QqbarAnySlotsAt (p + BitVec.ofNat 64 (104 * rs.length)) (cap - rs.length)) m1 :=
    sep_iff.mpr ⟨ma, mb, hu, hd, ha', hb'⟩
  have hApp := (qqbarAnySlotsAt_append p rs.length (cap - rs.length) (R := emp) (m := m1)).mp
    (by framecalc using h0)
  rw [show rs.length + (cap - rs.length) = cap by omega] at hApp
  framecalc using hApp

theorem qa_qqbarEmptySlot_split {p : BitVec 64} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarEmptySlot p) d ⋆ R) m) :
    (∀ k, d k ↔ inRange p 24 k ∨ inRange (p + 24#64) 80 k) ∧
    (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hE, hdom⟩, hR⟩ := sep_iff.mp hm
  unfold QqbarEmptySlot at hE
  obtain ⟨mP, mA, huPA, hdPA, ⟨cPtr, hcP⟩, hAcb⟩ := sep_iff.mp hE
  have hPr : region p 24 mP := by
    have ha : array64 p [cPtr, 0#64, 0#64] mP := by unfold array64; framecalc using hcP
    simpa using array64_to_region (by simp) ha
  have hAr : region (p + 24#64) 80 mA := q_acbSlot_to_region80 hAcb
  have hdEq : ∀ k, d k ↔ inRange p 24 k ∨ inRange (p + 24#64) 80 k := fun k => by
    rw [← hdom k, ← huPA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hPr k, region_to_memDom (by decide) hAr k]
  have hBuf : FmpzPolyBufAt p 0 [] mP :=
    ⟨cPtr, Nat.zero_le _, by decide, by
      unfold array64; framecalc using hcP⟩
  have hW : (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64)) m1 :=
    sep_iff.mpr ⟨mP, mA, huPA, hdPA, ⟨hBuf, region_to_memDom (by decide) hPr⟩, hAcb⟩
  have hAll : ((WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hW, hR⟩
  exact ⟨hdEq, by framecalc using hAll⟩

theorem qa_qqbarEmptySlot_to_anySlot {p : BitVec 64} {dP : BitVec 64 → Prop}
    {n : Nat} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyBufAt p n ws) dP ⋆ AcbSlot (p + 24#64) ⋆ R) m) :
    (WithDom (QqbarSlot p) (fun k => dP k ∨ inRange (p + 24#64) 80 k) ⋆ R) m := by
  have h0 : ((WithDom (FmpzPolyBufAt p n ws) dP ⋆ AcbSlot (p + 24#64)) ⋆ R) m := by
    framecalc using hm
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
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 cPtr ws) m1 := by
    framecalc using hsep
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h0
  have hHr : region p 24 mH := by
    have ha : array64 p [cPtr, BitVec.ofNat 64 n, BitVec.ofNat 64 ws.length] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) ha
  have hAr : region cPtr (8 * ws.length) mA := array64_to_region (by omega) hA
  have hdEq : ∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * ws.length) k := fun k => by
    rw [← hdom k, ← huHA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hHr k, region_to_memDom (by omega) hAr k]
  have hflat : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hsep, hR⟩
  exact ⟨cPtr, hle, hlt, hdEq, by framecalc using hflat⟩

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
      AcbAt st (p + 24#64) enc) ⋆ R) m := by framecalc using hm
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
    rw [hdP k, ← hsum]; exact qa_fmpzPolyAt_memDom (by omega) hPsep' k
  have hDomA : MemDom (inRange (p + 24#64) 80) mA := qa_acbAt_memDom hAcb
  have hIso : QqbarIsoAt st p P z0 m1 :=
    ⟨enc, hPne, hRoot, hCont, hUni,
      sep_iff.mpr ⟨mP, mA, huPA, hdPA,
        ⟨hNorm, cPtr, ws.take P.length, ws.drop P.length, htl, by omega, hden, hPsep'⟩, hAcb⟩⟩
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
    intro k; have h := hC12 k; grind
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
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆ _) m)
  have hP : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar1 ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      region scrPtr scrCap ⋆ R) m := by unfold FlintPolyCtxPtrs; framecalc using hu
  have hcov : ∀ k, (dDead k ∨ ar1.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) k := fun k => by
    have hc := hCons k; unfold ArenaState.Delta ArenaState.clearRetired at hc
    simp only [false_or] at hc
    exact hc
  obtain ⟨hs, mRel⟩ := flintPolyCtxPtrs_release_frame (ctx := polyPtr) (pool := poolPtr)
    (arena := arenaPtr) (ar0 := ar0) (arF := ar1) hwf1
    hExt.1 hExt.2.1 hExt.2.2.1 hcov (by framecalc using hP :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar1 ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
         region scrPtr scrCap ⋆ R)) m)
  unfold FlintPolyCtxPtrs at mRel
  exact ⟨hs, qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using mRel :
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
  have hP : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      region scrPtr scrCap ⋆ R) m := by unfold FlintPolyCtxPtrs; framecalc using hu
  have hE := flintPolyCtxPtrs_enter_frame (by framecalc using hP :
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆ _) m)
  unfold FlintPolyCtxPtrs at hE
  have hPk := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hE :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar.clearRetired ⋆ region scrPtr scrCap ⋆ (MemDom ar.retired ⋆ R)) m)
  framecalc using hPk

theorem qa_region_to_array64_sep (n : Nat) (p : BitVec 64) (hlt : n < 2 ^ 58)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 p ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨ws, hlen, harr⟩ := region_to_array64 (k := n) (by omega) h1
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, harr, h2⟩⟩

theorem qa_array64_to_region_sep {p : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hlt : ws.length < 2 ^ 58)
    (hm : (array64 p ws ⋆ R) m) : (region p (8 * ws.length) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, array64_to_region (by omega) h1, h2⟩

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
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_set_self]
    have htakeEq : (ws.set i h).take i = ws.take i := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp only [List.getElem_take, List.getElem_set]
      have hne : i ≠ k := by simp at hk1; omega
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
      AcbAt st (boxes + BitVec.ofNat 64 (80 * kIdx)) (allBoxes[kIdx]'(by omega)) ⋆ R) m)
    (hK : ∀ m' : Mem 64,
      (AcbArrayAt st boxes (keptBoxes ++ [allBoxes[kIdx]'(by omega)]) ⋆
       AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (mIdx + 1))) (kIdx - mIdx) ⋆ R) m' →
        wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var (boxes + BitVec.ofNat 64 (80 * mIdx)),
       Arg.var (boxes + BitVec.ofNat 64 (80 * kIdx)), ()) k) m := by
  by_cases heq : mIdx = kIdx
  · subst heq
    rw [Nat.sub_self] at hm; unfold AcbSlotsAt at hm
    refine wp_call_spec hAcbSet (Or.inr ?_); dsimp only [vals, Arg.val]
    refine ⟨st, allBoxes[mIdx]'(by omega), _, rfl, hwf, by framecalc using hm, fun m' hm' => ?_⟩
    have hApp :=
      (acbArrayAt_append_one (st := st) (vs := keptBoxes) (v := allBoxes[mIdx]'(by omega))
      (p := boxes) (R := R) (m := m')).mp (by rw [hmLen]; framecalc using hm')
    exact hK m' (by rw [Nat.sub_self]; unfold AcbSlotsAt; framecalc using hApp)
  · have hlt : mIdx < kIdx := by omega
    have hsl : AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * mIdx)) (kIdx - mIdx) =
        (AcbSlot (boxes + BitVec.ofNat 64 (80 * mIdx)) ⋆
         AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (mIdx + 1))) (kIdx - mIdx - 1)) := by
      have hn : kIdx - mIdx = (kIdx - mIdx - 1) + 1 := by omega
      conv => lhs; rw [hn]
      change AcbSlot (boxes + BitVec.ofNat 64 (80 * mIdx)) ⋆
        AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * mIdx) + 80#64) (kIdx - mIdx - 1) = _
      rw [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
        ← BitVec.ofNat_add, show 80 * mIdx + 80 = 80 * (mIdx + 1) by omega]
    rw [hsl] at hm
    refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
    refine ⟨st, allBoxes[kIdx]'(by omega), _, hwf, by framecalc using hm, fun m' hm' => ?_⟩
    have hApp :=
      (acbArrayAt_append_one (st := st) (vs := keptBoxes) (v := allBoxes[kIdx]'(by omega))
      (p := boxes) (R := AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (mIdx + 1))) (kIdx - mIdx - 1) ⋆
        AcbAt st (boxes + BitVec.ofNat 64 (80 * kIdx)) (allBoxes[kIdx]'(by omega)) ⋆
          R) (m := m')).mp
      (by rw [hmLen]; framecalc using hm')
    have hSlK := q_acbAt_to_slot_sep
      (by
        framecalc using hApp : (AcbAt st (boxes + BitVec.ofNat 64 (80 * kIdx)) (allBoxes[kIdx]'(by
        omega)) ⋆ _) m')
    have hSlMerge := (acbSlotsAt_append (p := boxes + BitVec.ofNat 64 (80 * (mIdx + 1)))
      (n1 := kIdx - mIdx - 1) (n2 := 1)
      (R := AcbArrayAt st boxes (keptBoxes ++ [allBoxes[kIdx]'(by omega)]) ⋆ R) (m := m')).mp (by
        have ha : boxes + BitVec.ofNat 64 (80 * (mIdx + 1)) +
          BitVec.ofNat 64 (80 * (kIdx - mIdx - 1)) =
            boxes + BitVec.ofNat 64 (80 * kIdx) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        rw [ha]; simp only [AcbSlotsAt]; framecalc using hSlK)
    rw [show kIdx - mIdx - 1 + 1 = kIdx - mIdx by omega] at hSlMerge
    exact hK m' (by framecalc using hSlMerge)

theorem qa_qqbarEmptySlot_to_buf {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarEmptySlot p ⋆ R) m) :
    (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hE, hR⟩ := sep_iff.mp hm
  unfold QqbarEmptySlot at hE
  obtain ⟨mP, mA, huPA, hdPA, ⟨cPtr, hcP⟩, hAcb⟩ := sep_iff.mp hE
  have hPr : region p 24 mP := by
    have ha : array64 p [cPtr, 0#64, 0#64] mP := by unfold array64; framecalc using hcP
    simpa using array64_to_region (by simp) ha
  have hBuf : WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) mP :=
    ⟨⟨cPtr, by simp only [array64]; framecalc using hcP⟩, region_to_memDom (by decide) hPr⟩
  have h1 : (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64)) m1 :=
    sep_iff.mpr ⟨mP, mA, huPA, hdPA, hBuf, hAcb⟩
  have h2 := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR⟩
  framecalc using h2

theorem qa_withDom_sep_split {P Q R : Mem 64 → Prop} {d : BitVec 64 → Prop} {m : Mem 64}
    (hm : (WithDom (P ⋆ Q) d ⋆ R) m) :
    ∃ dP dQ : BitVec 64 → Prop,
      (WithDom P dP ⋆ WithDom Q dQ ⋆ R) m ∧ ∀ k, d k ↔ dP k ∨ dQ k := by
  obtain ⟨m1, m2, hu12, hd12, ⟨hPQ, hdom⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨mP, mQ, huPQ, hdPQ, hP, hQ⟩ := sep_iff.mp hPQ
  refine ⟨fun k => k ∈ mP, fun k => k ∈ mQ, ?_, fun k => ?_⟩
  · have h1 : (WithDom P (fun k => k ∈ mP) ⋆ WithDom Q (fun k => k ∈ mQ)) m1 :=
      sep_iff.mpr ⟨mP, mQ, huPQ, hdPQ, ⟨hP, fun _ => Iff.rfl⟩, ⟨hQ, fun _ => Iff.rfl⟩⟩
    have h2 := sep_iff.mpr ⟨m1, m2, hu12, hd12, h1, hR⟩
    framecalc using h2
  · rw [← hdom k, ← huPQ, union_eq, mem_union_iff]

theorem qa_qqbarIsoArrayAt_split_adj_eq {st : PoolState} (rs : List (FmpzPoly × CComplex))
    (p : BitVec 64) (i : Nat) (hi : i + 1 < rs.length) :
    QqbarIsoArrayAt st p rs =
      (QqbarIsoArrayAt st p (rs.take i) ⋆
       ((QqbarIsoAt st (p + BitVec.ofNat 64 (104 * i)) (rs[i]'(by omega)).1 (rs[i]'(by omega)).2 ⋆
         QqbarIsoAt st (p + BitVec.ofNat 64 (104 * i) + 104#64) (rs[i + 1]'hi).1 (rs[i + 1]'hi).2) ⋆
        QqbarIsoArrayAt st (p + BitVec.ofNat 64 (104 * (i + 2))) (rs.drop (i + 2)))) := by
  funext m; apply propext
  have h := qqbarIsoArrayAt_split_adj (st := st) rs p i hi (R := emp) (m := m)
  constructor
  · intro hm; have h1 := h.mp (by framecalc using hm); framecalc using h1
  · intro hm; have h1 := h.mpr (by framecalc using hm); framecalc using h1

theorem qa_append_iso_withDom {st : PoolState} {p : BitVec 64}
    {rs : List (FmpzPoly × CComplex)} {r : FmpzPoly × CComplex}
    {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarIsoArrayAt st p rs) d1 ⋆
      WithDom (QqbarIsoAt st (p + BitVec.ofNat 64 (104 * rs.length)) r.1 r.2) d2 ⋆ R) m) :
    (WithDom (QqbarIsoArrayAt st p (rs ++ [r])) (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have hP1 := qa_withDom_sep_pack hm
  exact sep_mono (fun m0 ⟨h1, h2⟩ => ⟨by
    have hAp := (qqbarIsoArrayAt_append_one rs p r (R := emp) (m := m0)).mp (by framecalc using h1)
    framecalc using hAp, h2⟩) hP1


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
  unfold qaSortRootsExpr
  refine wp_loop_vars1 (fun idx => d - idx.toNat) (fun idx mIdx =>
    ∃ (stS : PoolState) (rsS : List (FmpzPoly × CComplex)),
      1 ≤ idx.toNat ∧ idx.toNat ≤ d ∧ rsS.length = d ∧
      ComplexRootsCert P rsS ∧ stS.Wf ∧ st.Extends stS ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS ar12 scrPtr scrCap ⋆
       WithDom (QqbarIsoArrayAt stS rootsPtr rsS ⋆
         QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d))
         dRoots12 ⋆
       FmpqPolyAt stS pPtr P ⋆ R) mIdx) ?_ ?_
  · rintro _ idx mIdx hBackIdx ⟨stS, rsS, hidx1, hidxLe, hrsLen, hCertS,
      hwfS, hExt0S, hmIdx⟩
    fbranch hidxLt hidxGe
    · have hidxNat : idx.toNat < d := by rw [hdBv] at hidxLt; exact hidxLt
      refine wp_loop_vars1 (fun j => j.toNat) (fun j mJ =>
        ∃ (stJ : PoolState) (rsJ : List (FmpzPoly × CComplex)),
          j.toNat ≤ idx.toNat ∧ rsJ.length = d ∧
          ComplexRootsCert P rsJ ∧ stJ.Wf ∧ st.Extends stJ ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stJ ar12 scrPtr scrCap ⋆
           WithDom (QqbarIsoArrayAt stJ rootsPtr rsJ ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d))
             dRoots12 ⋆
           FmpqPolyAt stJ pPtr P ⋆ R) mJ) ?_ ?_
      · rintro _ j mJ hBackJ ⟨stJ, rsJ, hjLe, hrsJLen, hCertJ, hwfJ, hExt0J, hmJ⟩
        refine wp_join0 (fun mExJ =>
          ∃ (stE : PoolState) (rsE : List (FmpzPoly × CComplex)),
            rsE.length = d ∧ ComplexRootsCert P rsE ∧ stE.Wf ∧ st.Extends stE ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE ar12 scrPtr scrCap ⋆
             WithDom (QqbarIsoArrayAt stE rootsPtr rsE ⋆
               QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d))
               dRoots12 ⋆
             FmpqPolyAt stE pPtr P ⋆ R) mExJ) ?_ ?_
        · rintro _ mExJ ⟨stE, rsE, hrsELen, hCertE, hwfE, hExt0E, hmExJ⟩
          have hidx1' : (idx + 1#64).toNat = idx.toNat + 1 := q_bv64_add1_toNat (by omega)
          wp_unfold
          exact hBackIdx (idx + 1#64) mExJ (by rw [hidx1']; omega)
            ⟨stE, rsE, by rw [hidx1']; omega, by rw [hidx1']; omega,
             hrsELen, hCertE, hwfE, hExt0E, hmExJ⟩
        · intro _ hJ24
          fbranch hjGt0 hjEq0
          · have hjPos : 0 < j.toNat := hjGt0
            have hj1Lt : j.toNat - 1 + 1 < rsJ.length := by omega
            have hjm1 : (j - 1) * 104 = BitVec.ofNat 64 (104 * (j.toNat - 1)) := by
              apply BitVec.eq_of_toNat_eq
              have h1le : (1 : BitVec 64) ≤ j := by
                rw [BitVec.le_def]; show 1 ≤ j.toNat; omega
              rw [BitVec.toNat_mul, BitVec.toNat_sub_of_le h1le,
                BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
                show (104 : BitVec 64).toNat = 104 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hj104 : j * 104 = BitVec.ofNat 64 (104 * j.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                show (104 : BitVec 64).toNat = 104 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            -- Extract adjacent pair `(j - 1, j)` out of `WithDom`!
            obtain ⟨dArrJ, dTailJ, hmJ1, hdJ⟩ := qa_withDom_sep_split
              (by framecalc using hmJ :
                (WithDom (QqbarIsoArrayAt stJ rootsPtr rsJ ⋆
                  QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d))
                  dRoots12 ⋆ _) mJ)
            have hAdj :=
              qa_qqbarIsoArrayAt_split_adj_eq (st := stJ) rsJ rootsPtr (j.toNat - 1) hj1Lt
            have hStepJ : rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1)) + 104#64 =
                rootsPtr + BitVec.ofNat 64 (104 * j.toNat) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
            rw [hAdj, hStepJ] at hmJ1
            obtain ⟨dPre, dMidPost, hmJ2, hdA1⟩ := qa_withDom_sep_split
              (by framecalc using hmJ1 :
                (WithDom (QqbarIsoArrayAt stJ rootsPtr (rsJ.take (j.toNat - 1)) ⋆ _) dArrJ ⋆ _) mJ)
            obtain ⟨dPairJ, dPost, hmJ3, hdA2⟩ := qa_withDom_sep_split
              (by framecalc using hmJ2 :
                (WithDom ((QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1)))
                  (rsJ[j.toNat - 1]'(by omega)).1 (rsJ[j.toNat - 1]'(by omega)).2 ⋆
                  QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * j.toNat))
                  (rsJ[j.toNat - 1 + 1]'hj1Lt).1 (rsJ[j.toNat - 1 + 1]'hj1Lt).2) ⋆ _) dMidPost ⋆
                    _) mJ)
            obtain ⟨dX1, dX2, hmJ4, hdPair12⟩ := qa_withDom_sep_split
              (by framecalc using hmJ3 :
                (WithDom (QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1))) _ _ ⋆
                  QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * j.toNat)) _ _) dPairJ ⋆ _) mJ)
            have hnePair : rootsPtr + BitVec.ofNat 64 (104 * j.toNat) ≠
                rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1)) := by
              have h1 := withDom_elim (by framecalc using hmJ4 :
                (WithDom (QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * j.toNat)) _ _) dX2 ⋆
                  _) mJ)
              have h2 := withDom_elim (by framecalc using h1 :
                (WithDom (QqbarIsoAt stJ (rootsPtr +
                  BitVec.ofNat 64 (104 * (j.toNat - 1))) _ _) dX1 ⋆ _) mJ)
              exact qa_qqbarIso_ne_of_sep (by framecalc using h2 :
                (QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * j.toNat)) _ _ ⋆
                 QqbarIsoAt stJ (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1))) _ _ ⋆ _) mJ)
            wp_unfold; rw [hj104, hjm1]
            refine wp_call_spec hCmpOrd ?_; dsimp only [vals, Arg.val]
            refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, stJ, ar12,
              (rsJ[j.toNat - 1 + 1]'hj1Lt).1, (rsJ[j.toNat - 1]'(by omega)).1,
              (rsJ[j.toNat - 1 + 1]'hj1Lt).2, (rsJ[j.toNat - 1]'(by omega)).2,
              dX2, dX1, _, hwfJ, har12,
              by unfold QqbarCmpPairDom; simp only [hnePair, ↓reduceIte]; framecalc using hmJ4,
              fun rcC stC mC hwfC hExtJC _ hmC => ?_⟩
            unfold QqbarCmpPairDom at hmC; simp only [hnePair, ↓reduceIte] at hmC
            have hExt0C := PoolState.Extends.trans hExt0J hExtJC
            have hmC1 :=
              sep_mono (P' := WithDom (QqbarIsoArrayAt stC rootsPtr (rsJ.take (j.toNat - 1))) dPre)
              (fun _ ⟨h1, h2⟩ => ⟨QqbarIsoArrayAt.mono hExtJC h1, h2⟩)
              (by
                framecalc using hmC : (WithDom (QqbarIsoArrayAt stJ rootsPtr (rsJ.take (j.toNat -
                1))) dPre ⋆ _) mC)
            have hmC2 :=
              sep_mono (P' :=
              WithDom (QqbarIsoArrayAt stC (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1 + 2)))
                (rsJ.drop (j.toNat - 1 + 2))) dPost)
              (fun _ ⟨h1, h2⟩ => ⟨QqbarIsoArrayAt.mono hExtJC h1, h2⟩)
              (by
                framecalc using hmC1 : (WithDom (QqbarIsoArrayAt stJ (rootsPtr +
                BitVec.ofNat 64 (104 * (j.toNat - 1 + 2)))
                (rsJ.drop (j.toNat - 1 + 2))) dPost ⋆ _) mC)
            have hmC3 := sep_mono (P' := FmpqPolyAt stC pPtr P)
              (fun _ h => FmpqPolyAt.mono hExtJC h)
              (by framecalc using hmC2 : (FmpqPolyAt stJ pPtr P ⋆ _) mC)
            have hPairPack := qa_withDom_iff (fun k => (hdPair12 k).symm)
              (qa_withDom_sep_pack (by framecalc using hmC3 :
                (WithDom (QqbarIsoAt stC (rootsPtr +
                  BitVec.ofNat 64 (104 * (j.toNat - 1))) _ _) dX1 ⋆
                 WithDom (QqbarIsoAt stC (rootsPtr + BitVec.ofNat 64 (104 * j.toNat)) _ _) dX2 ⋆
                   _) mC))
            fbranch hcmpNeg hcmpGe0
            · -- Call `qqbar_swap_elem(ac, &roots_out[j - 1], &roots_out[j])`
              have hArbC := qqbarCtxPtrs_to_arbCtx (by framecalc using hPairPack :
                (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stC ar12 scrPtr scrCap ⋆ _) mC)
              wp_unfold; rw [hjm1, hj104]
              refine wp_call_spec hSwap ?_; dsimp only [vals, Arg.val]
              refine ⟨poolPtr, scrPtr, scrCap, stC,
                (rsJ[j.toNat - 1]'(by omega)).1, (rsJ[j.toNat - 1 + 1]'hj1Lt).1,
                (rsJ[j.toNat - 1]'(by omega)).2, (rsJ[j.toNat - 1 + 1]'hj1Lt).2,
                dPairJ, _, hwfC, by framecalc using hArbC, fun rcSw mSw _ => ⟨?_, ?_⟩⟩
              · rintro rfl hmSw
                have hctxSw := qqbarCtxPtrs_of_arbCtx (by framecalc using hmSw :
                  (ArbCtxPtrs arbPtr poolPtr stC scrPtr scrCap ⋆ _) mSw)
                -- Re-pack swapped `rsJ'`!
                let aEl := rsJ[j.toNat - 1]'(by omega)
                let bEl := rsJ[j.toNat - 1 + 1]'hj1Lt
                let rsSw := rsJ.take (j.toNat - 1) ++ [bEl, aEl] ++ rsJ.drop (j.toNat - 1 + 2)
                have hPermSw : List.Perm rsJ rsSw := qa_list_swap_adj_perm rsJ hj1Lt
                have hSwLen : rsSw.length = d := hPermSw.length_eq.symm.trans hrsJLen
                have hCertSw : ComplexRootsCert P rsSw := complexRootsCert_of_perm hPermSw hCertJ
                have h1 := qa_withDom_iff (fun k => (hdA2 k).symm)
                  (qa_withDom_sep_pack (by framecalc using hctxSw :
                    (WithDom (QqbarIsoAt stC (rootsPtr +
                      BitVec.ofNat 64 (104 * (j.toNat - 1))) bEl.1 bEl.2 ⋆
                      QqbarIsoAt stC (rootsPtr +
                        BitVec.ofNat 64 (104 * j.toNat)) aEl.1 aEl.2) dPairJ ⋆
                     WithDom (QqbarIsoArrayAt stC (rootsPtr +
                       BitVec.ofNat 64 (104 * (j.toNat - 1 + 2)))
                       (rsJ.drop (j.toNat - 1 + 2))) dPost ⋆ _) mSw))
                have h2 := qa_withDom_iff (fun k => (hdA1 k).symm)
                  (qa_withDom_sep_pack (by framecalc using h1 :
                    (WithDom (QqbarIsoArrayAt stC rootsPtr (rsJ.take (j.toNat - 1))) dPre ⋆
                     WithDom ((QqbarIsoAt stC (rootsPtr +
                       BitVec.ofNat 64 (104 * (j.toNat - 1))) bEl.1 bEl.2 ⋆
                       QqbarIsoAt stC (rootsPtr + BitVec.ofNat 64 (104 * j.toNat)) aEl.1 aEl.2) ⋆
                      QqbarIsoArrayAt stC (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1 + 2)))
                        (rsJ.drop (j.toNat - 1 + 2))) dMidPost ⋆ _) mSw))
                have h3 := sep_mono (P := WithDom _ dArrJ)
                  (P' := WithDom (QqbarIsoArrayAt stC rootsPtr rsSw) dArrJ)
                  (fun _ ⟨hm1, hd1⟩ => ⟨by
                    have hSplitSw :=
                      qa_qqbarIsoArrayAt_split_adj_eq (st := stC) rsSw rootsPtr (j.toNat - 1) (by
                      omega)
                    have htk : rsSw.take (j.toNat - 1) = rsJ.take (j.toNat - 1) := by
                      dsimp only [rsSw]
                      rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
                        List.take_take, Nat.min_self]
                    have hdp : rsSw.drop (j.toNat - 1 + 2) = rsJ.drop (j.toNat - 1 + 2) := by
                      dsimp only [rsSw]
                      have hll : (rsJ.take (j.toNat - 1) ++ [bEl,
                        aEl]).length = j.toNat - 1 + 2 := by
                        simp; omega
                      rw [List.drop_append, hll, Nat.sub_self, List.drop_zero,
                        List.drop_eq_nil_of_le (by omega), List.nil_append]
                    have hge1 : rsSw[j.toNat - 1]'(by omega) = bEl := by
                      dsimp only [rsSw]
                      rw [List.getElem_append_left (by simp; omega),
                        List.getElem_append_right (by simp; omega)]
                      simp only [List.length_take,
                        show j.toNat - 1 - min (j.toNat - 1) rsJ.length = 0 by omega,
                        List.getElem_cons_zero]
                    have hge2 : rsSw[j.toNat - 1 + 1]'(by omega) = aEl := by
                      dsimp only [rsSw]
                      rw [List.getElem_append_left (by simp; omega),
                        List.getElem_append_right (by simp; omega)]
                      simp only [List.length_take,
                        show j.toNat - 1 + 1 - min (j.toNat - 1) rsJ.length = 1 by omega,
                        List.getElem_cons_succ, List.getElem_cons_zero]
                    rw [hSplitSw, htk, hdp, hge1, hge2, hStepJ]
                    framecalc using hm1, hd1⟩) h2
                have hSwArr := qa_withDom_iff (fun k => (hdJ k).symm)
                  (qa_withDom_sep_pack (by framecalc using h3 :
                    (WithDom (QqbarIsoArrayAt stC rootsPtr rsSw) dArrJ ⋆
                     WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d))
                       dTailJ ⋆ _) mSw))
                fbranch hswZ hswNz
                · exact absurd hswZ (by decide)
                · have hjm1ToNat : (j - 1#64).toNat = j.toNat - 1 := by
                    have h1le : (1#64 : BitVec 64) ≤ j := by
                      rw [BitVec.le_def]; show 1 ≤ j.toNat; omega
                    rw [BitVec.toNat_sub_of_le h1le]; rfl
                  wp_unfold
                  exact hBackJ (j - 1#64) mSw (by rw [hjm1ToNat]; omega)
                    ⟨stC, rsSw, by rw [hjm1ToNat]; omega, hSwLen, hCertSw,
                     hwfC, hExt0C, by framecalc using hSwArr⟩
              · rintro rfl hmSw
                have hctxSw := qqbarCtxPtrs_of_arbCtx (by framecalc using hmSw :
                  (ArbCtxPtrs arbPtr poolPtr stC scrPtr scrCap ⋆ _) mSw)
                have h1 := qa_withDom_iff (fun k => (hdA2 k).symm)
                  (qa_withDom_sep_pack (by framecalc using hctxSw :
                    (WithDom (QqbarIsoAt stC (rootsPtr +
                      BitVec.ofNat 64 (104 * (j.toNat - 1))) _ _ ⋆
                      QqbarIsoAt stC (rootsPtr + BitVec.ofNat 64 (104 * j.toNat)) _ _) dPairJ ⋆
                     WithDom (QqbarIsoArrayAt stC (rootsPtr +
                       BitVec.ofNat 64 (104 * (j.toNat - 1 + 2)))
                       (rsJ.drop (j.toNat - 1 + 2))) dPost ⋆ _) mSw))
                have h2 := qa_withDom_iff (fun k => (hdA1 k).symm)
                  (qa_withDom_sep_pack (by framecalc using h1 :
                    (WithDom (QqbarIsoArrayAt stC rootsPtr (rsJ.take (j.toNat - 1))) dPre ⋆
                     WithDom _ dMidPost ⋆ _) mSw))
                have h3 := sep_mono (P := WithDom _ dArrJ)
                  (P' := WithDom (QqbarIsoArrayAt stC rootsPtr rsJ) dArrJ)
                  (fun _ ⟨hm1, hd1⟩ => ⟨by
                    rw [qa_qqbarIsoArrayAt_split_adj_eq (st :=
                      stC) rsJ rootsPtr (j.toNat - 1) hj1Lt, hStepJ]
                    framecalc using hm1, hd1⟩) h2
                have hAllBack := qa_withDom_iff (fun k => (hdJ k).symm)
                  (qa_withDom_sep_pack (by framecalc using h3 :
                    (WithDom (QqbarIsoArrayAt stC rootsPtr rsJ) dArrJ ⋆
                     WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d))
                       dTailJ ⋆ _) mSw))
                have hAny := qa_qqbarIsoTail_to_anySlots (by omega)
                  (by rw [← hrsJLen] at hAllBack; framecalc using hAllBack :
                    (WithDom (QqbarIsoArrayAt stC rootsPtr rsJ ⋆
                      QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * rsJ.length))
                        (cap - rsJ.length)) dRoots12 ⋆ _) mSw)
                fbranch hswZ hswNz
                · exact (hQ qqbarErrCount stC ar12 dRoots12 mSw hwfC hExt0C har12
                    hExtAr012 hCons012).2 rfl (by framecalc using hAny)
                · exact absurd rfl hswNz
            · -- `cmp >= 0`: repack `rsJ` and exit inner `j` loop!
              have h1 := qa_withDom_iff (fun k => (hdA2 k).symm)
                (qa_withDom_sep_pack (by framecalc using hPairPack :
                  (WithDom (QqbarIsoAt stC (rootsPtr + BitVec.ofNat 64 (104 * (j.toNat - 1))) _ _ ⋆
                    QqbarIsoAt stC (rootsPtr + BitVec.ofNat 64 (104 * j.toNat)) _ _) dPairJ ⋆
                   WithDom (QqbarIsoArrayAt stC (rootsPtr +
                     BitVec.ofNat 64 (104 * (j.toNat - 1 + 2)))
                     (rsJ.drop (j.toNat - 1 + 2))) dPost ⋆ _) mC))
              have h2 := qa_withDom_iff (fun k => (hdA1 k).symm)
                (qa_withDom_sep_pack (by framecalc using h1 :
                  (WithDom (QqbarIsoArrayAt stC rootsPtr (rsJ.take (j.toNat - 1))) dPre ⋆
                   WithDom _ dMidPost ⋆ _) mC))
              have h3 := sep_mono (P := WithDom _ dArrJ)
                (P' := WithDom (QqbarIsoArrayAt stC rootsPtr rsJ) dArrJ)
                (fun _ ⟨hm1, hd1⟩ => ⟨by
                  rw [qa_qqbarIsoArrayAt_split_adj_eq (st := stC) rsJ rootsPtr (j.toNat - 1) hj1Lt,
                    hStepJ]
                  framecalc using hm1, hd1⟩) h2
              have hAllBack := qa_withDom_iff (fun k => (hdJ k).symm)
                (qa_withDom_sep_pack (by framecalc using h3 :
                  (WithDom (QqbarIsoArrayAt stC rootsPtr rsJ) dArrJ ⋆
                   WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * d)) (cap - d))
                     dTailJ ⋆ _) mC))
              exact hJ24 mC ⟨stC, rsJ, hrsJLen, hCertJ, hwfC, hExt0C, by framecalc using hAllBack⟩
          · exact hJ24 mJ ⟨stJ, rsJ, hrsJLen, hCertJ, hwfJ, hExt0J, hmJ⟩
      · intro _ hJ; wp_unfold
        exact hJ idx mIdx ⟨stS, rsS, Nat.le_refl _, hrsLen, hCertS, hwfS, hExt0S, hmIdx⟩
    · -- Exit insertion sort (`idx >= d`)! Return `d`!
      have hdNeErr : BitVec.ofNat 64 d ≠ qqbarErrCount := by
        intro h0; have := congrArg BitVec.toNat h0
        rw [hdBv] at this; unfold qqbarErrCount at this; simp at this; omega
      exact (hQ (BitVec.ofNat 64 d) stS ar12 dRoots12 mIdx hwfS hExt0S har12
        hExtAr012 hCons012).1 hdNeErr rsS hPne (by rw [hdBv]; exact hrsLen)
        (by rw [hdBv]; exact hdCap) hCertS
        (by rw [hdBv]; framecalc using hmIdx)
  · intro _ hJ; wp_unfold
    exact hJ 1#64 mS0 ⟨st12, allRoots0, by decide, hd1, hallLen0, hCert0,
      hwf12, hExt012, by framecalc using hmR⟩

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

set_option maxHeartbeats 600000 in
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
    (hd1 : 1 ≤ d) (hdCap : d ≤ cap) (hcapLt : cap < 2 ^ 54)
    (_hPlenLt : P.length < 2 ^ 54) (hPsfNorm : zPolyIsNormal Psf) (hPsfNe : Psf ≠ [])
    (_hPsfLeP : Psf.length ≤ P.length) (hplenEq : plen = Psf.length) (hdEq : d = plen - 1)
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
      let z := keptZs[idx]'(by omega)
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
            (_ : keptBoxes'.length = d - nr.toNat) (_ : keptZs'.length = d - nr.toNat),
          cPre'.length = k'.toNat ∧ cPre'.map Prod.snd = keptZs'.take k'.toNat ∧
          (realRoots.map Prod.snd ++ keptZs').Nodup ∧
          (realRoots.map Prod.snd ++ keptZs').length = d ∧
          (∀ z ∈ realRoots.map Prod.snd ++ keptZs', evalQPolyC P z = (0, 0)) ∧
          (∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots.map Prod.snd ++ keptZs') ∧
          (∀ (idx : Nat) (hidx : idx < keptBoxes'.length),
            let b := keptBoxes'[idx]'hidx
            let z := keptZs'[idx]'(by omega)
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
  let slotPtr : BitVec 64 := rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat))
  let dTailL : BitVec 64 → Prop := fun k0 => dSlot k0 ∨ dTail2 k0
  have hdTL : ∀ k0, dTailL k0 ↔ (dSlot k0 ∨ dTail2 k0) := fun _ => Iff.rfl
  unfold qaInitComplexElemExpr
  refine wp_join_vars2 (fun _ okN mN =>
    ∃ (stN : PoolState) (arN : ArenaState) (dRootsN : BitVec 64 → Prop),
      (okN = 0#64 ∨ okN = 1#64) ∧ stN.Wf ∧ st.Extends stN ∧
      arN.Wf ∧ ar.Extends arN ∧ ar.Conserves arN dRoots dRootsN ∧
      (okN = 1#64 → ∃ Pnew : FmpzPoly,
        BigIntListDenotes stN wsPb Psf ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stN arN
          (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
          (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
         AcbArrayAt stN boxes keptBoxes ⋆
         AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (d - nr.toNat)))
           (d - (d - nr.toNat)) ⋆
         WithDom (QqbarIsoArrayAt stN rootsPtr (realRoots ++ (cPre ++ [(Pnew, keptZs[k.toNat]'(by
           omega))])) ⋆
           QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + (k.toNat + 1))))
             (cap - (nr.toNat + (k.toNat + 1)))) dRootsN ⋆
         FmpqPolyAt stN pPtr P ⋆ R) mN) ∧
      (okN = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stN arN
          (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
          (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
         AcbSlotsAt boxes d ⋆
         WithDom (QqbarAnySlotsAt rootsPtr cap) dRootsN ⋆
         FmpqPolyAt stN pPtr P ⋆ R) mN)) ?_ ?_
  · rintro _ iN okN mN ⟨stN, arN, dRootsN, hokN01, hwfN, hExt0N,
      harN, hExtAr0N, hCons0N, hNOk, hNFl⟩
    have hk1 : (k + 1#64).toNat = k.toNat + 1 := q_bv64_add1_toNat (by omega)
    wp_unfold
    refine hBackK iN okN (k + 1#64) mN (by rw [hk1]; omega)
      ⟨stN, arN, dRootsN, hokN01, by rw [hk1]; omega,
       hwfN, hExt0N, harN, hExtAr0N, hCons0N, fun h1 => ?_, hNFl⟩
    obtain ⟨Pnew, hdenPbN, hmNOk⟩ := hNOk h1
    refine ⟨keptBoxes, keptZs, cPre ++ [(Pnew, keptZs[k.toNat]'(by omega))],
      hkbL, hkzL, by simp [hcpL, hk1], ?_, hAllNd, hAllLen, hAllMem,
      hAllComp, hkbCert, hdenPbN, by rw [hk1]; exact hmNOk⟩
    rw [List.map_append, hcpMap, List.map_singleton, hk1,
      List.take_succ_eq_append_getElem (by omega)]
  · intro _ hJ26
    -- `fmpz_poly_fit_length(arena, &slot->poly, plen)`
    obtain ⟨h1L, h2L, h3L, huBuf⟩ := qqbarCtxPtrs_unpack
      (by framecalc using hmBuf :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arL _ _ ⋆ _) mIn)
    refine wp_call_spec hFitLen ?_; dsimp only [vals, Arg.val]
    refine ⟨arL, 0, [], inRange slotPtr 24, _, harL,
      by framecalc using huBuf,
      fun rcF arF wsF dPolyF mF _ harF hExtLF hConsLF _ => ⟨?_, ?_⟩⟩
    · rintro rfl _ hplenWs _ hmF
      have hExtAr0F := ArenaState.Extends.trans hExtAr0L hExtLF
      have hctxF := qqbarCtxPtrs_pack h1L h2L h3L (by framecalc using hmF :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * d))) ⋆
         BiPool.At poolPtr stL ⋆ FlintArenaAt arenaPtr arF ⋆
         region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
           (scrCap - (8 * plen + 80 * d)) ⋆ _) mF)
      fbranch hfitZ hfitNz
      · exact absurd hfitZ (by decide)
      · obtain ⟨cSl, _, hwsFLt, hdPolyF, hmFl⟩ := qa_fmpzPolyBufAt_unpack
          (by framecalc using hctxF :
            (WithDom (FmpzPolyBufAt slotPtr 0 wsF) dPolyF ⋆ _) mF)
        rw [hplenBv] at hplenWs
        -- Copy loop `J28(1)`: `slot->poly.coeffs[0..plen) := pbuf[0..plen)`
        refine wp_loop_vars1 (fun i => plen - i.toNat) (fun i mCp =>
          ∃ wsC : List (BitVec 64), i.toNat ≤ plen ∧ wsC.length = wsF.length ∧
            wsC.take i.toNat = wsPb.take i.toNat ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arF
              (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
              (scrCap - (8 * plen + 80 * d)) ⋆
             cell64 slotPtr cSl ⋆ cell64 (slotPtr + 8#64) 0#64 ⋆
             cell64 (slotPtr + 16#64) (BitVec.ofNat 64 wsF.length) ⋆
             array64 cSl wsC ⋆ AcbSlot (slotPtr + 24#64) ⋆
             array64 pbuf wsPb ⋆ AcbArrayAt stL boxes keptBoxes ⋆
             AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (d - nr.toNat)))
               (d - (d - nr.toNat)) ⋆
             WithDom (QqbarIsoArrayAt stL rootsPtr (realRoots ++ cPre)) dArrL ⋆
             WithDom (QqbarHdrSlotsAt (slotPtr + 104#64) (cap - (nr.toNat + k.toNat) - 1)) dTail2 ⋆
             FmpqPolyAt stL pPtr P ⋆ R) mCp) ?_ ?_
        · rintro _ i mCp hBackCp ⟨wsC, hiLe, hwsCL, htkC, hmCp⟩
          fbranch hiltC higeC
          · have hiNat : i.toNat < plen := by rw [hplenBv] at hiltC; exact hiltC
            have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                show (8 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hldCSl : loadVal mCp i64 slotPtr = some cSl :=
              loadVal_cell64 (by framecalc using hmCp)
            have hldPb : loadVal mCp i64 (pbuf + BitVec.ofNat 64 (8 * i.toNat)) =
                some (wsPb[i.toNat]'(by omega)) :=
              loadVal_array64 (by omega) (by framecalc using hmCp)
            obtain ⟨hsSt, hmSt⟩ := store_array64 (wsPb[i.toNat]'(by omega))
              (by omega : i.toNat < wsC.length)
              (by framecalc using hmCp : (array64 cSl wsC ⋆ _) mCp)
            wp_unfold; rw [hi8]
            refine ⟨cSl, hldCSl, wsPb[i.toNat]'(by omega), hldPb, hsSt, ?_⟩
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := q_bv64_add1_toNat (by omega)
            have htk' := q_list_take_set_eq htkC (by omega : i.toNat < wsPb.length) rfl (by omega)
            exact hBackCp (i + 1#64) _ (by rw [hi1]; omega)
              ⟨wsC.set i.toNat (wsPb[i.toNat]'(by omega)),
                by rw [hi1]; omega, by simp [hwsCL], by rw [hi1]; exact htk',
                by framecalc using hmSt⟩
          · have hiEq : i.toNat = plen := by rw [hplenBv] at higeC; omega
            rw [hiEq, List.take_of_length_le (l := wsPb) (by omega)] at htkC
            obtain ⟨hsLen, mL1⟩ := store_cell64 (BitVec.ofNat 64 plen)
              (by framecalc using hmCp : (cell64 (slotPtr + 8#64) 0#64 ⋆ _) mCp)
            wp_unfold; refine ⟨hsLen, ?_⟩
            generalize storeMem mCp i64 (slotPtr + 8#64) (BitVec.ofNat 64 plen) = memL1 at mL1 ⊢
            -- `acb_set(&slot->enclosure, &boxes[k])`
            have mL1Sp := (acbArrayAt_split_at (st := stL) keptBoxes boxes k.toNat
              (by omega) (m := memL1)).mp (by framecalc using mL1)
            rw [hk80]
            refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
            refine ⟨stL, keptBoxes[k.toNat]'(by omega), _, hwfL,
              by framecalc using mL1Sp, fun mS1 hmS1 => ?_⟩
            have hkbBack := (acbArrayAt_split_at (st := stL) keptBoxes boxes k.toNat
              (by omega) (m := mS1)).mpr (by framecalc using hmS1)
            have hCertK := hkbCert k.toNat (by omega)
            have hdenWsC : BigIntListDenotes stL (wsC.take plen) Psf := by
              rw [htkC]; exact hdenPbL
            have hIsoPack := qa_pack_qqbarIsoAt_withDom
              (p := slotPtr) (cPtr := cSl) (P := Psf) (ws := wsC)
              (enc := keptBoxes[k.toNat]'(by omega)) (z0 := keptZs[k.toNat]'(by omega))
              (dP := dPolyF) (m := mS1) hPsfNorm hPsfNe (by omega) (by omega)
              (by rw [← hplenEq]; exact hdenWsC) hCertK.2.1 hCertK.1 hCertK.2.2
              (by rw [hwsCL]; exact hdPolyF)
              (by rw [hwsCL, ← hplenEq]; framecalc using hkbBack)
            -- Compute `ar.Conserves arF dRoots (dArrL ∨ dTail2 ∨ (dPolyF ∨ inRange (slotPtr+24)
            -- 80))`
            let dSlotF : BitVec 64 → Prop := fun k0 => dPolyF k0 ∨ inRange (slotPtr + 24#64) 80 k0
            have hConsSlotF : arL.Conserves arF dSlot dSlotF := fun k0 => by
              have h1 := hConsLF k0; have h2 := hdSlotEq k0
              dsimp only [dSlotF]; grind
            have hCons0F : ar.Conserves arF dRoots (fun k0 => (dArrL k0 ∨ dTail2 k0) ∨ dSlotF k0) :=
              qa_conserves_sub_step hExtAr0L hExtLF harF
                (qa_conserves_rhs_iff hCons0L fun k0 => by
                  have h1 := hdRL k0; have h2 := hdTL k0; grind)
                hConsSlotF
            -- `qqbar_simplify_poly(ctx, slot)`
            refine wp_call_spec hSimplify ?_; dsimp only [vals, Arg.val]
            refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr,
              scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d),
              scrCap - (8 * plen + 80 * d), stL, arF, Psf,
              keptZs[k.toNat]'(by omega), dSlotF, _, hwfL, harF,
              by framecalc using hIsoPack,
              fun rcS stS arS dSlotS mS2 _ hwfS hExtLS harS hExtFS hConsFS => ⟨?_, ?_⟩⟩
            · rintro rfl Pnew hmS2
              have hExt0S := PoolState.Extends.trans hExt0L hExtLS
              have hExtAr0S := ArenaState.Extends.trans hExtAr0F hExtFS
              have hCons0S := qa_conserves_sub_step hExtAr0F hExtFS harS hCons0F hConsFS
              have hmS2a := sep_mono (P' := AcbArrayAt stS boxes keptBoxes)
                (fun _ h => AcbArrayAt.mono hExtLS h)
                (by framecalc using hmS2 : (AcbArrayAt stL boxes keptBoxes ⋆ _) mS2)
              have hmS2b :=
                sep_mono (P' := WithDom (QqbarIsoArrayAt stS rootsPtr (realRoots ++ cPre)) dArrL)
                (fun _ ⟨h1, h2⟩ => ⟨QqbarIsoArrayAt.mono hExtLS h1, h2⟩)
                (by
                  framecalc using hmS2a :
                  (WithDom (QqbarIsoArrayAt stL rootsPtr (realRoots ++ cPre)) dArrL ⋆ _) mS2)
              have hmS2c := sep_mono (P' := FmpqPolyAt stS pPtr P)
                (fun _ h => FmpqPolyAt.mono hExtLS h)
                (by framecalc using hmS2b : (FmpqPolyAt stL pPtr P ⋆ _) mS2)
              -- Append `slotPtr` onto `QqbarIsoArrayAt stS rootsPtr (realRoots ++ cPre)`
              have hAppW := qa_append_iso_withDom
                (rs := realRoots ++ cPre)
                (r := (Pnew, keptZs[k.toNat]'(by omega)))
                (by rw [List.length_append, hrrLen, hcpL]; framecalc using hmS2c :
                  (WithDom (QqbarIsoArrayAt stS rootsPtr (realRoots ++ cPre)) dArrL ⋆
                   WithDom (QqbarIsoAt stS (rootsPtr +
                     BitVec.ofNat 64 (104 * (realRoots ++ cPre).length))
                     Pnew (keptZs[k.toNat]'(by omega))) dSlotS ⋆ _) mS2)
              rw [List.append_assoc] at hAppW
              have hStep104 : slotPtr + 104#64 =
                  rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + (k.toNat + 1))) := by
                dsimp only [slotPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
              have hSub104 : cap - (nr.toNat + k.toNat) - 1 = cap - (nr.toNat + (k.toNat + 1)) :=
                by omega
              rw [hStep104, hSub104] at hAppW
              have hAllPack := qa_withDom_sep_pack (by framecalc using hAppW :
                (WithDom (QqbarIsoArrayAt stS rootsPtr
                  (realRoots ++ (cPre ++ [(Pnew, keptZs[k.toNat]'(by omega))])))
                  (fun k0 => dArrL k0 ∨ dSlotS k0) ⋆
                 WithDom (QqbarHdrSlotsAt (rootsPtr +
                   BitVec.ofNat 64 (104 * (nr.toNat + (k.toNat + 1))))
                   (cap - (nr.toNat + (k.toNat + 1)))) dTail2 ⋆ _) mS2)
              exact hJ26 i 1#64 mS2 ⟨stS, arS, fun k0 => (dArrL k0 ∨ dSlotS k0) ∨ dTail2 k0,
                Or.inr rfl, hwfS, hExt0S, harS, hExtAr0S,
                qa_conserves_rhs_iff hCons0S (fun k0 => by grind),
                fun _ => ⟨Pnew, BigIntListDenotes.mono hExtLS hdenPbL, by framecalc using hAllPack⟩,
                fun h => absurd h (by decide)⟩
            · rintro rfl hmS2
              have hExt0S := PoolState.Extends.trans hExt0L hExtLS
              have hExtAr0S := ArenaState.Extends.trans hExtAr0F hExtFS
              have hCons0S := qa_conserves_sub_step hExtAr0F hExtFS harS hCons0F hConsFS
              have hmS2c := sep_mono (P' := FmpqPolyAt stS pPtr P)
                (fun _ h => FmpqPolyAt.mono hExtLS h)
                (by framecalc using hmS2 : (FmpqPolyAt stL pPtr P ⋆ _) mS2)
              have hBxSl := sep_mono (P := AcbArrayAt stL boxes keptBoxes)
                (P' := AcbSlotsAt boxes (d - nr.toNat))
                (fun _ ha => hkbL ▸ acbArrayAt_to_slots ha)
                (by framecalc using hmS2c : (AcbArrayAt stL boxes keptBoxes ⋆ _) mS2)
              have hBxAll := (acbSlotsAt_append (p := boxes) (n1 := d - nr.toNat)
                (n2 := d - (d - nr.toNat)) (m := mS2)).mp (by framecalc using hBxSl)
              rw [show d - nr.toNat + (d - (d - nr.toNat)) = d by omega] at hBxAll
              -- Weaken `realRoots ++ cPre`, `QqbarSlot slotPtr`, `dTail2` -> `QqbarAnySlotsAt
              -- rootsPtr cap`
              have hAny1 := qa_withDom_sep_pack (by framecalc using hBxAll :
                (WithDom (QqbarSlot slotPtr) dSlotS ⋆
                 WithDom (QqbarHdrSlotsAt (slotPtr + 104#64) (cap - (nr.toNat + k.toNat) -
                   1)) dTail2 ⋆ _) mS2)
              have hAny2 := qa_withDom_sep_pack (by framecalc using hAny1 :
                (WithDom (QqbarIsoArrayAt stL rootsPtr (realRoots ++ cPre)) dArrL ⋆
                 WithDom (QqbarSlot slotPtr ⋆ QqbarHdrSlotsAt (slotPtr + 104#64)
                   (cap - (nr.toNat + k.toNat) - 1)) (fun k0 => dSlotS k0 ∨ dTail2 k0) ⋆ _) mS2)
              have hAnyAll := sep_mono (P := WithDom _ (fun k0 => dArrL k0 ∨ dSlotS k0 ∨ dTail2 k0))
                (P' := WithDom (QqbarAnySlotsAt rootsPtr cap)
                  (fun k0 => dArrL k0 ∨ dSlotS k0 ∨ dTail2 k0))
                (fun m0 ⟨h1, h2⟩ => ⟨by
                  obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp h1
                  obtain ⟨mb1, mb2, hu2, hd2, hb1, hb2⟩ := sep_iff.mp hb
                  have hTailA : QqbarAnySlotsAt slotPtr (cap - (nr.toNat + k.toNat)) mb := by
                    rw [show cap - (nr.toNat + k.toNat) = (cap - (nr.toNat + k.toNat) - 1) + 1 by
                      omega]
                    exact sep_iff.mpr ⟨mb1, mb2, hu2, hd2, Or.inl hb1,
                      qqbarHdrSlotsAt_to_anySlots hb2⟩
                  have hPreA : QqbarAnySlotsAt rootsPtr (nr.toNat + k.toNat) ma := by
                    have := qqbarIsoArrayAt_to_anySlots ha
                    rwa [List.length_append, hrrLen, hcpL] at this
                  have hAp := (qqbarAnySlotsAt_append rootsPtr (nr.toNat + k.toNat)
                    (cap - (nr.toNat + k.toNat)) (R := emp) (m := m0)).mp
                    (by have h := sep_iff.mpr ⟨ma, mb, hu1, hd1, hPreA, hTailA⟩; framecalc using h)
                  rw [show nr.toNat + k.toNat + (cap - (nr.toNat + k.toNat)) = cap by omega] at hAp
                  framecalc using hAp, h2⟩) hAny2
              exact hJ26 i 0#64 mS2 ⟨stS, arS, fun k0 => dArrL k0 ∨ dSlotS k0 ∨ dTail2 k0,
                Or.inl rfl, hwfS, hExt0S, harS, hExtAr0S,
                qa_conserves_rhs_iff hCons0S (fun k0 => by grind),
                fun h => absurd h (by decide), fun _ => by framecalc using hAnyAll⟩
        · intro _ hJ; wp_unfold
          exact hJ 0#64 mF ⟨wsF, Nat.zero_le _, rfl, by simp, by framecalc using hmFl⟩
    · rintro rfl _ _ hmF
      have hctxF := qqbarCtxPtrs_pack h1L h2L h3L (by framecalc using hmF :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * d))) ⋆
         BiPool.At poolPtr stL ⋆ FlintArenaAt arenaPtr arL ⋆
         region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
           (scrCap - (8 * plen + 80 * d)) ⋆ _) mF)
      have hSl0 := qa_qqbarEmptySlot_to_anySlot (by framecalc using hctxF :
        (WithDom (FmpzPolyBufAt slotPtr 0 []) (inRange slotPtr 24) ⋆ AcbSlot (slotPtr + 24#64) ⋆
          _) mF)
      have hSl0' := qa_withDom_iff (fun k0 => (hdSlotEq k0).symm) hSl0
      have hBxSl := sep_mono (P := AcbArrayAt stL boxes keptBoxes)
        (P' := AcbSlotsAt boxes (d - nr.toNat))
        (fun _ ha => hkbL ▸ acbArrayAt_to_slots ha)
        (by framecalc using hSl0' : (AcbArrayAt stL boxes keptBoxes ⋆ _) mF)
      have hBxAll := (acbSlotsAt_append (p := boxes) (n1 := d - nr.toNat)
        (n2 := d - (d - nr.toNat)) (m := mF)).mp (by framecalc using hBxSl)
      rw [show d - nr.toNat + (d - (d - nr.toNat)) = d by omega] at hBxAll
      have hAny1 := qa_withDom_iff (fun k0 => (hdTL k0).symm)
        (qa_withDom_sep_pack (by framecalc using hBxAll :
          (WithDom (QqbarSlot slotPtr) dSlot ⋆
           WithDom (QqbarHdrSlotsAt (slotPtr + 104#64) (cap - (nr.toNat + k.toNat) - 1)) dTail2 ⋆
             _) mF))
      have hAny2 := qa_withDom_iff (fun k0 => (hdRL k0).symm)
        (qa_withDom_sep_pack (by framecalc using hAny1 :
          (WithDom (QqbarIsoArrayAt stL rootsPtr (realRoots ++ cPre)) dArrL ⋆
           WithDom (QqbarSlot slotPtr ⋆ QqbarHdrSlotsAt (slotPtr + 104#64)
             (cap - (nr.toNat + k.toNat) - 1)) dTailL ⋆ _) mF))
      have hAnyAll := sep_mono (P := WithDom _ dRootsL)
        (P' := WithDom (QqbarAnySlotsAt rootsPtr cap) dRootsL)
        (fun m0 ⟨h1, h2⟩ => ⟨by
          obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp h1
          obtain ⟨mb1, mb2, hu2, hd2, hb1, hb2⟩ := sep_iff.mp hb
          have hTailA : QqbarAnySlotsAt slotPtr (cap - (nr.toNat + k.toNat)) mb := by
            rw [show cap - (nr.toNat + k.toNat) = (cap - (nr.toNat + k.toNat) - 1) + 1 by omega]
            exact sep_iff.mpr ⟨mb1, mb2, hu2, hd2, Or.inl hb1, qqbarHdrSlotsAt_to_anySlots hb2⟩
          have hPreA : QqbarAnySlotsAt rootsPtr (nr.toNat + k.toNat) ma := by
            have := qqbarIsoArrayAt_to_anySlots ha
            rwa [List.length_append, hrrLen, hcpL] at this
          have hAp := (qqbarAnySlotsAt_append rootsPtr (nr.toNat + k.toNat)
            (cap - (nr.toNat + k.toNat)) (R := emp) (m := m0)).mp
            (by have h := sep_iff.mpr ⟨ma, mb, hu1, hd1, hPreA, hTailA⟩; framecalc using h)
          rw [show nr.toNat + k.toNat + (cap - (nr.toNat + k.toNat)) = cap by omega] at hAp
          framecalc using hAp, h2⟩) hAny2
      fbranch hfitZ hfitNz
      · exact hJ26 iL 0#64 mF ⟨stL, arL, dRootsL, Or.inl rfl, hwfL, hExt0L,
          harL, hExtAr0L, hCons0L, fun h => absurd h (by decide),
          fun _ => by framecalc using hAnyAll⟩
      · exact absurd rfl hfitNz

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
      (_ : keptBoxes.length = d - nr.toNat) (_ : keptZs.length = d - nr.toNat),
      (realRoots.map Prod.snd ++ keptZs).Nodup ∧
      (realRoots.map Prod.snd ++ keptZs).length = d ∧
      (∀ z ∈ realRoots.map Prod.snd ++ keptZs, evalQPolyC P z = (0, 0)) ∧
      (∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots.map Prod.snd ++ keptZs) ∧
      (∀ (idx : Nat) (hidx : idx < keptBoxes.length),
        let b := keptBoxes[idx]'hidx
        let z := keptZs[idx]'(by omega)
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
  unfold qaInitComplexLoopExpr
  refine wp_loop_vars3 (fun _ _ k => (d - nr.toNat) - k.toNat)
    (fun _ okL k mL =>
      ∃ (stL : PoolState) (arL : ArenaState) (dRootsL : BitVec 64 → Prop),
        (okL = 0#64 ∨ okL = 1#64) ∧ k.toNat ≤ d - nr.toNat ∧
        stL.Wf ∧ st.Extends stL ∧ arL.Wf ∧ ar.Extends arL ∧
        ar.Conserves arL dRoots dRootsL ∧
        (okL = 1#64 → ∃ (keptBoxes : List AcbVal) (keptZs : List CComplex)
            (cPre : List (FmpzPoly × CComplex))
            (_ : keptBoxes.length = d - nr.toNat) (_ : keptZs.length = d - nr.toNat),
          cPre.length = k.toNat ∧ cPre.map Prod.snd = keptZs.take k.toNat ∧
          (realRoots.map Prod.snd ++ keptZs).Nodup ∧
          (realRoots.map Prod.snd ++ keptZs).length = d ∧
          (∀ z ∈ realRoots.map Prod.snd ++ keptZs, evalQPolyC P z = (0, 0)) ∧
          (∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots.map Prod.snd ++ keptZs) ∧
          (∀ (idx : Nat) (hidx : idx < keptBoxes.length),
            let b := keptBoxes[idx]'hidx
            let z := keptZs[idx]'(by omega)
            b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
            ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
          BigIntListDenotes stL wsPb Psf ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arL
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
           AcbArrayAt stL boxes keptBoxes ⋆
           AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (d - nr.toNat)))
             (d - (d - nr.toNat)) ⋆
           WithDom (QqbarIsoArrayAt stL rootsPtr (realRoots ++ cPre) ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat)))
               (cap - (nr.toNat + k.toNat))) dRootsL ⋆
           FmpqPolyAt stL pPtr P ⋆ R) mL) ∧
        (okL = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arL
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆ array64 pbuf wsPb ⋆
           AcbSlotsAt boxes d ⋆
           WithDom (QqbarAnySlotsAt rootsPtr cap) dRootsL ⋆
           FmpqPolyAt stL pPtr P ⋆ R) mL)) ?_ ?_
  · rintro _ iL okL k mL hBackK ⟨stL, arL, dRootsL, hokL01, hkLe,
      hwfL, hExt0L, harL, hExtAr0L, hCons0L, hOkL, hFlL⟩
    fbranch hkLt hkGe
    · fbranch hokLNz hokLZ
      · have hkNat : k.toNat < d - nr.toNat := by rw [hncBv] at hkLt; exact hkLt
        have hokL1 : okL = 1#64 := by
          rcases hokL01 with h0 | h1; exact absurd h0 hokLNz; exact h1
        obtain ⟨keptBoxes, keptZs, cPre, hkbL, hkzL, hcpL, hcpMap,
          hAllNd, hAllLen, hAllMem, hAllComp, hkbCert, hdenPbL, hmL1⟩ := hOkL hokL1
        have hnrk : (nr + k) * 104 = BitVec.ofNat 64 (104 * (nr.toNat + k.toNat)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
            show (104 : BitVec 64).toNat = 104 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
        have hk80 : k * 80 = BitVec.ofNat 64 (80 * k.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
            show (80 : BitVec 64).toNat = 80 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        -- Extract slot `roots_out[nr + k]` out of `WithDom`
        obtain ⟨dArrL, dTailL, hm1, hdRL⟩ := qa_withDom_sep_split
          (by framecalc using hmL1 :
            (WithDom (QqbarIsoArrayAt stL rootsPtr (realRoots ++ cPre) ⋆
              QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat)))
                (cap - (nr.toNat + k.toNat))) dRootsL ⋆ _) mL)
        obtain ⟨dSlot, dTail2, hdTL, hm2⟩ := qa_qqbarHdrSlotsAt_split_one (by omega)
          (by framecalc using hm1 :
            (WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat)))
              (cap - (nr.toNat + k.toNat))) dTailL ⋆ _) mL)
        let slotPtr : BitVec 64 := rootsPtr + BitVec.ofNat 64 (104 * (nr.toNat + k.toNat))
        -- `qqbar_init(slot)` (inside `WithDom`)
        obtain ⟨mSl, mRestSl, huSl, hdSl, ⟨hHdrSl, hdomSl⟩, hRestSl⟩ := sep_iff.mp
          (by framecalc using hm2 : (WithDom (QqbarHdrSlot slotPtr) dSlot ⋆ _) mL)
        wp_unfold; rw [hnrk]
        refine wp_call_spec hQqbarInit ?_; dsimp only [vals, Arg.val]
        refine ⟨_, sep_iff.mpr ⟨mSl, mRestSl, huSl, hdSl, hHdrSl, hRestSl⟩, fun mIn hmIn => ?_⟩
        -- Wait: `qqbar_init` preserves the exact 104-byte domain `inRange slotPtr 104`!
        -- Recover `WithDom (QqbarEmptySlot slotPtr) dSlot` directly via `inRange`!
        have hdSlotEq : ∀ k0, dSlot k0 ↔ inRange slotPtr 24 k0 ∨ inRange (slotPtr + 24#64) 80 k0 :=
          by
          obtain ⟨ma, mb, hua, _, ⟨w0, w1, w2, hH⟩, hAcb⟩ := sep_iff.mp hHdrSl
          have hHr : region slotPtr 24 ma := by
            have ha : array64 slotPtr [w0, w1, w2] ma := by unfold array64; framecalc using hH
            simpa using array64_to_region (by simp) ha
          have hAr : region (slotPtr + 24#64) 80 mb := q_acbSlot_to_region80 hAcb
          intro k0; rw [← hdomSl k0, ← hua, union_eq, mem_union_iff,
            region_to_memDom (by decide) hHr k0, region_to_memDom (by decide) hAr k0]
        have hmBuf := qa_qqbarEmptySlot_to_buf hmIn
        -- Join `J26(2)`: `(i, ok)` after `if (fmpz_poly_fit_length == 0) ok = 0 else { copy +
        -- acb_set + simplify }`
        exact qa_init_complex_elem_wp hAcbSet hFitLen hSimplify hd1 hdCap hcapLt hPlenLt
          hPsfNorm hPsfNe hPsfLeP hplenEq hdEq hplenBv hwsL hrrLen hnrLt hkNat hk80 hkbL
          hkzL hcpL hcpMap hAllNd hAllLen hAllMem hAllComp hkbCert hdenPbL hwfL hExt0L
          harL hExtAr0L hCons0L (fun k0 => by rw [hdRL k0, hdTL k0]) hdSlotEq
          (by framecalc using hmBuf) hBackK
      · wp_unfold; rw [hokLZ]
        exact hJ12 iL 0#64 mL ⟨stL, arL, dRootsL, Or.inl rfl, hwfL, hExt0L,
          harL, hExtAr0L, hCons0L, fun h => absurd h (by decide),
          fun _ => hFlL hokLZ⟩
    · -- Exit `k` loop (`k >= nc`)!
      have hkEq : k.toNat = d - nr.toNat := by rw [hncBv] at hkGe; omega
      rcases hokL01 with rfl | rfl
      · exact hJ12 iL 0#64 mL ⟨stL, arL, dRootsL, Or.inl rfl, hwfL, hExt0L,
          harL, hExtAr0L, hCons0L, fun h => absurd h (by decide), fun _ => hFlL rfl⟩
      · obtain ⟨kb, kz, cPre, hkbL, hkzL, hcpL, hcpMap, hAllNd, hAllLen,
          hAllMem, hAllComp, _, _, hmL1⟩ := hOkL rfl
        have hBxSl := sep_mono (P := AcbArrayAt stL boxes kb)
          (P' := AcbSlotsAt boxes (d - nr.toNat))
          (fun _ ha => hkbL ▸ acbArrayAt_to_slots ha)
          (by framecalc using hmL1 : (AcbArrayAt stL boxes kb ⋆ _) mL)
        have hBxAll := (acbSlotsAt_append (p := boxes) (n1 := d - nr.toNat)
          (n2 := d - (d - nr.toNat)) (m := mL)).mp (by framecalc using hBxSl)
        rw [show d - nr.toNat + (d - (d - nr.toNat)) = d by omega,
          show nr.toNat + k.toNat = d by omega] at hBxAll
        have hMapEq : (realRoots ++ cPre).map Prod.snd = realRoots.map Prod.snd ++ kz := by
          rw [List.map_append, hcpMap, hkEq, List.take_of_length_le (by omega)]
        have hCertFinal : ComplexRootsCert P (realRoots ++ cPre) :=
          complexRootsCert_of_nodup (by simp [hrrLen, hcpL]; omega)
            (fun r hr => hAllMem r.2 (hMapEq ▸ List.mem_map_of_mem hr))
            (hMapEq ▸ hAllNd) (fun z hz => hMapEq ▸ hAllComp z hz)
        exact hJ12 iL 1#64 mL ⟨stL, arL, dRootsL, Or.inr rfl, hwfL, hExt0L,
          harL, hExtAr0L, hCons0L,
          fun _ => ⟨realRoots ++ cPre, by simp [hrrLen, hcpL]; omega,
            hCertFinal, by framecalc using hBxAll⟩,
          fun h => absurd h (by decide)⟩
  · intro _ hJ; wp_unfold
    refine hJ i14 ok18 0#64 m15 ⟨st14, ar3, dRoots3, hok18, Nat.zero_le _,
      hwf14, hExt014, har3, hExtAr03, hCons03, fun h1 => ?_, hFl18⟩
    obtain ⟨kb, kz, hkbL, hkzL, hNd, hAl, hAm, hAc, hkbC, hden14, hm18⟩ := hOk18 h1
    exact ⟨kb, kz, [], hkbL, hkzL, rfl, rfl, hNd, hAl, hAm, hAc, hkbC, hden14, by
      simp only [List.append_nil]; exact hm18⟩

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
      let z := allZs[idx]'(by omega)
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
          (_ : keptBoxes.length = outCnt.toNat - nr.toNat)
          (_ : keptZs.length = outCnt.toNat - nr.toNat),
          allZs'.Nodup ∧ allZs'.length = d ∧
          (∀ z ∈ allZs', evalZPolyC Psf z = (0, 0)) ∧
          List.Perm allZs' (droppedZs ++ keptZs) ∧
          (∀ z ∈ droppedZs, z.2 = 0) ∧
          (∀ (idx : Nat) (hidx : idx < keptBoxes.length),
            let b := keptBoxes[idx]'hidx
            let z := keptZs[idx]'(by omega)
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
  unfold qaFilterAberthLoopExpr
  refine wp_loop_vars3 (fun _ _ kF => d - kF.toNat)
    (fun okF ocF kF mF =>
      ∃ stF : PoolState,
        (okF = 0#64 ∨ okF = 1#64) ∧ kF.toNat ≤ d ∧
        stF.Wf ∧ st.Extends stF ∧
        (okF = 1#64 → ∃ (keptB : List AcbVal) (keptZ dropZ : List CComplex)
          (_ : nr.toNat ≤ ocF.toNat) (_ : ocF.toNat ≤ d)
          (_ : ocF.toNat - nr.toNat ≤ kF.toNat)
          (_ : keptB.length = ocF.toNat - nr.toNat)
          (_ : keptZ.length = ocF.toNat - nr.toNat),
          List.Perm (allZs.take kF.toNat) (dropZ ++ keptZ) ∧
          (∀ z ∈ dropZ, z.2 = 0) ∧
          (∀ (idx : Nat) (hidx : idx < keptB.length),
            let b := keptB[idx]'hidx
            let z := keptZ[idx]'(by omega)
            b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
            ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
          BigIntListDenotes stF wsPb Psf ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar4
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆
           AcbArrayAt stF boxes keptB ⋆
           AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (ocF.toNat - nr.toNat)))
             (kF.toNat - (ocF.toNat - nr.toNat)) ⋆
           AcbArrayAt stF (boxes + BitVec.ofNat 64 (80 * kF.toNat))
             (allBoxes.drop kF.toNat) ⋆
           WithDom (FmpzPolyAtCap stF ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆
           MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
           WithDom (QqbarIsoArrayAt stF rootsPtr realRoots ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat))
               (cap - nr.toNat)) dRoots3 ⋆
           FmpqPolyAt stF pPtr P ⋆ R) mF) ∧
        (okF = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar4
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆
           AcbSlotsAt boxes d ⋆
           WithDom (FmpzPolyAtCap stF ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆
           MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
           WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots3 ⋆
           FmpqPolyAt stF pPtr P ⋆ R) mF)) ?_ ?_
  · rintro _ okF ocF kF mF hBackF
      ⟨stF, hokF01, hkFLe, hwfF, hExt0F, hOkF, hFlF⟩
    fbranch hkFLt hkFGe
    · fbranch hokFNz hokFZ
      · have hkFNat : kF.toNat < d := by rw [hdBv] at hkFLt; exact hkFLt
        have hokF1 : okF = 1#64 := by
          rcases hokF01 with h0 | h1; exact absurd h0 hokFNz; exact h1
        obtain ⟨keptB, keptZ, dropZ, hnrOc, hocD, hocK, hkbL, hkzL,
          hPermF, hdzF, hkbC, hdenF, hmF1⟩ := hOkF hokF1
        have hkF80 : kF * 80 = BitVec.ofNat 64 (80 * kF.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
            show (80 : BitVec 64).toNat = 80 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        -- Split head of `allBoxes.drop kF.toNat`
        have hDropEq : allBoxes.drop kF.toNat =
            allBoxes[kF.toNat]'(by omega) :: allBoxes.drop (kF.toNat + 1) :=
          List.drop_eq_getElem_cons (by omega)
        rw [hDropEq] at hmF1
        simp only [AcbArrayAt] at hmF1
        have hStepK80 : boxes + BitVec.ofNat 64 (80 * kF.toNat) + 80#64 =
            boxes + BitVec.ofNat 64 (80 * (kF.toNat + 1)) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
        rw [hStepK80] at hmF1
        -- Join `J24(2)`: `(ok, out_cnt)` after `if (qqbar_poly_cert_real == 0)`
        refine wp_join_vars2 (fun okN ocN mN =>
          ∃ stN : PoolState, (okN = 0#64 ∨ okN = 1#64) ∧ stN.Wf ∧ st.Extends stN ∧
            (okN = 1#64 → ∃ (keptB' : List AcbVal) (keptZ' dropZ' : List CComplex)
              (_ : nr.toNat ≤ ocN.toNat) (_ : ocN.toNat ≤ d)
              (_ : ocN.toNat - nr.toNat ≤ kF.toNat + 1)
              (_ : keptB'.length = ocN.toNat - nr.toNat)
              (_ : keptZ'.length = ocN.toNat - nr.toNat),
              List.Perm (allZs.take (kF.toNat + 1)) (dropZ' ++ keptZ') ∧
              (∀ z ∈ dropZ', z.2 = 0) ∧
              (∀ (idx : Nat) (hidx : idx < keptB'.length),
                let b := keptB'[idx]'hidx
                let z := keptZ'[idx]'(by omega)
                b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
                ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
              BigIntListDenotes stN wsPb Psf ∧
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stN ar4
                (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                (scrCap - (8 * plen + 80 * d)) ⋆
               AcbArrayAt stN boxes keptB' ⋆
               AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (ocN.toNat - nr.toNat)))
                 ((kF.toNat + 1) - (ocN.toNat - nr.toNat)) ⋆
               AcbArrayAt stN (boxes + BitVec.ofNat 64 (80 * (kF.toNat + 1)))
                 (allBoxes.drop (kF.toNat + 1)) ⋆
               WithDom (FmpzPolyAtCap stN ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆
               MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
               WithDom (QqbarIsoArrayAt stN rootsPtr realRoots ⋆
                 QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat))
                   (cap - nr.toNat)) dRoots3 ⋆
               FmpqPolyAt stN pPtr P ⋆ R) mN) ∧
            (okN = 0#64 →
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stN ar4
                (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                (scrCap - (8 * plen + 80 * d)) ⋆
               AcbSlotsAt boxes d ⋆
               WithDom (FmpzPolyAtCap stN ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆
               MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
               WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots3 ⋆
               FmpqPolyAt stN pPtr P ⋆ R) mN)) ?_ ?_
        · rintro _ okN ocN mN ⟨stN, hokN01, hwfN, hExt0N, hNOk, hNFl⟩
          have hkF1 : (kF + 1#64).toNat = kF.toNat + 1 := q_bv64_add1_toNat (by omega)
          wp_unfold
          exact hBackF okN ocN (kF + 1#64) mN (by rw [hkF1]; omega)
            ⟨stN, hokN01, by rw [hkF1]; omega, hwfN, hExt0N,
              by rw [hkF1]; exact hNOk, hNFl⟩
        · intro _ hJ24f
          have hArbF := qqbarCtxPtrs_to_arbCtx (by framecalc using hmF1 :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar4 _ _ ⋆ _) mF)
          have hCertFk := habCert kF.toNat (by omega)
          wp_unfold; rw [hkF80]
          refine wp_call_spec hCertReal ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d),
            scrCap - (8 * plen + 80 * d), stF, Psf, plen,
            inRange ps (24 + 8 * plen), allBoxes[kF.toNat]'(by omega),
            allZs[kF.toNat]'(by omega), _, hwfF, hPsfNe,
            hCertFk.2.1, hCertFk.1, hCertFk.2.2,
            by framecalc using hArbF,
            fun rcR stR vz' mR hrcR01 hwfR hExtFR hContR hUniR hRealR hmR => ?_⟩
          have hExt0R := PoolState.Extends.trans hExt0F hExtFR
          have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
            (ArbCtxPtrs arbPtr poolPtr stR _ _ ⋆ _) mR)
          have hmR1 := sep_mono (P' := AcbArrayAt stR boxes keptB)
            (fun _ h => AcbArrayAt.mono hExtFR h)
            (by framecalc using hctxR : (AcbArrayAt stF boxes keptB ⋆ _) mR)
          have hmR2 :=
            sep_mono (P' := AcbArrayAt stR (boxes + BitVec.ofNat 64 (80 * (kF.toNat + 1)))
              (allBoxes.drop (kF.toNat + 1)))
            (fun _ h => AcbArrayAt.mono hExtFR h)
            (by
              framecalc using hmR1 : (AcbArrayAt stF (boxes + BitVec.ofNat 64 (80 * (kF.toNat + 1)))
              (allBoxes.drop (kF.toNat + 1)) ⋆ _) mR)
          have hmR3 := sep_mono
            (P := WithDom (QqbarIsoArrayAt stF rootsPtr realRoots ⋆
              QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat)) (cap -
                nr.toNat)) dRoots3)
            (P' := WithDom (QqbarIsoArrayAt stR rootsPtr realRoots ⋆
              QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat)) (cap -
                nr.toNat)) dRoots3)
            (fun _ ⟨h1, h2⟩ => ⟨by
              obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp h1
              exact sep_iff.mpr ⟨ma, mb, hu1, hd1, QqbarIsoArrayAt.mono hExtFR ha, hb⟩, h2⟩)
            (by framecalc using hmR2 :
              (WithDom (QqbarIsoArrayAt stF rootsPtr realRoots ⋆
                QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat)) (cap -
                  nr.toNat)) dRoots3 ⋆ _) mR)
          have hmR4 := sep_mono (P' := FmpqPolyAt stR pPtr P)
            (fun _ h => FmpqPolyAt.mono hExtFR h)
            (by framecalc using hmR3 : (FmpqPolyAt stF pPtr P ⋆ _) mR)
          fbranch hcrZ hcrNz
          · -- `cert_real == 0`: keep box! `J26(2)`: `(ok, out_cnt)`
            refine wp_join_vars2 (fun okN ocN mN =>
              ∃ stN : PoolState, (okN = 0#64 ∨ okN = 1#64) ∧ stN.Wf ∧ st.Extends stN ∧
                (okN = 1#64 → ∃ (keptB' : List AcbVal) (keptZ' dropZ' : List CComplex)
                  (_ : nr.toNat ≤ ocN.toNat) (_ : ocN.toNat ≤ d)
                  (_ : ocN.toNat - nr.toNat ≤ kF.toNat + 1)
                  (_ : keptB'.length = ocN.toNat - nr.toNat)
                  (_ : keptZ'.length = ocN.toNat - nr.toNat),
                  List.Perm (allZs.take (kF.toNat + 1)) (dropZ' ++ keptZ') ∧
                  (∀ z ∈ dropZ', z.2 = 0) ∧
                  (∀ (idx : Nat) (hidx : idx < keptB'.length),
                    let b := keptB'[idx]'hidx
                    let z := keptZ'[idx]'(by omega)
                    b.contains z ∧ evalZPolyC Psf z = (0, 0) ∧
                    ∀ w0, b.contains w0 → evalZPolyC Psf w0 = (0, 0) → w0 = z) ∧
                  BigIntListDenotes stN wsPb Psf ∧
                  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stN ar4
                    (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                    (scrCap - (8 * plen + 80 * d)) ⋆
                   AcbArrayAt stN boxes keptB' ⋆
                   AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (ocN.toNat - nr.toNat)))
                     ((kF.toNat + 1) - (ocN.toNat - nr.toNat)) ⋆
                   AcbArrayAt stN (boxes + BitVec.ofNat 64 (80 * (kF.toNat + 1)))
                     (allBoxes.drop (kF.toNat + 1)) ⋆
                   WithDom (FmpzPolyAtCap stN ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆
                   MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
                   WithDom (QqbarIsoArrayAt stN rootsPtr realRoots ⋆
                     QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat))
                       (cap - nr.toNat)) dRoots3 ⋆
                   FmpqPolyAt stN pPtr P ⋆ R) mN) ∧
                (okN = 0#64 →
                  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stN ar4
                    (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
                    (scrCap - (8 * plen + 80 * d)) ⋆
                   AcbSlotsAt boxes d ⋆
                   WithDom (FmpzPolyAtCap stN ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆
                   MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
                   WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots3 ⋆
                   FmpqPolyAt stN pPtr P ⋆ R) mN)) ?_ ?_
            · rintro _ okN ocN mN hInv; exact hJ24f okN ocN mN hInv
            · intro _ hJ26f
              fbranch hocGeD hocLtD
              · -- `out_cnt >= d`: fail (`ok = 0`), collapse all `boxes` + `roots_out`!
                have hSl1 := sep_mono (P := AcbArrayAt stR boxes keptB)
                  (P' := AcbSlotsAt boxes (ocF.toNat - nr.toNat))
                  (fun _ ha => hkbL ▸ acbArrayAt_to_slots ha)
                  (by framecalc using hmR4 : (AcbArrayAt stR boxes keptB ⋆ _) mR)
                have hSl2 := q_acbAt_to_slot_sep
                  (by
                    framecalc using hSl1 : (AcbAt stR (boxes +
                    BitVec.ofNat 64 (80 * kF.toNat)) vz' ⋆ _) mR)
                have hSl3 :=
                  sep_mono (P :=
                  AcbArrayAt stR (boxes +
                  BitVec.ofNat 64 (80 * (kF.toNat + 1))) (allBoxes.drop (kF.toNat + 1)))
                  (P' :=
                    AcbSlotsAt (boxes + BitVec.ofNat 64 (80 * (kF.toNat + 1))) (d - (kF.toNat + 1)))
                  (fun _ ha => by
                    have := acbArrayAt_to_slots ha; rw [List.length_drop, habL] at this; exact this)
                  (by
                    framecalc using hSl2 : (AcbArrayAt stR (boxes +
                    BitVec.ofNat 64 (80 * (kF.toNat + 1))) (allBoxes.drop (kF.toNat + 1)) ⋆ _) mR)
                have hA1 := (acbSlotsAt_append (p := boxes) (n1 := ocF.toNat - nr.toNat)
                  (n2 := kF.toNat - (ocF.toNat - nr.toNat)) (m := mR)).mp
                  (by framecalc using hSl3)
                rw [show ocF.toNat - nr.toNat + (kF.toNat - (ocF.toNat - nr.toNat)) = kF.toNat by
                  omega] at hA1
                have hA2 := (acbSlotsAt_append (p := boxes + BitVec.ofNat 64 (80 * kF.toNat))
                  (n1 := 1) (n2 := d - (kF.toNat + 1)) (m := mR)).mp
                  (by
                    simp only [AcbSlotsAt]; rw [show BitVec.ofNat 64 (80 * 1) = 80#64 from rfl,
                    hStepK80]; framecalc using hA1)
                rw [show 1 + (d - (kF.toNat + 1)) = d - kF.toNat by omega] at hA2
                have hBxAll :=
                  (acbSlotsAt_append (p := boxes) (n1 := kF.toNat) (n2 := d - kF.toNat) (m :=
                  mR)).mp
                  (by framecalc using hA2)
                rw [show kF.toNat + (d - kF.toNat) = d by omega] at hBxAll
                have hAny := qa_qqbarIsoTail_to_anySlots (by omega)
                  (by rw [← hrrLen] at hBxAll; framecalc using hBxAll :
                    (WithDom (QqbarIsoArrayAt stR rootsPtr realRoots ⋆
                      QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
                        (cap - realRoots.length)) dRoots3 ⋆ _) mR)
                exact hJ26f 0#64 ocF mR ⟨stR, Or.inl rfl, hwfR, hExt0R,
                  fun h => absurd h (by decide), fun _ => by framecalc using hAny⟩
              · -- `out_cnt < d`: `acb_set(&boxes[out_cnt - nr], &boxes[k])`, `out_cnt++`
                have hocNatLt : ocF.toNat < d := by rw [hdBv] at hocLtD; exact hocLtD
                have hSub80 : (ocF - nr) * 80 = BitVec.ofNat 64 (80 * (ocF.toNat - nr.toNat)) := by
                  apply BitVec.eq_of_toNat_eq
                  have hle : nr ≤ ocF := by rw [BitVec.le_def]; exact hnrOc
                  rw [BitVec.toNat_mul, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
                    show (80 : BitVec 64).toNat = 80 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                let allB' := allBoxes.set kF.toNat vz'
                have hElB' : allB'[kF.toNat]'(by simp [allB', habL]; omega) = vz' := by
                  simp [allB']
                wp_unfold; rw [hSub80, hkF80]
                refine qa_acb_set_shift_call hAcbSet (allBoxes := allB') hwfR hkbL hocK hkFNat
                  (by simp [allB', habL]) (by rw [hElB']; framecalc using hmR4)
                  (fun mSet hmSet => ?_)
                rw [hElB'] at hmSet
                have hoc1 : (ocF + 1#64).toNat = ocF.toNat + 1 := q_bv64_add1_toNat (by omega)
                wp_unfold; rw [hokF1]
                refine hJ26f 1#64 (ocF + 1#64) mSet ⟨stR, Or.inr rfl, hwfR, hExt0R, fun _ => ?_,
                  fun h => absurd h (by decide)⟩
                refine ⟨keptB ++ [vz'], keptZ ++ [allZs[kF.toNat]'(by omega)], dropZ,
                  by rw [hoc1]; omega, by rw [hoc1]; omega, by rw [hoc1]; omega,
                  by simp [hkbL, hoc1]; omega, by simp [hkzL, hoc1]; omega,
                  by rw [List.take_succ_eq_append_getElem (by
                    omega)]; exact qa_perm_append_keep hPermF,
                  hdzF, ?_, BigIntListDenotes.mono hExtFR hdenF, ?_⟩
                · intro idx hidx
                  simp only [List.length_append, List.length_singleton] at hidx
                  by_cases hiOld : idx < keptB.length
                  · simp only [List.getElem_append_left hiOld,
                      List.getElem_append_left (by omega : idx < keptZ.length)]
                    exact hkbC idx hiOld
                  · have hiEq : idx = keptB.length := by omega
                    subst hiEq
                    simp only [List.getElem_append_right (Nat.le_refl _),
                      Nat.sub_self, List.getElem_cons_zero,
                      show keptB.length - keptZ.length = 0 by omega,
                      List.getElem_append_right (by omega : keptZ.length ≤ keptB.length)]
                    exact ⟨hContR, hCertFk.2.1, hUniR⟩
                · rw [show (ocF + 1#64).toNat - nr.toNat = (ocF.toNat - nr.toNat) + 1 by
                    rw [hoc1]; omega,
                    show kF.toNat + 1 - ((ocF.toNat - nr.toNat) + 1) =
                      kF.toNat - (ocF.toNat - nr.toNat) by omega]
                  framecalc using hmSet
          · -- `cert_real == 1`: drop box (certified real!), add `allZs[kF]` to `dropZ`!
            have hrc1 : rcR = 1#64 := by
              rcases hrcR01 with h0 | h1; exact absurd h0 hcrNz; exact h1
            have hRealZ : (allZs[kF.toNat]'(by omega)).2 = 0 := (hRealR hrc1).1
            have hSlK := q_acbAt_to_slot_sep
              (by
                framecalc using hmR4 : (AcbAt stR (boxes + BitVec.ofNat 64 (80 * kF.toNat)) vz' ⋆
                _) mR)
            have hSlMerge := (acbSlotsAt_append
              (p := boxes + BitVec.ofNat 64 (80 * (ocF.toNat - nr.toNat)))
              (n1 := kF.toNat - (ocF.toNat - nr.toNat)) (n2 := 1) (m := mR)).mp
              (by
                have ha : boxes + BitVec.ofNat 64 (80 * (ocF.toNat - nr.toNat)) +
                    BitVec.ofNat 64 (80 * (kF.toNat - (ocF.toNat - nr.toNat))) =
                    boxes + BitVec.ofNat 64 (80 * kF.toNat) := by
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
                rw [ha]; simp only [AcbSlotsAt]; framecalc using hSlK)
            rw [show kF.toNat - (ocF.toNat - nr.toNat) + 1 =
              (kF.toNat + 1) - (ocF.toNat - nr.toNat) by omega] at hSlMerge
            wp_unfold; rw [hokF1]
            refine hJ24f 1#64 ocF mR ⟨stR, Or.inr rfl, hwfR, hExt0R, fun _ => ?_,
              fun h => absurd h (by decide)⟩
            exact ⟨keptB, keptZ, dropZ ++ [allZs[kF.toNat]'(by omega)],
              hnrOc, hocD, by omega, hkbL, hkzL,
              by rw [List.take_succ_eq_append_getElem (by omega)]; exact qa_perm_append_drop hPermF,
              fun z hz => by
                rcases List.mem_append.mp hz with h1 | h2
                · exact hdzF z h1
                · simp at h2; subst h2; exact hRealZ,
              hkbC, BigIntListDenotes.mono hExtFR hdenF, by framecalc using hSlMerge⟩
      · have hFl0 := hFlF hokFZ
        have hDead2 := withDom_toMemDom (by framecalc using hFl0 :
          (WithDom (FmpzPolyAtCap stF ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆ _) mF)
        wp_unfold; rw [hokFZ]
        exact hJ14 iC 0#64 ocF mF ⟨stF, ar4, inRange ps (24 + 8 * plen),
          Or.inl rfl, hwfF, hExt0F, har4, hExtAr34, hCons34,
          fun h => absurd h (by decide), fun _ => by framecalc using hDead2⟩
    · -- Exit filter loop (`kF >= d`)
      have hkFEq : kF.toNat = d := by rw [hdBv] at hkFGe; omega
      rcases hokF01 with rfl | rfl
      · have hFl0 := hFlF rfl
        have hDead2 := withDom_toMemDom (by framecalc using hFl0 :
          (WithDom (FmpzPolyAtCap stF ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆ _) mF)
        wp_unfold
        exact hJ14 iC 0#64 ocF mF ⟨stF, ar4, inRange ps (24 + 8 * plen),
          Or.inl rfl, hwfF, hExt0F, har4, hExtAr34, hCons34,
          fun h => absurd h (by decide), fun _ => by framecalc using hDead2⟩
      · obtain ⟨keptB, keptZ, dropZ, hnrOc, hocD, _, hkbL, hkzL, hPermF,
          hdzF, hkbC, hdenF, hmF1⟩ := hOkF rfl
        rw [hkFEq] at hPermF hmF1
        rw [List.take_of_length_le (by omega)] at hPermF
        rw [List.drop_of_length_le (by omega)] at hmF1
        simp only [AcbArrayAt] at hmF1
        have hDead2 := withDom_toMemDom (by framecalc using hmF1 :
          (WithDom (FmpzPolyAtCap stF ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆ _) mF)
        wp_unfold
        exact hJ14 iC 1#64 ocF mF ⟨stF, ar4, inRange ps (24 + 8 * plen),
          Or.inr rfl, hwfF, hExt0F, har4, hExtAr34, hCons34,
          fun _ => ⟨keptB, keptZ, dropZ, allZs, hnrOc, hocD, hkbL, hkzL,
            hazNd, hazL, hazMem, hPermF, hdzF, hkbC, hdenF, by framecalc using hDead2⟩,
          fun h => absurd h (by decide)⟩
  · intro _ hJ; wp_unfold
    exact hJ 1#64 nr 0#64 mAb ⟨stAb, Or.inr rfl, Nat.zero_le _, hwfAb, hExt0Ab,
      fun _ => ⟨[], [], [], Nat.le_refl _, by omega, by omega, by simp, by simp,
        by simp, fun _ h => absurd h (by simp), fun _ hi => absurd hi (by simp),
        hdenPbAb, by
          simp only [AcbArrayAt, AcbSlotsAt,
            show (0#64 : BitVec 64).toNat = 0 from rfl,
            Nat.sub_self, Nat.mul_zero, List.drop_zero, BitVec.add_zero]
          framecalc using hmAb2⟩,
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
          (_ : keptBoxes.length = outCnt.toNat - nr.toNat)
          (_ : keptZs.length = outCnt.toNat - nr.toNat),
          allZs'.Nodup ∧ allZs'.length = d ∧
          (∀ z ∈ allZs', evalZPolyC Psf z = (0, 0)) ∧
          List.Perm allZs' (droppedZs ++ keptZs) ∧
          (∀ z ∈ droppedZs, z.2 = 0) ∧
          (∀ (idx : Nat) (hidx : idx < keptBoxes.length),
            let b := keptBoxes[idx]'hidx
            let z := keptZs[idx]'(by omega)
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
  fbranch hps0 hpsNz
  · rcases hpsRes with ⟨_, hcons4, hm7⟩ | ⟨_, hne, _⟩
    · have hctx7 := qqbarCtxPtrs_pack h1_6 h2_6 h3_6 (by framecalc using hm7 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * d))) ⋆
         BiPool.At poolPtr st3 ⋆ FlintArenaAt arenaPtr ar4 ⋆
         region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
           (scrCap - (8 * plen + 80 * d)) ⋆ _) m7)
      have hAny := qa_qqbarIsoTail_to_anySlots (by rw [hrrLen]; exact hnrCap)
        (by framecalc using hctx7 :
          (WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
            QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
              (cap - realRoots.length)) dRoots3 ⋆ _) m7)
      exact hJ14 i 0#64 nr m7 ⟨st3, ar4, fun _ => False, Or.inl rfl,
        hwf3, hExt03, har4, hExtAr34, hcons4,
        fun h => absurd h (by decide),
        fun _ => by rw [memDom_empty]; framecalc using hAny⟩
    · exact absurd hps0 hne
  · rcases hpsRes with ⟨h0, _⟩ | ⟨hpsEq, _, har4Eq, wsPs, hwsPsLen, hm7⟩
    · exact absurd h0 hpsNz
    · have hplnz : plen ≠ 0 := by omega
      rw [hplenBv] at har4Eq hwsPsLen hm7
      simp only [hplnz, ↓reduceIte] at har4Eq hwsPsLen hm7
      have hCons34 : ar3.clearRetired.Conserves ar4 (fun _ => False)
          (inRange ps (24 + 8 * plen)) := by
        rw [har4Eq]; exact qa_conserves_bump (fun k0 => by rw [hpsEq])
      have hctx7 := qqbarCtxPtrs_pack h1_6 h2_6 h3_6 (by framecalc using hm7 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * d))) ⋆
         BiPool.At poolPtr st3 ⋆ FlintArenaAt arenaPtr ar4 ⋆
         region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
           (scrCap - (8 * plen + 80 * d)) ⋆ _) m7)
      obtain ⟨cPs, _, hwsPsLt, hdPs, hmPsU⟩ := qa_fmpzPolyBufAt_unpack
        (by framecalc using hctx7 :
          (WithDom (FmpzPolyBufAt ps 0 wsPs) (inRange ps (24 + 8 * plen)) ⋆ _) m7)
      -- Copy loop `J16(1)`: `ps->coeffs[0..plen) := pbuf[0..plen)`
      refine wp_loop_vars1 (fun iC => plen - iC.toNat) (fun iC mC =>
        ∃ wsC : List (BitVec 64), iC.toNat ≤ plen ∧ wsC.length = plen ∧
          wsC.take iC.toNat = wsPb.take iC.toNat ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar4
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d))
            (scrCap - (8 * plen + 80 * d)) ⋆
           cell64 ps cPs ⋆ cell64 (ps + 8#64) 0#64 ⋆
           cell64 (ps + 16#64) (BitVec.ofNat 64 plen) ⋆
           array64 cPs wsC ⋆ MemDom ar3.retired ⋆ array64 pbuf wsPb ⋆
           AcbSlotsAt boxes d ⋆
           WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat))
               (cap - nr.toNat)) dRoots3 ⋆
           FmpqPolyAt st3 pPtr P ⋆ R) mC) ?_ ?_
      · rintro _ iC mC hBackC ⟨wsC, hiCLe, hwsCL, htkC, hmC⟩
        fbranch hiCLt hiCGe
        · have hiCNat : iC.toNat < plen := by rw [hplenBv] at hiCLt; exact hiCLt
          have hiC8 : iC * 8 = BitVec.ofNat 64 (8 * iC.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
              show (8 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          have hldCPs : loadVal mC i64 ps = some cPs := loadVal_cell64 (by framecalc using hmC)
          have hldPb : loadVal mC i64 (pbuf + BitVec.ofNat 64 (8 * iC.toNat)) =
              some (wsPb[iC.toNat]'(by omega)) :=
            loadVal_array64 (by omega) (by framecalc using hmC)
          obtain ⟨hsSt, hmSt⟩ := store_array64 (wsPb[iC.toNat]'(by omega))
            (by omega : iC.toNat < wsC.length)
            (by framecalc using hmC : (array64 cPs wsC ⋆ _) mC)
          wp_unfold; rw [hiC8]
          refine ⟨cPs, hldCPs, wsPb[iC.toNat]'(by omega), hldPb, hsSt, ?_⟩
          have hiC1 : (iC + 1#64).toNat = iC.toNat + 1 := q_bv64_add1_toNat (by omega)
          have htk' := q_list_take_set_eq htkC (by omega : iC.toNat < wsPb.length) rfl (by omega)
          exact hBackC (iC + 1#64) _ (by rw [hiC1]; omega)
            ⟨wsC.set iC.toNat (wsPb[iC.toNat]'(by omega)),
              by rw [hiC1]; omega, by simp [hwsCL], by rw [hiC1]; exact htk',
              by framecalc using hmSt⟩
        · have hiCEq : iC.toNat = plen := by rw [hplenBv] at hiCGe; omega
          rw [hiCEq, List.take_of_length_le (by omega),
            List.take_of_length_le (by omega)] at htkC
          rw [htkC] at hmC
          obtain ⟨hsLenP, mPs1⟩ := store_cell64 (BitVec.ofNat 64 plen)
            (by framecalc using hmC : (cell64 (ps + 8#64) 0#64 ⋆ _) mC)
          wp_unfold; refine ⟨hsLenP, ?_⟩
          generalize storeMem mC i64 (ps + 8#64) (BitVec.ofNat 64 plen) = memPs1 at mPs1 ⊢
          have hPsPack := qa_fmpzPolyBufAt_pack_atCap (st := st3) (p := ps)
            (cPtr := cPs) (P := Psf) (hs := wsPb) (d := inRange ps (24 + 8 * plen))
            hPsfNorm (by rw [← hplenEq]; exact hwsL) (by omega) hdenPb3
            (by rw [← hplenEq]; rw [hwsPsLen] at hdPs; exact hdPs)
            (by rw [← hplenEq]; framecalc using mPs1 :
              (cell64 ps cPs ⋆ cell64 (ps + 8#64) (BitVec.ofNat 64 Psf.length) ⋆
               cell64 (ps + 16#64) (BitVec.ofNat 64 Psf.length) ⋆ array64 cPs wsPb ⋆ _) memPs1)
          rw [← hplenEq] at hPsPack
          -- Call `ok = qqbar_aberth_isolate_all(ac, boxes, ps)`
          have hArbPs := qqbarCtxPtrs_to_arbCtx (by framecalc using hPsPack :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar4 _ _ ⋆ _) memPs1)
          refine wp_call_spec hAberth ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (8 * plen + 80 * d),
            scrCap - (8 * plen + 80 * d), st3, Psf, plen,
            inRange ps (24 + 8 * plen), _, hwf3, hPsfNe,
            by framecalc using hArbPs,
            fun okAb stAb mAb hokAb01 hwfAb hExt3Ab => ?_⟩
          have hExt0Ab := PoolState.Extends.trans hExt03 hExt3Ab
          refine ⟨?_, ?_⟩
          · rintro rfl allBoxes allZs habL hazL _ habCert habDisj hmAb
            have hctxAb := qqbarCtxPtrs_of_arbCtx (by framecalc using hmAb :
              (ArbCtxPtrs arbPtr poolPtr stAb _ _ ⋆ _) mAb)
            have hmAb1 := sep_mono
              (P := WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
                QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat)) (cap -
                  nr.toNat)) dRoots3)
              (P' := WithDom (QqbarIsoArrayAt stAb rootsPtr realRoots ⋆
                QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat)) (cap -
                  nr.toNat)) dRoots3)
              (fun _ ⟨h1, h2⟩ => ⟨by
                obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp h1
                exact sep_iff.mpr ⟨ma, mb, hu1, hd1, QqbarIsoArrayAt.mono hExt3Ab ha, hb⟩, h2⟩)
              (by framecalc using hctxAb :
                (WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
                  QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * nr.toNat)) (cap -
                    nr.toNat)) dRoots3 ⋆ _) mAb)
            have hmAb2 := sep_mono (P' := FmpqPolyAt stAb pPtr P)
              (fun _ h => FmpqPolyAt.mono hExt3Ab h)
              (by framecalc using hmAb1 : (FmpqPolyAt st3 pPtr P ⋆ _) mAb)
            have hazNd : allZs.Nodup := qa_nodup_of_disj_boxes (by omega)
              (fun i hi => (habCert i hi).1) habDisj
            have hazMem : ∀ z ∈ allZs, evalZPolyC Psf z = (0, 0) := fun z hz => by
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
              exact (habCert idx (by omega)).2.1
            -- Filter loop `J20(3)`: `(ok, out_cnt, k)`
            exact qa_filter_aberth_loop_wp hCertReal hAcbSet hdCap hcapLt hPsfNe hdBv hrrLen
              hnrLt hnrCap (by omega) (by omega) hazNd hazMem habCert
              (BigIntListDenotes.mono hExt3Ab hdenPb3) hwfAb hExt0Ab har4 hExtAr34
              hCons34 (by framecalc using hmAb2) hJ14
          · -- Aberth returned `0#64`: filter loop exits immediately (`ok = 0`)!
            rintro rfl hmAb
            have hctxAb := qqbarCtxPtrs_of_arbCtx (by framecalc using hmAb :
              (ArbCtxPtrs arbPtr poolPtr stAb _ _ ⋆ _) mAb)
            have hmAb2 := sep_mono (P' := FmpqPolyAt stAb pPtr P)
              (fun _ h => FmpqPolyAt.mono hExt3Ab h)
              (by framecalc using hctxAb : (FmpqPolyAt st3 pPtr P ⋆ _) mAb)
            have hAnyAb := qa_qqbarIsoTail_to_anySlots (st := st3) (by rw [hrrLen]; exact hnrCap)
              (by rw [← hrrLen] at hmAb2; framecalc using hmAb2 :
                (WithDom (QqbarIsoArrayAt st3 rootsPtr realRoots ⋆
                  QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * realRoots.length))
                    (cap - realRoots.length)) dRoots3 ⋆ _) mAb)
            refine wp_loop_vars3 (fun _ _ kF => d - kF.toNat)
              (fun okF _ _ mF => okF = 0#64 ∧ mAb = mF) ?_ ?_
            · rintro _ okF ocF kF _ _ ⟨rfl, rfl⟩
              have hDead2 := withDom_toMemDom (by framecalc using hAnyAb :
                (WithDom (FmpzPolyAtCap stAb ps Psf plen) (inRange ps (24 + 8 * plen)) ⋆ _) mAb)
              fbranch hkFLt hkFGe
              · fbranch h0Nz h0Z
                · exact absurd rfl h0Nz
                · exact hJ14 iC 0#64 ocF mAb ⟨stAb, ar4, inRange ps (24 + 8 * plen),
                    Or.inl rfl, hwfAb, hExt0Ab, har4, hExtAr34, hCons34,
                    fun h => absurd h (by decide), fun _ => by framecalc using hDead2⟩
              · exact hJ14 iC 0#64 ocF mAb ⟨stAb, ar4, inRange ps (24 + 8 * plen),
                  Or.inl rfl, hwfAb, hExt0Ab, har4, hExtAr34, hCons34,
                  fun h => absurd h (by decide), fun _ => by framecalc using hDead2⟩
            · intro _ hJ; wp_unfold; exact hJ 0#64 nr 0#64 mAb ⟨rfl, rfl⟩
      · intro _ hJ; wp_unfold
        exact hJ 0#64 m7 ⟨wsPs, Nat.zero_le _, hwsPsLen, by simp,
          by rw [hwsPsLen] at hmPsU; framecalc using hmPsU⟩

end

end LeanQbe.T.Examples.Flint.Proofs
