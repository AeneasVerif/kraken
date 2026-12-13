/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaMat
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proof for `ca_mat_eigenvalues` (`Flint/Proofs/CaMatEig.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_mat_eigenvalues` (Fn 107) of `Flint/Src/CaMat.lean`.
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
open LeanQbe.T.Examples.Flint.Src.CaMat
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. `Qqbar` & Vieta `MpolyQ` Helpers -/

private theorem store_region32_fmpqPolyEmpty_eig {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 32 ⋆ R) m) :
    storeOk m i64 p ∧ storeOk (storeMem m i64 p 0#64) i64 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 3#64) i64 (p + 16#64) ∧
    storeOk
      (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 3#64) i64 (p + 16#64) 0#64) i64
        (p + 24#64) ∧
    (FmpqPolyEmptySlot p ⋆ R)
      (storeMem
        (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 3#64) i64 (p + 16#64) 0#64) i64
          (p + 24#64) 0#64) := by
  obtain ⟨m0, mR, rfl, hd, hreg, hR⟩ := sep_iff.mp hm
  rw [show (32 : Nat) = 24 + 8 by decide, region_split (by decide)] at hreg
  obtain ⟨m24, m8, rfl, hd24, h24, h8⟩ := sep_iff.mp hreg
  obtain ⟨w0, w1, w2, hcs⟩ := region24_to_cells64 h24
  obtain ⟨w3, hw3⟩ := region8_to_cell64 h8
  have h0 :
    (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆ R))
      ((m24.union m8).union mR) := by
    have ht :=
      sep_iff.mpr ⟨m24.union m8, mR, rfl, hd, sep_iff.mpr ⟨m24, m8, rfl, hd24, hcs, hw3⟩, hR⟩
    framecalc using ht
  obtain ⟨hok0, h1⟩ := store_cell64 0#64 h0
  let m1 := storeMem ((m24.union m8).union mR) i64 p 0#64
  have h1' : (cell64 p 0#64 ⋆ _) m1 := h1
  obtain ⟨hok1, h2⟩ :=
    store_cell64 (m := m1) 3#64 (by framecalc using h1' : (cell64 (p + 8#64) w1 ⋆ _) m1)
  let m2 := storeMem m1 i64 (p + 8#64) 3#64
  have h2' : (cell64 (p + 8#64) 3#64 ⋆ _) m2 := h2
  obtain ⟨hok2, h3⟩ :=
    store_cell64 (m := m2) 0#64 (by framecalc using h2' : (cell64 (p + 16#64) w2 ⋆ _) m2)
  let m3 := storeMem m2 i64 (p + 16#64) 0#64
  have h3' : (cell64 (p + 16#64) 0#64 ⋆ _) m3 := h3
  obtain ⟨hok3, h4⟩ :=
    store_cell64 (m := m3) 0#64 (by framecalc using h3' : (cell64 (p + 24#64) w3 ⋆ _) m3)
  let m4 := storeMem m3 i64 (p + 24#64) 0#64
  have h4' : (cell64 (p + 24#64) 0#64 ⋆ _) m4 := h4
  refine ⟨hok0, hok1, hok2, hok3, ?_⟩
  obtain ⟨mP, mO, hu, hdO, hP, hO⟩ := sep_iff.mp (by framecalc using h4' :
    ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 3#64 ⋆ cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 24#64) 0#64) ⋆
      R) m4)
  exact sep_iff.mpr ⟨mP, mO, hu, hdO, ⟨0#64, 3#64, hP⟩, hO⟩

private theorem bv64_mul_104_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (104 * a) + BitVec.ofNat 64 (104 * b) =
      p + BitVec.ofNat 64 (104 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_add]
  rw [Nat.mod_add_mod, Nat.add_mod_mod]

private theorem bv64_mul_104_succ (p : BitVec 64) (n : Nat) :
    p + BitVec.ofNat 64 (104 * n) + 104#64 = p + BitVec.ofNat 64 (104 * (n + 1)) :=
  bv64_mul_104_add p n 1

private theorem bv64_mul_32_succ (p : BitVec 64) (n : Nat) :
    p + BitVec.ofNat 64 (32 * n) + 32#64 = p + BitVec.ofNat 64 (32 * (n + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (32#64 : BitVec 64).toNat = 32 from rfl,
    Nat.mul_add, Nat.mul_one]
  rw [Nat.mod_add_mod]

private theorem bv64_mul_4_eq_eig (n : Nat) :
    BitVec.ofNat 64 n * 4#64 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (4#64 : BitVec 64).toNat = 4 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

private theorem array64_eq_array {p : BitVec 64} {xs : List (BitVec 64)} :
    array64 p xs = array (t := i64) p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    funext m
    simp only [array64, array, ih, Ty.bytes]
    rfl

private theorem qqbarEmptySlotsAt_add_one {p : BitVec 64} {n : Nat} :
    QqbarEmptySlotsAt p (n + 1) =
      (QqbarEmptySlotsAt p n ⋆ QqbarEmptySlot (p + BitVec.ofNat 64 (104 * n))) := by
  induction n generalizing p with
  | zero =>
    funext m; simp only [QqbarEmptySlotsAt, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | succ k ih =>
    funext m
    conv => lhs; unfold QqbarEmptySlotsAt
    rw [ih (p := p + 104#64)]
    conv => rhs; unfold QqbarEmptySlotsAt
    have h1 : p + 104#64 + BitVec.ofNat 64 (104 * k) = p + BitVec.ofNat 64 (104 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only
        [BitVec.toNat_add, BitVec.toNat_ofNat, show (104#64 : BitVec 64).toNat = 104 from rfl]
      rw [Nat.add_mod_mod, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [h1]
    exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

private theorem qqbarAnySlotsAt_add_eq {p : BitVec 64} {a b : Nat} :
    QqbarAnySlotsAt p (a + b) =
      (QqbarAnySlotsAt p a ⋆ QqbarAnySlotsAt (p + BitVec.ofNat 64 (104 * a)) b) :=
      by
  induction a generalizing p with
  | zero =>
    funext m; simp only [Nat.zero_add, QqbarAnySlotsAt, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | succ k ih =>
    funext m; simp only [Nat.succ_add, QqbarAnySlotsAt]
    rw [ih (p := p + 104#64)]
    have h1 : p + 104#64 + BitVec.ofNat 64 (104 * k) = p + BitVec.ofNat 64 (104 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only
        [BitVec.toNat_add, BitVec.toNat_ofNat, show (104#64 : BitVec 64).toNat = 104 from rfl]
      rw [Nat.add_mod_mod, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [h1]
    exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

private theorem region_to_qqbarIsoIntervalSlotsAt {p : BitVec 64} :
    ∀ (n : Nat) (_hn : n < 2 ^ 16) {m : Mem 64}, region p (32 * n) m → QqbarIsoIntervalSlotsAt p n m
  | 0, _, _, hm => by simpa [QqbarIsoIntervalSlotsAt, region_zero] using hm
  | n + 1, hn, m, hm => by
    rw [show 32 * (n + 1) = 32 + 32 * n by omega, region_split (by omega)] at hm
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
    rw [show (32 : Nat) = 16 + 16 by decide, region_split (by decide)] at h1
    obtain ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩ := sep_iff.mp h1
    exact sep_iff.mpr ⟨m1a.union m1b, m2, rfl, hd,
      sep_iff.mpr ⟨m1a, m1b, rfl, hd1, region16_to_bigRatSlot h1a, region16_to_bigRatSlot h1b⟩,
      region_to_qqbarIsoIntervalSlotsAt n (by omega) h2⟩

private theorem region_to_array64_eig {p : BitVec 64} :
    ∀ (n : Nat) (_hn : n < 2 ^ 16) {m : Mem 64}, region p (8 * n) m → ∃ ws : List (BitVec 64),
      ws.length = n ∧ array64 p ws m
  | 0, _, _, hm => ⟨[], rfl, by simpa [array64, array, region_zero] using hm⟩
  | n + 1, hn, _, hm => by
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, region_split (by omega)] at hm
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨w, hw⟩ := region8_to_cell64 h1
    obtain ⟨ws, hlen, hws⟩ := region_to_array64_eig n (by omega) h2
    exact ⟨w :: ws, by simp [hlen], sep_iff.mpr ⟨m1, m2, rfl, hd, hw, hws⟩⟩

private theorem qqbarQSepAt_to_slot {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {m : Mem 64} (h : QqbarQSepAt st p P z m) : QqbarSlot p m := by
  obtain ⟨enc, _, _, _, hm⟩ := h
  obtain ⟨m1, m2, rfl, hd, hPoly, hAcb⟩ := sep_iff.mp hm
  have hArb : ∀ {q : BitVec 64} {u : ArbVal} {m0 : Mem 64}, ArbAt st q u m0 → ArbSlot q m0 := by
    rintro q u m0 ⟨mv, rv, _, hm0⟩
    obtain ⟨ma, mb, rfl, hda, ⟨a, b, c, _, ha⟩, ⟨d, e, _, _, hb⟩⟩ := sep_iff.mp hm0
    exact sep_iff.mpr ⟨ma, mb, rfl, hda, ⟨a, b, c, ha⟩, ⟨d, e, hb⟩⟩
  have hAcbSl : AcbSlot (p + 24#64) m2 := by
    obtain ⟨ma, mb, rfl, hda, ha, hb⟩ := sep_iff.mp hAcb
    exact sep_iff.mpr ⟨ma, mb, rfl, hda, hArb ha, hArb hb⟩
  obtain ⟨_, cPtr, hs, tail, hhsLen, htotLt, _, hPC⟩ := hPoly
  have hPSl : FmpzPolySlot p m1 :=
    ⟨hs.length + tail.length, P.length, hs ++ tail, by simp, cPtr, by simp [hhsLen], by
        simp [htotLt], by
      simpa only [List.length_append] using hPC⟩
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, hPSl, hAcbSl⟩

private theorem qqbarQSepArrayAt_to_anySlots {st : PoolState} {p : BitVec 64} :
    ∀ {rs : List (FmpzPoly × CComplex)} {m : Mem 64},
      QqbarQSepArrayAt st p rs m → QqbarAnySlotsAt p rs.length m
  | [], _, hm => hm
  | (P, z) :: rest, _, hm => by
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, Or.inl (qqbarQSepAt_to_slot h1),
      qqbarQSepArrayAt_to_anySlots h2⟩

private theorem qqbarQSepArrayAt_mono {st st' : PoolState} (hExt : st.Extends st') {p : BitVec 64} :
    ∀ {rs : List (FmpzPoly × CComplex)} {m : Mem 64},
      QqbarQSepArrayAt st p rs m → QqbarQSepArrayAt st' p rs m
  | [], _, hm => hm
  | (_, _) :: rest, _, hm => by
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr
      ⟨m1, m2, rfl, hd, LeanQbe.T.Examples.Flint.Proofs.CaDeps.QqbarQSepAt.mono hExt h1,
      qqbarQSepArrayAt_mono hExt h2⟩

private theorem qqbarQSepArrayAt_append_eq {st : PoolState} {p : BitVec 64}
    {xs ys : List (FmpzPoly × CComplex)} :
    QqbarQSepArrayAt st p (xs ++ ys) =
      (QqbarQSepArrayAt st p xs ⋆ QqbarQSepArrayAt st (p + BitVec.ofNat 64 (104 * xs.length)) ys) :=
        by
  induction xs generalizing p with
  | nil =>
    funext m
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, QqbarQSepArrayAt]
    exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | cons x rest ih =>
    funext m; simp only [List.cons_append, List.length_cons, QqbarQSepArrayAt]
    rw [ih (p := p + 104#64)]
    have h1 : p + 104#64 + BitVec.ofNat 64 (104 * rest.length) = p +
      BitVec.ofNat 64 (104 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only
        [BitVec.toNat_add, BitVec.toNat_ofNat, show (104#64 : BitVec 64).toNat = 104 from rfl]
      rw [Nat.add_mod_mod, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [h1]
    exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

private theorem qqbarQSepArrayAt_split_elem {st : PoolState} {p : BitVec 64}
    {rs : List (FmpzPoly × CComplex)} {i : Nat} (hi : i < rs.length) :
    QqbarQSepArrayAt st p rs =
      (QqbarQSepArrayAt st p (rs.take i) ⋆
       QqbarQSepAt st (p + BitVec.ofNat 64 (104 * i)) (rs[i]'hi).1 (rs[i]'hi).2 ⋆
       QqbarQSepArrayAt st (p + BitVec.ofNat 64 (104 * (i + 1))) (rs.drop (i + 1))) := by
  have hsp : rs = rs.take i ++ (rs[i]'hi) :: rs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i rs).symm
  conv => lhs; rw [hsp]
  rw [qqbarQSepArrayAt_append_eq, List.length_take_of_le (Nat.le_of_lt hi)]
  simp only [QqbarQSepArrayAt, bv64_mul_104_succ]
  funext m; exact propext ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩

private theorem evalMpolyC_unit_monomial (n k : Nat) (hk : k < n) (env : Nat → CComplex) :
    evalMpolyC ⟨n, [⟨1, List.ofFn fun v : Fin n => if v.1 = k then 1 else 0⟩]⟩ env = env k := by
  have hAux : ∀ (base len : Nat), k < base + len →
      evalMonomialCAux env base (List.ofFn fun v : Fin len => if base + v.1 = k then 1 else 0) =
        if base ≤ k then env k else (1, 0) := by
    intro base len; induction len generalizing base with
    | zero =>
      intro hlt; simp only [List.ofFn_zero, evalMonomialCAux]; rw [ite_eq_right_iff.mpr (by omega)]
    | succ m ih =>
      intro hlt; rw [List.ofFn_succ, evalMonomialCAux]
      have hsub : (fun v : Fin m => if base + v.succ.1 = k then 1 else 0) =
          (fun v : Fin m => if (base + 1) + v.1 = k then 1 else 0) := by
        funext v; simp only [Fin.val_succ, show base + (v.1 + 1) = base + 1 + v.1 by omega]
      rw [hsub, ih (base + 1) (by omega)]
      by_cases hbk : base = k
      · subst hbk
        simp only [Fin.val_zero, Nat.add_zero, ↓reduceIte, Nat.le_refl,
          show ¬(base + 1 ≤ base) by omega, caComplexPow]
        apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind
      · simp only [Fin.val_zero, Nat.add_zero, hbk, ↓reduceIte, caComplexPow]
        by_cases hle : base ≤ k
        · have hle1 : base + 1 ≤ k := by omega
          simp only [hle, hle1, ↓reduceIte]
          apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind
        · have hle1 : ¬(base + 1 ≤ k) := by omega
          simp only [hle, hle1, ↓reduceIte]
          apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind
  simp only [evalMpolyC, List.foldl_cons, List.foldl_nil]
  have h0 := hAux 0 n (by omega)
  simp only [Nat.zero_add, Nat.zero_le, ↓reduceIte] at h0
  rw [h0]; apply CComplex.ext <;> simp only [CComplex.cAdd, CComplex.cMul] <;> grind

private theorem evalMpolyC_const_term (n : Nat) (d : Int) (env : Nat → CComplex) :
    evalMpolyC ⟨n, [⟨d, List.replicate n 0⟩]⟩ env = (CReal.ofRat (d : Rat), 0) := by
  have hAux : ∀ (base len : Nat), evalMonomialCAux env base (List.replicate len 0) = (1, 0) := by
    intro base len; induction len generalizing base with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ, evalMonomialCAux, caComplexPow, ih]
      apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind
  simp only [evalMpolyC, List.foldl_cons, List.foldl_nil, hAux]
  apply CComplex.ext <;> simp only [CComplex.cAdd, CComplex.cMul] <;> grind

private theorem mpolyIsCanonical_single {n : Nat} {c : Int} {e : List Nat}
    (hc : c ≠ 0) (he : e.length = n) : mpolyIsCanonical ⟨n, [⟨c, e⟩]⟩ :=
  ⟨fun t ht => by simp at ht; subst ht; exact ⟨hc, he⟩, trivial⟩

private theorem fmpqPolyEmptySlot_to_region32 {p : BitVec 64} {m : Mem 64}
    (hm : FmpqPolyEmptySlot p m) : region p 32 m := by
  obtain ⟨cPtr, hd, hc⟩ := hm
  have h0 :=
    sep_mono (P' := region p 8) (fun _ h => cell64_to_region h)
      (by framecalc using hc : (cell64 p cPtr ⋆ _) m)
  have h1 :=
    sep_mono (P' := region (p + 8#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using h0 : (cell64 (p + 8#64) hd ⋆ _) m)
  have h2 :=
    sep_mono (P' := region (p + 16#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using h1 : (cell64 (p + 16#64) 0#64 ⋆ _) m)
  have h3 :=
    sep_mono (P' := region (p + 24#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using h2 : (cell64 (p + 24#64) 0#64 ⋆ _) m)
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by
      decide, region_split (by decide), region_split (by decide),
    region_split (by decide)]
  simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
    show (16#64 : BitVec 64) + 8#64 = 24#64 by decide]
  framecalc using h3

private theorem fmpzMpolySlot_to_region40_dom {p : BitVec 64} {m : Mem 64}
    (hm : FmpzMpolySlot p m) : ∃ D : BitVec 64 → Prop, (region p 40 ⋆ MemDom D) m := by
  obtain ⟨alloc, cPtr, ePtr, nv, len, ws, es, _, _, _, _, hc⟩ := hm
  obtain ⟨D, hD⟩ := withDom_intro (R := cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 len) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) nv)
        (by framecalc using hc : ((array64 cPtr ws ⋆ array (t := i32) ePtr es) ⋆ _) m)
  have hDD := withDom_toMemDom hD
  have h0 :=
    sep_mono (P' := region p 8) (fun _ h => cell64_to_region h)
      (by framecalc using hDD : (cell64 p cPtr ⋆ _) m)
  have h1 :=
    sep_mono (P' := region (p + 8#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using h0 : (cell64 (p + 8#64) ePtr ⋆ _) m)
  have h2 :=
    sep_mono (P' := region (p + 16#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using h1 : (cell64 (p + 16#64) _ ⋆ _) m)
  have h3 :=
    sep_mono (P' := region (p + 24#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using h2 : (cell64 (p + 24#64) _ ⋆ _) m)
  have h4 :=
    sep_mono (P' := region (p + 32#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using h3 : (cell64 (p + 32#64) nv ⋆ _) m)
  refine ⟨D, ?_⟩
  rw [show (40 : Nat) = 8 + (8 + (8 + (8 + 8))) by
      decide, region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)]
  simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
    show (16#64 : BitVec 64) + 8#64 = 24#64 by decide,
                                                 show (24#64 : BitVec 64) + 8#64 = 32#64 by decide]
  framecalc using h4

private theorem caMatEig_slot_pack {ek : BitVec 64} {st : PoolState} {fi : Nat} {m : Mem 64}
    (hm : (cell64 ek (BitVec.ofNat 64 fi) ⋆ cell64 (ek + 8#64) 0#64 ⋆
      BigRat.AtRat st (ek + 16#64) 0 ⋆ FmpqPolyEmptySlot (ek + 32#64) ⋆
      FmpzMpolySlot (ek + 64#64) ⋆ FmpzMpolySlot (ek + 104#64)) m) : CaFullSlot ek m := by
  have h0 :=
    sep_mono (P' := region ek 8) (fun _ h => cell64_to_region h)
      (by framecalc using hm : (cell64 ek _ ⋆ _) m)
  have h1 :=
    sep_mono (P' := region (ek + 8#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using h0 : (cell64 (ek + 8#64) _ ⋆ _) m)
  have h2 :=
    sep_mono (P' := region (ek + 16#64) 16)
      (fun _ h => bigRatSlot_to_region16 (bigRatAtRat_to_slot h))
    (by framecalc using h1 : (BigRat.AtRat st (ek + 16#64) 0 ⋆ _) m)
  have h3 := sep_mono (P' := region (ek + 32#64) 32) (fun _ h => fmpqPolyEmptySlot_to_region32 h)
    (by framecalc using h2 : (FmpqPolyEmptySlot (ek + 32#64) ⋆ _) m)
  obtain ⟨mS1, mO1, hu1, hd1, hS1, hO1⟩ :=
    sep_iff.mp (by framecalc using h3 : (FmpzMpolySlot (ek + 64#64) ⋆ _) m)
  obtain ⟨D1, hD1⟩ := fmpzMpolySlot_to_region40_dom hS1
  have h4 := sep_iff.mpr ⟨mS1, mO1, hu1, hd1, hD1, hO1⟩
  obtain ⟨mS2, mO2, hu2, hd2, hS2, hO2⟩ :=
    sep_iff.mp (by framecalc using h4 : (FmpzMpolySlot (ek + 104#64) ⋆ _) m)
  obtain ⟨D2, hD2⟩ := fmpzMpolySlot_to_region40_dom hS2
  have h5 := sep_iff.mpr ⟨mS2, mO2, hu2, hd2, hD2, hO2⟩
  obtain ⟨D, hD⟩ :=
    withDom_intro (R := region ek 8 ⋆ region (ek + 8#64) 8 ⋆ region (ek + 16#64) 16 ⋆
      region (ek + 32#64) 32 ⋆ region (ek + 64#64) 40 ⋆ region (ek + 104#64) 40)
    (by framecalc using h5 : ((MemDom D1 ⋆ MemDom D2) ⋆ _) m)
  have hDD := withDom_toMemDom hD
  refine ⟨D, ?_⟩
  unfold CaHdrSlot
  rw [show (144 : Nat) = 8 + (8 + (16 + (32 + (40 + 40)))) by decide,
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)]
  simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
    show (16#64 : BitVec 64) + 16#64 = 32#64 by decide,
                                                  show (32#64 : BitVec 64) + 32#64 =
                                                    64#64 by decide,
    show (64#64 : BitVec 64) + 40#64 = 104#64 by decide]
  framecalc using hDD

private theorem caMatEig_pack_rawQ {stJ : PoolState} {ek cN eN cD eD dH : BitVec 64}
    {n j D allocN allocD : Nat} {csN csD : List (BitVec 64)} {eNs eDs : List (BitVec 32)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hDPos : 0 < D) (h1N : 1 ≤ allocN) (h1D : 1 ≤ allocD)
    (hallN : allocN < 2 ^ 28) (hallD : allocD < 2 ^ 28)
    (hcsNLen : csN.length = allocN) (hcsDLen : csD.length = allocD)
    (heNsLen : eNs.length = allocN * n) (heDsLen : eDs.length = allocD * n)
    (hDenDH : BigInt.Denotes stJ dH (D : Int))
    (hNok : ∀ u, u < n → ∀ hE : u < eNs.length, eNs[u]'hE = if u = j then 1#32 else 0#32)
    (hDok : ∀ u, u < n → ∀ hE : u < eDs.length, eDs[u]'hE = 0#32)
    (hm : (cell64 (ek + 64#64) cN ⋆ cell64 (ek + 72#64) eN ⋆ cell64 (ek + 80#64) 1#64 ⋆
      cell64 (ek + 88#64) (BitVec.ofNat 64 allocN) ⋆ cell64 (ek + 96#64) (BitVec.ofNat 64 n) ⋆
      array64 cN (csN.set 0 3#64) ⋆ array (t := i32) eN eNs ⋆
      cell64 (ek + 104#64) cD ⋆ cell64 (ek + 112#64) eD ⋆ cell64 (ek + 120#64) 1#64 ⋆
      cell64 (ek + 128#64) (BitVec.ofNat 64 allocD) ⋆ cell64 (ek + 136#64) (BitVec.ofNat 64 n) ⋆
      array64 cD (csD.set 0 dH) ⋆ array (t := i32) eD eDs ⋆ F) m) :
    (FmpzMpolyQRawAt stJ (ek + 64#64)
      ⟨⟨n, [⟨1, List.ofFn fun u : Fin n => if u.1 = j then 1 else 0⟩]⟩,
       ⟨n, [⟨(D : Int), List.replicate n 0⟩]⟩⟩ ⋆ F) m := by
  let expN : List Nat := List.ofFn fun u : Fin n => if u.1 = j then 1 else 0
  let numP : FmpzMpoly := ⟨n, [⟨1, expN⟩]⟩
  let denP : FmpzMpoly := ⟨n, [⟨(D : Int), List.replicate n 0⟩]⟩
  have hEqEN : eNs = mpolyEncodeExps numP.terms ++ eNs.drop n := by
    have h1 : eNs.take n = mpolyEncodeExps numP.terms := by
      apply List.ext_getElem
      · simp [numP, expN, mpolyEncodeExps, heNsLen]; have := Nat.mul_le_mul_right n h1N; omega
      · intro u hu1 hu2
        rw [List.length_take] at hu1; rw [List.getElem_take, hNok u (by omega) _]
        simp only [numP, expN, mpolyEncodeExps, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.getElem_map, List.getElem_ofFn]
        split <;> rfl
    rw [← h1]; exact (List.take_append_drop n eNs).symm
  have hEqED : eDs = mpolyEncodeExps denP.terms ++ eDs.drop n := by
    have h1 : eDs.take n = mpolyEncodeExps denP.terms := by
      apply List.ext_getElem
      · simp [denP, mpolyEncodeExps, heDsLen]; have := Nat.mul_le_mul_right n h1D; omega
      · intro u hu1 hu2
        rw [List.length_take] at hu1; rw [List.getElem_take, hDok u (by omega) _]
        simp [denP, mpolyEncodeExps]
    rw [← h1]; exact (List.take_append_drop n eDs).symm
  have hEqCN : csN.set 0 3#64 = [3#64] ++ (csN.set 0 3#64).drop 1 := by
    cases hcs : csN with
    | nil => simp [hcs] at hcsNLen; omega
    | cons _ _ => simp
  have hEqCD : csD.set 0 dH = [dH] ++ (csD.set 0 dH).drop 1 := by
    cases hcs : csD with
    | nil => simp [hcs] at hcsDLen; omega
    | cons _ _ => simp
  have hOneDen : BigInt.Denotes stJ 3#64 1 :=
    Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
  obtain ⟨mN, mO1, hu1, hd1, hN, hO1⟩ := sep_iff.mp (by framecalc using hm :
    ((cell64 (ek + 64#64) cN ⋆ cell64 (ek + 72#64) eN ⋆ cell64 (ek + 80#64) 1#64 ⋆
      cell64 (ek + 88#64) (BitVec.ofNat 64 allocN) ⋆ cell64 (ek + 96#64) (BitVec.ofNat 64 n) ⋆
      array64 cN (csN.set 0 3#64) ⋆ array (t := i32) eN eNs) ⋆ _) m)
  have hAtN : FmpzMpolyAt stJ (ek + 64#64) numP mN := by
    refine ⟨cN, eN, [3#64], (csN.set 0 3#64).drop 1, eNs.drop n,
      mpolyIsCanonical_single (by decide) (by simp [expN]),
      fun t ht e he => by
        simp [numP, expN] at ht; subst ht; simp at he; rcases he with ⟨_, _, rfl⟩; split <;> decide,
      rfl, by simp [hcsNLen]; omega,
      by simp [heNsLen, hcsNLen]; rw [Nat.sub_mul, Nat.one_mul], ⟨hOneDen, trivial⟩, ?_⟩
    dsimp only [numP]; simp only [List.length_singleton]
    rw [← hEqCN, ← hEqEN, show 1 + ((csN.set 0 3#64).drop 1).length = allocN by
      simp [hcsNLen]; omega]
    simp only [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 by decide,
      show (64#64 : BitVec 64) + 16#64 = 80#64 by decide,
      show (64#64 : BitVec 64) + 24#64 = 88#64 by decide,
      show (64#64 : BitVec 64) + 32#64 = 96#64 by decide]
    exact hN
  have hT1 := sep_iff.mpr ⟨mN, mO1, hu1, hd1, hAtN, hO1⟩
  obtain ⟨mD, mO2, hu2, hd2, hD, hO2⟩ := sep_iff.mp (by framecalc using hT1 :
    ((cell64 (ek + 104#64) cD ⋆ cell64 (ek + 112#64) eD ⋆ cell64 (ek + 120#64) 1#64 ⋆
      cell64 (ek + 128#64) (BitVec.ofNat 64 allocD) ⋆ cell64 (ek + 136#64) (BitVec.ofNat 64 n) ⋆
      array64 cD (csD.set 0 dH) ⋆ array (t := i32) eD eDs) ⋆ _) m)
  have hAtD : FmpzMpolyAt stJ (ek + 104#64) denP mD := by
    refine ⟨cD, eD, [dH], (csD.set 0 dH).drop 1, eDs.drop n,
      mpolyIsCanonical_single (by omega) (by simp),
      fun t ht e he => by simp [denP] at ht; subst ht; simp at he; rcases he with ⟨_, rfl⟩; decide,
      rfl, by simp [hcsDLen]; omega,
      by simp [heDsLen, hcsDLen]; rw [Nat.sub_mul, Nat.one_mul], ⟨hDenDH, trivial⟩, ?_⟩
    dsimp only [denP]; simp only [List.length_singleton]
    rw [← hEqCD, ← hEqED, show 1 + ((csD.set 0 dH).drop 1).length = allocD by
      simp [hcsDLen]; omega]
    simp only [BitVec.add_assoc, show (104#64 : BitVec 64) + 8#64 = 112#64 by decide,
      show (104#64 : BitVec 64) + 16#64 = 120#64 by decide,
      show (104#64 : BitVec 64) + 24#64 = 128#64 by decide,
      show (104#64 : BitVec 64) + 32#64 = 136#64 by decide]
    exact hD
  have hT2 := sep_iff.mpr ⟨mD, mO2, hu2, hd2, hAtD, hO2⟩
  obtain ⟨mQ, mOQ, huQ, hdQ, hQ1, hOQ⟩ := sep_iff.mp (by framecalc using hT2 :
    ((FmpzMpolyAt stJ (ek + 64#64) numP ⋆ FmpzMpolyAt stJ (ek + 64#64 + 40#64) denP) ⋆ _) m)
  exact sep_iff.mpr ⟨mQ, mOQ, huQ, hdQ, ⟨rfl, by simp, hQ1⟩, by framecalc using hOQ⟩

/-- Helper: build and canonicalise one Vieta eigenvalue `eigs_out[j] = x_j / D` after `ca_init` +
field/nvars stores. -/
private theorem caMatEig_build_vieta_elem (Γ : Env)
    (hMpFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hMpQCan : Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonSpec)
    {L : CaCtxLayout} {ctx ek dH : BitVec 64} {stJ : PoolState} {ar0 : ArenaState}
    {csV : CaCtxState} {n j fi D : Nat} {eXs : List (BitVec 64)} {ideal : List FmpzMpoly}
    {vp : FmpzPoly} {rs : List (FmpzPoly × CComplex)} {F : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {Jf : Cont [i64]} {m3 : Mem 64}
    (hn : n < 2 ^ 16) (hjLtN : j < n) (hDPos : 0 < D) (heXsLen : eXs.length = n)
    (hrsLen : rs.length = n)
      (hGetFi : csV.fields[fi]? = some (.mpoly (eXs.map BitVec.toNat) ideal true (D : Int) vp))
    (hExJ : ∃ e : CaExtEntry,
      csV.exts[(eXs.getD j 0#64).toNat]? = some e ∧ e.kind.denote = (rs[j]'(by omega)).2)
    (hstJ : stJ.Wf) (har0 : ar0.Wf) (hDenDH : BigInt.Denotes stJ dH (D : Int))
    (hm3 :
      (CaCtxFullAt L ctx stJ ar0 csV ⋆ cell64 ek (BitVec.ofNat 64 fi) ⋆ cell64 (ek + 8#64) 0#64 ⋆
      BigRat.AtRat stJ (ek + 16#64) 0 ⋆ FmpqPolyEmptySlot (ek + 32#64) ⋆
      cell64 (ek + 64#64) 0#64 ⋆ cell64 (ek + 72#64) 0#64 ⋆ cell64 (ek + 80#64) 0#64 ⋆
      cell64 (ek + 88#64) 0#64 ⋆ cell64 (ek + 96#64) (BitVec.ofNat 64 n) ⋆
      cell64 (ek + 104#64) 0#64 ⋆ cell64 (ek + 112#64) 0#64 ⋆ cell64 (ek + 120#64) 0#64 ⋆
      cell64 (ek + 128#64) 0#64 ⋆ cell64 (ek + 136#64) (BitVec.ofNat 64 n) ⋆ F) m3)
    (hFailE : ∀ (stF : PoolState) (arF : ArenaState) (mF : Mem 64),
      CaPolyStep stJ stF ar0 arF → (CaCtxFullAt L ctx stF arF csV ⋆ CaFullSlot ek ⋆ F) mF →
        Q (0#64, ()) mF)
    (hOkE : ∀ (stF : PoolState) (arF : ArenaState) (eOut : CaElemRef) (mF : Mem 64),
      CaPolyStep stJ stF ar0 arF → CaElemWf csV eOut → caDen csV.toRef eOut =
        some (rs[j]'(by omega)).2 →
      (CaCtxFullAt L ctx stF arF csV ⋆ CaFullAt stF ek eOut ⋆ F) mF →
      Jf (BitVec.ofNat 64 (j + 1), ()) mF) :
    wp Γ Q X (.let_ { code := .add i64, args := (Arg.var ek, Arg.imm 64, ()) } fun p53 =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_fit_length"
        (Arg.var L.arenaPtr, Arg.var p53.1, Arg.imm 1, ()) fun p54 =>
      .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p54.1, Arg.imm 0, ()) } fun p55 =>
      .jnz (Arg.var p55.1) (.ret (Arg.imm 0, ()))
      (.let_ { code := .add i64, args := (Arg.var ek, Arg.imm 104, ()) } fun p56 =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_fit_length"
        (Arg.var L.arenaPtr, Arg.var p56.1, Arg.imm 1, ()) fun p57 =>
      .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p57.1, Arg.imm 0, ()) } fun p58 =>
      .jnz (Arg.var p58.1) (.ret (Arg.imm 0, ()))
      (.let_ { code := .add i64, args := (Arg.var ek, Arg.imm 64, ()) } fun p59 =>
      .load i64 (Arg.var p59.1) fun ld9 =>
      .let_ { code := .mul i64, args := (Arg.imm 0, Arg.imm 8, ()) } fun p60 =>
      .let_ { code := .add i64, args := (Arg.var ld9, Arg.var p60.1, ()) } fun p61 =>
      .store (t := i64) (Arg.imm 3) (Arg.var p61.1)
      (.let_ { code := .add i64, args := (Arg.var ek, Arg.imm 104, ()) } fun p62 =>
      .load i64 (Arg.var p62.1) fun ld10 =>
      .let_ { code := .mul i64, args := (Arg.imm 0, Arg.imm 8, ()) } fun p63 =>
      .let_ { code := .add i64, args := (Arg.var ld10, Arg.var p63.1, ()) } fun p64 =>
      .store (t := i64) (Arg.var dH) (Arg.var p64.1)
      (.group (sig := [[i64]]) (fun Js1 => Blocks.cons (fun p65 =>
        .let_
          { code := .cmp .ult i64 .bool rfl, args :=
            (Arg.var p65.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p66 =>
        .jnz (Arg.var p66.1)
          (.let_ { code := .add i64, args := (Arg.var ek, Arg.imm 72, ()) } fun p =>
           .load i64 (Arg.var p.1) fun ld =>
           .let_ { code := .mul i64, args := (Arg.var p65.1, Arg.imm 4, ()) } fun p =>
           .let_ { code := .add i64, args := (Arg.var ld, Arg.var p.1, ()) } fun p =>
           .group (sig := [[i32]]) (fun _Js => Blocks.cons (fun p67 =>
             .store (t := i32) (Arg.var p67.1) (Arg.var p.1)
             (.let_ { code := .add i64, args := (Arg.var ek, Arg.imm 112, ()) } fun p =>
              .load i64 (Arg.var p.1) fun ld =>
              .let_ { code := .mul i64, args := (Arg.var p65.1, Arg.imm 4, ()) } fun p =>
              .let_ { code := .add i64, args := (Arg.var ld, Arg.var p.1, ()) } fun p =>
              .store (t := i32) (Arg.imm 0) (Arg.var p.1)
              (.let_ { code := .add i64, args := (Arg.var p65.1, Arg.imm 1, ()) } fun p =>
               .jump Js1.1 (Arg.var p.1, ())))) Blocks.nil) fun Js =>
           .let_
             { code := .cmp .eq i64 .bool rfl, args :=
               (Arg.var p65.1, Arg.var (BitVec.ofNat 64 j), ()) } fun p =>
           .jnz (Arg.var p.1) (.jump Js.1 (Arg.imm 1, ())) (.jump Js.1 (Arg.imm 0, ())))
          (.let_ { code := .add i64, args := (Arg.var ek, Arg.imm 80, ()) } fun p67 =>
           .store (t := i64) (Arg.imm 1) (Arg.var p67.1)
           (.let_ { code := .add i64, args := (Arg.var ek, Arg.imm 120, ()) } fun p68 =>
           .store (t := i64) (Arg.imm 1) (Arg.var p68.1)
           (.load i64 (Arg.var ctx) fun ld =>
            .let_ { code := .add i64, args := (Arg.var ek, Arg.imm 64, ()) } fun p =>
            .call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_q_canonicalise"
              (Arg.var ld, Arg.var p.1, ()) fun p =>
            .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
            .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
              (.let_
                { code := .add i64, args := (Arg.var (BitVec.ofNat 64 j), Arg.imm 1, ()) } fun p =>
               .jump Jf (Arg.var p.1, ())))))) Blocks.nil)
        fun Js1 => .jump Js1.1 (Arg.imm 0, ())))))) m3 := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hjNat : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hMkEmptySlot : ∀ {p : BitVec 64} {m0 : Mem 64},
      (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
       cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 n)) m0 → FmpzMpolySlot p m0 :=
    fun h => ⟨0, 0#64, 0#64, BitVec.ofNat 64 n, 0, [], [], by simp, rfl, by decide, by simp, by
      simp only [array64, array]; framecalc using h⟩
  wp_unfold
  -- 1. `fmpz_mpoly_fit_length(arena, ek + 64, 1)`
  obtain ⟨Far1, hSpAr1, hReAr1⟩ :=
    caCtxFullAt_split_arena (m := m3)
      (by framecalc using hm3 : (CaCtxFullAt L ctx stJ ar0 csV ⋆ _) m3)
  obtain ⟨mA, mO, hu, hd, hA, hO⟩ := sep_iff.mp (by framecalc using hSpAr1 :
    ((cell64 (ek + 64#64) 0#64 ⋆ cell64 (ek + 72#64) 0#64 ⋆ cell64 (ek + 80#64) 0#64 ⋆
      cell64 (ek + 88#64) 0#64 ⋆ cell64 (ek + 96#64) (BitVec.ofNat 64 n)) ⋆ _) m3)
  let PNum : Mem 64 → Prop := fun m0 =>
    ∃ c e : BitVec 64, (cell64 (ek + 64#64) c ⋆ cell64 (ek + 64#64 + 8#64) e ⋆
      cell64 (ek + 64#64 + 16#64) 0#64 ⋆ cell64 (ek + 64#64 + 24#64) 0#64 ⋆
      cell64 (ek + 64#64 + 32#64) (BitVec.ofNat 64 n)) m0
  have hA' : PNum mA := by
    refine ⟨0#64, 0#64, ?_⟩
    simp only [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 by decide,
      show (64#64 : BitVec 64) + 16#64 = 80#64 by decide,
                                                    show (64#64 : BitVec 64) + 24#64 =
                                                      88#64 by decide,
      show (64#64 : BitVec 64) + 32#64 = 96#64 by decide]
    exact hA
  have hNum0 := sep_iff.mpr ⟨mA, mO, hu, hd, hA', hO⟩
  obtain ⟨dN, hdN⟩ := withDom_intro hNum0
  refine wp_call_spec hMpFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar0, n, dN, _, har0, by omega, by framecalc using hdN,
    fun rc1 ar1 dN' cN eN allocN csN esN m4 hrc1 har1 hExt1 _ => ?_⟩
  dsimp only; refine ⟨fun h11 h1LeN hallN hcsNLen hesNLen hm4 => ?_, fun h01 hm4 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hm4U := withDom_elim (by framecalc using hm4 : (WithDom _ dN' ⋆ _) m4)
    -- 2. `fmpz_mpoly_fit_length(arena, ek + 104, 1)`
    obtain ⟨mAD, mOD, huD, hdD0, hAD, hOD⟩ := sep_iff.mp (by framecalc using hm4U :
      ((cell64 (ek + 104#64) 0#64 ⋆ cell64 (ek + 112#64) 0#64 ⋆ cell64 (ek + 120#64) 0#64 ⋆
        cell64 (ek + 128#64) 0#64 ⋆ cell64 (ek + 136#64) (BitVec.ofNat 64 n)) ⋆ _) m4)
    let PDen : Mem 64 → Prop := fun m0 =>
      ∃ c e : BitVec 64, (cell64 (ek + 104#64) c ⋆ cell64 (ek + 104#64 + 8#64) e ⋆
        cell64 (ek + 104#64 + 16#64) 0#64 ⋆ cell64 (ek + 104#64 + 24#64) 0#64 ⋆
        cell64 (ek + 104#64 + 32#64) (BitVec.ofNat 64 n)) m0
    have hAD' : PDen mAD := by
      refine ⟨0#64, 0#64, ?_⟩
      simp only [BitVec.add_assoc, show (104#64 : BitVec 64) + 8#64 = 112#64 by decide,
        show (104#64 : BitVec 64) + 16#64 = 120#64 by decide,
                                                        show (104#64 : BitVec 64) + 24#64 =
                                                          128#64 by decide,
        show (104#64 : BitVec 64) + 32#64 = 136#64 by decide]
      exact hAD
    have hDen0 := sep_iff.mpr ⟨mAD, mOD, huD, hdD0, hAD', hOD⟩
    obtain ⟨dD, hdD⟩ := withDom_intro hDen0
    wp_unfold
    refine wp_call_spec hMpFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar1, n, dD, _, har1, by omega, by framecalc using hdD,
      fun rc2 ar2 dD' cD eD allocD csD esD m5 hrc2 har2 hExt2 _ => ?_⟩
    dsimp only; refine ⟨fun h12 h1LeD hallD hcsDLen hesDLen hm5 => ?_, fun h02 hm5 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      have hm5U := withDom_elim (by framecalc using hm5 : (WithDom _ dD' ⋆ _) m5)
      have hm5Ctx := hReAr1 ar2 _ m5 (by framecalc using hm5U)
      have h1N : 1 ≤ allocN := by simpa using h1LeN
      have h1D : 1 ≤ allocD := by simpa using h1LeD
      -- Store `num.coeffs[0] = 3` and `den.coeffs[0] = dH`
      wp_unfold
      refine ⟨cN, loadVal_cell64 (by framecalc using hm5Ctx), ?_⟩
      obtain ⟨hokCN, hm6⟩ :=
        store_array (t := i64) (i := 0) 3#64 (by decide) (by omega : 0 < csN.length)
        (by rw [← array64_eq_array]; framecalc using hm5Ctx : (array (t := i64) cN csN ⋆ _) m5)
      rw [← array64_eq_array] at hm6
      simp only [show i64.bytes * 0 = 0 from rfl, BitVec.add_zero] at hokCN hm6
      rw [show cN + (0 : BitVec 64) * 8 = cN by bv_normalize]
      refine ⟨hokCN, ?_⟩
      let m6 := storeMem m5 i64 cN 3#64
      have hm6' : (array64 cN (csN.set 0 3#64) ⋆ _) m6 := hm6
      refine ⟨cD, loadVal_cell64 (by framecalc using hm6), ?_⟩
      obtain ⟨hokCD, hm7⟩ :=
        store_array (t := i64) (i := 0) dH (by decide) (by omega : 0 < csD.length)
        (by rw [← array64_eq_array]; framecalc using hm6' : (array (t := i64) cD csD ⋆ _) m6)
      rw [← array64_eq_array] at hm7
      simp only [show i64.bytes * 0 = 0 from rfl, BitVec.add_zero] at hokCD hm7
      rw [show cD + (0 : BitVec 64) * 8 = cD by bv_normalize]
      refine ⟨hokCD, ?_⟩
      let m7 := storeMem m6 i64 cD dH
      have hm7' : (array64 cD (csD.set 0 dH) ⋆ _) m7 := hm7
      -- Loop `v = 0 .. n`: set `eN[v] = (v == j) ? 1 : 0`, `eD[v] = 0`
      let InvV : Nat × List (BitVec 32) × List (BitVec 32) → Prop :=
        fun ⟨v, eNs, eDs⟩ =>
          v ≤ n ∧ eNs.length = allocN * n ∧ eDs.length = allocD * n ∧
          (∀ u (hu : u < v) (hE : u < eNs.length), eNs[u]'hE = if u = j then 1#32 else 0#32) ∧
          (∀ u (hu : u < v) (hE : u < eDs.length), eDs[u]'hE = 0#32)
      let MemV : Nat × List (BitVec 32) × List (BitVec 32) → Mem 64 → Prop :=
        fun ⟨_, eNs, eDs⟩ =>
          CaCtxFullAt L ctx stJ ar2 csV ⋆ cell64 ek (BitVec.ofNat 64 fi) ⋆ cell64 (ek + 8#64) 0#64 ⋆
          BigRat.AtRat stJ (ek + 16#64) 0 ⋆ FmpqPolyEmptySlot (ek + 32#64) ⋆
          cell64 (ek + 64#64) cN ⋆ cell64 (ek + 72#64) eN ⋆ cell64 (ek + 80#64) 0#64 ⋆
          cell64 (ek + 88#64) (BitVec.ofNat 64 allocN) ⋆ cell64 (ek + 96#64) (BitVec.ofNat 64 n) ⋆
          array64 cN (csN.set 0 3#64) ⋆ array (t := i32) eN eNs ⋆
          cell64 (ek + 104#64) cD ⋆ cell64 (ek + 112#64) eD ⋆ cell64 (ek + 120#64) 0#64 ⋆
          cell64 (ek + 128#64) (BitVec.ofNat 64 allocD) ⋆ cell64 (ek + 136#64) (BitVec.ofNat 64 n) ⋆
          array64 cD (csD.set 0 dH) ⋆ array (t := i32) eD eDs ⋆ F
      refine wp_while_record
        (α := Nat × List (BitVec 32) × List (BitVec 32))
        (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n - s.1) InvV MemV emp
        (fun Jv hJv => by
          wp_unfold
          exact hJv (0, esN, esD) m7
            ⟨Nat.zero_le _, hesNLen, hesDLen, fun _ h _ => by omega, fun _ h _ => by omega⟩
            (by dsimp only [MemV]; framecalc using hm7'))
        (fun Jv ⟨v, eNs, eDs⟩ mlV ⟨hvLe, heNsLen, heDsLen, hNok, hDok⟩ hmlV ihV => ?_)
      have hvNat : (BitVec.ofNat 64 v).toNat = v := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Blocks.get]; wp_unfold; dsimp only [MemV] at hmlV
      fbranch hvLt hvGe
      · have hvLtN : v < n := by rw [hvNat, hnNat] at hvLt; exact hvLt
        have hvLtEN : v < eNs.length := by have := Nat.mul_le_mul_right n h1N; omega
        have hvLtED : v < eDs.length := by have := Nat.mul_le_mul_right n h1D; omega
        refine ⟨eN, loadVal_cell64 (by framecalc using hmlV), ?_⟩
        let valV : BitVec 32 := if v = j then 1#32 else 0#32
        refine wp_join_state1 (α := Unit) (proj := fun _ => valV) (fun _ m' => m' = mlV)
          (fun _ _ m' hm' => by
            subst m'; simp only [Blocks.get]; wp_unfold
            rw [show BitVec.ofNat 64 v * 4 = BitVec.ofNat 64 (4 * v) from bv64_mul_4_eq_eig v]
            obtain ⟨hokN, hmA⟩ := store_array (t := i32) (i := v) valV (by decide) hvLtEN
              (by framecalc using hmlV : (array (t := i32) eN eNs ⋆ _) mlV)
            simp only [show i32.bytes = 4 from rfl] at hokN hmA
            refine ⟨hokN, ?_⟩
            refine ⟨eD, loadVal_cell64 (by framecalc using hmA), ?_⟩
            obtain ⟨hokD, hmB⟩ := store_array (t := i32) (i := v) 0#32 (by decide) hvLtED
              (by framecalc using hmA : (array (t := i32) eD eDs ⋆ _)
                (storeMem mlV i32 (eN + BitVec.ofNat 64 (4 * v)) valV))
            simp only [show i32.bytes = 4 from rfl] at hokD hmB
            refine ⟨hokD, ?_⟩
            rw [bv64_ofNat_add_one (by omega)]
            refine ihV (v + 1, eNs.set v valV, eDs.set v 0#32) _ (by omega)
              ⟨by omega, by simp [heNsLen], by simp [heDsLen], fun u hu hE => ?_, fun u hu hE => ?_⟩
              (by dsimp only [MemV]; framecalc using hmB)
            · by_cases huv : u = v
              · subst huv; rw [List.getElem_set_self]
              · rw [List.getElem_set_ne (by omega)]; exact hNok u (by omega) _
            · by_cases huv : u = v
              · subst huv; rw [List.getElem_set_self]
              · rw [List.getElem_set_ne (by omega)]; exact hDok u (by omega) _)
          (fun Jv1 hJv1 => by
            wp_unfold; fbranch hvEqJ hvNeJ
            · have hvj : v = j := by have := congrArg BitVec.toNat hvEqJ; rwa [hvNat, hjNat] at this
              have hval : valV = 1#32 := by simp [valV, hvj]
              rw [show (1 : BitVec 32) = 1#32 from rfl, ← hval]; exact hJv1 () mlV rfl
            · have hvj : v ≠ j := fun h => hvNeJ (by rw [h])
              have hval : valV = 0#32 := by simp [valV, hvj]
              rw [show (0 : BitVec 32) = 0#32 from rfl, ← hval]; exact hJv1 () mlV rfl)
      · -- Exponents loop done (`v = n`): store lengths `= 1`, call `fmpz_mpoly_q_canonicalise`
        have hvEq : v = n := by rw [hvNat, hnNat] at hvGe; omega
        subst v
        obtain ⟨hokL1, hmL1⟩ :=
          store_cell64 (m := mlV) 1#64
            (by framecalc using hmlV : (cell64 (ek + 80#64) 0#64 ⋆ _) mlV)
        obtain ⟨hokL2, hmL2⟩ := store_cell64 (m := storeMem mlV i64 (ek + 80#64) 1#64) 1#64
          (by framecalc using hmL1 : (cell64 (ek + 120#64) 0#64 ⋆ _)
            (storeMem mlV i64 (ek + 80#64) 1#64))
        refine ⟨hokL1, hokL2, L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmL2), ?_⟩
        let mL2 := storeMem (storeMem mlV i64 (ek + 80#64) 1#64) i64 (ek + 120#64) 1#64
        have hmL2' : (cell64 (ek + 120#64) 1#64 ⋆ _) mL2 := hmL2
        let expN : List Nat := List.ofFn fun u : Fin n => if u.1 = j then 1 else 0
        let numP : FmpzMpoly := ⟨n, [⟨1, expN⟩]⟩
        let denP : FmpzMpoly := ⟨n, [⟨(D : Int), List.replicate n 0⟩]⟩
        have hRawQ := caMatEig_pack_rawQ (m := mL2) hDPos h1N h1D hallN hallD hcsNLen hcsDLen
          heNsLen heDsLen hDenDH hNok hDok (by framecalc using hmL2')
        obtain ⟨Fp, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_poly
          (by framecalc using hRawQ : (CaCtxFullAt L ctx stJ ar2 csV ⋆ _) mL2)
        refine wp_call_spec hMpQCan ?_; dsimp only [vals, Arg.val]
        refine ⟨L.poolPtr, L.arenaPtr, stJ, ar2, ⟨numP, denP⟩, _, hstJ, har2,
          by dsimp only [mL2] at hSpP; framecalc using hSpP,
          fun rcC stC arC Xc mC hrcC hPSC => ?_⟩
        dsimp only
        have hExt0C : CaPolyStep stJ stC ar0 arC :=
          ⟨hPSC.1, hPSC.2.1, hPSC.2.2.1,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hPSC.2.2.2)⟩
        refine ⟨fun h1C hnvN hnvD hEvalEq _ hmC => ?_, fun h0C hmC => ?_⟩
        · subst h1C; fbranch hbadC _hokC; · exact absurd hbadC (by decide)
          wp_unfold; rw [bv64_ofNat_add_one (by omega)]
          have h1 :=
            sep_mono (P' := Fp stC) (fun _ hx => hMonoP stJ stC _ hPSC.2.1 hx)
              (by framecalc using hmC : (Fp stJ ⋆ _) mC)
          have h2 := hReP stC arC _ mC (by framecalc using h1)
          have h3 := sep_mono (P' := BigRat.Slot (ek + 16#64)) (fun _ h => bigRatAtRat_to_slot h)
            (by framecalc using h2 : (BigRat.AtRat stJ (ek + 16#64) 0 ⋆ _) mC)
          have h4 :=
            sep_mono (P' := region (ek + 32#64) 32) (fun _ h => fmpqPolyEmptySlot_to_region32 h)
            (by framecalc using h3 : (FmpqPolyEmptySlot (ek + 32#64) ⋆ _) mC)
          obtain ⟨mX, mOX, huX, hdX, hX, hOX⟩ :=
            sep_iff.mp (by framecalc using h4 : (FmpzMpolyQAt stC (ek + 64#64) Xc ⋆ _) mC)
          have hXCan : mpolyQIsCanonical Xc := hX.1
          obtain ⟨mXN, mXD, _, _, hXN, hXD⟩ := sep_iff.mp hX.2
          have hXU32N : mpolyExpsU32 Xc.num.terms := by
            obtain ⟨_, _, _, _, _, _, hu, _⟩ := hXN; exact hu
          have hXU32D : mpolyExpsU32 Xc.den.terms := by
            obtain ⟨_, _, _, _, _, _, hu, _⟩ := hXD; exact hu
          have hFullEk :
            (CaCtxFullAt L ctx stC arC csV ⋆ CaFullAt stC ek (.mpolyQ fi Xc.num Xc.den) ⋆ F) mC :=
              by
            have ht := sep_iff.mpr ⟨mX, mOX, huX, hdX, hX, hOX⟩
            simp only [CaFullAt]; framecalc using ht
          refine hOkE stC arC (.mpolyQ fi Xc.num Xc.den) mC hExt0C
            ⟨eXs.map BitVec.toNat, ideal, true, (D : Int), vp, hGetFi, by
                simp [hnvN, heXsLen, numP],
             by simp [hnvD, heXsLen, denP], hXCan, hXU32N, hXU32D⟩ ?_ hFullEk
          -- Prove `caDen csV.toRef (.mpolyQ fi Xc.num Xc.den) = some (rs[j]).2`!
          simp only [caDen]
          have hGetRef : csV.toRef.fields[fi]? =
            some
              ((CaFieldEntry.mpoly (eXs.map BitVec.toNat) ideal true (D : Int) vp).toRef
                csV.exts) := by
            simp [CaCtxState.toRef, hGetFi]
          rw [hGetRef]; dsimp only
          let env :=
            ((CaFieldEntry.mpoly (eXs.map BitVec.toNat) ideal true (D : Int) vp).toRef csV.exts).env
          have hDNe : (CReal.ofRat (D : Rat), (0 : CReal)) ≠ (0, 0) := fun h => by
            have h1 := congrArg Prod.fst h
            have :=
              (CReal.ofRat_inj (p := (D : Rat)) (q := 0)).mp
                (by simpa only [CReal.ofRat_zero] using h1)
            have := congrArg Rat.num this; simp at this; omega
          have hDenVal : evalMpolyC denP env = (CReal.ofRat (D : Rat), 0) :=
            evalMpolyC_const_term n (D : Int) env
          obtain ⟨hDenXcNe, hDivEq⟩ := hEvalEq env (by rw [hDenVal]; exact hDNe)
          split
          · exact absurd ‹_› hDenXcNe
          · rw [hDivEq, hDenVal, evalMpolyC_unit_monomial n j hjLtN env]
            have hEnvJ : env j = CComplex.cMul (CReal.ofRat (D : Rat), 0) (rs[j]'(by omega)).2 := by
              obtain ⟨eJ, hGetEJ, hDenEJ⟩ := hExJ
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < eXs.length),
                Option.getD_some] at hGetEJ
              simp only [env, CaFieldEntry.toRef, CaFieldRef.env, ↓reduceIte,
                List.getElem?_map, List.getElem?_eq_getElem (by omega : j < eXs.length),
                  Option.map_some,
                hGetEJ, hDenEJ]
              rfl
            rw [hEnvJ]; congr 1
            rw [cComplex_cDiv_eq_iff hDNe]
            apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind
        · subst h0C; fbranch _hokC hbadC
          · wp_unfold
            have h1 :=
              sep_mono (P' := Fp stC) (fun _ hx => hMonoP stJ stC _ hPSC.2.1 hx)
                (by framecalc using hmC : (Fp stJ ⋆ _) mC)
            have h2 := hReP stC arC _ mC (by framecalc using h1)
            have h3 :=
              sep_mono (P' := BigRat.AtRat stC (ek + 16#64) 0)
                (fun _ h => BigRat.AtRat.mono hPSC.2.1 h)
              (by framecalc using h2 : (BigRat.AtRat stJ (ek + 16#64) 0 ⋆ _) mC)
            simp only [FmpzMpolyQSlot, BitVec.add_assoc] at h3
            obtain ⟨mSl, mO, hu, hd, hSl, hO⟩ := sep_iff.mp (by framecalc using h3 :
              ((cell64 ek (BitVec.ofNat 64 fi) ⋆ cell64 (ek + 8#64) 0#64 ⋆
                BigRat.AtRat stC (ek + 16#64) 0 ⋆ FmpqPolyEmptySlot (ek + 32#64) ⋆
                FmpzMpolySlot (ek + 64#64) ⋆ FmpzMpolySlot (ek + 104#64)) ⋆ _) mC)
            exact hFailE stC arC mC hExt0C
              (by have ht :=
                sep_iff.mpr ⟨mSl, mO, hu, hd, caMatEig_slot_pack hSl, hO⟩; framecalc using ht)
          · exact absurd rfl hbadC
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold
        have hm5U := withDom_elim (by framecalc using hm5 : (WithDom _ dD' ⋆ _) m5)
        have hm5Ctx := hReAr1 ar2 _ m5 (by framecalc using hm5U)
        obtain ⟨mN, mO1, hu1, hd1, hN, hO1⟩ := sep_iff.mp (by framecalc using hm5Ctx :
          ((cell64 (ek + 64#64) cN ⋆ cell64 (ek + 64#64 + 8#64) eN ⋆
            cell64 (ek + 64#64 + 16#64) 0#64 ⋆
            cell64 (ek + 64#64 + 24#64) (BitVec.ofNat 64 allocN) ⋆
              cell64 (ek + 64#64 + 32#64) (BitVec.ofNat 64 n) ⋆
            array64 cN csN ⋆ array (t := i32) eN esN) ⋆ _) m5)
        have hSlotN : FmpzMpolySlot (ek + 64#64) mN :=
          ⟨allocN, cN, eN, BitVec.ofNat 64 n, 0, csN, esN, by omega, hcsNLen, by omega, by
              rw [hnNat]; exact hesNLen, by
            simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 by decide,
              show (64#64 : BitVec 64) + 16#64 = 80#64 by decide,
                                                            show (64#64 : BitVec 64) + 24#64 =
                                                              88#64 by decide,
              show (64#64 : BitVec 64) + 32#64 = 96#64 by decide] using hN⟩
        have hT := sep_iff.mpr ⟨mN, mO1, hu1, hd1, hSlotN, hO1⟩
        obtain ⟨mSl, mO, hu, hd, hSl, hO⟩ := sep_iff.mp (by framecalc using hT :
          ((cell64 ek (BitVec.ofNat 64 fi) ⋆ cell64 (ek + 8#64) 0#64 ⋆
            BigRat.AtRat stJ (ek + 16#64) 0 ⋆ FmpqPolyEmptySlot (ek + 32#64) ⋆
            FmpzMpolySlot (ek + 64#64) ⋆ FmpzMpolySlot (ek + 104#64)) ⋆ _) m5)
        exact hFailE stJ ar2 m5
          ⟨hstJ, PoolState.Extends.refl stJ, har2, ArenaState.Extends.trans hExt1 hExt2⟩
          (by have ht :=
            sep_iff.mpr ⟨mSl, mO, hu, hd, caMatEig_slot_pack hSl, hO⟩; framecalc using ht)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold
      have hm4U := withDom_elim (by framecalc using hm4 : (WithDom _ dN' ⋆ _) m4)
      have hm4Ctx := hReAr1 ar1 _ m4 (by framecalc using hm4U)
      obtain ⟨mD, mO1, hu1, hd1, hD, hO1⟩ := sep_iff.mp (by framecalc using hm4Ctx :
        ((cell64 (ek + 104#64) 0#64 ⋆ cell64 (ek + 112#64) 0#64 ⋆ cell64 (ek + 120#64) 0#64 ⋆
          cell64 (ek + 128#64) 0#64 ⋆ cell64 (ek + 136#64) (BitVec.ofNat 64 n)) ⋆ _) m4)
      have hT := sep_iff.mpr ⟨mD, mO1, hu1, hd1, hMkEmptySlot (p := ek + 104#64) (by
        simp only [BitVec.add_assoc, show (104#64 : BitVec 64) + 8#64 = 112#64 by decide,
          show (104#64 : BitVec 64) + 16#64 = 120#64 by decide,
                                                          show (104#64 : BitVec 64) + 24#64 =
                                                            128#64 by decide,
          show (104#64 : BitVec 64) + 32#64 = 136#64 by decide]; exact hD), hO1⟩
      obtain ⟨mSl, mO, hu, hd, hSl, hO⟩ := sep_iff.mp (by framecalc using hT :
        ((cell64 ek (BitVec.ofNat 64 fi) ⋆ cell64 (ek + 8#64) 0#64 ⋆
          BigRat.AtRat stJ (ek + 16#64) 0 ⋆ FmpqPolyEmptySlot (ek + 32#64) ⋆
          FmpzMpolySlot (ek + 64#64) ⋆ FmpzMpolySlot (ek + 104#64)) ⋆ _) m4)
      exact hFailE stJ ar1 m4 ⟨hstJ, PoolState.Extends.refl stJ, har1, hExt1⟩
        (by have ht :=
          sep_iff.mpr ⟨mSl, mO, hu, hd, caMatEig_slot_pack hSl, hO⟩; framecalc using ht)
    · exact absurd rfl hbad1

/-! ## 2. Vieta Shared-Field Eigenvalue Builder Helper -/

private theorem caMatEig_vieta_fill (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hExtAdd : Γ.Has "ca_ctx_ext_find_or_add_qqbar" caCtxExtFindOrAddQqbarFullSpec)
    (hVieta : Γ.Has "ca_field_build_ideal_vieta" caFieldBuildIdealVietaFullSpec)
    (hMpFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hMpQCan : Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonSpec)
    {L : CaCtxLayout} {ctx eigsPtr cntPtr matPtr qp qroots eidxs fslot wOld : BitVec 64}
    {st stR : PoolState} {ar arR : ArenaState} {cs : CaCtxState}
    {n : Nat} {es : List CaElemRef} {P : FmpqPoly} {rs : List (FmpzPoly × CComplex)}
    {wsE : List (BitVec 64)} {wF : BitVec 64} {PExtra R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {mR : Mem 64}
    (hn : n < 2 ^ 16) (hnGe2 : 2 ≤ n) (hPeq : P = charpoly (caMatAsFmpq n n es))
    (hPmon : qPolyIsMonic P) (hPlen : P.length = n + 1)
    (hrsLen : rs.length = n) (hwsELen : wsE.length = n)
    (hrsRoot : ∀ rz ∈ rs, evalQPolyC P rz.2 = (0, 0))
    (hrsDist : ∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length),
      i < j → (rs[i]'hi).2 ≠ (rs[j]'hj).2)
    (hPSR : CaPolyStep st stR ar arR)
    (hmR : (CaCtxFullAt L ctx stR arR cs ⋆ PExtra ⋆ FmpqPolyAt stR qp P ⋆
      QqbarQSepArrayAt stR qroots rs ⋆ array64 eidxs wsE ⋆ cell64 fslot wF ⋆
      CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆ CaMatFullAt stR matPtr n n es ⋆ R) mR)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (PP : Mem 64 → Prop)
      (m' : Mem 64), CaPolyStep st st' ar ar' → cs.Extends cs' → (cs.LogNonzero → cs'.LogNonzero) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ PP ⋆ CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆
       CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (eigs : List CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → cs.Extends cs' →
      (cs.LogNonzero → cs'.LogNonzero) →
      (rc = 1#64 → eigs.length ≤ n → (∀ e ∈ eigs, CaElemWf cs' e) →
        (caListAllRat es = true →
          ∀ e ∈ eigs, ∃ z : CComplex, caDen cs'.toRef e = some z ∧
            evalQPolyC (charpoly (caMatAsFmpq n n es)) z = (0, 0)) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullArrayAt st' eigsPtr eigs ⋆
         CaFullSlotsAt (eigsPtr + BitVec.ofNat 64 (144 * eigs.length)) (n - eigs.length) ⋆
         cell64 cntPtr (BitVec.ofNat 64 eigs.length) ⋆
         CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlotsAt eigsPtr n ⋆
         cell64 cntPtr wOld ⋆ CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p41 =>
      .let_
        { code := .cmp .ult i64 .bool rfl, args :=
          (Arg.var p41.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p42 =>
      .jnz (Arg.var p42.1)
        (.let_ { code := .mul i64, args := (Arg.var p41.1, Arg.imm 8, ()) } fun p43 =>
         .let_ { code := .add i64, args := (Arg.var eidxs, Arg.var p43.1, ()) } fun p44 =>
         .let_ { code := .mul i64, args := (Arg.var p41.1, Arg.imm 104, ()) } fun p45 =>
         .let_ { code := .add i64, args := (Arg.var qroots, Arg.var p45.1, ()) } fun p46 =>
         .call (as := [i64, i64, i64]) (bs := [i64]) "ca_ctx_ext_find_or_add_qqbar"
           (Arg.var ctx, Arg.var p44.1, Arg.var p46.1, ()) fun p =>
         .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
         .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
           (.let_ { code := .add i64, args := (Arg.var p41.1, Arg.imm 1, ()) } fun p =>
            .jump Js.1 (Arg.var p.1, ())))
        (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "ca_field_build_ideal_vieta"
          (Arg.var ctx, Arg.var fslot, Arg.var qp, Arg.var eidxs, Arg.var (BitVec.ofNat 64 n), ())
            fun p43 =>
         .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p43.1, Arg.imm 0, ()) } fun p44 =>
         .jnz (Arg.var p44.1) (.ret (Arg.imm 0, ()))
         (.load i64 (Arg.var fslot) fun ld7 =>
          .let_ { code := .add i64, args := (Arg.var qp, Arg.imm 8, ()) } fun p45 =>
          .load i64 (Arg.var p45.1) fun ld8 =>
          .group (sig := [[i64]]) (fun Js => Blocks.cons (fun p46 =>
            .let_
              { code := .cmp .ult i64 .bool rfl, args :=
                (Arg.var p46.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p47 =>
            .jnz (Arg.var p47.1)
              (.let_ { code := .mul i64, args := (Arg.var p46.1, Arg.imm 144, ()) } fun p48 =>
               .let_ { code := .add i64, args := (Arg.var eigsPtr, Arg.var p48.1, ()) } fun p49 =>
               .call (as := [i64]) (bs := []) "ca_init" (Arg.var p49.1, ()) fun _ =>
               .store (t := i64) (Arg.var ld7) (Arg.var p49.1)
               (.let_ { code := .add i64, args := (Arg.var p49.1, Arg.imm 96, ()) } fun p51 =>
               .store (t := i64) (Arg.var (BitVec.ofNat 64 n)) (Arg.var p51.1)
               (.let_ { code := .add i64, args := (Arg.var p49.1, Arg.imm 136, ()) } fun p52 =>
               .store (t := i64) (Arg.var (BitVec.ofNat 64 n)) (Arg.var p52.1)
               (.let_ { code := .add i64, args := (Arg.var p49.1, Arg.imm 64, ()) } fun p53 =>
               .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_fit_length"
                 (Arg.var L.arenaPtr, Arg.var p53.1, Arg.imm 1, ()) fun p54 =>
               .let_
                 { code := .cmp .eq i64 .bool rfl, args := (Arg.var p54.1, Arg.imm 0, ()) }
                   fun p55 =>
               .jnz (Arg.var p55.1) (.ret (Arg.imm 0, ()))
               (.let_ { code := .add i64, args := (Arg.var p49.1, Arg.imm 104, ()) } fun p56 =>
               .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_fit_length"
                 (Arg.var L.arenaPtr, Arg.var p56.1, Arg.imm 1, ()) fun p57 =>
               .let_
                 { code := .cmp .eq i64 .bool rfl, args := (Arg.var p57.1, Arg.imm 0, ()) }
                   fun p58 =>
               .jnz (Arg.var p58.1) (.ret (Arg.imm 0, ()))
               (.let_ { code := .add i64, args := (Arg.var p49.1, Arg.imm 64, ()) } fun p59 =>
               .load i64 (Arg.var p59.1) fun ld9 =>
               .let_ { code := .mul i64, args := (Arg.imm 0, Arg.imm 8, ()) } fun p60 =>
               .let_ { code := .add i64, args := (Arg.var ld9, Arg.var p60.1, ()) } fun p61 =>
               .store (t := i64) (Arg.imm 3) (Arg.var p61.1)
               (.let_ { code := .add i64, args := (Arg.var p49.1, Arg.imm 104, ()) } fun p62 =>
               .load i64 (Arg.var p62.1) fun ld10 =>
               .let_ { code := .mul i64, args := (Arg.imm 0, Arg.imm 8, ()) } fun p63 =>
               .let_ { code := .add i64, args := (Arg.var ld10, Arg.var p63.1, ()) } fun p64 =>
               .store (t := i64) (Arg.var ld8) (Arg.var p64.1)
               (.group (sig := [[i64]]) (fun Js1 => Blocks.cons (fun p65 =>
                 .let_
                   { code := .cmp .ult i64 .bool rfl, args :=
                     (Arg.var p65.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p66 =>
                 .jnz (Arg.var p66.1)
                   (.let_ { code := .add i64, args := (Arg.var p49.1, Arg.imm 72, ()) } fun p =>
                    .load i64 (Arg.var p.1) fun ld =>
                    .let_ { code := .mul i64, args := (Arg.var p65.1, Arg.imm 4, ()) } fun p =>
                    .let_ { code := .add i64, args := (Arg.var ld, Arg.var p.1, ()) } fun p =>
                    .group (sig := [[i32]]) (fun _Js => Blocks.cons (fun p67 =>
                      .store (t := i32) (Arg.var p67.1) (Arg.var p.1)
                      (.let_ { code := .add i64, args := (Arg.var p49.1, Arg.imm 112, ()) } fun p =>
                       .load i64 (Arg.var p.1) fun ld =>
                       .let_ { code := .mul i64, args := (Arg.var p65.1, Arg.imm 4, ()) } fun p =>
                       .let_ { code := .add i64, args := (Arg.var ld, Arg.var p.1, ()) } fun p =>
                       .store (t := i32) (Arg.imm 0) (Arg.var p.1)
                       (.let_ { code := .add i64, args := (Arg.var p65.1, Arg.imm 1, ()) } fun p =>
                        .jump Js1.1 (Arg.var p.1, ())))) Blocks.nil) fun Js =>
                    .let_
                      { code := .cmp .eq i64 .bool rfl, args := (Arg.var p65.1, Arg.var p46.1, ()) }
                        fun p =>
                    .jnz (Arg.var p.1) (.jump Js.1 (Arg.imm 1, ())) (.jump Js.1 (Arg.imm 0, ())))
                   (.let_ { code := .add i64, args := (Arg.var p49.1, Arg.imm 80, ()) } fun p67 =>
                    .store (t := i64) (Arg.imm 1) (Arg.var p67.1)
                    (.let_ { code := .add i64, args := (Arg.var p49.1, Arg.imm 120, ()) } fun p68 =>
                    .store (t := i64) (Arg.imm 1) (Arg.var p68.1)
                    (.load i64 (Arg.var ctx) fun ld =>
                     .let_ { code := .add i64, args := (Arg.var p49.1, Arg.imm 64, ()) } fun p =>
                     .call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_q_canonicalise"
                       (Arg.var ld, Arg.var p.1, ()) fun p =>
                     .let_
                       { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) }
                         fun p =>
                     .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
                       (.let_ { code := .add i64, args := (Arg.var p46.1, Arg.imm 1, ()) } fun p =>
                        .jump Js.1 (Arg.var p.1, ())))))) Blocks.nil)
                 fun Js1 => .jump Js1.1 (Arg.imm 0, ())))))))))
              (.store (t := i64) (Arg.var (BitVec.ofNat 64 n)) (Arg.var cntPtr)
                (.ret (Arg.imm 1, ())))) Blocks.nil)
            fun Js => .jump Js.1 (Arg.imm 0, ())))) Blocks.nil)
      fun Js => .jump Js.1 (Arg.imm 0, ())) mR := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- Loop 1: register `qroots[0..n)` into `ctx->exts` -> `eXs`
  let InvE : Nat × PoolState × ArenaState × CaCtxState × List (BitVec 64) → Prop :=
    fun ⟨k, stK, arK, csK, eXs⟩ =>
      k ≤ n ∧ eXs.length = n ∧ CaPolyStep st stK ar arK ∧ cs.Extends csK ∧
      (cs.LogNonzero → csK.LogNonzero) ∧
      ∀ j, j < k → ∃ e : CaExtEntry, csK.exts[(eXs.getD j 0#64).toNat]? = some e ∧
        e.kind.denote = (rs.getD j ([], (0, 0))).2
  let MemE : Nat × PoolState × ArenaState × CaCtxState × List (BitVec 64) → Mem 64 → Prop :=
    fun ⟨_, stK, arK, csK, eXs⟩ =>
      CaCtxFullAt L ctx stK arK csK ⋆ PExtra ⋆ FmpqPolyAt stK qp P ⋆
      QqbarQSepArrayAt stK qroots rs ⋆ array64 eidxs eXs ⋆ cell64 fslot wF ⋆
      CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆ CaMatFullAt stK matPtr n n es ⋆ R
  refine wp_while_record
    (α := Nat × PoolState × ArenaState × CaCtxState × List (BitVec 64))
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n - s.1) InvE MemE emp
    (fun Jk hJk => by
      wp_unfold
      exact hJk (0, stR, arR, cs, wsE) mR
        ⟨Nat.zero_le _, hwsELen, hPSR, CaCtxState.Extends.refl cs, id, fun _ h => by omega⟩
        (by dsimp only [MemE]; framecalc using hmR))
    (fun Jk ⟨k, stK, arK, csK, eXs⟩ mlK ⟨hkLe, heXsLen, hPSK, hcsK, hLNK, hExK⟩ hmlK ihK => ?_)
  have hkNat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; dsimp only [MemE] at hmlK
  fbranch hkLt hkGe
  · have hkLtN : k < n := by rw [hkNat, hnNat] at hkLt; exact hkLt
    rw [show BitVec.ofNat 64 k * 8 = BitVec.ofNat 64 (8 * k) from bv64_mul_8_eq k,
      show BitVec.ofNat 64 k * 104 = BitVec.ofNat 64 (104 * k) from bv64_mul_104_eq k]
    rw [array64_eq_array] at hmlK
    rw [array_focus (t := i64) eidxs eXs (by omega : k < eXs.length)] at hmlK
    rw [qqbarQSepArrayAt_split_elem (by omega : k < rs.length)] at hmlK
    refine wp_call_spec hExtAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stK, arK, csK, eXs[k]'(by omega), (rs[k]'(by omega)).1, (rs[k]'(by omega)).2, _,
      hPSK.1, hPSK.2.2.1, by framecalc using hmlK,
                               fun rcA stA arA csA idx mA hrcA hPSA hcsKA hLNKA _ => ?_⟩
    dsimp only; refine ⟨fun h1A ⟨eA, hGetA, hKindA⟩ hmA => ?_, fun h0A hmA => ?_⟩
    · subst h1A; fbranch hbadA _hokA; · exact absurd hbadA (by decide)
      wp_unfold; rw [bv64_ofNat_add_one (by omega)]
      have h1 :=
        sep_mono (P' := FmpqPolyAt stA qp P) (fun _ h => FmpqPolyAt.mono hPSA.2.1 h)
          (by framecalc using hmA : (FmpqPolyAt stK qp P ⋆ _) mA)
      have h2 :=
        sep_mono (P' := QqbarQSepArrayAt stA qroots (rs.take k))
          (fun _ h => qqbarQSepArrayAt_mono hPSA.2.1 h)
        (by framecalc using h1 : (QqbarQSepArrayAt stK qroots (rs.take k) ⋆ _) mA)
      have h3 :=
        sep_mono
          (P' := QqbarQSepArrayAt stA (qroots + BitVec.ofNat 64 (104 * (k + 1))) (rs.drop (k + 1)))
        (fun _ h => qqbarQSepArrayAt_mono hPSA.2.1 h)
        (by framecalc using h2 :
          (QqbarQSepArrayAt stK (qroots + BitVec.ofNat 64 (104 * (k + 1))) (rs.drop (k + 1)) ⋆ _)
            mA)
      have h4 :=
        sep_mono (P' := CaMatFullAt stA matPtr n n es) (fun _ h => CaMatFullAt.mono hPSA.2.1 h)
        (by framecalc using h3 : (CaMatFullAt stK matPtr n n es ⋆ _) mA)
      have hArr : (array64 eidxs (eXs.set k (BitVec.ofNat 64 idx)) ⋆
          QqbarQSepArrayAt stA qroots rs ⋆ CaCtxFullAt L ctx stA arA csA ⋆ PExtra ⋆
          FmpqPolyAt stA qp P ⋆ cell64 fslot wF ⋆ CaFullSlotsAt eigsPtr n ⋆
          cell64 cntPtr wOld ⋆ CaMatFullAt stA matPtr n n es ⋆ R) mA := by
        rw [array64_eq_array]
        rw [array_set (t := i64) eidxs eXs (by omega : k < eXs.length),
          qqbarQSepArrayAt_split_elem (by omega : k < rs.length)]
        framecalc using h4
      have hIdxLt : idx < csA.exts.length := (List.getElem?_eq_some_iff.mp hGetA).1
      have hcsAWf : csA.Wf L :=
        (caCtxFullAt_unpack (by framecalc using hmA : (CaCtxFullAt L ctx stA arA csA ⋆ _) mA)).1
      have hIdxBv : (BitVec.ofNat 64 idx).toNat = idx := by
        rcases hcsAWf.1 with ⟨_, _, _, _, _, hec, _, _⟩; have := hcsAWf.2.1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ihK (k + 1, stA, arA, csA, eXs.set k (BitVec.ofNat 64 idx)) mA (by omega)
        ⟨by omega, by simp [heXsLen], ⟨hPSA.1, PoolState.Extends.trans hPSK.2.1 hPSA.2.1,
          hPSA.2.2.1, ArenaState.Extends.trans hPSK.2.2.2 hPSA.2.2.2⟩,
         CaCtxState.Extends.trans hcsK hcsKA, fun h => hLNKA (hLNK h), fun j hj => ?_⟩
        (by dsimp only [MemE]; framecalc using hArr)
      by_cases hjk : j = k
      · subst hjk
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (l := eXs.set j (BitVec.ofNat 64 idx))
            (by rw [List.length_set, heXsLen]; exact hkLtN),
          Option.getD_some, List.getElem_set_self, hIdxBv]
        refine ⟨eA, hGetA, ?_⟩
        rw [hKindA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < rs.length),
          Option.getD_some]
        rfl
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (l := eXs.set k (BitVec.ofNat 64 idx))
            (by rw [List.length_set, heXsLen]; omega),
          Option.getD_some, List.getElem_set_ne (by omega)]
        obtain ⟨e0, hGet0, hDen0⟩ := hExK j (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < eXs.length),
          Option.getD_some] at hGet0
        have h0Lt : (eXs[j]'(by omega)).toNat < csK.exts.length :=
          (List.getElem?_eq_some_iff.mp hGet0).1
        obtain ⟨e1, e2, h1e, h2e, hke, _, _, _⟩ := hcsKA.2.2.2.1 _ h0Lt
        have hEq01 : e1 = e0 := Option.some.inj (h1e.symm.trans hGet0)
        exact ⟨e2, h2e, by rw [hke, hEq01]; exact hDen0⟩
    · subst h0A; fbranch _hokA hbadA
      · wp_unfold
        have hM :=
          sep_mono (P' := CaMatFullAt stA matPtr n n es) (fun _ h => CaMatFullAt.mono hPSA.2.1 h)
          (by framecalc using hmA : (CaMatFullAt stK matPtr n n es ⋆ _) mA)
        exact hFail stA arA csA _ mA ⟨hPSA.1, PoolState.Extends.trans hPSK.2.1 hPSA.2.1,
          hPSA.2.2.1, ArenaState.Extends.trans hPSK.2.2.2 hPSA.2.2.2⟩
          (CaCtxState.Extends.trans hcsK hcsKA) (fun h => hLNKA (hLNK h)) (by framecalc using hM)
      · exact absurd rfl hbadA
  · -- Ext registration done (`k = n`): call `ca_field_build_ideal_vieta`
    have hkEq : k = n := by rw [hkNat, hnNat] at hkGe; omega
    subst k
    refine wp_call_spec hVieta ?_; dsimp only [vals, Arg.val]
    refine
      ⟨L, stK, arK, csK, wF, P, eXs, rs.map Prod.snd, _, hPSK.1, hPSK.2.2.1, by omega, by omega,
      by
        omega, by simp [hrsLen, hnNat], by rw [hnNat]; exact hPlen, hPmon, fun j hj =>
                                                         ?_, fun i j hij hj => ?_,
      by framecalc using hmlK, fun rcV stV arV csV fi D mV hrcV hStepV => ?_⟩
    · rw [hnNat] at hj
      obtain ⟨eJ, hGetJ, hDenJ⟩ := hExK j hj
      refine ⟨eJ, hGetJ, ?_, ?_⟩
      · rw [hDenJ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < rs.length),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hrsLen]; exact hj),
          Option.getD_some, Option.getD_some, List.getElem_map]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hrsLen]; exact hj),
          Option.getD_some, List.getElem_map]
        exact hrsRoot _ (List.getElem_mem (by omega : j < rs.length))
    · rw [hnNat] at hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hrsLen]; omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hrsLen]; exact hj),
        Option.getD_some, Option.getD_some, List.getElem_map, List.getElem_map]
      exact hrsDist i j (by omega) (by omega) hij
    dsimp only; refine ⟨fun h1V hDPos hDenD ⟨ideal, vp, hGetFi⟩ hmV => ?_, fun h0V hmV => ?_⟩
    · subst h1V; fbranch hbadV _hokV; · exact absurd hbadV (by decide)
      have hPSV : CaPolyStep st stV ar arV :=
        ⟨hStepV.1, PoolState.Extends.trans hPSK.2.1 hStepV.2.1,
         hStepV.2.2.1, ArenaState.Extends.trans hPSK.2.2.2 hStepV.2.2.2.1⟩
      have hcsV := CaCtxState.Extends.trans hcsK hStepV.2.2.2.2.1
      have hLNV : cs.LogNonzero → csV.LogNonzero := fun h => hStepV.2.2.2.2.2.2 (hLNK h)
      have hmV1 :=
        sep_mono (P' := CaMatFullAt stV matPtr n n es) (fun _ h => CaMatFullAt.mono hStepV.2.1 h)
        (by framecalc using hmV : (CaMatFullAt stK matPtr n n es ⋆ _) mV)
      -- Load `fidx = *fslot` and `D_h = qp->den`
      obtain
        ⟨mQp, mOQ, huQ, hdQ, ⟨zcsQ, denQ, _, _, _, _, _, cQP, dH, hsQ, tailQ, _, _, _, _, _, hQpC⟩,
          hOQ⟩ :=
        sep_iff.mp (by framecalc using hmV1 : (FmpqPolyAt stV qp P ⋆ _) mV)
      have hQpFlat := sep_iff.mpr ⟨mQp, mOQ, huQ, hdQ, hQpC, hOQ⟩
      have hldDH : loadVal mV i64 (qp + 8#64) = some dH :=
        loadVal_cell64 (by framecalc using hQpFlat)
      have hDenDH : BigInt.Denotes stV dH (D : Int) := hDenD dH hldDH
      wp_unfold
      refine ⟨BitVec.ofNat 64 fi, loadVal_cell64 (by framecalc using hmV1), dH, hldDH, ?_⟩
      -- Loop 2: build `eigs_out[0..n)` = `x_k / D` in field `fi` and canonicalise
      let InvF : Nat × PoolState × ArenaState × List CaElemRef → Prop :=
        fun ⟨j, stJ, arJ, eigs⟩ =>
          j ≤ n ∧ eigs.length = j ∧ CaPolyStep st stJ ar arJ ∧ stV.Extends stJ ∧
          (∀ e ∈ eigs, CaElemWf csV e) ∧
          (∀ e ∈ eigs, ∃ z : CComplex, caDen csV.toRef e = some z ∧ evalQPolyC P z = (0, 0))
      let MemF : Nat × PoolState × ArenaState × List CaElemRef → Mem 64 → Prop :=
        fun ⟨j, stJ, arJ, eigs⟩ =>
          CaCtxFullAt L ctx stJ arJ csV ⋆ PExtra ⋆ FmpqPolyAt stV qp P ⋆
          QqbarQSepArrayAt stK qroots rs ⋆ array64 eidxs eXs ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
          CaFullArrayAt stJ eigsPtr eigs ⋆
          CaFullSlotsAt (eigsPtr + BitVec.ofNat 64 (144 * j)) (n - j) ⋆
          cell64 cntPtr wOld ⋆ CaMatFullAt stJ matPtr n n es ⋆ R
      refine wp_while_record
        (α := Nat × PoolState × ArenaState × List CaElemRef)
        (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n - s.1) InvF MemF emp
        (fun Jf hJf => by
          wp_unfold
          refine hJf (0, stV, arV, []) mV
            ⟨Nat.zero_le _, rfl, hPSV, PoolState.Extends.refl stV, (fun _ h => nomatch h),
              (fun _ h => nomatch h)⟩ ?_
          dsimp only [MemF]; simp only [CaFullArrayAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
          framecalc using hmV1)
        (fun Jf ⟨j, stJ, arJ, eigs⟩ mlF ⟨hjLe, heigsLen, hPSJ, hstVJ, hwfJ, hDenJ⟩ hmlF ihF => ?_)
      have hjNat : (BitVec.ofNat 64 j).toNat = j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Blocks.get]; wp_unfold; dsimp only [MemF] at hmlF
      fbranch hjLt hjGe
      · have hjLtN : j < n := by rw [hjNat, hnNat] at hjLt; exact hjLt
        rw [show BitVec.ofNat 64 j * 144 = BitVec.ofNat 64 (144 * j) from bv64_mul_144_eq j]
        rw [show n - j = 1 + (n - (j + 1)) by omega, caFullSlotsAt_add_eq (a := 1),
          show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hmlF
        simp only [CaFullSlotsAt] at hmlF
        let ek := eigsPtr + BitVec.ofNat 64 (144 * j)
        have hFailJ : ∀ (stF : PoolState) (arF : ArenaState) (PP : Mem 64 → Prop) (mF : Mem 64),
            CaPolyStep st stF ar arF → stJ.Extends stF →
            (CaCtxFullAt L ctx stF arF csV ⋆ PP ⋆ CaFullArrayAt stJ eigsPtr eigs ⋆
             CaFullSlot ek ⋆
               CaFullSlotsAt (eigsPtr + BitVec.ofNat 64 (144 * (j + 1))) (n - (j + 1)) ⋆
             cell64 cntPtr wOld ⋆ CaMatFullAt stJ matPtr n n es ⋆ R) mF → Q (0#64, ()) mF :=
          fun stF arF PP mF hPSF hExtJF hmF => by
            have h1 :=
              sep_mono (P' := CaFullSlotsAt eigsPtr eigs.length)
                (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
              (by framecalc using hmF : (CaFullArrayAt stJ eigsPtr eigs ⋆ _) mF)
            have h2 :=
              sep_mono (P' := CaMatFullAt stF matPtr n n es) (fun _ h => CaMatFullAt.mono hExtJF h)
              (by framecalc using h1 : (CaMatFullAt stJ matPtr n n es ⋆ _) mF)
            rw [heigsLen] at h2
            refine hFail stF arF csV PP mF hPSF hcsV hLNV ?_
            rw [show n = j + (1 + (n - (j + 1))) by omega, caFullSlotsAt_add_eq (a := j),
              caFullSlotsAt_add_eq (a := 1), show 144 * 1 = 144 by decide, bv64_mul_144_succ]
            simp only [CaFullSlotsAt]; framecalc using h2
        obtain ⟨ar0, har0, hExt0, hm0Hdr⟩ := caCtxFullAt_retire_slot hPSJ.2.2.1
          (by framecalc using hmlF : (CaCtxFullAt L ctx stJ arJ csV ⋆ CaFullSlot ek ⋆ _) mlF)
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
        refine ⟨stJ, _, hPSJ.1, by framecalc using hm0Hdr, fun mI hmI => ?_⟩
        dsimp only; wp_unfold
        -- Store `ek->field_idx = fi`, `ek->mq.num.nvars = n`, `ek->mq.den.nvars = n`
        unfold CaInitAt at hmI
        obtain ⟨hok0, hm1⟩ :=
          store_cell64 (m := mI) (BitVec.ofNat 64 fi)
            (by framecalc using hmI : (cell64 ek 0#64 ⋆ _) mI)
        let m1 := storeMem mI i64 ek (BitVec.ofNat 64 fi)
        have hm1' : (cell64 ek (BitVec.ofNat 64 fi) ⋆ _) m1 := hm1
        obtain ⟨hok1, hm2⟩ :=
          store_cell64 (m := m1) (BitVec.ofNat 64 n)
            (by framecalc using hm1' : (cell64 (ek + 96#64) 0#64 ⋆ _) m1)
        let m2 := storeMem m1 i64 (ek + 96#64) (BitVec.ofNat 64 n)
        have hm2' : (cell64 (ek + 96#64) (BitVec.ofNat 64 n) ⋆ _) m2 := hm2
        obtain ⟨hok2, hm3⟩ :=
          store_cell64 (m := m2) (BitVec.ofNat 64 n)
            (by framecalc using hm2' : (cell64 (ek + 136#64) 0#64 ⋆ _) m2)
        let m3 := storeMem m2 i64 (ek + 136#64) (BitVec.ofNat 64 n)
        have hm3' : (cell64 (ek + 136#64) (BitVec.ofNat 64 n) ⋆ _) m3 := hm3
        rw [show (96 : BitVec 64) = 96#64 from rfl, show (136 : BitVec 64) = 136#64 from rfl]
        refine ⟨hok0, hok1, hok2, ?_⟩
        have hExJ : ∃ e : CaExtEntry, csV.exts[(eXs.getD j 0#64).toNat]? = some e ∧
            e.kind.denote = (rs[j]'(by omega)).2 := by
          obtain ⟨e0, hGet0, hDen0⟩ := hExK j hjLtN
          have h0Lt : (eXs.getD j 0#64).toNat < csK.exts.length :=
            (List.getElem?_eq_some_iff.mp hGet0).1
          obtain ⟨e1, e2, h1e, h2e, hke, _, _, _⟩ := hStepV.2.2.2.2.1.2.2.2.1 _ h0Lt
          have hEq01 : e1 = e0 := Option.some.inj (h1e.symm.trans hGet0)
          refine ⟨e2, h2e, ?_⟩
          rw [hke, hEq01, hDen0, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : j < rs.length), Option.getD_some]
        refine caMatEig_build_vieta_elem (ek := ek)
          (m3 :=
            storeMem
              (storeMem (storeMem mI i64 ek (BitVec.ofNat 64 fi)) i64 (ek + 96#64)
                (BitVec.ofNat 64 n))
            i64 (ek + 136#64) (BitVec.ofNat 64 n))
          (F := PExtra ⋆ FmpqPolyAt stV qp P ⋆ QqbarQSepArrayAt stK qroots rs ⋆ array64 eidxs eXs ⋆
            cell64 fslot (BitVec.ofNat 64 fi) ⋆ CaFullArrayAt stJ eigsPtr eigs ⋆
            CaFullSlotsAt (eigsPtr + BitVec.ofNat 64 (144 * (j + 1))) (n - (j + 1)) ⋆
            cell64 cntPtr wOld ⋆ CaMatFullAt stJ matPtr n n es ⋆ R)
          Γ hMpFit hMpQCan hn hjLtN hDPos heXsLen hrsLen hGetFi hExJ
          hPSJ.1 har0 (BigInt.Denotes.mono hstVJ hDenDH)
            (by dsimp only [m3, m2, m1] at hm3'; framecalc using hm3')
          (fun stF arF mF hPSF hmF => hFailJ stF arF
            (PExtra ⋆ FmpqPolyAt stV qp P ⋆ QqbarQSepArrayAt stK qroots rs ⋆
              array64 eidxs eXs ⋆ cell64 fslot (BitVec.ofNat 64 fi)) mF
            ⟨hPSF.1, PoolState.Extends.trans hPSJ.2.1 hPSF.2.1, hPSF.2.2.1,
             ArenaState.Extends.trans hPSJ.2.2.2 (ArenaState.Extends.trans hExt0 hPSF.2.2.2)⟩
            hPSF.2.1 (by framecalc using hmF))
          (fun stF arF eOut mF hPSF hwfOut hDenOut hmF => by
            have h1 :=
              sep_mono (P' := CaFullArrayAt stF eigsPtr eigs)
                (fun _ h => CaFullArrayAt.mono hPSF.2.1 h)
              (by framecalc using hmF : (CaFullArrayAt stJ eigsPtr eigs ⋆ _) mF)
            have h2 :=
              sep_mono (P' := CaMatFullAt stF matPtr n n es)
                (fun _ h => CaMatFullAt.mono hPSF.2.1 h)
              (by framecalc using h1 : (CaMatFullAt stJ matPtr n n es ⋆ _) mF)
            refine ihF (j + 1, stF, arF, eigs ++ [eOut]) mF (by omega)
              ⟨by omega, by
                  simp [heigsLen], ⟨hPSF.1, PoolState.Extends.trans hPSJ.2.1 hPSF.2.1, hPSF.2.2.1,
                ArenaState.Extends.trans hPSJ.2.2.2 (ArenaState.Extends.trans hExt0 hPSF.2.2.2)⟩,
               PoolState.Extends.trans hstVJ hPSF.2.1, fun e he => ?_, fun e he => ?_⟩ ?_
            · rcases List.mem_append.mp he with he0 | he1
              · exact hwfJ e he0
              · simp at he1; subst he1; exact hwfOut
            · rcases List.mem_append.mp he with he0 | he1
              · exact hDenJ e he0
              · simp at he1; subst he1
                exact
                  ⟨(rs[j]'(by omega)).2, hDenOut,
                    hrsRoot _ (List.getElem_mem (by omega : j < rs.length))⟩
            · dsimp only [MemF]; rw [caFullArrayAt_append_eq, heigsLen]
              simp only [CaFullArrayAt]; framecalc using h2)
      · -- Vieta loop done (`j = n`): store `*count_out = n; return 1`!
        have hjEq : j = n := by rw [hjNat, hnNat] at hjGe; omega
        rw [hjEq, Nat.sub_self] at hmlF; rw [hjEq] at heigsLen
        simp only [CaFullSlotsAt] at hmlF
        obtain ⟨hstC, hmC⟩ := store_cell64 (m := mlF) (BitVec.ofNat 64 n)
          (by framecalc using hmlF : (cell64 cntPtr wOld ⋆ _) mlF)
        refine ⟨hstC, ?_⟩
        let mC := storeMem mlF i64 cntPtr (BitVec.ofNat 64 n)
        have hmC' : (cell64 cntPtr (BitVec.ofNat 64 n) ⋆ _) mC := hmC
        obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mC)
          (P := PExtra ⋆ FmpqPolyAt stV qp P ⋆ QqbarQSepArrayAt stK qroots rs ⋆
            array64 eidxs eXs ⋆ cell64 fslot (BitVec.ofNat 64 fi))
          hPSJ.2.2.1 (by framecalc using hmC')
        refine (hQ 1#64 stJ arF csV eigs mC (Or.inr rfl)
          ⟨hPSJ.1, hPSJ.2.1, harF, ArenaState.Extends.trans hPSJ.2.2.2 hExtF⟩ hcsV hLNV).1 rfl
          (by omega) hwfJ (fun _ e he => by rw [← hPeq]; exact hDenJ e he) ?_
        rw [heigsLen, Nat.sub_self]; simp only [CaFullSlotsAt]; framecalc using hmF
    · subst h0V; fbranch _hokV hbadV
      · wp_unfold
        have hM :=
          sep_mono (P' := CaMatFullAt stV matPtr n n es) (fun _ h => CaMatFullAt.mono hStepV.2.1 h)
          (by framecalc using hmV : (CaMatFullAt stK matPtr n n es ⋆ _) mV)
        exact hFail stV arV csV _ mV ⟨hStepV.1, PoolState.Extends.trans hPSK.2.1 hStepV.2.1,
          hStepV.2.2.1, ArenaState.Extends.trans hPSK.2.2.2 hStepV.2.2.2.1⟩
          (CaCtxState.Extends.trans hcsK hStepV.2.2.2.2.1) (fun h => hStepV.2.2.2.2.2.2 (hLNK h))
          (by framecalc using hM)
      · exact absurd rfl hbadV

/-! ## 3. `ca_mat_eigenvalues_wp` (Fn 107) -/

private theorem caMatEig_align8_mul {k n : Nat} (hk : 1 ≤ k) (h8 : k % 8 = 0) (hn : 1 ≤ n)
    (hlt : k * n < 2 ^ 64) :
    ((if (BitVec.ofNat 64 (k * n)).toNat = 0 then 8 else (BitVec.ofNat 64 (k * n)).toNat) + 7) /
      8 * 8 = k * n := by
  have hpos : 0 < k * n := Nat.mul_pos hk hn
  have hmul8 : k * n = 8 * (k / 8 * n) := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h8)]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; split <;> omega

private theorem caMatEig_repack_mat {st0 st1 : PoolState} {matPtr : BitVec 64} {n : Nat}
    {es : List CaElemRef} {F1 : PoolState → Mem 64 → Prop} {P0 CtxRet F : Mem 64 → Prop}
    {m : Mem 64} (hExt : st0.Extends st1)
    (hMono : ∀ s1 s2 m0, s1.Extends s2 → F1 s1 m0 → F1 s2 m0)
    (hRe : ∀ R m0, (P0 ⋆ F1 st1 ⋆ R) m0 → (CtxRet ⋆ R) m0)
    (hm : (P0 ⋆ F1 st0 ⋆ CaMatFullAt st0 matPtr n n es ⋆ F) m) :
    (CtxRet ⋆ CaMatFullAt st1 matPtr n n es ⋆ F) m := by
  have h1 := sep_mono (P' := F1 st1) (fun _ hx => hMono st0 st1 _ hExt hx)
    (by framecalc using hm : (F1 st0 ⋆ _) m)
  have h2 := hRe _ m (by framecalc using h1)
  have h3 := sep_mono (P' := CaMatFullAt st1 matPtr n n es) (fun _ hx => CaMatFullAt.mono hExt hx)
    (by framecalc using h2 : (CaMatFullAt st0 matPtr n n es ⋆ _) m)
  framecalc using h3

private theorem caMatEig_setQ_step_repack {stK stS : PoolState}
    {qroots eigsPtr matPtr : BitVec 64} {n k : Nat} {rsR : List (FmpzPoly × CComplex)}
    {eigs es : List CaElemRef} {eK : CaElemRef} {F : Mem 64 → Prop} {m : Mem 64}
    (hExt : stK.Extends stS) (hk : k < rsR.length) (heigsLen : eigs.length = k)
    (hm : (QqbarQSepArrayAt stK qroots (rsR.take k) ⋆
      QqbarQSepAt stS (qroots + BitVec.ofNat 64 (104 * k)) (rsR[k]'hk).1 (rsR[k]'hk).2 ⋆
      QqbarQSepArrayAt stK (qroots + BitVec.ofNat 64 (104 * (k + 1))) (rsR.drop (k + 1)) ⋆
      CaFullArrayAt stK eigsPtr eigs ⋆
      CaFullAt stS (eigsPtr + BitVec.ofNat 64 (144 * k)) eK ⋆
      CaMatFullAt stK matPtr n n es ⋆ F) m) :
    (QqbarQSepArrayAt stS qroots rsR ⋆ CaFullArrayAt stS eigsPtr (eigs ++ [eK]) ⋆
      CaMatFullAt stS matPtr n n es ⋆ F) m := by
  have h1 := sep_mono (P' := QqbarQSepArrayAt stS qroots (rsR.take k))
    (fun _ h => qqbarQSepArrayAt_mono hExt h)
    (by framecalc using hm : (QqbarQSepArrayAt stK qroots (rsR.take k) ⋆ _) m)
  have h2 := sep_mono (P' := QqbarQSepArrayAt stS
      (qroots + BitVec.ofNat 64 (104 * (k + 1))) (rsR.drop (k + 1)))
    (fun _ h => qqbarQSepArrayAt_mono hExt h)
    (by framecalc using h1 : (QqbarQSepArrayAt stK
      (qroots + BitVec.ofNat 64 (104 * (k + 1))) (rsR.drop (k + 1)) ⋆ _) m)
  have h3 := sep_mono (P' := CaFullArrayAt stS eigsPtr eigs)
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h2 : (CaFullArrayAt stK eigsPtr eigs ⋆ _) m)
  have h4 := sep_mono (P' := CaMatFullAt stS matPtr n n es)
    (fun _ h => CaMatFullAt.mono hExt h)
    (by framecalc using h3 : (CaMatFullAt stK matPtr n n es ⋆ _) m)
  rw [qqbarQSepArrayAt_split_elem hk, caFullArrayAt_append_eq, heigsLen]
  simp only [CaFullArrayAt]; framecalc using h4

private theorem caMatEig_setQ_fail_repack {stK stS : PoolState} {eigsPtr matPtr : BitVec 64}
    {n k : Nat} {eigs es : List CaElemRef} {F : Mem 64 → Prop} {m : Mem 64}
    (hExt : stK.Extends stS) (hk : k < n) (heigsLen : eigs.length = k)
    (hm : (CaFullArrayAt stK eigsPtr eigs ⋆
      CaFullSlot (eigsPtr + BitVec.ofNat 64 (144 * k)) ⋆
      CaFullSlotsAt (eigsPtr + BitVec.ofNat 64 (144 * (k + 1))) (n - (k + 1)) ⋆
      CaMatFullAt stK matPtr n n es ⋆ F) m) :
    (CaFullSlotsAt eigsPtr n ⋆ CaMatFullAt stS matPtr n n es ⋆ F) m := by
  have h1 := sep_mono (P' := CaFullSlotsAt eigsPtr eigs.length)
    (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
    (by framecalc using hm : (CaFullArrayAt stK eigsPtr eigs ⋆ _) m)
  have h2 := sep_mono (P' := CaMatFullAt stS matPtr n n es)
    (fun _ h => CaMatFullAt.mono hExt h)
    (by framecalc using h1 : (CaMatFullAt stK matPtr n n es ⋆ _) m)
  rw [heigsLen] at h2
  rw [show n = k + (1 + (n - (k + 1))) by omega, caFullSlotsAt_add_eq (a := k),
    caFullSlotsAt_add_eq (a := 1), show 144 * 1 = 144 by decide, bv64_mul_144_succ]
  simp only [CaFullSlotsAt]; framecalc using h2

private theorem caMatEig_vieta_prep {eidxs fslot : BitVec 64} {n : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hn : n < 2 ^ 16)
    (hm : (region eidxs (8 * n) ⋆ region fslot 8 ⋆ F) m) :
    ∃ (wsE : List (BitVec 64)) (wF : BitVec 64),
      wsE.length = n ∧ (array64 eidxs wsE ⋆ cell64 fslot wF ⋆ F) m := by
  obtain ⟨mE, mO1, hu1, hd1, hE, hO1⟩ :=
    sep_iff.mp (by framecalc using hm : (region eidxs (8 * n) ⋆ _) m)
  obtain ⟨wsE, hwsELen, hArrE⟩ := region_to_array64_eig n hn hE
  have hT1 := sep_iff.mpr ⟨mE, mO1, hu1, hd1, hArrE, hO1⟩
  obtain ⟨mF, mO2, hu2, hd2, hF, hO2⟩ :=
    sep_iff.mp (by framecalc using hT1 : (region fslot 8 ⋆ _) m)
  obtain ⟨wF, hwF⟩ := region8_to_cell64 hF
  have hT2 := sep_iff.mpr ⟨mF, mO2, hu2, hd2, hwF, hO2⟩
  exact ⟨wsE, wF, hwsELen, by framecalc using hT2⟩

theorem ca_mat_eigenvalues_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hQInit : Γ.Has "qqbar_init" qqbarInitHdrSpec)
    (hQChar : Γ.Has "fmpq_mat_charpoly" fmpqMatCharpolyCtxSpec)
    (hQReal : Γ.Has "qqbar_roots_fmpq_poly_real_cert" qqbarRootsRealCertCtxSpec)
    (hQRoots : Γ.Has "qqbar_roots_fmpq_poly" qqbarRootsFmpqPolyCtxSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hExtAdd : Γ.Has "ca_ctx_ext_find_or_add_qqbar" caCtxExtFindOrAddQqbarFullSpec)
    (hVieta : Γ.Has "ca_field_build_ideal_vieta" caFieldBuildIdealVietaFullSpec)
    (hSetQ : Γ.Has "ca_set_qqbar" caSetQqbarFullSpec)
    (hIsFmpq : Γ.Has "ca_mat_is_fmpq" caMatIsFmpqFullSpec)
    (hToQ : Γ.Has "ca_mat_to_fmpq_mat" caMatToFmpqMatFullSpec)
    (hMpFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hMpQCan : Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonSpec) :
    ∀ xs m Q X, caMatEigenvaluesFullSpec xs m Q X → Func.wp Γ ca_mat_eigenvalues.body xs m Q X := by
  rintro ⟨ctx, eigsPtr, cntPtr, matPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, n, es, wOld, R, hst, har, hwfEs, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨ePtr, hlen, hn, _, hmRaw⟩ := caMatFullAt_to_raw
    (by framecalc using hm : (CaMatFullAt st matPtr n n es ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆ R)) m)
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (PP : Mem 64 → Prop)
      (m' : Mem 64), CaPolyStep st st' ar ar' → cs.Extends cs' → (cs.LogNonzero → cs'.LogNonzero) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ PP ⋆ CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆
       CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' PP m' hPS' hcs' hLN' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := PP) hPS'.2.2.1 (by framecalc using hm')
      exact (hQ 0#64 st' arF cs' [] m' (Or.inl rfl)
        ⟨hPS'.1, hPS'.2.1, harF, ArenaState.Extends.trans hPS'.2.2.2 hExtF⟩ hcs' hLN').2 rfl
        (by framecalc using hmF)
  dsimp only [Func.wp, ca_mat_eigenvalues, ca_mat_eigenvalues_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 n, caMatRaw_load_r _ _ _ _ _ _ hmRaw,
    BitVec.ofNat 64 n, caMatRaw_load_c _ _ _ _ _ _ hmRaw, ?_⟩
  fbranch hbad _hok; · exact absurd rfl hbad
  refine ⟨BitVec.ofNat 64 n, caMatRaw_load_r _ _ _ _ _ _ hmRaw, ?_⟩
  fbranch hn0 hnNz
  · have hnEq0 : n = 0 := by have := congrArg BitVec.toNat hn0; rwa [hnNat] at this
    subst n
    have hMat0 := caMatRaw_to_full (m := m) hlen hn hn hmRaw
    obtain ⟨hstC, hmC⟩ :=
      store_cell64 (m := m) 0#64 (by framecalc using hMat0 : (cell64 cntPtr wOld ⋆ _) m)
    refine ⟨hstC, ?_⟩
    let mC := storeMem m i64 cntPtr 0#64
    have hmC' : (cell64 cntPtr 0#64 ⋆ _) mC := hmC
    refine
      (hQ 1#64 st ar cs [] mC (Or.inr rfl)
        ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩
      (CaCtxState.Extends.refl cs) id).1 rfl (Nat.le_refl 0) (fun _ h => nomatch h)
        (fun _ _ h => nomatch h) ?_
    simp only
      [CaFullArrayAt, List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, CaFullSlotsAt]
        at hmC' ⊢
    framecalc using hmC'
  · have hnPos : 1 ≤ n := Nat.pos_of_ne_zero (fun h => hnNz (by rw [h]; rfl))
    have hMatM : (CaMatFullAt st matPtr n n es ⋆
        (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆ R)) m :=
      caMatRaw_to_full (m := m) hlen hn hn hmRaw
    refine wp_call_spec hIsFmpq ?_; dsimp only [vals, Arg.val]
    refine ⟨st, n, n, es,
      CaCtxFullAt L ctx st ar cs ⋆ CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆ R, hst,
      fun e he => by
        have h := caTail_elemWf_to_isFmpq_bound hcsWf e (hwfEs e he); cases e <;> exact h,
      hMatM, ?_⟩
    dsimp only; wp_unfold; fbranch hFmpq0 hFmpqNz
    · exact (hQ 0#64 st ar cs [] m (Or.inl rfl)
        ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩
        (CaCtxState.Extends.refl cs) id).2 rfl hm
    · have hAllRat : caListAllRat es = true := by
        cases h : caListAllRat es <;> simp_all
      have hal104 := caMatEig_align8_mul (k := 104) (by decide) (by decide) hnPos (by omega)
      have hal32 := caMatEig_align8_mul (k := 32) (by decide) (by decide) hnPos (by omega)
      have hal8 := caMatEig_align8_mul (k := 8) (by decide) (by decide) hnPos (by omega)
      refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
        L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
      refine wp_ca_arena_alloc_opt (al := 24) hAlloc har rfl 24#64 rfl (by decide)
        (by framecalc using hm) (fun qm ar1 m1 har1 hExt1 hm1 => ?_)
      refine wp_ca_arena_alloc_opt (al := 32) hAlloc har1 rfl 32#64 rfl (by decide)
        (by framecalc using hm1) (fun qp ar2 m2 har2 hExt2 hm2 => ?_)
      wp_unfold
      rw [show BitVec.ofNat 64 n * 104 = BitVec.ofNat 64 (104 * n) from bv64_mul_104_eq n]
      refine wp_ca_arena_alloc_opt (al := 104 * n) hAlloc har2 rfl
        (BitVec.ofNat 64 (104 * n)) rfl hal104 (by framecalc using hm2)
          (fun qroots ar3 m3 har3 hExt3 hm3 => ?_)
      wp_unfold; rw [show BitVec.ofNat 64 n * 32 = BitVec.ofNat 64 (32 * n) from bv64_mul_32_eq n]
      refine wp_ca_arena_alloc_opt (al := 32 * n) hAlloc har3 rfl
        (BitVec.ofNat 64 (32 * n)) rfl hal32 (by framecalc using hm3)
          (fun ivals ar4 m4 har4 hExt4 hm4 => ?_)
      wp_unfold; rw [show BitVec.ofNat 64 n * 8 = BitVec.ofNat 64 (8 * n) from bv64_mul_8_eq n]
      refine wp_ca_arena_alloc_opt (al := 8 * n) hAlloc har4 rfl (BitVec.ofNat 64 (8 * n)) rfl hal8
        (by framecalc using hm4) (fun eidxs ar5 m5 har5 hExt5 hm5 => ?_)
      refine wp_ca_arena_alloc_opt (al := 8) hAlloc har5 rfl 8#64 rfl (by decide)
        (by framecalc using hm5) (fun fslot ar6 m6 har6 hExt6 hm6 => ?_)
      have hExt06 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2
        (ArenaState.Extends.trans hExt3
          (ArenaState.Extends.trans hExt4 (ArenaState.Extends.trans hExt5 hExt6))))
      have hFailA : Q (0#64, ()) m6 :=
        hFail st ar6 cs _ m6 ⟨hst, PoolState.Extends.refl st, har6, hExt06⟩
          (CaCtxState.Extends.refl cs) id (by framecalc using hm6)
      fbranch hqm0 hqmNz; · exact hFailA
      fbranch hqp0 hqpNz; · exact hFailA
      fbranch hqr0 hqrNz; · exact hFailA
      fbranch hiv0 hivNz; · exact hFailA
      fbranch hei0 heiNz; · exact hFailA
      fbranch hfs0 hfsNz; · exact hFailA
      simp only
        [show qm ≠ 0#64 from hqmNz, show qp ≠ 0#64 from hqpNz, show qroots ≠ 0#64 from hqrNz,
        show ivals ≠ 0#64 from hivNz, show eidxs ≠ 0#64 from heiNz, show fslot ≠ 0#64 from hfsNz,
          ↓reduceIte] at hm6
      obtain ⟨hok0, hok1, hok2, hok3, hm7⟩ :=
        store_region32_fmpqPolyEmpty_eig (by framecalc using hm6 : (region qp 32 ⋆ _) m6)
      rw [show (0 : BitVec 64) = 0#64 from rfl, show (8 : BitVec 64) = 8#64 from rfl,
        show (3 : BitVec 64) = 3#64 from rfl, show (16 : BitVec 64) = 16#64 from rfl,
          show (24 : BitVec 64) = 24#64 from rfl]
      refine ⟨hok0, hok1, hok2, hok3, ?_⟩
      let m7 :=
        storeMem
          (storeMem (storeMem (storeMem m6 i64 qp 0#64) i64 (qp + 8#64) 3#64) i64 (qp + 16#64) 0#64)
            i64 (qp + 24#64) 0#64
      have hm7' : (FmpqPolyEmptySlot qp ⋆ _) m7 := hm7
      -- Loop `ki = 0 .. n`: `qqbar_init(&qroots[ki])`
      let InvQ : Nat → Prop := fun ki => ki ≤ n
      let MemQ : Nat → Mem 64 → Prop := fun ki =>
        CaCtxFullAt L ctx st ar6 cs ⋆ FmpqPolyEmptySlot qp ⋆ region qm 24 ⋆
        QqbarEmptySlotsAt qroots ki ⋆
          region (qroots + BitVec.ofNat 64 (104 * ki)) (104 * (n - ki)) ⋆
        region ivals (32 * n) ⋆ region eidxs (8 * n) ⋆ region fslot 8 ⋆
        CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆ CaMatFullAt st matPtr n n es ⋆ R
      refine wp_while_record (α := Nat) (proj := fun ki => (BitVec.ofNat 64 ki, ()))
        (μ := fun ki => n - ki) InvQ MemQ emp
        (fun Jq hJq => by
          wp_unfold; refine hJq 0 m7 (Nat.zero_le _) ?_
          dsimp only [MemQ]; simp only
                               [QqbarEmptySlotsAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
          framecalc using hm7')
        (fun Jq ki mlQ hkiLe hmlQ ihQ => ?_)
      have hkiNat : (BitVec.ofNat 64 ki).toNat = ki := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Blocks.get]; wp_unfold; dsimp only [MemQ] at hmlQ
      fbranch hkiLt hkiGe
      · have hkiLtN : ki < n := by rw [hkiNat, hnNat] at hkiLt; exact hkiLt
        rw [show BitVec.ofNat 64 ki * 104 = BitVec.ofNat 64 (104 * ki) from bv64_mul_104_eq ki]
        rw [show 104 * (n - ki) = 104 + 104 * (n - (ki + 1)) by omega,
          region_split (by omega), bv64_mul_104_succ] at hmlQ
        have hHdr := sep_mono (P' := QqbarHdrSlot (qroots + BitVec.ofNat 64 (104 * ki)))
          (fun _ h => region104_to_qqbarHdrSlot h)
            (by framecalc using hmlQ : (region (qroots + BitVec.ofNat 64 (104 * ki)) 104 ⋆ _) mlQ)
        refine wp_call_spec hQInit ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hHdr, fun mQ hmQ => ?_⟩
        dsimp only; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
        refine ihQ (ki + 1) mQ (by omega) (by omega) ?_
        dsimp only [MemQ]; rw [qqbarEmptySlotsAt_add_one]; framecalc using hmQ
      · have hkiEq : ki = n := by rw [hkiNat, hnNat] at hkiGe; omega
        subst ki; simp only [Nat.sub_self, Nat.mul_zero, region_zero] at hmlQ
        -- `ca_mat_to_fmpq_mat(ctx, qm, mat)`
        refine wp_call_spec hToQ ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, ar6, cs, n, n, es, _, hst, har6, hAllRat, by framecalc using hmlQ,
          fun rcQ ar7 m8 hrcQ har7 hExt7 => ?_⟩
        dsimp only; refine ⟨fun h1Q hm8 => ?_, fun h0Q hm8 => ?_⟩
        · subst h1Q; fbranch hbadQ _hokQ; · exact absurd hbadQ (by decide)
          -- `fmpq_mat_charpoly(ctx->poly, qp, qm)`
          wp_unfold
          refine ⟨L.polyPtr, caCtxFullAt_load_poly (m := m8) (by framecalc using hm8), ?_⟩
          obtain ⟨Fp, hSpP, hMonoP, hReP⟩ :=
            caCtxFullAt_split_poly (by framecalc using hm8 : (CaCtxFullAt L ctx st ar7 cs ⋆ _) m8)
          refine wp_call_spec hQChar ?_; dsimp only [vals, Arg.val]
          refine ⟨L.poolPtr, L.arenaPtr, st, ar7, caMatAsFmpq n n es, _, hst, har7,
            by simp [FmpqMat.Wf, caMatAsFmpq, hlen], rfl, by framecalc using hSpP,
            fun rcC stC arC P m9 hrcC hPSC => ?_⟩
          dsimp only
          have hPS0C : CaPolyStep st stC ar arC :=
            ⟨hPSC.1, hPSC.2.1, hPSC.2.2.1,
              ArenaState.Extends.trans hExt06 (ArenaState.Extends.trans hExt7 hPSC.2.2.2)⟩
          refine ⟨fun h1C hPeq hPmon hPlen hm9 => ?_, fun h0C hm9 => ?_⟩
          · subst h1C; fbranch hbadC _hokC; · exact absurd hbadC (by decide)
            have hm9' := caMatEig_repack_mat (m := m9) hPSC.2.1 hMonoP (hReP stC arC)
              (by framecalc using hm9)
            have hPlenN : P.length = n + 1 := hPlen
            have hm9Iv := sep_mono (P' := QqbarIsoIntervalSlotsAt ivals n)
              (fun _ h => region_to_qqbarIsoIntervalSlotsAt n hn h)
                (by framecalc using hm9' : (region ivals (32 * n) ⋆ _) m9)
            wp_unfold; refine ⟨L.qctxPtr, caCtxFullAt_load_qctx (by framecalc using hm9Iv), ?_⟩
            obtain ⟨Fq, hSpQ, hMonoQ, hReQ⟩ :=
              caCtxFullAt_split_qctx
                (by framecalc using hm9Iv : (CaCtxFullAt L ctx stC arC cs ⋆ _) m9)
            -- `qqbar_roots_fmpq_poly_real_cert(ctx->qctx, qroots, ivals, qp)`
            refine wp_call_spec hQReal ?_; dsimp only [vals, Arg.val]
            refine
              ⟨L.polyPtr, L.arbPtr, L.poolPtr, L.arenaPtr, L.scrPtr, L.scrCap, stC, arC, P, n, _,
              hPSC.1, hPSC.2.2.1, hPlenN, hnPos, by omega, hqrNz, hivNz, by framecalc using hSpQ,
              fun cnt1 st1 ar1 rs1 ivs1 m10 hPS1 hRes1 => ?_⟩
            dsimp only
            have hPS01 : CaPolyStep st st1 ar ar1 :=
              ⟨hPS1.1, PoolState.Extends.trans hPS0C.2.1 hPS1.2.1, hPS1.2.2.1,
                ArenaState.Extends.trans hPS0C.2.2.2 hPS1.2.2.2⟩
            have hPack10 : ∀ (PQ : Mem 64 → Prop),
                (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
                  st1 ar1 ⋆ PQ ⋆ FmpqPolyAt st1 qp P ⋆ Fq stC ⋆
                  (FmpqMatAt stC qm (caMatAsFmpq n n es) ⋆ region eidxs (8 * n) ⋆ region fslot 8 ⋆
                   CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆ CaMatFullAt stC matPtr n n es ⋆
                   R)) m10 →
                (CaCtxFullAt L ctx st1 ar1 cs ⋆ PQ ⋆ FmpqPolyAt st1 qp P ⋆
                 FmpqMatAt stC qm (caMatAsFmpq n n es) ⋆ region eidxs (8 * n) ⋆ region fslot 8 ⋆
                 CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆ CaMatFullAt st1 matPtr n n es ⋆
                 R) m10 := fun PQ h => by
              have h3 := caMatEig_repack_mat (m := m10) hPS1.2.1 hMonoQ (hReQ st1 ar1)
                (by framecalc using h)
              framecalc using h3
            -- Join after `if (rcnt != n) rcnt = qqbar_roots_fmpq_poly(...)`
            refine wp_join_state1
              (α :=
                BitVec 64 × PoolState × ArenaState × List (FmpzPoly × CComplex) × (Mem 64 → Prop))
              (proj := fun s => s.1)
              (fun ⟨rcnt, stR, arR, rsR, PEx⟩ mR =>
                CaPolyStep st stR ar arR ∧
                ((rcnt = 0xFFFFFFFFFFFFFFFF#64 ∧
                  (CaCtxFullAt L ctx stR arR cs ⋆ PEx ⋆ CaFullSlotsAt eigsPtr n ⋆
                    cell64 cntPtr wOld ⋆
                   CaMatFullAt stR matPtr n n es ⋆ R) mR) ∨
                 (rcnt.toNat ≤ n ∧ rsR.length = rcnt.toNat ∧
                  (∀ rz ∈ rsR, evalQPolyC P rz.2 = (0, 0)) ∧
                  (∀ (i j : Nat) (hi : i < rsR.length) (hj : j < rsR.length),
                    i < j → (rsR[i]'hi).2 ≠ (rsR[j]'hj).2) ∧
                  (CaCtxFullAt L ctx stR arR cs ⋆ PEx ⋆ FmpqPolyAt stR qp P ⋆
                    QqbarQSepArrayAt stR qroots rsR ⋆
                   QqbarAnySlotsAt (qroots + BitVec.ofNat 64 (104 * rcnt.toNat)) (n - rcnt.toNat) ⋆
                   region eidxs (8 * n) ⋆ region fslot 8 ⋆
                   CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆ CaMatFullAt stR matPtr n n es ⋆
                     R) mR)))
              (fun _ ⟨rcnt, stR, arR, rsR, PEx⟩ mR ⟨hPSR, hDisjR⟩ => ?_)
              (fun Jrcnt hJrcnt => ?_)
            · -- After `rcnt` ready: check `QQBAR_ERR_COUNT`, then Vieta vs `ca_set_qqbar` fallback!
              simp only [Blocks.get]; wp_unfold; fbranch hErr hNotErr
              · rcases hDisjR with ⟨_, hmErr⟩ | ⟨hLe, _, _, _, _⟩
                · exact hFail stR arR cs PEx mR hPSR (CaCtxState.Extends.refl cs) id hmErr
                · rw [hErr] at hLe
                  have hmax : (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
                  rw [hmax] at hLe; omega
              · rcases hDisjR with ⟨hBad, _⟩ | ⟨hLe, hrsLen, hrsRoot, hrsDist, hmR⟩
                · exact absurd hBad hNotErr
                -- Fallback join `Jfb`: `while (k < rcnt) ca_set_qqbar`
                refine wp_join0 (fun m' => m' = mR) (fun _ m' hm' => by
                  subst m'; simp only [Blocks.get]
                  let InvS : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
                    fun ⟨k, stK, arK, csK, eigs⟩ =>
                      k ≤ rcnt.toNat ∧ eigs.length = k ∧ CaPolyStep st stK ar arK ∧ cs.Extends csK ∧
                      (cs.LogNonzero → csK.LogNonzero) ∧ (∀ e ∈ eigs, CaElemWf csK e) ∧
                      (∀ e ∈ eigs, ∃ z : CComplex,
                        caDen csK.toRef e = some z ∧ evalQPolyC P z = (0, 0))
                  let MemS : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 →
                    Prop :=
                    fun ⟨k, stK, arK, csK, eigs⟩ =>
                      CaCtxFullAt L ctx stK arK csK ⋆ PEx ⋆ FmpqPolyAt stR qp P ⋆
                      QqbarQSepArrayAt stK qroots rsR ⋆
                      QqbarAnySlotsAt (qroots + BitVec.ofNat 64 (104 * rcnt.toNat))
                        (n - rcnt.toNat) ⋆
                      region eidxs (8 * n) ⋆ region fslot 8 ⋆
                      CaFullArrayAt stK eigsPtr eigs ⋆
                      CaFullSlotsAt (eigsPtr + BitVec.ofNat 64 (144 * k)) (n - k) ⋆
                      cell64 cntPtr wOld ⋆ CaMatFullAt stK matPtr n n es ⋆ R
                  refine wp_while_record
                    (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
                    (proj := fun s => (BitVec.ofNat 64 s.1, ()))
                      (μ := fun s => rcnt.toNat - s.1) InvS MemS emp
                    (fun Js hJs => by
                      wp_unfold
                      refine hJs (0, stR, arR, cs, []) mR
                        ⟨Nat.zero_le _, rfl, hPSR, CaCtxState.Extends.refl cs, id,
                         (fun _ h => nomatch h), (fun _ h => nomatch h)⟩ ?_
                      dsimp only [MemS]; simp only
                                           [CaFullArrayAt, Nat.mul_zero, Nat.sub_zero,
                                             BitVec.add_zero]
                      framecalc using hmR)
                    (fun Js ⟨k, stK, arK, csK, eigs⟩ mlS
                      ⟨hkLe, heigsLen, hPSK, hcsK, hLNK, hwfS, hDenS⟩ hmlS ihS => ?_)
                  have hkNat : (BitVec.ofNat 64 k).toNat = k :=
                    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hcsKWf : csK.Wf L :=
                    (caCtxFullAt_unpack
                      (by dsimp only [MemS] at hmlS; framecalc using hmlS :
                        (CaCtxFullAt L ctx stK arK csK ⋆ _) mlS)).1
                  simp only [Blocks.get]; wp_unfold; dsimp only [MemS] at hmlS
                  fbranch hkLt hkGe
                  · have hkLtR : k < rcnt.toNat := by rw [hkNat] at hkLt; exact hkLt
                    rw [show BitVec.ofNat 64 k * 144 =
                      BitVec.ofNat 64 (144 * k) from bv64_mul_144_eq k,
                      show BitVec.ofNat 64 k * 104 =
                        BitVec.ofNat 64 (104 * k) from bv64_mul_104_eq k]
                    rw [show n - k = 1 + (n - (k + 1)) by omega, caFullSlotsAt_add_eq (a := 1),
                      show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hmlS
                    simp only [CaFullSlotsAt] at hmlS
                    rw [qqbarQSepArrayAt_split_elem (by omega : k < rsR.length)] at hmlS
                    refine wp_call_spec hSetQ ?_; dsimp only [vals, Arg.val]
                    refine
                      ⟨L, stK, arK, csK, (rsR[k]'(by omega)).1, (rsR[k]'(by omega)).2, _, hPSK.1,
                        hPSK.2.2.1,
                      by
                        framecalc using hmlS, fun rcS stS arS csS eK mS hrcS hPSS hcsKS hLNKS _ =>
                          ?_⟩
                    dsimp only; refine ⟨fun h1S hwfK _ hDenK hmS => ?_, fun h0S hmS => ?_⟩
                    · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
                      wp_unfold; rw [bv64_ofNat_add_one (by omega)]
                      have h4 := caMatEig_setQ_step_repack (m := mS) hPSS.2.1
                        (by omega : k < rsR.length) heigsLen (by framecalc using hmS)
                      refine ihS (k + 1, stS, arS, csS, eigs ++ [eK]) mS (by omega)
                        ⟨by omega, by simp [heigsLen],
                          ⟨hPSS.1, PoolState.Extends.trans hPSK.2.1 hPSS.2.1, hPSS.2.2.1,
                           ArenaState.Extends.trans hPSK.2.2.2 hPSS.2.2.2⟩,
                         CaCtxState.Extends.trans hcsK hcsKS, fun h => hLNKS (hLNK h), fun e he =>
                           ?_, fun e he => ?_⟩ (by dsimp only [MemS]; framecalc using h4)
                      · rcases List.mem_append.mp he with he0 | he1
                        · exact caElemWf_mono_ctx hcsKS (hwfS e he0)
                        · simp at he1; subst he1; exact hwfK
                      · rcases List.mem_append.mp he with he0 | he1
                        · obtain ⟨z0, hz0, hrz0⟩ := hDenS e he0
                          exact ⟨z0, caDen_mono_ctx hcsKWf hcsKS hz0, hrz0⟩
                        · simp at he1; subst he1
                          exact ⟨(rsR[k]'(by omega)).2, hDenK,
                            hrsRoot _ (List.getElem_mem (by omega : k < rsR.length))⟩
                    · subst h0S; fbranch _hokS hbadS
                      · wp_unfold
                        have h2 := caMatEig_setQ_fail_repack (m := mS) hPSS.2.1 (by omega : k < n)
                          heigsLen (by framecalc using hmS)
                        exact hFail stS arS csS _ mS
                          ⟨hPSS.1, PoolState.Extends.trans hPSK.2.1 hPSS.2.1, hPSS.2.2.1,
                           ArenaState.Extends.trans hPSK.2.2.2 hPSS.2.2.2⟩
                          (CaCtxState.Extends.trans hcsK hcsKS) (fun h => hLNKS (hLNK h))
                          (by framecalc using h2)
                      · exact absurd rfl hbadS
                  · have hkEq : k = rcnt.toNat := by rw [hkNat] at hkGe; omega
                    rw [hkEq] at heigsLen hmlS
                    obtain ⟨hstC, hmC⟩ :=
                      store_cell64 (m := mlS) rcnt
                        (by framecalc using hmlS : (cell64 cntPtr wOld ⋆ _) mlS)
                    refine ⟨hstC, ?_⟩
                    let mC := storeMem mlS i64 cntPtr rcnt
                    have hmC' : (cell64 cntPtr rcnt ⋆ _) mC := hmC
                    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mC)
                      (P := PEx ⋆ FmpqPolyAt stR qp P ⋆ QqbarQSepArrayAt stK qroots rsR ⋆
                        QqbarAnySlotsAt (qroots + BitVec.ofNat 64 (104 * rcnt.toNat))
                          (n - rcnt.toNat) ⋆
                        region eidxs (8 * n) ⋆ region fslot 8)
                      hPSK.2.2.1 (by framecalc using hmC')
                    have hrcntBv : BitVec.ofNat 64 eigs.length = rcnt := by
                      rw [heigsLen]; exact BitVec.eq_of_toNat_eq
                                       (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt rcnt.isLt])
                    refine (hQ 1#64 stK arF csK eigs mC (Or.inr rfl)
                      ⟨hPSK.1, hPSK.2.1, harF, ArenaState.Extends.trans hPSK.2.2.2 hExtF⟩ hcsK
                        hLNK).1 rfl
                      (by omega) hwfS (fun _ e he => by rw [← hPeq]; exact hDenS e he) ?_
                    rw [hrcntBv, heigsLen]; framecalc using hmF)
                  (fun Jfb hJfb => ?_)
                wp_unfold; fbranch hEqN hNeN
                · fbranch hGe2 hLt2
                  · refine ⟨cs.vietaLim, caCtxFullAt_load_vietaLim (by framecalc using hmR), ?_⟩
                    fbranch hLeLim hGtLim
                    · have hrcEq : rcnt.toNat = n := by rw [hEqN, hnNat]
                      have hnGe2 : 2 ≤ n := by rw [hnNat] at hGe2; simpa using hGe2
                      rw [hrcEq, Nat.sub_self] at hmR; simp only [QqbarAnySlotsAt] at hmR
                      obtain ⟨wsE, wF, hwsELen, hT2⟩ := caMatEig_vieta_prep (m := mR) hn
                        (by framecalc using hmR)
                      exact caMatEig_vieta_fill Γ hInit hExtAdd hVieta hMpFit hMpQCan hn hnGe2 hPeq
                        hPmon hPlenN (by omega) hwsELen hrsRoot hrsDist hPSR
                        (by framecalc using hT2) hFail hQ
                    · exact hJfb mR rfl
                  · exact hJfb mR rfl
                · exact hJfb mR rfl
            · -- Body of `if (rcnt != n) rcnt = qqbar_roots_fmpq_poly(...)`
              wp_unfold; fbranch hNe1 hEq1
              · -- Fallback: `qqbar_roots_fmpq_poly(ctx->qctx, qroots, qp)`
                obtain ⟨PIv, hmSlot10⟩ : ∃ PIv : Mem 64 → Prop,
                    (CaCtxFullAt L ctx st1 ar1 cs ⋆ QqbarAnySlotsAt qroots n ⋆ FmpqPolyAt st1 qp P ⋆
                     PIv ⋆ FmpqMatAt stC qm (caMatAsFmpq n n es) ⋆ region eidxs (8 * n) ⋆
                     region fslot 8 ⋆ CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆
                     CaMatFullAt st1 matPtr n n es ⋆ R) m10 := by
                  rcases hRes1 with ⟨_, hmErr⟩ | ⟨hLe1, hrsLen1, _, _, _, hmOk1⟩
                  · exact ⟨QqbarIsoIntervalSlotsAt ivals n,
                      by have h := hPack10 _ (by framecalc using hmErr); framecalc using h⟩
                  · have hm10' := hPack10 _ (by framecalc using hmOk1)
                    have hSl1 := sep_mono (P' := QqbarAnySlotsAt qroots rs1.length)
                      (fun _ h => qqbarQSepArrayAt_to_anySlots h)
                      (by framecalc using hm10' : (QqbarQSepArrayAt st1 qroots rs1 ⋆ _) m10)
                    rw [hrsLen1] at hSl1
                    refine ⟨QqbarIsoIntervalArrayAt st1 ivals ivs1 ⋆
                      QqbarIsoIntervalSlotsAt (ivals + BitVec.ofNat 64 (32 * cnt1.toNat))
                        (n - cnt1.toNat), ?_⟩
                    rw [show n = cnt1.toNat + (n - cnt1.toNat) by omega, qqbarAnySlotsAt_add_eq]
                    framecalc using hSl1
                refine ⟨L.qctxPtr, caCtxFullAt_load_qctx (by framecalc using hmSlot10), ?_⟩
                obtain ⟨Fq2, hSpQ2, hMonoQ2, hReQ2⟩ := caCtxFullAt_split_qctx
                  (by framecalc using hmSlot10 : (CaCtxFullAt L ctx st1 ar1 cs ⋆ _) m10)
                refine wp_call_spec hQRoots ?_; dsimp only [vals, Arg.val]
                refine ⟨L.polyPtr, L.arbPtr, L.poolPtr, L.arenaPtr, L.scrPtr, L.scrCap,
                  st1, ar1, P, n, _, hPS1.1, hPS1.2.2.1, hPlenN, hnPos, by omega, hqrNz,
                  by framecalc using hSpQ2,
                  fun cnt2 st2 ar2 rs2 m11 hPS2 hRes2 => ?_⟩
                dsimp only; wp_unfold
                have hPS02 : CaPolyStep st st2 ar ar2 :=
                  ⟨hPS2.1, PoolState.Extends.trans hPS01.2.1 hPS2.2.1, hPS2.2.2.1,
                    ArenaState.Extends.trans hPS01.2.2.2 hPS2.2.2.2⟩
                rcases hRes2 with ⟨hErr2, hmE2⟩ | ⟨hLe2, hrsLen2, hrsR2, hrsD2, hmOk2⟩
                · have h3 := caMatEig_repack_mat (m := m11) hPS2.2.1 hMonoQ2 (hReQ2 st2 ar2)
                    (by framecalc using hmE2)
                  exact hJrcnt (cnt2, st2, ar2, rs2,
                    QqbarAnySlotsAt qroots n ⋆ FmpqPolyAt st2 qp P ⋆
                    PIv ⋆ FmpqMatAt stC qm (caMatAsFmpq n n es) ⋆ region eidxs (8 * n) ⋆
                    region fslot 8) m11 ⟨hPS02, Or.inl ⟨hErr2, by framecalc using h3⟩⟩
                · have h3 := caMatEig_repack_mat (m := m11) hPS2.2.1 hMonoQ2 (hReQ2 st2 ar2)
                    (by framecalc using hmOk2)
                  exact hJrcnt (cnt2, st2, ar2, rs2, PIv ⋆ FmpqMatAt stC qm (caMatAsFmpq n n es))
                    m11 ⟨hPS02, Or.inr ⟨hLe2, hrsLen2, hrsR2, hrsD2, by framecalc using h3⟩⟩
              · -- `cnt1 == n`: all `n` real roots isolated!
                rcases hRes1 with ⟨hErr1, _⟩ | ⟨hLe1, hrsLen1, _, hrsR1, hrsD1, hmOk1⟩
                · rw [hErr1] at hEq1
                  have := congrArg BitVec.toNat hEq1
                  rw [hnNat, show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 from by
                      decide] at this
                  omega
                · have hm10' := hPack10 _ (by framecalc using hmOk1)
                  refine hJrcnt (cnt1, st1, ar1, rs1, QqbarIsoIntervalArrayAt st1 ivals ivs1 ⋆
                    QqbarIsoIntervalSlotsAt (ivals + BitVec.ofNat 64 (32 * cnt1.toNat))
                      (n - cnt1.toNat) ⋆
                    FmpqMatAt stC qm (caMatAsFmpq n n es)) m10
                    ⟨hPS01, Or.inr ⟨hLe1, hrsLen1, fun rz hrz => (hrsR1 rz hrz).1,
                     fun i j hi hj hij hEq => hrsD1 i j hi hj hij (congrArg Prod.fst hEq),
                     by framecalc using hm10'⟩⟩
          · subst h0C; fbranch _hokC hbadC
            · wp_unfold
              have hm9' := caMatEig_repack_mat (m := m9) hPSC.2.1 hMonoP (hReP stC arC)
                (by framecalc using hm9)
              exact hFail stC arC cs _ m9 hPS0C (CaCtxState.Extends.refl cs) id
                (by framecalc using hm9')
            · exact absurd rfl hbadC
        · subst h0Q; fbranch _hokQ hbadQ
          · wp_unfold
            exact hFail st ar7 cs _ m8
              ⟨hst, PoolState.Extends.refl st, har7, ArenaState.Extends.trans hExt06 hExt7⟩
              (CaCtxState.Extends.refl cs) id (by framecalc using hm8)
          · exact absurd rfl hbadQ

#assert_std3 ca_mat_eigenvalues_wp

end

end LeanQbe.T.Examples.Flint.Proofs
