/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# `NumOpt.Proofs.CheckerHelpers`: Shared Pure & Framing Lemmas for Checker Leaves

Shared zero-duplication lemmas imported by all parallel `Proofs/Checker/*` leaves:
1. Alignment & sizing arithmetic (`bwenAlign8_bv_eq`, `bwenProbBytesSize_lt_2_60`).
2. Exact bidirectional `BWN1` wire-buffer slab split (`bwn1_probBuf_split`), carving `ProbMem`
   (including `array (t := i32)` `group_ptr` / `group_kind` via `array64_eq_array_i32_unpack`)
   directly from `bytes bufPtr (bytes64 pws)` and rejoining it losslessly.
3. Exact `decodeProbWords` reconstruction (`decodeProbWords_of_parsed_validated`) and
   `UnifiedCertWitness` congruence (`unifiedCertWitness_congr`).
4. `bwen_check_bytes` work-buffer split (`work_check_split`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Private Direct `Nat`/`Rat`/Separation Micro-Helpers -/

private theorem nat_sub_mod_eq_div_mul (x m : Nat) : x - x % m = (x / m) * m := by
  have h := Nat.div_add_mod x m
  rw [Nat.mul_comm] at h
  exact Nat.sub_eq_of_eq_add h.symm

private theorem nat_le_bwenAlign8 (x : Nat) : x ≤ bwenAlign8 x := by
  unfold bwenAlign8
  have h := Nat.div_add_mod (x + 7) 8
  have hlt : (x + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  rw [Nat.mul_comm] at h
  have h1 := Nat.add_le_add_left hlt ((x + 7) / 8 * 8)
  rw [h] at h1
  exact Nat.le_of_add_le_add_right h1

private theorem nat_bwenAlign8_le (x : Nat) : bwenAlign8 x ≤ x + 7 := by
  unfold bwenAlign8
  have h := Nat.div_add_mod (x + 7) 8
  rw [Nat.mul_comm] at h
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h)

private theorem nat_mul_eq_cancel_right {a b k : Nat} (hk : 0 < k) (h : a * k = b * k) : a = b :=
  Nat.mul_right_cancel hk h

private theorem nat_add_le_add4 {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Nat}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄) :
    a₁ + a₂ + a₃ + a₄ ≤ b₁ + b₂ + b₃ + b₄ :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4

private theorem nat_add_lt_of_add_le {a b c d : Nat} (h : a + b ≤ c) (hd : d < b) : a + d < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd a) h

private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sep_r2 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (B ⋆ (A ⋆ C)) m :=
  sep_assoc B A C ▸ (sep_comm A B ▸ h)

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2

private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h

private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b := by
  have h1 := Rat.add_lt_add_right (c := -b).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem r_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 :=
  fun heq => Rat.lt_irrefl (heq ▸ h)

private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h

private theorem r_le_of_sub_le {a b c : Rat} (h : a - c ≤ b) : a ≤ b + c := by
  have h1 := r_ar (c := c) h
  rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1

private theorem r_sub_le_of_le_add {a b c : Rat} (h : a ≤ b + c) : a - c ≤ b := by
  have h1 := r_ar (c := -c) h
  rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1

private theorem r_div_add_one {a d : Rat} (hd : d ≠ 0) : a / d + 1 = (a + d) / d := by
  rw [Rat.div_def, Rat.div_def, Rat.add_mul, Rat.mul_inv_cancel d hd]

private theorem loadVal_array64_hdr {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m i64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] :=
  loadVal_array64 hi h

private theorem addr_mul_const (a g : BitVec 64) (c : Nat) (hc : c < 2 ^ 64)
    (h : g.toNat * c < 2 ^ 64) :
    a + g * BitVec.ofNat 64 c = a + BitVec.ofNat 64 (c * g.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm c g.toNat,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h]

private theorem addr_mul4 (a g : BitVec 64) (h : g.toNat < 2 ^ 60) :
    a + g * 4#64 = a + BitVec.ofNat 64 (4 * g.toNat) :=
  addr_mul_const a g 4 (by decide)
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by decide)) (by decide))

private theorem addr_mul8 (a g : BitVec 64) (h : g.toNat < 2 ^ 60) :
    a + g * 8#64 = a + BitVec.ofNat 64 (8 * g.toNat) :=
  addr_mul_const a g 8 (by decide)
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by decide)) (by decide))

private theorem addr_add1_mul4 (a g : BitVec 64) (h : g.toNat < 2 ^ 60) :
    a + (g + 1#64) * 4#64 = a + BitVec.ofNat 64 (4 * (g.toNat + 1)) := by
  have hg1 : (g + 1#64).toNat = g.toNat + 1 :=
    bv64_add1_toNat g (Nat.lt_trans (Nat.add_lt_add_right h 1) (by decide))
  have hlt : (g + 1#64).toNat < 2 ^ 61 :=
    hg1 ▸ Nat.lt_trans (Nat.add_lt_add_right h 1) (by decide)
  rw [addr_mul_const a (g + 1#64) 4 (by decide)
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (by decide)) (by decide)), hg1]

public section

/-! ## 1. Alignment & Sizing Bounds -/

theorem bwenAlign8_bv_eq (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64).toNat = bwenAlign8 x.toNat := by
  have h7 : (7#64 : BitVec 64).toNat = 7 := rfl
  have hand : ((x + 7#64) &&& ~~~7#64).toNat = (x + 7#64).toNat - (x + 7#64).toNat % 8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) (x + 7#64)
  rw [hand, bv64_add_toNat x 7#64 (h7.symm ▸ hx), h7]
  exact nat_sub_mod_eq_div_mul (x.toNat + 7) 8

theorem bwenProbBytesSize_eq_of_valid {n p ng : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p) :
    bwenProbBytesSize n p ng =
      if ng > 0 then bwenWireHdrBytes + n * p * 8 + n * 8 + p * 40 +
        bwenAlign8 ((ng + 1) * 4) + bwenAlign8 (ng * 4) + ng * 8
      else bwenWireHdrBytes + n * p * 8 + n * 8 + p * 40 := by
  unfold bwenMaxDim at hnM hpM
  unfold bwenProbBytesSize bwenMaxDim
  have hfalse : (n == 0 || p == 0 || n > 1048576 || p > 1048576 || ng > p) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, Nat.not_lt.mpr hnM⟩,
      Nat.not_lt.mpr hpM⟩, Nat.not_lt.mpr hng⟩
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

theorem bwenProbBytesSize_lt_2_60 (n p ng : Nat) :
    bwenProbBytesSize n p ng < 2 ^ 60 := by
  unfold bwenProbBytesSize bwenMaxDim bwenWireHdrBytes
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    dsimp only
    have hn : n ≤ 1048576 := Nat.le_of_not_lt h.1.1.2
    have hp : p ≤ 1048576 := Nat.le_of_not_lt h.1.2
    have hng : ng ≤ 1048576 := Nat.le_trans (Nat.le_of_not_lt h.2) hp
    have hnp : n * p * 8 ≤ 1048576 * 1048576 * 8 :=
      Nat.mul_le_mul_right 8 (Nat.mul_le_mul hn hp)
    have hbase : 64 + n * p * 8 + n * 8 + p * 40 ≤
        64 + 1048576 * 1048576 * 8 + 1048576 * 8 + 1048576 * 40 :=
      nat_add_le_add4 (Nat.le_refl _) hnp (Nat.mul_le_mul_right 8 hn) (Nat.mul_le_mul_right 40 hp)
    split
    · have ha1 : bwenAlign8 ((ng + 1) * 4) ≤ (1048576 + 1) * 4 + 7 :=
        Nat.le_trans (nat_bwenAlign8_le _)
          (Nat.add_le_add_right (Nat.mul_le_mul_right 4 (Nat.add_le_add_right hng 1)) 7)
      have ha2 : bwenAlign8 (ng * 4) ≤ 1048576 * 4 + 7 :=
        Nat.le_trans (nat_bwenAlign8_le _)
          (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hng) 7)
      have ha3 : ng * 8 ≤ 1048576 * 8 := Nat.mul_le_mul_right 8 hng
      exact Nat.lt_of_le_of_lt (nat_add_le_add4 hbase ha1 ha2 ha3) (by decide)
    · exact Nat.lt_of_le_of_lt hbase (by decide)

theorem bwenAlign8_div8_mul8 (x : Nat) : (bwenAlign8 x / 8) * 8 = bwenAlign8 x := by
  unfold bwenAlign8
  rw [Nat.mul_div_cancel _ (by decide : 0 < 8)]

/-! ## 2. Array Splitting Helpers (`array64`, `array i32`, `bytes`) -/

theorem array_i32_split_at (a : BitVec 64) (xs : List (BitVec 32)) (k : Nat) (hk : k ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take k) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k)) (xs.drop k)) := by
  have hlen : (xs.take k).length = k := List.length_take_of_le hk
  have happ : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  conv => lhs; rw [happ]
  rw [array_append, hlen]
  rfl

private theorem pws_len_of_sz {n p ng pwsLen : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hng : ng ≤ p)
    (hsz : bwenProbBytesSize n p ng = pwsLen * 8) :
    pwsLen =
      if ng = 0 then 8 + n * p + n + p + p + p + p + p
      else 8 + n * p + n + p + p + p + p + p +
        bwenAlign8 ((ng + 1) * 4) / 8 + bwenAlign8 (ng * 4) / 8 + ng := by
  have hsz' := hsz
  rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hng] at hsz'
  dsimp only [bwenWireHdrBytes] at hsz'
  have hbase : (8 + n * p + n + p + p + p + p + p) * 8 = 64 + n * p * 8 + n * 8 + p * 40 := by
    simp only [Nat.add_mul]
    rw [show p * 40 = p * (8 + 8 + 8 + 8 + 8) from rfl,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc,
      ← Nat.add_assoc, ← Nat.add_assoc]
  by_cases h0 : ng = 0
  · simp only [h0, ↓reduceIte] at hsz' ⊢
    exact nat_mul_eq_cancel_right (by decide : 0 < 8) (hsz'.symm.trans hbase.symm)
  · have hgt : ng > 0 := Nat.pos_of_ne_zero h0
    simp only [hgt, h0, ↓reduceIte] at hsz' ⊢
    have h1 := bwenAlign8_div8_mul8 ((ng + 1) * 4)
    have h2 := bwenAlign8_div8_mul8 (ng * 4)
    have hrhs : (8 + n * p + n + p + p + p + p + p +
          bwenAlign8 ((ng + 1) * 4) / 8 + bwenAlign8 (ng * 4) / 8 + ng) * 8 =
        64 + n * p * 8 + n * 8 + p * 40 +
          bwenAlign8 ((ng + 1) * 4) + bwenAlign8 (ng * 4) + ng * 8 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, hbase, h1, h2]
    exact nat_mul_eq_cancel_right (by decide : 0 < 8) (hsz'.symm.trans hrhs.symm)

private theorem nat_le_two_mul_align_div8 (k : Nat) : k ≤ 2 * (bwenAlign8 (k * 4) / 8) := by
  have h1 := nat_le_bwenAlign8 (k * 4)
  have h2 := bwenAlign8_div8_mul8 (k * 4)
  rw [← h2, show 8 = 2 * 4 from rfl, ← Nat.mul_assoc, Nat.mul_comm (bwenAlign8 (k * 4) / 8) 2] at h1
  exact Nat.le_of_mul_le_mul_right h1 (by decide : 0 < 4)

/-- Exact bidirectional `BWN1` buffer split: carves a `ProbMem probOutPtr ps pb` directly from
`bytes bufPtr (bytes64 pws) ⋆ BwenProbMem probOutPtr ps ⋆ R` whenever `ParsedProbLayout` holds! -/
theorem bwn1_probBuf_split {bufPtr probOutPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenProbStruct} {pb : ProbBufs} {R : Mem 64 → Prop}
    (hlay : ParsedProbLayout bufPtr pws ps pb) :
    ∃ Rtail : Mem 64 → Prop,
      (∀ m0, (bytes bufPtr (bytes64 pws) ⋆ BwenProbMem probOutPtr ps ⋆ R) m0 →
        (ProbMem probOutPtr ps pb ⋆ Rtail) m0) ∧
      (∀ m0, (ProbMem probOutPtr ps pb ⋆ Rtail) m0 →
        (bytes bufPtr (bytes64 pws) ⋆ BwenProbMem probOutPtr ps ⋆ R) m0) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hngP, hsz, _,
    hpX, hpY, hpLp, hpLn, hpRho, hpLo, hpHi,
    hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  let offX := 8; let offY := offX + n * p; let offLp := offY + n
  let offLn := offLp + p; let offRho := offLn + p
  let offLo := offRho + p; let offHi := offLo + p
  let offGPtr := offHi + p
  let wGPtr := bwenAlign8 ((ng + 1) * 4) / 8
  let offGKind := offGPtr + wGPtr
  let wGKind := bwenAlign8 (ng * 4) / 8
  let offGW := offGKind + wGKind
  have hlenLt : 8 * pws.length < 2 ^ 64 := by
    rw [Nat.mul_comm, ← hsz]
    exact Nat.lt_trans (bwenProbBytesSize_lt_2_60 n p ng) (by decide)
  have hlenEq : pws.length = if ng = 0 then offGPtr else offGW + ng :=
    pws_len_of_sz hn1 hnM hp1 hpM hngP hsz
  have hbytesEq : bytes bufPtr (bytes64 pws) = array64 bufPtr pws :=
    (array64_eq_bytes bufPtr pws (Nat.le_of_lt hlenLt)).symm
  have hgeCore : offGPtr ≤ pws.length := by
    rw [hlenEq]; split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hSplitCore : array64 bufPtr pws =
      (array64 bufPtr (pws.take offX) ⋆
        (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
          array64 ps.pHi pb.hiWs ⋆
          array64 (bufPtr + BitVec.ofNat 64 (8 * offGPtr)) (pws.drop offGPtr))) := by
    have step : ∀ (k len : Nat), k + len ≤ pws.length →
        array64 (bufPtr + BitVec.ofNat 64 (8 * k)) (pws.drop k) =
        (array64 (bufPtr + BitVec.ofNat 64 (8 * k)) ((pws.drop k).take len) ⋆
          array64 (bufPtr + BitVec.ofNat 64 (8 * (k + len))) (pws.drop (k + len))) := by
      intro k len hkl
      have hsub : len ≤ (pws.drop k).length := by
        rw [List.length_drop]; exact Nat.le_sub_of_add_le' hkl
      rw [array64_split_at _ (pws.drop k) len hsub,
        List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    have h1 : offHi + p ≤ pws.length := hgeCore
    have h2 : offLo + p ≤ pws.length := Nat.le_trans (Nat.le_add_right _ _) h1
    have h3 : offRho + p ≤ pws.length := Nat.le_trans (Nat.le_add_right _ _) h2
    have h4 : offLn + p ≤ pws.length := Nat.le_trans (Nat.le_add_right _ _) h3
    have h5 : offLp + p ≤ pws.length := Nat.le_trans (Nat.le_add_right _ _) h4
    have h6 : offY + n ≤ pws.length := Nat.le_trans (Nat.le_add_right _ _) h5
    have h7 : offX + n * p ≤ pws.length := Nat.le_trans (Nat.le_add_right _ _) h6
    have h8 : offX ≤ pws.length := Nat.le_trans (Nat.le_add_right _ _) h7
    rw [array64_split_at bufPtr pws offX h8, step offX (n * p) h7, step offY n h6,
      step offLp p h5, step offLn p h4, step offRho p h3, step offLo p h2, step offHi p h1,
      ← hpX, ← hpY, ← hpLp, ← hpLn, ← hpRho, ← hpLo, ← hpHi,
      ← hxW, ← hyW, ← hlpW, ← hlnW, ← hrhoW, ← hloW, ← hhiW]
    simp only [sep_assoc]; rfl
  by_cases hng0 : ng = 0
  · have hps0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq hng0
    let core := array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs
    let tail := array64 (bufPtr + BitVec.ofNat 64 (8 * offGPtr)) (pws.drop offGPtr)
    have hSplitCore' : array64 bufPtr pws = (array64 bufPtr (pws.take offX) ⋆ (core ⋆ tail)) := by
      rw [hSplitCore]
    have hEq : (array64 bufPtr (pws.take offX) ⋆ (core ⋆ tail) ⋆ BwenProbMem probOutPtr ps ⋆ R) =
        ((BwenProbMem probOutPtr ps ⋆ core) ⋆ (array64 bufPtr (pws.take offX) ⋆ tail ⋆ R)) := by
      simp only [sep_assoc]
      rw [sep_lc (array64 bufPtr (pws.take offX)) core,
        sep_lc (array64 bufPtr (pws.take offX)) tail,
        sep_lc (array64 bufPtr (pws.take offX)) (BwenProbMem probOutPtr ps),
        sep_lc tail (BwenProbMem probOutPtr ps),
        sep_lc core (BwenProbMem probOutPtr ps),
        sep_lc tail (array64 bufPtr (pws.take offX))]
    refine ⟨array64 bufPtr (pws.take offX) ⋆ tail ⋆ R, ?_, ?_⟩
    · intro m0 hm0
      rw [hbytesEq, hSplitCore'] at hm0
      unfold ProbMem; simp only [hps0, ↓reduceIte, sep_emp]
      have hm1 : ((BwenProbMem probOutPtr ps ⋆ core) ⋆
          (array64 bufPtr (pws.take offX) ⋆ tail ⋆ R)) m0 := hEq ▸ hm0
      simpa only [core, sep_assoc] using hm1
    · intro m0 hm0
      unfold ProbMem at hm0; simp only [hps0, ↓reduceIte, sep_emp] at hm0
      rw [hbytesEq, hSplitCore']
      have hm1 : ((BwenProbMem probOutPtr ps ⋆ core) ⋆
          (array64 bufPtr (pws.take offX) ⋆ tail ⋆ R)) m0 := by
        simpa only [core, sep_assoc] using hm0
      exact hEq.symm ▸ hm1
  · have hngPos' : ng > 0 := Nat.pos_of_ne_zero hng0
    have hpsNe : ps.nGroups ≠ 0#64 := fun h => hng0 (congrArg BitVec.toNat h)
    obtain ⟨hpGp, hpGk, hpGw, hgpW, hgkW, hgwW⟩ := hgPos hngPos'
    simp only [hng0, ↓reduceIte] at hlenEq
    have hGpLen : ng + 1 ≤ 2 * wGPtr := nat_le_two_mul_align_div8 (ng + 1)
    have hGkLen : ng ≤ 2 * wGKind := nat_le_two_mul_align_div8 ng
    let gPad1 := array (t := i32) (ps.pGroupPtr + BitVec.ofNat 64 (4 * (ng + 1)))
      ((unpackU64ToU32 ((pws.drop offGPtr).take wGPtr)).drop (ng + 1))
    let gPad2 := array (t := i32) (ps.pGroupKind + BitVec.ofNat 64 (4 * ng))
      ((unpackU64ToU32 ((pws.drop offGKind).take wGKind)).drop ng)
    let gEnd := array64 (bufPtr + BitVec.ofNat 64 (8 * (offGW + ng))) (pws.drop (offGW + ng))
    let gCore := array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆ array64 ps.pGroupW pb.gWws
    have hSplitTail :
        array64 (bufPtr + BitVec.ofNat 64 (8 * offGPtr)) (pws.drop offGPtr) =
        (gCore ⋆ (gPad1 ⋆ gPad2 ⋆ gEnd)) := by
      have hl1 : offGPtr + wGPtr ≤ pws.length :=
        hlenEq ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      have hl2 : offGKind + wGKind ≤ pws.length := hlenEq ▸ Nat.le_add_right _ _
      have hl3 : offGW + ng ≤ pws.length := hlenEq ▸ Nat.le_refl _
      have ht1 : wGPtr ≤ (pws.drop offGPtr).length := by
        rw [List.length_drop]; exact Nat.le_sub_of_add_le' hl1
      have ht2 : wGKind ≤ (pws.drop offGKind).length := by
        rw [List.length_drop]; exact Nat.le_sub_of_add_le' hl2
      have ht3 : ng ≤ (pws.drop offGW).length := by
        rw [List.length_drop]; exact Nat.le_sub_of_add_le' hl3
      rw [array64_split_at _ (pws.drop offGPtr) wGPtr ht1, List.drop_drop,
        BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
      rw [array64_split_at _ (pws.drop offGKind) wGKind ht2, List.drop_drop,
        BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
      rw [array64_split_at _ (pws.drop offGW) ng ht3, List.drop_drop,
        BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
      rw [← hpGp, ← hpGk, ← hpGw, ← hgwW]
      have hu1 : ng + 1 ≤ (unpackU64ToU32 ((pws.drop offGPtr).take wGPtr)).length := by
        rw [unpackU64ToU32_length, List.length_take_of_le ht1]; exact hGpLen
      have hu2 : ng ≤ (unpackU64ToU32 ((pws.drop offGKind).take wGKind)).length := by
        rw [unpackU64ToU32_length, List.length_take_of_le ht2]; exact hGkLen
      rw [array64_eq_array_i32_unpack ps.pGroupPtr ((pws.drop offGPtr).take wGPtr),
        array_i32_split_at ps.pGroupPtr _ (ng + 1) hu1, ← hgpW]
      rw [array64_eq_array_i32_unpack ps.pGroupKind ((pws.drop offGKind).take wGKind),
        array_i32_split_at ps.pGroupKind _ ng hu2, ← hgkW]
      dsimp only [gCore, gPad1, gPad2, gEnd]
      simp only [sep_assoc]
      rw [sep_lc gPad1 (array (t := i32) ps.pGroupKind pb.gKindWs),
        sep_lc gPad2 (array64 ps.pGroupW pb.gWws),
        sep_lc gPad1 (array64 ps.pGroupW pb.gWws)]
    let core := array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs
    let tailR := gPad1 ⋆ gPad2 ⋆ gEnd
    have hSplitCore' : array64 bufPtr pws =
        (array64 bufPtr (pws.take offX) ⋆
          (core ⋆ array64 (bufPtr + BitVec.ofNat 64 (8 * offGPtr)) (pws.drop offGPtr))) := by
      rw [hSplitCore]
    have hEq : (array64 bufPtr (pws.take offX) ⋆ (core ⋆ (gCore ⋆ tailR)) ⋆
          BwenProbMem probOutPtr ps ⋆ R) =
        ((BwenProbMem probOutPtr ps ⋆ core ⋆ gCore) ⋆
          (array64 bufPtr (pws.take offX) ⋆ tailR ⋆ R)) := by
      simp only [sep_assoc]
      rw [sep_lc (array64 bufPtr (pws.take offX)) core,
        sep_lc (array64 bufPtr (pws.take offX)) gCore,
        sep_lc (array64 bufPtr (pws.take offX)) tailR,
        sep_lc (array64 bufPtr (pws.take offX)) (BwenProbMem probOutPtr ps),
        sep_lc tailR (BwenProbMem probOutPtr ps),
        sep_lc gCore (BwenProbMem probOutPtr ps),
        sep_lc core (BwenProbMem probOutPtr ps),
        sep_lc tailR (array64 bufPtr (pws.take offX))]
    refine ⟨array64 bufPtr (pws.take offX) ⋆ gPad1 ⋆ gPad2 ⋆ gEnd ⋆ R, ?_, ?_⟩
    · intro m0 hm0
      rw [hbytesEq, hSplitCore', hSplitTail] at hm0
      unfold ProbMem; simp only [hpsNe, ↓reduceIte]
      have hm1 : ((BwenProbMem probOutPtr ps ⋆ core ⋆ gCore) ⋆
          (array64 bufPtr (pws.take offX) ⋆ tailR ⋆ R)) m0 := hEq ▸ hm0
      simpa only [core, gCore, tailR, sep_assoc] using hm1
    · intro m0 hm0
      unfold ProbMem at hm0; simp only [hpsNe, ↓reduceIte] at hm0
      rw [hbytesEq, hSplitCore', hSplitTail]
      have hm1 : ((BwenProbMem probOutPtr ps ⋆ core ⋆ gCore) ⋆
          (array64 bufPtr (pws.take offX) ⋆ tailR ⋆ R)) m0 := by
        simpa only [core, gCore, tailR, sep_assoc] using hm0
      exact hEq.symm ▸ hm1

/-! ## 3. Exact `decodeProbWords` Reconstruction & `UnifiedCertWitness` Transfer -/

private theorem finAll_true {m : Nat} (f : Fin m → Bool)
    (hf : ∀ i, f i = true) : (List.finRange m).all f = true :=
  List.all_eq_true.mpr (fun i _ => hf i)

private theorem buildUnifiedProb_of_ok {pws : List (BitVec 64)} {n p ng offY : Nat}
    {hn : 1 ≤ n ∧ n ≤ bwenMaxDim} {hp : 1 ≤ p ∧ p ≤ bwenMaxDim} {hng : ng ≤ p}
    {X : Fin n → Fin p → Rat} {xOk : Bool} {P : UnifiedProb}
    (hPn : n = P.n) (hPp : p = P.p) (hPng : ng = P.ng)
    (hxOk : xOk = true)
    (hYOk : probYOk pws n offY = true)
    (hLpOk : probNonnegVecOk pws p (offY + n) = true)
    (hLnOk : probNonnegVecOk pws p (offY + n + p) = true)
    (hRhoOk : probNonnegVecOk pws p (offY + n + p + p) = true)
    (hBoxOk : probBoxOk pws p (offY + n + p + p + p) (offY + n + p + p + p + p) = true)
    (hGrpOk : probGrpOk pws p ng (offY + n + p + p + p + p + p)
      (offY + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8)
      (offY + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
        bwenAlign8 (ng * 4) / 8) = true)
    (hXeq : ∀ i j, X i j = P.X ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPn⟩
      ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hPp⟩)
    (hYeq : ∀ i : Fin n, f64ValRat (pws.getD (offY + i.val) 0#64) =
      P.y ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPn⟩)
    (hCeq : ∀ j : Fin p,
      f64ValRat (pws.getD (offY + n + j.val) 0#64) =
        P.lamPos ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hPp⟩ ∧
      f64ValRat (pws.getD (offY + n + p + j.val) 0#64) =
        P.lamNeg ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hPp⟩ ∧
      f64ValRat (pws.getD (offY + n + p + p + j.val) 0#64) =
        P.rho ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hPp⟩ ∧
      (decodeLoBound (pws.getD (offY + n + p + p + p + j.val) 0#64)).getD none =
        P.lo ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hPp⟩ ∧
      (decodeHiBound (pws.getD (offY + n + p + p + p + p + j.val) 0#64)).getD none =
        P.hi ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hPp⟩)
    (hGpeq : ∀ k, probGPtrFn pws p ng (offY + n + p + p + p + p + p) k =
      P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hPng])⟩)
    (hGkeq : ∀ g,
      (probGKindOpt pws ng (offY + n + p + p + p + p + p +
        bwenAlign8 ((ng + 1) * 4) / 8) g).getD .bwen =
        P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hPng])⟩ ∧
      probGWFn pws ng (offY + n + p + p + p + p + p +
        bwenAlign8 ((ng + 1) * 4) / 8 + bwenAlign8 (ng * 4) / 8) g =
        P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hPng])⟩) :
    ∃ (P' : UnifiedProb) (hn' : P'.n = P.n) (hp' : P'.p = P.p) (hng' : P'.ng = P.ng),
      buildUnifiedProbFromValidated pws n p ng offY hn hp hng X xOk = some P' ∧
      (∀ i j, P'.X i j = P.X ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hn'⟩
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp'⟩) ∧
      (∀ i, P'.y i = P.y ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hn'⟩) ∧
      (∀ j, P'.lamPos j = P.lamPos ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp'⟩ ∧
            P'.lamNeg j = P.lamNeg ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp'⟩ ∧
            P'.rho j = P.rho ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp'⟩ ∧
            P'.lo j = P.lo ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp'⟩ ∧
            P'.hi j = P.hi ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp'⟩) ∧
      (∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng'])⟩) ∧
      (∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng'])⟩ ∧
            P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng'])⟩) := by
  have hall : xOk = true ∧ probYOk pws n offY = true ∧
      probNonnegVecOk pws p (offY + n) = true ∧
      probNonnegVecOk pws p (offY + n + p) = true ∧
      probNonnegVecOk pws p (offY + n + p + p) = true ∧
      probBoxOk pws p (offY + n + p + p + p) (offY + n + p + p + p + p) = true ∧
      probGrpOk pws p ng (offY + n + p + p + p + p + p)
        (offY + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8)
        (offY + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
          bwenAlign8 (ng * 4) / 8) = true :=
    ⟨hxOk, hYOk, hLpOk, hLnOk, hRhoOk, hBoxOk, hGrpOk⟩
  unfold buildUnifiedProbFromValidated
  simp only [hall]
  exact ⟨_, hPn, hPp, hPng, rfl, hXeq, hYeq, hCeq, hGpeq, hGkeq⟩

private theorem probGrpOk_of_parts {pws : List (BitVec 64)} {p ng offGp offGk offGw : Nat}
    {P : UnifiedProb} (hPp : p = P.p) (hPng : ng = P.ng)
    (hGPtr : ∀ k, probGPtrFn pws p ng offGp k =
      P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hPng])⟩)
    (hGKind : ng > 0 → ∀ g : Fin (if ng == 0 then 1 else ng),
      (probGKindOpt pws ng offGk g).isSome = true)
    (hGW : ng > 0 → ∀ g : Fin (if ng == 0 then 1 else ng),
      let w := pws.getD (offGw + g.val) 0#64
      f64IsFinite w = true ∧ 0 ≤ f64ValRat w) :
    probGrpOk pws p ng offGp offGk offGw = true := by
  unfold probGrpOk
  have h0 : probGPtrFn pws p ng offGp ⟨0, Nat.zero_lt_succ _⟩ = 0 :=
    (hGPtr _).trans P.hgPtr0
  have hlast : probGPtrFn pws p ng offGp ⟨if ng == 0 then 1 else ng, Nat.lt_succ_self _⟩ = p := by
    rw [hGPtr]
    have hEq : (⟨if ng == 0 then 1 else ng, Nat.lt_of_lt_of_eq (Nat.lt_succ_self _)
        (by rw [hPng])⟩ : Fin ((if P.ng == 0 then 1 else P.ng) + 1)) =
        ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; dsimp only; rw [hPng]
    rw [hEq, P.hgPtrLast, hPp]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true h0, decide_eq_true hlast⟩, finAll_true _ fun g => ?_⟩
  have hmono : probGPtrFn pws p ng offGp g.castSucc < probGPtrFn pws p ng offGp g.succ := by
    rw [hGPtr g.castSucc, hGPtr g.succ]
    exact P.hgPtrMono ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hPng])⟩
  by_cases hng0 : ng = 0
  · have h0b : (ng == 0) = true := beq_iff_eq.mpr hng0
    have hks : (probGKindOpt pws ng offGk g).isSome = true := by
      unfold probGKindOpt; simp only [h0b, ↓reduceIte, Option.isSome_some]
    simp only [h0b, ↓reduceIte, Bool.and_true, hks, decide_eq_true hmono]
  · have hpos : ng > 0 := Nat.pos_of_ne_zero hng0
    have h0b : (ng == 0) = false := beq_false_of_ne hng0
    have hgw := hGW hpos g
    simp only [h0b, Bool.false_eq_true, ↓reduceIte, hGKind hpos g, decide_eq_true hmono,
      hgw.1, decide_eq_true hgw.2, Bool.and_self]

private theorem buildUnifiedProb_congr_dims {pws : List (BitVec 64)}
    {n₁ n₂ p₁ p₂ ng₁ ng₂ : Nat}
    (hn : n₁ = n₂) (hp : p₁ = p₂) (hng : ng₁ = ng₂)
    {hn1 : 1 ≤ n₁ ∧ n₁ ≤ bwenMaxDim} {hp1 : 1 ≤ p₁ ∧ p₁ ≤ bwenMaxDim} {hng1 : ng₁ ≤ p₁}
    {hn2 : 1 ≤ n₂ ∧ n₂ ≤ bwenMaxDim} {hp2 : 1 ≤ p₂ ∧ p₂ ≤ bwenMaxDim} {hng2 : ng₂ ≤ p₂} :
    buildUnifiedProbFromValidated pws n₁ p₁ ng₁ (8 + n₁ * p₁) hn1 hp1 hng1
      (fun i j => f64ValRat (pws.getD (8 + j.val * n₁ + i.val) 0#64))
      ((List.finRange n₁).all fun i =>
        (List.finRange p₁).all fun j =>
          f64IsFinite (pws.getD (8 + j.val * n₁ + i.val) 0#64)) =
    buildUnifiedProbFromValidated pws n₂ p₂ ng₂ (8 + n₂ * p₂) hn2 hp2 hng2
      (fun i j => f64ValRat (pws.getD (8 + j.val * n₂ + i.val) 0#64))
      ((List.finRange n₂).all fun i =>
        (List.finRange p₂).all fun j =>
          f64IsFinite (pws.getD (8 + j.val * n₂ + i.val) 0#64)) := by
  subst hn hp hng; rfl

theorem decodeProbWords_of_parsed_validated {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hpars : ParsedProbLayout bufPtr pws ps pb) (hval : ValidatedProb ps pb P) :
    ∃ (P' : UnifiedProb) (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng),
      decodeProbWords pws = some P' ∧
      (∀ i j, P'.X i j = P.X ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hn⟩
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩) ∧
      (∀ i, P'.y i = P.y ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hn⟩) ∧
      (∀ j, P'.lamPos j = P.lamPos ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
            P'.lamNeg j = P.lamNeg ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
            P'.rho j = P.rho ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
            P'.lo j = P.lo ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
            P'.hi j = P.hi ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩) ∧
      (∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩) ∧
      (∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
            P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩) := by
  rcases hpars with ⟨h8, hmag, hver, hfl, hnE, hpE, hngE, hn1, hnM, hp1, hpM, hngP, hsz, htot,
    _, _, _, _, _, _, _, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  rcases hval with ⟨hPn, hPp, hPng, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hX, hY, hC, hGpos, hGzero⟩
  have hlen8 : ¬(pws.length < 8) := Nat.not_lt.mpr h8
  have hszPos : bwenProbBytesSize ps.n.toNat ps.p.toNat ps.nGroups.toNat ≠ 0 := by
    rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP]
    dsimp only [bwenWireHdrBytes]
    have h64 : 0 < 64 := by decide
    split
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h64 (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_add_right _ _)))))))
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h64 (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  have hnW : (pws.getD 2 0#64).toNat = ps.n.toNat := congrArg BitVec.toNat hnE.symm
  have hpW : (pws.getD 3 0#64).toNat = ps.p.toNat := congrArg BitVec.toNat hpE.symm
  have hngW : (pws.getD 4 0#64).toNat = ps.nGroups.toNat := congrArg BitVec.toNat hngE.symm
  have hhdr : pws.getD 0 0#64 = bwenWireMagic ∧ pws.getD 1 0#64 = bwenWireVersion ∧
      pws.getD 5 0#64 = 0#64 ∧
      1 ≤ (pws.getD 2 0#64).toNat ∧ (pws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
      1 ≤ (pws.getD 3 0#64).toNat ∧ (pws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
      (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat ∧
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat ≠ 0 ∧
      (pws.getD 7 0#64).toNat =
        bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
          (pws.getD 4 0#64).toNat ∧
      pws.length * 8 =
        bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
          (pws.getD 4 0#64).toNat := by
    rw [hnW, hpW, hngW]
    exact ⟨hmag, hver, hfl, hn1, hnM, hp1, hpM, hngP, hszPos, htot.trans hsz.symm, hsz.symm⟩
  have hdec : decodeProbWords pws =
      buildUnifiedProbFromValidated pws ps.n.toNat ps.p.toNat ps.nGroups.toNat
        (8 + ps.n.toNat * ps.p.toNat) ⟨hn1, hnM⟩ ⟨hp1, hpM⟩ hngP
        (fun i j => f64ValRat (pws.getD (8 + j.val * ps.n.toNat + i.val) 0#64))
        ((List.finRange ps.n.toNat).all fun i =>
          (List.finRange ps.p.toNat).all fun j =>
            f64IsFinite (pws.getD (8 + j.val * ps.n.toNat + i.val) 0#64)) := by
    unfold decodeProbWords
    simp only [eq_false hlen8, ↓reduceIte, eq_true hhdr, ↓reduceDIte]
    exact buildUnifiedProb_congr_dims hnW hpW hngW
  rw [hdec]
  have hgetSlice : ∀ (off len k : Nat), k < len → off + len ≤ pws.length →
      ((pws.drop off).take len).getD k 0#64 = pws.getD (off + k) 0#64 := by
    intro off len k hk hfit
    have hlt1 : k < ((pws.drop off).take len).length := by
      rw [List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hfit)]
      exact hk
    rw [getD_eq_getElem _ _ _ hlt1, List.getElem_take, List.getElem_drop,
      getElem_eq_getD pws 0#64 (nat_add_lt_of_add_le hfit hk) rfl]
  have hlenEq := pws_len_of_sz hn1 hnM hp1 hpM hngP hsz
  have hgeCore : 8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
      ps.p.toNat + ps.p.toNat + ps.p.toNat ≤ pws.length := by
    rw [hlenEq]; split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hgeLo := Nat.le_trans (Nat.le_add_right _ _) hgeCore
  have hgeRho := Nat.le_trans (Nat.le_add_right _ _) hgeLo
  have hgeLn := Nat.le_trans (Nat.le_add_right _ _) hgeRho
  have hgeLp := Nat.le_trans (Nat.le_add_right _ _) hgeLn
  have hgeY := Nat.le_trans (Nat.le_add_right _ _) hgeLp
  have hgeX := Nat.le_trans (Nat.le_add_right _ _) hgeY
  have hXeq : ∀ (i : Fin ps.n.toNat) (j : Fin ps.p.toNat),
      pws.getD (8 + j.val * ps.n.toNat + i.val) 0#64 =
        pb.xWs.getD (j.val * ps.n.toNat + i.val) 0#64 := fun i j => by
    have hlt : j.val * ps.n.toNat + i.val < ps.n.toNat * ps.p.toNat := by
      have h1 : (j.val + 1) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
        Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) h1
    rw [hxW, Nat.add_assoc, hgetSlice 8 (ps.n.toNat * ps.p.toNat) _ hlt hgeX]
  have hYeq : ∀ i : Fin ps.n.toNat,
      pws.getD (8 + ps.n.toNat * ps.p.toNat + i.val) 0#64 = pb.yWs.getD i.val 0#64 := fun i => by
    rw [hyW, hgetSlice _ ps.n.toNat i.val i.isLt hgeY]
  have hLpEq : ∀ j : Fin ps.p.toNat,
      pws.getD (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + j.val) 0#64 =
        pb.lpWs.getD j.val 0#64 := fun j => by
    rw [hlpW, hgetSlice _ ps.p.toNat j.val j.isLt hgeLp]
  have hLnEq : ∀ j : Fin ps.p.toNat,
      pws.getD (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + j.val) 0#64 =
        pb.lnWs.getD j.val 0#64 := fun j => by
    rw [hlnW, hgetSlice _ ps.p.toNat j.val j.isLt hgeLn]
  have hRhoEq : ∀ j : Fin ps.p.toNat,
      pws.getD (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat + j.val) 0#64 =
        pb.rhoWs.getD j.val 0#64 := fun j => by
    rw [hrhoW, hgetSlice _ ps.p.toNat j.val j.isLt hgeRho]
  have hLoEq : ∀ j : Fin ps.p.toNat,
      pws.getD (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + j.val) 0#64 = pb.loWs.getD j.val 0#64 := fun j => by
    rw [hloW, hgetSlice _ ps.p.toNat j.val j.isLt hgeLo]
  have hHiEq : ∀ j : Fin ps.p.toNat,
      pws.getD (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + j.val) 0#64 = pb.hiWs.getD j.val 0#64 := fun j => by
    rw [hhiW, hgetSlice _ ps.p.toNat j.val j.isLt hgeCore]
  have hGPtrPos : ∀ (hpos : ps.nGroups.toNat > 0) (k : Fin (ps.nGroups.toNat + 1)),
      getU32Word pws (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + ps.p.toNat) k.val =
      P.gPtr ⟨k.val, by
        have hPne : (P.ng == 0) = false := beq_false_of_ne (hPng ▸ Nat.ne_of_gt hpos)
        simp only [hPne, Bool.false_eq_true, ↓reduceIte]; exact hPng ▸ k.isLt⟩ := by
    intro hpos k
    have hPpos : P.ng > 0 := hPng ▸ hpos
    have hPne : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
    have hne0 : ps.nGroups.toNat ≠ 0 := Nat.ne_of_gt hpos
    have hkP : k.val < P.effNg + 1 := by
      unfold UnifiedProb.effNg
      simp only [hPne, Bool.false_eq_true, ↓reduceIte]; exact hPng ▸ k.isLt
    rw [← (hGpos hPpos).1 ⟨k.val, hkP⟩, (hgPos hpos).2.2.2.1, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt k.isLt, ← List.getD_eq_getElem?_getD]
    have hlen' := hlenEq; simp only [hne0, ↓reduceIte] at hlen'
    have hfit : 8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 ≤
        pws.length := hlen' ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    exact (unpackU64ToU32_getD_eq_getU32Word pws _ _ k.val
      (Nat.lt_of_lt_of_le k.isLt (nat_le_two_mul_align_div8 _)) hfit).symm
  have hGKindPos : ∀ (hpos : ps.nGroups.toNat > 0) (g : Fin ps.nGroups.toNat),
      getU32Word pws (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8) g.val =
      (pb.gKindWs.getD g.val 0#32).toNat := by
    intro hpos g
    rw [(hgPos hpos).2.2.2.2.1, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt g.isLt, ← List.getD_eq_getElem?_getD]
    have hne0 : ps.nGroups.toNat ≠ 0 := Nat.ne_of_gt hpos
    have hlen' := hlenEq; simp only [hne0, ↓reduceIte] at hlen'
    have hfit : 8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
        bwenAlign8 (ps.nGroups.toNat * 4) / 8 ≤ pws.length :=
      hlen' ▸ Nat.le_add_right _ _
    exact (unpackU64ToU32_getD_eq_getU32Word pws _ _ g.val
      (Nat.lt_of_lt_of_le g.isLt (nat_le_two_mul_align_div8 _)) hfit).symm
  have hGWPos : ∀ (hpos : ps.nGroups.toNat > 0) (g : Fin ps.nGroups.toNat),
      pws.getD (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + ps.p.toNat + bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 +
        bwenAlign8 (ps.nGroups.toNat * 4) / 8 + g.val) 0#64 = pb.gWws.getD g.val 0#64 := by
    intro hpos g
    have hne0 : ps.nGroups.toNat ≠ 0 := Nat.ne_of_gt hpos
    have hlen' := hlenEq; simp only [hne0, ↓reduceIte] at hlen'
    rw [(hgPos hpos).2.2.2.2.2, hgetSlice _ ps.nGroups.toNat g.val g.isLt (hlen' ▸ Nat.le_refl _)]
  have hGPtrFn : ∀ k, probGPtrFn pws ps.p.toNat ps.nGroups.toNat
      (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + ps.p.toNat + ps.p.toNat +
        ps.p.toNat + ps.p.toNat + ps.p.toNat) k =
      P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hPng])⟩ := by
    intro k; unfold probGPtrFn
    by_cases hng0 : ps.nGroups.toNat = 0
    · have h0b : (ps.nGroups.toNat == 0) = true := beq_iff_eq.mpr hng0
      have hP0 : P.ng = 0 := hPng.symm.trans hng0
      have hgz := hGzero hP0
      simp only [h0b, ↓reduceIte]
      by_cases hk0 : k.val = 0
      · simp only [hk0, beq_self_eq_true, ↓reduceIte]; exact hgz.1.symm
      · have hk0b : (k.val == 0) = false := beq_false_of_ne hk0
        simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
        have hke : (⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hPng])⟩ : Fin (P.effNg + 1)) =
            ⟨P.effNg, Nat.lt_succ_self _⟩ := by
          apply Fin.ext
          have hklt := k.isLt; simp only [h0b, ↓reduceIte] at hklt
          unfold UnifiedProb.effNg; simp only [hP0, beq_self_eq_true, ↓reduceIte]
          exact Nat.le_antisymm (Nat.le_of_lt_succ hklt) (Nat.pos_of_ne_zero hk0)
        rw [hke, hgz.2.1, hPp]
    · have hpos : ps.nGroups.toNat > 0 := Nat.pos_of_ne_zero hng0
      have h0b : (ps.nGroups.toNat == 0) = false := beq_false_of_ne hng0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hklt : k.val < ps.nGroups.toNat + 1 := by
        have hk' := k.isLt; simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hk'; exact hk'
      exact (hGPtrPos hpos ⟨k.val, hklt⟩).trans (congrArg P.gPtr (Fin.ext rfl))
  refine buildUnifiedProb_of_ok hPn hPp hPng ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hGPtrFn ?_
  · exact finAll_true _ fun i => finAll_true _ fun j => by
      rw [hXeq i j, congrArg (fun x => j.val * x + i.val) hPn]
      exact (hX ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.val, hPp ▸ j.isLt⟩).1
  · exact finAll_true _ fun i => by rw [hYeq i]; exact (hY ⟨i.val, hPn ▸ i.isLt⟩).1
  · exact finAll_true _ fun j => by
      rw [hLpEq j]; have hCj := hC ⟨j.val, hPp ▸ j.isLt⟩
      exact Bool.and_eq_true_iff.mpr
        ⟨hCj.1, decide_eq_true (hCj.2.1 ▸ P.hlamPos ⟨j.val, hPp ▸ j.isLt⟩)⟩
  · exact finAll_true _ fun j => by
      rw [hLnEq j]; have hCj := hC ⟨j.val, hPp ▸ j.isLt⟩
      exact Bool.and_eq_true_iff.mpr
        ⟨hCj.2.2.1, decide_eq_true (hCj.2.2.2.1 ▸ P.hlamNeg ⟨j.val, hPp ▸ j.isLt⟩)⟩
  · exact finAll_true _ fun j => by
      rw [hRhoEq j]; have hCj := hC ⟨j.val, hPp ▸ j.isLt⟩
      exact Bool.and_eq_true_iff.mpr
        ⟨hCj.2.2.2.2.1, decide_eq_true (hCj.2.2.2.2.2.1 ▸ P.hrho ⟨j.val, hPp ▸ j.isLt⟩)⟩
  · exact finAll_true _ fun j => by
      rw [hLoEq j, hHiEq j]; have hCj := hC ⟨j.val, hPp ▸ j.isLt⟩
      rw [hCj.2.2.2.2.2.2.1, hCj.2.2.2.2.2.2.2]; exact P.hbox ⟨j.val, hPp ▸ j.isLt⟩
  · refine probGrpOk_of_parts hPp hPng hGPtrFn ?_ ?_
    · intro hpos g
      have h0b : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
      have hglt : g.val < ps.nGroups.toNat := by
        have hg' := g.isLt; simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hg'; exact hg'
      have hgk := (hGpos (hPng ▸ hpos)).2 ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hPng])⟩
      unfold probGKindOpt; simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      rw [hGKindPos hpos ⟨g.val, hglt⟩, hgk.1]; rfl
    · intro hpos g
      have h0b : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
      have hglt : g.val < ps.nGroups.toNat := by
        have hg' := g.isLt; simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hg'; exact hg'
      have hgk := (hGpos (hPng ▸ hpos)).2 ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hPng])⟩
      rw [hGWPos hpos ⟨g.val, hglt⟩]
      exact ⟨hgk.2.1, hgk.2.2 ▸ P.hgWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hPng])⟩⟩
  · intro i j; rw [hXeq i j, congrArg (fun x => j.val * x + i.val) hPn]
    exact (hX ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.val, hPp ▸ j.isLt⟩).2
  · intro i; rw [hYeq i]; exact (hY ⟨i.val, hPn ▸ i.isLt⟩).2
  · intro j
    rw [hLpEq j, hLnEq j, hRhoEq j, hLoEq j, hHiEq j]
    have hCj := hC ⟨j.val, hPp ▸ j.isLt⟩
    exact ⟨hCj.2.1, hCj.2.2.2.1, hCj.2.2.2.2.2.1,
      by rw [hCj.2.2.2.2.2.2.1]; rfl, by rw [hCj.2.2.2.2.2.2.2]; rfl⟩
  · intro g; unfold probGKindOpt probGWFn
    by_cases hng0 : ps.nGroups.toNat = 0
    · have h0b : (ps.nGroups.toNat == 0) = true := beq_iff_eq.mpr hng0
      have hP0 : P.ng = 0 := hPng.symm.trans hng0
      have hgz := (hGzero hP0).2.2 ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hPng])⟩
      simp only [h0b, ↓reduceIte, hgz.1, hgz.2, and_self, Option.getD_some]
    · have hpos : ps.nGroups.toNat > 0 := Nat.pos_of_ne_zero hng0
      have h0b : (ps.nGroups.toNat == 0) = false := beq_false_of_ne hng0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hglt : g.val < ps.nGroups.toNat := by
        have hg' := g.isLt; simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hg'; exact hg'
      have hgk := (hGpos (hPng ▸ hpos)).2 ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hPng])⟩
      rw [hGKindPos hpos ⟨g.val, hglt⟩, hGWPos hpos ⟨g.val, hglt⟩, hgk.1]
      exact ⟨rfl, hgk.2.2⟩

/-- Transfer a `UnifiedCertWitness` across structurally identical `UnifiedProb` records. -/
theorem unifiedCertWitness_congr {P P' : UnifiedProb} {betaWs : List (BitVec 64)}
    {tol Dlo Phi ghi : BitVec 64}
    (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng)
    (hX : ∀ i j, P'.X i j = P.X ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hn⟩
      ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩)
    (hY : ∀ i, P'.y i = P.y ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hn⟩)
    (hC : ∀ j, P'.lamPos j = P.lamPos ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
               P'.lamNeg j = P.lamNeg ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
               P'.rho j = P.rho ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
               P'.lo j = P.lo ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
               P'.hi j = P.hi ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩)
    (hGp : ∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩)
    (hGk : ∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
                P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩)
    (hw : UnifiedCertWitness P betaWs tol Dlo Phi ghi) :
    UnifiedCertWitness P' betaWs tol Dlo Phi ghi := by
  have hPeq : P' = P := by
    cases P; cases P'
    dsimp only at hn hp hng hX hY hC hGp hGk
    subst hn; subst hp; subst hng
    congr 1
    · funext i j; cases i; cases j; exact hX _ _
    · funext i; cases i; exact hY _
    · funext j; cases j; exact (hC _).1
    · funext j; cases j; exact (hC _).2.1
    · funext j; cases j; exact (hC _).2.2.1
    · funext j; cases j; exact (hC _).2.2.2.1
    · funext j; cases j; exact (hC _).2.2.2.2
    · funext k; cases k; exact hGp _
    · funext g; cases g; exact (hGk _).1
    · funext g; cases g; exact (hGk _).2
  exact hPeq ▸ hw

/-- Precomputed per-group Cauchy–Schwarz context for zero-`abs_s` norm-bounded dot products. -/
structure NormDotCtx (n : Nat) (θ : RVec n)
    (inv1mcHi ctHi etaN : BitVec 64) : Type where
  nuHi : BitVec 64
  denomLo : BitVec 64
  coeffHi : BitVec 64
  oneMcLo : BitVec 64
  tauHi : BitVec 64
  hnu : (n : Rat) * u64 ≤ f64ValRat nuHi
  hden : f64ValRat denomLo ≤ 1 - f64ValRat nuHi
  hdenPos : 0 < f64ValRat denomLo
  hcoeff : f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi
  hetaN : ((n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN
  honeMc : f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi
  honeMcPos : 0 < f64ValRat oneMcLo
  hinv1mc : 1 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi
  hinv1mcNN : 0 ≤ f64ValRat inv1mcHi
  htauNN : 0 ≤ f64ValRat tauHi
  htauSq : normSq θ ≤ ratSq (f64ValRat tauHi)
  hct : f64ValRat coeffHi * f64ValRat tauHi ≤ f64ValRat ctHi
  hctNN : 0 ≤ f64ValRat ctHi

theorem norm_dot_enclosure_of_ctx {n : Nat} {a θ : RVec n}
    {s a2 inv1mcHi ctHi etaN errHi vLo vHi : BitVec 64}
    (hctx : NormDotCtx n θ inv1mcHi ctHi etaN)
    (hS : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s - dot a θ).abs ≤
        (ratPow (1 + u64) d - 1) * finSum (fun i => (a i * θ i).abs) + c_eta * eta64)
    (hX : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat a2 - normSq a).abs ≤
        (ratPow (1 + u64) d - 1) * normSq a + c_eta * eta64)
    (hErr : ∃ ca : BitVec 64, f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
      f64ValRat inv1mcHi * (f64ValRat a2 + f64ValRat etaN) ≤ ratSq (f64ValRat ca) ∧
      f64ValRat ctHi * f64ValRat ca + f64ValRat etaN ≤ f64ValRat errHi)
    (hlo : f64ValRat vLo ≤ f64ValRat s - f64ValRat errHi)
    (hhi : f64ValRat s + f64ValRat errHi ≤ f64ValRat vHi) :
    f64ValRat vLo ≤ dot a θ ∧ dot a θ ≤ f64ValRat vHi := by
  obtain ⟨hnu_lt1, hcf, heta_bd⟩ :=
    norm_coeff_hi_bound hctx.hnu hctx.hden hctx.hdenPos hctx.hcoeff
  obtain ⟨dS, cS, hdS, hcS, hbdS⟩ := hS
  obtain ⟨dX, cX, hdX, hcX, hbdX⟩ := hX
  obtain ⟨ca, _, hca0, hcaSq0, herr0⟩ := hErr
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heta0 : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hden_pos : 0 < 1 - (n : Rat) * u64 := r_sub_pos hnu_lt1
  have hpowX : ratPow (1 + u64) dX ≤ ratPow (1 + u64) n :=
    ratPow_mono_of_ge_one (r_le_add_r hu0) hdX
  have hgam := one_add_pow_sub_one_le_gamma hu0 n hnu_lt1
  unfold highamGamma at hgam
  have hpow_n : ratPow (1 + u64) n ≤ 1 / (1 - (n : Rat) * u64) := by
    have heq : ((n : Rat) * u64) / (1 - (n : Rat) * u64) + 1 = 1 / (1 - (n : Rat) * u64) := by
      rw [r_div_add_one (r_ne_of_pos hden_pos), Rat.sub_eq_add_neg,
        Rat.add_comm 1 (-((n : Rat) * u64)), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    exact heq ▸ r_le_of_sub_le hgam
  have hcx_le : cX * eta64 ≤ f64ValRat etaN := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (r_tr hpowX hpow_n) (Rat.natCast_nonneg (a := n))
    have h2 := Rat.mul_le_mul_of_nonneg_right (r_tr hcX h1) heta0
    have heq : (n : Rat) * (1 / (1 - (n : Rat) * u64)) * eta64 =
        ((n : Rat) * eta64) / (1 - (n : Rat) * u64) := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_assoc, Rat.mul_comm _ eta64,
        ← Rat.mul_assoc]
    rw [heq] at h2
    exact r_tr h2 (r_tr heta_bd hctx.hetaN)
  have hna_nn : 0 ≤ normSq a := normSq_nonneg a
  have hpow_sub : ratPow (1 + u64) dX - 1 ≤ f64ValRat hctx.coeffHi :=
    r_tr (r_sub_le hpowX Rat.le_refl) (r_tr hgam hcf)
  have hmul_na := Rat.mul_le_mul_of_nonneg_right hpow_sub hna_nn
  rw [rat_abs_le_iff] at hbdX
  have h1mc_na : f64ValRat hctx.oneMcLo * normSq a ≤ f64ValRat a2 + f64ValRat etaN := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hctx.honeMc hna_nn
    rw [r_sub_mul, Rat.one_mul] at h1
    have h2 : normSq a - f64ValRat a2 ≤ f64ValRat hctx.coeffHi * normSq a + f64ValRat etaN := by
      have hneg := Rat.neg_le_neg hbdX.1
      rw [Rat.neg_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm,
        ← Rat.sub_eq_add_neg] at hneg
      exact r_tr hneg (r_add_le hmul_na hcx_le)
    have h3 : normSq a - f64ValRat hctx.coeffHi * normSq a ≤ f64ValRat a2 + f64ValRat etaN := by
      have h4 := r_le_of_sub_le h2
      rw [Rat.add_comm (f64ValRat hctx.coeffHi * normSq a + f64ValRat etaN),
        Rat.add_comm (f64ValRat hctx.coeffHi * normSq a), ← Rat.add_assoc] at h4
      exact r_sub_le_of_le_add h4
    exact r_tr h1 h3
  have hna_le_ca : normSq a ≤ ratSq (f64ValRat ca) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left h1mc_na
      (rat_div_nonneg (a := (1 : Rat)) (by decide) hctx.honeMcPos)
    have h2 : (1 / f64ValRat hctx.oneMcLo) * (f64ValRat hctx.oneMcLo * normSq a) = normSq a := by
      rw [Rat.div_def, Rat.one_mul, ← Rat.mul_assoc,
        Rat.inv_mul_cancel _ (r_ne_of_pos hctx.honeMcPos), Rat.one_mul]
    rw [h2] at h1
    have hsum_nn : 0 ≤ f64ValRat a2 + f64ValRat etaN :=
      r_tr (Rat.mul_nonneg (Rat.le_of_lt hctx.honeMcPos) hna_nn) h1mc_na
    have h3 := Rat.mul_le_mul_of_nonneg_right hctx.hinv1mc hsum_nn
    exact r_tr h1 (r_tr h3 hcaSq0)
  have herr_le : f64ValRat hctx.coeffHi * (f64ValRat ca * f64ValRat hctx.tauHi) + f64ValRat etaN ≤
      f64ValRat errHi := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hctx.hct hca0
    have hcomm : f64ValRat hctx.coeffHi * (f64ValRat ca * f64ValRat hctx.tauHi) =
        f64ValRat hctx.coeffHi * f64ValRat hctx.tauHi * f64ValRat ca := by
      rw [Rat.mul_comm (f64ValRat ca), Rat.mul_assoc]
    rw [hcomm]
    exact r_tr (r_ar h1) herr0
  exact iv_dot_norm_fma_enclosure hdS hca0 hctx.htauNN hna_le_ca hctx.htauSq hcS hbdS
    hctx.hnu hctx.hden hctx.hdenPos hctx.hcoeff hctx.hetaN herr_le hlo hhi

theorem finSum_abs_col_eq {n n' : Nat} (hn : n' = n)
    {colWs thetaWs : List (BitVec 64)} {xCol : RVec n}
    (hx : ∀ i : Fin n',
      f64ValRat (colWs.getD i.val 0#64) = xCol ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hn⟩) :
    finSum (fun i : Fin n' =>
        (f64ValRat (colWs.getD i.val 0#64) * f64ValRat (thetaWs.getD i.val 0#64)).abs) =
      finSum (fun i : Fin n => (xCol i * f64ValRat (thetaWs.getD i.val 0#64)).abs) := by
  subst hn; exact finSum_congr fun i => by rw [hx i]

theorem normSq_col_eq {n n' : Nat} (hn : n' = n)
    {colWs : List (BitVec 64)} {xCol : RVec n}
    (hx : ∀ i : Fin n',
      f64ValRat (colWs.getD i.val 0#64) = xCol ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hn⟩) :
    normSq (fun i : Fin n' => f64ValRat (colWs.getD i.val 0#64)) = normSq xCol := by
  subst hn; unfold normSq; exact finSum_congr fun i => by dsimp only; rw [hx i]

/-! ## 5. Protected Spatial Shield, CertOut Tmp Split, Column Slice & Group Accessors -/

/-- Protected opaque spatial wrapper registered with `FC.registerProtectedSpatialHead` in
`Proofs.Tactics` so `framecalc` keeps untouched heap regions collapsed to a single atom. -/
@[expose] def Shield (P : Mem 64 → Prop) : Mem 64 → Prop := P

theorem shield_intro {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : Shield P m := h
theorem shield_elim {P : Mem 64 → Prop} {m : Mem 64} (h : Shield P m) : P m := h

/-- Canonical `BwenCertOutMem` split isolating `tmp_lo` (+32) and `tmp_hi` (+40) while shielding
the remaining 7 words. -/
theorem bwenCertOutMem_split_tmp (outPtr : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem outPtr s =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi ⋆
        Shield (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
                array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords Shield
  have h1 := array64_split_at outPtr
    [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
     s.certified, s.screenedCount, s.errCode] 4 (by dsimp only [List.length]; decide)
  have h2 := array64_split_add outPtr
    [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode] 4 2
    (by dsimp only [List.length]; decide)
  rw [h1]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    array64 (outPtr + BitVec.ofNat 64 (8 * 4))
      [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode]) = _
  rw [h2]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    (array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] ⋆
     array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  have hpair : array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi) := by
    simp only [array64, sep_emp, BitVec.add_assoc]; rfl
  rw [hpair, sep_lc (array64 outPtr _), sep_assoc]

theorem bwenCertOutMem_join_tmp (outPtr : BitVec 64) (s : BwenCertOutStruct)
    (lo' hi' : BitVec 64) :
    (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
      Shield (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
              array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode])) =
      BwenCertOutMem outPtr { s with tmp_lo := lo', tmp_hi := hi' } :=
  (bwenCertOutMem_split_tmp outPtr { s with tmp_lo := lo', tmp_hi := hi' }).symm

theorem col_addr_eq {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ 1048576 := P.hn.2
  have hjM : j.toNat ≤ 1048576 := Nat.le_trans (Nat.le_of_lt hj) P.hp.2
  congr 1; apply BitVec.eq_of_toNat_eq
  have hjn : j.toNat * P.n ≤ 1048576 * 1048576 := Nat.mul_le_mul hjM hnM
  have hjn64 : j.toNat * P.n < 2 ^ 64 := Nat.lt_of_le_of_lt hjn (by decide)
  have h8jn64 : j.toNat * P.n * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hjn) (by decide)
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjn64, Nat.mod_eq_of_lt h8jn64,
    Nat.mul_comm 8, Nat.mod_eq_of_lt h8jn64]

theorem col_fit {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    j.toNat * P.n + P.n ≤ pb.xWs.length := by
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hj
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p, ← hxL] at h1
  exact h1

theorem probMem_col_slice {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  rw [col_addr_eq hVal hj]
  unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n (col_fit hVal hj)] at hm
  refine ⟨BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R, ?_⟩
  simp only [sep_assoc] at hm ⊢
  rw [sep_lc (BwenProbMem probPtr ps)] at hm
  exact hm

theorem gPtr_le_of_le (P : UnifiedProb)
    (a b : Fin ((if P.ng == 0 then 1 else P.ng) + 1)) (hab : a.val ≤ b.val) :
    P.gPtr a ≤ P.gPtr b := by
  have aux : ∀ d i : Nat, (hi : i + d < (if P.ng == 0 then 1 else P.ng) + 1) →
      P.gPtr ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hi⟩ ≤ P.gPtr ⟨i + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      have h1 : i + d < (if P.ng == 0 then 1 else P.ng) := Nat.lt_of_succ_lt_succ hi
      exact Nat.le_trans (ih i (Nat.lt_of_succ_lt hi))
        (Nat.le_of_lt (P.hgPtrMono ⟨i + d, h1⟩))
  have hsub : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have hlt : a.val + (b.val - a.val) < (if P.ng == 0 then 1 else P.ng) + 1 := by
    rw [hsub]; exact b.isLt
  have h := aux (b.val - a.val) a.val hlt
  have heq : (⟨a.val + (b.val - a.val), hlt⟩ :
      Fin ((if P.ng == 0 then 1 else P.ng) + 1)) = b := Fin.ext hsub
  rwa [heq] at h

theorem gPtr_bounds (P : UnifiedProb) (g : Nat) (hg : g < P.effNg) :
    P.g0 ⟨g, hg⟩ < P.g1 ⟨g, hg⟩ ∧ P.g1 ⟨g, hg⟩ ≤ P.p := by
  unfold UnifiedProb.g0 UnifiedProb.g1
  refine ⟨P.hgPtrMono ⟨g, hg⟩, ?_⟩
  have hle := gPtr_le_of_le P (⟨g, hg⟩ : Fin P.effNg).succ
    ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ hg
  rwa [P.hgPtrLast] at hle

theorem valid_ng_pos {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hne : ps.nGroups ≠ 0#64) : P.ng > 0 := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  cases h : P.ng with
  | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)) hne
  | succ _ => exact Nat.succ_pos _

theorem valid_effNg {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) :
    (ps.nGroups = 0#64 → (1#64 : BitVec 64).toNat = P.effNg) ∧
    (ps.nGroups ≠ 0#64 → ps.nGroups.toNat = P.effNg) := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    unfold UnifiedProb.effNg; simp [hP0]
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
    unfold UnifiedProb.effNg; simp [hneB, hPng]

theorem valid_grp_g0 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → (0#64 : BitVec 64).toNat = P.g0 ⟨g.toNat, hg⟩) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩) := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hg)
    unfold UnifiedProb.g0
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc = ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext hg0
    rw [hfin, P.hgPtr0]; rfl
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hlen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg
      exact hg
    exact ⟨hlen.symm ▸ Nat.lt_succ_of_lt hglt,
      (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
        (⟨g.toNat, hg⟩ : Fin P.effNg).castSucc⟩

theorem valid_grp_g1 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) :
    (ps.nGroups = 0#64 → ps.p.toNat = P.g1 ⟨g.toNat, hg⟩) ∧
    (ps.nGroups ≠ 0#64 →
      g.toNat + 1 < pb.gPtrWs.length ∧
      (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩) := by
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  constructor
  · intro h0
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have hg0 : g.toNat = 0 := by
      unfold UnifiedProb.effNg at hg
      simp only [hP0, beq_self_eq_true, ↓reduceIte] at hg
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hg)
    unfold UnifiedProb.g1
    have hfin : (⟨g.toNat, hg⟩ : Fin P.effNg).succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
      apply Fin.ext; unfold UnifiedProb.effNg
      simp only [hP0, beq_self_eq_true, ↓reduceIte, Fin.val_succ, hg0]
    rw [hfin, P.hgPtrLast, hPp]
  · intro hne
    have hPpos := valid_ng_pos hVal hne
    have hlen := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
    have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
    have hglt : g.toNat < P.ng := by
      unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg
      exact hg
    exact ⟨hlen.symm ▸ Nat.succ_lt_succ hglt,
      (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).1
        (⟨g.toNat, hg⟩ : Fin P.effNg).succ⟩

theorem valid_grp_lens {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {g : BitVec 64} (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hne : ps.nGroups ≠ 0#64) :
    g.toNat < P.ng ∧ g.toNat < pb.gPtrWs.length ∧ g.toNat + 1 < pb.gPtrWs.length ∧
    g.toNat < pb.gKindWs.length ∧ g.toNat < pb.gWws.length ∧
    (g + 1#64).toNat = g.toNat + 1 ∧
    (pb.gPtrWs.getD g.toNat 0#32).toNat = P.g0 ⟨g.toNat, hg⟩ ∧
    (pb.gPtrWs.getD (g.toNat + 1) 0#32).toNat = P.g1 ⟨g.toNat, hg⟩ := by
  have hPpos := valid_ng_pos hVal hne
  have hlens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos
  have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
  have hglt : g.toNat < P.ng := by
    unfold UnifiedProb.effNg at hg; simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hg
    exact hg
  have hgM : g.toNat < 1048576 := Nat.lt_of_lt_of_le hglt (Nat.le_trans P.hng P.hp.2)
  have hadd : (g + 1#64).toNat = g.toNat + 1 :=
    bv64_add1_toNat g (Nat.lt_trans (Nat.add_lt_add_right hgM 1) (by decide))
  exact ⟨hglt, hlens.1.symm ▸ Nat.lt_succ_of_lt hglt, hlens.1.symm ▸ Nat.succ_lt_succ hglt,
    hlens.2.1.symm ▸ hglt, hlens.2.2.symm ▸ hglt, hadd,
    ((valid_grp_g0 hVal hg).2 hne).2, ((valid_grp_g1 hVal hg).2 hne).2⟩

theorem probMem_view_hdr {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ F) m) :
    ∃ R', (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ Shield R') m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  refine ⟨array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ F, ?_⟩
  unfold Shield; simpa only [sep_assoc] using hm

theorem probMem_view_grp_pos {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ F) m)
    (hne : ps.nGroups ≠ 0#64) :
    ∃ R', (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆ Shield R') m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  rw [ite_eq_right hne] at hm
  let rest := array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs
  let grp := array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
    array (t := i32) ps.pGroupKind pb.gKindWs ⋆ array64 ps.pGroupW pb.gWws
  refine ⟨rest ⋆ F, ?_⟩
  unfold Shield
  have hm1 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      (rest ⋆ (grp ⋆ F))) m := by
    simpa only [rest, grp, sep_assoc] using hm
  rw [sep_lc rest grp] at hm1
  simpa only [rest, grp, sep_assoc] using hm1

/-- Frame-polymorphic WP combinator for inline `bwen_grp_start(prob, g)`. -/
theorem wp_bwen_grp_start {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (hm : (ProbMem probPtr ps pb ⋆ F) m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i64]) (g0 : BitVec 64), g0.toNat = P.g0 ⟨g.toNat, hg⟩ →
      wp Γ Q X (k (J, ()) (g0, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
           .jump Js.fst (Arg.var p.fst, ())))) m := by
  refine wp_join_same (fun (g0, ()) => g0.toNat = P.g0 ⟨g.toNat, hg⟩)
    (fun J (g0, ()) h => hk J g0 h) (fun J hJ => ?_)
  obtain ⟨_, hH⟩ := probMem_view_hdr hm
  refine head_wp_add rfl rfl (head_wp_load rfl
    (loadVal_array64_hdr (i := 2) (by dsimp only [List.length]; decide) hH)
    (head_wp_cmp_eq rfl rfl (head_wp_jnz rfl ?_ ?_)))
  · intro hbeq
    exact head_wp_jump rfl rfl (hJ (0#64, ()) ((valid_grp_g0 hVal hg).1 (beq_iff_eq.mp hbeq)))
  · intro hneq
    have hng0 : ps.nGroups ≠ 0#64 := beq_eq_false_iff_ne.mp hneq
    obtain ⟨hglt, h1, _, _, _, _, hEq, _⟩ := valid_grp_lens hVal hg hng0
    obtain ⟨_, hmP⟩ := probMem_view_grp_pos hm hng0
    have hg60 : g.toNat < 2 ^ 60 :=
      Nat.lt_of_lt_of_le hglt (Nat.le_trans P.hng (Nat.le_trans P.hp.2 (by decide)))
    have hldPtr : loadVal m i64 (probPtr + 80#64) = some ps.pGroupPtr :=
      loadVal_array64_hdr (i := 10) (by dsimp only [List.length]; decide) hH
    have hldG : loadVal m i32 (ps.pGroupPtr + g * 4#64) = some pb.gPtrWs[g.toNat] := by
      rw [addr_mul4 ps.pGroupPtr g hg60]
      simp only [sep_assoc] at hmP; rw [sep_lc (array64 probPtr _)] at hmP
      exact loadVal_array (t := i32) (by decide) h1 hmP
    refine head_wp_add rfl rfl (head_wp_load rfl hldPtr
      (head_wp_mul rfl rfl (head_wp_add rfl rfl (head_wp_load rfl hldG
        (head_wp_zext rfl (by decide) (head_wp_jump rfl rfl (hJ _ ?_)))))))
    dsimp only [vals, Arg.val]; rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 h1 rfl]
    exact hEq

/-- Frame-polymorphic WP combinator for inline `bwen_grp_end(prob, g)`. -/
theorem wp_bwen_grp_end {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    (hm : (ProbMem probPtr ps pb ⋆ F) m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i64]) (g1 : BitVec 64), g1.toNat = P.g1 ⟨g.toNat, hg⟩ →
      wp Γ Q X (k (J, ()) (g1, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 8, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.add i64) (Arg.var g, Arg.imm 1, ())) fun p =>
           .let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
           .jump Js.fst (Arg.var p.fst, ())))) m := by
  refine wp_join_same (fun (g1, ()) => g1.toNat = P.g1 ⟨g.toNat, hg⟩)
    (fun J (g1, ()) h => hk J g1 h) (fun J hJ => ?_)
  obtain ⟨_, hH⟩ := probMem_view_hdr hm
  refine head_wp_add rfl rfl (head_wp_load rfl
    (loadVal_array64_hdr (i := 2) (by dsimp only [List.length]; decide) hH)
    (head_wp_cmp_eq rfl rfl (head_wp_jnz rfl ?_ ?_)))
  · intro hbeq
    refine head_wp_add rfl rfl (head_wp_load rfl
      (loadVal_array64_hdr (i := 1) (by dsimp only [List.length]; decide) hH)
      (head_wp_jump rfl rfl (hJ (ps.p, ()) ((valid_grp_g1 hVal hg).1 (beq_iff_eq.mp hbeq)))))
  · intro hneq
    have hng0 : ps.nGroups ≠ 0#64 := beq_eq_false_iff_ne.mp hneq
    obtain ⟨hglt, _, h2, _, _, _, _, hEq⟩ := valid_grp_lens hVal hg hng0
    obtain ⟨_, hmP⟩ := probMem_view_grp_pos hm hng0
    have hg60 : g.toNat < 2 ^ 60 :=
      Nat.lt_of_lt_of_le hglt (Nat.le_trans P.hng (Nat.le_trans P.hp.2 (by decide)))
    have hldPtr : loadVal m i64 (probPtr + 80#64) = some ps.pGroupPtr :=
      loadVal_array64_hdr (i := 10) (by dsimp only [List.length]; decide) hH
    have hldG : loadVal m i32 (ps.pGroupPtr + (g + 1#64) * 4#64) = some pb.gPtrWs[g.toNat + 1] := by
      rw [addr_add1_mul4 ps.pGroupPtr g hg60]
      simp only [sep_assoc] at hmP; rw [sep_lc (array64 probPtr _)] at hmP
      exact loadVal_array (t := i32) (by decide) h2 hmP
    refine head_wp_add rfl rfl (head_wp_load rfl hldPtr
      (head_wp_add rfl rfl (head_wp_mul rfl rfl (head_wp_add rfl rfl (head_wp_load rfl hldG
        (head_wp_zext rfl (by decide) (head_wp_jump rfl rfl (hJ _ ?_))))))))
    dsimp only [vals, Arg.val]; rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 h2 rfl]
    exact hEq

/-- Frame-polymorphic WP combinator for inline `bwen_grp_kind(prob, g)`. -/
theorem wp_bwen_grp_kind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Cont [[i32]] → Tup Val [i32] → Expr Val Cont rs}
    (hm : (ProbMem probPtr ps pb ⋆ F) m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [i32]) (kd : BitVec 32), wp Γ Q X (k (J, ()) (kd, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 88, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load i32 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ())))) m := by
  refine wp_join_same_uncond (fun J (kd, ()) => hk J kd) (fun J hJ => ?_)
  obtain ⟨_, hH⟩ := probMem_view_hdr hm
  refine head_wp_add rfl rfl (head_wp_load rfl
    (loadVal_array64_hdr (i := 2) (by dsimp only [List.length]; decide) hH)
    (head_wp_cmp_eq rfl rfl (head_wp_jnz rfl ?_ ?_)))
  · intro _; exact head_wp_jump rfl rfl (hJ (0#32, ()))
  · intro hneq
    have hng0 : ps.nGroups ≠ 0#64 := beq_eq_false_iff_ne.mp hneq
    obtain ⟨hglt, _, _, h3, _, _, _, _⟩ := valid_grp_lens hVal hg hng0
    obtain ⟨_, hmP⟩ := probMem_view_grp_pos hm hng0
    have hg60 : g.toNat < 2 ^ 60 :=
      Nat.lt_of_lt_of_le hglt (Nat.le_trans P.hng (Nat.le_trans P.hp.2 (by decide)))
    have hldPtr : loadVal m i64 (probPtr + 88#64) = some ps.pGroupKind :=
      loadVal_array64_hdr (i := 11) (by dsimp only [List.length]; decide) hH
    have hldK : loadVal m i32 (ps.pGroupKind + g * 4#64) = some pb.gKindWs[g.toNat] := by
      rw [addr_mul4 ps.pGroupKind g hg60]
      simp only [sep_assoc] at hmP
      rw [sep_lc (array (t := i32) ps.pGroupPtr _), sep_lc (array64 probPtr _)] at hmP
      exact loadVal_array (t := i32) (by decide) h3 hmP
    exact head_wp_add rfl rfl (head_wp_load rfl hldPtr
      (head_wp_mul rfl rfl (head_wp_add rfl rfl (head_wp_load rfl hldK
        (head_wp_jump rfl rfl (hJ _))))))

/-- Frame-polymorphic WP combinator for inline `bwen_grp_weight(prob, g)`. -/
theorem wp_bwen_grp_weight {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Cont [[f64]] → Tup Val [f64] → Expr Val Cont rs}
    (hm : (ProbMem probPtr ps pb ⋆ F) m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J : Cont [f64]) (gw : BitVec 64), wp Γ Q X (k (J, ()) (gw, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[f64]]) (fun Js => Blocks.cons (k Js) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.fst)
          (.jump Js.fst (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 96, ())) fun p =>
           .load i64 (Arg.var p.fst) fun ld =>
           .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 8, ())) fun p =>
           .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
           .load f64 (Arg.var p.fst) fun ld =>
           .jump Js.fst (Arg.var ld, ())))) m := by
  refine wp_join_same_uncond (fun J (gw, ()) => hk J gw) (fun J hJ => ?_)
  obtain ⟨_, hH⟩ := probMem_view_hdr hm
  refine head_wp_add rfl rfl (head_wp_load rfl
    (loadVal_array64_hdr (i := 2) (by dsimp only [List.length]; decide) hH)
    (head_wp_cmp_eq rfl rfl (head_wp_jnz rfl ?_ ?_)))
  · intro _; exact head_wp_jump rfl rfl (hJ (0#64, ()))
  · intro hneq
    have hng0 : ps.nGroups ≠ 0#64 := beq_eq_false_iff_ne.mp hneq
    obtain ⟨hglt, _, _, _, h4, _, _, _⟩ := valid_grp_lens hVal hg hng0
    obtain ⟨_, hmP⟩ := probMem_view_grp_pos hm hng0
    have hg60 : g.toNat < 2 ^ 60 :=
      Nat.lt_of_lt_of_le hglt (Nat.le_trans P.hng (Nat.le_trans P.hp.2 (by decide)))
    have hldPtr : loadVal m i64 (probPtr + 96#64) = some ps.pGroupW :=
      loadVal_array64_hdr (i := 12) (by dsimp only [List.length]; decide) hH
    have hldW : loadVal m f64 (ps.pGroupW + g * 8#64) = some pb.gWws[g.toNat] := by
      rw [addr_mul8 ps.pGroupW g hg60]
      simp only [sep_assoc] at hmP
      rw [sep_lc (array (t := i32) ps.pGroupKind _), sep_lc (array (t := i32) ps.pGroupPtr _),
        sep_lc (array64 probPtr _), array64_focus ps.pGroupW pb.gWws h4, sep_assoc] at hmP
      exact loadVal_cell (t := f64) (by decide) hmP
    exact head_wp_add rfl rfl (head_wp_load rfl hldPtr
      (head_wp_mul rfl rfl (head_wp_add rfl rfl (head_wp_load rfl hldW
        (head_wp_jump rfl rfl (hJ _))))))

/-- Fused 4-accessor combinator (`g0`, `g1`, `kd`, `gw`) for any `ProbMem ⋆ F` heap. -/
theorem wp_bwen_grp_all {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr g : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {F : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Cont [[i64]] → Tup Val [i64] → Tup Cont [[i64]] → Tup Val [i64] →
      Tup Cont [[i32]] → Tup Val [i32] → Tup Cont [[f64]] → Tup Val [f64] → Expr Val Cont rs}
    (hm : (ProbMem probPtr ps pb ⋆ F) m)
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg)
    (hk : ∀ (J0 : Cont [i64]) (g0 : BitVec 64) (J1 : Cont [i64]) (g1 : BitVec 64)
      (Jk : Cont [i32]) (kd : BitVec 32) (Jw : Cont [f64]) (gw : BitVec 64),
      g0.toNat ≤ g1.toNat → g1.toNat ≤ P.p →
      wp Γ Q X (k (J0, ()) (g0, ()) (J1, ()) (g1, ()) (Jk, ()) (kd, ()) (Jw, ()) (gw, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js0 => Blocks.cons (fun p0 =>
        Expr.group (sig := [[i64]]) (fun Js1 => Blocks.cons (fun p1 =>
          Expr.group (sig := [[i32]]) (fun Jsk => Blocks.cons (fun pk =>
            Expr.group (sig := [[f64]])
              (fun Jsw => Blocks.cons (fun pw => k Js0 p0 Js1 p1 Jsk pk Jsw pw) Blocks.nil)
              (fun Js =>
                .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
                .load i64 (Arg.var p.fst) fun ld =>
                .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
                .jnz (Arg.var p.fst)
                  (.jump Js.fst (Arg.imm 0, ()))
                  (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 96, ())) fun p =>
                   .load i64 (Arg.var p.fst) fun ld =>
                   .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 8, ())) fun p =>
                   .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
                   .load f64 (Arg.var p.fst) fun ld =>
                   .jump Js.fst (Arg.var ld, ())))) Blocks.nil)
            (fun Js =>
              .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
              .load i64 (Arg.var p.fst) fun ld =>
              .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
              .jnz (Arg.var p.fst)
                (.jump Js.fst (Arg.imm 0, ()))
                (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 88, ())) fun p =>
                 .load i64 (Arg.var p.fst) fun ld =>
                 .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
                 .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
                 .load i32 (Arg.var p.fst) fun ld =>
                 .jump Js.fst (Arg.var ld, ())))) Blocks.nil)
          (fun Js =>
            .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
            .load i64 (Arg.var p.fst) fun ld =>
            .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
            .jnz (Arg.var p.fst)
              (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 8, ())) fun p =>
               .load i64 (Arg.var p.fst) fun ld =>
               .jump Js.fst (Arg.var ld, ()))
              (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
               .load i64 (Arg.var p.fst) fun ld =>
               .let_ (Op.mk (.add i64) (Arg.var g, Arg.imm 1, ())) fun p =>
               .let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
               .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
               .load i32 (Arg.var p.fst) fun ld =>
               .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
               .jump Js.fst (Arg.var p.fst, ())))) Blocks.nil)
        (fun Js =>
          .let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 16, ())) fun p =>
          .load i64 (Arg.var p.fst) fun ld =>
          .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())) fun p =>
          .jnz (Arg.var p.fst)
            (.jump Js.fst (Arg.imm 0, ()))
            (.let_ (Op.mk (.add i64) (Arg.var probPtr, Arg.imm 80, ())) fun p =>
             .load i64 (Arg.var p.fst) fun ld =>
             .let_ (Op.mk (.mul i64) (Arg.var g, Arg.imm 4, ())) fun p =>
             .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
             .load i32 (Arg.var p.fst) fun ld =>
             .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
             .jump Js.fst (Arg.var p.fst, ())))) m := by
  have hgBd := gPtr_bounds P g.toNat hg
  refine wp_bwen_grp_start hm hVal hg fun J0 g0 hg0 => ?_
  refine wp_bwen_grp_end hm hVal hg fun J1 g1 hg1 => ?_
  refine wp_bwen_grp_kind hm hVal hg fun Jk kd => ?_
  refine wp_bwen_grp_weight hm hVal hg fun Jw gw => ?_
  exact hk J0 g0 J1 g1 Jk kd Jw gw
    (hg0.symm ▸ hg1.symm ▸ Nat.le_of_lt hgBd.1) (hg1.symm ▸ hgBd.2)

end

end LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
