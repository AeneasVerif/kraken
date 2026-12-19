/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.BoundaryKit
public import LeanQbe.T.Examples.Vibesat.DetReloc.Check
public import LeanQbe.T.Examples.Vibesat.DetReloc.SolverSpec
public import LeanQbe.T.Examples.Kissat.DetReloc.PlacementHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Internal

/-!
# Vibesat 5-Region Placement Construction & Read-Back (`Vibesat.DetReloc.Placement`)

Constructs valid 5-region `Placement`s (`vibesatPlacementOfBuffers carve`) from
`(inPtr, workPtr, inLen, wlen)` satisfying `DetBuffersOk`:
- `carve = true` (`vibesatWasmCarveCond`): exact gapless partition of `[workPtr, workPtr + wlen)`
  into `R_HDR` (`3456`), `R_DATA` (`off_wasm - 3456`), `R_WASM` (`off_vm - off_wasm`), `R_VMCTX`
  (`wlen - off_vm`).
- `carve = false`: `R_HDR` (`3456`), `R_DATA` (`wlen - 3456`), plus 3-way pigeonhole disjoint
  unmapped `R_WASM` (`0` B) and `R_VMCTX` (`24` B) at `k * 2^57` (`k ∈ {1, 2, 3}`).
- Read-back lemmas: `vibesatScalarBytesEq_of_memRel`, `vibesat_extractSolverModel_eq_of_memRel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.DetReloc

private theorem nat_sub_add_eq {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  rw [Nat.add_comm]; exact Nat.sub_add_cancel h

private theorem nat_add_sub_le {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a + (b - a) ≤ c := by
  rw [nat_sub_add_eq hab]; exact hbc

private theorem nat_add_lt_of_lt_sub {a b c : Nat} (h : b < c - a) : a + b < c := by
  have hle : a ≤ c := Nat.le_of_not_lt fun hlt =>
    Nat.not_lt_zero b (Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt) ▸ h)
  exact nat_sub_add_eq hle ▸ Nat.add_lt_add_left h a

private theorem nat_le_sub_of_add_le' {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a :=
  Nat.le_sub_of_add_le (Nat.add_comm a b ▸ h)

private theorem bv64_toNat_add_ofNat {b : BitVec 64} {n : Nat} (h : b.toNat + n < 2 ^ 64) :
    (b + BitVec.ofNat 64 n).toNat = b.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n b.toNat) h), Nat.mod_eq_of_lt h]

private theorem bv64_ne_zero_of_toNat_pos {x : BitVec 64} (h : 0 < x.toNat) : x ≠ 0#64 :=
  fun h0 => Nat.ne_of_gt h (congrArg BitVec.toNat h0)

private theorem bv64_add_ne_zero {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hfit : b.toNat + n < 2 ^ 64) : b + BitVec.ofNat 64 n ≠ 0#64 :=
  bv64_ne_zero_of_toNat_pos
    (bv64_toNat_add_ofNat hfit ▸ Nat.lt_of_lt_of_le hn (Nat.le_add_left _ _))

private theorem bv64_add_aligned {b : BitVec 64} {n k m : Nat}
    (hb : b.toNat % (k * m) = 0) (hn : n % k = 0) (hfit : b.toNat + n < 2 ^ 64) :
    k ∣ (b + BitVec.ofNat 64 n).toNat := by
  rw [bv64_toNat_add_ofNat hfit]
  refine Nat.dvd_of_mod_eq_zero ?_
  have hk : b.toNat % k = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right k m) (Nat.dvd_of_mod_eq_zero hb))
  rw [Nat.add_mod, hk, hn]; exact Nat.zero_mod k

private theorem bv64_fit_sub {p : BitVec 64} {a b s : Nat} (hab : a ≤ b) (hbw : b ≤ s)
    (hfit : p.toNat + s + relocSlack < 2 ^ 64) :
    (p + BitVec.ofNat 64 a).toNat + (b - a) + relocSlack < 2 ^ 64 := by
  have ha : p.toNat + a < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hab hbw) _) (Nat.le_add_right _ _)) hfit
  rw [bv64_toNat_add_ofNat ha, Nat.add_assoc p.toNat, nat_sub_add_eq hab]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hbw _) _) hfit

private theorem bv64_loc_work {p : BitVec 64} {w baseOff len o : Nat}
    (hfit : p.toNat + w < 2 ^ 64) (hle : baseOff + len ≤ w) (ho : o < len) :
    ((p + BitVec.ofNat 64 baseOff) + BitVec.ofNat 64 o).toNat = p.toNat + baseOff + o := by
  have hbo : p.toNat + baseOff < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) hle) _) hfit
  have hsum : (p + BitVec.ofNat 64 baseOff).toNat + o < 2 ^ 64 := by
    rw [bv64_toNat_add_ofNat hbo, Nat.add_assoc]
    exact Nat.lt_trans (Nat.add_lt_add_left (Nat.add_lt_add_left ho _) _)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) hfit)
  rw [bv64_toNat_add_ofNat hsum, bv64_toNat_add_ofNat hbo]

private theorem bv64_add_sub_ofNat (p : BitVec 64) {base off : Nat} (hle : base ≤ off) :
    (p + BitVec.ofNat 64 base) + BitVec.ofNat 64 (off - base) = p + BitVec.ofNat 64 off := by
  rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, nat_sub_add_eq hle]

private theorem bv64_shift_cancel (v a b c : BitVec 64) :
    (v + ((b + c) - (a + c))) - b = v - a := by
  have hba : (b - a) + (a + c) = b + c := by rw [← BitVec.add_assoc, BitVec.sub_add_cancel]
  have h1 : (b + c) - (a + c) = b - a := by rw [← hba, BitVec.add_sub_cancel]
  have h2 : (v - a) + b = v + (b - a) := by
    have h3 : (v - a) + b + a = v + (b - a) + a := by
      rw [BitVec.add_assoc (v - a) b a, BitVec.add_comm b a, ← BitVec.add_assoc (v - a) a b,
        BitVec.sub_add_cancel, BitVec.add_assoc v (b - a) a, BitVec.sub_add_cancel]
    rw [← BitVec.add_sub_cancel ((v - a) + b) a, h3, BitVec.add_sub_cancel]
  rw [h1, ← h2, BitVec.add_sub_cancel]

private theorem lt4_cases {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ r, r < 4 → P r := by
  intro r hr
  rcases r with _ | _ | _ | _ | r
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact absurd hr (Nat.not_lt_of_le (Nat.le_add_left 4 _))

private theorem lt5_cases {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ r, r < vibesatRelocCfg.numRegions → P r := by
  intro r hr
  rcases r with _ | _ | _ | _ | _ | r
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact absurd hr (Nat.not_lt_of_le (Nat.le_add_left 5 _))

private theorem bool_and_ne_true {a b : Bool} (h : ¬((a && b) = true)) : a = false ∨ b = false := by
  cases a with
  | false => exact .inl rfl
  | true => cases b with | false => exact .inr rfl | true => exact absurd rfl h

private theorem mono_of_step {f : Nat → Nat} {n : Nat}
    (hstep : ∀ i, i < n → f i ≤ f (i + 1)) : ∀ {i j}, i ≤ j → j ≤ n → f i ≤ f j := by
  intro i j hij
  induction hij with
  | refl => intro _; exact Nat.le_refl _
  | @step m _ ih => intro hm; exact Nat.le_trans (ih (Nat.le_of_succ_le hm)) (hstep m hm)

private theorem interval_disj_ne {a b l₁ l₂ o₁ o₂ : Nat}
    (h : l₁ = 0 ∨ l₂ = 0 ∨ a + l₁ ≤ b ∨ b + l₂ ≤ a)
    (ho₁ : o₁ < l₁) (ho₂ : o₂ < l₂) : a + o₁ ≠ b + o₂ := by
  rcases h with rfl | rfl | hle | hle
  · exact absurd ho₁ (Nat.not_lt_zero _)
  · exact absurd ho₂ (Nat.not_lt_zero _)
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho₁ a)
      (Nat.le_trans hle (Nat.le_add_right b o₂)))
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho₂ b)
      (Nat.le_trans hle (Nat.le_add_right a o₁)))

private theorem band_disj_ne {base lo₁ hi₁ lo₂ o₁ o₂ : Nat}
    (hsep : hi₁ ≤ lo₂) (h1 : lo₁ + o₁ < hi₁) : base + lo₁ + o₁ ≠ base + lo₂ + o₂ := by
  rw [Nat.add_assoc, Nat.add_assoc]; intro heq
  exact Nat.not_lt_of_le (Nat.le_trans hsep (Nat.le_add_right lo₂ o₂))
    (Nat.add_left_cancel heq ▸ h1)

private def DisjPair (ρ : Placement) (a b : Nat) : Prop :=
  ∀ {o1 o2}, o1 < ρ.size a → o2 < ρ.size b →
    (ρ.base a + BitVec.ofNat 64 o1).toNat = (ρ.base b + BitVec.ofNat 64 o2).toNat → False

private theorem disjoint_of_lt5 {ρ : Placement}
    (h : ∀ {a b}, a < b → b < 5 → DisjPair ρ a b) :
    ∀ r1 < vibesatRelocCfg.numRegions, ∀ r2 < vibesatRelocCfg.numRegions, r1 ≠ r2 →
      ∀ p, inRegion ρ r1 p → inRegion ρ r2 p → False := by
  intro r1 hr1 r2 hr2 hne _ ⟨o1, ho1, hp1⟩ ⟨o2, ho2, hp2⟩
  have heq := congrArg BitVec.toNat (hp1.symm.trans hp2)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h hlt hr2 ho1 ho2 heq
  · exact h hlt hr1 ho2 ho1 heq.symm

private theorem work_len_le64 {p : BitVec 64} {w : Nat} (h : p.toNat + w + 2 ^ 40 < 2 ^ 64) :
    w ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) h)

@[expose] public section

/-! ## 1. Pure Scalar Wasm Carve Condition (`vibesatWasmCarveCond`) -/

/-- Wasm linear-memory size (`mem_bytes`) chosen by `vibesat_solve_bytes` for aligned `wlen`:
`(wlen / 4) & ~65535`, clamped to `[524288, 16777216]`. -/
def vibesatWasmBytes (wlen : Nat) : Nat :=
  min 16777216 (max 524288 (((wlen / 4) / 65536) * 65536))

/-- Offset of `wasm_mem` inside `[workPtr, workPtr + wlen)` when carving succeeds. -/
def vibesatWasmMemOff (wlen : Nat) : Nat :=
  ((vibesatVmBaseOff wlen - vibesatWasmBytes wlen) / 16) * 16

/-- Exact 100%-scalar predicate matching the Wasm carving check in `vibesat_solve_bytes` when
`workPtr % 64 = 0` (`pad = 0`, `avail = wlen`). -/
def vibesatWasmCarveCond (cnfBytes : List UInt8) (wlen : Nat) : Prop :=
  1048576 ≤ wlen ∧
  68992 + vibesatWasmBytes wlen < vibesatVmBaseOff wlen ∧
  68992 ≤ vibesatWasmMemOff wlen ∧
  vibesatWasmMemOff wlen + vibesatWasmBytes wlen ≤ vibesatVmBaseOff wlen ∧
  ∃ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) ∧
    Kissat.Spec.Internal.fullFixedBytes mv ≤ vibesatWasmMemOff wlen - 2304 ∧
    nc * 40 + 136 ≤ (vibesatWasmMemOff wlen - 2304) - Kissat.Spec.Internal.fullFixedBytes mv

theorem vibesatWasmBytes_bounds (wlen : Nat) :
    524288 ≤ vibesatWasmBytes wlen ∧ vibesatWasmBytes wlen ≤ 16777216 := by
  unfold vibesatWasmBytes
  exact ⟨Nat.le_min.mpr ⟨by decide, Nat.le_max_left _ _⟩, Nat.min_le_left _ _⟩

theorem vibesatVmBaseOff_bounds {wlen : Nat} (h : 1048576 ≤ wlen) :
    3456 ≤ vibesatVmBaseOff wlen ∧
    wlen - 63 ≤ vibesatVmBaseOff wlen ∧
    vibesatVmBaseOff wlen + 32 ≤ wlen ∧
    vibesatVmBaseOff wlen % 32 = 0 := by
  unfold vibesatVmBaseOff
  have h32 : 32 ≤ wlen := Nat.le_trans (by decide : 32 ≤ 1048576) h
  have hdiv : ((wlen - 32) / 32) * 32 + (wlen - 32) % 32 = wlen - 32 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (wlen - 32) 32
  have hr_le : (wlen - 32) % 32 ≤ 31 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hle_sub : ((wlen - 32) / 32) * 32 ≤ wlen - 32 :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdiv)
  have h63 : wlen - 63 ≤ ((wlen - 32) / 32) * 32 := by
    rw [show (63 : Nat) = 32 + 31 from rfl, ← Nat.sub_sub]
    exact Nat.sub_le_of_le_add (Nat.le_trans (Nat.le_of_eq hdiv.symm) (Nat.add_le_add_left hr_le _))
  refine ⟨Nat.le_trans (by decide : 3456 ≤ 1048576 - 63)
      (Nat.le_trans (Nat.sub_le_sub_right h 63) h63),
    h63, Nat.sub_add_cancel h32 ▸ Nat.add_le_add_right hle_sub 32, Nat.mul_mod_left _ 32⟩

theorem vibesatWasmMemOff_mod16 (wlen : Nat) :
    vibesatWasmMemOff wlen % 16 = 0 := by
  unfold vibesatWasmMemOff; exact Nat.mul_mod_left _ 16

/-! ## 2. 3-Way Pigeonhole Non-Carve Dummy Base & `vibesatPlacementOfBuffers` -/

/-- Decidable check that interval `[a, a + 64)` is disjoint from `[p, p + len)`. -/
def slotDisjoint (a : Nat) (p : BitVec 64) (len : Nat) : Bool :=
  len == 0 || a + 64 ≤ p.toNat || p.toNat + len ≤ a

/-- Explicit 3-way pigeonhole dummy base (`1 * 2^57`, `2 * 2^57`, or `3 * 2^57`) disjoint from both
`[inPtr, +inLen)` and `[workPtr, +wlen)` whenever `inLen + wlen < 2^56`. -/
def noncarveDummyBase (inPtr workPtr : BitVec 64) (inLen wlen : Nat) : BitVec 64 :=
  let b1 := 1 * 2 ^ 57
  let b2 := 2 * 2 ^ 57
  let b3 := 3 * 2 ^ 57
  if slotDisjoint b1 inPtr inLen && slotDisjoint b1 workPtr wlen then BitVec.ofNat 64 b1
  else if slotDisjoint b2 inPtr inLen && slotDisjoint b2 workPtr wlen then BitVec.ofNat 64 b2
  else BitVec.ofNat 64 b3

private theorem slotDisjoint_false_pair {a b len : Nat} {p : BitVec 64}
    (hlen : len < 2 ^ 56) (hgap : a + 64 + 2 ^ 56 ≤ b) :
    ¬(slotDisjoint a p len = false ∧ slotDisjoint b p len = false) := by
  intro ⟨ha, hb⟩
  simp only [slotDisjoint, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at ha hb
  exact Nat.not_lt_of_le hgap (Nat.lt_trans hb.2 (Nat.add_lt_add ha.1.2 hlen))

private theorem slotDisjoint_ne {a len o₁ o₂ : Nat} {p : BitVec 64}
    (hd : slotDisjoint a p len = true) (ho₁ : o₁ < len) (ho₂ : o₂ < 64) :
    p.toNat + o₁ ≠ a + o₂ := by
  simp only [slotDisjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
  rcases hd with (h0 | hle) | hle
  · exact absurd ho₁ (h0 ▸ Nat.not_lt_zero _)
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho₂ a)
      (Nat.le_trans hle (Nat.le_add_right p.toNat o₁)))
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho₁ p.toNat)
      (Nat.le_trans hle (Nat.le_add_right a o₂)))

private theorem noncarveDummyBase_spec {inPtr workPtr : BitVec 64} {inLen wlen : Nat}
    (h56 : inLen + wlen < 2 ^ 56) :
    let d := noncarveDummyBase inPtr workPtr inLen wlen
    (d.toNat = 1 * 2 ^ 57 ∨ d.toNat = 2 * 2 ^ 57 ∨ d.toNat = 3 * 2 ^ 57) ∧
    slotDisjoint d.toNat inPtr inLen = true ∧
    slotDisjoint d.toNat workPtr wlen = true := by
  have hin56 : inLen < 2 ^ 56 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h56
  have hw56 : wlen < 2 ^ 56 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h56
  dsimp only [noncarveDummyBase]
  by_cases hc1 : (slotDisjoint (1 * 2 ^ 57) inPtr inLen &&
      slotDisjoint (1 * 2 ^ 57) workPtr wlen) = true
  · simp only [hc1, ↓reduceIte]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
    exact ⟨.inl rfl, (Bool.and_eq_true _ _ |>.mp hc1).1, (Bool.and_eq_true _ _ |>.mp hc1).2⟩
  · by_cases hc2 : (slotDisjoint (2 * 2 ^ 57) inPtr inLen &&
        slotDisjoint (2 * 2 ^ 57) workPtr wlen) = true
    · simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
      exact ⟨.inr (.inl rfl), (Bool.and_eq_true _ _ |>.mp hc2).1,
        (Bool.and_eq_true _ _ |>.mp hc2).2⟩
    · simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
      have hc1f := bool_and_ne_true hc1
      have hc2f := bool_and_ne_true hc2
      refine ⟨.inr (.inr rfl), ?_, ?_⟩
      · cases h : slotDisjoint (3 * 2 ^ 57) inPtr inLen with
        | true => rfl
        | false =>
          rcases hc1f with h1i | h1w
          · exact False.elim (slotDisjoint_false_pair hin56 (by decide) ⟨h1i, h⟩)
          · rcases hc2f with h2i | h2w
            · exact False.elim (slotDisjoint_false_pair hin56 (by decide) ⟨h2i, h⟩)
            · exact False.elim (slotDisjoint_false_pair hw56 (by decide) ⟨h1w, h2w⟩)
      · cases h : slotDisjoint (3 * 2 ^ 57) workPtr wlen with
        | true => rfl
        | false =>
          rcases hc1f with h1i | h1w
          · rcases hc2f with h2i | h2w
            · exact False.elim (slotDisjoint_false_pair hin56 (by decide) ⟨h1i, h2i⟩)
            · exact False.elim (slotDisjoint_false_pair hw56 (by decide) ⟨h2w, h⟩)
          · exact False.elim (slotDisjoint_false_pair hw56 (by decide) ⟨h1w, h⟩)

/-- Canonical 5-region Vibesat `Placement` parameterized by `carve : Bool`. -/
def vibesatPlacementOfBuffers (carve : Bool) (inPtr workPtr : BitVec 64)
    (inLen wlen : Nat) : Placement where
  base
    | 0 => inPtr
    | 1 => workPtr
    | 2 => workPtr + 3456#64
    | 3 => if carve then workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)
           else noncarveDummyBase inPtr workPtr inLen wlen
    | _ => if carve then workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)
           else noncarveDummyBase inPtr workPtr inLen wlen + 32#64
  size
    | 0 => inLen
    | 1 => 3456
    | 2 => if carve then vibesatWasmMemOff wlen - 3456 else wlen - 3456
    | 3 => if carve then vibesatVmBaseOff wlen - vibesatWasmMemOff wlen else 0
    | _ => if carve then wlen - vibesatVmBaseOff wlen else 24

/-- Side condition tying `carve = true` to clean partition arithmetic (`3456 ≤ off_wasm ≤ off_vm`
and `1048576 ≤ wlen`). -/
def VibesatCarveShape (carve : Bool) (wlen : Nat) : Prop :=
  3456 ≤ wlen ∧
  (carve = true →
    1048576 ≤ wlen ∧
    3456 ≤ vibesatWasmMemOff wlen ∧
    vibesatWasmMemOff wlen ≤ vibesatVmBaseOff wlen)

end

public section

theorem vibesatCarveShape_of_cond {cnfBytes : List UInt8} {wlen : Nat}
    (hc : vibesatWasmCarveCond cnfBytes wlen) : VibesatCarveShape true wlen :=
  ⟨Nat.le_trans (by decide : 3456 ≤ 1048576) hc.1, fun _ =>
    ⟨hc.1, Nat.le_trans (by decide : 3456 ≤ 68992) hc.2.2.1,
      Nat.le_trans (Nat.le_add_right _ _) hc.2.2.2.1⟩⟩

theorem vibesatPlacementOfBuffers_sameSize (carve : Bool)
    (inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64) (inLen wlen : Nat) :
    ∀ r < vibesatRelocCfg.numRegions,
      (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen).size r =
        (vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ inLen wlen).size r :=
  Det.BoundaryKit.placement_size_eq_5 vibesatRelocCfg_numRegions rfl rfl rfl rfl rfl

private theorem vibesat_totalRegionSize {carve : Bool} (inPtr workPtr : BitVec 64)
    {inLen wlen : Nat} (hsh : VibesatCarveShape carve wlen) :
    totalRegionSize vibesatRelocCfg (vibesatPlacementOfBuffers carve inPtr workPtr inLen wlen) =
      if carve then inLen + wlen else inLen + wlen + 24 := by
  have hrange : List.range vibesatRelocCfg.numRegions = [0, 1, 2, 3, 4] := rfl
  simp only [totalRegionSize, hrange, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  cases carve
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change inLen + (3456 + ((wlen - 3456) + (0 + (24 + 0)))) = inLen + wlen + 24
    rw [Nat.add_zero, ← Nat.add_assoc 3456, nat_sub_add_eq hsh.1, ← Nat.add_assoc]
  · simp only [↓reduceIte]
    have hs := hsh.2 rfl
    have hvm_le : vibesatVmBaseOff wlen ≤ wlen :=
      Nat.le_trans (Nat.le_add_right _ 32) (vibesatVmBaseOff_bounds hs.1).2.2.1
    change inLen + (3456 + ((vibesatWasmMemOff wlen - 3456) +
      ((vibesatVmBaseOff wlen - vibesatWasmMemOff wlen) + ((wlen - vibesatVmBaseOff wlen) + 0)))) =
      inLen + wlen
    rw [Nat.add_zero, ← Nat.add_assoc 3456, nat_sub_add_eq hs.2.1,
      ← Nat.add_assoc (vibesatWasmMemOff wlen), nat_sub_add_eq hs.2.2, nat_sub_add_eq hvm_le]

theorem vibesatPlacementOfBuffers_valid {carve : Bool} {inPtr workPtr : BitVec 64}
    {inLen wlen : Nat} (hbuf : DetBuffersFit inPtr workPtr inLen wlen)
    (hdj : DisjointBytes inPtr inLen workPtr wlen) (hsh : VibesatCarveShape carve wlen) :
    ValidPlacement vibesatRelocCfg (vibesatPlacementOfBuffers carve inPtr workPtr inLen wlen) := by
  have hfit_in := hbuf.inHeadroom
  have hfit_w := hbuf.workHeadroom
  have hfit_in0 : inPtr.toNat + inLen < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit_in
  have hfit_w0 : workPtr.toNat + wlen < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit_w
  have hfit_w_le : ∀ {n}, n ≤ wlen → workPtr.toNat + n < 2 ^ 64 := fun hn =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hn _) hfit_w0
  have hw3456 := hsh.1
  have hwp64 := hbuf.workAlign64
  have hloc_in : ∀ {o : Nat}, o < inLen → (inPtr + BitVec.ofNat 64 o).toNat = inPtr.toNat + o :=
    fun ho => bv64_toNat_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left ho _) hfit_in0)
  have hloc1 : ∀ {o : Nat}, o < 3456 → (workPtr + BitVec.ofNat 64 o).toNat = workPtr.toNat + o :=
    fun ho => bv64_toNat_add_ofNat (hfit_w_le (Nat.le_of_lt (Nat.lt_of_lt_of_le ho hw3456)))
  have hfit1 : workPtr.toNat + 3456 + relocSlack < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hw3456 _) _) hfit_w
  have hnn2 : workPtr + 3456#64 ≠ 0#64 := bv64_add_ne_zero (by decide) (hfit_w_le hw3456)
  have hal2 : 64 ∣ (workPtr + 3456#64).toNat :=
    bv64_add_aligned (m := 1) hwp64 (by decide) (hfit_w_le hw3456)
  cases carve
  · have hds := noncarveDummyBase_spec (inPtr := inPtr) (workPtr := workPtr) hbuf.tot56
    let d := noncarveDummyBase inPtr workPtr inLen wlen
    have hd_val := hds.1
    have hd_pos : 0 < d.toNat := by rcases hd_val with h | h | h <;> rw [h] <;> decide
    have hrs : relocSlack = 2 ^ 40 := rfl
    have hd_fit : d.toNat + 64 + relocSlack < 2 ^ 64 := by
      rcases hd_val with h | h | h <;> rw [h, hrs] <;> decide
    have hd_fit0 : d.toNat + 64 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hd_fit
    have hd32_lt : d.toNat + 32 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 32 ≤ 64) _) hd_fit0
    refine
      { nonnull := lt5_cases hbuf.inNe0 hbuf.workNe0 hnn2
          (bv64_ne_zero_of_toNat_pos hd_pos) (bv64_add_ne_zero (by decide) hd32_lt)
        alignBound := lt5_cases (by decide) (by decide) (by decide) (by decide) (by decide)
        aligned := lt5_cases (Nat.one_dvd _) (Nat.dvd_of_mod_eq_zero hwp64) hal2
          (by change 16 ∣ d.toNat
              exact Nat.dvd_of_mod_eq_zero (by rcases hd_val with h | h | h <;> rw [h] <;> decide))
          (by change 32 ∣ (d + 32#64).toNat; rw [bv64_toNat_add_ofNat hd32_lt]
              exact Nat.dvd_of_mod_eq_zero (by rcases hd_val with h | h | h <;> rw [h] <;> decide))
        structSize := lt5_cases (fun _ h => nomatch h)
          (fun _ h => by cases h; change fullM6HdrDesc.size ≤ 3456; decide)
          (fun _ h => nomatch h) (fun _ h => nomatch h)
          (fun _ h => by cases h; change vmCtxDesc.size ≤ 24; decide)
        fits := lt5_cases hfit_in hfit1 (bv64_fit_sub hw3456 (Nat.le_refl _) hfit_w)
          (Nat.lt_of_le_of_lt
            (Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le 64) _) _) hd_fit)
          (bv64_fit_sub (a := 32) (b := 56) (by decide) (by decide) hd_fit)
        totalSize := by
          change totalRegionSize vibesatRelocCfg _ < 2 ^ 61
          rw [vibesat_totalRegionSize inPtr workPtr hsh]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hbuf.tot56 24) (by decide)
        disjoint := disjoint_of_lt5 fun {a b} hab hb {o1 o2} ho1 ho2 heq => by
          have hloc2 : ∀ {o}, o < wlen - 3456 →
              ((workPtr + 3456#64) + BitVec.ofNat 64 o).toNat = workPtr.toNat + 3456 + o :=
            bv64_loc_work hfit_w0 (nat_add_sub_le hw3456 (Nat.le_refl _))
          have hloc4 : ∀ {o}, o < 24 →
              ((d + 32#64) + BitVec.ofNat 64 o).toNat = d.toNat + (32 + o) ∧ 32 + o < 64 :=
            fun ho => ⟨Nat.add_assoc d.toNat 32 _ ▸
                bv64_loc_work hd_fit0 (by decide : 32 + 24 ≤ 64) ho,
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho 32) (by decide)⟩
          rcases b with _ | _ | _ | _ | _ | b
          · exact absurd hab (Nat.not_lt_zero _)
          · rcases a with _ | a
            · exact interval_disj_ne hdj ho1 (Nat.lt_of_lt_of_le ho2 hw3456)
                ((hloc_in ho1).symm.trans (heq.trans (hloc1 ho2)))
            · exact absurd hab (Nat.not_lt_of_le (Nat.le_add_left 1 _))
          · rcases a with _ | _ | a
            · exact interval_disj_ne hdj ho1 (nat_add_lt_of_lt_sub ho2)
                ((hloc_in ho1).symm.trans (heq.trans ((hloc2 ho2).trans (Nat.add_assoc _ _ _))))
            · exact band_disj_ne (lo₁ := 0) (hi₁ := 3456) (Nat.le_refl _)
                (by rw [Nat.zero_add]; exact ho1)
                (by rw [Nat.add_zero]; exact (hloc1 ho1).symm.trans (heq.trans (hloc2 ho2)))
            · exact absurd hab (Nat.not_lt_of_le (Nat.le_add_left 2 _))
          · exact absurd ho2 (Nat.not_lt_zero _)
          · obtain ⟨hp4, h32o⟩ := hloc4 ho2
            rcases a with _ | _ | _ | _ | a
            · exact slotDisjoint_ne hds.2.1 ho1 h32o ((hloc_in ho1).symm.trans (heq.trans hp4))
            · exact slotDisjoint_ne hds.2.2 (Nat.lt_of_lt_of_le ho1 hw3456) h32o
                ((hloc1 ho1).symm.trans (heq.trans hp4))
            · exact slotDisjoint_ne hds.2.2 (nat_add_lt_of_lt_sub ho1) h32o
                (((Nat.add_assoc _ _ _).symm.trans (hloc2 ho1).symm).trans (heq.trans hp4))
            · exact absurd ho1 (Nat.not_lt_zero _)
            · exact absurd hab (Nat.not_lt_of_le (Nat.le_add_left 4 _))
          · exact absurd hb (Nat.not_lt_of_le (Nat.le_add_left 5 _)) }
  · have hs := hsh.2 rfl
    have hvm := vibesatVmBaseOff_bounds hs.1
    have hvm_le : vibesatVmBaseOff wlen ≤ wlen := Nat.le_trans (Nat.le_add_right _ 32) hvm.2.2.1
    have hwasm_le : vibesatWasmMemOff wlen ≤ wlen := Nat.le_trans hs.2.2 hvm_le
    refine
      { nonnull := lt5_cases hbuf.inNe0 hbuf.workNe0 hnn2
          (bv64_add_ne_zero (Nat.lt_of_lt_of_le (by decide) hs.2.1) (hfit_w_le hwasm_le))
          (bv64_add_ne_zero (Nat.lt_of_lt_of_le (by decide) hvm.1) (hfit_w_le hvm_le))
        alignBound := lt5_cases (by decide) (by decide) (by decide) (by decide) (by decide)
        aligned := lt5_cases (Nat.one_dvd _) (Nat.dvd_of_mod_eq_zero hwp64) hal2
          (bv64_add_aligned (m := 4) hwp64 (vibesatWasmMemOff_mod16 wlen) (hfit_w_le hwasm_le))
          (bv64_add_aligned (m := 2) hwp64 hvm.2.2.2 (hfit_w_le hvm_le))
        structSize := lt5_cases (fun _ h => nomatch h)
          (fun _ h => by cases h; change fullM6HdrDesc.size ≤ 3456; decide)
          (fun _ h => nomatch h) (fun _ h => nomatch h)
          (fun _ h => by
            cases h; exact Nat.le_trans (by decide : vmCtxDesc.size ≤ 32)
              (nat_le_sub_of_add_le' hvm.2.2.1))
        fits := lt5_cases hfit_in hfit1 (bv64_fit_sub hs.2.1 hwasm_le hfit_w)
          (bv64_fit_sub hs.2.2 hvm_le hfit_w) (bv64_fit_sub hvm_le (Nat.le_refl _) hfit_w)
        totalSize := by
          change totalRegionSize vibesatRelocCfg _ < 2 ^ 61
          rw [vibesat_totalRegionSize inPtr workPtr hsh]
          exact Nat.lt_trans hbuf.tot56 (by decide)
        disjoint := disjoint_of_lt5 fun {a b} hab hb {o1 o2} ho1 ho2 heq => by
          let g : Nat → Nat := fun x =>
            Nat.casesOn x 0 fun x => Nat.casesOn x 3456 fun x =>
              Nat.casesOn x (vibesatWasmMemOff wlen) fun x =>
                Nat.casesOn x (vibesatVmBaseOff wlen) fun _ => wlen
          have hg_mono : ∀ {i j}, i ≤ j → j ≤ 4 → g i ≤ g j :=
            mono_of_step (lt4_cases (Nat.zero_le _) hs.2.1 hs.2.2 hvm_le)
          have hg_spec : ∀ k, k < 4 → ∀ {o},
              o < (vibesatPlacementOfBuffers true inPtr workPtr inLen wlen).size (k + 1) →
              ((vibesatPlacementOfBuffers true inPtr workPtr inLen wlen).base (k + 1) +
                BitVec.ofNat 64 o).toNat = workPtr.toNat + g k + o ∧ g k + o < g (k + 1) :=
            lt4_cases
              (fun ho => ⟨by rw [Nat.add_zero]; exact hloc1 ho,
                by change 0 + _ < 3456; rw [Nat.zero_add]; exact ho⟩)
              (fun ho => ⟨bv64_loc_work hfit_w0 (nat_add_sub_le hs.2.1 hwasm_le) ho,
                nat_add_lt_of_lt_sub ho⟩)
              (fun ho => ⟨bv64_loc_work hfit_w0 (nat_add_sub_le hs.2.2 hvm_le) ho,
                nat_add_lt_of_lt_sub ho⟩)
              (fun ho => ⟨bv64_loc_work hfit_w0 (nat_add_sub_le hvm_le (Nat.le_refl _)) ho,
                nat_add_lt_of_lt_sub ho⟩)
          rcases b with _ | k2
          · exact absurd hab (Nat.not_lt_zero _)
          · have hk2 : k2 < 4 := Nat.lt_of_succ_lt_succ hb
            obtain ⟨hp2, hlt2⟩ := hg_spec k2 hk2 ho2
            rcases a with _ | k1
            · exact interval_disj_ne hdj ho1
                (Nat.lt_of_lt_of_le hlt2 (hg_mono (Nat.succ_le_of_lt hk2) (Nat.le_refl 4)))
                ((hloc_in ho1).symm.trans (heq.trans (hp2.trans (Nat.add_assoc _ _ _))))
            · have hk12 : k1 < k2 := Nat.lt_of_succ_lt_succ hab
              obtain ⟨hp1, hlt1⟩ := hg_spec k1 (Nat.lt_trans hk12 hk2) ho1
              exact band_disj_ne (hg_mono (Nat.succ_le_of_lt hk12) (Nat.le_of_lt hk2)) hlt1
                (hp1.symm.trans (heq.trans hp2)) }

theorem vibesatPlacementOfBuffers_relocMidFit {carve : Bool} {inPtr workPtr : BitVec 64}
    {inLen wlen : Nat} (hbuf : DetBuffersFit inPtr workPtr inLen wlen)
    (hsh : VibesatCarveShape carve wlen) :
    RelocMidFit vibesatRelocCfg (vibesatPlacementOfBuffers carve inPtr workPtr inLen wlen) := by
  have hsum := vibesat_totalRegionSize (inLen := inLen) inPtr workPtr hsh
  have hA := vibesatRelocCfg_maxAlignLog2
  have hN : vibesatRelocCfg.numRegions = 5 := rfl
  have hrs : relocSlack = 2 ^ 40 := rfl
  have hs_le : totalRegionSize vibesatRelocCfg
      (vibesatPlacementOfBuffers carve inPtr workPtr inLen wlen) ≤ 2 ^ 56 + 24 := by
    rw [hsum]
    cases carve
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.add_le_add_right (Nat.le_of_lt hbuf.tot56) 24
    · simp only [↓reduceIte]
      exact Nat.le_trans (Nat.le_of_lt hbuf.tot56) (Nat.le_add_right _ _)
  dsimp only [RelocMidFit]
  rw [hA, hN, hrs]
  refine ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hs_le _) _) (by decide),
    ?_⟩
  have hlhs := Nat.mul_le_mul_left (4 * 5 * 5 + 3 * 5)
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.div_le_div_right (c := 64) hs_le) 2))
  have hrhs := Nat.div_le_div_right (c := 64)
    (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left hs_le (2 ^ 64)) (2 ^ 40)) 1)
  exact Nat.lt_of_le_of_lt hlhs (Nat.lt_of_lt_of_le (by decide) hrhs)

theorem vibesatPlacementOfBuffers_scalRel_regCap {carve : Bool}
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64} {inLen wlen : Nat}
    (hbuf : DetBuffersFit inPtr₁ workPtr₁ inLen wlen) :
    ScalRel vibesatRelocCfg
      (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen)
      (vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ inLen wlen)
      (.regCap 0 0) i64 (BitVec.ofNat 64 inLen) := by
  have hilt : inLen < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbuf.tot56) (by decide)
  have hvn : (BitVec.ofNat 64 inLen).toNat = inLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hilt]
  simp only [ScalRel, hvn]
  exact ⟨vibesat_lt_numRegions (by decide), Nat.zero_le _, Nat.le_refl _⟩

theorem vibesatPlacementOfBuffers_scalRel_baseCap1 {carve : Bool}
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64} {inLen wlen kissatAvail : Nat}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ inLen wlen)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ inLen wlen)
    (hsh : VibesatCarveShape carve wlen) (hav_le : kissatAvail ≤ wlen) :
    ScalRel vibesatRelocCfg
      (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen)
      (vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ inLen wlen)
      (.baseCap 1 0) i64 (BitVec.ofNat 64 kissatAvail) := by
  have hlt : kissatAvail < 2 ^ 56 :=
    Nat.lt_of_le_of_lt hav_le (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbuf₁.tot56)
  have hvn : (BitVec.ofNat 64 kissatAvail).toNat = kissatAvail := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
  have hsum := vibesat_totalRegionSize (inLen := inLen) inPtr₁ workPtr₁ hsh
  have h1rs : 1 ≤ relocSlack := by decide
  simp only [ScalRel, hvn, hsum]
  refine ⟨vibesat_lt_numRegions (by decide), Nat.zero_le _, ?_, ?_, ?_⟩
  · cases carve
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans hav_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    · simp only [↓reduceIte]
      exact Nat.le_trans hav_le (Nat.le_add_left _ _)
  · exact Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add_left hav_le _) h1rs) hbuf₁.workHeadroom
  · exact Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add_left hav_le _) h1rs) hbuf₂.workHeadroom

/-! ## 3. Canonical Read-Back (`vibesatScalarBytesEq`, `extractSolverModel`) -/

private theorem vibesat_isScalarByte_1_iff {off : Nat} (h3456 : off < 3456) :
    vibesatRelocCfg.isScalarByte 1 off = true ↔ isKissatScalarOff off = true := by
  have h1 : vibesatRelocCfg.struct? 1 = kissatRelocCfg.struct? 1 := rfl
  have h2 : vibesatRelocCfg.isScalarByte 1 off = kissatRelocCfg.isScalarByte 1 off := by
    simp only [RelocCfg.isScalarByte, h1]
  rw [h2]; exact kissat_isScalarByte_iff h3456

private theorem vibesat_isScalarByte_4 {off : Nat} (h8 : 8 ≤ off) :
    vibesatRelocCfg.isScalarByte 4 off = true := by
  unfold RelocCfg.isScalarByte StructDesc.isScalarByte StructDesc.isScalarSlot
  have h4 : vibesatRelocCfg.struct? 4 = some vmCtxDesc := rfl
  rw [h4]; dsimp only
  by_cases hlt : off < vmCtxDesc.size
  · simp only [hlt, ↓reduceIte]
    have h24 : off < 24 := hlt
    have hq : off / 8 ≠ 0 := Nat.ne_of_gt (Nat.div_pos h8 (by decide))
    unfold vmCtxDesc vmCtxPtrCells StructDesc.slotKind
    have h8lt : 8 * (off / 8) + 8 ≤ 24 :=
      Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul (n := 8) (k := 3) h24))
    simp only [h8lt, ↓reduceIte]
    rw [Trie.find?_insert_ne Trie.empty (i := 0) (j := off / 8) (CellKind.ptr 3 true) hq,
      Trie.find?_empty]
    rfl
  · simp only [hlt, ↓reduceIte]

theorem vibesatScalarBytesEq_of_memRel {carve : Bool}
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64} {inLen wlen : Nat}
    {wOut₁ wOut₂ : List UInt8} {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ inLen wlen)
    (_hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ inLen wlen)
    (hsh : VibesatCarveShape carve wlen)
    (hl1 : wOut₁.length = wlen) (hl2 : wOut₂.length = wlen)
    (hm : MemRel vibesatRelocCfg
      (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen)
      (vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ inLen wlen) m₁ m₂)
    (hw1 : (bytes workPtr₁ wOut₁ ⋆ R₁) m₁) (hw2 : (bytes workPtr₂ wOut₂ ⋆ R₂) m₂) :
    vibesatScalarBytesEq wOut₁ wOut₂ := by
  have hfit : wlen ≤ 2 ^ 64 := work_len_le64 hbuf₁.workHeadroom
  refine ⟨hl1.trans hl2.symm, fun off hoff hsc => ?_⟩
  have hoff_w : off < wlen := hl1 ▸ hoff
  have hoff2 : off < wOut₂.length := hl2.symm ▸ hoff_w
  rw [List.getElem?_eq_getElem hoff,
    ← LeanQbe.T.DetGrind.bytesAt_get?_of_sep (hl1 ▸ hfit) hw1 hoff,
    List.getElem?_eq_getElem hoff2,
    ← LeanQbe.T.DetGrind.bytesAt_get?_of_sep (hl2 ▸ hfit) hw2 hoff2]
  have hk_sc : isKissatScalarOff off = true :=
    (Bool.and_eq_true _ _ |>.mp (by unfold isVibesatScalarOff at hsc; exact hsc)).1
  by_cases h3 : off < 3456
  · exact hm.scalarBytes 1 (vibesat_lt_numRegions (by decide)) off h3
      ((vibesat_isScalarByte_1_iff h3).mpr hk_sc)
  · have h3ge : 3456 ≤ off := Nat.le_of_not_lt h3
    cases carve
    · rw [← bv64_add_sub_ofNat workPtr₁ h3ge, ← bv64_add_sub_ofNat workPtr₂ h3ge]
      exact hm.scalarBytes 2 (vibesat_lt_numRegions (by decide)) (off - 3456)
        (Nat.sub_lt_sub_right h3ge hoff_w) rfl
    · have hs := hsh.2 rfl
      by_cases h_wasm : off < vibesatWasmMemOff wlen
      · rw [← bv64_add_sub_ofNat workPtr₁ h3ge, ← bv64_add_sub_ofNat workPtr₂ h3ge]
        exact hm.scalarBytes 2 (vibesat_lt_numRegions (by decide)) (off - 3456)
          (Nat.sub_lt_sub_right h3ge h_wasm) rfl
      · have hwge : vibesatWasmMemOff wlen ≤ off := Nat.le_of_not_lt h_wasm
        by_cases h_vm : off < vibesatVmBaseOff wlen
        · rw [← bv64_add_sub_ofNat workPtr₁ hwge, ← bv64_add_sub_ofNat workPtr₂ hwge]
          exact hm.scalarBytes 3 (vibesat_lt_numRegions (by decide)) (off - vibesatWasmMemOff wlen)
            (Nat.sub_lt_sub_right hwge h_vm) rfl
        · have hvmge : vibesatVmBaseOff wlen ≤ off := Nat.le_of_not_lt h_vm
          have h_ge8 : vibesatVmBaseOff wlen + 8 ≤ off := Nat.le_of_not_lt fun hlt8 => by
            unfold isVibesatScalarOff at hsc; rw [hl1] at hsc
            have hband : (1048576 ≤ wlen && vibesatVmBaseOff wlen ≤ off &&
                off < vibesatVmBaseOff wlen + 8) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hs.1, hvmge⟩, hlt8⟩
            rw [hband] at hsc; simp only [Bool.not_true, Bool.and_false] at hsc
            exact Bool.noConfusion hsc
          rw [← bv64_add_sub_ofNat workPtr₁ hvmge, ← bv64_add_sub_ofNat workPtr₂ hvmge]
          exact hm.scalarBytes 4 (vibesat_lt_numRegions (by decide)) (off - vibesatVmBaseOff wlen)
            (Nat.sub_lt_sub_right hvmge hoff_w)
            (vibesat_isScalarByte_4 (nat_le_sub_of_add_le' h_ge8))

theorem vibesat_extractSolverModel_eq_of_memRel {carve : Bool}
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64} {inLen wlen : Nat}
    {wOut₁ wOut₂ : List UInt8} {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ inLen wlen)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ inLen wlen)
    (hsh : VibesatCarveShape carve wlen)
    (hl1 : wOut₁.length = wlen) (hl2 : wOut₂.length = wlen)
    (hm : MemRel vibesatRelocCfg
      (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen)
      (vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ inLen wlen) m₁ m₂)
    (hw1 : (bytes workPtr₁ wOut₁ ⋆ R₁) m₁) (hw2 : (bytes workPtr₂ wOut₂ ⋆ R₂) m₂)
    (hvals_ge : 3456 ≤ (readU64LE wOut₁ 2368 - workPtr₁).toNat)
    (hvals_hi : (readU64LE wOut₁ 2368 - workPtr₁).toNat + 2 * (readU64LE wOut₁ 2304).toNat ≤
      if carve then vibesatWasmMemOff wlen else wlen) :
    extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂ := by
  have hw3456 := hsh.1
  have hvmo_le : (if carve then vibesatWasmMemOff wlen else wlen) ≤ wlen := by
    cases hcarve : carve
    · exact Nat.le_refl _
    · have hs := hsh.2 hcarve
      exact Nat.le_trans hs.2.2 (Nat.le_trans (Nat.le_add_right _ 32)
        (vibesatVmBaseOff_bounds hs.1).2.2.1)
  have hfit1 : wOut₁.length ≤ 2 ^ 64 := hl1.symm ▸ work_len_le64 hbuf₁.workHeadroom
  have hfit2 : wOut₂.length ≤ 2 ^ 64 := hl2.symm ▸ work_len_le64 hbuf₂.workHeadroom
  have hmv : readU64LE wOut₁ 2304 = readU64LE wOut₂ 2304 := by
    apply readU64LE_congr; intro k hk
    have hk3456 : 2304 + k < 3456 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk 2304) (by decide)
    have hk1 : 2304 + k < wOut₁.length := hl1.symm ▸ Nat.lt_of_lt_of_le hk3456 hw3456
    have hk2 : 2304 + k < wOut₂.length := hl2.symm ▸ Nat.lt_of_lt_of_le hk3456 hw3456
    have hsc1 : vibesatRelocCfg.isScalarByte 1 (2304 + k) = true := by
      rw [vibesat_isScalarByte_1_iff hk3456]; unfold isKissatScalarOff
      have hdiv0 : (2304 + k - 2304) / 8 = 0 := by
        rw [Nat.add_sub_cancel_left]; exact Nat.div_eq_of_lt hk
      simp only [Nat.le_add_right 2304 k, hk3456, decide_true, Bool.and_self, hdiv0]; decide
    rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
    exact ((LeanQbe.T.DetGrind.bytesAt_get?_of_sep hfit1 hw1 hk1).symm.trans
      (hm.scalarBytes 1 (vibesat_lt_numRegions (by decide)) (2304 + k) hk3456 hsc1)).trans
      (LeanQbe.T.DetGrind.bytesAt_get?_of_sep hfit2 hw2 hk2)
  have h2376 : 2368 + 8 ≤ wlen := Nat.le_trans (by decide : 2368 + 8 ≤ 3456) hw3456
  obtain ⟨vp1, hlv1, hv1_eq⟩ := readU64LE_eq_loadVal hfit1 hw1 (hl1.symm ▸ h2376)
  obtain ⟨vp2, hlv2, hv2_eq⟩ := readU64LE_eq_loadVal hfit2 hw2 (hl2.symm ▸ h2376)
  have hsk296 : fullM6HdrDesc.slotKind 296 = .ptr 2 false := by decide
  have hvrel := hm.ptrSlots 1 (vibesat_lt_numRegions (by decide)) fullM6HdrDesc rfl 296
    (by rw [hsk296]; decide) vp1 vp2 hlv1 hlv2
  rw [hsk296] at hvrel
  have hvp_shift : vp2 - workPtr₂ = vp1 - workPtr₁ := by
    rcases hvrel with ⟨_, hv2⟩
    dsimp only [Placement.delta, vibesatPlacementOfBuffers] at hv2
    rw [hv2]; exact bv64_shift_cancel vp1 workPtr₁ workPtr₂ 3456#64
  unfold extractSolverModel; dsimp only; rw [hmv, hv1_eq, hv2_eq, hvp_shift]
  let base := (vp1 - workPtr₁).toNat
  let n := 2 * (readU64LE wOut₂ 2304).toNat
  have hlen_ext : (wOut₁.extract base (base + n)).length =
      (wOut₂.extract base (base + n)).length := by
    simp only [List.extract, List.length_take, List.length_drop, hl1, hl2]
  apply List.ext_getElem?; intro k
  by_cases hk : k < (wOut₁.extract base (base + n)).length
  · rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hlen_ext ▸ hk)]
    simp only [List.extract, List.getElem_take, List.getElem_drop]
    have hk' := hk
    simp only [List.extract, List.length_take, List.length_drop, Nat.add_sub_cancel_left] at hk'
    have hge : 3456 ≤ base + k := Nat.le_trans
      (by change 3456 ≤ (vp1 - workPtr₁).toNat; rw [← hv1_eq]; exact hvals_ge)
      (Nat.le_add_right _ k)
    rw [hv1_eq, hmv] at hvals_hi
    have hlt_b : base + k < if carve then vibesatWasmMemOff wlen else wlen :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hk' (Nat.min_le_left _ _)) _)
        hvals_hi
    have hoff_w : base + k < wlen := Nat.lt_of_lt_of_le hlt_b hvmo_le
    have hsub2 : base + k - 3456 <
        (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ inLen wlen).size 2 := by
      cases hcarve : carve <;> rw [hcarve] at hlt_b <;>
        exact Nat.sub_lt_sub_right hge hlt_b
    have hm_eq := hm.scalarBytes 2 (vibesat_lt_numRegions (by decide)) (base + k - 3456) hsub2 rfl
    change m₁.get? ((workPtr₁ + 3456#64) + BitVec.ofNat 64 (base + k - 3456)) =
      m₂.get? ((workPtr₂ + 3456#64) + BitVec.ofNat 64 (base + k - 3456)) at hm_eq
    rw [bv64_add_sub_ofNat workPtr₁ hge, bv64_add_sub_ofNat workPtr₂ hge] at hm_eq
    exact ((LeanQbe.T.DetGrind.bytesAt_get?_of_sep hfit1 hw1 (hl1.symm ▸ hoff_w)).symm.trans
      hm_eq).trans (LeanQbe.T.DetGrind.bytesAt_get?_of_sep hfit2 hw2 (hl2.symm ▸ hoff_w))
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk),
      List.getElem?_eq_none (Nat.le_of_not_lt (hlen_ext ▸ hk))]

/-- Extend Kissat's canonical `canonWorkInit` to Vibesat's 5-region `MemRel` (writing
`vm[0] = ρ.base 3` at `vibesatVmBaseOff w.length` when `carve = true`). -/
@[expose] def vibesatCanonWorkInit (carve : Bool) (ρ : Placement) (w : List UInt8) : List UInt8 :=
  let wk := canonWorkInit ρ w
  if carve then writeU64Slot wk (vibesatVmBaseOff w.length) (ρ.base 3) else wk

theorem vibesatCanonWorkInit_length (carve : Bool) (ρ : Placement) (w : List UInt8) :
    (vibesatCanonWorkInit carve ρ w).length = w.length := by
  unfold vibesatCanonWorkInit
  cases carve
  · exact canonWorkInit_length ρ w
  · simp only [↓reduceIte, writeU64Slot, List.length_mapIdx, canonWorkInit_length]

end

end LeanQbe.T.Examples.Vibesat.DetReloc
