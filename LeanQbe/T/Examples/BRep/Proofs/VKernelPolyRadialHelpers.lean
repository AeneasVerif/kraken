/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Spec.VKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyFrameKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Tier-1 Radial Pinch-Edge Pure Mathematical, Permutation, Sort, & Involution Helpers

Pure lemmas supporting `VKernelPolyRadialWp.lean`:
* Bounded-normal (`|p| ≤ 2^18`) exact `Int` equivalence for `vkPolyRadialCrossBv`,
  `vkPolyRadialHalfBv`, and `vkPolyRadialCmpBv` (zero `i64` overflow).
* Non-twin preservation, insertion-sort permutation & strict-order invariants,
  Loop-4 BWD→CCW-next FWD twin involution, and `vkPolyRadialIncident` / fast-path /
  pinch-path outer-loop invariant steps for `brep_vk_pair_twins_radial`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Addressing & Bounded-Normal Exact `Int` Equivalence (`|p| ≤ 2^18`) -/

public theorem rd_mul_stride (base idx s : BitVec 64) :
    base + idx * s = base + BitVec.ofNat 64 (s.toNat * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

public theorem rd_off_add (base idx s o : BitVec 64) :
    base + idx * s + o = base + BitVec.ofNat 64 (s.toNat * idx.toNat + o.toNat) := by
  rw [rd_mul_stride, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_add_mod]

public theorem rd_load_arr {R : Mem 64 → Prop} {p : BitVec 64} {ws : List (BitVec 64)}
    {m : Mem 64} (i : Nat) (hi : i < ws.length) (hm : (array64 p ws ⋆ R) m) :
    loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (ws.getD i 0#64) := by
  have h0 := vkPoly_array64_load hm hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

public theorem rd_load_stride8 {p idx : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : idx.toNat < ws.length) (hm : (array64 p ws ⋆ R) m) :
    loadVal m i64 (p + idx * 8#64) = some (ws.getD idx.toNat 0#64) := by
  rw [rd_mul_stride]; exact rd_load_arr idx.toNat hi hm

public theorem rd_load_he_off {hPtr : BitVec 64} (idx : BitVec 64) {heWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (off : Nat) (hi : 6 * idx.toNat + off < heWs.length)
    (hm : (array64 hPtr heWs ⋆ R) m) :
    loadVal m i64 (hPtr + idx * 48 + BitVec.ofNat 64 (8 * off)) =
      some (heWs.getD (6 * idx.toNat + off) 0#64) := by
  have h0 := rd_load_arr (6 * idx.toNat + off) hi hm
  have hEq : hPtr + idx * 48 + BitVec.ofNat 64 (8 * off) =
      hPtr + BitVec.ofNat 64 (8 * (6 * idx.toNat + off)) := by
    rw [rd_off_add]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    show (48 * idx.toNat + (8 * off) % 2 ^ 64) % 2 ^ 64 = (8 * (6 * idx.toNat + off)) % 2 ^ 64
    omega
  rwa [hEq]

public theorem rd_load_he0 {hPtr : BitVec 64} (idx : BitVec 64) {heWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : 6 * idx.toNat < heWs.length)
    (hm : (array64 hPtr heWs ⋆ R) m) :
    loadVal m i64 (hPtr + idx * 48) = some (heWs.getD (6 * idx.toNat) 0#64) := by
  have h0 := rd_load_arr (6 * idx.toNat) hi hm
  have hEq : hPtr + idx * 48 = hPtr + BitVec.ofNat 64 (8 * (6 * idx.toNat)) := by
    rw [rd_mul_stride]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    show (48 * idx.toNat) % 2 ^ 64 = (8 * (6 * idx.toNat)) % 2 ^ 64; congr 1; omega
  rwa [hEq]

public theorem rd_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

public theorem rd_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem rd_int_bmod64 {x : Int} (hLo : -(2 ^ 63 : Int) ≤ x) (hHi : x < 2 ^ 63) :
    x.bmod (2 ^ 64) = x := by
  unfold Int.bmod; dsimp only
  have hM : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [hM]; omega

private theorem rd_int_abs_mul_le {a b : Int}
    (ha1 : -(2 ^ 18 : Int) ≤ a) (ha2 : a ≤ 2 ^ 18)
    (hb1 : -(2 ^ 18 : Int) ≤ b) (hb2 : b ≤ 2 ^ 18) :
    -(2 ^ 36 : Int) ≤ a * b ∧ a * b ≤ 2 ^ 36 := by
  have ha : a.natAbs ≤ 2 ^ 18 := by omega
  have hb : b.natAbs ≤ 2 ^ 18 := by omega
  have hm : (a * b).natAbs ≤ 2 ^ 36 := by
    rw [Int.natAbs_mul]
    calc a.natAbs * b.natAbs ≤ 2 ^ 18 * 2 ^ 18 := Nat.mul_le_mul ha hb
      _ = 2 ^ 36 := by decide
  omega

private theorem rd_bv64_toInt_mul_b18 {a b : BitVec 64}
    (ha1 : -(2 ^ 18 : Int) ≤ a.toInt) (ha2 : a.toInt ≤ 2 ^ 18)
    (hb1 : -(2 ^ 18 : Int) ≤ b.toInt) (hb2 : b.toInt ≤ 2 ^ 18) :
    (a * b).toInt = a.toInt * b.toInt := by
  have ⟨h1, h2⟩ := rd_int_abs_mul_le ha1 ha2 hb1 hb2
  rw [BitVec.toInt_mul]; exact rd_int_bmod64 (by omega) (by omega)

private theorem rd_bv64_toInt_cross2 {a b c d : BitVec 64}
    (ha1 : -(2 ^ 18 : Int) ≤ a.toInt) (ha2 : a.toInt ≤ 2 ^ 18)
    (hb1 : -(2 ^ 18 : Int) ≤ b.toInt) (hb2 : b.toInt ≤ 2 ^ 18)
    (hc1 : -(2 ^ 18 : Int) ≤ c.toInt) (hc2 : c.toInt ≤ 2 ^ 18)
    (hd1 : -(2 ^ 18 : Int) ≤ d.toInt) (hd2 : d.toInt ≤ 2 ^ 18) :
    (a * b - c * d).toInt = a.toInt * b.toInt - c.toInt * d.toInt ∧
    -(2 ^ 37 : Int) ≤ (a * b - c * d).toInt ∧ (a * b - c * d).toInt ≤ 2 ^ 37 := by
  have hab := rd_bv64_toInt_mul_b18 ha1 ha2 hb1 hb2
  have hcd := rd_bv64_toInt_mul_b18 hc1 hc2 hd1 hd2
  have ⟨h1, h2⟩ := rd_int_abs_mul_le ha1 ha2 hb1 hb2
  have ⟨h3, h4⟩ := rd_int_abs_mul_le hc1 hc2 hd1 hd2
  have hSub : (a * b - c * d).toInt = a.toInt * b.toInt - c.toInt * d.toInt := by
    rw [BitVec.toInt_sub, hab, hcd]; exact rd_int_bmod64 (by omega) (by omega)
  exact ⟨hSub, by omega, by omega⟩

private theorem rd_bv64_toInt_neg_b37 {x : BitVec 64}
    (h1 : -(2 ^ 37 : Int) ≤ x.toInt) (h2 : x.toInt ≤ 2 ^ 37) :
    (0#64 - x).toInt = -x.toInt := by
  rw [BitVec.toInt_sub, show (0#64 : BitVec 64).toInt = 0 from rfl, Int.zero_sub]
  exact rd_int_bmod64 (by omega) (by omega)

private theorem rd_bv64_toInt_dot3 {ax ay az bx by_ bz : BitVec 64}
    (hax1 : -(2 ^ 18 : Int) ≤ ax.toInt) (hax2 : ax.toInt ≤ 2 ^ 18)
    (hay1 : -(2 ^ 18 : Int) ≤ ay.toInt) (hay2 : ay.toInt ≤ 2 ^ 18)
    (haz1 : -(2 ^ 18 : Int) ≤ az.toInt) (haz2 : az.toInt ≤ 2 ^ 18)
    (hbx1 : -(2 ^ 18 : Int) ≤ bx.toInt) (hbx2 : bx.toInt ≤ 2 ^ 18)
    (hby1 : -(2 ^ 18 : Int) ≤ by_.toInt) (hby2 : by_.toInt ≤ 2 ^ 18)
    (hbz1 : -(2 ^ 18 : Int) ≤ bz.toInt) (hbz2 : bz.toInt ≤ 2 ^ 18) :
    (ax * bx + ay * by_ + az * bz).toInt =
      ax.toInt * bx.toInt + ay.toInt * by_.toInt + az.toInt * bz.toInt := by
  have hx := rd_bv64_toInt_mul_b18 hax1 hax2 hbx1 hbx2
  have hy := rd_bv64_toInt_mul_b18 hay1 hay2 hby1 hby2
  have hz := rd_bv64_toInt_mul_b18 haz1 haz2 hbz1 hbz2
  have ⟨hx1, hx2⟩ := rd_int_abs_mul_le hax1 hax2 hbx1 hbx2
  have ⟨hy1, hy2⟩ := rd_int_abs_mul_le hay1 hay2 hby1 hby2
  have ⟨hz1, hz2⟩ := rd_int_abs_mul_le haz1 haz2 hbz1 hbz2
  have hxy : (ax * bx + ay * by_).toInt = ax.toInt * bx.toInt + ay.toInt * by_.toInt := by
    rw [BitVec.toInt_add, hx, hy]; exact rd_int_bmod64 (by omega) (by omega)
  rw [BitVec.toInt_add, hxy, hz]; exact rd_int_bmod64 (by omega) (by omega)

private theorem rd_and1_ne0_iff_mod2 (e : BitVec 64) :
    (e &&& 1#64) ≠ 0#64 ↔ e.toNat % 2 = 1 := by
  have hMod : (e &&& 1#64).toNat = e.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  constructor
  · intro hne
    have : (e &&& 1#64).toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
    omega
  · intro h1 hz
    have h0 := congrArg BitVec.toNat hz
    rw [hMod] at h0; change e.toNat % 2 = 0 at h0; omega

public theorem vkPolyRadialCrossBv_eq_int (ax ay az bx by_ bz ecode : BitVec 64)
    (hax1 : -(2 ^ 18 : Int) ≤ ax.toInt) (hax2 : ax.toInt ≤ 2 ^ 18)
    (hay1 : -(2 ^ 18 : Int) ≤ ay.toInt) (hay2 : ay.toInt ≤ 2 ^ 18)
    (haz1 : -(2 ^ 18 : Int) ≤ az.toInt) (haz2 : az.toInt ≤ 2 ^ 18)
    (hbx1 : -(2 ^ 18 : Int) ≤ bx.toInt) (hbx2 : bx.toInt ≤ 2 ^ 18)
    (hby1 : -(2 ^ 18 : Int) ≤ by_.toInt) (hby2 : by_.toInt ≤ 2 ^ 18)
    (hbz1 : -(2 ^ 18 : Int) ≤ bz.toInt) (hbz2 : bz.toInt ≤ 2 ^ 18) :
    (vkPolyRadialCrossBv ax ay az bx by_ bz ecode).toInt =
      vkPolyRadialCrossInt ax.toInt ay.toInt az.toInt bx.toInt by_.toInt bz.toInt ecode.toNat := by
  unfold vkPolyRadialCrossBv vkPolyRadialCrossInt
  have h1 := rd_bv64_toInt_cross2 hay1 hay2 hbz1 hbz2 haz1 haz2 hby1 hby2
  have h2 := rd_bv64_toInt_cross2 haz1 haz2 hbx1 hbx2 hax1 hax2 hbz1 hbz2
  have h3 := rd_bv64_toInt_cross2 hax1 hax2 hby1 hby2 hay1 hay2 hbx1 hbx2
  have hOdd := rd_and1_ne0_iff_mod2 ecode
  by_cases he2 : ecode.toNat < 2
  · simp only [he2, ↓reduceIte]
    split
    · rename_i hne
      simp only [hOdd.mp hne, ↓reduceIte]; rw [rd_bv64_toInt_neg_b37 h1.2.1 h1.2.2, h1.1]
    · rename_i heq; have h0 : ¬(ecode.toNat % 2 = 1) := fun h => heq (hOdd.mpr h)
      simp only [h0, ↓reduceIte]; exact h1.1
  · by_cases he4 : ecode.toNat < 4
    · simp only [he2, he4, ↓reduceIte]
      split
      · rename_i hne
        simp only [hOdd.mp hne, ↓reduceIte]; rw [rd_bv64_toInt_neg_b37 h2.2.1 h2.2.2, h2.1]
      · rename_i heq; have h0 : ¬(ecode.toNat % 2 = 1) := fun h => heq (hOdd.mpr h)
        simp only [h0, ↓reduceIte]; exact h2.1
    · simp only [he2, he4, ↓reduceIte]
      split
      · rename_i hne
        simp only [hOdd.mp hne, ↓reduceIte]; rw [rd_bv64_toInt_neg_b37 h3.2.1 h3.2.2, h3.1]
      · rename_i heq; have h0 : ¬(ecode.toNat % 2 = 1) := fun h => heq (hOdd.mpr h)
        simp only [h0, ↓reduceIte]; exact h3.1

#assert_std3 vkPolyRadialCrossBv_eq_int

public theorem vkPolyRadialHalfBv_eq_int (m0x m0y m0z mx my mz ecode : BitVec 64)
    (hm0x1 : -(2 ^ 18 : Int) ≤ m0x.toInt) (hm0x2 : m0x.toInt ≤ 2 ^ 18)
    (hm0y1 : -(2 ^ 18 : Int) ≤ m0y.toInt) (hm0y2 : m0y.toInt ≤ 2 ^ 18)
    (hm0z1 : -(2 ^ 18 : Int) ≤ m0z.toInt) (hm0z2 : m0z.toInt ≤ 2 ^ 18)
    (hmx1 : -(2 ^ 18 : Int) ≤ mx.toInt) (hmx2 : mx.toInt ≤ 2 ^ 18)
    (hmy1 : -(2 ^ 18 : Int) ≤ my.toInt) (hmy2 : my.toInt ≤ 2 ^ 18)
    (hmz1 : -(2 ^ 18 : Int) ≤ mz.toInt) (hmz2 : mz.toInt ≤ 2 ^ 18) :
    (vkPolyRadialHalfBv m0x m0y m0z mx my mz ecode).toNat =
      vkPolyRadialHalfInt m0x.toInt m0y.toInt m0z.toInt mx.toInt my.toInt mz.toInt ecode.toNat := by
  unfold vkPolyRadialHalfBv vkPolyRadialHalfInt
  have hc := vkPolyRadialCrossBv_eq_int m0x m0y m0z mx my mz ecode
    hm0x1 hm0x2 hm0y1 hm0y2 hm0z1 hm0z2 hmx1 hmx2 hmy1 hmy2 hmz1 hmz2
  have hd := rd_bv64_toInt_dot3 hm0x1 hm0x2 hm0y1 hm0y2 hm0z1 hm0z2 hmx1 hmx2 hmy1 hmy2 hmz1 hmz2
  have hc0 : (vkPolyRadialCrossBv m0x m0y m0z mx my mz ecode = 0#64) ↔
      vkPolyRadialCrossInt m0x.toInt m0y.toInt m0z.toInt mx.toInt my.toInt mz.toInt ecode.toNat =
        0 := by
    rw [← hc]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toInt_eq h
  simp only [hc, hd, hc0]
  split <;> rfl

#assert_std3 vkPolyRadialHalfBv_eq_int

public theorem vkPolyRadialCmpBv_eq_int
    (m0x m0y m0z max may maz mbx mby mbz ecode : BitVec 64)
    (hm0x1 : -(2 ^ 18 : Int) ≤ m0x.toInt) (hm0x2 : m0x.toInt ≤ 2 ^ 18)
    (hm0y1 : -(2 ^ 18 : Int) ≤ m0y.toInt) (hm0y2 : m0y.toInt ≤ 2 ^ 18)
    (hm0z1 : -(2 ^ 18 : Int) ≤ m0z.toInt) (hm0z2 : m0z.toInt ≤ 2 ^ 18)
    (hax1 : -(2 ^ 18 : Int) ≤ max.toInt) (hax2 : max.toInt ≤ 2 ^ 18)
    (hay1 : -(2 ^ 18 : Int) ≤ may.toInt) (hay2 : may.toInt ≤ 2 ^ 18)
    (haz1 : -(2 ^ 18 : Int) ≤ maz.toInt) (haz2 : maz.toInt ≤ 2 ^ 18)
    (hbx1 : -(2 ^ 18 : Int) ≤ mbx.toInt) (hbx2 : mbx.toInt ≤ 2 ^ 18)
    (hby1 : -(2 ^ 18 : Int) ≤ mby.toInt) (hby2 : mby.toInt ≤ 2 ^ 18)
    (hbz1 : -(2 ^ 18 : Int) ≤ mbz.toInt) (hbz2 : mbz.toInt ≤ 2 ^ 18) :
    (vkPolyRadialCmpBv m0x m0y m0z max may maz mbx mby mbz ecode).toInt =
      vkPolyRadialCmpInt m0x.toInt m0y.toInt m0z.toInt max.toInt may.toInt maz.toInt
        mbx.toInt mby.toInt mbz.toInt ecode.toNat := by
  unfold vkPolyRadialCmpBv vkPolyRadialCmpInt
  have hha := vkPolyRadialHalfBv_eq_int m0x m0y m0z max may maz ecode
    hm0x1 hm0x2 hm0y1 hm0y2 hm0z1 hm0z2 hax1 hax2 hay1 hay2 haz1 haz2
  have hhb := vkPolyRadialHalfBv_eq_int m0x m0y m0z mbx mby mbz ecode
    hm0x1 hm0x2 hm0y1 hm0y2 hm0z1 hm0z2 hbx1 hbx2 hby1 hby2 hbz1 hbz2
  have hcab := vkPolyRadialCrossBv_eq_int max may maz mbx mby mbz ecode
    hax1 hax2 hay1 hay2 haz1 haz2 hbx1 hbx2 hby1 hby2 hbz1 hbz2
  simp only [hha, hhb, hcab]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

#assert_std3 vkPolyRadialCmpBv_eq_int

/-! ## 2. Non-Twin Preservation, Permutation, & Insertion-Sort Invariant Lemmas -/

public theorem rd_he_pres_refl (ws : List (BitVec 64)) (nh : Nat) :
    VkPolyHeNonTwinPreserved ws ws nh := fun _ _ _ => rfl

public theorem rd_he_pres_trans {w1 w2 w3 : List (BitVec 64)} {nh : Nat}
    (hL : w1.length = w2.length)
    (h12 : VkPolyHeNonTwinPreserved w1 w2 nh) (h23 : VkPolyHeNonTwinPreserved w2 w3 nh) :
    VkPolyHeNonTwinPreserved w1 w3 nh := fun i hi hNot =>
  (h23 i (hL ▸ hi) hNot).trans (h12 i hi hNot)

public theorem rd_he_set_twin_nonTwin {ws : List (BitVec 64)} {idx nh : Nat} (val : BitVec 64)
    (hIdx : idx < nh) : VkPolyHeNonTwinPreserved ws (ws.set (6 * idx + 2) val) nh :=
  fun _ _ hNot => vkPoly_getD_set_ne ws (Ne.symm (hNot idx hIdx)) val

private theorem rd_he_pres_field {w0 w1 : List (BitVec 64)} {nh h off : Nat}
    (hPr : VkPolyHeNonTwinPreserved w0 w1 nh) (hL : 6 * h + off < w0.length)
    (hOff : off < 6) (hNe2 : off ≠ 2) :
    w1.getD (6 * h + off) 0#64 = w0.getD (6 * h + off) 0#64 :=
  hPr (6 * h + off) hL (fun _ _ => by omega)

public theorem rd_he_pres_v0 {w0 w1 : List (BitVec 64)} {nh h : Nat}
    (hPr : VkPolyHeNonTwinPreserved w0 w1 nh) (hL : 6 * h < w0.length) :
    w1.getD (6 * h) 0#64 = w0.getD (6 * h) 0#64 :=
  rd_he_pres_field (off := 0) hPr hL (by decide) (by decide)

public theorem rd_he_pres_v1 {w0 w1 : List (BitVec 64)} {nh h : Nat}
    (hPr : VkPolyHeNonTwinPreserved w0 w1 nh) (hL : 6 * h + 1 < w0.length) :
    w1.getD (6 * h + 1) 0#64 = w0.getD (6 * h + 1) 0#64 :=
  rd_he_pres_field (off := 1) hPr hL (by decide) (by decide)

public theorem rd_he_pres_lid {w0 w1 : List (BitVec 64)} {nh h : Nat}
    (hPr : VkPolyHeNonTwinPreserved w0 w1 nh) (hL : 6 * h + 5 < w0.length) :
    w1.getD (6 * h + 5) 0#64 = w0.getD (6 * h + 5) 0#64 :=
  rd_he_pres_field (off := 5) hPr hL (by decide) (by decide)

public theorem rd_getD_eq_getElem {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0#64 = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

public theorem rd_getD_take {xs : List (BitVec 64)} {n i : Nat} (hi : i < n)
    (hn : n ≤ xs.length) : (xs.take n).getD i 0#64 = xs.getD i 0#64 := by
  have hLen : (xs.take n).length = n := by simp [Nat.min_eq_left hn]
  rw [rd_getD_eq_getElem (by omega), rd_getD_eq_getElem (by omega), List.getElem_take]

public theorem rd_mem_take_of_lt {xs : List (BitVec 64)} {n i : Nat} (hi : i < n)
    (hn : n ≤ xs.length) : xs.getD i 0#64 ∈ xs.take n := by
  have hLen : (xs.take n).length = n := by simp [Nat.min_eq_left hn]
  rw [← rd_getD_take hi hn, rd_getD_eq_getElem (by omega)]
  exact List.getElem_mem (by omega)

public theorem rd_set_self_getD {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    xs.set i (xs.getD i 0#64) = xs := by
  rw [rd_getD_eq_getElem hi]; exact List.set_getElem_self hi

public theorem rd_perm_take_set_swap {xs : List (BitVec 64)} {cnt pos : Nat} {key : BitVec 64}
    (hPos1 : 1 ≤ pos) (hPosLt : pos < cnt) (hCnt : cnt ≤ xs.length) :
    let pv := xs.getD (pos - 1) 0#64
    List.Perm (((xs.set pos pv).set (pos - 1) key).take cnt) ((xs.set pos key).take cnt) := by
  intro pv
  let L := xs.take (pos - 1)
  let R := (xs.take cnt).drop (pos + 1)
  have hL : L.length = pos - 1 := by simp [L]; omega
  have hR : R.length = cnt - (pos + 1) := by simp [R]; omega
  have hLHS : ((xs.set pos pv).set (pos - 1) key).take cnt = L ++ ([key, pv] ++ R) := by
    apply List.ext_getElem (by simp [L, R]; omega)
    intro i hi1 hi2
    have hi : i < cnt := by simp at hi1; omega
    rw [List.getElem_take, List.getElem_set]
    by_cases h1 : pos - 1 = i
    · subst h1; simp [hL]
    · simp only [h1, ↓reduceIte, List.getElem_set]
      by_cases h2 : pos = i
      · subst h2
        rw [List.getElem_append_right (by omega : L.length ≤ pos)]
        have hSub : pos - L.length = 1 := by omega
        simp [hSub]
      · simp only [h2, ↓reduceIte]
        by_cases hlt : i < pos - 1
        · rw [List.getElem_append_left (by omega : i < L.length)]; simp [L]
        · have hgt : pos < i := by omega
          have hL2 : ([key, pv] : List (BitVec 64)).length ≤ i - L.length := by simp; omega
          rw [List.getElem_append_right (by omega : L.length ≤ i), List.getElem_append_right hL2]
          simp only [List.length_cons, List.length_nil, R, List.getElem_drop, List.getElem_take]
          congr 1; omega
  have hRHS : (xs.set pos key).take cnt = L ++ ([pv, key] ++ R) := by
    apply List.ext_getElem (by simp [L, R]; omega)
    intro i hi1 hi2
    have hi : i < cnt := by simp at hi1; omega
    rw [List.getElem_take, List.getElem_set]
    by_cases h2 : pos = i
    · subst h2; simp only [↓reduceIte]
      rw [List.getElem_append_right (by omega : L.length ≤ pos)]
      have hSub : pos - L.length = 1 := by omega
      simp [hSub]
    · simp only [h2, ↓reduceIte]
      by_cases h1 : i = pos - 1
      · subst h1
        rw [List.getElem_append_right (by omega : L.length ≤ pos - 1)]
        have hSub : pos - 1 - L.length = 0 := by omega
        simp only [hSub]
        exact (rd_getD_eq_getElem (by omega)).symm
      · by_cases hlt : i < pos - 1
        · rw [List.getElem_append_left (by omega : i < L.length)]; simp [L]
        · have hgt : pos < i := by omega
          have hL2 : ([pv, key] : List (BitVec 64)).length ≤ i - L.length := by simp; omega
          rw [List.getElem_append_right (by omega : L.length ≤ i), List.getElem_append_right hL2]
          simp only [List.length_cons, List.length_nil, R, List.getElem_drop, List.getElem_take]
          congr 1; omega
  rw [hLHS, hRHS]
  exact List.Perm.append_left L (List.Perm.swap pv key R)

private theorem rd_nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, List.Nodup l →
      ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: t, hNd, i, j, hi, hj, hEq => by
    rw [List.nodup_cons] at hNd
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · exfalso; apply hNd.1
      have hj' : j < t.length := by simpa using hj
      rw [show a = t[j]'hj' from hEq]; exact List.getElem_mem hj'
    · exfalso; apply hNd.1
      have hi' : i < t.length := by simpa using hi
      rw [show a = t[i]'hi' from hEq.symm]; exact List.getElem_mem hi'
    · exact congrArg Nat.succ
        (rd_nodup_getElem_inj hNd.2 (by simpa using hi) (by simpa using hj) hEq)

public theorem rd_perm_nodup_inj {xs ys : List (BitVec 64)} {cnt : Nat}
    (hPerm : List.Perm (xs.take cnt) (ys.take cnt)) (hNd : List.Nodup (ys.take cnt))
    (hCnt : cnt ≤ xs.length) :
    ∀ i j, i < cnt → j < cnt → xs.getD i 0#64 = xs.getD j 0#64 → i = j := by
  have hNdX : List.Nodup (xs.take cnt) := hPerm.nodup_iff.mpr hNd
  have hLen : (xs.take cnt).length = cnt := by simp [Nat.min_eq_left hCnt]
  intro i j hi hj hEq
  rw [← rd_getD_take hi hCnt, ← rd_getD_take hj hCnt,
    rd_getD_eq_getElem (by omega), rd_getD_eq_getElem (by omega)] at hEq
  exact rd_nodup_getElem_inj hNdX (by omega) (by omega) hEq

public theorem rd_perm_mem_exists {xs ys : List (BitVec 64)} {cnt : Nat}
    (hPerm : List.Perm (xs.take cnt) (ys.take cnt)) (hCntX : cnt ≤ xs.length)
    (hCntY : cnt ≤ ys.length) {k : Nat} (hk : k < cnt) :
    ∃ j, j < cnt ∧ ys.getD j 0#64 = xs.getD k 0#64 := by
  have hMem : xs.getD k 0#64 ∈ ys.take cnt := hPerm.subset (rd_mem_take_of_lt hk hCntX)
  rcases List.getElem_of_mem hMem with ⟨j, hj, hEq⟩
  have hLen : (ys.take cnt).length = cnt := by simp [Nat.min_eq_left hCntY]
  refine ⟨j, by omega, ?_⟩
  rw [← rd_getD_take (by omega) hCntY, rd_getD_eq_getElem hj]; exact hEq

public theorem rd_ins_shift_sorted {cmp : BitVec 64 → BitVec 64 → BitVec 64}
    {xs : List (BitVec 64)} {si pos : Nat} {key : BitVec 64}
    (hPos1 : 1 < pos) (hPosLe : pos ≤ si) (hSiLt : si < xs.length)
    (hSort : ∀ a b, 1 ≤ a → a < b → b ≤ si → a ≠ pos → b ≠ pos →
      (cmp (xs.getD a 0#64) (xs.getD b 0#64)).toInt < 0)
    (hKey : ∀ b, pos < b → b ≤ si → (cmp key (xs.getD b 0#64)).toInt < 0)
    (hCmpLt : (cmp key (xs.getD (pos - 1) 0#64)).toInt < 0) :
    let xs' := xs.set pos (xs.getD (pos - 1) 0#64)
    (∀ a b, 1 ≤ a → a < b → b ≤ si → a ≠ pos - 1 → b ≠ pos - 1 →
      (cmp (xs'.getD a 0#64) (xs'.getD b 0#64)).toInt < 0) ∧
    (∀ b, pos - 1 < b → b ≤ si → (cmp key (xs'.getD b 0#64)).toInt < 0) := by
  intro xs'
  constructor
  · intro a b ha1 hab hbsi haNe hbNe
    dsimp only [xs']
    by_cases hbp : b = pos
    · rw [hbp, vkPoly_getD_set_ne _ (by omega), vkPoly_getD_set_self _ (by omega)]
      exact hSort a (pos - 1) ha1 (by omega) (by omega) (by omega) (by omega)
    · by_cases hap : a = pos
      · rw [hap, vkPoly_getD_set_self _ (by omega), vkPoly_getD_set_ne _ (Ne.symm hbp)]
        exact hSort (pos - 1) b (by omega) (by omega) hbsi (by omega) hbp
      · rw [vkPoly_getD_set_ne _ (Ne.symm hap), vkPoly_getD_set_ne _ (Ne.symm hbp)]
        exact hSort a b ha1 hab hbsi hap hbp
  · intro b hpb hbsi
    dsimp only [xs']
    by_cases hbp : b = pos
    · rw [hbp, vkPoly_getD_set_self _ (by omega)]; exact hCmpLt
    · rw [vkPoly_getD_set_ne _ (Ne.symm hbp)]; exact hKey b (by omega) hbsi

public theorem rd_ins_place_sorted {cmp : BitVec 64 → BitVec 64 → BitVec 64}
    {xs : List (BitVec 64)} {si pos cnt : Nat} {key : BitVec 64}
    (hPos1 : 1 ≤ pos) (hPosLe : pos ≤ si) (hSiLt : si < cnt) (hCnt : cnt ≤ xs.length)
    (hAnti : ∀ a b, a ∈ (xs.set pos key).take cnt → b ∈ (xs.set pos key).take cnt →
      ((cmp a b).toInt < 0 ↔ 0 < (cmp b a).toInt))
    (hTrans : ∀ a b c, a ∈ (xs.set pos key).take cnt → b ∈ (xs.set pos key).take cnt →
      c ∈ (xs.set pos key).take cnt →
      (cmp a b).toInt < 0 → (cmp b c).toInt < 0 → (cmp a c).toInt < 0)
    (hSort : ∀ a b, 1 ≤ a → a < b → b ≤ si → a ≠ pos → b ≠ pos →
      (cmp (xs.getD a 0#64) (xs.getD b 0#64)).toInt < 0)
    (hKey : ∀ b, pos < b → b ≤ si → (cmp key (xs.getD b 0#64)).toInt < 0)
    (hPrev : 1 < pos → 0 < (cmp key (xs.getD (pos - 1) 0#64)).toInt) :
    let xs' := xs.set pos key
    ∀ a b, 1 ≤ a → a < b → b < si + 1 → (cmp (xs'.getD a 0#64) (xs'.getD b 0#64)).toInt < 0 := by
  intro xs' a b ha1 hab hbsi
  have hL' : xs'.length = xs.length := by simp [xs']
  have hMem' : ∀ k, k < cnt → xs'.getD k 0#64 ∈ xs'.take cnt :=
    fun k hk => rd_mem_take_of_lt hk (by omega)
  by_cases hap : a = pos
  · dsimp only [xs']; rw [hap, vkPoly_getD_set_self _ (by omega), vkPoly_getD_set_ne _ (by omega)]
    exact hKey b (by omega) (by omega)
  · by_cases hbp : b = pos
    · have hGt1 : 1 < pos := by omega
      have hPvEq : xs'.getD (pos - 1) 0#64 = xs.getD (pos - 1) 0#64 :=
        vkPoly_getD_set_ne xs (by omega) key
      have hKeyEq : xs'.getD pos 0#64 = key := vkPoly_getD_set_self xs (by omega) key
      have hPvMem : xs.getD (pos - 1) 0#64 ∈ xs'.take cnt := by
        rw [← hPvEq]; exact hMem' (pos - 1) (by omega)
      have hKeyMem : key ∈ xs'.take cnt := by
        rw [← hKeyEq]; exact hMem' pos (by omega)
      have hPvLtKey : (cmp (xs.getD (pos - 1) 0#64) key).toInt < 0 :=
        (hAnti _ _ hPvMem hKeyMem).mpr (hPrev hGt1)
      have hAVal : xs'.getD a 0#64 = xs.getD a 0#64 := vkPoly_getD_set_ne xs (Ne.symm hap) key
      rw [hbp, hKeyEq, hAVal]
      by_cases haEq : a = pos - 1
      · rw [haEq]; exact hPvLtKey
      · have hAMem : xs.getD a 0#64 ∈ xs'.take cnt := by rw [← hAVal]; exact hMem' a (by omega)
        exact hTrans _ _ _ hAMem hPvMem hKeyMem
          (hSort a (pos - 1) ha1 (by omega) (by omega) hap (by omega)) hPvLtKey
    · dsimp only [xs']; rw [vkPoly_getD_set_ne _ (Ne.symm hap), vkPoly_getD_set_ne _ (Ne.symm hbp)]
      exact hSort a b ha1 hab (by omega) hap hbp

/-! ## 3. Loop-4 Twin Involution & Read-Only Geometry View Lemmas -/

public theorem rd_pinch_noninc_set {auxWs0 auxWsS heWsP : List (BitVec 64)}
    {heWs0Tw : Nat → BitVec 64} {cnt nh k : Nat} {val : BitVec 64}
    (hPerm : List.Perm (auxWsS.take cnt) (auxWs0.take cnt))
    (hCntS : cnt ≤ auxWsS.length) (hCnt0 : cnt ≤ auxWs0.length) (hk : k < cnt)
    (hPrev : ∀ h, h < nh → (∀ j, j < cnt → (auxWs0.getD j 0#64).toNat ≠ h) →
      heWsP.getD (6 * h + 2) 0#64 = heWs0Tw h) :
    ∀ h, h < nh → (∀ j, j < cnt → (auxWs0.getD j 0#64).toNat ≠ h) →
      (heWsP.set (6 * (auxWsS.getD k 0#64).toNat + 2) val).getD (6 * h + 2) 0#64 =
        heWs0Tw h := by
  intro h hh hNot
  rcases rd_perm_mem_exists hPerm hCntS hCnt0 hk with ⟨j, hj, hEq⟩
  have hNe : (auxWsS.getD k 0#64).toNat ≠ h := by rw [← hEq]; exact hNot j hj
  rw [vkPoly_getD_set_ne _ (by omega)]; exact hPrev h hh hNot

public theorem rd_pinch_bwd_pair_step {auxWsS heWs0 heWsP : List (BitVec 64)}
    {vaBv : BitVec 64} {cnt nh kP : Nat}
    (hCnt2 : 2 ≤ cnt) (hCntA : cnt ≤ auxWsS.length) (hKpLt : kP < cnt)
    (hHeLP : 6 * nh ≤ heWsP.length)
    (hNd : List.Nodup (auxWsS.take cnt))
    (hOk : ∀ k, k < cnt → (auxWsS.getD k 0#64).toNat < nh)
    (hAlt : ∀ k, k < cnt →
      let kn := if k + 1 = cnt then 0 else k + 1
      (heWs0.getD (6 * (auxWsS.getD k 0#64).toNat) 0#64 = vaBv) ≠
        (heWs0.getD (6 * (auxWsS.getD kn 0#64).toNat) 0#64 = vaBv))
    (hBwd : heWs0.getD (6 * (auxWsS.getD kP 0#64).toNat) 0#64 ≠ vaBv)
    (hPrev : ∀ j, j < kP →
      let jn := if j + 1 = cnt then 0 else j + 1
      let hj := auxWsS.getD j 0#64
      let hjn := auxWsS.getD jn 0#64
      heWs0.getD (6 * hj.toNat) 0#64 ≠ vaBv →
        heWsP.getD (6 * hj.toNat + 2) 0#64 = hjn ∧
        heWsP.getD (6 * hjn.toNat + 2) 0#64 = hj) :
    let kn := if kP + 1 = cnt then 0 else kP + 1
    let hk := auxWsS.getD kP 0#64
    let hkn := auxWsS.getD kn 0#64
    let heWs' := (heWsP.set (6 * hk.toNat + 2) hkn).set (6 * hkn.toNat + 2) hk
    ∀ j, j < kP + 1 →
      let jn := if j + 1 = cnt then 0 else j + 1
      let hj := auxWsS.getD j 0#64
      let hjn := auxWsS.getD jn 0#64
      heWs0.getD (6 * hj.toNat) 0#64 ≠ vaBv →
        heWs'.getD (6 * hj.toNat + 2) 0#64 = hjn ∧
        heWs'.getD (6 * hjn.toNat + 2) 0#64 = hj := by
  intro kn hk hkn heWs' j hjLt jn hj hjn hjBwd
  have hKnLt : kn < cnt := by dsimp only [kn]; split <;> omega
  have hJnLt : jn < cnt := by dsimp only [jn]; split <;> omega
  have hInj := rd_perm_nodup_inj (xs := auxWsS) (ys := auxWsS) (List.Perm.refl _) hNd hCntA
  have hHkLt := hOk kP hKpLt; have hHknLt := hOk kn hKnLt
  have hKnNe : kn ≠ kP := by dsimp only [kn]; split <;> omega
  have hHknNeHk : hkn.toNat ≠ hk.toNat := fun h =>
    hKnNe (hInj kn kP hKnLt hKpLt (BitVec.eq_of_toNat_eq h))
  have hKnFwd : heWs0.getD (6 * hkn.toNat) 0#64 = vaBv := by
    have ha := hAlt kP hKpLt; dsimp only at ha
    by_cases hv : heWs0.getD (6 * hkn.toNat) 0#64 = vaBv
    · exact hv
    · exfalso; exact ha (propext ⟨fun h => absurd h hBwd, fun h => absurd h hv⟩)
  by_cases hjeq : j = kP
  · have hjEq : hj = hk := by dsimp only [hj, hk]; rw [hjeq]
    have hjnE : hjn = hkn := by dsimp only [hjn, hkn, jn, kn]; rw [hjeq]
    have h1 : 6 * hk.toNat + 2 < heWsP.length := by dsimp only [hk]; omega
    have h2 : 6 * hkn.toNat + 2 < heWsP.length := by dsimp only [hkn]; omega
    rw [hjEq, hjnE]; dsimp only [heWs']
    constructor
    · rw [vkPoly_getD_set_ne _ (by omega), vkPoly_getD_set_self _ h1]
    · rw [vkPoly_getD_set_self _ (by simp; exact h2)]
  · have hjLtKp : j < kP := by omega
    have hJnFwd : heWs0.getD (6 * hjn.toNat) 0#64 = vaBv := by
      have ha := hAlt j (by omega); dsimp only at ha
      by_cases hv : heWs0.getD (6 * hjn.toNat) 0#64 = vaBv
      · exact hv
      · exfalso; exact ha (propext ⟨fun h => absurd h hjBwd, fun h => absurd h hv⟩)
    have hNe1 : hj.toNat ≠ hk.toNat := fun h =>
      hjeq (hInj j kP (by omega) hKpLt (BitVec.eq_of_toNat_eq h))
    have hNe2 : hj.toNat ≠ hkn.toNat := fun h =>
      hjBwd (by rw [h]; exact hKnFwd)
    have hNe3 : hjn.toNat ≠ hk.toNat := fun h =>
      hBwd (by rw [← h]; exact hJnFwd)
    have hJnNeKn : jn ≠ kn := by
      intro h; dsimp only [jn, kn] at h
      split at h <;> split at h <;> omega
    have hNe4 : hjn.toNat ≠ hkn.toNat := fun h =>
      hJnNeKn (hInj jn kn hJnLt hKnLt (BitVec.eq_of_toNat_eq h))
    have hp := hPrev j hjLtKp hjBwd
    dsimp only [heWs']
    constructor
    · rw [vkPoly_getD_set_ne _ (by omega), vkPoly_getD_set_ne _ (by omega)]; exact hp.1
    · rw [vkPoly_getD_set_ne _ (by omega), vkPoly_getD_set_ne _ (by omega)]; exact hp.2

public theorem rd_pinch_involution_of_bwd {auxWsS heWs0 heWsP : List (BitVec 64)}
    {vaBv vbBv : BitVec 64} {cnt nh : Nat}
    (hVaNe : vaBv ≠ vbBv) (hCnt2 : 2 ≤ cnt) (hCntA : cnt ≤ auxWsS.length)
    (hHeL0 : 6 * nh ≤ heWs0.length)
    (hNd : List.Nodup (auxWsS.take cnt))
    (hInc : ∀ k, k < cnt →
      let h := (auxWsS.getD k 0#64).toNat
      h < nh ∧
      ((heWs0.getD (6 * h) 0#64 = vaBv ∧ heWs0.getD (6 * h + 1) 0#64 = vbBv) ∨
       (heWs0.getD (6 * h) 0#64 = vbBv ∧ heWs0.getD (6 * h + 1) 0#64 = vaBv)))
    (hPr : VkPolyHeNonTwinPreserved heWs0 heWsP nh)
    (hAlt : ∀ k, k < cnt →
      let kn := if k + 1 = cnt then 0 else k + 1
      (heWs0.getD (6 * (auxWsS.getD k 0#64).toNat) 0#64 = vaBv) ≠
        (heWs0.getD (6 * (auxWsS.getD kn 0#64).toNat) 0#64 = vaBv))
    (hPair : ∀ k, k < cnt →
      let kn := if k + 1 = cnt then 0 else k + 1
      let hk := auxWsS.getD k 0#64
      let hkn := auxWsS.getD kn 0#64
      heWs0.getD (6 * hk.toNat) 0#64 ≠ vaBv →
        heWsP.getD (6 * hk.toNat + 2) 0#64 = hkn ∧
        heWsP.getD (6 * hkn.toNat + 2) 0#64 = hk) :
    ∀ k, k < cnt →
      let h := (auxWsS.getD k 0#64).toNat
      let tw := (heWsP.getD (6 * h + 2) 0#64).toNat
      tw < nh ∧ tw ≠ h ∧
      (heWsP.getD (6 * tw + 2) 0#64).toNat = h ∧
      heWsP.getD (6 * tw) 0#64 = heWsP.getD (6 * h + 1) 0#64 ∧
      heWsP.getD (6 * tw + 1) 0#64 = heWsP.getD (6 * h) 0#64 ∧
      ∃ k', k' < cnt ∧ (auxWsS.getD k' 0#64).toNat = tw := by
  intro k hk h tw
  have hInj := rd_perm_nodup_inj (xs := auxWsS) (ys := auxWsS) (List.Perm.refl _) hNd hCntA
  have hIncK := hInc k hk
  by_cases hFwd : heWs0.getD (6 * h) 0#64 = vaBv
  · let kp := if k = 0 then cnt - 1 else k - 1
    have hKpLt : kp < cnt := by dsimp only [kp]; split <;> omega
    have hKpn : (if kp + 1 = cnt then 0 else kp + 1) = k := by
      dsimp only [kp]; split <;> split <;> omega
    have hKpBwd : heWs0.getD (6 * (auxWsS.getD kp 0#64).toNat) 0#64 ≠ vaBv := by
      intro hb; have ha := hAlt kp hKpLt; dsimp only at ha; rw [hKpn] at ha
      exact ha (propext ⟨fun _ => hFwd, fun _ => hb⟩)
    have hP := hPair kp hKpLt; dsimp only at hP; rw [hKpn] at hP
    have ⟨hTwKp, hTwK⟩ := hP hKpBwd
    have hTwEq : tw = (auxWsS.getD kp 0#64).toNat := by dsimp only [tw, h]; rw [hTwK]
    have hIncKp := hInc kp hKpLt
    have hKpNe : kp ≠ k := by dsimp only [kp]; split <;> omega
    have hTwNe : tw ≠ h := fun heq =>
      hKpNe (hInj kp k hKpLt hk (BitVec.eq_of_toNat_eq (by rw [← hTwEq, heq])))
    have hBack : (heWsP.getD (6 * tw + 2) 0#64).toNat = h := by rw [hTwEq, hTwKp]
    have hV0K := rd_he_pres_v0 hPr (by omega : 6 * h < heWs0.length)
    have hV1K := rd_he_pres_v1 hPr (by omega : 6 * h + 1 < heWs0.length)
    have hV0T := rd_he_pres_v0 hPr (by omega : 6 * tw < heWs0.length)
    have hV1T := rd_he_pres_v1 hPr (by omega : 6 * tw + 1 < heWs0.length)
    rw [hTwEq] at hV0T hV1T
    rcases hIncK.2 with ⟨hKa, hKb⟩ | ⟨hKb, _⟩
    · rcases hIncKp.2 with ⟨hPa, _⟩ | ⟨hPb, hPa⟩
      · exact absurd hPa hKpBwd
      · exact ⟨by omega, hTwNe, hBack, by rw [hTwEq, hV0T, hV1K, hPb, hKb],
          by rw [hTwEq, hV1T, hV0K, hPa, hKa], ⟨kp, hKpLt, hTwEq.symm⟩⟩
    · exact absurd (hKb.symm.trans hFwd) hVaNe.symm
  · let kn := if k + 1 = cnt then 0 else k + 1
    have hKnLt : kn < cnt := by dsimp only [kn]; split <;> omega
    have hKnFwd : heWs0.getD (6 * (auxWsS.getD kn 0#64).toNat) 0#64 = vaBv := by
      have ha := hAlt k hk; dsimp only at ha
      by_cases hv : heWs0.getD (6 * (auxWsS.getD kn 0#64).toNat) 0#64 = vaBv
      · exact hv
      · exfalso; exact ha (propext ⟨fun h => absurd h hFwd, fun h => absurd h hv⟩)
    have ⟨hTwK, hTwKn⟩ := hPair k hk hFwd
    have hTwEq : tw = (auxWsS.getD kn 0#64).toNat := by dsimp only [tw, h]; rw [hTwK]
    have hIncKn := hInc kn hKnLt
    have hKnNe : kn ≠ k := by dsimp only [kn]; split <;> omega
    have hTwNe : tw ≠ h := fun heq =>
      hKnNe (hInj kn k hKnLt hk (BitVec.eq_of_toNat_eq (by rw [← hTwEq, heq])))
    have hBack : (heWsP.getD (6 * tw + 2) 0#64).toNat = h := by rw [hTwEq, hTwKn]
    have hV0K := rd_he_pres_v0 hPr (by omega : 6 * h < heWs0.length)
    have hV1K := rd_he_pres_v1 hPr (by omega : 6 * h + 1 < heWs0.length)
    have hV0T := rd_he_pres_v0 hPr (by omega : 6 * tw < heWs0.length)
    have hV1T := rd_he_pres_v1 hPr (by omega : 6 * tw + 1 < heWs0.length)
    rw [hTwEq] at hV0T hV1T
    rcases hIncK.2 with ⟨hKa, _⟩ | ⟨hKb, hKa⟩
    · exact absurd hKa hFwd
    · rcases hIncKn.2 with ⟨hNa, hNb⟩ | ⟨hNb, _⟩
      · exact ⟨by omega, hTwNe, hBack, by rw [hTwEq, hV0T, hV1K, hNa, hKa],
          by rw [hTwEq, hV1T, hV0K, hNb, hKb], ⟨kn, hKnLt, hTwEq.symm⟩⟩
      · exact absurd (hNb.symm.trans hKnFwd) hVaNe.symm

public theorem rd_geom_load_v {vPtr sPtr fPtr lPtr vIdx : BitVec 64} {nv np : Nat}
    {vWs sWs fWs lWs : List (BitVec 64)} {m : Mem 64}
    (hv : vIdx.toNat < nv)
    (hG : VkPolyRadialGeomAt vPtr sPtr fPtr lPtr nv np vWs sWs fWs lWs m) :
    loadVal m i64 (vPtr + vIdx * 32) = some (vWs.getD (4 * vIdx.toNat) 0#64) ∧
    loadVal m i64 (vPtr + vIdx * 32 + 8) = some (vWs.getD (4 * vIdx.toNat + 1) 0#64) ∧
    loadVal m i64 (vPtr + vIdx * 32 + 16) = some (vWs.getD (4 * vIdx.toNat + 2) 0#64) ∧
    loadVal m i64 (vPtr + vIdx * 32 + 24) = some (vWs.getD (4 * vIdx.toNat + 3) 0#64) := by
  have hV := hG.2.2.2.2.1
  have h0 : vPtr + vIdx * 32 = vPtr + BitVec.ofNat 64 (8 * (4 * vIdx.toNat)) := by
    rw [rd_mul_stride]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have h1 : vPtr + vIdx * 32 + 8 = vPtr + BitVec.ofNat 64 (8 * (4 * vIdx.toNat + 1)) := by
    rw [rd_off_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have h2 : vPtr + vIdx * 32 + 16 = vPtr + BitVec.ofNat 64 (8 * (4 * vIdx.toNat + 2)) := by
    rw [rd_off_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have h3 : vPtr + vIdx * 32 + 24 = vPtr + BitVec.ofNat 64 (8 * (4 * vIdx.toNat + 3)) := by
    rw [rd_off_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  exact ⟨by rw [h0]; exact hV (4 * vIdx.toNat) (by omega),
    by rw [h1]; exact hV (4 * vIdx.toNat + 1) (by omega),
    by rw [h2]; exact hV (4 * vIdx.toNat + 2) (by omega),
    by rw [h3]; exact hV (4 * vIdx.toNat + 3) (by omega)⟩

public theorem rd_geom_topo_at {bufsPtr vPtr sPtr fPtr lPtr hPtr : BitVec 64}
    {vWs sWs fWs lWs heWs : List (BitVec 64)} {nv np nh heCap : Nat}
    {A : Mem 64 → Prop} {mStat m : Mem 64}
    (hNv56 : nv < 2 ^ 56) (hNp56 : np < 2 ^ 56) (hNhLe : nh ≤ heCap) (hHe56 : heCap < 2 ^ 56)
    (hHeL : heWs.length = 6 * heCap)
    (lv : loadVal mStat i64 bufsPtr = some vPtr)
    (ls : loadVal mStat i64 (bufsPtr + 16#64) = some sPtr)
    (lf : loadVal mStat i64 (bufsPtr + 32#64) = some fPtr)
    (ll : loadVal mStat i64 (bufsPtr + 48#64) = some lPtr)
    (lh : loadVal mStat i64 (bufsPtr + 64#64) = some hPtr)
    (hG : VkPolyRadialGeomAt vPtr sPtr fPtr lPtr nv np vWs sWs fWs lWs mStat)
    (hTok : ∀ h, h < nh →
      let lid := (heWs.getD (6 * h + 5) 0#64).toNat
      (heWs.getD (6 * h) 0#64).toNat < nv ∧
      (heWs.getD (6 * h + 1) 0#64).toNat < nv ∧
      lid < np ∧ (lWs.getD (4 * lid) 0#64).toNat < np ∧
      (fWs.getD (4 * (lWs.getD (4 * lid) 0#64).toNat) 0#64).toNat < np)
    (hm : (array64 hPtr heWs ⋆ A ⋆ Eq mStat) m) :
    VkPolyRadialTopoRoAt bufsPtr nv np nh m := by
  have hmStat : ((array64 hPtr heWs ⋆ A) ⋆ Eq mStat) m := by fperm hm
  have hmHe : (array64 hPtr heWs ⋆ (A ⋆ Eq mStat)) m := by fperm hm
  refine ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hNv56, hNp56, by omega,
    vkPoly_load_eq hmStat lv, vkPoly_load_eq hmStat ls, vkPoly_load_eq hmStat lf,
    vkPoly_load_eq hmStat ll, vkPoly_load_eq hmStat lh,
    fun i hi => ⟨_, vkPoly_load_eq hmStat (hG.2.2.2.2.1 i hi)⟩,
    fun i hi => ⟨_, vkPoly_load_eq hmStat (hG.2.2.2.2.2.1 i hi)⟩, fun h hh => ?_⟩
  rcases hTok h hh with ⟨hv0, hv1, hlid, hfid, hsid⟩
  let lidN := (heWs.getD (6 * h + 5) 0#64).toNat
  let fidN := (lWs.getD (4 * lidN) 0#64).toNat
  change lidN < np at hlid; change fidN < np at hfid
  have h0 : hPtr + BitVec.ofNat 64 (48 * h) = hPtr + BitVec.ofNat 64 (8 * (6 * h)) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have h1 : hPtr + BitVec.ofNat 64 (48 * h + 8) = hPtr + BitVec.ofNat 64 (8 * (6 * h + 1)) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have h5 : hPtr + BitVec.ofNat 64 (48 * h + 40) = hPtr + BitVec.ofNat 64 (8 * (6 * h + 5)) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hl32 : lPtr + BitVec.ofNat 64 (32 * lidN) = lPtr + BitVec.ofNat 64 (8 * (4 * lidN)) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hf32 : fPtr + BitVec.ofNat 64 (32 * fidN) = fPtr + BitVec.ofNat 64 (8 * (4 * fidN)) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  exact ⟨heWs.getD (6 * h) 0#64, heWs.getD (6 * h + 1) 0#64, heWs.getD (6 * h + 5) 0#64,
    lWs.getD (4 * lidN) 0#64, fWs.getD (4 * fidN) 0#64, hv0, hv1, hlid, hfid, hsid,
    by rw [h0]; exact rd_load_arr (6 * h) (by omega) hmHe,
    by rw [h1]; exact rd_load_arr (6 * h + 1) (by omega) hmHe,
    by rw [h5]; exact rd_load_arr (6 * h + 5) (by omega) hmHe,
    vkPoly_load_eq hmStat (by rw [hl32]; exact hG.2.2.2.2.2.2.2 _ (by omega)),
    vkPoly_load_eq hmStat (by rw [hf32]; exact hG.2.2.2.2.2.2.1 _ (by omega))⟩

public theorem rd_geom_he_loads {vPtr sPtr fPtr lPtr hPtr : BitVec 64}
    {vWs sWs fWs lWs heWs : List (BitVec 64)} {nv np nh heCap : Nat}
    {A : Mem 64 → Prop} {mStat m : Mem 64} {h : BitVec 64}
    (hHeL : heWs.length = 6 * heCap) (hNhLe : nh ≤ heCap) (hh : h.toNat < nh)
    (hG : VkPolyRadialGeomAt vPtr sPtr fPtr lPtr nv np vWs sWs fWs lWs mStat)
    (hTok : let lid := (heWs.getD (6 * h.toNat + 5) 0#64).toNat
      lid < np ∧ (lWs.getD (4 * lid) 0#64).toNat < np ∧
      (fWs.getD (4 * (lWs.getD (4 * lid) 0#64).toNat) 0#64).toNat < np)
    (hm : (array64 hPtr heWs ⋆ A ⋆ Eq mStat) m) :
    let v0 := heWs.getD (6 * h.toNat) 0#64
    let lid := heWs.getD (6 * h.toNat + 5) 0#64
    let fid := lWs.getD (4 * lid.toNat) 0#64
    let sid := fWs.getD (4 * fid.toNat) 0#64
    loadVal m i64 (hPtr + h * 48) = some v0 ∧
    loadVal m i64 (hPtr + h * 48 + 40) = some lid ∧
    loadVal m i64 (lPtr + lid * 32) = some fid ∧
    loadVal m i64 (fPtr + fid * 32) = some sid ∧
    loadVal m i64 (sPtr + sid * 64 + 8) = some (sWs.getD (8 * sid.toNat + 1) 0#64) ∧
    loadVal m i64 (sPtr + sid * 64 + 16) = some (sWs.getD (8 * sid.toNat + 2) 0#64) ∧
    loadVal m i64 (sPtr + sid * 64 + 24) = some (sWs.getD (8 * sid.toNat + 3) 0#64) := by
  have hmStat : ((array64 hPtr heWs ⋆ A) ⋆ Eq mStat) m := by fperm hm
  have hmHe : (array64 hPtr heWs ⋆ (A ⋆ Eq mStat)) m := by fperm hm
  rcases hTok with ⟨hlid, hfid, hsid⟩
  let lid := heWs.getD (6 * h.toNat + 5) 0#64
  let fid := lWs.getD (4 * lid.toNat) 0#64
  let sid := fWs.getD (4 * fid.toNat) 0#64
  have hLidLt : lid.toNat < np := hlid
  have hFidLt : fid.toNat < np := hfid
  have hSidLt : sid.toNat < np := hsid
  have hlEq : lPtr + lid * 32 = lPtr + BitVec.ofNat 64 (8 * (4 * lid.toNat)) := by
    rw [rd_mul_stride]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hfEq : fPtr + fid * 32 = fPtr + BitVec.ofNat 64 (8 * (4 * fid.toNat)) := by
    rw [rd_mul_stride]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hs1 : sPtr + sid * 64 + 8 = sPtr + BitVec.ofNat 64 (8 * (8 * sid.toNat + 1)) := by
    rw [rd_off_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hs2 : sPtr + sid * 64 + 16 = sPtr + BitVec.ofNat 64 (8 * (8 * sid.toNat + 2)) := by
    rw [rd_off_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hs3 : sPtr + sid * 64 + 24 = sPtr + BitVec.ofNat 64 (8 * (8 * sid.toNat + 3)) := by
    rw [rd_off_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  exact ⟨rd_load_he0 h (by omega) hmHe, rd_load_he_off h 5 (by omega) hmHe,
    vkPoly_load_eq hmStat (by rw [hlEq]; exact hG.2.2.2.2.2.2.2 _ (by omega)),
    vkPoly_load_eq hmStat (by rw [hfEq]; exact hG.2.2.2.2.2.2.1 _ (by omega)),
    vkPoly_load_eq hmStat (by rw [hs1]; exact hG.2.2.2.2.2.1 _ (by omega)),
    vkPoly_load_eq hmStat (by rw [hs2]; exact hG.2.2.2.2.2.1 _ (by omega)),
    vkPoly_load_eq hmStat (by rw [hs3]; exact hG.2.2.2.2.2.1 _ (by omega))⟩

/-! ## 4. Incident-List, Fast-Path, & Pinch-Path Outer-Loop Invariant Lemmas -/

public theorem rd_incident_zero (heWs : List (BitVec 64)) (va vb : BitVec 64) :
    vkPolyRadialIncident heWs 0 va vb = [] := rfl

public theorem rd_incident_succ (heWs : List (BitVec 64)) (j : Nat) (va vb : BitVec 64) :
    vkPolyRadialIncident heWs (j + 1) va vb =
      let jv0 := heWs.getD (6 * j) 0#64
      let jv1 := heWs.getD (6 * j + 1) 0#64
      if (jv0 = va ∧ jv1 = vb) ∨ (jv0 = vb ∧ jv1 = va) then
        vkPolyRadialIncident heWs j va vb ++ [BitVec.ofNat 64 j]
      else vkPolyRadialIncident heWs j va vb := by
  unfold vkPolyRadialIncident
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases hInc : (heWs.getD (6 * j) 0#64 = va ∧ heWs.getD (6 * j + 1) 0#64 = vb) ∨
      (heWs.getD (6 * j) 0#64 = vb ∧ heWs.getD (6 * j + 1) 0#64 = va)
  · simp only [List.filter, hInc, decide_true, List.map_cons, List.map_nil, ↓reduceIte]
  · simp only [List.filter, hInc, decide_false, List.map_nil, List.append_nil, ↓reduceIte]

public theorem rd_incident_len_mono {heWs : List (BitVec 64)} {j nh : Nat} {va vb : BitVec 64}
    (hLe : j ≤ nh) :
    (vkPolyRadialIncident heWs j va vb).length ≤ (vkPolyRadialIncident heWs nh va vb).length := by
  induction nh with
  | zero =>
    rw [show j = 0 by omega]; exact Nat.le_refl _
  | succ k ih =>
    by_cases hjk : j ≤ k
    · have h1 := ih hjk
      rw [rd_incident_succ]; dsimp only; split <;> simp <;> omega
    · rw [show j = k + 1 by omega]; exact Nat.le_refl _

private theorem rd_nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, List.Nodup l →
      (∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) → List.Nodup (l.map f)
  | [], _, _ => List.nodup_nil
  | a :: t, hNd, hInj => by
    rw [List.nodup_cons] at hNd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, rd_nodup_map_on hNd.2 (fun x hx y hy =>
      hInj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hMem
    rcases List.mem_map.mp hMem with ⟨b, hb, hEq⟩
    have := hInj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self) hEq
    exact hNd.1 (this ▸ hb)

public theorem rd_incident_nodup (heWs : List (BitVec 64)) {nh : Nat} (hNh64 : nh < 2 ^ 64)
    (va vb : BitVec 64) : List.Nodup (vkPolyRadialIncident heWs nh va vb) := by
  unfold vkPolyRadialIncident
  refine rd_nodup_map_on (List.nodup_range.filter _) ?_
  intro a ha b hb hEq
  have haL : a < nh := List.mem_range.mp (List.mem_filter.mp ha).1
  have hbL : b < nh := List.mem_range.mp (List.mem_filter.mp hb).1
  have hN := congrArg BitVec.toNat hEq
  rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at hN
  exact hN

public theorem rd_incident_mem_iff {heWs : List (BitVec 64)} {nh : Nat} (hNh64 : nh < 2 ^ 64)
    {va vb x : BitVec 64} :
    x ∈ vkPolyRadialIncident heWs nh va vb ↔
      x.toNat < nh ∧
      ((heWs.getD (6 * x.toNat) 0#64 = va ∧ heWs.getD (6 * x.toNat + 1) 0#64 = vb) ∨
       (heWs.getD (6 * x.toNat) 0#64 = vb ∧ heWs.getD (6 * x.toNat + 1) 0#64 = va)) := by
  unfold vkPolyRadialIncident
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨j, ⟨hj, hInc⟩, rfl⟩
    rw [vkPoly_bv64_ofNat_toNat (by omega)]; exact ⟨hj, hInc⟩
  · rintro ⟨hx, hInc⟩
    exact ⟨x.toNat, ⟨hx, hInc⟩, BitVec.eq_of_toNat_eq (by simp)⟩

public theorem rd_take_set_append {xs : List (BitVec 64)} {cnt : Nat} (v : BitVec 64)
    (hCnt : cnt < xs.length) :
    (xs.set cnt v).take (cnt + 1) = xs.take cnt ++ [v] := by
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  have hi : i < cnt + 1 := by simp at hi1; omega
  rw [List.getElem_take, List.getElem_set]
  by_cases hEq : cnt = i
  · subst hEq
    simp only [↓reduceIte]
    rw [List.getElem_append_right (by simp; omega)]
    simp [Nat.min_eq_left (by omega : cnt ≤ xs.length)]
  · simp only [hEq, ↓reduceIte]
    rw [List.getElem_append_left (by simp; omega), List.getElem_take]

public theorem rd_he_nonTwin_pinchValid_congr {vWs sWs fWs lWs heWs0 heWsO : List (BitVec 64)}
    {va vb : BitVec 64} {nh : Nat} {sheets : List (BitVec 64)}
    (hL0 : 6 * nh ≤ heWs0.length) (hPr : VkPolyHeNonTwinPreserved heWs0 heWsO nh)
    (hSh : ∀ x, x ∈ sheets → x.toNat < nh) :
    VkPolyPinchEdgeValid vWs sWs fWs lWs heWs0 va vb sheets →
    VkPolyPinchEdgeValid vWs sWs fWs lWs heWsO va vb sheets := by
  have hVec : ∀ x, x ∈ sheets →
      vkPolyRadialHeVec sWs fWs lWs heWsO va x.toNat =
      vkPolyRadialHeVec sWs fWs lWs heWs0 va x.toNat := fun x hx => by
    have hlt := hSh x hx
    unfold vkPolyRadialHeVec
    rw [rd_he_pres_v0 hPr (by omega), rd_he_pres_lid hPr (by omega)]
  have hCmp : ∀ a b, a ∈ sheets → b ∈ sheets → sheets.getD 0 0#64 ∈ sheets →
      vkPolyRadialHeCmp vWs sWs fWs lWs heWsO va vb (sheets.getD 0 0#64) a b =
      vkPolyRadialHeCmp vWs sWs fWs lWs heWs0 va vb (sheets.getD 0 0#64) a b :=
    fun a b ha hb h0m => by
      unfold vkPolyRadialHeCmp
      rw [hVec _ h0m, hVec a ha, hVec b hb]
  intro hV
  rcases hV with ⟨hEc, hMin, hNe0, hAnti, hTrans, hAlt⟩
  by_cases hEmpty : sheets = []
  · subst hEmpty
    refine ⟨hEc, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h),
      fun s hs _ _ k hk => by rw [hs.length_eq] at hk; cases hk⟩
  · have hPos : 0 < sheets.length := by cases sheets <;> simp at hEmpty ⊢
    have h0Mem : sheets.getD 0 0#64 ∈ sheets := by
      rw [rd_getD_eq_getElem hPos]; exact List.getElem_mem hPos
    refine ⟨hEc, fun x hx hne => by dsimp only; rw [hCmp _ x h0Mem hx h0Mem]; exact hMin x hx hne,
      fun a ha b hb hne => by dsimp only; rw [hCmp a b ha hb h0Mem]; exact hNe0 a ha b hb hne,
      fun a ha b hb => by
        dsimp only; rw [hCmp a b ha hb h0Mem, hCmp b a hb ha h0Mem]; exact hAnti a ha b hb,
      fun a ha b hb c hc => by
        dsimp only; rw [hCmp a b ha hb h0Mem, hCmp b c hb hc h0Mem, hCmp a c ha hc h0Mem]
        exact hTrans a ha b hb c hc,
      fun sorted hPerm hS0 hOrd k hk => ?_⟩
    have hSLen : sorted.length = sheets.length := hPerm.length_eq
    have hSMem : ∀ j, j < sorted.length → sorted.getD j 0#64 ∈ sheets := fun j hj =>
      hPerm.subset (by rw [rd_getD_eq_getElem hj]; exact List.getElem_mem hj)
    have hOrd0 : ∀ j, j + 1 < sorted.length →
        (vkPolyRadialHeCmp vWs sWs fWs lWs heWs0 va vb (sheets.getD 0 0#64)
          (sorted.getD j 0#64) (sorted.getD (j + 1) 0#64)).toInt < 0 := fun j hj => by
      rw [← hCmp _ _ (hSMem j (by omega)) (hSMem (j + 1) hj) h0Mem]; exact hOrd j hj
    have ha0 := hAlt sorted hPerm hS0 hOrd0 k hk
    have hKlt := hSh _ (hSMem k hk)
    have hKnlt := hSh _ (hSMem (if k + 1 = sorted.length then 0 else k + 1) (by split <;> omega))
    dsimp only at ha0 ⊢
    rw [rd_he_pres_v0 hPr (by omega), rd_he_pres_v0 hPr (by omega)]
    exact ha0

public theorem rd_twins_fast_step {heWs0 heWsO auxWsJ : List (BitVec 64)}
    {va vb nhBv : BitVec 64} {heCap i2 : Nat}
    (hVaNe : va ≠ vb) (hNhLe : nhBv.toNat ≤ heCap) (hHe56 : heCap < 2 ^ 56)
    (hHeL0 : heWs0.length = 6 * heCap) (hHeLO : heWsO.length = 6 * heCap)
    (hAuxC : 2 ≤ auxWsJ.length) (hi2Lt : i2 < nhBv.toNat)
    (hI2Inc : (heWs0.getD (6 * i2) 0#64 = va ∧ heWs0.getD (6 * i2 + 1) 0#64 = vb) ∨
              (heWs0.getD (6 * i2) 0#64 = vb ∧ heWs0.getD (6 * i2 + 1) 0#64 = va))
    (hIncEq : auxWsJ.take 2 = vkPolyRadialIncident heWs0 nhBv.toNat va vb)
    (hFwd1 : ((auxWsJ.take 2).filter
      (fun idx => decide (heWs0.getD (6 * idx.toNat) 0#64 = va))).length = 1)
    (hBwd1 : ((auxWsJ.take 2).filter
      (fun idx => decide (heWs0.getD (6 * idx.toNat) 0#64 ≠ va))).length = 1)
    (hPr : VkPolyHeNonTwinPreserved heWs0 heWsO nhBv.toNat)
    (hPair : ∀ h, h < nhBv.toNat →
      let tw := (heWsO.getD (6 * h + 2) 0#64).toNat
      tw = nhBv.toNat ∨
      (tw < nhBv.toNat ∧ tw ≠ h ∧ (heWsO.getD (6 * tw + 2) 0#64).toNat = h ∧
       heWsO.getD (6 * tw) 0#64 = heWsO.getD (6 * h + 1) 0#64 ∧
       heWsO.getD (6 * tw + 1) 0#64 = heWsO.getD (6 * h) 0#64))
    (hLim : ∀ h, h < i2 → (heWsO.getD (6 * h + 2) 0#64).toNat < nhBv.toNat)
    (hClose : ∀ h1 h2, h1 < nhBv.toNat → h2 < nhBv.toNat →
      let a1 := heWsO.getD (6 * h1) 0#64; let b1 := heWsO.getD (6 * h1 + 1) 0#64
      let a2 := heWsO.getD (6 * h2) 0#64; let b2 := heWsO.getD (6 * h2 + 1) 0#64
      ((a1 = a2 ∧ b1 = b2) ∨ (a1 = b2 ∧ b1 = a2)) →
      (heWsO.getD (6 * h1 + 2) 0#64 = nhBv ↔ heWsO.getD (6 * h2 + 2) 0#64 = nhBv)) :
    let h0 := auxWsJ.getD 0 0#64; let h1 := auxWsJ.getD 1 0#64
    let heWs' := (heWsO.set (6 * h0.toNat + 2) h1).set (6 * h1.toNat + 2) h0
    VkPolyHeNonTwinPreserved heWs0 heWs' nhBv.toNat ∧
    (∀ h, h < nhBv.toNat →
      let tw := (heWs'.getD (6 * h + 2) 0#64).toNat
      tw = nhBv.toNat ∨
      (tw < nhBv.toNat ∧ tw ≠ h ∧ (heWs'.getD (6 * tw + 2) 0#64).toNat = h ∧
       heWs'.getD (6 * tw) 0#64 = heWs'.getD (6 * h + 1) 0#64 ∧
       heWs'.getD (6 * tw + 1) 0#64 = heWs'.getD (6 * h) 0#64)) ∧
    (∀ h, h < i2 + 1 → (heWs'.getD (6 * h + 2) 0#64).toNat < nhBv.toNat) ∧
    (∀ h1 h2, h1 < nhBv.toNat → h2 < nhBv.toNat →
      let a1 := heWs'.getD (6 * h1) 0#64; let b1 := heWs'.getD (6 * h1 + 1) 0#64
      let a2 := heWs'.getD (6 * h2) 0#64; let b2 := heWs'.getD (6 * h2 + 1) 0#64
      ((a1 = a2 ∧ b1 = b2) ∨ (a1 = b2 ∧ b1 = a2)) →
      (heWs'.getD (6 * h1 + 2) 0#64 = nhBv ↔ heWs'.getD (6 * h2 + 2) 0#64 = nhBv)) := by
  intro h0 h1 heWs'
  have hTake2 : auxWsJ.take 2 = [h0, h1] := by
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    have hk : k < 2 := by simp at hk1; omega
    rw [List.getElem_take]
    rcases k with _ | _ | _
    · exact (rd_getD_eq_getElem (by omega)).symm
    · exact (rd_getD_eq_getElem (by omega)).symm
    · omega
  have hNd2 : List.Nodup [h0, h1] := by
    rw [← hTake2, hIncEq]; exact rd_incident_nodup heWs0 (by omega) va vb
  have h01Ne : h0 ≠ h1 := by simpa using hNd2
  have h01NeN : h0.toNat ≠ h1.toNat := fun h => h01Ne (BitVec.eq_of_toNat_eq h)
  have hMem : ∀ x, (x = h0 ∨ x = h1) ↔
      x.toNat < nhBv.toNat ∧
      ((heWs0.getD (6 * x.toNat) 0#64 = va ∧ heWs0.getD (6 * x.toNat + 1) 0#64 = vb) ∨
       (heWs0.getD (6 * x.toNat) 0#64 = vb ∧ heWs0.getD (6 * x.toNat + 1) 0#64 = va)) := by
    intro x
    rw [← rd_incident_mem_iff (by omega), ← hIncEq, hTake2]; simp
  have ⟨h0Lt, h0Inc⟩ := (hMem h0).mp (Or.inl rfl)
  have ⟨h1Lt, h1Inc⟩ := (hMem h1).mp (Or.inr rfl)
  have hOpp : (heWs0.getD (6 * h0.toNat) 0#64 = va ∧ heWs0.getD (6 * h0.toNat + 1) 0#64 = vb ∧
               heWs0.getD (6 * h1.toNat) 0#64 = vb ∧ heWs0.getD (6 * h1.toNat + 1) 0#64 = va) ∨
              (heWs0.getD (6 * h0.toNat) 0#64 = vb ∧ heWs0.getD (6 * h0.toNat + 1) 0#64 = va ∧
               heWs0.getD (6 * h1.toNat) 0#64 = va ∧ heWs0.getD (6 * h1.toNat + 1) 0#64 = vb) := by
    rw [hTake2] at hFwd1 hBwd1
    rcases h0Inc with ⟨a0, b0⟩ | ⟨b0, a0⟩ <;> rcases h1Inc with ⟨a1, b1⟩ | ⟨b1, a1⟩
    · simp only [List.filter, a0, a1, decide_true, List.length_cons, List.length_nil] at hFwd1
      omega
    · exact Or.inl ⟨a0, b0, b1, a1⟩
    · exact Or.inr ⟨b0, a0, a1, b1⟩
    · have h0ne : heWs0.getD (6 * h0.toNat) 0#64 ≠ va := by rw [b0]; exact hVaNe.symm
      have h1ne : heWs0.getD (6 * h1.toNat) 0#64 ≠ va := by rw [b1]; exact hVaNe.symm
      simp only [List.filter, decide_eq_true h0ne, decide_eq_true h1ne, List.length_cons,
        List.length_nil] at hBwd1
      omega
  have hPr' : VkPolyHeNonTwinPreserved heWs0 heWs' nhBv.toNat :=
    rd_he_pres_trans (by omega) hPr
      (rd_he_pres_trans (by simp) (rd_he_set_twin_nonTwin h1 h0Lt)
        (rd_he_set_twin_nonTwin h0 h1Lt))
  have hTw0 : heWs'.getD (6 * h0.toNat + 2) 0#64 = h1 := by
    dsimp only [heWs']; rw [vkPoly_getD_set_ne _ (by omega), vkPoly_getD_set_self _ (by omega)]
  have hTw1 : heWs'.getD (6 * h1.toNat + 2) 0#64 = h0 := by
    dsimp only [heWs']; rw [vkPoly_getD_set_self _ (by simp [hHeLO]; omega)]
  have hTwOther : ∀ h, h ≠ h0.toNat → h ≠ h1.toNat →
      heWs'.getD (6 * h + 2) 0#64 = heWsO.getD (6 * h + 2) 0#64 := fun h hn0 hn1 => by
    dsimp only [heWs']; rw [vkPoly_getD_set_ne _ (by omega), vkPoly_getD_set_ne _ (by omega)]
  have hI2In : i2 = h0.toNat ∨ i2 = h1.toNat := by
    have hm := (hMem (BitVec.ofNat 64 i2)).mpr (by
      rw [vkPoly_bv64_ofNat_toNat (by omega)]; exact ⟨hi2Lt, hI2Inc⟩)
    rcases hm with e | e
    · left; have := congrArg BitVec.toNat e; rwa [vkPoly_bv64_ofNat_toNat (by omega)] at this
    · right; have := congrArg BitVec.toNat e; rwa [vkPoly_bv64_ofNat_toNat (by omega)] at this
  refine ⟨hPr', fun h hh => ?_, fun h hh => ?_, fun ha hb hha hhb hSame => ?_⟩
  · by_cases he0 : h = h0.toNat
    · subst he0; right; rw [hTw0, hTw1]
      rw [rd_he_pres_v0 hPr' (by omega : 6 * h1.toNat < heWs0.length),
          rd_he_pres_v1 hPr' (by omega : 6 * h0.toNat + 1 < heWs0.length),
          rd_he_pres_v1 hPr' (by omega : 6 * h1.toNat + 1 < heWs0.length),
          rd_he_pres_v0 hPr' (by omega : 6 * h0.toNat < heWs0.length)]
      rcases hOpp with ⟨a0, b0, b1, a1⟩ | ⟨b0, a0, a1, b1⟩
      · exact ⟨h1Lt, h01NeN.symm, rfl, by rw [b1, b0], by rw [a1, a0]⟩
      · exact ⟨h1Lt, h01NeN.symm, rfl, by rw [a1, a0], by rw [b1, b0]⟩
    · by_cases he1 : h = h1.toNat
      · subst he1; right; rw [hTw1, hTw0]
        rw [rd_he_pres_v0 hPr' (by omega : 6 * h0.toNat < heWs0.length),
            rd_he_pres_v1 hPr' (by omega : 6 * h1.toNat + 1 < heWs0.length),
            rd_he_pres_v1 hPr' (by omega : 6 * h0.toNat + 1 < heWs0.length),
            rd_he_pres_v0 hPr' (by omega : 6 * h1.toNat < heWs0.length)]
        rcases hOpp with ⟨a0, b0, b1, a1⟩ | ⟨b0, a0, a1, b1⟩
        · exact ⟨h0Lt, h01NeN, rfl, by rw [a0, a1], by rw [b0, b1]⟩
        · exact ⟨h0Lt, h01NeN, rfl, by rw [b0, b1], by rw [a0, a1]⟩
      · rw [hTwOther h he0 he1]
        rcases hPair h hh with hU | ⟨htLt, htNe, htBack, htV0, htV1⟩
        · exact Or.inl hU
        · right
          have hTNe0 : (heWsO.getD (6 * h + 2) 0#64).toNat ≠ h0.toNat := fun heq => by
            have := (hMem (BitVec.ofNat 64 h)).mpr (by
              rw [vkPoly_bv64_ofNat_toNat (by omega)]
              have hv0 := rd_he_pres_v0 hPr (by omega : 6 * h < heWs0.length)
              have hv1 := rd_he_pres_v1 hPr (by omega : 6 * h + 1 < heWs0.length)
              have htv0 := rd_he_pres_v0 hPr (by omega : 6 * h0.toNat < heWs0.length)
              have htv1 := rd_he_pres_v1 hPr (by omega : 6 * h0.toNat + 1 < heWs0.length)
              rw [heq, htv0] at htV0; rw [heq, htv1] at htV1
              rw [← hv0, ← hv1, ← htV1, ← htV0]
              exact ⟨hh, by rcases h0Inc with ⟨x, y⟩ | ⟨x, y⟩; · exact Or.inr ⟨y, x⟩
                            exact Or.inl ⟨y, x⟩⟩)
            rcases this with e | e
            · exact he0 (by have := congrArg BitVec.toNat e
                            rwa [vkPoly_bv64_ofNat_toNat (by omega)] at this)
            · exact he1 (by have := congrArg BitVec.toNat e
                            rwa [vkPoly_bv64_ofNat_toNat (by omega)] at this)
          have hTNe1 : (heWsO.getD (6 * h + 2) 0#64).toNat ≠ h1.toNat := fun heq => by
            have := (hMem (BitVec.ofNat 64 h)).mpr (by
              rw [vkPoly_bv64_ofNat_toNat (by omega)]
              have hv0 := rd_he_pres_v0 hPr (by omega : 6 * h < heWs0.length)
              have hv1 := rd_he_pres_v1 hPr (by omega : 6 * h + 1 < heWs0.length)
              have htv0 := rd_he_pres_v0 hPr (by omega : 6 * h1.toNat < heWs0.length)
              have htv1 := rd_he_pres_v1 hPr (by omega : 6 * h1.toNat + 1 < heWs0.length)
              rw [heq, htv0] at htV0; rw [heq, htv1] at htV1
              rw [← hv0, ← hv1, ← htV1, ← htV0]
              exact ⟨hh, by rcases h1Inc with ⟨x, y⟩ | ⟨x, y⟩; · exact Or.inr ⟨y, x⟩
                            exact Or.inl ⟨y, x⟩⟩)
            rcases this with e | e
            · exact he0 (by have := congrArg BitVec.toNat e
                            rwa [vkPoly_bv64_ofNat_toNat (by omega)] at this)
            · exact he1 (by have := congrArg BitVec.toNat e
                            rwa [vkPoly_bv64_ofNat_toNat (by omega)] at this)
          rw [hTwOther _ hTNe0 hTNe1,
              rd_he_pres_v0 hPr' (by omega), rd_he_pres_v1 hPr' (by omega),
              rd_he_pres_v0 hPr' (by omega), rd_he_pres_v1 hPr' (by omega),
              ← rd_he_pres_v0 hPr (by omega), ← rd_he_pres_v1 hPr (by omega),
              ← rd_he_pres_v0 hPr (by omega), ← rd_he_pres_v1 hPr (by omega)]
          exact ⟨htLt, htNe, htBack, htV0, htV1⟩
  · by_cases he0 : h = h0.toNat
    · rw [he0, hTw0]; exact h1Lt
    · by_cases he1 : h = h1.toNat
      · rw [he1, hTw1]; exact h0Lt
      · rw [hTwOther h he0 he1]
        have hLt : h < i2 := by rcases hI2In with rfl | rfl <;> omega
        exact hLim h hLt
  · have hSame0 : (heWs0.getD (6 * ha) 0#64 = heWs0.getD (6 * hb) 0#64 ∧
        heWs0.getD (6 * ha + 1) 0#64 = heWs0.getD (6 * hb + 1) 0#64) ∨
       (heWs0.getD (6 * ha) 0#64 = heWs0.getD (6 * hb + 1) 0#64 ∧
        heWs0.getD (6 * ha + 1) 0#64 = heWs0.getD (6 * hb) 0#64) := by
      rwa [rd_he_pres_v0 hPr' (by omega : 6 * ha < heWs0.length),
        rd_he_pres_v1 hPr' (by omega : 6 * ha + 1 < heWs0.length),
        rd_he_pres_v0 hPr' (by omega : 6 * hb < heWs0.length),
        rd_he_pres_v1 hPr' (by omega : 6 * hb + 1 < heWs0.length)] at hSame
    have hSameO : (heWsO.getD (6 * ha) 0#64 = heWsO.getD (6 * hb) 0#64 ∧
        heWsO.getD (6 * ha + 1) 0#64 = heWsO.getD (6 * hb + 1) 0#64) ∨
       (heWsO.getD (6 * ha) 0#64 = heWsO.getD (6 * hb + 1) 0#64 ∧
        heWsO.getD (6 * ha + 1) 0#64 = heWsO.getD (6 * hb) 0#64) := by
      rwa [rd_he_pres_v0 hPr (by omega : 6 * ha < heWs0.length),
        rd_he_pres_v1 hPr (by omega : 6 * ha + 1 < heWs0.length),
        rd_he_pres_v0 hPr (by omega : 6 * hb < heWs0.length),
        rd_he_pres_v1 hPr (by omega : 6 * hb + 1 < heWs0.length)]
    have hInIff : (ha = h0.toNat ∨ ha = h1.toNat) ↔ (hb = h0.toNat ∨ hb = h1.toNat) := by
      have haM := hMem (BitVec.ofNat 64 ha); have hbM := hMem (BitVec.ofNat 64 hb)
      have haN : (BitVec.ofNat 64 ha).toNat = ha := vkPoly_bv64_ofNat_toNat (by omega)
      have hbN : (BitVec.ofNat 64 hb).toNat = hb := vkPoly_bv64_ofNat_toNat (by omega)
      have hAE : (BitVec.ofNat 64 ha = h0 ∨ BitVec.ofNat 64 ha = h1) ↔
          (ha = h0.toNat ∨ ha = h1.toNat) := by
        constructor
        · rintro (e | e)
          · left; have := congrArg BitVec.toNat e; omega
          · right; have := congrArg BitVec.toNat e; omega
        · rintro (e | e)
          · left; exact BitVec.eq_of_toNat_eq (by omega)
          · right; exact BitVec.eq_of_toNat_eq (by omega)
      have hBE : (BitVec.ofNat 64 hb = h0 ∨ BitVec.ofNat 64 hb = h1) ↔
          (hb = h0.toNat ∨ hb = h1.toNat) := by
        constructor
        · rintro (e | e)
          · left; have := congrArg BitVec.toNat e; omega
          · right; have := congrArg BitVec.toNat e; omega
        · rintro (e | e)
          · left; exact BitVec.eq_of_toNat_eq (by omega)
          · right; exact BitVec.eq_of_toNat_eq (by omega)
      rw [← hAE, ← hBE, haM, hbM, haN, hbN]
      rcases hSame0 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; simp only [hha, hhb, true_and]
      · rw [e1, e2]; simp only [hha, hhb, true_and]
        exact ⟨fun h => by rcases h with ⟨x, y⟩ | ⟨x, y⟩; · exact Or.inr ⟨y, x⟩
                           exact Or.inl ⟨y, x⟩,
               fun h => by rcases h with ⟨x, y⟩ | ⟨x, y⟩; · exact Or.inr ⟨y, x⟩
                           exact Or.inl ⟨y, x⟩⟩
    by_cases haIn : ha = h0.toNat ∨ ha = h1.toNat
    · have hbIn := hInIff.mp haIn
      have hANe : heWs'.getD (6 * ha + 2) 0#64 ≠ nhBv := by
        rcases haIn with rfl | rfl
        · rw [hTw0]; intro e; have := congrArg BitVec.toNat e; omega
        · rw [hTw1]; intro e; have := congrArg BitVec.toNat e; omega
      have hBNe : heWs'.getD (6 * hb + 2) 0#64 ≠ nhBv := by
        rcases hbIn with rfl | rfl
        · rw [hTw0]; intro e; have := congrArg BitVec.toNat e; omega
        · rw [hTw1]; intro e; have := congrArg BitVec.toNat e; omega
      exact ⟨fun h => absurd h hANe, fun h => absurd h hBNe⟩
    · have hbOut : ¬(hb = h0.toNat ∨ hb = h1.toNat) := fun h => haIn (hInIff.mpr h)
      rw [hTwOther ha (fun h => haIn (Or.inl h)) (fun h => haIn (Or.inr h)),
          hTwOther hb (fun h => hbOut (Or.inl h)) (fun h => hbOut (Or.inr h))]
      exact hClose ha hb hha hhb hSameO

public theorem rd_twins_pinch_step {heWs0 heWsO heWs' auxWsJ auxWs' : List (BitVec 64)}
    {va vb nhBv : BitVec 64} {cnt heCap i2 : Nat}
    (hNhLe : nhBv.toNat ≤ heCap) (hHe56 : heCap < 2 ^ 56)
    (hHeL0 : heWs0.length = 6 * heCap) (hHeLO : heWsO.length = 6 * heCap)
    (hAuxC : cnt ≤ auxWsJ.length) (hAuxC' : cnt ≤ auxWs'.length) (hi2Lt : i2 < nhBv.toNat)
    (hI2Inc : (heWs0.getD (6 * i2) 0#64 = va ∧ heWs0.getD (6 * i2 + 1) 0#64 = vb) ∨
              (heWs0.getD (6 * i2) 0#64 = vb ∧ heWs0.getD (6 * i2 + 1) 0#64 = va))
    (hIncEq : auxWsJ.take cnt = vkPolyRadialIncident heWs0 nhBv.toNat va vb)
    (hPerm : List.Perm (auxWs'.take cnt) (auxWsJ.take cnt))
    (hPrO : VkPolyHeNonTwinPreserved heWs0 heWsO nhBv.toNat)
    (hPrP : VkPolyHeNonTwinPreserved heWsO heWs' nhBv.toNat)
    (hNonInc : ∀ h, h < nhBv.toNat → (∀ k, k < cnt → (auxWsJ.getD k 0#64).toNat ≠ h) →
      heWs'.getD (6 * h + 2) 0#64 = heWsO.getD (6 * h + 2) 0#64)
    (hInvP : ∀ k, k < cnt →
      let h := (auxWs'.getD k 0#64).toNat
      let tw := (heWs'.getD (6 * h + 2) 0#64).toNat
      tw < nhBv.toNat ∧ tw ≠ h ∧
      (heWs'.getD (6 * tw + 2) 0#64).toNat = h ∧
      heWs'.getD (6 * tw) 0#64 = heWs'.getD (6 * h + 1) 0#64 ∧
      heWs'.getD (6 * tw + 1) 0#64 = heWs'.getD (6 * h) 0#64 ∧
      ∃ k', k' < cnt ∧ (auxWs'.getD k' 0#64).toNat = tw)
    (hPair : ∀ h, h < nhBv.toNat →
      let tw := (heWsO.getD (6 * h + 2) 0#64).toNat
      tw = nhBv.toNat ∨
      (tw < nhBv.toNat ∧ tw ≠ h ∧ (heWsO.getD (6 * tw + 2) 0#64).toNat = h ∧
       heWsO.getD (6 * tw) 0#64 = heWsO.getD (6 * h + 1) 0#64 ∧
       heWsO.getD (6 * tw + 1) 0#64 = heWsO.getD (6 * h) 0#64))
    (hLim : ∀ h, h < i2 → (heWsO.getD (6 * h + 2) 0#64).toNat < nhBv.toNat)
    (hClose : ∀ h1 h2, h1 < nhBv.toNat → h2 < nhBv.toNat →
      let a1 := heWsO.getD (6 * h1) 0#64; let b1 := heWsO.getD (6 * h1 + 1) 0#64
      let a2 := heWsO.getD (6 * h2) 0#64; let b2 := heWsO.getD (6 * h2 + 1) 0#64
      ((a1 = a2 ∧ b1 = b2) ∨ (a1 = b2 ∧ b1 = a2)) →
      (heWsO.getD (6 * h1 + 2) 0#64 = nhBv ↔ heWsO.getD (6 * h2 + 2) 0#64 = nhBv)) :
    VkPolyHeNonTwinPreserved heWs0 heWs' nhBv.toNat ∧
    (∀ h, h < nhBv.toNat →
      let tw := (heWs'.getD (6 * h + 2) 0#64).toNat
      tw = nhBv.toNat ∨
      (tw < nhBv.toNat ∧ tw ≠ h ∧ (heWs'.getD (6 * tw + 2) 0#64).toNat = h ∧
       heWs'.getD (6 * tw) 0#64 = heWs'.getD (6 * h + 1) 0#64 ∧
       heWs'.getD (6 * tw + 1) 0#64 = heWs'.getD (6 * h) 0#64)) ∧
    (∀ h, h < i2 + 1 → (heWs'.getD (6 * h + 2) 0#64).toNat < nhBv.toNat) ∧
    (∀ h1 h2, h1 < nhBv.toNat → h2 < nhBv.toNat →
      let a1 := heWs'.getD (6 * h1) 0#64; let b1 := heWs'.getD (6 * h1 + 1) 0#64
      let a2 := heWs'.getD (6 * h2) 0#64; let b2 := heWs'.getD (6 * h2 + 1) 0#64
      ((a1 = a2 ∧ b1 = b2) ∨ (a1 = b2 ∧ b1 = a2)) →
      (heWs'.getD (6 * h1 + 2) 0#64 = nhBv ↔ heWs'.getD (6 * h2 + 2) 0#64 = nhBv)) := by
  have hPr' : VkPolyHeNonTwinPreserved heWs0 heWs' nhBv.toNat :=
    rd_he_pres_trans (by omega) hPrO hPrP
  have hInIffJ : ∀ h, h < nhBv.toNat →
      ((∃ k, k < cnt ∧ (auxWsJ.getD k 0#64).toNat = h) ↔
       ((heWs0.getD (6 * h) 0#64 = va ∧ heWs0.getD (6 * h + 1) 0#64 = vb) ∨
        (heWs0.getD (6 * h) 0#64 = vb ∧ heWs0.getD (6 * h + 1) 0#64 = va))) := fun h hh => by
    constructor
    · rintro ⟨k, hk, hEq⟩
      have hM : auxWsJ.getD k 0#64 ∈ vkPolyRadialIncident heWs0 nhBv.toNat va vb := by
        rw [← hIncEq]; exact rd_mem_take_of_lt hk hAuxC
      have := ((rd_incident_mem_iff (by omega)).mp hM).2
      rwa [hEq] at this
    · intro hInc
      have hM : BitVec.ofNat 64 h ∈ auxWsJ.take cnt := by
        rw [hIncEq, rd_incident_mem_iff (by omega), vkPoly_bv64_ofNat_toNat (by omega)]
        exact ⟨hh, hInc⟩
      rcases List.getElem_of_mem hM with ⟨k, hk, hEq⟩
      have hLen : (auxWsJ.take cnt).length = cnt := by simp [Nat.min_eq_left hAuxC]
      refine ⟨k, by omega, ?_⟩
      rw [← rd_getD_take (by omega) hAuxC, rd_getD_eq_getElem hk, hEq,
        vkPoly_bv64_ofNat_toNat (by omega)]
  have hInJToP : ∀ h, (∃ k, k < cnt ∧ (auxWsJ.getD k 0#64).toNat = h) →
      ∃ k', k' < cnt ∧ (auxWs'.getD k' 0#64).toNat = h := by
    rintro h ⟨k, hk, hEq⟩
    rcases rd_perm_mem_exists hPerm.symm hAuxC hAuxC' hk with ⟨k', hk', hEq'⟩
    exact ⟨k', hk', by rw [hEq', hEq]⟩
  refine ⟨hPr', fun h hh => ?_, fun h hh => ?_, fun ha hb hha hhb hSame => ?_⟩
  · by_cases hIn : ∃ k, k < cnt ∧ (auxWsJ.getD k 0#64).toNat = h
    · rcases hInJToP h hIn with ⟨k', hk', hEq⟩
      have hi := hInvP k' hk'; dsimp only at hi; rw [hEq] at hi
      exact Or.inr ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1⟩
    · have hOut : ∀ k, k < cnt → (auxWsJ.getD k 0#64).toNat ≠ h :=
        fun k hk heq => hIn ⟨k, hk, heq⟩
      rw [hNonInc h hh hOut]
      rcases hPair h hh with hU | ⟨htLt, htNe, htBack, htV0, htV1⟩
      · exact Or.inl hU
      · right
        have hTwOut : ∀ k, k < cnt →
            (auxWsJ.getD k 0#64).toNat ≠ (heWsO.getD (6 * h + 2) 0#64).toNat := fun k hk heq => by
          let tw := (heWsO.getD (6 * h + 2) 0#64).toNat
          have hTInc := (hInIffJ tw htLt).mp ⟨k, hk, heq⟩
          have hv0 := rd_he_pres_v0 hPrO (by omega : 6 * h < heWs0.length)
          have hv1 := rd_he_pres_v1 hPrO (by omega : 6 * h + 1 < heWs0.length)
          have htv0 := rd_he_pres_v0 hPrO (by omega : 6 * tw < heWs0.length)
          have htv1 := rd_he_pres_v1 hPrO (by omega : 6 * tw + 1 < heWs0.length)
          rw [htv0, hv1] at htV0; rw [htv1, hv0] at htV1
          rw [htV0, htV1] at hTInc
          exact hIn ((hInIffJ h hh).mpr (by rcases hTInc with ⟨x, y⟩ | ⟨x, y⟩
                                            · exact Or.inr ⟨y, x⟩
                                            · exact Or.inl ⟨y, x⟩))
        rw [hNonInc _ htLt hTwOut,
            rd_he_pres_v0 hPr' (by omega), rd_he_pres_v1 hPr' (by omega),
            rd_he_pres_v0 hPr' (by omega), rd_he_pres_v1 hPr' (by omega),
            ← rd_he_pres_v0 hPrO (by omega), ← rd_he_pres_v1 hPrO (by omega),
            ← rd_he_pres_v0 hPrO (by omega), ← rd_he_pres_v1 hPrO (by omega)]
        exact ⟨htLt, htNe, htBack, htV0, htV1⟩
  · by_cases hIn : ∃ k, k < cnt ∧ (auxWsJ.getD k 0#64).toNat = h
    · rcases hInJToP h hIn with ⟨k', hk', hEq⟩
      have hi := hInvP k' hk'; dsimp only at hi; rw [hEq] at hi; exact hi.1
    · have hOut : ∀ k, k < cnt → (auxWsJ.getD k 0#64).toNat ≠ h :=
        fun k hk heq => hIn ⟨k, hk, heq⟩
      have hNeI2 : h ≠ i2 := fun heq => hIn (heq ▸ (hInIffJ i2 hi2Lt).mpr hI2Inc)
      rw [hNonInc h (by omega) hOut]; exact hLim h (by omega)
  · have hSame0 : (heWs0.getD (6 * ha) 0#64 = heWs0.getD (6 * hb) 0#64 ∧
        heWs0.getD (6 * ha + 1) 0#64 = heWs0.getD (6 * hb + 1) 0#64) ∨
       (heWs0.getD (6 * ha) 0#64 = heWs0.getD (6 * hb + 1) 0#64 ∧
        heWs0.getD (6 * ha + 1) 0#64 = heWs0.getD (6 * hb) 0#64) := by
      rwa [rd_he_pres_v0 hPr' (by omega : 6 * ha < heWs0.length),
        rd_he_pres_v1 hPr' (by omega : 6 * ha + 1 < heWs0.length),
        rd_he_pres_v0 hPr' (by omega : 6 * hb < heWs0.length),
        rd_he_pres_v1 hPr' (by omega : 6 * hb + 1 < heWs0.length)] at hSame
    have hSameO : (heWsO.getD (6 * ha) 0#64 = heWsO.getD (6 * hb) 0#64 ∧
        heWsO.getD (6 * ha + 1) 0#64 = heWsO.getD (6 * hb + 1) 0#64) ∨
       (heWsO.getD (6 * ha) 0#64 = heWsO.getD (6 * hb + 1) 0#64 ∧
        heWsO.getD (6 * ha + 1) 0#64 = heWsO.getD (6 * hb) 0#64) := by
      rwa [rd_he_pres_v0 hPrO (by omega : 6 * ha < heWs0.length),
        rd_he_pres_v1 hPrO (by omega : 6 * ha + 1 < heWs0.length),
        rd_he_pres_v0 hPrO (by omega : 6 * hb < heWs0.length),
        rd_he_pres_v1 hPrO (by omega : 6 * hb + 1 < heWs0.length)]
    have hInEq : (∃ k, k < cnt ∧ (auxWsJ.getD k 0#64).toNat = ha) ↔
        (∃ k, k < cnt ∧ (auxWsJ.getD k 0#64).toNat = hb) := by
      rw [hInIffJ ha hha, hInIffJ hb hhb]
      rcases hSame0 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2]
        exact ⟨fun h => by rcases h with ⟨x, y⟩ | ⟨x, y⟩; · exact Or.inr ⟨y, x⟩
                           exact Or.inl ⟨y, x⟩,
               fun h => by rcases h with ⟨x, y⟩ | ⟨x, y⟩; · exact Or.inr ⟨y, x⟩
                           exact Or.inl ⟨y, x⟩⟩
    by_cases haIn : ∃ k, k < cnt ∧ (auxWsJ.getD k 0#64).toNat = ha
    · have hbIn := hInEq.mp haIn
      rcases hInJToP ha haIn with ⟨ka, hka, hEqa⟩
      rcases hInJToP hb hbIn with ⟨kb, hkb, hEqb⟩
      have hia := hInvP ka hka; dsimp only at hia; rw [hEqa] at hia
      have hib := hInvP kb hkb; dsimp only at hib; rw [hEqb] at hib
      have hANe : heWs'.getD (6 * ha + 2) 0#64 ≠ nhBv := fun e => by
        have := congrArg BitVec.toNat e; omega
      have hBNe : heWs'.getD (6 * hb + 2) 0#64 ≠ nhBv := fun e => by
        have := congrArg BitVec.toNat e; omega
      exact ⟨fun h => absurd h hANe, fun h => absurd h hBNe⟩
    · have hbOut : ¬(∃ k, k < cnt ∧ (auxWsJ.getD k 0#64).toNat = hb) :=
        fun h => haIn (hInEq.mpr h)
      rw [hNonInc ha hha (fun k hk e => haIn ⟨k, hk, e⟩),
          hNonInc hb hhb (fun k hk e => hbOut ⟨k, hk, e⟩)]
      exact hClose ha hb hha hhb hSameO

end LeanQbe.T.Examples.BRep.Proofs
