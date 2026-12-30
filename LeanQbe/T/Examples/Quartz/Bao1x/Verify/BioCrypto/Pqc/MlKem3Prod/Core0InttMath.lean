/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0NttMath

/-!
# Core 0 Pure SWAR Gentleman-Sande INTT Equivalence (`Core0InttMath`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Pure Word-Level GS INTT Model -/

/-- Packed SWAR bias word `(k * q) * 2^16 + (k * q)` (valid for `k * q < 65536`). -/
def swarBiasWord (k : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (k * mlkemQ * 65536 + k * mlkemQ)

/-- Pre-reduction loop (`0x452..0x484`): SWAR Plantard by `Z_ONE` on all 128 words. -/
def inttPreRed (ws : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 128).map fun idx => swarPlantard32 (ws.getD idx 0#32) c0ZOne

/-- Single word-level SWAR GS layer (`0x498..0x4f0`). -/
def swarGsLayer (ws : List (BitVec 32)) (step offW biasK : Nat) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    let blk := idx / (2 * offW)
    let pos := idx % (2 * offW)
    let zu := zZu (2 * step - 1 - blk)
    if pos < offW then
      (swarGsBfly (ws.getD idx 0#32) (ws.getD (idx + offW) 0#32) (swarBiasWord biasK) zu).1
    else
      (swarGsBfly (ws.getD (idx - offW) 0#32) (ws.getD idx 0#32) (swarBiasWord biasK) zu).2

/-- Mid-reduction after L3 (`0x4fc..0x53c`): reduce `idx % 16 < 2` by `Z_ONE`. -/
def inttMid8 (ws : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    if idx % 16 < 2 then swarPlantard32 (ws.getD idx 0#32) c0ZOne
    else ws.getD idx 0#32

/-- Scalar halfword L6 butterfly (`0x56c..0x598`) fused with `Z_SCALE1888` and `Z_Z0_SCALE1888`. -/
def inttL6Half (u v : BitVec 16) : BitVec 16 × BitVec 16 :=
  let u32 := u.zeroExtend 32
  let v32 := v.zeroExtend 32
  let s := rvMulhu ((u32 + v32) * c0ZScale1888) c0Q
  let d := rvMulhu ((v32 + (c0Q <<< 4) - u32) * c0ZZ0Scale1888) c0Q
  (s.setWidth 16, d.setWidth 16)

/-- Word-level view of L6 (`0x554..0x59c`) over all 128 packed 32-bit words. -/
def inttL6Words (ws : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    if idx < 64 then
      let u := ws.getD idx 0#32
      let v := ws.getD (idx + 64) 0#32
      let lo := (inttL6Half (u.setWidth 16) (v.setWidth 16)).1
      let hi := (inttL6Half ((u >>> 16).setWidth 16) ((v >>> 16).setWidth 16)).1
      (hi.zeroExtend 32 <<< 16) ||| lo.zeroExtend 32
    else
      let u := ws.getD (idx - 64) 0#32
      let v := ws.getD idx 0#32
      let lo := (inttL6Half (u.setWidth 16) (v.setWidth 16)).2
      let hi := (inttL6Half ((u >>> 16).setWidth 16) ((v >>> 16).setWidth 16)).2
      (hi.zeroExtend 32 <<< 16) ||| lo.zeroExtend 32

/-- Complete `.L_intt_1c` transformation on a 128-word `POLY_A` buffer. -/
def fwInttWords (ws : List (BitVec 32)) : List (BitVec 32) :=
  let w0 := inttPreRed ws
  let w1 := swarGsLayer w0 64 1 1
  let w2 := swarGsLayer w1 32 2 2
  let w3 := swarGsLayer w2 16 4 4
  let w4 := swarGsLayer w3 8 8 8
  let w4m := inttMid8 w4
  let w5 := swarGsLayer w4m 4 16 4
  let w6 := swarGsLayer w5 2 32 8
  inttL6Words w6

theorem inttPreRed_length (ws : List (BitVec 32)) : (inttPreRed ws).length = 128 := by
  simp [inttPreRed]

theorem swarGsLayer_length (ws : List (BitVec 32)) (step offW biasK : Nat) :
    (swarGsLayer ws step offW biasK).length = 128 := by
  simp [swarGsLayer]

theorem inttMid8_length (ws : List (BitVec 32)) : (inttMid8 ws).length = 128 := by
  simp [inttMid8]

theorem inttL6Words_length (ws : List (BitVec 32)) : (inttL6Words ws).length = 128 := by
  simp [inttL6Words]

theorem fwInttWords_length (ws : List (BitVec 32)) : (fwInttWords ws).length = 128 := by
  simp [fwInttWords, inttL6Words]

/-! ## 2. Bias Word & Twiddle Sign Identities -/

theorem swarBiasWord_1 : swarBiasWord 1 = (c0Q <<< 16) ||| c0Q := by decide
theorem swarBiasWord_2 : swarBiasWord 2 = swarBiasWord 1 <<< 1 := by decide
theorem swarBiasWord_4 : swarBiasWord 4 = ((c0Q <<< 16) ||| c0Q) <<< 2 := by decide
theorem swarBiasWord_4_shift : swarBiasWord 4 = swarBiasWord 2 <<< 1 := by decide
theorem swarBiasWord_8 : swarBiasWord 8 = swarBiasWord 4 <<< 1 := by decide

theorem swarBiasWord_lanes (k : Nat) (hk : k * mlkemQ < 65536) :
    swarLo16 (swarBiasWord k).toNat = k * mlkemQ ∧
    swarHi16 (swarBiasWord k).toNat = k * mlkemQ := by
  unfold swarBiasWord swarLo16 swarHi16
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k * mlkemQ * 65536 + k * mlkemQ < 2 ^ 32)]
  exact ⟨by omega, by omega⟩

private theorem gs_twiddle_neg_fin :
    ∀ (L : Fin 6) (blk : Fin 64),
      let step := 2 ^ (L.val + 1)
      blk.val < step →
      (nttRootQ mlkemQ mlkemZeta (2 * step - 1 - blk.val) +
        invNttRootQ mlkemQ mlkemZeta (step + blk.val)) % mlkemQ = 0 := by
  decide +kernel

theorem gs_twiddle_neg (step blk : Nat)
    (hstep : step = 64 ∨ step = 32 ∨ step = 16 ∨ step = 8 ∨ step = 4 ∨ step = 2)
    (hblk : blk < step) :
    (nttRootQ mlkemQ mlkemZeta (2 * step - 1 - blk) +
      invNttRootQ mlkemQ mlkemZeta (step + blk)) % mlkemQ = 0 := by
  rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gs_twiddle_neg_fin ⟨5, by decide⟩ ⟨blk, hblk⟩ hblk
  · exact gs_twiddle_neg_fin ⟨4, by decide⟩ ⟨blk, by omega⟩ hblk
  · exact gs_twiddle_neg_fin ⟨3, by decide⟩ ⟨blk, by omega⟩ hblk
  · exact gs_twiddle_neg_fin ⟨2, by decide⟩ ⟨blk, by omega⟩ hblk
  · exact gs_twiddle_neg_fin ⟨1, by decide⟩ ⟨blk, by omega⟩ hblk
  · exact gs_twiddle_neg_fin ⟨0, by decide⟩ ⟨blk, by omega⟩ hblk

theorem gs_l6_consts_mod :
    (1888 % mlkemQ = (mlkemInv128 * 1976) % mlkemQ) ∧
    ((1932 + invNttRootQ mlkemQ mlkemZeta 1 * (mlkemInv128 * 1976)) % mlkemQ = 0) ∧
    ((mlkemNegInvPow32 * 1976) % mlkemQ = 1) := by
  decide +kernel

/-! ## 3. Modular Arithmetic & Single Butterfly Lemmas -/

private theorem list_getD_eq {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem c0ZOne_eq_bv :
    c0ZOne = BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 1) := by decide

private theorem mod_neg_twiddle_sub (u v biasK z invZ : Nat)
    (hle : u ≤ v + biasK * mlkemQ) (hneg : (z + invZ) % mlkemQ = 0) :
    ((v + biasK * mlkemQ - u) * z) % mlkemQ =
      (invZ * ((u % mlkemQ + mlkemQ - v % mlkemQ) % mlkemQ)) % mlkemQ := by
  have hvlt : v % mlkemQ < mlkemQ := Nat.mod_lt v (by decide)
  have h0 : ((z : Int) + (invZ : Int)) % 3329 = 0 := by
    have := congrArg (fun n : Nat => (n : Int)) hneg
    rw [Int.natCast_emod, Int.natCast_add] at this
    exact this
  have hq : (mlkemQ : Int) = 3329 := rfl
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  rw [Int.natCast_emod, Int.natCast_mul, Int.ofNat_sub hle, Int.natCast_add, Int.natCast_mul,
    Int.natCast_emod, Int.natCast_mul, Int.mul_emod (invZ : Int), Int.natCast_emod,
    Int.ofNat_sub (by omega), Int.natCast_add, Int.natCast_emod, Int.natCast_emod, hq]
  rw [Int.emod_emod, ← Int.mul_emod, Int.mul_emod _ (z : Int),
    show ((v : Int) + (biasK : Int) * 3329 - (u : Int)) % 3329 =
      (-((u : Int) % 3329 + 3329 - (v : Int) % 3329)) % 3329 by omega,
    show (z : Int) % 3329 = (-(invZ : Int)) % 3329 by omega, ← Int.mul_emod]
  congr 1
  grind

/-- Lane bounds and modular semantics of a single SWAR GS butterfly. -/
theorem swarGsBfly_lanes (u v : BitVec 32) (biasK z invZ mU mV : Nat)
    (hbias : mU ≤ biasK) (hsum : (mU + mV) * mlkemQ < 65536)
    (hdiff : (mV + biasK) * mlkemQ < 65536)
    (huLo : swarLo16 u.toNat < mU * mlkemQ) (huHi : swarHi16 u.toNat < mU * mlkemQ)
    (hvLo : swarLo16 v.toNat < mV * mlkemQ) (hvHi : swarHi16 v.toNat < mV * mlkemQ)
    (hneg : (z + invZ) % mlkemQ = 0) :
    let (u', v') := swarGsBfly u v (swarBiasWord biasK)
      (BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 z))
    swarLo16 u'.toNat < (mU + mV) * mlkemQ ∧
    swarHi16 u'.toNat < (mU + mV) * mlkemQ ∧
    swarLo16 v'.toNat < mlkemQ ∧
    swarHi16 v'.toNat < mlkemQ ∧
    swarLo16 u'.toNat % mlkemQ = (swarLo16 u.toNat % mlkemQ + swarLo16 v.toNat % mlkemQ) % mlkemQ ∧
    swarHi16 u'.toNat % mlkemQ = (swarHi16 u.toNat % mlkemQ + swarHi16 v.toNat % mlkemQ) % mlkemQ ∧
    swarLo16 v'.toNat =
      (invZ * ((swarLo16 u.toNat % mlkemQ +
        mlkemQ - swarLo16 v.toNat % mlkemQ) % mlkemQ)) % mlkemQ ∧
    swarHi16 v'.toNat =
      (invZ * ((swarHi16 u.toNat % mlkemQ +
        mlkemQ - swarHi16 v.toNat % mlkemQ) % mlkemQ)) % mlkemQ := by
  dsimp only [swarGsBfly]
  have hmulUV : (mU + mV) * mlkemQ = mU * mlkemQ + mV * mlkemQ := Nat.add_mul _ _ _
  have hmulVB : (mV + biasK) * mlkemQ = mV * mlkemQ + biasK * mlkemQ := Nat.add_mul _ _ _
  have hmuBk : mU * mlkemQ ≤ biasK * mlkemQ := Nat.mul_le_mul_right _ hbias
  have ⟨hbLo, hbHi⟩ := swarBiasWord_lanes biasK (by omega)
  have hadd := swar16_bv_add u v (by omega) (by omega)
  have hvb := swar16_bv_add v (swarBiasWord biasK) (by rw [hbLo]; omega) (by rw [hbHi]; omega)
  have hsub := swar16_bv_sub (v + swarBiasWord biasK) u
    (by rw [hvb.1, hbLo]; omega) (by rw [hvb.2, hbHi]; omega)
  obtain ⟨hpLo, hpHi, _, _⟩ := swarPlantard32_lanes (v + swarBiasWord biasK - u) z
  rw [hadd.1, hadd.2, hpLo, hpHi, hsub.1, hsub.2, hvb.1, hvb.2, hbLo, hbHi]
  refine ⟨by omega, by omega, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    by rw [Nat.add_mod], by rw [Nat.add_mod],
    mod_neg_twiddle_sub _ _ biasK z invZ (by omega) hneg,
    mod_neg_twiddle_sub _ _ biasK z invZ (by omega) hneg⟩

/-- Pre-reduction maps every lane to `< q` while preserving all coefficients modulo `q`. -/
theorem inttPreRed_spec (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    (∀ idx < 128,
      swarLo16 ((inttPreRed ws).getD idx 0#32).toNat < mlkemQ ∧
      swarHi16 ((inttPreRed ws).getD idx 0#32).toNat < mlkemQ) ∧
    (wordsToU16Poly (inttPreRed ws)).map (· % mlkemQ) =
      (wordsToU16Poly ws).map (· % mlkemQ) := by
  have hlane : ∀ idx < 128,
      swarLo16 ((inttPreRed ws).getD idx 0#32).toNat = swarLo16 (ws.getD idx 0#32).toNat % mlkemQ ∧
      swarHi16 ((inttPreRed ws).getD idx 0#32).toNat =
        swarHi16 (ws.getD idx 0#32).toNat % mlkemQ := by
    intro idx hidx
    rw [show (inttPreRed ws).getD idx 0#32 = swarPlantard32 (ws.getD idx 0#32) c0ZOne by
      simp [inttPreRed, List.getD_eq_getElem?_getD, hidx], c0ZOne_eq_bv]
    obtain ⟨h1, h2, _, _⟩ := swarPlantard32_lanes (ws.getD idx 0#32) 1
    simpa [Nat.mul_one] using And.intro h1 h2
  refine ⟨fun idx hidx => ?_, ?_⟩
  · have ⟨h1, h2⟩ := hlane idx hidx
    rw [h1, h2]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  · apply List.ext_getElem (by simp [wordsToU16Poly_length, inttPreRed_length, hlen])
    intro j hj _
    have hj256 : j < 256 := by simpa [wordsToU16Poly_length, inttPreRed_length] using hj
    rw [List.getElem_map, List.getElem_map,
      ← list_getD_eq _ j 0 (by rw [wordsToU16Poly_length, inttPreRed_length]; omega),
      ← list_getD_eq _ j 0 (by rw [wordsToU16Poly_length, hlen]; omega),
      swarLane_eq_wordsToU16Poly_getD _ j (by rw [inttPreRed_length]; omega),
      swarLane_eq_wordsToU16Poly_getD _ j (by rw [hlen]; omega)]
    have ⟨h1, h2⟩ := hlane (j / 2) (by omega)
    unfold swarLane
    by_cases hev : j % 2 = 0 <;> simp only [hev, ↓reduceIte, h1, h2, Nat.mod_mod]

/-- One word-level SWAR GS layer (L0..L5) preserves the per-index multiplier bound and matches
`invNttLayerQ mlkemQ mlkemZeta` modulo `q = 3329` on all 256 coefficients. -/
theorem swarGsLayer_spec (ws : List (BitVec 32)) (step offW biasK : Nat)
    (mIn mOut : Nat → Nat)
    (hlen : ws.length = 128) (hoff : 0 < offW) (hsz : step * (2 * offW) = 128)
    (hstep : step = 64 ∨ step = 32 ∨ step = 16 ∨ step = 8 ∨ step = 4 ∨ step = 2)
    (hin : ∀ idx < 128,
      swarLo16 (ws.getD idx 0#32).toNat < mIn idx * mlkemQ ∧
      swarHi16 (ws.getD idx 0#32).toNat < mIn idx * mlkemQ)
    (hstepBnd : ∀ idx < 128, idx % (2 * offW) < offW →
      mIn idx ≤ biasK ∧
      (mIn idx + mIn (idx + offW)) * mlkemQ < 65536 ∧
      (mIn (idx + offW) + biasK) * mlkemQ < 65536 ∧
      mIn idx + mIn (idx + offW) ≤ mOut idx)
    (hhiBnd : ∀ idx < 128, ¬(idx % (2 * offW) < offW) → 1 ≤ mOut idx) :
    let ws' := swarGsLayer ws step offW biasK
    (∀ idx < 128,
      swarLo16 (ws'.getD idx 0#32).toNat < mOut idx * mlkemQ ∧
      swarHi16 (ws'.getD idx 0#32).toNat < mOut idx * mlkemQ) ∧
    (wordsToU16Poly ws').map (· % mlkemQ) =
      invNttLayerQ mlkemQ mlkemZeta ((wordsToU16Poly ws).map (· % mlkemQ)) step (2 * offW) := by
  intro ws'
  have hget : ∀ idx < 128, ws'.getD idx 0#32 =
      let zu := zZu (2 * step - 1 - idx / (2 * offW))
      if idx % (2 * offW) < offW then
        (swarGsBfly (ws.getD idx 0#32) (ws.getD (idx + offW) 0#32) (swarBiasWord biasK) zu).1
      else
        (swarGsBfly (ws.getD (idx - offW) 0#32) (ws.getD idx 0#32) (swarBiasWord biasK) zu).2 := by
    intro idx hidx
    simp [ws', swarGsLayer, List.getD_eq_getElem?_getD, hidx]
  have hblkLt : ∀ idx < 128, idx / (2 * offW) < step := fun idx hi =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hsz]; exact hi)
  have hpartnerHi : ∀ idx < 128, idx % (2 * offW) < offW → idx + offW < 128 := fun idx hi hp => by
    have hdm := Nat.div_add_mod idx (2 * offW)
    have hmul : (idx / (2 * offW) + 1) * (2 * offW) ≤ 128 := by
      rw [← hsz]
      exact Nat.mul_le_mul_right _ (hblkLt idx hi)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (idx / (2 * offW))] at hmul
    omega
  have hpartnerLo : ∀ idx < 128, ¬(idx % (2 * offW) < offW) →
      idx - offW < 128 ∧ (idx - offW) % (2 * offW) < offW ∧
      (idx - offW) + offW = idx := fun idx hi hp => by
    have hdm := Nat.div_add_mod idx (2 * offW)
    have hrem := Nat.mod_lt idx (by omega : 0 < 2 * offW)
    have hre : idx - offW = (idx % (2 * offW) - offW) + (idx / (2 * offW)) * (2 * offW) := by
      rw [Nat.mul_comm (idx / (2 * offW))]
      omega
    have hmod : (idx - offW) % (2 * offW) = idx % (2 * offW) - offW := by
      rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega, by omega⟩
  refine ⟨fun idx hidx => ?_, ?_⟩
  · rw [hget idx hidx]
    dsimp only
    by_cases hpos : idx % (2 * offW) < offW
    · rw [ite_eq_left hpos]
      have ⟨hb1, hb2, hb3, hb4⟩ := hstepBnd idx hidx hpos
      have ⟨hu1, hu2⟩ := hin idx hidx
      have ⟨hv1, hv2⟩ := hin (idx + offW) (hpartnerHi idx hidx hpos)
      have hc := swarGsBfly_lanes (ws.getD idx 0#32) (ws.getD (idx + offW) 0#32) biasK
        (nttRootQ mlkemQ mlkemZeta (2 * step - 1 - idx / (2 * offW)))
        (invNttRootQ mlkemQ mlkemZeta (step + idx / (2 * offW)))
        (mIn idx) (mIn (idx + offW)) hb1 hb2 hb3 hu1 hu2 hv1 hv2
        (gs_twiddle_neg step _ hstep (hblkLt idx hidx))
      have hle : (mIn idx + mIn (idx + offW)) * mlkemQ ≤ mOut idx * mlkemQ :=
        Nat.mul_le_mul_right _ hb4
      exact ⟨Nat.lt_of_lt_of_le hc.1 hle, Nat.lt_of_lt_of_le hc.2.1 hle⟩
    · rw [ite_eq_right hpos]
      have ⟨hsubLt, hsubPos, hsubAdd⟩ := hpartnerLo idx hidx hpos
      have ⟨hb1, hb2, hb3, _⟩ := hstepBnd (idx - offW) hsubLt hsubPos
      have ⟨hu1, hu2⟩ := hin (idx - offW) hsubLt
      have ⟨hv1, hv2⟩ := hin idx hidx
      rw [hsubAdd] at hb2 hb3
      have hc := swarGsBfly_lanes (ws.getD (idx - offW) 0#32) (ws.getD idx 0#32) biasK
        (nttRootQ mlkemQ mlkemZeta (2 * step - 1 - idx / (2 * offW)))
        (invNttRootQ mlkemQ mlkemZeta (step + idx / (2 * offW)))
        (mIn (idx - offW)) (mIn idx) hb1 hb2 hb3 hu1 hu2 hv1 hv2
        (gs_twiddle_neg step _ hstep (hblkLt idx hidx))
      have hle : mlkemQ ≤ mOut idx * mlkemQ := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right mlkemQ (hhiBnd idx hidx hpos)
      exact ⟨Nat.lt_of_lt_of_le hc.2.2.1 hle, Nat.lt_of_lt_of_le hc.2.2.2.1 hle⟩
  · apply List.ext_getElem (by
      simp [wordsToU16Poly_length, ws', swarGsLayer_length, invNttLayerQ_length, mlkemN])
    intro j hj _
    have hj256 : j < mlkemN := by
      simpa [wordsToU16Poly_length, ws', swarGsLayer_length, mlkemN] using hj
    have hidx : j / 2 < 128 := by
      unfold mlkemN at hj256
      omega
    rw [List.getElem_map,
      ← list_getD_eq (wordsToU16Poly ws') j 0 (by
        rw [wordsToU16Poly_length, swarGsLayer_length]
        exact hj256),
      swarLane_eq_wordsToU16Poly_getD ws' j (by rw [swarGsLayer_length]; exact hj256),
      ← list_getD_eq (invNttLayerQ _ _ _ _ _) j 0 (by rw [invNttLayerQ_length]; exact hj256)]
    unfold invNttLayerQ
    rw [getD_gsLayerGen mlkemQ _ _ step (2 * offW) j hj256]
    have hdivEq : j / (2 * (2 * offW)) = (j / 2) / (2 * offW) :=
      (Nat.div_div_eq_div_mul j 2 (2 * offW)).symm
    have hposIff : j % (2 * (2 * offW)) < 2 * offW ↔ (j / 2) % (2 * offW) < offW := by
      have hdm1 := Nat.div_add_mod j (2 * (2 * offW))
      have hdm2 := Nat.div_add_mod (j / 2) (2 * offW)
      have hdm3 := Nat.div_add_mod j 2
      have hassoc : 2 * (2 * offW) * (j / 2 / (2 * offW)) =
          2 * ((2 * offW) * (j / 2 / (2 * offW))) := Nat.mul_assoc _ _ _
      rw [hdivEq, hassoc] at hdm1
      omega
    have hgetMod : ∀ k < 256,
        ((wordsToU16Poly ws).map (· % mlkemQ)).getD k 0 = swarLane ws k % mlkemQ := fun k hk => by
      rw [list_getD_eq _ k 0 (by rw [List.length_map, wordsToU16Poly_length, hlen]; exact hk),
        List.getElem_map, ← list_getD_eq (wordsToU16Poly ws) k 0 (by
          rw [wordsToU16Poly_length, hlen]
          exact hk),
        swarLane_eq_wordsToU16Poly_getD ws k (by rw [hlen]; exact hk)]
    rw [hdivEq]
    by_cases hpos : (j / 2) % (2 * offW) < offW
    · rw [ite_eq_left (hposIff.mpr hpos), hgetMod j (by unfold mlkemN at hj256; omega),
        hgetMod (j + 2 * offW) (by have := hpartnerHi (j / 2) hidx hpos; omega)]
      have ⟨hb1, hb2, hb3, _⟩ := hstepBnd (j / 2) hidx hpos
      have ⟨hu1, hu2⟩ := hin (j / 2) hidx
      have ⟨hv1, hv2⟩ := hin (j / 2 + offW) (hpartnerHi (j / 2) hidx hpos)
      have hc := swarGsBfly_lanes (ws.getD (j / 2) 0#32) (ws.getD (j / 2 + offW) 0#32) biasK
        (nttRootQ mlkemQ mlkemZeta (2 * step - 1 - (j / 2) / (2 * offW)))
        (invNttRootQ mlkemQ mlkemZeta (step + (j / 2) / (2 * offW)))
        (mIn (j / 2)) (mIn (j / 2 + offW)) hb1 hb2 hb3 hu1 hu2 hv1 hv2
        (gs_twiddle_neg step _ hstep (hblkLt (j / 2) hidx))
      unfold swarLane
      rw [hget (j / 2) hidx]
      dsimp only
      rw [ite_eq_left hpos, show (j + 2 * offW) / 2 = j / 2 + offW by omega,
        show (j + 2 * offW) % 2 = j % 2 by omega]
      by_cases hev : j % 2 = 0 <;> simp only [hev, ↓reduceIte]
      · exact hc.2.2.2.2.1
      · exact hc.2.2.2.2.2.1
    · rw [ite_eq_right (fun h => hpos (hposIff.mp h))]
      have ⟨hsubLt, hsubPos, hsubAdd⟩ := hpartnerLo (j / 2) hidx hpos
      have hjge : 2 * offW ≤ j := by omega
      rw [hgetMod (j - 2 * offW) (by unfold mlkemN at hj256; omega),
        hgetMod j (by unfold mlkemN at hj256; omega), Nat.mod_mod]
      have ⟨hb1, hb2, hb3, _⟩ := hstepBnd (j / 2 - offW) hsubLt hsubPos
      have ⟨hu1, hu2⟩ := hin (j / 2 - offW) hsubLt
      have ⟨hv1, hv2⟩ := hin (j / 2) hidx
      rw [hsubAdd] at hb2 hb3
      have hc := swarGsBfly_lanes (ws.getD (j / 2 - offW) 0#32) (ws.getD (j / 2) 0#32) biasK
        (nttRootQ mlkemQ mlkemZeta (2 * step - 1 - (j / 2) / (2 * offW)))
        (invNttRootQ mlkemQ mlkemZeta (step + (j / 2) / (2 * offW)))
        (mIn (j / 2 - offW)) (mIn (j / 2)) hb1 hb2 hb3 hu1 hu2 hv1 hv2
        (gs_twiddle_neg step _ hstep (hblkLt (j / 2) hidx))
      unfold swarLane
      rw [hget (j / 2) hidx]
      dsimp only
      rw [ite_eq_right hpos, show (j - 2 * offW) / 2 = j / 2 - offW by omega,
        show (j - 2 * offW) % 2 = j % 2 by omega]
      unfold zZu
      dsimp only at hc
      by_cases hev : j % 2 = 0 <;> simp only [hev, ↓reduceIte, hc.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2, Nat.mod_mod]

/-- Mid-reduction after L3 brings every word to `< 4 * q` while preserving all coeffs mod `q`. -/
theorem inttMid8_spec (ws : List (BitVec 32)) (hlen : ws.length = 128)
    (hin : ∀ idx < 128, ¬(idx % 16 < 2) →
      swarLo16 (ws.getD idx 0#32).toNat < 4 * mlkemQ ∧
      swarHi16 (ws.getD idx 0#32).toNat < 4 * mlkemQ) :
    (∀ idx < 128,
      swarLo16 ((inttMid8 ws).getD idx 0#32).toNat < 4 * mlkemQ ∧
      swarHi16 ((inttMid8 ws).getD idx 0#32).toNat < 4 * mlkemQ) ∧
    (wordsToU16Poly (inttMid8 ws)).map (· % mlkemQ) =
      (wordsToU16Poly ws).map (· % mlkemQ) := by
  have hlane : ∀ idx < 128,
      swarLo16 ((inttMid8 ws).getD idx 0#32).toNat < 4 * mlkemQ ∧
      swarHi16 ((inttMid8 ws).getD idx 0#32).toNat < 4 * mlkemQ ∧
      swarLo16 ((inttMid8 ws).getD idx 0#32).toNat % mlkemQ =
        swarLo16 (ws.getD idx 0#32).toNat % mlkemQ ∧
      swarHi16 ((inttMid8 ws).getD idx 0#32).toNat % mlkemQ =
        swarHi16 (ws.getD idx 0#32).toNat % mlkemQ := by
    intro idx hidx
    rw [show (inttMid8 ws).getD idx 0#32 =
        if idx % 16 < 2 then swarPlantard32 (ws.getD idx 0#32) c0ZOne else ws.getD idx 0#32 by
      simp [inttMid8, List.getD_eq_getElem?_getD, hidx]]
    by_cases hlt : idx % 16 < 2
    · rw [ite_eq_left hlt, c0ZOne_eq_bv]
      obtain ⟨h1, h2, h3, h4⟩ := swarPlantard32_lanes (ws.getD idx 0#32) 1
      rw [h1, h2, Nat.mul_one, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]
      exact ⟨by unfold mlkemQ at *; omega, by unfold mlkemQ at *; omega, rfl, rfl⟩
    · rw [ite_eq_right hlt]
      have ⟨h1, h2⟩ := hin idx hidx hlt
      exact ⟨h1, h2, rfl, rfl⟩
  refine ⟨fun idx hidx => ⟨(hlane idx hidx).1, (hlane idx hidx).2.1⟩, ?_⟩
  apply List.ext_getElem (by simp [wordsToU16Poly_length, inttMid8_length, hlen])
  intro j hj _
  have hj256 : j < 256 := by simpa [wordsToU16Poly_length, inttMid8_length] using hj
  rw [List.getElem_map, List.getElem_map,
    ← list_getD_eq _ j 0 (by rw [wordsToU16Poly_length, inttMid8_length]; omega),
    ← list_getD_eq _ j 0 (by rw [wordsToU16Poly_length, hlen]; omega),
    swarLane_eq_wordsToU16Poly_getD _ j (by rw [inttMid8_length]; omega),
    swarLane_eq_wordsToU16Poly_getD _ j (by rw [hlen]; omega)]
  have hp := hlane (j / 2) (by omega)
  unfold swarLane
  by_cases hev : j % 2 = 0 <;> simp only [hev, ↓reduceIte]
  · exact hp.2.2.1
  · exact hp.2.2.2

/-- Single scalar L6 halfword butterfly matches `invNttLayerQ` scaled by `inv128 * 1976`. -/
theorem inttL6Half_spec (u v : BitVec 16)
    (hu : u.toNat < 16 * mlkemQ) (hv : v.toNat < 16 * mlkemQ) :
    let (u', v') := inttL6Half u v
    u'.toNat < mlkemQ ∧ v'.toNat < mlkemQ ∧
    u'.toNat = (((u.toNat % mlkemQ +
      v.toNat % mlkemQ) % mlkemQ * mlkemInv128) % mlkemQ * 1976) % mlkemQ ∧
    v'.toNat = (((invNttRootQ mlkemQ mlkemZeta 1 *
      ((u.toNat % mlkemQ + mlkemQ - v.toNat % mlkemQ) % mlkemQ)) % mlkemQ *
      mlkemInv128) % mlkemQ * 1976) % mlkemQ := by
  dsimp only [inttL6Half]
  rw [rvMulhu_plantardU, rvMulhu_plantardU, c0ZScale1888_eq, c0ZZ0Scale1888_eq]
  have h16q : (c0Q <<< 4).toNat = 16 * mlkemQ := by decide
  have hu32 : (u.zeroExtend 32).toNat = u.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 32)]
  have hv32 : (v.zeroExtend 32).toNat = v.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
  have hsToNat : (u.zeroExtend 32 + v.zeroExtend 32).toNat = u.toNat + v.toNat := by
    rw [BitVec.toNat_add, hu32, hv32, Nat.mod_eq_of_lt (by unfold mlkemQ at *; omega)]
  have hdToNat : (v.zeroExtend 32 + (c0Q <<< 4) - u.zeroExtend 32).toNat =
      v.toNat + 16 * mlkemQ - u.toNat := by
    have hadd : (v.zeroExtend 32 + (c0Q <<< 4)).toNat = v.toNat + 16 * mlkemQ := by
      rw [BitVec.toNat_add, hv32, h16q, Nat.mod_eq_of_lt (by unfold mlkemQ at *; omega)]
    rw [BitVec.toNat_sub, hadd, hu32,
      show 2 ^ 32 - u.toNat + (v.toNat + 16 * mlkemQ) =
        (v.toNat + 16 * mlkemQ - u.toNat) + 2 ^ 32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold mlkemQ at *; omega)]
  rw [hsToNat, hdToNat,
    (mlkem_plantardU_exact (u.toNat + v.toNat) 1888 (by unfold mlkemQ at *; omega)).1,
    (mlkem_plantardU_exact (v.toNat + 16 * mlkemQ - u.toNat) 1932 (by unfold mlkemQ at *; omega)).1]
  have hsw : ∀ x : Nat, x < mlkemQ → ((BitVec.ofNat 32 x).setWidth 16).toNat = x := fun x hx => by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))]
  have hlt1 : ((u.toNat + v.toNat) * 1888) % mlkemQ < mlkemQ := Nat.mod_lt _ (by decide)
  have hlt2 : ((v.toNat + 16 * mlkemQ - u.toNat) * 1932) % mlkemQ < mlkemQ :=
    Nat.mod_lt _ (by decide)
  rw [hsw _ hlt1, hsw _ hlt2]
  have ⟨hc1, hc2, _⟩ := gs_l6_consts_mod
  have hmul3 : ∀ a b c : Nat, ((a * b) % mlkemQ * c) % mlkemQ = (a * (b * c)) % mlkemQ :=
    fun a b c => by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
  refine ⟨hlt1, hlt2, ?_, ?_⟩
  · rw [hmul3, Nat.mul_mod _ (mlkemInv128 * 1976), Nat.mod_mod, ← hc1, ← Nat.mul_mod,
      Nat.mul_mod (u.toNat + v.toNat), Nat.add_mod u.toNat v.toNat, ← Nat.mul_mod]
  · rw [mod_neg_twiddle_sub u.toNat v.toNat 16 1932
      (invNttRootQ mlkemQ mlkemZeta 1 * (mlkemInv128 * 1976)) (by omega) hc2,
      hmul3, hmul3, Nat.mul_assoc (invNttRootQ mlkemQ mlkemZeta 1),
      Nat.mul_comm (mlkemInv128 * 1976), ← Nat.mul_assoc]

private theorem bv16_pack_or_eq_add (lo hi : BitVec 16) :
    ((hi.zeroExtend 32 <<< 16) ||| lo.zeroExtend 32).toNat = hi.toNat * 65536 + lo.toNat := by
  have hltLo : lo.toNat < 65536 := lo.isLt
  have hltHi : hi.toNat < 65536 := hi.isLt
  have heq : (hi.zeroExtend 32 <<< 16) ||| lo.zeroExtend 32 =
      BitVec.ofNat 32 (hi.toNat * 65536 + lo.toNat) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hiLt
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
    have htest : (hi.toNat * 65536 + lo.toNat).testBit i =
        (if i < 16 then lo.toNat.testBit i else hi.toNat.testBit (i - 16)) := by
      rw [show hi.toNat * 65536 + lo.toNat = lo.toNat + 2 ^ 16 * hi.toNat by omega]
      by_cases h16 : i < 16
      · have hpow : 2 ^ 16 = 2 ^ i * (2 * 2 ^ (15 - i)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]
          congr 1
          omega
        simp only [h16, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq, hpow, Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
      · have hpow : 2 ^ i = 2 ^ 16 * 2 ^ (i - 16) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        simp only [h16, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq, hpow,
          ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 16),
          Nat.div_eq_of_lt hltLo, Nat.zero_add]
    rw [htest]
    by_cases h16 : i < 16
    · simp [hiLt, h16, BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat]
    · simp [hiLt, h16, show 16 ≤ i by omega, show i - 16 < 16 by omega,
        show i - 16 < 32 by omega, BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Word-level L6 matches `invNttLayerQ ... 1 128` followed by `inv128 * 1976` scaling. -/
theorem inttL6Words_spec (ws : List (BitVec 32)) (hlen : ws.length = 128)
    (hin : ∀ idx < 128,
      swarLo16 (ws.getD idx 0#32).toNat < 16 * mlkemQ ∧
      swarHi16 (ws.getD idx 0#32).toNat < 16 * mlkemQ) :
    (∀ c ∈ wordsToU16Poly (inttL6Words ws), c < mlkemQ) ∧
    wordsToU16Poly (inttL6Words ws) =
      ((invNttLayerQ mlkemQ mlkemZeta ((wordsToU16Poly ws).map (· % mlkemQ)) 1 128).map
        (fun c => (c * mlkemInv128) % mlkemQ)).map (fun c => (c * 1976) % mlkemQ) := by
  have hpack : ∀ (lo hi : BitVec 16),
      swarLo16 ((hi.zeroExtend 32 <<< 16) ||| lo.zeroExtend 32).toNat = lo.toNat ∧
      swarHi16 ((hi.zeroExtend 32 <<< 16) ||| lo.zeroExtend 32).toNat = hi.toNat := fun lo hi => by
    have := lo.isLt
    unfold swarLo16 swarHi16
    rw [bv16_pack_or_eq_add]
    exact ⟨by omega, by omega⟩
  have hsw16 : ∀ (w : BitVec 32),
      (w.setWidth 16).toNat = swarLo16 w.toNat ∧
      ((w >>> 16).setWidth 16).toNat = swarHi16 w.toNat := fun w => by
    have := w.isLt
    unfold swarLo16 swarHi16
    refine ⟨by rw [BitVec.toNat_setWidth], ?_⟩
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
  have hgetMod : ∀ k < 256,
      ((wordsToU16Poly ws).map (· % mlkemQ)).getD k 0 = swarLane ws k % mlkemQ := fun k hk => by
    rw [list_getD_eq _ k 0 (by rw [List.length_map, wordsToU16Poly_length, hlen]; exact hk),
      List.getElem_map, ← list_getD_eq (wordsToU16Poly ws) k 0 (by
        rw [wordsToU16Poly_length, hlen]
        exact hk),
      swarLane_eq_wordsToU16Poly_getD ws k (by rw [hlen]; exact hk)]
  have hEq : wordsToU16Poly (inttL6Words ws) =
      ((invNttLayerQ mlkemQ mlkemZeta ((wordsToU16Poly ws).map (· % mlkemQ)) 1 128).map
        (fun c => (c * mlkemInv128) % mlkemQ)).map (fun c => (c * 1976) % mlkemQ) := by
    apply List.ext_getElem (by
      simp [wordsToU16Poly_length, inttL6Words_length, invNttLayerQ_length, mlkemN])
    intro j hj _
    have hj256 : j < mlkemN := by
      simpa [wordsToU16Poly_length, inttL6Words_length, mlkemN] using hj
    have hidx : j / 2 < 128 := by
      unfold mlkemN at hj256
      omega
    rw [List.getElem_map, List.getElem_map,
      ← list_getD_eq (wordsToU16Poly (inttL6Words ws)) j 0
        (by rw [wordsToU16Poly_length, inttL6Words_length]; exact hj256),
      swarLane_eq_wordsToU16Poly_getD _ j (by rw [inttL6Words_length]; exact hj256),
      ← list_getD_eq (invNttLayerQ _ _ _ _ _) j 0 (by rw [invNttLayerQ_length]; exact hj256)]
    unfold invNttLayerQ
    have hj256' : j < 256 := hj256
    rw [getD_gsLayerGen mlkemQ _ _ 1 128 j hj256, show 2 * 128 = 256 by decide,
      Nat.mod_eq_of_lt hj256', Nat.div_eq_of_lt hj256', Nat.add_zero]
    have hget : (inttL6Words ws).getD (j / 2) 0#32 =
        if j / 2 < 64 then
          let u := ws.getD (j / 2) 0#32
          let v := ws.getD (j / 2 + 64) 0#32
          ((inttL6Half ((u >>> 16).setWidth 16)
            ((v >>> 16).setWidth 16)).1.zeroExtend 32 <<< 16) |||
            (inttL6Half (u.setWidth 16) (v.setWidth 16)).1.zeroExtend 32
        else
          let u := ws.getD (j / 2 - 64) 0#32
          let v := ws.getD (j / 2) 0#32
          ((inttL6Half ((u >>> 16).setWidth 16)
            ((v >>> 16).setWidth 16)).2.zeroExtend 32 <<< 16) |||
            (inttL6Half (u.setWidth 16) (v.setWidth 16)).2.zeroExtend 32 := by
      simp [inttL6Words, List.getD_eq_getElem?_getD, hidx]
    by_cases h64 : j / 2 < 64
    · rw [ite_eq_left (by omega : j < 128), hgetMod j (by omega), hgetMod (j + 128) (by omega)]
      unfold swarLane
      rw [hget, ite_eq_left h64, show (j + 128) / 2 = j / 2 + 64 by omega,
        show (j + 128) % 2 = j % 2 by omega]
      dsimp only
      have ⟨hu1, hu2⟩ := hin (j / 2) hidx
      have ⟨hv1, hv2⟩ := hin (j / 2 + 64) (by omega)
      by_cases hev : j % 2 = 0
      · simp only [hev, ↓reduceIte, (hpack _ _).1]
        have hs := inttL6Half_spec ((ws.getD (j / 2) 0#32).setWidth 16)
          ((ws.getD (j / 2 + 64) 0#32).setWidth 16)
          (by rw [(hsw16 _).1]; exact hu1) (by rw [(hsw16 _).1]; exact hv1)
        dsimp only at hs
        rw [hs.2.2.1, (hsw16 _).1, (hsw16 _).1]
      · simp only [hev, ↓reduceIte, (hpack _ _).2]
        have hs := inttL6Half_spec (((ws.getD (j / 2) 0#32) >>> 16).setWidth 16)
          (((ws.getD (j / 2 + 64) 0#32) >>> 16).setWidth 16)
          (by rw [(hsw16 _).2]; exact hu2) (by rw [(hsw16 _).2]; exact hv2)
        dsimp only at hs
        rw [hs.2.2.1, (hsw16 _).2, (hsw16 _).2]
    · rw [ite_eq_right (by omega : ¬(j < 128)), hgetMod (j - 128) (by omega),
        hgetMod j (by omega), Nat.mod_mod]
      unfold swarLane
      rw [hget, ite_eq_right h64, show (j - 128) / 2 = j / 2 - 64 by omega,
        show (j - 128) % 2 = j % 2 by omega]
      dsimp only
      have ⟨hu1, hu2⟩ := hin (j / 2 - 64) (by omega)
      have ⟨hv1, hv2⟩ := hin (j / 2) hidx
      by_cases hev : j % 2 = 0
      · simp only [hev, ↓reduceIte, (hpack _ _).1]
        have hs := inttL6Half_spec ((ws.getD (j / 2 - 64) 0#32).setWidth 16)
          ((ws.getD (j / 2) 0#32).setWidth 16)
          (by rw [(hsw16 _).1]; exact hu1) (by rw [(hsw16 _).1]; exact hv1)
        dsimp only at hs
        rw [hs.2.2.2, (hsw16 _).1, (hsw16 _).1]
      · simp only [hev, ↓reduceIte, (hpack _ _).2]
        have hs := inttL6Half_spec (((ws.getD (j / 2 - 64) 0#32) >>> 16).setWidth 16)
          (((ws.getD (j / 2) 0#32) >>> 16).setWidth 16)
          (by rw [(hsw16 _).2]; exact hu2) (by rw [(hsw16 _).2]; exact hv2)
        dsimp only at hs
        rw [hs.2.2.2, (hsw16 _).2, (hsw16 _).2]
  refine ⟨fun c hc => ?_, hEq⟩
  rw [hEq] at hc
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
  exact Nat.mod_lt _ (by decide)

/-! ## 4. Main End-to-End Theorems: `fwInttWords` = `BoringSsl.Ref.MlKem768.invNtt` -/

theorem fwInttWords_eq_invNtt_scaled (ws : List (BitVec 32)) (hlen : ws.length = 128) :
    (wordsToU16Poly (fwInttWords ws)).length = 256 ∧
    (∀ c ∈ wordsToU16Poly (fwInttWords ws), c < mlkemQ) ∧
    wordsToU16Poly (fwInttWords ws) =
      (invNtt (wordsToU16Poly ws)).map (fun c => (c * 1976) % mlkemQ) := by
  let w0 := inttPreRed ws
  have ⟨hb0, hm0⟩ := inttPreRed_spec ws hlen
  let m0 : Nat → Nat := fun _ => 1
  let m1 : Nat → Nat := fun idx => if idx % 2 = 0 then 2 else 1
  let m2 : Nat → Nat := fun idx => if idx % 4 = 0 then 4 else if idx % 4 = 1 then 2 else 1
  let m3 : Nat → Nat := fun idx =>
    if idx % 8 = 0 then 8 else if idx % 8 = 1 then 4 else if idx % 8 < 4 then 2 else 1
  let m4 : Nat → Nat := fun idx => if idx % 16 = 0 then 16 else if idx % 16 = 1 then 8 else 4
  let w1 := swarGsLayer w0 64 1 1
  have ⟨hb1, hm1⟩ := swarGsLayer_spec w0 64 1 1 m0 m1 (inttPreRed_length _) (by decide)
    (by decide) (by decide) (fun idx hi => by simpa [m0] using hb0 idx hi)
    (fun idx hi hp => by dsimp only [m0, m1]; unfold mlkemQ; split <;> omega)
    (fun idx hi hp => by dsimp only [m1]; split <;> omega)
  let w2 := swarGsLayer w1 32 2 2
  have ⟨hb2, hm2⟩ := swarGsLayer_spec w1 32 2 2 m1 m2 (swarGsLayer_length _ _ _ _) (by decide)
    (by decide) (by decide) hb1
    (fun idx hi hp => by dsimp only [m1, m2]; unfold mlkemQ; grind)
    (fun idx hi hp => by dsimp only [m2]; grind)
  let w3 := swarGsLayer w2 16 4 4
  have ⟨hb3, hm3⟩ := swarGsLayer_spec w2 16 4 4 m2 m3 (swarGsLayer_length _ _ _ _) (by decide)
    (by decide) (by decide) hb2
    (fun idx hi hp => by dsimp only [m2, m3]; unfold mlkemQ; grind)
    (fun idx hi hp => by dsimp only [m3]; grind)
  let w4 := swarGsLayer w3 8 8 8
  have ⟨hb4, hm4⟩ := swarGsLayer_spec w3 8 8 8 m3 m4 (swarGsLayer_length _ _ _ _) (by decide)
    (by decide) (by decide) hb3
    (fun idx hi hp => by dsimp only [m3, m4]; unfold mlkemQ; grind)
    (fun idx hi hp => by dsimp only [m4]; grind)
  let w4m := inttMid8 w4
  have ⟨hb4m, hm4m⟩ := inttMid8_spec w4 (swarGsLayer_length _ _ _ _) (fun idx hi hge => by
    have h := hb4 idx hi
    dsimp only [m4] at h
    simpa [show ¬(idx % 16 = 0) by omega, show ¬(idx % 16 = 1) by omega] using h)
  let w5 := swarGsLayer w4m 4 16 4
  have ⟨hb5, hm5⟩ := swarGsLayer_spec w4m 4 16 4 (fun _ => 4) (fun _ => 8) (inttMid8_length _)
    (by decide) (by decide) (by decide) hb4m
    (fun _ _ _ => by unfold mlkemQ; omega) (fun _ _ _ => by omega)
  let w6 := swarGsLayer w5 2 32 8
  have ⟨hb6, hm6⟩ := swarGsLayer_spec w5 2 32 8 (fun _ => 8) (fun _ => 16)
    (swarGsLayer_length _ _ _ _) (by decide) (by decide) (by decide) hb5
    (fun _ _ _ => by unfold mlkemQ; omega) (fun _ _ _ => by omega)
  have ⟨hcan, hL6⟩ := inttL6Words_spec w6 (swarGsLayer_length _ _ _ _) hb6
  refine ⟨by rw [wordsToU16Poly_length, fwInttWords_length], hcan, ?_⟩
  rw [← invNtt7Q_mlkem_eq]
  change wordsToU16Poly (inttL6Words w6) =
    ((invNttLayerQ mlkemQ mlkemZeta (invNttLayerQ mlkemQ mlkemZeta (invNttLayerQ mlkemQ mlkemZeta
      (invNttLayerQ mlkemQ mlkemZeta (invNttLayerQ mlkemQ mlkemZeta (invNttLayerQ mlkemQ mlkemZeta
        (invNttLayerQ mlkemQ mlkemZeta ((wordsToU16Poly ws).map (· % mlkemQ)) 64 2) 32 4) 16 8)
      8 16) 4 32) 2 64) 1 128).map (fun c => (c * mlkemInv128) % mlkemQ)).map
      (fun c => (c * 1976) % mlkemQ)
  rw [hL6, hm6, hm5, hm4m, hm4, hm3, hm2, hm1, hm0]

/-- Scaling linearity of one GS layer modulo `q`. -/
private theorem invNttLayerQ_scale (f : Poly) (step offset c : Nat)
    (hlen : f.length = mlkemN) (hoff : 0 < offset) (hsz : step * (2 * offset) = mlkemN) :
    invNttLayerQ mlkemQ mlkemZeta (f.map fun x => (x * c) % mlkemQ) step offset =
      (invNttLayerQ mlkemQ mlkemZeta f step offset).map fun x => (x * c) % mlkemQ := by
  apply List.ext_getElem (by simp [invNttLayerQ_length])
  intro j hj _
  have hjN : j < mlkemN := by simpa [invNttLayerQ_length] using hj
  rw [List.getElem_map,
    ← list_getD_eq _ j 0 (by rw [invNttLayerQ_length]; exact hjN),
    ← list_getD_eq (invNttLayerQ _ _ f _ _) j 0 (by rw [invNttLayerQ_length]; exact hjN)]
  unfold invNttLayerQ
  rw [getD_gsLayerGen mlkemQ _ _ step offset j hjN, getD_gsLayerGen mlkemQ _ _ step offset j hjN]
  have hgetS : ∀ k < mlkemN,
      (f.map fun x => (x * c) % mlkemQ).getD k 0 = (f.getD k 0 * c) % mlkemQ := fun k hk => by
    rw [list_getD_eq _ k 0 (by rw [List.length_map, hlen]; exact hk), List.getElem_map,
      list_getD_eq f k 0 (by rw [hlen]; exact hk)]
  have hblkLt : j / (2 * offset) < step :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hsz]; exact hjN)
  by_cases hp : j % (2 * offset) < offset
  · have hjp : j + offset < mlkemN := by
      have hdm := Nat.div_add_mod j (2 * offset)
      have hmul : (j / (2 * offset) + 1) * (2 * offset) ≤ mlkemN := by
        rw [← hsz]
        exact Nat.mul_le_mul_right _ hblkLt
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (j / (2 * offset))] at hmul
      omega
    rw [ite_eq_left hp, ite_eq_left hp, hgetS j hjN, hgetS (j + offset) hjp,
      Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul]
    conv =>
      rhs
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  · rw [ite_eq_right hp, ite_eq_right hp, hgetS (j - offset) (by omega), hgetS j hjN, Nat.mod_mod]
    have hmod_sub : ∀ x y : Nat,
        (((x + mlkemQ - y % mlkemQ) % mlkemQ : Nat) : Int) =
          ((x : Int) - (y : Int)) % 3329 := fun x y => by
      have hy : y % mlkemQ < mlkemQ := Nat.mod_lt y (by decide)
      rw [Int.natCast_emod, Int.ofNat_sub (by omega), Int.natCast_add, Int.natCast_emod]
      unfold mlkemQ
      omega
    have hq : (mlkemQ : Int) = 3329 := rfl
    apply Int.ofNat.inj
    simp only [Int.ofNat_eq_natCast]
    rw [Int.natCast_emod, Int.natCast_mul, Int.mul_emod, hmod_sub,
      Int.natCast_emod, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_emod, Int.natCast_mul, Int.mul_emod _ (c : Int),
      Int.natCast_emod, Int.natCast_mul, Int.mul_emod _ (_ : Int), hmod_sub, hq]
    simp only [Int.emod_emod]
    rw [← Int.mul_emod (f.getD (j - offset) 0 : Int),
      show (((f.getD (j - offset) 0 : Int) * (c : Int)) % 3329 -
        (f.getD j 0 : Int) * (c : Int)) % 3329 =
        (((f.getD (j - offset) 0 : Int) - (f.getD j 0 : Int)) * (c : Int)) % 3329 by
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, ← Int.sub_mul],
      ← Int.mul_emod]
    conv =>
      rhs
      rw [Int.mul_emod (_ % 3329) (c : Int), Int.emod_emod, ← Int.mul_emod _ (c : Int),
      Int.mul_assoc, Int.mul_emod (_ : Int), Int.mul_emod ((_ - _) % 3329) (c : Int),
      Int.emod_emod, ← Int.mul_emod (_ - _) (c : Int), ← Int.mul_emod (_ : Int)]

theorem fwInttWords_of_basemul_scaled (ws : List (BitVec 32)) (fHat : Poly)
    (hlen : ws.length = 128) (hfLen : fHat.length = mlkemN)
    (hscale : (wordsToU16Poly ws).map (· % mlkemQ) =
      fHat.map (fun c => (c * mlkemNegInvPow32) % mlkemQ)) :
    wordsToU16Poly (fwInttWords ws) = invNtt fHat := by
  have ⟨_, _, hmain⟩ := fwInttWords_eq_invNtt_scaled ws hlen
  rw [hmain]
  have hinvEq : invNtt (wordsToU16Poly ws) =
      (invNtt fHat).map (fun c => (c * mlkemNegInvPow32) % mlkemQ) := by
    rw [← invNtt7Q_mlkem_eq]
    unfold invNtt7Q
    dsimp only
    rw [hscale, show fHat.map (fun c => (c * mlkemNegInvPow32) % mlkemQ) =
        (fHat.map (· % mlkemQ)).map (fun c => (c * mlkemNegInvPow32) % mlkemQ) by
      rw [List.map_map]
      exact List.map_congr_left fun x _ => by
        dsimp only [Function.comp]
        conv =>
          rhs
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [invNttLayerQ_scale _ 64 2 mlkemNegInvPow32 (by simp [hfLen]) (by decide) (by decide),
      invNttLayerQ_scale _ 32 4 mlkemNegInvPow32 (invNttLayerQ_length _ _ _ _ _) (by decide)
        (by decide),
      invNttLayerQ_scale _ 16 8 mlkemNegInvPow32 (invNttLayerQ_length _ _ _ _ _) (by decide)
        (by decide),
      invNttLayerQ_scale _ 8 16 mlkemNegInvPow32 (invNttLayerQ_length _ _ _ _ _) (by decide)
        (by decide),
      invNttLayerQ_scale _ 4 32 mlkemNegInvPow32 (invNttLayerQ_length _ _ _ _ _) (by decide)
        (by decide),
      invNttLayerQ_scale _ 2 64 mlkemNegInvPow32 (invNttLayerQ_length _ _ _ _ _) (by decide)
        (by decide),
      invNttLayerQ_scale _ 1 128 mlkemNegInvPow32 (invNttLayerQ_length _ _ _ _ _) (by decide)
        (by decide),
      List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => by
      dsimp only [Function.comp]
      rw [Nat.mul_mod (x * mlkemNegInvPow32 % mlkemQ), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod (x * mlkemInv128 % mlkemQ), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_assoc, Nat.mul_comm mlkemNegInvPow32 mlkemInv128, ← Nat.mul_assoc]
  rw [hinvEq, List.map_map]
  have hlt : ∀ x ∈ invNtt fHat, x < mlkemQ := fun x hx => by
    rw [← invNtt7Q_mlkem_eq] at hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ (by decide)
  rw [List.map_congr_left (g := id) fun x hx => by
    dsimp only [Function.comp, id]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod x,
      gs_l6_consts_mod.2.2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (hlt x hx)],
    List.map_id]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
