/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.MlKem768Primitives

/-!
# BaoWeb `2K+1P` ML-KEM-768 3-Term `BMAC16` + `INTT` & `NTT` Macro Soundness
(`Pqc.BaoWeb2k1p.MlKem768Bmac`)

Proves exact FIPS 203 algebraic soundness for:
- `c2InnerProd16Prog`: 3-term `BMAC16` inner product `∑_{j=0}^2 multiplyNTTs a[j] b[j]`,
- `c2InnerProdInttProg`: fused `BMAC16 (scale = 1400)` + `INTT (scale = 1976)` producing exact
  `invNtt (∑_j multiplyNTTs a[j] b[j])` via `polyScaleMod_1976_invNtt_scale_1400`,
- `c2NttCanonCmd`: canonical `NTT` on `POLY0` / `POLY1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-- 3-term `BMAC16` inner product `∑_{j=0}^2 multiplyNTTs a[j] b[j]` into `POLY0`.
When `scaleMode = true`, produces exact `inner`; when `scaleMode = false`, produces
`polyScaleMod 1400 inner` (so immediately following with `INTT` yields exact `invNtt`). -/
noncomputable def c2InnerProd16Prog (scaleMode : Bool) (a0 a1 a2 b0 b1 b2 : Poly) :
    List Core2Cmd :=
  [ c2LoadPolyCmd true a0, .bmac16 8#32 (packPolyWords b0),
    c2LoadPolyCmd true a1, .bmac16 9#32 (packPolyWords b1),
    c2LoadPolyCmd true a2, .bmac16 (if scaleMode then 42#32 else 10#32) (packPolyWords b2) ]

private theorem bv_lo16_toNat (w : BitVec 32) :
    ((w.extractLsb' 0 16).zeroExtend 32).toNat = swarLo16 w.toNat := by
  unfold swarLo16 BitVec.zeroExtend BitVec.extractLsb'
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  have h1 : w.toNat % 2 ^ 16 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  exact Nat.mod_eq_of_lt h1

private theorem bv_hi16_toNat (w : BitVec 32) :
    ((w.extractLsb' 16 16).zeroExtend 32).toNat = swarHi16 w.toNat := by
  unfold swarHi16 BitVec.zeroExtend BitVec.extractLsb'
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h1 : w.toNat / 2 ^ 16 < 2 ^ 16 := Nat.div_lt_of_lt_mul (by have := w.isLt; omega)
  rw [Nat.mod_eq_of_lt h1]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))

private theorem packPolyWords_bCoeffs (b : Poly) (hbLen : b.length = mlkemN)
    (hbLt : ∀ k < mlkemN, b.getD k 0 < mlkemQ) :
    let ws := packPolyWords b
    let bCoeffs : Nat → BitVec 32 := fun i =>
      if i % 2 = 0 then ((ws.getD (i / 2) 0#32).extractLsb' 0 16).zeroExtend 32
      else ((ws.getD (i / 2) 0#32).extractLsb' 16 16).zeroExtend 32
    (∀ k < mlkemN, (bCoeffs k).toNat = b.getD k 0) ∧
    (List.range mlkemN).map (fun i => (bCoeffs i).toNat) = b := by
  intro ws bCoeffs
  have hPackSwar : ∀ a c : Nat, a < 65536 → c < 65536 →
      swarLo16 (BitVec.ofNat 16 c ++ BitVec.ofNat 16 a).toNat = a ∧
      swarHi16 (BitVec.ofNat 16 c ++ BitVec.ofNat 16 a).toNat = c := fun a c ha hc => by
    unfold swarLo16 swarHi16
    rw [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]
    have h1 := Nat.shiftLeft_add_eq_or_of_lt (a := c) (b := a) (i := 16) ha
    have h216 : (2 ^ 16 : Nat) = 65536 := by decide
    rw [Nat.shiftLeft_eq, h216] at h1
    rw [Nat.shiftLeft_eq, h216, ← h1]
    exact ⟨by omega, by omega⟩
  have hCoeff : ∀ k < mlkemN, (bCoeffs k).toNat = b.getD k 0 := by
    intro k hk
    have h128 : k / 2 < 128 := by
      unfold mlkemN at hk
      omega
    have hget : ws.getD (k / 2) 0#32 =
        BitVec.ofNat 16 (b.getD (2 * (k / 2) + 1) 0) ++
        BitVec.ofNat 16 (b.getD (2 * (k / 2)) 0) := by
      unfold ws packPolyWords packPolyU16
      simp [List.getD_eq_getElem?_getD, h128]
    have hq : mlkemQ < 65536 := by decide
    have hlt0 := hbLt (2 * (k / 2)) (by unfold mlkemN; omega)
    have hlt1 := hbLt (2 * (k / 2) + 1) (by unfold mlkemN; omega)
    have hps := hPackSwar (b.getD (2 * (k / 2)) 0) (b.getD (2 * (k / 2) + 1) 0)
      (by omega) (by omega)
    dsimp only [bCoeffs]
    rw [hget]
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte]
      rw [bv_lo16_toNat, hps.1, show 2 * (k / 2) = k by omega]
    · simp only [he, ↓reduceIte]
      rw [bv_hi16_toNat, hps.2, show 2 * (k / 2) + 1 = k by omega]
  refine ⟨hCoeff, ?_⟩
  apply List.ext_getElem (by rw [List.length_map, List.length_range, hbLen])
  intro k hk1 hk2
  have hkN : k < mlkemN := by rwa [hbLen] at hk2
  simp only [List.getElem_map, List.getElem_range]
  rw [hCoeff k hkN]
  simp [List.getD_eq_getElem?_getD, hk2]

private theorem bmac_pair_bound {st : Fin 392 → BitVec 32} {b : Poly}
    (hc1 : C2BufCanon st true) (hbLt : ∀ k < mlkemN, b.getD k 0 < mlkemQ) :
    ∀ p (hp : p < 128),
      let aW := st ⟨8 + p, by omega⟩
      let c0 := plantardU mlkemQ (swarHi16 aW.toNat) (bmacZu p).toNat * b.getD (2 * p + 1) 0 +
                b.getD (2 * p) 0 * swarLo16 aW.toNat
      let c1 := b.getD (2 * p) 0 * swarHi16 aW.toNat + b.getD (2 * p + 1) 0 * swarLo16 aW.toNat
      c0 < 23000000 ∧ c1 < 23000000 := by
  intro p hp
  have ha := hc1 p hp
  simp only [polyBufWordOff, ↓reduceIte] at ha
  have hb0 := hbLt (2 * p) (by unfold mlkemN; omega)
  have hb1 := hbLt (2 * p + 1) (by unfold mlkemN; omega)
  have hpl : plantardU mlkemQ (swarHi16 (st ⟨8 + p, by omega⟩).toNat)
      (bmacZu p).toNat < mlkemQ := by
    have hle : swarHi16 (st ⟨8 + p, by omega⟩).toNat ≤ 1290167 := by
      dsimp only [mlkemQ] at ha
      omega
    rw [bmacZu_toNat p hp]
    exact (mlkem_plantardU_exact _ _ hle).2
  have hmul : ∀ x y : Nat, x < mlkemQ → y < mlkemQ → x * y < 11500000 := fun x y hx hy => by
    have h1 : x * y ≤ 3328 * 3328 := Nat.mul_le_mul (by unfold mlkemQ at hx; omega)
      (by unfold mlkemQ at hy; omega)
    omega
  have hm1 := hmul _ _ hpl hb1
  have hm2 := hmul _ _ hb0 ha.1
  have hm3 := hmul _ _ hb0 ha.2
  have hm4 := hmul _ _ hb1 ha.1
  exact ⟨by omega, by omega⟩

private theorem bmacAcc_step_bound {st : Fin 392 → BitVec 32} {b : Poly} {bCoeffs : Nat → BitVec 32}
    {accumMode : Bool} {prevBound : Nat} (hPrevLt : prevBound < 50000000)
    (hc1 : C2BufCanon st true) (hbLt : ∀ k < mlkemN, b.getD k 0 < mlkemQ)
    (hbEq : ∀ k < mlkemN, (bCoeffs k).toNat = b.getD k 0)
    (hPrev : accumMode = true → ∀ k (hk : k < mlkemN),
      (st ⟨136 + k, by unfold mlkemN at hk; omega⟩).toNat < prevBound) :
    ∀ k (hk : k < mlkemN),
      (swarBmacAccStack accumMode bCoeffs st ⟨136 + k, by unfold mlkemN at hk; omega⟩).toNat <
        prevBound + 23000000 := by
  intro k hk
  unfold swarBmacAccStack bmacCorePair
  simp only [show 136 + k ≠ 1 by omega, show 136 + k ≠ 6 by omega,
    show 136 ≤ 136 + k by omega, ↓reduceIte, ↓reduceDIte, show (136 + k - 136) = k by omega]
  have hp : k / 2 < 128 := by
    unfold mlkemN at hk
    omega
  have hbd := bmac_pair_bound hc1 hbLt (k / 2) hp
  have h0 := hbEq (2 * (k / 2)) (by unfold mlkemN; omega)
  have h1 := hbEq (2 * (k / 2) + 1) (by unfold mlkemN; omega)
  have hloEq := bv_lo16_toNat (st ⟨8 + k / 2, by omega⟩)
  have hhiEq := bv_hi16_toNat (st ⟨8 + k / 2, by omega⟩)
  have hadd2 : ∀ (x y : BitVec 32), x.toNat + y.toNat < 2 ^ 32 →
      (x + y).toNat = x.toNat + y.toNat := fun x y hlt => by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  by_cases he : k % 2 = 0
  · have hlt : plantardU mlkemQ (swarHi16 (st ⟨8 + k / 2, by omega⟩).toNat)
        (bmacZu (k / 2)).toNat * b.getD (2 * (k / 2) + 1) 0 +
        b.getD (2 * (k / 2)) 0 * swarLo16 (st ⟨8 + k / 2, by omega⟩).toNat < 23000000 := hbd.1
    have ht1 : (u32Mulhu (((st ⟨8 + k / 2, by omega⟩).extractLsb' 16 16).zeroExtend 32 *
        bmacZu (k / 2)) 3329#32 * bCoeffs (2 * (k / 2) + 1)).toNat =
        plantardU mlkemQ (swarHi16 (st ⟨8 + k / 2, by omega⟩).toNat) (bmacZu (k / 2)).toNat *
          b.getD (2 * (k / 2) + 1) 0 := by
      have h3329 : (3329#32 : BitVec 32) = BitVec.ofNat 32 mlkemQ := rfl
      rw [h3329, BitVec.toNat_mul, plantardU_of_u32, hhiEq, h1, Nat.mod_eq_of_lt (by omega)]
    have ht2 : (bCoeffs (2 * (k / 2)) *
        ((st ⟨8 + k / 2, by omega⟩).extractLsb' 0 16).zeroExtend 32).toNat =
        b.getD (2 * (k / 2)) 0 * swarLo16 (st ⟨8 + k / 2, by omega⟩).toNat := by
      rw [BitVec.toNat_mul, h0, hloEq, Nat.mod_eq_of_lt (by omega)]
    have hc0 : (u32Mulhu (((st ⟨8 + k / 2, by omega⟩).extractLsb' 16 16).zeroExtend 32 *
        bmacZu (k / 2)) 3329#32 * bCoeffs (2 * (k / 2) + 1) +
        bCoeffs (2 * (k / 2)) * ((st ⟨8 + k / 2, by omega⟩).extractLsb' 0 16).zeroExtend 32).toNat <
        23000000 := by
      rw [hadd2 _ _ (by rw [ht1, ht2]; omega), ht1, ht2]
      exact hlt
    cases accumMode
    · simp only [Bool.false_eq_true, ↓reduceIte, he]
      omega
    · simp only [↓reduceIte, he]
      have ha := hPrev rfl (2 * (k / 2)) (by unfold mlkemN; omega)
      rw [hadd2 _ _ (by omega)]
      omega
  · have hlt := hbd.2
    have ht1 : (bCoeffs (2 * (k / 2)) *
        ((st ⟨8 + k / 2, by omega⟩).extractLsb' 16 16).zeroExtend 32).toNat =
        b.getD (2 * (k / 2)) 0 * swarHi16 (st ⟨8 + k / 2, by omega⟩).toNat := by
      rw [BitVec.toNat_mul, h0, hhiEq, Nat.mod_eq_of_lt (by omega)]
    have ht2 : (bCoeffs (2 * (k / 2) + 1) *
        ((st ⟨8 + k / 2, by omega⟩).extractLsb' 0 16).zeroExtend 32).toNat =
        b.getD (2 * (k / 2) + 1) 0 * swarLo16 (st ⟨8 + k / 2, by omega⟩).toNat := by
      rw [BitVec.toNat_mul, h1, hloEq, Nat.mod_eq_of_lt (by omega)]
    have hc1' : (bCoeffs (2 * (k / 2)) *
        ((st ⟨8 + k / 2, by omega⟩).extractLsb' 16 16).zeroExtend 32 +
        bCoeffs (2 * (k / 2) + 1) *
        ((st ⟨8 + k / 2, by omega⟩).extractLsb' 0 16).zeroExtend 32).toNat < 23000000 := by
      rw [hadd2 _ _ (by rw [ht1, ht2]; omega), ht1, ht2]
      exact hlt
    cases accumMode
    · simp only [Bool.false_eq_true, ↓reduceIte, he]
      omega
    · simp only [↓reduceIte, he]
      have ha := hPrev rfl (2 * (k / 2) + 1) (by unfold mlkemN; omega)
      have hidx : (⟨136 + (2 * (k / 2) + 1), by omega⟩ : Fin 392) =
          ⟨136 + 2 * (k / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx] at ha
      rw [hadd2 _ _ (by omega)]
      omega

private theorem bmac_noOvf_of_bound {st : Fin 392 → BitVec 32} {b : Poly}
    {bCoeffs : Nat → BitVec 32} {accumMode : Bool} {prevBound : Nat}
    (hPrevLt : prevBound < 50000000)
    (hc1 : C2BufCanon st true) (hbLt : ∀ k < mlkemN, b.getD k 0 < mlkemQ)
    (hbEq : ∀ k < mlkemN, (bCoeffs k).toNat = b.getD k 0)
    (hPrev : accumMode = true → ∀ k (hk : k < mlkemN),
      (st ⟨136 + k, by unfold mlkemN at hk; omega⟩).toNat < prevBound) :
    ∀ p (hp : p < 128),
      let aW := st ⟨8 + p, by omega⟩
      let c0 := plantardU mlkemQ (swarHi16 aW.toNat) (bmacZu p).toNat *
                  (bCoeffs (2 * p + 1)).toNat +
                (bCoeffs (2 * p)).toNat * swarLo16 aW.toNat
      let c1 := (bCoeffs (2 * p)).toNat * swarHi16 aW.toNat +
                (bCoeffs (2 * p + 1)).toNat * swarLo16 aW.toNat
      c0 + (if accumMode then (st ⟨136 + 2 * p, by omega⟩).toNat else 0) < 2 ^ 32 ∧
      c1 + (if accumMode then (st ⟨136 + 2 * p + 1, by omega⟩).toNat else 0) < 2 ^ 32 := by
  intro p hp
  have hbd := bmac_pair_bound hc1 hbLt p hp
  have h0 := hbEq (2 * p) (by unfold mlkemN; omega)
  have h1 := hbEq (2 * p + 1) (by unfold mlkemN; omega)
  dsimp only at hbd ⊢
  rw [h0, h1]
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  rw [h232]
  cases accumMode
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  · simp only [↓reduceIte]
    have ha0 := hPrev rfl (2 * p) (by unfold mlkemN; omega)
    have ha1 := hPrev rfl (2 * p + 1) (by unfold mlkemN; omega)
    have hidx : (⟨136 + (2 * p + 1), by omega⟩ : Fin 392) =
        ⟨136 + 2 * p + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx] at ha1
    exact ⟨by omega, by omega⟩

theorem c2InnerProd16Prog_sound (scaleMode : Bool) {a0 a1 a2 b0 b1 b2 : Poly}
    (ha0L : a0.length = mlkemN) (ha1L : a1.length = mlkemN) (ha2L : a2.length = mlkemN)
    (hb0L : b0.length = mlkemN) (hb1L : b1.length = mlkemN) (hb2L : b2.length = mlkemN)
    (ha0 : ∀ k < mlkemN, a0.getD k 0 < mlkemQ)
    (ha1 : ∀ k < mlkemN, a1.getD k 0 < mlkemQ)
    (ha2 : ∀ k < mlkemN, a2.getD k 0 < mlkemQ)
    (hb0 : ∀ k < mlkemN, b0.getD k 0 < mlkemQ)
    (hb1 : ∀ k < mlkemN, b1.getD k 0 < mlkemQ)
    (hb2 : ∀ k < mlkemN, b2.getD k 0 < mlkemQ)
    (st : Fin 392 → BitVec 32) :
    let prog := c2InnerProd16Prog scaleMode a0 a1 a2 b0 b1 b2
    let st' := core2ProgStack prog st
    let inner := polyAdd (polyAdd (multiplyNTTs a0 b0) (multiplyNTTs a1 b1)) (multiplyNTTs a2 b2)
    Core2ProgValid prog st ∧
    core2ProgOut prog st = [] ∧
    C2BufCanon st' false ∧
    c2Poly st' false = (if scaleMode then inner else polyScaleMod 1400 inner) ∧
    st' ⟨3, by decide⟩ = st ⟨3, by decide⟩ := by
  intro prog st' inner
  let bc (b : Poly) : Nat → BitVec 32 := fun i =>
    if i % 2 = 0 then (((packPolyWords b).getD (i / 2) 0#32).extractLsb' 0 16).zeroExtend 32
    else (((packPolyWords b).getD (i / 2) 0#32).extractLsb' 16 16).zeroExtend 32
  have hLoadAcc : ∀ (s : Fin 392 → BitVec 32) (p : Poly) (arg : BitVec 32) (k : Nat)
      (hk : k < mlkemN),
      c2DispatchStack ((c2LoadPolyCmd true p).nextStack s 0#30 0#30) arg 0#30
        ⟨136 + k, by unfold mlkemN at hk; omega⟩ =
        s ⟨136 + k, by unfold mlkemN at hk; omega⟩ := by
    intro s p arg k hk
    rw [c2Dispatch_eq_of_ne (by dsimp only; omega) (by dsimp only; omega)]
    dsimp only [c2LoadPolyCmd, Core2Cmd.nextStack, Core2Cmd.argWord]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by dsimp only; omega)]
    unfold swarLoadBufStack
    have h5 : ((if true = true then 5#32 else 4#32) &&& 1#32 != 0#32) = true := by decide
    rw [h5, ite_eq_right (by simp only [polyBufWordOff, ↓reduceIte]; omega)]
    exact c2Dispatch_eq_of_ne (by dsimp only; omega) (by dsimp only; omega)
  have hBmacSlot3 : ∀ a r sc f (s : Fin 392 → BitVec 32),
      swarCmdBmacStack a r sc f s ⟨3, by decide⟩ = s ⟨3, by decide⟩ := fun a r sc f s => by
    have hAcc : swarBmacAccStack a f s ⟨3, by decide⟩ = s ⟨3, by decide⟩ := by
      unfold swarBmacAccStack
      rw [ite_eq_right (by decide), ite_eq_right (by decide), dite_eq_right (by decide)]
    have hRed : ∀ t : Fin 392 → BitVec 32, swarBmacRedStack t ⟨3, by decide⟩ = t ⟨3, by decide⟩ :=
      fun t => by
        unfold swarBmacRedStack
        exact dite_eq_right (by decide)
    unfold swarCmdBmacStack swarBmacAfterStack
    cases r
    · exact hAcc
    · cases sc
      · simp only [Bool.false_eq_true, ↓reduceIte, hRed, hAcc]
      · simp only [↓reduceIte, show ¬(136 ≤ 3 ∧ 3 < 264) by decide, hRed, hAcc]
  -- Term 0
  have hL0 := c2LoadPolyCmd_sound (buf := true) ha0L ha0 st
  let st1 := (c2LoadPolyCmd true a0).nextStack st 0#30 0#30
  let st1D := c2DispatchStack st1 8#32 0#30
  have h1Dc : C2BufCanon st1D true :=
    c2BufCanon_of_stack_eq (c2Dispatch_preserves_buf st1 8#32 0#30 true) hL0.2.2.1
  have h1Dp : c2Poly st1D true = a0 :=
    (c2Poly_eq_of_stack_eq (c2Dispatch_preserves_buf st1 8#32 0#30 true)).trans hL0.2.2.2.1
  obtain ⟨hb0Eq, hb0Map⟩ := packPolyWords_bCoeffs b0 hb0L hb0
  have hB0S := swarCmdBmac_sound false false false (bc b0) st1D
    (bmac_noOvf_of_bound (prevBound := 0) (by decide) h1Dc hb0 hb0Eq (fun h => nomatch h))
  let st2 := (Core2Cmd.bmac16 8#32 (packPolyWords b0)).nextStack st1 0#30 0#30
  have hSt2Eq : ∀ (k : Nat) (hk : k < mlkemN),
      st2 ⟨136 + k, by unfold mlkemN at hk; omega⟩ =
        swarBmacAccStack false (bc b0) st1D ⟨136 + k, by unfold mlkemN at hk; omega⟩ := by
    intro k hk
    dsimp only [st2, Core2Cmd.nextStack, Core2Cmd.argWord]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by dsimp only; omega)]
    rfl
  have hSt2Bd : ∀ k (hk : k < mlkemN),
      (st2 ⟨136 + k, by unfold mlkemN at hk; omega⟩).toNat < 23000000 := fun k hk => by
    rw [hSt2Eq k hk]
    have h := bmacAcc_step_bound (accumMode := false) (prevBound := 0) (by decide) h1Dc hb0 hb0Eq
      (fun h => Bool.noConfusion h) k hk
    omega
  have hSt2Mod : ∀ k (hk : k < mlkemN),
      (st2 ⟨136 + k, by unfold mlkemN at hk; omega⟩).toNat % mlkemQ =
        (multiplyNTTs a0 b0).getD k 0 % mlkemQ := fun k hk => by
    rw [hSt2Eq k hk]
    have hm := hB0S.1 k hk
    rwa [h1Dp, hb0Map] at hm
  -- Term 1
  have hL1 := c2LoadPolyCmd_sound (buf := true) ha1L ha1 st2
  let st3 := (c2LoadPolyCmd true a1).nextStack st2 0#30 0#30
  let st3D := c2DispatchStack st3 9#32 0#30
  have h3Dc : C2BufCanon st3D true :=
    c2BufCanon_of_stack_eq (c2Dispatch_preserves_buf st3 9#32 0#30 true) hL1.2.2.1
  have h3Dp : c2Poly st3D true = a1 :=
    (c2Poly_eq_of_stack_eq (c2Dispatch_preserves_buf st3 9#32 0#30 true)).trans hL1.2.2.2.1
  obtain ⟨hb1Eq, hb1Map⟩ := packPolyWords_bCoeffs b1 hb1L hb1
  have hB1S := swarCmdBmac_sound true false false (bc b1) st3D
    (bmac_noOvf_of_bound (prevBound := 23000000) (by decide) h3Dc hb1 hb1Eq
      (fun _ k hk => by dsimp only [st3D, st3]; rw [hLoadAcc _ _ _ k hk]; exact hSt2Bd k hk))
  let st4 := (Core2Cmd.bmac16 9#32 (packPolyWords b1)).nextStack st3 0#30 0#30
  have hSt4Eq : ∀ (k : Nat) (hk : k < mlkemN),
      st4 ⟨136 + k, by unfold mlkemN at hk; omega⟩ =
        swarBmacAccStack true (bc b1) st3D ⟨136 + k, by unfold mlkemN at hk; omega⟩ := by
    intro k hk
    dsimp only [st4, Core2Cmd.nextStack, Core2Cmd.argWord]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by dsimp only; omega)]
    rfl
  have hSt4Bd : ∀ k (hk : k < mlkemN),
      (st4 ⟨136 + k, by unfold mlkemN at hk; omega⟩).toNat < 46000000 := fun k hk => by
    rw [hSt4Eq k hk]
    exact bmacAcc_step_bound (prevBound := 23000000) (by decide) h3Dc hb1 hb1Eq
      (fun _ k' hk' => by
        dsimp only [st3D, st3]
        rw [hLoadAcc _ _ _ k' hk']
        exact hSt2Bd k' hk') k hk
  have hSt4Mod : ∀ k (hk : k < mlkemN),
      (st4 ⟨136 + k, by unfold mlkemN at hk; omega⟩).toNat % mlkemQ =
        (polyAdd (multiplyNTTs a0 b0) (multiplyNTTs a1 b1)).getD k 0 % mlkemQ := fun k hk => by
    rw [hSt4Eq k hk]
    have hm := hB1S.1 k hk
    rw [h3Dp, hb1Map] at hm
    rw [hm]
    unfold polyAdd c2AccPoly
    simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some, Nat.mod_mod]
    dsimp only [st3D, st3]
    rw [dite_eq_left (show k < 256 from hk), hLoadAcc _ _ _ k hk, Nat.add_mod, Nat.mod_mod,
      hSt2Mod k hk, ← Nat.add_mod]
    simp [List.getD_eq_getElem?_getD]
  -- Term 2
  have hL2 := c2LoadPolyCmd_sound (buf := true) ha2L ha2 st4
  let st5 := (c2LoadPolyCmd true a2).nextStack st4 0#30 0#30
  let arg2 : BitVec 32 := if scaleMode then 42#32 else 10#32
  let st5D := c2DispatchStack st5 arg2 0#30
  have h5Dc : C2BufCanon st5D true :=
    c2BufCanon_of_stack_eq (c2Dispatch_preserves_buf st5 arg2 0#30 true) hL2.2.2.1
  have h5Dp : c2Poly st5D true = a2 :=
    (c2Poly_eq_of_stack_eq (c2Dispatch_preserves_buf st5 arg2 0#30 true)).trans hL2.2.2.2.1
  obtain ⟨hb2Eq, hb2Map⟩ := packPolyWords_bCoeffs b2 hb2L hb2
  have hB2S := (swarCmdBmac_sound true true scaleMode (bc b2) st5D
    (bmac_noOvf_of_bound (prevBound := 46000000) (by decide) h5Dc hb2 hb2Eq
      (fun _ k hk => by dsimp only [st5D, st5]; rw [hLoadAcc _ _ _ k hk]; exact hSt4Bd k hk))).2 rfl
  have hArg2Bits :
      ((((arg2 &&& 3#32) >>> 1) ^^^ (arg2 &&& 3#32)) &&& 1#32 != 0#32) = true ∧
      (arg2 &&& 2#32 != 0#32) = true ∧
      (arg2 &&& 32#32 != 0#32) = scaleMode := by cases scaleMode <;> decide
  have hSt'Eq : st' = c2RecCycStack (swarCmdBmacStack true true scaleMode (bc b2) st5D) 0#30 := by
    dsimp only [st', prog, c2InnerProd16Prog, core2ProgStack]
    change (Core2Cmd.bmac16 arg2 (packPolyWords b2)).nextStack st5 0#30 0#30 = _
    simp only [Core2Cmd.nextStack, Core2Cmd.argWord, hArg2Bits.1, hArg2Bits.2.1, hArg2Bits.2.2]
    rfl
  have hB2Can : C2BufCanon st' false := by
    rw [hSt'Eq]
    refine c2BufCanon_recCyc fun i hi => ?_
    have hlo := hB2S.1 (2 * i) (by unfold mlkemN; omega)
    have hhi := hB2S.1 (2 * i + 1) (by unfold mlkemN; omega)
    dsimp only [c2Poly] at hlo hhi
    rw [polyOfWords128_getD _ (by unfold mlkemN; omega)] at hlo
    rw [polyOfWords128_getD _ (by unfold mlkemN; omega)] at hhi
    have hget : ∀ s, (c2PolyWords s false).getD i 0#32 = s ⟨136 + i, by omega⟩ := fun s => by
      unfold c2PolyWords c2StackSlice
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi)]
      simp only [Option.getD_some, List.getElem_ofFn, polyBufWordOff,
        Bool.false_eq_true, ↓reduceIte]
    simp only [show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
      show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 ≠ 0 by omega, ↓reduceIte, hget] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hTargetEq : PolyModEq (c2Poly st' false)
      (if scaleMode then inner else polyScaleMod 1400 inner) := by
    rw [hSt'Eq, c2Poly_recCyc]
    intro k hk
    have hm := hB2S.2 k hk
    rw [h5Dp, hb2Map] at hm
    rw [hm]
    have hInnerMod : (polyAdd (c2AccPoly st5D) (multiplyNTTs a2 b2)).getD k 0 % mlkemQ =
        inner.getD k 0 % mlkemQ := by
      unfold inner polyAdd c2AccPoly
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some, Nat.mod_mod]
      dsimp only [st5D, st5]
      rw [dite_eq_left (show k < 256 from hk), hLoadAcc _ _ _ k hk, Nat.add_mod, Nat.mod_mod,
        hSt4Mod k hk, ← Nat.add_mod]
      simp [polyAdd, List.getD_eq_getElem?_getD, hk]
    cases scaleMode with
    | true =>
      simp only [↓reduceIte]
      exact hInnerMod
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold polyScaleMod
      have hl1 : (polyAdd (c2AccPoly st5D) (multiplyNTTs a2 b2)).length = mlkemN := by
        simp [polyAdd]
      have hl2 : inner.length = mlkemN := by simp [inner, polyAdd]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simp only [Option.map_some, Option.getD_some, Nat.mod_mod]
      rw [Nat.mul_mod]
      have hIM : (polyAdd (c2AccPoly st5D) (multiplyNTTs a2 b2))[k]'(by omega) % mlkemQ =
          inner[k]'(by omega) % mlkemQ := by
        simpa [List.getD_eq_getElem?_getD, hl1, hl2, hk] using hInnerMod
      rw [hIM, ← Nat.mul_mod]
  have hPolyEq : c2Poly st' false = (if scaleMode then inner else polyScaleMod 1400 inner) := by
    refine poly_eq_of_polyModEq_canon (by unfold c2Poly; exact polyOfWords128_length _) ?_
      (fun k hk => c2BufCanon_coeff_lt hB2Can hk) ?_ hTargetEq
    · cases scaleMode <;> simp [polyScaleMod, polyAdd, inner]
    · intro k hk
      cases scaleMode
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold polyScaleMod
        have hl2 : inner.length = mlkemN := by simp [inner, polyAdd]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
        exact Nat.mod_lt _ (by decide)
      · simp only [↓reduceIte]
        unfold inner polyAdd
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
          Option.map_some, Option.getD_some]
        exact Nat.mod_lt _ (by decide)
  have hFlagEq : st' ⟨3, by decide⟩ = st ⟨3, by decide⟩ := by
    rw [hSt'Eq, c2RecCycStack_eq_of_gt2 _ _ (by decide), hBmacSlot3]
    dsimp only [st5D, st5]
    rw [c2Dispatch_eq_of_ne (by decide) (by decide), hL2.2.2.2.2.2.2]
    dsimp only [st4, Core2Cmd.nextStack, Core2Cmd.argWord]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide), hBmacSlot3]
    dsimp only [st3D, st3]
    rw [c2Dispatch_eq_of_ne (by decide) (by decide), hL1.2.2.2.2.2.2]
    dsimp only [st2, Core2Cmd.nextStack, Core2Cmd.argWord]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide), hBmacSlot3]
    dsimp only [st1D, st1]
    rw [c2Dispatch_eq_of_ne (by decide) (by decide), hL0.2.2.2.2.2.2]
  have hValAll : Core2ProgValid prog st := by
    refine ⟨hL0.1, ⟨?_, ⟨hL1.1, ⟨?_, ⟨hL2.1, ⟨?_, trivial⟩⟩⟩⟩⟩⟩
    · dsimp only [Core2Cmd.valid, Core2Cmd.argWord]
      exact ⟨by decide, packPolyWords_length b0, by decide⟩
    · dsimp only [Core2Cmd.valid, Core2Cmd.argWord]
      exact ⟨by decide, packPolyWords_length b1, by decide⟩
    · dsimp only [Core2Cmd.valid, Core2Cmd.argWord]
      exact ⟨by cases scaleMode <;> decide, packPolyWords_length b2,
        by cases scaleMode <;> decide⟩
  exact ⟨hValAll, rfl, hB2Can, hPolyEq, hFlagEq⟩

/-- Fused 3-term `BMAC16 (scale = 1400)` + `INTT (scale = 1976)` computing exact `invNtt inner`! -/
noncomputable def c2InnerProdInttProg (a0 a1 a2 b0 b1 b2 : Poly) : List Core2Cmd :=
  c2InnerProd16Prog false a0 a1 a2 b0 b1 b2 ++ [.intt]

theorem c2InnerProdInttProg_sound {a0 a1 a2 b0 b1 b2 : Poly}
    (ha0L : a0.length = mlkemN) (ha1L : a1.length = mlkemN) (ha2L : a2.length = mlkemN)
    (hb0L : b0.length = mlkemN) (hb1L : b1.length = mlkemN) (hb2L : b2.length = mlkemN)
    (ha0 : ∀ k < mlkemN, a0.getD k 0 < mlkemQ)
    (ha1 : ∀ k < mlkemN, a1.getD k 0 < mlkemQ)
    (ha2 : ∀ k < mlkemN, a2.getD k 0 < mlkemQ)
    (hb0 : ∀ k < mlkemN, b0.getD k 0 < mlkemQ)
    (hb1 : ∀ k < mlkemN, b1.getD k 0 < mlkemQ)
    (hb2 : ∀ k < mlkemN, b2.getD k 0 < mlkemQ)
    (st : Fin 392 → BitVec 32) (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let prog := c2InnerProdInttProg a0 a1 a2 b0 b1 b2
    let st' := core2ProgStack prog st
    let inner := polyAdd (polyAdd (multiplyNTTs a0 b0) (multiplyNTTs a1 b1)) (multiplyNTTs a2 b2)
    Core2ProgValid prog st ∧
    core2ProgOut prog st = [] ∧
    C2BufCanon st' false ∧
    c2Poly st' false = invNtt inner ∧
    st' ⟨3, by decide⟩ = st ⟨3, by decide⟩ := by
  intro prog st' inner
  obtain ⟨hV1, hO1, hC1, hP1, hF1⟩ :=
    c2InnerProd16Prog_sound false ha0L ha1L ha2L hb0L hb1L hb2L ha0 ha1 ha2 hb0 hb1 hb2 st
  let stM := core2ProgStack (c2InnerProd16Prog false a0 a1 a2 b0 b1 b2) st
  have hM4 : stM ⟨4, by decide⟩ = 0x0758#32 :=
    (core2Prog_preserves_slot4 _ st).trans hst4
  obtain ⟨hV2, hO2, hC2, hP2, _, _, hF2⟩ := c2InttCmd_sound hC1 hM4
  refine ⟨core2ProgValid_append hV1 ⟨hV2, trivial⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [prog, c2InnerProdInttProg]
    rw [core2ProgOut_append, hO1]
    simp [core2ProgOut, hO2]
  · simpa [st', prog, c2InnerProdInttProg, core2ProgStack_append, core2ProgStack] using hC2
  · simp only [st', prog, c2InnerProdInttProg, core2ProgStack_append, core2ProgStack]
    rw [hP2, hP1]
    exact polyScaleMod_1976_invNtt_scale_1400 inner
  · simp only [st', prog, c2InnerProdInttProg, core2ProgStack_append, core2ProgStack]
    exact hF2.trans hF1

/-- Canonical `NTT` (`canon = true`) on `buf` (`POLY0` or `POLY1`). -/
noncomputable def c2NttCanonCmd (buf : Bool) : Core2Cmd :=
  .ntt (if buf then 3#32 else 2#32)

theorem c2NttCanonCmd_sound (buf : Bool) {st : Fin 392 → BitVec 32} (hc : C2BufCanon st buf)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let cmd := c2NttCanonCmd buf
    let st' := cmd.nextStack st 0#30 0#30
    cmd.valid st ∧ cmd.outStream st 0#30 = [] ∧
    C2BufCanon st' buf ∧ c2Poly st' buf = ntt (c2Poly st buf) ∧
    c2Poly st' (!buf) = c2Poly st (!buf) ∧
    (C2BufCanon st (!buf) → C2BufCanon st' (!buf)) := by
  intro cmd st'
  have hbits :
      (cmd.argWord &&& 1#32 != 0#32) = buf ∧
      (cmd.argWord &&& 2#32 != 0#32) = true ∧
      cmd.argWord.toNat < 2 ^ 28 := by
    dsimp only [cmd, c2NttCanonCmd, Core2Cmd.argWord]
    cases buf <;> decide
  let stD := c2DispatchStack st cmd.argWord 0#30
  have hD : C2BufCanon stD buf :=
    c2BufCanon_of_stack_eq (c2Dispatch_preserves_buf st _ 0#30 buf) hc
  have hEq : st' = c2RecCycStack (swarCmdNttStack buf true stD) 0#30 := by
    change c2RecCycStack (swarCmdNttStack (cmd.argWord &&& 1#32 != 0#32)
      (cmd.argWord &&& 2#32 != 0#32) stD) 0#30 = _
    rw [hbits.1, hbits.2.1]
  let rf0 : Kraken.RISCV.RegFile 32 :=
    ((({} : Kraken.RISCV.RegFile 32).set .x2 0x09e0#32).set .x3 3329#32).set .x12 cmd.argWord
  have hrf2 : rf0.get .x2 = 0x09e0#32 := by
    dsimp only [rf0]
    rw [Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
      Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
      Kraken.RISCV.RegFile.get_set_same _ (by decide)]
  have hrf3 : rf0.get .x3 = 3329#32 := by
    dsimp only [rf0]
    rw [Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
      Kraken.RISCV.RegFile.get_set_same _ (by decide)]
  have hrf12 : rf0.get .x12 = cmd.argWord := by
    dsimp only [rf0]
    exact Kraken.RISCV.RegFile.get_set_same _ (by decide) _
  have hstD4 : stD ⟨4, by decide⟩ = 0x0758#32 := by
    unfold stD
    rw [c2Dispatch_eq_of_ne (by decide) (by decide)]
    exact hst4
  have hstD7 : stD ⟨7, by decide⟩ = cmd.argWord := by
    unfold stD c2DispatchStack
    rw [c2StackSet_ne _ (by decide), c2StackSet_same]
  obtain ⟨_, _, _, _, hPresN, _, hEqN⟩ :=
    c2_cmd_ntt_spec (regs := rf0) (st := stD) (csrs := {}) (arg := cmd.argWord)
      hrf2 hrf3 hrf12 hstD4 hstD7
      (by simp only [hbits.1]; exact c2BufCanon_le3332 hD)
  simp only [hbits.1, hbits.2.1] at hPresN hEqN
  have hCan := (swarCanonBufStack_sound buf true
    (swarDoNttStack buf 0x18a#32 (c2StackSet stD ⟨6, by decide⟩ (polyBufAddr buf)))).2.2 rfl
  have hdisj : ∀ i : Fin 392,
      polyBufWordOff (!buf) ≤ i.val → i.val < polyBufWordOff (!buf) + 128 →
      i.val ≠ 1 ∧ i.val ≠ 6 ∧ ¬(polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) :=
    fun i h1 h2 => by cases buf <;> simp [polyBufWordOff] at h1 h2 ⊢ <;> omega
  refine ⟨?_, rfl,
    hEq ▸ c2BufCanon_recCyc hCan,
    by rw [hEq, c2Poly_recCyc, hEqN trivial,
      c2Poly_eq_of_stack_eq (c2Dispatch_preserves_buf st _ 0#30 buf)],
    ?_, ?_⟩
  · dsimp only [cmd, c2NttCanonCmd, Core2Cmd.valid, Core2Cmd.argWord]
    refine ⟨hbits.2.2, ?_⟩
    change ∀ (i : Nat) (hi : i < 128),
      let w := st ⟨polyBufWordOff (cmd.argWord &&& 1#32 != 0#32) + i, _⟩
      swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332
    simp only [hbits.1]
    exact c2BufCanon_le3332 hc
  · rw [hEq, c2Poly_recCyc]
    exact c2Poly_eq_of_stack_eq fun i h1 h2 =>
      let ⟨ha, hb, hc'⟩ := hdisj i h1 h2
      (hPresN i ha hb hc').trans (c2Dispatch_preserves_buf st _ 0#30 (!buf) i h1 h2)
  · intro hcO
    rw [hEq]
    exact c2BufCanon_recCyc (c2BufCanon_of_stack_eq (fun i h1 h2 =>
      let ⟨ha, hb, hc'⟩ := hdisj i h1 h2
      (hPresN i ha hb hc').trans (c2Dispatch_preserves_buf st _ 0#30 (!buf) i h1 h2)) hcO)

/-- `ENC_COMP` on `POLY0` (`buf = false`, `biasMode = false`) for `kind ∈ {0:d1, 1:d4, 2:d10,
3:d12}` (emit mode or `cmpMode = true` CT comparison mode). -/
noncomputable def c2EncCmd (kind : Fin 4) (cmpMode clrFlag : Bool) (expWs : List (BitVec 32)) :
    Core2Cmd :=
  let arg : BitVec 32 :=
    BitVec.ofNat 32 kind.val ||| (if cmpMode then 8#32 else 0#32) |||
    (if clrFlag then 16#32 else 0#32)
  .enc arg expWs

theorem c2EncCmd_sound (kind : Fin 4) (cmpMode clrFlag : Bool) (expWs : List (BitVec 32))
    (hExp : cmpMode = true → expWs.length = 8 * core2KindD kind)
    {st : Fin 392 → BitVec 32} (hc0 : C2BufCanon st false) :
    let cmd := c2EncCmd kind cmpMode clrFlag expWs
    let st' := cmd.nextStack st 0#30 0#30
    let targetPoly := if kind.val = 3 then c2Poly st false
                      else (c2Poly st false).map (compress (core2KindD kind))
    let encWs := byteEncodeWords (core2KindD kind) targetPoly
    cmd.valid st ∧
    cmd.outStream st 0#30 = (if cmpMode then [] else encWs) ∧
    wordsLEBytes encWs = byteEncode (core2KindD kind) targetPoly ∧
    st' ⟨3, by decide⟩ =
      (if cmpMode then c2CmpFlagFold (if clrFlag then 0#32 else st ⟨3, by decide⟩) encWs expWs
       else if clrFlag then 0#32 else st ⟨3, by decide⟩) := by
  intro cmd st' targetPoly encWs
  let arg : BitVec 32 :=
    BitVec.ofNat 32 kind.val ||| (if cmpMode then 8#32 else 0#32) |||
    (if clrFlag then 16#32 else 0#32)
  have hbits :
      (arg &&& 3#32).toNat = kind.val ∧
      ((arg >>> 2) &&& 1#32 != 0#32) = false ∧
      (arg &&& 8#32 != 0#32) = cmpMode ∧
      (arg &&& 16#32 != 0#32) = clrFlag ∧
      (arg &&& 128#32 != 0#32) = false ∧
      arg.toNat < 64 := by
    have hAll : ∀ (k : Fin 4) (c f : Bool),
        let a : BitVec 32 := BitVec.ofNat 32 k.val ||| (if c then 8#32 else 0#32) |||
          (if f then 16#32 else 0#32)
        (a &&& 3#32).toNat = k.val ∧ ((a >>> 2) &&& 1#32 != 0#32) = false ∧
        (a &&& 8#32 != 0#32) = c ∧ (a &&& 16#32 != 0#32) = f ∧
        (a &&& 128#32 != 0#32) = false ∧ a.toNat < 64 := by decide
    exact hAll kind cmpMode clrFlag
  have hBound : ∀ i < mlkemN, (c2Poly st false).getD i 0 < mlkemQ :=
    fun i hi => c2BufCanon_coeff_lt hc0 hi
  have hEncRef := core2EncPoly_eq_ref kind false false st (by simpa using hBound)
  have hPolyEq : core2EncPoly kind false false st = targetPoly := by
    dsimp only [targetPoly]
    by_cases h3 : kind.val = 3
    · simp only [h3, ↓reduceIte]
      exact hEncRef.2.1 h3
    · simp only [h3, ↓reduceIte]
      exact hEncRef.2.2.1 h3 rfl
  have hdPos : 0 < core2KindD kind :=
    (show ∀ k : Fin 4, 0 < core2KindD k by decide) kind
  have hBytes : wordsLEBytes encWs = byteEncode (core2KindD kind) targetPoly := by
    rw [← u32ListToBytesLE_eq_wordsLEBytes]
    exact u32ListToBytesLE_byteEncodeWords (core2KindD kind) targetPoly hdPos
  have hKindEq : ∀ h : (arg &&& 3#32).toNat < 4,
      (⟨(arg &&& 3#32).toNat, h⟩ : Fin 4) = kind := fun _ => Fin.ext hbits.1
  refine ⟨?_, ?_, hBytes, ?_⟩
  · change arg.toNat < 2 ^ 28 ∧
      (∀ i < mlkemN,
        if (arg &&& 128#32 != 0#32) = false then
          (c2Poly st ((arg >>> 2) &&& 1#32 != 0#32)).getD i 0 < mlkemQ
        else if (⟨(arg &&& 3#32).toNat, _⟩ : Fin 4).val = 2 then
          (c2Poly st ((arg >>> 2) &&& 1#32 != 0#32)).getD i 0 ≤ 3332
        else if (⟨(arg &&& 3#32).toNat, _⟩ : Fin 4).val = 3 then
          (c2Poly st ((arg >>> 2) &&& 1#32 != 0#32)).getD i 0 < mlkemQ
        else (c2Poly st ((arg >>> 2) &&& 1#32 != 0#32)).getD i 0 ≤ 4997) ∧
      ((arg &&& 8#32 != 0#32) = true → expWs.length = 8 * core2KindD ⟨(arg &&& 3#32).toNat, _⟩)
    refine ⟨Nat.lt_trans hbits.2.2.2.2.2 (by decide), ?_, ?_⟩
    · simp only [hbits.2.1, hbits.2.2.2.2.1, ↓reduceIte]
      exact hBound
    · intro hcmp
      rw [hKindEq _]
      exact hExp (by rwa [hbits.2.2.1] at hcmp)
  · change (if (arg &&& 8#32 != 0#32) then [] else
      byteEncodeWords (core2KindD ⟨(arg &&& 3#32).toNat, _⟩)
        (core2EncPoly ⟨(arg &&& 3#32).toNat, _⟩ (arg &&& 128#32 != 0#32)
          ((arg >>> 2) &&& 1#32 != 0#32) st)) = _
    rw [hbits.2.2.1, hKindEq _, hbits.2.2.2.2.1, hbits.2.1, hPolyEq]
  · change c2RecCycStack (c2StackSet (c2DispatchStack st arg 0#30) ⟨3, by decide⟩
      (if (arg &&& 8#32 != 0#32) then
        c2CmpFlagFold (if (arg &&& 16#32 != 0#32) then 0#32
          else c2DispatchStack st arg 0#30 ⟨3, by decide⟩)
          (byteEncodeWords (core2KindD ⟨(arg &&& 3#32).toNat, _⟩)
            (core2EncPoly ⟨(arg &&& 3#32).toNat, _⟩ (arg &&& 128#32 != 0#32)
              ((arg >>> 2) &&& 1#32 != 0#32) (c2DispatchStack st arg 0#30))) expWs
      else if (arg &&& 16#32 != 0#32) then 0#32
        else c2DispatchStack st arg 0#30 ⟨3, by decide⟩)) 0#30 ⟨3, by decide⟩ = _
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide), c2StackSet_same,
      hbits.2.2.1, hbits.2.2.2.1, hKindEq _, hbits.2.2.2.2.1, hbits.2.1,
      c2Dispatch_eq_of_ne (by decide) (by decide)]
    have hEncD : core2EncPoly kind false false (c2DispatchStack st arg 0#30) = targetPoly := by
      unfold core2EncPoly
      rw [c2Poly_eq_of_stack_eq (c2Dispatch_preserves_buf st arg 0#30 false)]
      exact hPolyEq
    rw [hEncD]

/-- `DEC_DECOMP` on `buf` (`d ∈ {1, 4, 10, 12}`). -/
noncomputable def c2DecCmd (kind : Fin 4) (buf clrFlag doNtt : Bool) (ws : List (BitVec 32)) :
    Core2Cmd :=
  let arg : BitVec 32 :=
    BitVec.ofNat 32 kind.val ||| (if buf then 4#32 else 0#32) |||
    (if clrFlag then 16#32 else 0#32) ||| (if doNtt then 32#32 else 0#32)
  .dec arg ws

theorem c2DecCmd_non12_sound (kind : Fin 4) (hk3 : kind.val ≠ 3) (buf clrFlag : Bool)
    (ws : List (BitVec 32)) (hws : ws.length = 8 * core2KindD kind)
    (st : Fin 392 → BitVec 32) :
    let cmd := c2DecCmd kind buf clrFlag false ws
    let st' := cmd.nextStack st 0#30 0#30
    cmd.valid st ∧ cmd.outStream st 0#30 = [] ∧
    C2BufCanon st' buf ∧
    c2Poly st' buf =
      polyDecompress (core2KindD kind) (byteDecode (core2KindD kind) (wordsLEBytes ws)) ∧
    c2Poly st' (!buf) = c2Poly st (!buf) ∧
    (C2BufCanon st (!buf) → C2BufCanon st' (!buf)) ∧
    st' ⟨3, by decide⟩ = (if clrFlag then 0#32 else st ⟨3, by decide⟩) := by
  intro cmd st'
  let arg : BitVec 32 :=
    BitVec.ofNat 32 kind.val ||| (if buf then 4#32 else 0#32) |||
    (if clrFlag then 16#32 else 0#32) ||| 0#32
  have hbits :
      (arg &&& 3#32).toNat = kind.val ∧
      ((arg >>> 2) &&& 1#32 != 0#32) = buf ∧
      (arg &&& 8#32 != 0#32) = false ∧
      (arg &&& 16#32 != 0#32) = clrFlag ∧
      (arg &&& 32#32 != 0#32) = false ∧
      arg.toNat < 64 := by
    have hAll : ∀ (k : Fin 4) (b f : Bool),
        let a : BitVec 32 := BitVec.ofNat 32 k.val ||| (if b then 4#32 else 0#32) |||
          (if f then 16#32 else 0#32) ||| 0#32
        (a &&& 3#32).toNat = k.val ∧ ((a >>> 2) &&& 1#32 != 0#32) = b ∧
        (a &&& 8#32 != 0#32) = false ∧ (a &&& 16#32 != 0#32) = f ∧
        (a &&& 32#32 != 0#32) = false ∧ a.toNat < 64 := by decide
    exact hAll kind buf clrFlag
  have hKindEq : ∀ h : (arg &&& 3#32).toNat < 4,
      (⟨(arg &&& 3#32).toNat, h⟩ : Fin 4) = kind := fun _ => Fin.ext hbits.1
  let stD := c2DispatchStack st arg 0#30
  have hSt'Eq : st' = c2RecCycStack (core2DecLoopStack kind buf false clrFlag ws stD) 0#30 := by
    change c2RecCycStack (swarCmdDecStack ⟨(arg &&& 3#32).toNat, _⟩
      ((arg >>> 2) &&& 1#32 != 0#32) (arg &&& 8#32 != 0#32)
      (arg &&& 16#32 != 0#32) (arg &&& 32#32 != 0#32) ws stD) 0#30 = _
    rw [hKindEq _, hbits.2.1, hbits.2.2.1, hbits.2.2.2.1, hbits.2.2.2.2.1]
    rfl
  obtain ⟨_, hDecomp, _⟩ := core2DecLoopStack_store_sound kind buf clrFlag ws hws stD
  obtain ⟨hPolyD, hLtD⟩ := hDecomp hk3
  rw [u32ListToBytesLE_eq_wordsLEBytes] at hPolyD
  have hCan : C2BufCanon st' buf := by
    rw [hSt'Eq]
    refine c2BufCanon_recCyc fun i hi => ?_
    have hlo := hLtD (2 * i) (by unfold mlkemN; omega)
    have hhi := hLtD (2 * i + 1) (by unfold mlkemN; omega)
    dsimp only [c2Poly] at hlo hhi
    rw [polyOfWords128_getD _ (by unfold mlkemN; omega)] at hlo
    rw [polyOfWords128_getD _ (by unfold mlkemN; omega)] at hhi
    have hget : ∀ s, (c2PolyWords s buf).getD i 0#32 = s ⟨polyBufWordOff buf + i,
        by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩ :=
      fun s => by
        unfold c2PolyWords c2StackSlice
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi)]
        simp only [Option.getD_some, List.getElem_ofFn]
    simp only [show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
      show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 ≠ 0 by omega, ↓reduceIte, hget] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hPres : ∀ i : Fin 392,
      polyBufWordOff (!buf) ≤ i.val → i.val < polyBufWordOff (!buf) + 128 →
      core2DecLoopStack kind buf false clrFlag ws stD i = stD i := fun i h1 h2 => by
    unfold core2DecLoopStack
    have hne : i.val ≠ 3 ∧ i.val ≠ 6 ∧
        ¬(polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) := by
      cases buf <;> simp [polyBufWordOff] at h1 h2 ⊢ <;> omega
    simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte]
  have hFlagNon12 : ∀ (initF : BitVec 32) (n : Nat),
      core2DecFlagAt kind initF ws n = initF := fun initF n => by
    unfold core2DecFlagAt
    simp only [show ¬(kind.val = 3) from hk3, ↓reduceIte]
  refine ⟨?_, rfl, hCan, by rw [hSt'Eq, c2Poly_recCyc, hPolyD], ?_, ?_, ?_⟩
  · change arg.toNat < 2 ^ 28 ∧
      ws.length = 8 * core2KindD ⟨(arg &&& 3#32).toNat, _⟩ ∧
      ((arg &&& 32#32 != 0#32) = true → _)
    refine ⟨Nat.lt_trans hbits.2.2.2.2.2 (by decide), ?_, ?_⟩
    · rw [hKindEq _]
      exact hws
    · intro h
      rw [hbits.2.2.2.2.1] at h
      cases h
  · rw [hSt'Eq, c2Poly_recCyc]
    exact c2Poly_eq_of_stack_eq fun i h1 h2 =>
      (hPres i h1 h2).trans (c2Dispatch_preserves_buf st _ 0#30 (!buf) i h1 h2)
  · intro hcO
    rw [hSt'Eq]
    exact c2BufCanon_recCyc (c2BufCanon_of_stack_eq (fun i h1 h2 =>
      (hPres i h1 h2).trans (c2Dispatch_preserves_buf st _ 0#30 (!buf) i h1 h2)) hcO)
  · rw [hSt'Eq, c2RecCycStack_eq_of_gt2 _ _ (by decide)]
    unfold core2DecLoopStack
    simp only [↓reduceIte, hFlagNon12]
    cases clrFlag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact c2Dispatch_eq_of_ne (by decide) (by decide)
    · rfl

theorem c2CmpFlagFold_or (f : BitVec 32) (encWs expWs : List (BitVec 32)) :
    c2CmpFlagFold f encWs expWs = f ||| c2CmpFlagFold 0#32 encWs expWs := by
  unfold c2CmpFlagFold
  have hgo : ∀ m (acc : BitVec 32),
      (List.range m).foldl
        (fun a w => a ||| (expWs.getD w 0#32 ^^^ encWs.getD w 0#32)) (f ||| acc) =
        f ||| (List.range m).foldl
          (fun a w => a ||| (expWs.getD w 0#32 ^^^ encWs.getD w 0#32)) acc := by
    intro m
    induction m with
    | zero => intro acc; rfl
    | succ r ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih, BitVec.or_assoc]
  simpa using hgo encWs.length 0#32

theorem c2PopFlagCmd_sound (st : Fin 392 → BitVec 32) :
    let cmd : Core2Cmd := .popFlag 2#32
    cmd.valid st ∧ cmd.outStream st 0#30 = [st ⟨3, by decide⟩] :=
  ⟨by dsimp only [Core2Cmd.valid, Core2Cmd.argWord]; exact ⟨by decide, by decide⟩, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
