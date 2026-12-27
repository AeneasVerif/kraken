/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2BmacCore
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-- Plantard multiplier `zu` used by Core 2 BMAC for pair `p < 128` (`j = p / 2`). -/
noncomputable def bmacZu (p : Nat) : BitVec 32 :=
  let zu0 := BitVec.ofNat 32 (core2ZetaU16 (64 + p / 2)) * 0x6ba8f301#32
  if p % 2 = 0 then zu0 else (0#32 - zu0) + 1#32

theorem bmacZu_toNat (p : Nat) (hp : p < 128) :
    (bmacZu p).toNat = makePlantardZu mlkemQ mlkemQInv32 (modRootQ mlkemQ mlkemZeta p) := by
  have hj : p / 2 < 64 := by omega
  have hB := core2Bmac_roots_exact ⟨p / 2, hj⟩
  dsimp only at hB
  have hzu0 : (BitVec.ofNat 32 (core2ZetaU16 (64 + p / 2)) * 0x6ba8f301#32).toNat =
      (core2ZetaU16 (64 + p / 2) * mlkemQInv32) % 2 ^ 32 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
    have hlt : core2ZetaU16 (64 + p / 2) < 2 ^ 32 := by
      unfold core2ZetaU16; split <;> exact Nat.lt_trans (BitVec.isLt _) (by decide)
    rw [Nat.mod_eq_of_lt hlt]; rfl
  unfold bmacZu
  by_cases he : p % 2 = 0
  · simp only [he, ↓reduceIte, hzu0, hB.1, show 2 * (p / 2) = p by omega]
  · simp only [he, ↓reduceIte, neg_add_one_toNat, hzu0, hB.2, show 2 * (p / 2) + 1 = p by omega]

/-- Stack state after running all 128 pairs of `.Lcmd_bmac` (before `.Lbmac_after`). -/
noncomputable def swarBmacAccStack (accumMode : Bool) (bCoeffs : Nat → BitVec 32)
    (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  fun i =>
    if i.val = 1 then if accumMode then 1#32 else 0#32
    else if i.val = 6 then 0x09e0#32 + 544#32
    else if h : 136 ≤ i.val then
      let p := (i.val - 136) / 2
      let aW := st ⟨8 + p, by omega⟩
      let r := bmacCorePair accumMode (bmacZu p) (bCoeffs (2 * p)) (bCoeffs (2 * p + 1)) aW
        (st ⟨136 + 2 * p, by omega⟩) (st ⟨136 + 2 * p + 1, by omega⟩)
      if (i.val - 136) % 2 = 0 then r.1 else r.2
    else st i

/-- Full `.Lcmd_bmac` stack transformation. -/
noncomputable def swarCmdBmacStack (accumMode reduceMode scaleMode : Bool)
    (bCoeffs : Nat → BitVec 32) (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  swarBmacAfterStack reduceMode scaleMode (swarBmacAccStack accumMode bCoeffs st)

/-- 256-entry polynomial view of the 32-bit `ACC` region (`st[136..391]`). -/
noncomputable def c2AccPoly (st : Fin 392 → BitVec 32) : Poly :=
  (List.range mlkemN).map fun i =>
    if h : i < 256 then (st ⟨136 + i, by omega⟩).toNat % mlkemQ else 0

theorem c2AccPoly_length (st : Fin 392 → BitVec 32) : (c2AccPoly st).length = mlkemN := by
  simp [c2AccPoly]

/-- Exact no-overflow + modular soundness of `swarBmacAccStack` and `swarCmdBmacStack`
against `BoringSsl.Ref.MlKem768.multiplyNTTs` (and `polyAdd` when `accumMode = true`). -/
theorem swarCmdBmac_sound (accumMode reduceMode scaleMode : Bool)
    (bCoeffs : Nat → BitVec 32) (st : Fin 392 → BitVec 32)
    (hNoOvf : ∀ p (hp : p < 128),
      let aW := st ⟨8 + p, by omega⟩
      let a0 := swarLo16 aW.toNat
      let a1 := swarHi16 aW.toNat
      let b0 := (bCoeffs (2 * p)).toNat
      let b1 := (bCoeffs (2 * p + 1)).toNat
      let c0 := plantardU mlkemQ a1 (bmacZu p).toNat * b1 + b0 * a0
      let c1 := b0 * a1 + b1 * a0
      c0 + (if accumMode then (st ⟨136 + 2 * p, by omega⟩).toNat else 0) < 2 ^ 32 ∧
      c1 + (if accumMode then (st ⟨136 + 2 * p + 1, by omega⟩).toNat else 0) < 2 ^ 32) :
    let f := c2Poly st true
    let g := (List.range mlkemN).map fun i => (bCoeffs i).toNat
    let target := if accumMode then polyAdd (c2AccPoly st) (multiplyNTTs f g)
                  else multiplyNTTs f g
    let stAcc := swarBmacAccStack accumMode bCoeffs st
    let st' := swarCmdBmacStack accumMode reduceMode scaleMode bCoeffs st
    (∀ (k : Nat) (hk : k < mlkemN),
      (stAcc ⟨136 + k, by dsimp only [mlkemN] at hk; omega⟩).toNat % mlkemQ =
        target.getD k 0 % mlkemQ) ∧
    (reduceMode = true →
      (∀ k < mlkemN, (c2Poly st' false).getD k 0 < mlkemQ) ∧
      PolyModEq (c2Poly st' false)
        (if scaleMode then target else polyScaleMod 1400 target)) := by
  intro f g target stAcc st'
  have hAccMod : ∀ (k : Nat) (hk : k < mlkemN),
      (stAcc ⟨136 + k, by dsimp only [mlkemN] at hk; omega⟩).toNat % mlkemQ =
        target.getD k 0 % mlkemQ := by
    intro k hk
    have hk256 : k < 256 := hk
    let p := k / 2
    have hp : p < 128 := by omega
    have hOvf := hNoOvf p hp
    dsimp only at hOvf
    let aW := st ⟨8 + p, by omega⟩
    have ha0Eq : ((aW.extractLsb' 0 16).zeroExtend 32).toNat = swarLo16 aW.toNat := by
      unfold swarLo16; wnf_omega
    have ha1Eq : ((aW.extractLsb' 16 16).zeroExtend 32).toNat = swarHi16 aW.toNat := by
      unfold swarHi16; wnf_omega
    have ha1Le : swarHi16 aW.toNat ≤ 1290167 := by
      unfold swarHi16; have := aW.isLt; omega
    have hf2p : f.getD (2 * p) 0 = swarLo16 aW.toNat := by
      dsimp only [f, c2Poly, c2PolyWords, c2StackSlice]
      rw [polyOfWords128_getD _ (by dsimp only [mlkemN]; omega)]
      simp only [Nat.mul_div_cancel_left p (by decide : 0 < 2), Nat.mul_mod_right, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, hp, ↓reduceDIte, Option.getD_some,
        polyBufWordOff, aW]
    have hf2p1 : f.getD (2 * p + 1) 0 = swarHi16 aW.toNat := by
      dsimp only [f, c2Poly, c2PolyWords, c2StackSlice]
      rw [polyOfWords128_getD _ (by dsimp only [mlkemN]; omega)]
      have hdiv : (2 * p + 1) / 2 = p := by omega
      have hmod : (2 * p + 1) % 2 = 1 := by omega
      simp only [hdiv, hmod, show (1 : Nat) ≠ 0 by decide, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, hp, ↓reduceDIte, Option.getD_some,
        polyBufWordOff, aW]
    have hg2p : g.getD (2 * p) 0 = (bCoeffs (2 * p)).toNat := by
      dsimp only [g]; rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by dsimp only [mlkemN]; omega)]; rfl
    have hg2p1 : g.getD (2 * p + 1) 0 = (bCoeffs (2 * p + 1)).toNat := by
      dsimp only [g]; rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by dsimp only [mlkemN]; omega)]; rfl
    have hmulGet : (multiplyNTTs f g).getD k 0 =
        let pair := baseCaseMultiply (f.getD (2 * p) 0) (f.getD (2 * p + 1) 0)
          (g.getD (2 * p) 0) (g.getD (2 * p + 1) 0) (modRootQ mlkemQ mlkemZeta p)
        if k % 2 = 0 then pair.1 else pair.2 := by
      have hpairFlat : ∀ (n : Nat) (h : Nat → Nat × Nat) (j : Nat), j < 2 * n →
          ((List.range n).flatMap fun i => [(h i).1, (h i).2]).getD j 0 =
            if j % 2 = 0 then (h (j / 2)).1 else (h (j / 2)).2 := by
        intro n h; induction n with
        | zero => intro j hj; omega
        | succ r ih =>
          intro j hj
          have hlen : ((List.range r).flatMap fun i => [(h i).1, (h i).2]).length = 2 * r := by
            clear ih hj; induction r with
            | zero => rfl
            | succ m ihm =>
              rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
                List.length_append, ihm]; simp; omega
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
            List.getD_eq_getElem?_getD]
          by_cases hlt : j < 2 * r
          · rw [List.getElem?_append_left (by omega)]
            exact ih j hlt
          · rw [List.getElem?_append_right (by omega), hlen]
            by_cases he : j = 2 * r
            · subst he; simp [Nat.mul_div_cancel_left r (by decide : 0 < 2)]
            · have h1 : j = 2 * r + 1 := by omega
              subst h1
              simp [show 2 * r + 1 - 2 * r = 1 by omega, show (2 * r + 1) % 2 = 1 by omega,
                show (2 * r + 1) / 2 = r by omega]
      unfold multiplyNTTs
      exact hpairFlat 128 (fun i =>
        baseCaseMultiply (f.getD (2 * i) 0) (f.getD (2 * i + 1) 0)
          (g.getD (2 * i) 0) (g.getD (2 * i + 1) 0) (modRootQ mlkemQ mlkemZeta i)) k (by omega)
    have hpair := bmac_pair_mod_eq (bCoeffs (2 * p)).toNat (bCoeffs (2 * p + 1)).toNat
      (swarLo16 aW.toNat) (swarHi16 aW.toNat) (modRootQ mlkemQ mlkemZeta p) ha1Le
    have hpairSym :
        (plantardU mlkemQ (swarHi16 aW.toNat) (bmacZu p).toNat * (bCoeffs (2 * p + 1)).toNat +
          (bCoeffs (2 * p)).toNat * swarLo16 aW.toNat) % mlkemQ =
          (baseCaseMultiply (swarLo16 aW.toNat) (swarHi16 aW.toNat)
            (bCoeffs (2 * p)).toNat (bCoeffs (2 * p + 1)).toNat
            (modRootQ mlkemQ mlkemZeta p)).1 ∧
        ((bCoeffs (2 * p)).toNat * swarHi16 aW.toNat +
          (bCoeffs (2 * p + 1)).toNat * swarLo16 aW.toNat) % mlkemQ =
          (baseCaseMultiply (swarLo16 aW.toNat) (swarHi16 aW.toNat)
            (bCoeffs (2 * p)).toNat (bCoeffs (2 * p + 1)).toNat
            (modRootQ mlkemQ mlkemZeta p)).2 := by
      rw [bmacZu_toNat p hp]
      refine ⟨?_, ?_⟩
      · have h1 := hpair.1
        unfold baseCaseMultiply at h1 ⊢; dsimp only at h1 ⊢
        rw [Nat.add_comm, h1]; congr 1; grind
      · unfold baseCaseMultiply; dsimp only; congr 1; grind
    have hlt0 : plantardU mlkemQ (swarHi16 aW.toNat) (bmacZu p).toNat * (bCoeffs (2 * p +
      1)).toNat +
        (bCoeffs (2 * p)).toNat * swarLo16 aW.toNat < 2 ^ 32 := by
      have h := hOvf.1
      dsimp only [aW]
      cases accumMode <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h <;> omega
    have hlt1 : (bCoeffs (2 * p)).toNat * swarHi16 aW.toNat +
        (bCoeffs (2 * p + 1)).toNat * swarLo16 aW.toNat < 2 ^ 32 := by
      have h := hOvf.2
      dsimp only [aW]
      cases accumMode <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h <;> omega
    have hP0Eq : (u32Mulhu (((aW.extractLsb' 16 16).zeroExtend 32) * bmacZu p) 3329#32 *
        bCoeffs (2 * p + 1) + bCoeffs (2 * p) * ((aW.extractLsb' 0 16).zeroExtend 32)).toNat =
        plantardU mlkemQ (swarHi16 aW.toNat) (bmacZu p).toNat * (bCoeffs (2 * p + 1)).toNat +
          (bCoeffs (2 * p)).toNat * swarLo16 aW.toNat := by
      have hpu : (u32Mulhu (((aW.extractLsb' 16 16).zeroExtend 32) * bmacZu p) 3329#32).toNat =
          plantardU mlkemQ (swarHi16 aW.toNat) (bmacZu p).toNat := by
        change (u32Mulhu (((aW.extractLsb' 16 16).zeroExtend 32) * bmacZu p)
          (BitVec.ofNat 32 mlkemQ)).toNat = _
        rw [plantardU_of_u32, ha1Eq]
      have hlt0a : plantardU mlkemQ (swarHi16 aW.toNat) (bmacZu p).toNat * (bCoeffs (2 * p +
        1)).toNat < 2 ^ 32 := by omega
      have hlt0b : (bCoeffs (2 * p)).toNat * swarLo16 aW.toNat < 2 ^ 32 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, hpu, ha0Eq,
        Nat.mod_eq_of_lt hlt0a, Nat.mod_eq_of_lt hlt0b, Nat.mod_eq_of_lt hlt0]
    have hP1Eq : (bCoeffs (2 * p) * ((aW.extractLsb' 16 16).zeroExtend 32) +
        bCoeffs (2 * p + 1) * ((aW.extractLsb' 0 16).zeroExtend 32)).toNat =
        (bCoeffs (2 * p)).toNat * swarHi16 aW.toNat +
          (bCoeffs (2 * p + 1)).toNat * swarLo16 aW.toNat := by
      have hlt1a : (bCoeffs (2 * p)).toNat * swarHi16 aW.toNat < 2 ^ 32 := by omega
      have hlt1b : (bCoeffs (2 * p + 1)).toNat * swarLo16 aW.toNat < 2 ^ 32 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, ha0Eq, ha1Eq,
        Nat.mod_eq_of_lt hlt1a, Nat.mod_eq_of_lt hlt1b, Nat.mod_eq_of_lt hlt1]
    have hTarget : target.getD k 0 % mlkemQ =
        ((if accumMode then (st ⟨136 + k, by omega⟩).toNat else 0) +
          (multiplyNTTs f g).getD k 0) % mlkemQ := by
      dsimp only [target]
      cases accumMode
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      · simp only [↓reduceIte]
        unfold polyAdd
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
        simp only [Option.map_some, Option.getD_some, Nat.mod_mod]
        have hAccGet : (c2AccPoly st).getD k 0 = (st ⟨136 + k, by omega⟩).toNat % mlkemQ := by
          unfold c2AccPoly
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
          simp [hk256]
        rw [hAccGet, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hTarget, hmulGet, hf2p, hf2p1, hg2p, hg2p1]
    dsimp only [stAcc, swarBmacAccStack]
    simp only [show ¬ (136 + k = 1) by omega, show ¬ (136 + k = 6) by omega,
      show 136 ≤ 136 + k by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hbmLt : (baseCaseMultiply (swarLo16 aW.toNat) (swarHi16 aW.toNat)
        (bCoeffs (2 * p)).toNat (bCoeffs (2 * p + 1)).toNat (modRootQ mlkemQ mlkemZeta p)).1 <
          mlkemQ ∧
        (baseCaseMultiply (swarLo16 aW.toNat) (swarHi16 aW.toNat)
        (bCoeffs (2 * p)).toNat (bCoeffs (2 * p + 1)).toNat (modRootQ mlkemQ mlkemZeta p)).2 <
          mlkemQ := by
      unfold baseCaseMultiply; exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    by_cases he : k % 2 = 0
    · have hk2p : 2 * p = k := by omega
      have hFin : (⟨136 + 2 * p, by omega⟩ : Fin 392) = ⟨136 + k, by omega⟩ :=
        Fin.ext (by change 136 + 2 * p = 136 + k; omega)
      simp only [he, ↓reduceIte, bmacCorePair]
      cases accumMode
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        change (u32Mulhu (((aW.extractLsb' 16 16).zeroExtend 32) * bmacZu p) 3329#32 *
          bCoeffs (2 * p + 1) + bCoeffs (2 * p) *
            ((aW.extractLsb' 0 16).zeroExtend 32)).toNat % mlkemQ = _
        rw [hP0Eq, hpairSym.1, Nat.mod_eq_of_lt hbmLt.1]
      · simp only [↓reduceIte]
        have hOvf1 : plantardU mlkemQ (swarHi16 aW.toNat) (bmacZu p).toNat * (bCoeffs (2 * p +
          1)).toNat +
            (bCoeffs (2 * p)).toNat * swarLo16 aW.toNat + (st ⟨136 + 2 * p,
              by omega⟩).toNat < 2 ^ 32 := by
          simpa only [↓reduceIte] using hOvf.1
        change ((u32Mulhu (((aW.extractLsb' 16 16).zeroExtend 32) * bmacZu p) 3329#32 *
          bCoeffs (2 * p + 1) + bCoeffs (2 * p) * ((aW.extractLsb' 0 16).zeroExtend 32)) +
          st ⟨136 + 2 * p, by omega⟩).toNat % mlkemQ = _
        rw [BitVec.toNat_add, hP0Eq, Nat.mod_eq_of_lt hOvf1, Nat.add_mod, hpairSym.1, hFin,
          Nat.add_comm, Nat.add_mod (st ⟨136 + k, by omega⟩).toNat, Nat.mod_eq_of_lt hbmLt.1]
    · have hk2p1 : 2 * p + 1 = k := by omega
      have hFin : (⟨136 + 2 * p + 1, by omega⟩ : Fin 392) = ⟨136 + k, by omega⟩ :=
        Fin.ext (by change 136 + 2 * p + 1 = 136 + k; omega)
      simp only [he, ↓reduceIte, bmacCorePair]
      cases accumMode
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        change (bCoeffs (2 * p) * ((aW.extractLsb' 16 16).zeroExtend 32) +
          bCoeffs (2 * p + 1) * ((aW.extractLsb' 0 16).zeroExtend 32)).toNat % mlkemQ = _
        rw [hP1Eq, hpairSym.2, Nat.mod_eq_of_lt hbmLt.2]
      · simp only [↓reduceIte]
        have hOvf2 : (bCoeffs (2 * p)).toNat * swarHi16 aW.toNat +
            (bCoeffs (2 * p + 1)).toNat * swarLo16 aW.toNat + (st ⟨136 + 2 * p + 1,
              by omega⟩).toNat < 2 ^ 32 := by
          simpa only [↓reduceIte] using hOvf.2
        change ((bCoeffs (2 * p) * ((aW.extractLsb' 16 16).zeroExtend 32) +
          bCoeffs (2 * p + 1) * ((aW.extractLsb' 0 16).zeroExtend 32)) +
          st ⟨136 + 2 * p + 1, by omega⟩).toNat % mlkemQ = _
        rw [BitVec.toNat_add, hP1Eq, Nat.mod_eq_of_lt hOvf2, Nat.add_mod, hpairSym.2, hFin,
          Nat.add_comm, Nat.add_mod (st ⟨136 + k, by omega⟩).toNat, Nat.mod_eq_of_lt hbmLt.2]
  have hTgtLen : target.length = mlkemN := by
    dsimp only [target]
    cases accumMode
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold multiplyNTTs
      have hlen : ∀ n (h : Nat → List Nat), (∀ i, (h i).length = 2) →
          ((List.range n).flatMap h).length = 2 * n := fun n h hh => by
        induction n with
        | zero => rfl
        | succ m ihm =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
            List.length_append, ihm, hh]; omega
      exact hlen 128 _ (fun _ => rfl)
    · simp only [↓reduceIte]; unfold polyAdd; rw [List.length_map, List.length_range]
  have hScaleGet : ∀ (k : Nat) (hk : k < mlkemN),
      (polyScaleMod 1400 target).getD k 0 = (target.getD k 0 * 1400) % mlkemQ := fun k hk => by
    unfold polyScaleMod
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : k < target.length)]
    rfl
  refine ⟨hAccMod, fun hR => ?_⟩
  have hRedWord : ∀ (k : Nat) (hk : k < mlkemN),
      (c2Poly (swarBmacRedStack stAcc) false).getD k 0 =
        plantardU mlkemQ (stAcc ⟨136 + k, by dsimp only [mlkemN] at hk
                                             omega⟩).toNat mlkemQInv32 := by
    intro k hk
    have hk2 : k / 2 < 128 := by dsimp only [mlkemN] at hk; omega
    dsimp only [c2Poly, c2PolyWords, c2StackSlice]
    rw [polyOfWords128_getD _ hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk2, ↓reduceDIte, Option.getD_some,
      polyBufWordOff, Bool.false_eq_true, ↓reduceIte]
    unfold swarBmacRedStack
    have hin : 136 ≤ 136 + k / 2 ∧ 136 + k / 2 < 264 := by omega
    rw [dite_eq_left hin]
    have hL := bmacRedWord_lanes (stAcc ⟨136 + 2 * (k / 2), by omega⟩)
      (stAcc ⟨136 + 2 * (k / 2) + 1, by omega⟩)
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hL.1]
      exact congrArg (fun idx => plantardU mlkemQ (stAcc idx).toNat mlkemQInv32)
        (Fin.ext (by change 136 + 2 * (k / 2) = 136 + k; omega))
    · simp only [he, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hL.2.1]
      exact congrArg (fun idx => plantardU mlkemQ (stAcc idx).toNat mlkemQInv32)
        (Fin.ext (by change 136 + 2 * (k / 2) + 1 = 136 + k; omega))
  have hRedLt : ∀ k < mlkemN, (c2Poly (swarBmacRedStack stAcc) false).getD k 0 < mlkemQ :=
    fun k hk => by
    rw [hRedWord k hk]
    exact (plantardU_qInv32_exact _ (stAcc ⟨136 + k, by dsimp only [mlkemN] at hk; omega⟩).isLt).1
  have hRedMod : PolyModEq (c2Poly (swarBmacRedStack stAcc) false) (polyScaleMod 1400 target) := by
    intro k hk
    rw [hRedWord k hk, (plantardU_qInv32_exact _ (stAcc ⟨136 + k, by dsimp only [mlkemN] at hk
                                                                     omega⟩).isLt).2,
      hScaleGet k hk, Nat.mod_mod, Nat.mul_comm 1400, Nat.mul_mod, hAccMod k hk, ← Nat.mul_mod]
  cases scaleMode
  · have hEq : st' = swarBmacRedStack stAcc := by
      dsimp only [st', swarCmdBmacStack, swarBmacAfterStack]; simp [hR]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hEq]; exact ⟨hRedLt, hRedMod⟩
  · have hEq : st' = fun i =>
        if 136 ≤ i.val ∧ i.val < 264 then
          swarPlantardWord (swarBmacRedStack stAcc i) 0x97f44fac#32
        else swarBmacRedStack stAcc i := by
      dsimp only [st', swarCmdBmacStack, swarBmacAfterStack]; simp [hR]; rfl
    simp only [↓reduceIte]
    have hSc : ∀ k < mlkemN,
        (c2Poly st' false).getD k 0 < mlkemQ ∧
        (c2Poly st' false).getD k 0 % mlkemQ = target.getD k 0 % mlkemQ := by
      intro k hk
      have hk2 : k / 2 < 128 := by dsimp only [mlkemN] at hk; omega
      have hredK := hRedLt k hk
      have hLane : (c2Poly st' false).getD k 0 =
          plantardU mlkemQ ((c2Poly (swarBmacRedStack stAcc) false).getD k 0)
            (0x97f44fac#32 : BitVec 32).toNat := by
        dsimp only [c2Poly, c2PolyWords, c2StackSlice]
        rw [polyOfWords128_getD _ hk, polyOfWords128_getD _ hk]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk2, ↓reduceDIte,
          Option.getD_some, polyBufWordOff, Bool.false_eq_true, ↓reduceIte]
        have hW := swarPlantardWord_lanes (swarBmacRedStack stAcc ⟨136 + k / 2, by omega⟩)
          0x97f44fac#32
        have hstEqK : st' ⟨136 + k / 2, by omega⟩ =
            swarPlantardWord (swarBmacRedStack stAcc ⟨136 + k / 2, by omega⟩) 0x97f44fac#32 := by
          rw [hEq]; simp only [show 136 ≤ 136 + k / 2 ∧ 136 + k / 2 < 264 by omega, and_self,
            ↓reduceIte]
        rw [hstEqK]
        by_cases he : k % 2 = 0
        · simp only [he, ↓reduceIte]; exact hW.1
        · simp only [he, ↓reduceIte]; exact hW.2
      rw [hLane, core2Rodata_plantard_ids.2.2.2.2.1]
      have hpe := mlkem_plantardU_exact ((c2Poly (swarBmacRedStack stAcc) false).getD k 0) 1976
        (by dsimp only [mlkemQ] at hredK; omega)
      refine ⟨hpe.2, ?_⟩
      rw [Nat.mod_eq_of_lt hpe.2, hpe.1, Nat.mul_mod, hRedMod k hk, hScaleGet k hk,
        Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod,
        show (1400 * 1976) % mlkemQ = 1 by decide, Nat.mul_one, Nat.mod_mod]
    exact ⟨fun k hk => (hSc k hk).1, fun k hk => (hSc k hk).2⟩


/-- Pure `C2Reach` helper for `.Lcmd_bmac` prologue (`0x374 → 0x3ac` if `src ≠ 5`, or `0x3dc` if
`src = 5`). -/
theorem c2_bmac_prologue_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32}
    {csrs : CsrFile 32} {arg : BitVec 32}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32)
    (hx12 : regs.get .x12 = arg) (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let srcV := (arg >>> 2) &&& 7#32
    let is12 := srcV == 5#32
    let accumMode := ((((arg &&& 3#32) >>> 1) ^^^ (arg &&& 3#32)) &&& 1#32) != 0#32
    let st1 := c2StackSet (c2StackSet st ⟨1, by decide⟩ (if accumMode then 1#32 else 0#32))
      ⟨6, by decide⟩ (0x09e0#32 + 544#32)
    ∃ regs' lk,
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x374⟩
        ⟨⟨regs', mkCore2Mem st1, csrs⟩, Int64.ofNat (if is12 then 0x3dc else 0x3ac)⟩ lk ∧
      C2LeakSafe lk ∧
      fetchPcsOfLeak lk =
        [0x374#32, 0x378#32, 0x37a#32, 0x37c#32, 0x380#32, 0x384#32, 0x388#32, 0x38c#32, 0x390#32,
         0x392#32, 0x394#32, 0x396#32, 0x398#32, 0x39a#32, 0x39c#32, 0x3a0#32, 0x3a4#32, 0x3a6#32,
         0x3a8#32] ∧
      regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 ∧
      regs'.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * 116) ∧
      regs'.get .x5 = 0#32 ∧ regs'.get .x6 = 0#32 ∧ regs'.get .x7 = srcV ∧
      regs'.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * 8) ∧
      regs'.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * 136) ∧
      regs'.get .x12 = 0xfff#32 := by
  intro srcV is12 accumMode st1
  have s0 := c2_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨4, by decide⟩)
    (by decide) (c2_fd 0x374 4 ⟨.LW .x4 { base := .x2, offset := .int64 16 }⟩ (by decide +kernel))
    (by rw [hx2]; decide)
  rw [hst4] at s0; let r1 := regs.set .x4 0x0758#32
  have s1 := c2_step_imm (d := ⟨r1, mkCore2Mem st, csrs⟩) (rd := .x10)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 8)) (by decide)
    (c2_fd 0x378 2 ⟨.ADDI .x10 .x2 (.int64 32)⟩ (by decide +kernel))
    (Or.inl ⟨.x2, 32, rfl, by dsimp only [r1]; rw [RegFile.get_set_of_ne _ (by decide), hx2]
                              decide⟩)
  let r2 := r1.set .x10 (0x09e0#32 + BitVec.ofNat 32 (4 * 8))
  have s2 := c2_step_imm (d := ⟨r2, mkCore2Mem st, csrs⟩) (rd := .x11)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 136)) (by decide)
    (c2_fd 0x37a 2 ⟨.ADDI .x11 .x2 (.int64 544)⟩ (by decide +kernel))
    (Or.inl ⟨.x2, 544, rfl, by
      dsimp only [r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx2]; decide⟩)
  let r3 := r2.set .x11 (0x09e0#32 + BitVec.ofNat 32 (4 * 136))
  have s3 := c2_step_imm (d := ⟨r3, mkCore2Mem st, csrs⟩) (rd := .x4)
    (v := 0x0758#32 + BitVec.ofNat 32 (2 * 116)) (by decide)
    (c2_fd 0x37c 4 ⟨.ADDI .x4 .x4 (.int64 232)⟩ (by decide +kernel))
    (Or.inl ⟨.x4, 232, rfl, by
      dsimp only [r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; decide⟩)
  let r4 := r3.set .x4 (0x0758#32 + BitVec.ofNat 32 (2 * 116))
  have s4 := c2_step_imm (d := ⟨r4, mkCore2Mem st, csrs⟩) (rd := .x7) (v := arg >>> 2) (by decide)
    (c2_fd 0x380 4 ⟨.SRLI .x7 .x12 2⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x12, 2, rfl, by decide, by
      dsimp only [r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx12]; rfl⟩))))))
  let r5 := r4.set .x7 (arg >>> 2)
  have s5 := c2_step_imm (d := ⟨r5, mkCore2Mem st, csrs⟩) (rd := .x7) (v := srcV) (by decide)
    (c2_fd 0x384 4 ⟨.ANDI .x7 .x7 (.int64 7)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x7, 7, rfl, by
      dsimp only [r5, srcV]; rw [RegFile.get_set_same _ (by decide)]; rfl⟩)))))
  let r6 := r5.set .x7 srcV
  have s6 := c2_step_imm (d := ⟨r6, mkCore2Mem st, csrs⟩) (rd := .x13) (v := arg &&& 3#32)
    (by decide) (c2_fd 0x388 4 ⟨.ANDI .x13 .x12 (.int64 3)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 3, rfl, by
      dsimp only [r6, r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx12]; rfl⟩)))))
  let r7 := r6.set .x13 (arg &&& 3#32)
  have s7 := c2_step_imm (d := ⟨r7, mkCore2Mem st, csrs⟩) (rd := .x14) (v := (arg &&& 3#32) >>> 1)
    (by decide) (c2_fd 0x38c 4 ⟨.SRLI .x14 .x13 1⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x13, 1, rfl, by decide, by
      dsimp only [r7]; rw [RegFile.get_set_same _ (by decide)]; rfl⟩))))))
  let r8 := r7.set .x14 ((arg &&& 3#32) >>> 1)
  have s8 := c2_step_alu3 (d := ⟨r8, mkCore2Mem st, csrs⟩) (rd := .x14)
    (v := ((arg &&& 3#32) >>> 1) ^^^ (arg &&& 3#32)) (by decide)
    (c2_fd 0x390 2 ⟨.XOR .x14 .x14 .x13⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x13, rfl, by
      dsimp only [r8, r7]; rw [RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩))))
  let r9 := r8.set .x14 (((arg &&& 3#32) >>> 1) ^^^ (arg &&& 3#32))
  have hAccBit : ((((arg &&& 3#32) >>> 1) ^^^ (arg &&& 3#32)) &&& 1#32) =
      if accumMode then 1#32 else 0#32 := by
    have haux : ∀ y : BitVec 32, (y &&& 1#32) = if ((y &&& 1#32) != 0#32) then 1#32 else 0#32 :=
      fun y => by
      have hlt : (y &&& 1#32).toNat < 2 := by wnf_omega
      by_cases h0 : (y &&& 1#32) = 0#32
      · simp [h0]
      · have h1 : (y &&& 1#32) = 1#32 := by
          apply BitVec.eq_of_toNat_eq
          have hne : (y &&& 1#32).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
          simp only [BitVec.toNat_ofNat]
          omega
        simp [h1]
    exact haux (((arg &&& 3#32) >>> 1) ^^^ (arg &&& 3#32))
  have s9 := c2_step_imm (d := ⟨r9, mkCore2Mem st, csrs⟩) (rd := .x14)
    (v := if accumMode then 1#32 else 0#32) (by decide)
    (c2_fd 0x392 2 ⟨.ANDI .x14 .x14 (.int64 1)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, 1, rfl, by
      dsimp only [r9]; rw [RegFile.get_set_same _ (by decide)]; exact hAccBit.symm⟩)))))
  let r10 := r9.set .x14 (if accumMode then 1#32 else 0#32)
  have hr10_2 : r10.get .x2 = 0x09e0#32 := by
    dsimp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx2]
  have s10 := c2_step_sw_stack (regs := r10) (st := st) (csrs := csrs) (idx := ⟨1, by decide⟩)
    (by decide) (c2_fd 0x394 2 ⟨.SW .x14 { base := .x2, offset := .int64 4 }⟩ (by decide +kernel))
    (by rw [hr10_2]; decide)
  rw [RegFile.get_set_same _ (by decide)] at s10
  let stA := c2StackSet st ⟨1, by decide⟩ (if accumMode then 1#32 else 0#32)
  have s11 := c2_step_imm (d := ⟨r10, mkCore2Mem stA, csrs⟩) (rd := .x5) (v := 0#32) (by decide)
    (c2_fd 0x396 2 ⟨.ADDI .x5 .x0 (.int64 0)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 0, rfl, by rw [RegFile.get_x0]; decide⟩)
  let r11 := r10.set .x5 0#32
  have s12 := c2_step_imm (d := ⟨r11, mkCore2Mem stA, csrs⟩) (rd := .x6) (v := 0#32) (by decide)
    (c2_fd 0x398 2 ⟨.ADDI .x6 .x0 (.int64 0)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 0, rfl, by rw [RegFile.get_x0]; decide⟩)
  let r12 := r11.set .x6 0#32
  have s13 := c2_step_imm (d := ⟨r12, mkCore2Mem stA, csrs⟩) (rd := .x12) (v := 0x1000#32)
    (by decide) (c2_fd 0x39a 2 ⟨.LUI .x12 (.int64 1)⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨1, rfl, by decide⟩))
  let r13 := r12.set .x12 0x1000#32
  have s14 := c2_step_imm (d := ⟨r13, mkCore2Mem stA, csrs⟩) (rd := .x14) (v := 0x09e0#32 + 544#32)
    (by decide) (c2_fd 0x39c 4 ⟨.ADDI .x14 .x10 (.int64 512)⟩ (by decide +kernel))
    (Or.inl ⟨.x10, 512, rfl, by
      dsimp only [r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; decide⟩)
  let r14 := r13.set .x14 (0x09e0#32 + 544#32)
  have s15 := c2_step_imm (d := ⟨r14, mkCore2Mem stA, csrs⟩) (rd := .x12) (v := 0xfff#32)
    (by decide) (c2_fd 0x3a0 4 ⟨.ADDI .x12 .x12 (.int64 (-1))⟩ (by decide +kernel))
    (Or.inl ⟨.x12, -1, rfl, by
      dsimp only [r14, r13]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]; decide⟩)
  let r15 := r14.set .x12 0xfff#32
  have s16 := c2_step_sw_stack (regs := r15) (st := stA) (csrs := csrs) (idx := ⟨6, by decide⟩)
    (by decide) (c2_fd 0x3a4 2 ⟨.SW .x14 { base := .x2, offset := .int64 24 }⟩ (by decide +kernel))
    (by dsimp only [r15, r14, r13, r12, r11]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr10_2]; decide)
  rw [show r15.get .x14 = 0x09e0#32 + 544#32 by
    dsimp only [r15, r14]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)]] at s16
  have s17 := c2_step_imm (d := ⟨r15, mkCore2Mem st1, csrs⟩) (rd := .x14) (v := 5#32) (by decide)
    (c2_fd 0x3a6 2 ⟨.ADDI .x14 .x0 (.int64 5)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 5, rfl, by rw [RegFile.get_x0]; decide⟩)
  let r16 := r15.set .x14 5#32
  have hr16_7 : r16.get .x7 = srcV := by
    dsimp only [r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)]
  have s18 := c2_step_branch (d := ⟨r16, mkCore2Mem st1, csrs⟩) (tgt := 0x3dc) (taken := is12)
    (by decide) (by decide) (by decide)
    (c2_fd 0x3a8 4 ⟨.BEQ .x7 .x14 (.int64 52)⟩ (by decide +kernel))
    (Or.inl ⟨.x7, .x14, rfl, by
      rw [hr16_7]; dsimp only [r16]; rw [RegFile.get_set_same _ (by decide)]⟩)
    (by decide)
  have hTot := (((((((((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans
    s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans s12).trans s13).trans
    s14).trans s15).trans s16).trans s17).trans s18
  refine ⟨r16, _, hTot, ?_, by simp only [fetchPcsOfLeak, List.cons_append, List.nil_append],
    by dsimp only [r16, r15, r14, r13, r12, r11]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hr10_2],
    by dsimp only [r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
       rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx3],
    by dsimp only [r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4]
       rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_same _ (by decide)],
    by dsimp only [r16, r15, r14, r13, r12, r11]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)],
    by dsimp only [r16, r15, r14, r13, r12]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    hr16_7,
    by dsimp only [r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2]
       rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_same _ (by decide)],
    by dsimp only [r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3]
       rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    by dsimp only [r16, r15]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)]⟩
  cases is12 <;> exact c2LeakSafe_check_events _ (by decide +kernel)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
