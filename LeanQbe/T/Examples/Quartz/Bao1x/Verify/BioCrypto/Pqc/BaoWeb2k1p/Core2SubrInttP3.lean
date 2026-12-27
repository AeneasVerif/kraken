/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2SubrInttMid
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 3. `.Lintt_p3` (`0x2f8 → 0x070`) Fused L6 Layer + Final Scaling -/

noncomputable def c2InttP3IterLeak (k : Nat) : LeakTrace 32 :=
  let a0 := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k))
  let a1 := 0x09e0#32 + BitVec.ofNat 32 (4 * (200 + k))
  [ .fetch 0x30c#32 4, .load a0 .W32, .fetch 0x310#32 4, .load a1 .W32
  , .fetch 0x314#32 4, .fetch 0x318#32 4, .fetch 0x31c#32 4, .jump ] ++
  c2InttL61Leak 0x320#32 ++
  [ .fetch 0x320#32 4, .fetch 0x324#32 2, .fetch 0x326#32 2
  , .fetch 0x328#32 4, .fetch 0x32c#32 4, .fetch 0x330#32 2, .jump ] ++
  c2InttL61Leak 0x332#32 ++
  [ .fetch 0x332#32 2, .fetch 0x334#32 4, .fetch 0x338#32 4, .fetch 0x33c#32 4
  , .fetch 0x340#32 4, .store a0 .W32, .fetch 0x344#32 4, .store a1 .W32
  , .fetch 0x348#32 4, .fetch 0x34c#32 4, .branch (decide (k + 1 ≠ 64)) ]

/-- Exact secret-independent leakage trace of `.Lintt_p3` (`0x2f8 → 0x070`). -/
noncomputable def c2InttP3Leak : LeakTrace 32 :=
  [ .fetch 0x2f8#32 4, .load 0x09f0#32 .W32, .fetch 0x2fc#32 2, .load 0x0760#32 .W32
  , .fetch 0x2fe#32 2, .load 0x0764#32 .W32, .fetch 0x300#32 4, .fetch 0x304#32 4
  , .fetch 0x308#32 4 ] ++
  ((List.range 64).map c2InttP3IterLeak).flatten ++
  [ .fetch 0x350#32 4, .jump ]

theorem c2InttP3Leak_safe : C2LeakSafe c2InttP3Leak := by
  have hIter : ∀ k < 64, C2LeakSafe (c2InttP3IterLeak k) := fun k hk => by
    have ha0 : 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k))).toNat ∧
        (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k))).toNat < 0x1000 := by constructor <;> wnf_omega
    have ha1 : 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (4 * (200 + k))).toNat ∧
        (0x09e0#32 + BitVec.ofNat 32 (4 * (200 + k))).toNat < 0x1000 := by constructor <;> wnf_omega
    have hPre : C2LeakSafe ([ .fetch 0x30c#32 4,
      .load (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k))) .W32
      , .fetch 0x310#32 4, .load (0x09e0#32 + BitVec.ofNat 32 (4 * (200 + k))) .W32
      , .fetch 0x314#32 4, .fetch 0x318#32 4, .fetch 0x31c#32 4, .jump ]) :=
      c2LeakSafe_cons (isCore2PurePc_of_check (by decide)) (c2LeakSafe_cons trivial
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide)) (c2LeakSafe_cons trivial
          (c2LeakSafe_cons (isCore2PurePc_of_check (by
                                                      decide)) (c2LeakSafe_cons
                                                        (isCore2PurePc_of_check (by decide))
            (c2LeakSafe_cons (isCore2PurePc_of_check (by
                                                        decide)) (c2LeakSafe_cons trivial
                                                          c2LeakSafe_nil)))))))
    have hPost : C2LeakSafe ([ .fetch 0x332#32 2, .fetch 0x334#32 4, .fetch 0x338#32 4,
      .fetch 0x33c#32 4
      , .fetch 0x340#32 4, .store (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k))) .W32
      , .fetch 0x344#32 4, .store (0x09e0#32 + BitVec.ofNat 32 (4 * (200 + k))) .W32
      , .fetch 0x348#32 4, .fetch 0x34c#32 4, .branch (decide (k + 1 ≠ 64)) ]) :=
      c2LeakSafe_cons (isCore2PurePc_of_check (by
                                                 decide)) (c2LeakSafe_cons (isCore2PurePc_of_check
                                                   (by decide))
        (c2LeakSafe_cons (isCore2PurePc_of_check (by
                                                    decide)) (c2LeakSafe_cons
                                                      (isCore2PurePc_of_check (by decide))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide)) (c2LeakSafe_cons ha0
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide)) (c2LeakSafe_cons ha1
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                  (c2LeakSafe_cons trivial c2LeakSafe_nil))))))))))
    exact c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append hPre
      (c2InttL61Leak_safe _)) (c2LeakSafe_check_events _ (by decide))) (c2InttL61Leak_safe _)) hPost
  exact c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide))
    (c2LeakSafe_flatten fun l hl => by
      rw [List.mem_map] at hl; rcases hl with ⟨k, hk, rfl⟩
      exact hIter k (List.mem_range.mp hk))) (c2LeakSafe_check_events _ (by decide))

/-- Functional stack update of `.Lintt_p3`: fused final GS layer `L6` (`len = 128`, `startCount =
1`)
with `* 1888 mod 3329` canonical Plantard scaling (`1888 = 1976 * 128⁻¹ mod 3329`). -/
noncomputable def swarInttP3Stack (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 := fun i =>
  if h1 : 136 ≤ i.val ∧ i.val < 200 then
    let a := st i; let b := st ⟨i.val + 64, by omega⟩
    BitVec.ofNat 32 (packSwar16
      (((swarLo16 a.toNat + swarLo16 b.toNat) * 1888) % mlkemQ)
      (((swarHi16 a.toNat + swarHi16 b.toNat) * 1888) % mlkemQ))
  else if h2 : 200 ≤ i.val ∧ i.val < 264 then
    let a := st ⟨i.val - 64, by omega⟩; let b := st i
    BitVec.ofNat 32 (packSwar16
      (((invNttRoot 1 * ((swarLo16 a.toNat + mlkemQ -
        swarLo16 b.toNat % mlkemQ) % mlkemQ)) % mlkemQ * 1888) % mlkemQ)
      (((invNttRoot 1 * ((swarHi16 a.toNat + mlkemQ -
        swarHi16 b.toNat % mlkemQ) % mlkemQ)) % mlkemQ * 1888) % mlkemQ))
  else st i

private theorem swarInttP3Stack_canon (st : Fin 392 → BitVec 32) (i : Nat) (hi : i < 128) :
    swarLo16 (swarInttP3Stack st ⟨136 + i, by omega⟩).toNat < mlkemQ ∧
    swarHi16 (swarInttP3Stack st ⟨136 + i, by omega⟩).toNat < mlkemQ := by
  have hq : mlkemQ = 3329 := rfl
  have hpackLo : ∀ {lo hi : Nat}, lo < mlkemQ → hi < mlkemQ →
      swarLo16 (BitVec.ofNat 32 (packSwar16 lo hi)).toNat = lo := fun {lo hi} hlo hhi => by
    have hlt : packSwar16 lo hi < 2 ^ 32 := by unfold packSwar16; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact (swar16_unpack_pack lo hi (by omega)).1
  have hpackHi : ∀ {lo hi : Nat}, lo < mlkemQ → hi < mlkemQ →
      swarHi16 (BitVec.ofNat 32 (packSwar16 lo hi)).toNat = hi := fun {lo hi} hlo hhi => by
    have hlt : packSwar16 lo hi < 2 ^ 32 := by unfold packSwar16; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact (swar16_unpack_pack lo hi (by omega)).2
  unfold swarInttP3Stack
  by_cases h64 : i < 64
  · rw [dite_eq_left (by dsimp only; omega),
      hpackLo (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hpackHi (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  · rw [dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega),
      hpackLo (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hpackHi (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private theorem swarInttP3Stack_poly (st : Fin 392 → BitVec 32) :
    c2Poly (swarInttP3Stack st) false =
      polyScaleMod 1888 (invNttLayer (c2Poly st false) 1 128) := by
  have hLenL : (c2Poly (swarInttP3Stack st) false).length = mlkemN := polyOfWords128_length _
  have hLenR : (polyScaleMod 1888 (invNttLayer (c2Poly st false) 1 128)).length = mlkemN := by
    simp [polyScaleMod, invNttLayer]
  apply List.ext_getElem (hLenL.trans hLenR.symm)
  intro idx hidx _
  have hidxN : idx < mlkemN := hLenL ▸ hidx
  have hw : idx / 2 < 128 := by dsimp only [mlkemN] at hidxN; omega
  have hEL : (c2Poly (swarInttP3Stack st) false)[idx]'hidx =
      (c2Poly (swarInttP3Stack st) false).getD idx 0 := by
    simp [List.getD_eq_getElem?_getD, hidx]
  have hER : (polyScaleMod 1888 (invNttLayer (c2Poly st false) 1 128))[idx]'(hLenR.symm ▸ hidxN) =
      (polyScaleMod 1888 (invNttLayer (c2Poly st false) 1 128)).getD idx 0 := by
    simp [List.getD_eq_getElem?_getD, hLenR, hidxN]
  rw [hEL, hER]
  unfold polyScaleMod invNttLayer
  conv => rhs; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
    List.getElem?_range hidxN]
  dsimp only [Option.map_some, Option.getD_some, c2Poly]
  rw [polyOfWords128_getD _ hidxN, c2PolyWords_getD _ false hw]
  have hpackLo : ∀ {lo hi : Nat}, lo < mlkemQ → hi < mlkemQ →
      swarLo16 (BitVec.ofNat 32 (packSwar16 lo hi)).toNat = lo := fun {lo hi} hlo hhi => by
    have hlt : packSwar16 lo hi < 2 ^ 32 := by
      have hq : mlkemQ = 3329 := rfl; unfold packSwar16; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact (swar16_unpack_pack lo hi (by have hq : mlkemQ = 3329 := rfl; omega)).1
  have hpackHi : ∀ {lo hi : Nat}, lo < mlkemQ → hi < mlkemQ →
      swarHi16 (BitVec.ofNat 32 (packSwar16 lo hi)).toNat = hi := fun {lo hi} hlo hhi => by
    have hlt : packSwar16 lo hi < 2 ^ 32 := by
      have hq : mlkemQ = 3329 := rfl; unfold packSwar16; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact (swar16_unpack_pack lo hi (by have hq : mlkemQ = 3329 := rfl; omega)).2
  have hdiv256 : idx / 256 = 0 := by dsimp only [mlkemN] at hidxN; omega
  have hmod256 : idx % 256 = idx := Nat.mod_eq_of_lt hidxN
  rw [show 2 * 128 = 256 from rfl, hdiv256, hmod256, Nat.add_zero]
  have hFinOff : ∀ (k : Nat) (hk : k < 128),
      (⟨polyBufWordOff false + k, by simp [polyBufWordOff]; omega⟩ : Fin 392) =
        ⟨136 + k, by omega⟩ := fun k hk => Fin.ext rfl
  by_cases h128 : idx < 128
  · simp only [h128, ↓reduceIte]
    rw [polyOfWords128_getD _ hidxN, polyOfWords128_getD _ (show idx + 128 < mlkemN by
      dsimp only [mlkemN]; omega),
      c2PolyWords_getD _ false hw, c2PolyWords_getD _ false (show (idx + 128) / 2 < 128 by omega),
      hFinOff _ hw, hFinOff _ (show (idx + 128) / 2 < 128 by omega)]
    unfold swarInttP3Stack
    rw [dite_eq_left (by dsimp only; omega)]
    have hidxAdd : (⟨136 + idx / 2 + 64, by omega⟩ : Fin 392) =
        ⟨136 + (idx + 128) / 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hm2 : (idx + 128) % 2 = idx % 2 := by omega
    rw [hidxAdd, hm2]
    by_cases he : idx % 2 = 0
    · simp only [he, ↓reduceIte]
      rw [hpackLo (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), Nat.mod_mul_mod]
    · simp only [he, ↓reduceIte]
      rw [hpackHi (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), Nat.mod_mul_mod]
  · simp only [h128, ↓reduceIte]
    rw [polyOfWords128_getD _ hidxN, polyOfWords128_getD _ (show idx - 128 < mlkemN by
      dsimp only [mlkemN] at hidxN ⊢; omega),
      c2PolyWords_getD _ false hw, c2PolyWords_getD _ false (show (idx - 128) / 2 < 128 by omega),
      hFinOff _ hw, hFinOff _ (show (idx - 128) / 2 < 128 by omega)]
    unfold swarInttP3Stack
    rw [dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega)]
    have hidxSub : (⟨136 + idx / 2 - 64, by omega⟩ : Fin 392) =
        ⟨136 + (idx - 128) / 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hm2 : (idx - 128) % 2 = idx % 2 := by omega
    rw [hidxSub, hm2]
    by_cases he : idx % 2 = 0
    · simp only [he, ↓reduceIte]
      rw [hpackLo (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    · simp only [he, ↓reduceIte]
      rw [hpackHi (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]

private theorem swarInttP3_fin_eq (st stF : Fin 392 → BitVec 32)
    (hStF : ∀ i : Fin 392, stF i =
      if (136 ≤ i.val ∧ i.val < 200) ∨ (200 ≤ i.val ∧ i.val < 264) then swarInttP3Stack st i
      else st i) : stF = swarInttP3Stack st := by
  funext i; rw [hStF i]
  by_cases hc : (136 ≤ i.val ∧ i.val < 200) ∨ (200 ≤ i.val ∧ i.val < 264)
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc]; unfold swarInttP3Stack
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- **`.Lintt_p3` (`0x2f8 → 0x070`) `C2Reach` Spec:** on `POLY0` with all lanes `≤ 53248`,
executes with exact trace `c2InttP3Leak`, jumps to `.Lcmd_done` (`0x070`), preserves `x2, x3`,
preserves all stack outside `POLY0`, and produces canonical `< 3329` output equal to
`polyScaleMod 1888 (invNttLayer (c2Poly st false) 1 128)`! -/
theorem c2_intt_p3_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32)
    (hx26 : regs.get .x26 = 0xFFFF#32) (hst4 : st ⟨4, by decide⟩ = 0x0758#32)
    (hBnd : ∀ (i : Nat) (hi : i < 128),
      swarLo16 (st ⟨136 + i, by omega⟩).toNat ≤ 53248 ∧
      swarHi16 (st ⟨136 + i, by omega⟩).toNat ≤ 53248) :
    let st' := swarInttP3Stack st
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x2f8⟩
        ⟨⟨regs', mkCore2Mem st', csrs⟩, Int64.ofNat 0x070⟩ c2InttP3Leak ∧
      regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 ∧
      (∀ i : Fin 392, ¬ (136 ≤ i.val ∧ i.val < 264) → st' i = st i) ∧
      (∀ (i : Nat) (hi : i < 128),
        swarLo16 (st' ⟨136 + i, by omega⟩).toNat < mlkemQ ∧
        swarHi16 (st' ⟨136 + i, by omega⟩).toNat < mlkemQ) ∧
      c2Poly st' false = polyScaleMod 1888 (invNttLayer (c2Poly st false) 1 128) := by
  have p0 := c2_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨4, by decide⟩)
    (by decide) (c2_fd 0x2f8 4 ⟨.LW .x12 { base := .x2, offset := .int64 16 }⟩ (by decide))
    (by rw [hx2]; decide)
  rw [hst4] at p0; let r1 := regs.set .x12 0x0758#32
  have hro2 : core2RodataWords.getD 2 0#32 = 0x912fe8a0#32 := by decide
  have hro3 : core2RodataWords.getD 3 0#32 = 0x94921c26#32 := by decide
  have p1 := c2_step_lw_rodata (regs := r1) (st := st) (csrs := csrs) (idx := ⟨2, by decide⟩)
    (by decide) (c2_fd 0x2fc 2 ⟨.LW .x8 { base := .x12, offset := .int64 8 }⟩ (by decide))
    (by rw [RegFile.get_set_same _ (by decide)]; decide)
  rw [hro2] at p1; let r2 := r1.set .x8 0x912fe8a0#32
  have p2 := c2_step_lw_rodata (regs := r2) (st := st) (csrs := csrs) (idx := ⟨3, by decide⟩)
    (by decide) (c2_fd 0x2fe 2 ⟨.LW .x9 { base := .x12, offset := .int64 12 }⟩ (by decide))
    (by dsimp only [r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)]; decide)
  rw [hro3] at p2; let r3 := r2.set .x9 0x94921c26#32
  have h16q : (3329#32 : BitVec 32) <<< 4 = BitVec.ofNat 32 (16 * mlkemQ) := by decide
  have p3 := c2_step_imm (d := ⟨r3, mkCore2Mem st, csrs⟩) (rd := .x7)
    (v := BitVec.ofNat 32 (16 * mlkemQ)) (by decide)
    (c2_fd 0x300 4 ⟨.SLLI .x7 .x3 4⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x3, 4, rfl, by decide, by
      dsimp only [r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
                                                                 RegFile.get_set_of_ne _
                                                                   (by decide),
        RegFile.get_set_of_ne _ (by decide), hx3, h16q]⟩))))))
  let r4 := r3.set .x7 (BitVec.ofNat 32 (16 * mlkemQ))
  have p4 := c2_step_imm (d := ⟨r4, mkCore2Mem st, csrs⟩) (rd := .x5)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 136)) (by decide)
    (c2_fd 0x304 4 ⟨.ADDI .x5 .x2 (.int64 544)⟩ (by decide))
    (Or.inl ⟨.x2, 544, rfl, by
      dsimp only [r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
                                                                     RegFile.get_set_of_ne _
                                                                       (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx2]; decide⟩)
  let r5 := r4.set .x5 (0x09e0#32 + BitVec.ofNat 32 (4 * 136))
  have p5 := c2_step_imm (d := ⟨r5, mkCore2Mem st, csrs⟩) (rd := .x6)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 200)) (by decide)
    (c2_fd 0x308 4 ⟨.ADDI .x6 .x5 (.int64 256)⟩ (by decide))
    (Or.inl ⟨.x5, 256, rfl, by rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let r6 := r5.set .x6 (0x09e0#32 + BitVec.ofNat 32 (4 * 200))
  -- 64-word loop `0x30c..0x34c` via `c2Reach_loop`
  let Inv : Nat → MachineState 32 → Prop := fun k s =>
    ∃ rf stK, s = ⟨⟨rf, mkCore2Mem stK, csrs⟩, Int64.ofNat (if k = 64 then 0x350 else 0x30c)⟩ ∧
      rf.get .x2 = 0x09e0#32 ∧ rf.get .x3 = 3329#32 ∧
        rf.get .x6 = 0x09e0#32 + BitVec.ofNat 32 (4 * 200) ∧
      rf.get .x7 = BitVec.ofNat 32 (16 * mlkemQ) ∧ rf.get .x8 = 0x912fe8a0#32 ∧
      rf.get .x9 = 0x94921c26#32 ∧ rf.get .x26 = 0xFFFF#32 ∧
      rf.get .x5 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k)) ∧
      (∀ i : Fin 392, stK i =
        if (136 ≤ i.val ∧ i.val < 136 + k) ∨ (200 ≤ i.val ∧ i.val < 200 + k) then
          swarInttP3Stack st i else st i)
  have hInit : Inv 0 ⟨⟨r6, mkCore2Mem st, csrs⟩, Int64.ofNat 0x30c⟩ := by
    have hR6 : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 → r ≠ .x12 →
      r6.get r = regs.get r := by
      intro r h5 h6 h7 h8 h9 h12; dsimp only [r6, r5, r4, r3, r2, r1]
      rw [RegFile.get_set_of_ne _ h6.symm, RegFile.get_set_of_ne _ h5.symm,
        RegFile.get_set_of_ne _ h7.symm, RegFile.get_set_of_ne _ h9.symm,
        RegFile.get_set_of_ne _ h8.symm, RegFile.get_set_of_ne _ h12.symm]
    refine ⟨r6, st, rfl, (hR6 .x2 (by decide) (by decide) (by
                                                             decide)
                                                               (by decide) (by decide)
                                                                     (by decide)).trans hx2,
      (hR6 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx3,
      RegFile.get_set_same _ (by decide) _,
      by dsimp only [r6, r5]; rw [RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
      by dsimp only [r6, r5, r4, r3]; rw [RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                                        RegFile.get_set_same _ (by decide)],
      by dsimp only [r6, r5, r4]; rw [RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
      (hR6 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26,
      by dsimp only [r6]; rw [RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_same _ (by decide)],
      fun i => by rw [ite_eq_right (by omega)]⟩
  obtain ⟨sF, hInvF, hLoop⟩ := c2Reach_loop (n := 64) (Inv := Inv) (Δf := c2InttP3IterLeak)
    hInit fun k hk s hs => by
      rcases hs with ⟨rf, stK, rfl, h2, h3, h6, h7, h8, h9, h26, h5, hStK⟩
      simp only [show k ≠ 64 by omega, ↓reduceIte]
      let i0 : Fin 392 := ⟨136 + k, by omega⟩
      let i1 : Fin 392 := ⟨200 + k, by omega⟩
      have hst0 : stK i0 = st i0 := by rw [hStK i0, ite_eq_right (by dsimp only [i0]; omega)]
      have hst1 : stK i1 = st i1 := by rw [hStK i1, ite_eq_right (by dsimp only [i1]; omega)]
      let wa := st i0; let wb := st i1
      have a0 := c2_step_lw_stack (regs := rf) (st := stK) (csrs := csrs) (idx := i0) (by decide)
        (c2_fd 0x30c 4 ⟨.LW .x10 { base := .x5, offset := .int64 0 }⟩ (by decide))
        (by rw [h5]; simp [i0])
      rw [hst0] at a0; let f1 := rf.set .x10 wa
      have a1 := c2_step_lw_stack (regs := f1) (st := stK) (csrs := csrs) (idx := i1) (by decide)
        (c2_fd 0x310 4 ⟨.LW .x11 { base := .x5, offset := .int64 256 }⟩ (by decide))
        (by rw [RegFile.get_set_of_ne _ (by decide), h5]; dsimp only [i1]; wnf_omega)
      rw [hst1] at a1; let f2 := f1.set .x11 wb
      have hloBv : ∀ w : BitVec 32, w &&& 0xFFFF#32 = BitVec.ofNat 32 (swarLo16 w.toNat) :=
        fun w => by
        apply BitVec.eq_of_toNat_eq; simp only [swarLo16, BitVec.toNat_ofNat]; wnf_omega
      have hhiBv : ∀ w : BitVec 32, w.ushiftRight 16 = BitVec.ofNat 32 (swarHi16 w.toNat) :=
        fun w => by
        apply BitVec.eq_of_toNat_eq
        simp only [swarHi16, BitVec.toNat_ofNat]
        change w.toNat >>> 16 = (w.toNat / 2 ^ 16) % 2 ^ 32
        rw [Nat.shiftRight_eq_div_pow]; omega
      have a2 := c2_step_alu3 (d := ⟨f2, mkCore2Mem stK, csrs⟩) (rd := .x12)
        (v := BitVec.ofNat 32 (swarLo16 wa.toNat)) (by decide)
        (c2_fd 0x314 4 ⟨.AND .x12 .x10 .x26⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x10, .x26, rfl, by
          dsimp only [f2, f1]; rw [RegFile.get_set_of_ne _ (by decide),
                                                                 RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h26,
                                          hloBv]⟩))))))
      let f3 := f2.set .x12 (BitVec.ofNat 32 (swarLo16 wa.toNat))
      have a3 := c2_step_alu3 (d := ⟨f3, mkCore2Mem stK, csrs⟩) (rd := .x13)
        (v := BitVec.ofNat 32 (swarLo16 wb.toNat)) (by decide)
        (c2_fd 0x318 4 ⟨.AND .x13 .x11 .x26⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x11, .x26, rfl, by
          dsimp only [f3, f2, f1]; rw [RegFile.get_set_of_ne _ (by decide),
                                                                     RegFile.get_set_same _
                                                                       (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), h26, hloBv]⟩))))))
      let f4 := f3.set .x13 (BitVec.ofNat 32 (swarLo16 wb.toNat))
      have a4 := c2_step_jal (d := ⟨f4, mkCore2Mem stK,
        csrs⟩) (tgt := 0x354) (by decide) (by decide)
        (by decide) (c2_fd 0x31c 4 ⟨.JAL .x1 (.int64 56)⟩ (by decide)) (by decide)
      let f5 := f4.set .x1 0x320#32
      have hf5P : ∀ r : Reg, r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        f5.get r = rf.get r := by
        intro r h1r h10r h11r h12r h13r; dsimp only [f5, f4, f3, f2, f1]
        rw [RegFile.get_set_of_ne _ h1r.symm, RegFile.get_set_of_ne _ h13r.symm,
          RegFile.get_set_of_ne _ h12r.symm, RegFile.get_set_of_ne _ h11r.symm,
          RegFile.get_set_of_ne _ h10r.symm]
      have hi1Eq : (⟨136 + (64 + k), by omega⟩ : Fin 392) = i1 := Fin.ext (by
          dsimp only [i1]
          omega)
      have hBnd1 := hBnd (64 + k) (by omega)
      rw [hi1Eq] at hBnd1
      obtain ⟨f6, hLlo, hloA, hloB, hf6P⟩ := c2_intt_l6_1_spec (regs := f5) (st := stK) (csrs :=
        csrs)
        (hBnd k (by omega)).1 hBnd1.1 (by decide)
        (RegFile.get_set_same _ (by decide) _)
        ((hf5P .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3)
        ((hf5P .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7)
        ((hf5P .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8)
        ((hf5P .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9)
        (by dsimp only [f5, f4]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
        (by dsimp only [f5]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_same _ (by decide)])
      let loA := ((swarLo16 wa.toNat + swarLo16 wb.toNat) * 1888) % mlkemQ
      let loB := ((invNttRoot 1 * ((swarLo16 wa.toNat + mlkemQ -
        swarLo16 wb.toNat % mlkemQ) % mlkemQ)) % mlkemQ * 1888) % mlkemQ
      have a5 := c2_step_imm (d := ⟨f6, mkCore2Mem stK, csrs⟩) (rd := .x0) (v := 0#32) (by decide)
        (c2_fd 0x320 4 ⟨.ADDI .x0 .x0 (.int64 0)⟩ (by decide))
        (Or.inl ⟨.x0, 0, rfl, by rw [RegFile.get_x0]; decide⟩)
      rw [RegFile.set_x0] at a5
      have a6 := c2_step_alu3 (d := ⟨f6, mkCore2Mem stK,
        csrs⟩) (rd := .x4) (v := BitVec.ofNat 32 loA)
        (by decide) (c2_fd 0x324 2 ⟨.ADD .x4 .x0 .x12⟩ (by decide))
        (Or.inl ⟨.x0, .x12, rfl, by rw [RegFile.get_x0, hloA, BitVec.zero_add]⟩)
      let f7 := f6.set .x4 (BitVec.ofNat 32 loA)
      have a7 := c2_step_alu3 (d := ⟨f7, mkCore2Mem stK,
        csrs⟩) (rd := .x27) (v := BitVec.ofNat 32 loB)
        (by decide) (c2_fd 0x326 2 ⟨.ADD .x27 .x0 .x13⟩ (by decide))
        (Or.inl ⟨.x0, .x13, rfl, by rw [RegFile.get_x0, RegFile.get_set_of_ne _ (by decide), hloB,
                                      BitVec.zero_add]⟩)
      let f8 := f7.set .x27 (BitVec.ofNat 32 loB)
      have hf8_10 : f8.get .x10 = wa := by
        dsimp only [f8, f7]; rw [RegFile.get_set_of_ne _ (by decide),
                                                               RegFile.get_set_of_ne _ (by decide),
          hf6P .x10 (by decide) (by decide) (by decide) (by decide)]
        dsimp only [f5, f4, f3, f2]; rw [RegFile.get_set_of_ne _ (by decide),
                                                                       RegFile.get_set_of_ne _
                                                                         (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                                        RegFile.get_set_same _ (by decide)]
      have hf8_11 : f8.get .x11 = wb := by
        dsimp only [f8, f7]; rw [RegFile.get_set_of_ne _ (by decide),
                                                               RegFile.get_set_of_ne _ (by decide),
          hf6P .x11 (by decide) (by decide) (by decide) (by decide)]
        dsimp only [f5, f4, f3]; rw [RegFile.get_set_of_ne _ (by decide),
                                                                   RegFile.get_set_of_ne _
                                                                     (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      have a8 := c2_step_imm (d := ⟨f8, mkCore2Mem stK, csrs⟩) (rd := .x12)
        (v := BitVec.ofNat 32 (swarHi16 wa.toNat)) (by decide)
        (c2_fd 0x328 4 ⟨.SRLI .x12 .x10 16⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x10, 16, rfl,
          by decide, by rw [hf8_10, hhiBv]⟩))))))
      let f9 := f8.set .x12 (BitVec.ofNat 32 (swarHi16 wa.toNat))
      have a9 := c2_step_imm (d := ⟨f9, mkCore2Mem stK, csrs⟩) (rd := .x13)
        (v := BitVec.ofNat 32 (swarHi16 wb.toNat)) (by decide)
        (c2_fd 0x32c 4 ⟨.SRLI .x13 .x11 16⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x11, 16, rfl, by decide, by
          rw [RegFile.get_set_of_ne _ (by decide), hf8_11, hhiBv]⟩))))))
      let f10 := f9.set .x13 (BitVec.ofNat 32 (swarHi16 wb.toNat))
      have a10 := c2_step_jal (d := ⟨f10, mkCore2Mem stK,
        csrs⟩) (tgt := 0x354) (by decide) (by decide)
        (by decide) (c2_fd 0x330 2 ⟨.JAL .x1 (.int64 36)⟩ (by decide)) (by decide)
      let f11 := f10.set .x1 0x332#32
      have hf11P : ∀ r : Reg, r ≠ .x1 → r ≠ .x4 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
          r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → f11.get r = rf.get r := by
        intro r h1r h4r h10r h11r h12r h13r h14r h15r h27r
        dsimp only [f11, f10, f9, f8, f7]
        rw [RegFile.get_set_of_ne _ h1r.symm, RegFile.get_set_of_ne _ h13r.symm,
          RegFile.get_set_of_ne _ h12r.symm, RegFile.get_set_of_ne _ h27r.symm,
          RegFile.get_set_of_ne _ h4r.symm, hf6P r h12r h13r h14r h15r,
          hf5P r h1r h10r h11r h12r h13r]
      obtain ⟨f12, hLhi, hhiA, hhiB, hf12P⟩ := c2_intt_l6_1_spec (regs := f11) (st := stK) (csrs :=
        csrs)
        (hBnd k (by omega)).2 hBnd1.2 (by decide)
        (RegFile.get_set_same _ (by decide) _)
        ((hf11P .x3 (by decide) (by decide) (by decide) (by
                                                           decide) (by
                                                               decide) (by decide)
                                                                 (by decide) (by
                                                            decide) (by
                                                            decide)).trans h3)
        ((hf11P .x7 (by decide) (by decide) (by decide) (by
                                                           decide) (by
                                                               decide) (by decide)
                                                                 (by decide) (by
                                                            decide) (by
                                                            decide)).trans h7)
        ((hf11P .x8 (by decide) (by decide) (by decide) (by
                                                           decide) (by
                                                               decide) (by decide)
                                                                 (by decide) (by
                                                            decide) (by
                                                            decide)).trans h8)
        ((hf11P .x9 (by decide) (by decide) (by decide) (by
                                                           decide) (by
                                                               decide) (by decide)
                                                                 (by decide) (by
                                                            decide) (by
                                                            decide)).trans h9)
        (by dsimp only [f11, f10]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)])
        (by dsimp only [f11]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_same _ (by decide)])
      let hiA := ((swarHi16 wa.toNat + swarHi16 wb.toNat) * 1888) % mlkemQ
      let hiB := ((invNttRoot 1 * ((swarHi16 wa.toNat + mlkemQ -
        swarHi16 wb.toNat % mlkemQ) % mlkemQ)) % mlkemQ * 1888) % mlkemQ
      have hpackBv : ∀ lo hi : Nat, lo < mlkemQ → hi < mlkemQ →
          (BitVec.ofNat 32 hi <<< 16) ||| BitVec.ofNat 32 lo =
            BitVec.ofNat 32 (packSwar16 lo hi) := by
        intro lo hi hlo hhi; have hq : mlkemQ = 3329 := rfl
        apply BitVec.eq_of_toNat_eq; unfold packSwar16; wnf_omega
      have a11 := c2_step_imm (d := ⟨f12, mkCore2Mem stK, csrs⟩) (rd := .x12)
        (v := BitVec.ofNat 32 hiA <<< 16) (by
                                             decide) (c2_fd 0x332 2 ⟨.SLLI .x12 .x12 16⟩
                                               (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 16, rfl,
          by decide, by rw [hhiA]⟩))))))
      let f13 := f12.set .x12 (BitVec.ofNat 32 hiA <<< 16)
      have hf13_4 : f13.get .x4 = BitVec.ofNat 32 loA := by
        rw [RegFile.get_set_of_ne _ (by decide),
                                          hf12P .x4 (by decide) (by decide) (by decide) (by decide)]
        dsimp only [f11, f10, f9, f8]; rw [RegFile.get_set_of_ne _ (by
            decide),
              RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                                        RegFile.get_set_same _ (by decide)]
      have a12 := c2_step_alu3 (d := ⟨f13, mkCore2Mem stK, csrs⟩) (rd := .x12)
        (v := BitVec.ofNat 32 (packSwar16 loA hiA)) (by decide)
        (c2_fd 0x334 4 ⟨.OR .x12 .x12 .x4⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, .x4, rfl, by
          rw [RegFile.get_set_same _ (by decide), hf13_4,
            hpackBv loA hiA (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]⟩)))))
      let f14 := f13.set .x12 (BitVec.ofNat 32 (packSwar16 loA hiA))
      have a13 := c2_step_imm (d := ⟨f14, mkCore2Mem stK, csrs⟩) (rd := .x13)
        (v := BitVec.ofNat 32 hiB <<< 16) (by
                                             decide) (c2_fd 0x338 4 ⟨.SLLI .x13 .x13 16⟩
                                               (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, 16, rfl, by decide, by
          dsimp only [f14, f13]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hhiB]⟩))))))
      let f15 := f14.set .x13 (BitVec.ofNat 32 hiB <<< 16)
      have hf15_27 : f15.get .x27 = BitVec.ofNat 32 loB := by
        dsimp only [f15, f14, f13]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hf12P .x27 (by decide) (by decide) (by decide) (by decide)]
        dsimp only [f11, f10, f9]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)]
      have a14 := c2_step_alu3 (d := ⟨f15, mkCore2Mem stK, csrs⟩) (rd := .x13)
        (v := BitVec.ofNat 32 (packSwar16 loB hiB)) (by decide)
        (c2_fd 0x33c 4 ⟨.OR .x13 .x13 .x27⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x27, rfl, by
          rw [RegFile.get_set_same _ (by decide), hf15_27,
            hpackBv loB hiB (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]⟩)))))
      let f16 := f15.set .x13 (BitVec.ofNat 32 (packSwar16 loB hiB))
      have hf16P : ∀ r : Reg, r ≠ .x1 → r ≠ .x4 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
          r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → f16.get r = rf.get r := by
        intro r h1r h4r h10r h11r h12r h13r h14r h15r h27r
        dsimp only [f16, f15, f14, f13]
        rw [RegFile.get_set_of_ne _ h13r.symm, RegFile.get_set_of_ne _ h13r.symm,
          RegFile.get_set_of_ne _ h12r.symm, RegFile.get_set_of_ne _ h12r.symm,
          hf12P r h12r h13r h14r h15r, hf11P r h1r h4r h10r h11r h12r h13r h14r h15r h27r]
      have hf16_5 : f16.get .x5 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k)) :=
        (hf16P .x5 (by decide) (by decide) (by decide) (by
                                                          decide) (by
                                                              decide) (by decide)
                                                                (by decide) (by
                                                            decide) (by
                                                            decide)).trans h5
      have a15 := c2_step_sw_stack (regs := f16) (st := stK) (csrs := csrs) (idx := i0) (by decide)
        (c2_fd 0x340 4 ⟨.SW .x12 { base := .x5, offset := .int64 0 }⟩ (by decide))
        (by rw [hf16_5]; simp [i0])
      rw [show f16.get .x12 = BitVec.ofNat 32 (packSwar16 loA hiA) by
        dsimp only [f16, f15]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]] at a15
      let stK1 := c2StackSet stK i0 (BitVec.ofNat 32 (packSwar16 loA hiA))
      have a16 := c2_step_sw_stack (regs := f16) (st := stK1) (csrs := csrs) (idx := i1) (by decide)
        (c2_fd 0x344 4 ⟨.SW .x13 { base := .x5, offset := .int64 256 }⟩ (by decide))
        (by rw [hf16_5]; dsimp only [i1]; wnf_omega)
      rw [RegFile.get_set_same _ (by decide)] at a16
      let stK2 := c2StackSet stK1 i1 (BitVec.ofNat 32 (packSwar16 loB hiB))
      let n5 := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + (k + 1)))
      have a17 := c2_step_imm (d := ⟨f16, mkCore2Mem stK2, csrs⟩) (rd := .x5) (v := n5) (by decide)
        (c2_fd 0x348 4 ⟨.ADDI .x5 .x5 (.int64 4)⟩ (by decide))
        (Or.inl ⟨.x5, 4, rfl, by rw [hf16_5]; dsimp only [n5]; wnf_omega⟩)
      let f17 := f16.set .x5 n5
      have hf17_6 : f17.get .x6 = 0x09e0#32 + BitVec.ofNat 32 (4 * 200) := by
        rw [RegFile.get_set_of_ne _ (by decide),
          hf16P .x6 (by decide) (by decide) (by decide) (by
                                                           decide) (by
                                                               decide) (by decide)
                                                                 (by decide) (by
                                                            decide) (by
                                                            decide), h6]
      have hbne : (f17.get .x5 != f17.get .x6) = decide (k + 1 ≠ 64) := by
        rw [RegFile.get_set_same _ (by decide), hf17_6]; dsimp only [n5]
        by_cases he : k + 1 = 64
        · rw [he]; simp
        · have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + (k + 1))) ≠
              0x09e0#32 + BitVec.ofNat 32 (4 * 200) := by
            intro h; have h1 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
          simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
      have a18 := c2_step_branch (d := ⟨f17, mkCore2Mem stK2, csrs⟩) (tgt := 0x30c)
        (taken := decide (k + 1 ≠ 64)) (by decide) (by decide) (by decide)
        (c2_fd 0x34c 4 ⟨.BNE .x5 .x6 (.int64 (-64))⟩ (by decide))
        (Or.inr (Or.inl ⟨.x5, .x6, rfl, hbne⟩)) (by decide)
      have hPcK : (if decide (k + 1 ≠ 64) = true then 0x30c else 0x34c + 4) =
          if k + 1 = 64 then 0x350 else 0x30c := by by_cases h : k + 1 = 64 <;> simp [h]
      rw [hPcK] at a18
      refine ⟨_, ⟨f17, stK2, rfl,
        by rw [RegFile.get_set_of_ne _ (by decide),
             hf16P .x2 (by decide) (by decide) (by decide) (by
                                                              decide)
                                                                (by decide) (by decide) (by decide)
                                                                      (by decide) (by decide), h2],
        by rw [RegFile.get_set_of_ne _ (by decide),
             hf16P .x3 (by decide) (by decide) (by decide) (by
                                                              decide)
                                                                (by decide) (by decide) (by decide)
                                                                      (by decide) (by decide), h3],
        hf17_6,
        by rw [RegFile.get_set_of_ne _ (by decide),
             hf16P .x7 (by decide) (by decide) (by decide) (by
                                                              decide)
                                                                (by decide) (by decide) (by decide)
                                                                      (by decide) (by decide), h7],
        by rw [RegFile.get_set_of_ne _ (by decide),
             hf16P .x8 (by decide) (by decide) (by decide) (by
                                                              decide)
                                                                (by decide) (by decide) (by decide)
                                                                      (by decide) (by decide), h8],
        by rw [RegFile.get_set_of_ne _ (by decide),
             hf16P .x9 (by decide) (by decide) (by decide) (by
                                                              decide)
                                                                (by decide) (by decide) (by decide)
                                                                      (by decide) (by decide), h9],
        by rw [RegFile.get_set_of_ne _ (by decide),
             hf16P .x26 (by decide) (by decide) (by decide) (by
                                                               decide)
                                                                 (by
                                                                     decide) (by decide)
                                                                       (by decide) (by
                                                            decide) (by
                                                            decide), h26],
        RegFile.get_set_same _ (by decide) _, fun i => ?_⟩, ?_⟩
      · dsimp only [stK2, stK1]
        by_cases hi1 : i = i1
        · subst hi1; rw [c2StackSet_same, ite_eq_left (by dsimp only [i1]; omega)]
          unfold swarInttP3Stack
          rw [dite_eq_right (by dsimp only [i1]; omega), dite_eq_left (by dsimp only [i1]; omega)]
          have hsub : (⟨i1.val - 64, by dsimp only [i1]
                                        omega⟩ : Fin 392) = i0 := Fin.ext (by dsimp only [i1, i0]
                                                                              omega)
          rw [hsub]
        · rw [c2StackSet_ne _ hi1]
          by_cases hi0 : i = i0
          · subst hi0; rw [c2StackSet_same, ite_eq_left (by dsimp only [i0]; omega)]
            unfold swarInttP3Stack; rw [dite_eq_left (by dsimp only [i0]; omega)]
            have hadd : (⟨i0.val + 64, by dsimp only [i0]
                                          omega⟩ : Fin 392) = i1 :=
                                            Fin.ext (by dsimp only [i0, i1]; omega)
            rw [hadd]
          · rw [c2StackSet_ne _ hi0, hStK i]
            have hne0 : i.val ≠ 136 + k := fun h => hi0 (Fin.ext h)
            have hne1 : i.val ≠ 200 + k := fun h => hi1 (Fin.ext h)
            by_cases hc : (136 ≤ i.val ∧ i.val < 136 + k) ∨ (200 ≤ i.val ∧ i.val < 200 + k)
            · rw [ite_eq_left hc, ite_eq_left (by omega)]
            · rw [ite_eq_right hc, ite_eq_right (by omega)]
      · have hAll := (((((((((((((((((((a0.trans a1).trans a2).trans a3).trans a4).trans hLlo).trans
          a5).trans a6).trans a7).trans a8).trans a9).trans a10).trans hLhi).trans a11).trans
          a12).trans a13).trans a14).trans a15).trans a16).trans a17).trans a18
        have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 :=
          fun h e => e ▸ h
        exact hCast hAll (by simp only [c2InttP3IterLeak, i0, i1, List.append_assoc,
                               List.cons_append, List.nil_append])
  rcases hInvF with ⟨rfF, stF, rfl, hF2, hF3, _, _, _, _, _, _, hStF⟩
  simp only [↓reduceIte] at hLoop
  rw [swarInttP3_fin_eq st stF hStF] at hLoop
  have hJmp := c2_step_jal (d := ⟨rfF, mkCore2Mem (swarInttP3Stack st), csrs⟩) (tgt := 0x070)
    (by decide) (by decide) (by decide) (c2_fd 0x350 4 ⟨.JAL .x0 (.int64 (-736))⟩ (by decide))
    (by decide)
  rw [RegFile.set_x0] at hJmp
  refine ⟨rfF, ?_, hF2, hF3, fun i hi => by
      unfold swarInttP3Stack; rw [dite_eq_right (by omega), dite_eq_right (by omega)],
    swarInttP3Stack_canon st, swarInttP3Stack_poly st⟩
  have hAll := ((((((p0.trans p1).trans p2).trans p3).trans p4).trans p5).trans hLoop).trans hJmp
  simpa only [c2InttP3Leak, List.cons_append, List.nil_append, List.append_assoc,
    show (0x09e0#32 + BitVec.ofNat 32 (4 * (⟨4, by decide⟩ : Fin 392).val)) = 0x09f0#32 by decide,
    show (0x0758#32 + BitVec.ofNat 32 (4 * (⟨2, by decide⟩ : Fin 90).val)) = 0x0760#32 by decide,
    show (0x0758#32 + BitVec.ofNat 32 (4 * (⟨3, by decide⟩ : Fin 90).val)) = 0x0764#32 by decide]
    using hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
