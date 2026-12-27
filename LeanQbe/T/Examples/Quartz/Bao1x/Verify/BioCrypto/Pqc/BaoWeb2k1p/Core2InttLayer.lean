/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2SubrInttP3
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2DoNttLayer
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Full Inverse NTT Command (`.Lcmd_intt`, `0x224 → 0x070`) (`Core2CmdIntt`)

End-to-end Kraken `CTByteSem` (`CtProfile.bao1x`) functional correctness and constant-time proof
for `.Lcmd_intt` (`0x224..0x350` → `.Lcmd_done` `0x070`) in `baoweb_2k1p_768_c2`:
- 6 SWAR Plantard GS layers (`L = 0..5`, `lenW = 2^L`, `step = 64 / 2^L`),
- Automatic `.Lintt_mid8` reduction (`Core2SubrInttMid.c2_intt_mid8_spec`) after `L = 3`,
- Fused L6 + final scaling pass `.Lintt_p3` (`Core2SubrInttP3.c2_intt_p3_spec`),
- Produces canonical `< 3329` output equal to `polyScaleMod 1976 (invNtt (c2Poly st false))`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Pure INTT Prefix, Layer Parameters, Bounds, & Leakage Traces -/

/-- First `L` GS INTT layers (`L = 0..7`) of `BoringSsl.Ref.MlKem768.invNtt`. -/
noncomputable def invNttPrefix : Nat → Poly → Poly
  | 0, f => f.map (· % mlkemQ)
  | L + 1, f => invNttLayer (invNttPrefix L f) (64 / 2 ^ L) (2 ^ (L + 1))

theorem invNtt_eq_prefix7 (f : Poly) :
    invNtt f = (invNttPrefix 7 f).map (fun c => (c * mlkemInv128) % mlkemQ) := by
  rfl

/-- Bias multiplier `B_L` (`x8 = packSwar16 (B_L * q) (B_L * q)`) entering GS layer `L < 6`. -/
noncomputable def inttBiasMult : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 4
  | 5 => 8
  | _ => 16

/-- Per-word upper bound (`≤ B * 3328`) for `POLY0[i]` (`i < 128`) entering GS layer `L ≤ 6`. -/
noncomputable def inttWordBound (L i : Nat) : Nat :=
  match L with
  | 0 => 3328
  | 1 => if i % 2 = 0 then 2 * 3328 else 3328
  | 2 => if i % 4 = 0 then 4 * 3328 else if i % 4 = 1 then 2 * 3328 else 3328
  | 3 =>
    if i % 8 = 0 then 8 * 3328
    else if i % 8 = 1 then 4 * 3328
    else if i % 8 < 4 then 2 * 3328
    else 3328
  | 4 => 4 * 3328
  | 5 => 8 * 3328
  | _ => 16 * 3328

/-- Pure arithmetic identities for `L < 6` (kept outside `C2Reach` proof contexts). -/
theorem intt_layer_arith (L : Nat) (hL : L < 6) :
    let lenW := 2 ^ L
    let step := 64 / lenW
    step * (2 * lenW) = 128 ∧ 0 < lenW ∧ 0 < step ∧
    2 * step - 1 < 128 ∧
    BitVec.ofNat 32 (packSwar16 (inttBiasMult L * mlkemQ) (inttBiasMult L * mlkemQ)) <<< 1 =
      BitVec.ofNat 32 (packSwar16 (2 * inttBiasMult L * mlkemQ) (2 * inttBiasMult L * mlkemQ)) ∧
    (BitVec.ofNat 32 (4 * lenW) != 32#32) = decide (L ≠ 3) ∧
    (if decide (L ≠ 3) = true then 0x2ec else 0x29c + 4) =
      (if L = 3 then 0x2a0 else 0x2ec) ∧
    (BitVec.ofNat 32 (4 * lenW)) <<< 1 = BitVec.ofNat 32 (4 * 2 ^ (L + 1)) ∧
    (!(128#32 : BitVec 32).slt (BitVec.ofNat 32 (4 * 2 ^ (L + 1)))) = decide (L + 1 < 6) ∧
    (if decide (L + 1 < 6) = true then 0x23c else 0x2f4 + 4) =
      (if L + 1 = 6 then 0x2f8 else 0x23c) ∧
    (L ≠ 3 → 2 * inttBiasMult L = inttBiasMult (L + 1)) ∧
    2 * step - 1 - step = 2 * (64 / 2 ^ (L + 1)) - 1 := by
  have h : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact per-iteration leakage trace of `.Lintt_j` (`0x254..0x288`). -/
noncomputable def c2InttJIterLeak (lenW blk j : Nat) : LeakTrace 32 :=
  let a0 := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + blk * (2 * lenW) + j))
  let a1 := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + blk * (2 * lenW) + lenW + j))
  [ .fetch 0x254#32 2, .load a0 .W32, .fetch 0x256#32 2, .load a1 .W32
  , .fetch 0x258#32 4, .fetch 0x25c#32 4, .fetch 0x260#32 2, .fetch 0x262#32 2, .store a0 .W32
  , .fetch 0x264#32 4, .fetch 0x268#32 4, .fetch 0x26c#32 4, .fetch 0x270#32 4
  , .fetch 0x274#32 4, .fetch 0x278#32 4, .fetch 0x27c#32 4, .fetch 0x280#32 2
  , .fetch 0x282#32 2, .store a1 .W32, .fetch 0x284#32 2, .fetch 0x286#32 2
  , .fetch 0x288#32 4, .branch (decide (j + 1 ≠ lenW)) ]

/-- Exact per-block leakage trace of `.Lintt_start` (`0x244..0x290`). -/
noncomputable def c2InttStartIterLeak (L blk : Nat) : LeakTrace 32 :=
  let lenW := 2 ^ L
  let step := 64 / lenW
  let zAddr := 0x0758#32 + BitVec.ofNat 32 (2 * (52 + (2 * step - 1 - blk)))
  [ .fetch 0x244#32 4, .load zAddr .W16, .fetch 0x248#32 4, .fetch 0x24c#32 4
  , .fetch 0x250#32 2, .fetch 0x252#32 2 ] ++
  ((List.range lenW).map (c2InttJIterLeak lenW blk)).flatten ++
  [ .fetch 0x28c#32 4, .fetch 0x290#32 4, .branch (decide (blk + 1 ≠ step)) ]

/-- Exact per-layer leakage trace of `.Lintt_len` (`0x23c..0x2f4`). -/
noncomputable def c2InttLayerLeak (L : Nat) : LeakTrace 32 :=
  let step := 64 / 2 ^ L
  [ .fetch 0x23c#32 4, .fetch 0x240#32 4 ] ++
  ((List.range step).map (c2InttStartIterLeak L)).flatten ++
  [ .fetch 0x294#32 4, .fetch 0x298#32 4, .fetch 0x29c#32 4, .branch (decide (L ≠ 3)) ] ++
  (if L = 3 then c2InttMid8Leak else []) ++
  [ .fetch 0x2ec#32 4, .fetch 0x2f0#32 4, .fetch 0x2f4#32 4, .branch (decide (L + 1 < 6)) ]

/-- Exact total secret-independent leakage trace of `.Lcmd_intt` (`0x224 → 0x070`). -/
noncomputable def c2CmdInttLeak : LeakTrace 32 :=
  [ .fetch 0x224#32 4, .load 0x09f0#32 .W32, .fetch 0x228#32 2, .load 0x0758#32 .W32
  , .fetch 0x22a#32 2, .fetch 0x22c#32 2, .fetch 0x22e#32 2, .fetch 0x230#32 4
  , .fetch 0x234#32 4, .fetch 0x238#32 4 ] ++
  ((List.range 6).map c2InttLayerLeak).flatten ++
  c2InttP3Leak

theorem c2CmdInttLeak_safe : C2LeakSafe c2CmdInttLeak := by
  have hS : ∀ w < 392, 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (4 * w)).toNat ∧
      (0x09e0#32 + BitVec.ofNat 32 (4 * w)).toNat < 0x1000 := fun w hw => by
    constructor <;> wnf_omega
  have hJ : ∀ lenW blk j, blk * (2 * lenW) + 2 * lenW ≤ 128 → j < lenW →
      C2LeakSafe (c2InttJIterLeak lenW blk j) := fun lenW blk j hfit hj => by
    have ha0 := hS (136 + blk * (2 * lenW) + j) (by omega)
    have ha1 := hS (136 + blk * (2 * lenW) + lenW + j) (by omega)
    exact c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
      (c2LeakSafe_cons trivial
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
          (c2LeakSafe_cons trivial
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                  (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                    (c2LeakSafe_cons ha0
                      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                  (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                    (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                        (c2LeakSafe_cons ha1
                                          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                                (c2LeakSafe_cons trivial
                                                  c2LeakSafe_nil))))))))))))))))))))))
  have hLay : ∀ L < 6, C2LeakSafe (c2InttLayerLeak L) := fun L hL => by
    obtain ⟨hSL1, _, _, _, _, _, _, _, _, _, _, _⟩ := intt_layer_arith L hL
    have hBlk : ∀ blk < 64 / 2 ^ L, C2LeakSafe (c2InttStartIterLeak L blk) := fun blk hblk => by
      have hfit : blk * (2 * 2 ^ L) + 2 * 2 ^ L ≤ 128 := by
        have h1 : (blk + 1) * (2 * 2 ^ L) ≤ (64 / 2 ^ L) * (2 * 2 ^ L) :=
          Nat.mul_le_mul_right _ hblk
        rw [hSL1, Nat.add_mul, Nat.one_mul] at h1
        exact h1
      refine c2LeakSafe_append (c2LeakSafe_append ?_ (c2LeakSafe_flatten fun l hl => ?_))
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
            (c2LeakSafe_cons trivial c2LeakSafe_nil)))
      · exact c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
          (c2LeakSafe_cons trivial
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                  (c2LeakSafe_cons (isCore2PurePc_of_check (by decide)) c2LeakSafe_nil)))))
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
        exact hJ (2 ^ L) blk j hfit (List.mem_range.mp hj)
    refine c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append
      (c2LeakSafe_append (c2LeakSafe_check_events _ (by
                                                       decide)) (c2LeakSafe_flatten fun l hl => ?_))
      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
            (c2LeakSafe_cons trivial c2LeakSafe_nil)))))
      (by
        by_cases h3 : L = 3
        · simp only [h3, ↓reduceIte]
          exact c2InttMid8Leak_safe
        · simp only [h3, ↓reduceIte]
          exact c2LeakSafe_nil))
      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
            (c2LeakSafe_cons trivial c2LeakSafe_nil))))
    obtain ⟨blk, hblk, rfl⟩ := List.mem_map.mp hl
    exact hBlk blk (List.mem_range.mp hblk)
  refine c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide))
    (c2LeakSafe_flatten fun l hl => ?_)) c2InttP3Leak_safe
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hl
  exact hLay L (List.mem_range.mp hL)

/-! ## 2. Functional SWAR GS Block & Layer Updates -/

/-- Functional SWAR update of one GS butterfly block `blk` (`lenW` word pairs) in `POLY0`. -/
noncomputable def swarInttBlockUpdate (lenW blk : Nat) (bias zu : BitVec 32)
    (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 := fun i =>
  if h1 : 136 + blk * (2 * lenW) ≤ i.val ∧ i.val < 136 + blk * (2 * lenW) + lenW ∧
      i.val + lenW < 392 then
    st i + st ⟨i.val + lenW, by omega⟩
  else if h2 : 136 + blk * (2 * lenW) + lenW ≤ i.val ∧
      i.val < 136 + blk * (2 * lenW) + 2 * lenW then
    swarPlantardWord (st i + bias - st ⟨i.val - lenW, by omega⟩) zu
  else st i

/-- Functional SWAR update of GS layer `L < 6` (`lenW = 2^L`, `step = 64 / 2^L`) on `POLY0`,
including `.Lintt_mid8` when `L = 3`. -/
noncomputable def swarInttLayerUpdate (L : Nat) (st : Fin 392 → BitVec 32) :
    Fin 392 → BitVec 32 :=
  let lenW := 2 ^ L
  let step := 64 / lenW
  let bias := BitVec.ofNat 32 (packSwar16 (inttBiasMult L * mlkemQ) (inttBiasMult L * mlkemQ))
  let stRaw := (List.range step).foldl (fun acc blk =>
    let zu := BitVec.ofNat 32 ((core2ZetaU16 (2 * step - 1 - blk) * mlkemQInv32) % 2 ^ 32)
    swarInttBlockUpdate lenW blk bias zu acc) st
  if L = 3 then swarInttMid8Stack stRaw else stRaw

/-- Full `.Lcmd_intt` stack transformation (`6` SWAR GS layers + `mid8` + `p3`). -/
noncomputable def swarCmdInttStack (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  swarInttP3Stack ((List.range 6).foldl (fun acc L => swarInttLayerUpdate L acc) st)

/-! ## 3. Inner `.Lintt_j` Loop (`0x254 → 0x28c`, `c2Reach_loop`) -/

theorem c2_intt_j_loop {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {lenW blk : Nat} {bias zu : BitVec 32}
    (hlenPos : 0 < lenW) (hFit : blk * (2 * lenW) + 2 * lenW ≤ 128)
    (hx3 : regs.get .x3 = 3329#32) (hx8 : regs.get .x8 = bias)
    (hx26 : regs.get .x26 = 0xFFFF#32) (hx27 : regs.get .x27 = zu)
    (hx10 : regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + blk * (2 * lenW))))
    (hx11 : regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + blk * (2 * lenW) + lenW)))
    (hx7 : regs.get .x7 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + blk * (2 * lenW) + lenW))) :
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x254⟩
        ⟨⟨regs', mkCore2Mem (swarInttBlockUpdate lenW blk bias zu st), csrs⟩, Int64.ofNat 0x28c⟩
        (((List.range lenW).map (c2InttJIterLeak lenW blk)).flatten) ∧
      regs'.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + blk * (2 * lenW) + 2 * lenW)) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        regs'.get r = regs.get r) := by
  let p0 := 136 + blk * (2 * lenW)
  let Inv : Nat → MachineState 32 → Prop := fun j s =>
    ∃ rf stJ,
      s = ⟨⟨rf, mkCore2Mem stJ, csrs⟩, Int64.ofNat (if j = lenW then 0x28c else 0x254)⟩ ∧
      rf.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (p0 + j)) ∧
      rf.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (p0 + lenW + j)) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        rf.get r = regs.get r) ∧
      (∀ i : Fin 392, stJ i =
        if h1 : p0 ≤ i.val ∧ i.val < p0 + j ∧ i.val + lenW < 392 then
          st i + st ⟨i.val + lenW, by omega⟩
        else if h2 : p0 + lenW ≤ i.val ∧ i.val < p0 + lenW + j then
          swarPlantardWord (st i + bias - st ⟨i.val - lenW, by omega⟩) zu
        else st i)
  have hInit : Inv 0 ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x254⟩ :=
    ⟨regs, st, by simp [show (0 : Nat) ≠ lenW by omega], by simpa [p0] using hx10,
      by simpa [p0] using hx11, fun _ _ _ _ _ _ _ => rfl,
      fun i => by
        rw [dite_eq_right (by omega)]
        rw [dite_eq_right (by omega)]⟩
  obtain ⟨sF, hInvF, hLoop⟩ := c2Reach_loop (n := lenW) (Inv := Inv)
    (Δf := c2InttJIterLeak lenW blk) hInit fun j hj s hs => by
      rcases hs with ⟨rf, stJ, rfl, h10, h11, hPres, hStJ⟩
      simp only [show j ≠ lenW by omega, ↓reduceIte]
      let i0 : Fin 392 := ⟨p0 + j, by omega⟩
      let i1 : Fin 392 := ⟨p0 + lenW + j, by omega⟩
      have hst0 : stJ i0 = st i0 := by
        rw [hStJ i0, dite_eq_right (by dsimp only [i0]; omega),
          dite_eq_right (by dsimp only [i0]; omega)]
      have hst1 : stJ i1 = st i1 := by
        rw [hStJ i1, dite_eq_right (by dsimp only [i1]; omega),
          dite_eq_right (by dsimp only [i1]; omega)]
      let wa := st i0
      let wb := st i1
      have k0 := c2_step_lw_stack (regs := rf) (st := stJ) (csrs := csrs) (idx := i0) (by decide)
        (c2_fd 0x254 2 ⟨.LW .x12 { base := .x10, offset := .int64 0 }⟩ (by decide))
        (by rw [h10]; simp [i0])
      rw [hst0] at k0
      let r1 := rf.set .x12 wa
      have k1 := c2_step_lw_stack (regs := r1) (st := stJ) (csrs := csrs) (idx := i1) (by decide)
        (c2_fd 0x256 2 ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩ (by decide))
        (by rw [RegFile.get_set_of_ne _ (by decide), h11]; simp [i1])
      rw [hst1] at k1
      let r2 := r1.set .x13 wb
      have hr2_8 : r2.get .x8 = bias := by
        dsimp only [r2, r1]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hPres .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx8]
      have k2 := c2_step_alu3 (d := ⟨r2, mkCore2Mem stJ, csrs⟩) (rd := .x14) (v := wb + bias)
        (by decide) (c2_fd 0x258 4 ⟨.ADD .x14 .x13 .x8⟩ (by decide))
        (Or.inl ⟨.x13, .x8, rfl, by rw [RegFile.get_set_same _ (by decide), hr2_8]⟩)
      let r3 := r2.set .x14 (wb + bias)
      let diff := wb + bias - wa
      have k3 := c2_step_alu3 (d := ⟨r3, mkCore2Mem stJ, csrs⟩) (rd := .x14) (v := diff)
        (by decide) (c2_fd 0x25c 4 ⟨.SUB .x14 .x14 .x12⟩ (by decide))
        (Or.inr (Or.inl ⟨.x14, .x12, rfl, by
          dsimp only [r3, r2, diff]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩))
      let r4 := r3.set .x14 diff
      have k4 := c2_step_alu3 (d := ⟨r4, mkCore2Mem stJ, csrs⟩) (rd := .x12) (v := wa + wb)
        (by decide) (c2_fd 0x260 2 ⟨.ADD .x12 .x12 .x13⟩ (by decide))
        (Or.inl ⟨.x12, .x13, rfl, by
          dsimp only [r4, r3, r2]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)]⟩)
      let r5 := r4.set .x12 (wa + wb)
      have hr5P : ∀ r : Reg, r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r5.get r = rf.get r := by
        intro r h12r h13r h14r
        dsimp only [r5, r4, r3, r2, r1]
        rw [RegFile.get_set_of_ne _ h12r.symm, RegFile.get_set_of_ne _ h14r.symm,
          RegFile.get_set_of_ne _ h14r.symm, RegFile.get_set_of_ne _ h13r.symm,
          RegFile.get_set_of_ne _ h12r.symm]
      have k5 := c2_step_sw_stack (regs := r5) (st := stJ) (csrs := csrs) (idx := i0) (by decide)
        (c2_fd 0x262 2 ⟨.SW .x12 { base := .x10, offset := .int64 0 }⟩ (by decide))
        (by rw [hr5P .x10 (by decide) (by decide) (by decide), h10]; simp [i0])
      rw [RegFile.get_set_same _ (by decide)] at k5
      let stJ1 := c2StackSet stJ i0 (wa + wb)
      let hi := diff.ushiftRight 16
      let lo := diff &&& 0xFFFF#32
      have k6 := c2_step_imm (d := ⟨r5, mkCore2Mem stJ1, csrs⟩) (rd := .x13) (v := hi)
        (by decide) (c2_fd 0x264 4 ⟨.SRLI .x13 .x14 16⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x14, 16, rfl, by decide, by
          dsimp only [r5, hi]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩))))))
      let r6 := r5.set .x13 hi
      have k7 := c2_step_alu3 (d := ⟨r6, mkCore2Mem stJ1, csrs⟩) (rd := .x15) (v := lo)
        (by decide) (c2_fd 0x268 4 ⟨.AND .x15 .x14 .x26⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x26, rfl, by
          dsimp only [r6, r5, lo]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr5P .x26 (by decide) (by decide) (by decide),
            hPres .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx26]⟩))))))
      let r7 := r6.set .x15 lo
      have hr7_27 : r7.get .x27 = zu := by
        dsimp only [r7, r6]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hr5P .x27 (by decide) (by decide) (by decide),
          hPres .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx27]
      have k8 := c2_step_alu3 (d := ⟨r7, mkCore2Mem stJ1, csrs⟩) (rd := .x13) (v := hi * zu)
        (by decide) (c2_fd 0x26c 4 ⟨.MUL .x13 .x13 .x27⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x27, rfl, by
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            hr7_27]⟩)))))))))
      let r8 := r7.set .x13 (hi * zu)
      have k9 := c2_step_alu3 (d := ⟨r8, mkCore2Mem stJ1, csrs⟩) (rd := .x15) (v := lo * zu)
        (by decide) (c2_fd 0x270 4 ⟨.MUL .x15 .x15 .x27⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x27, rfl, by
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hr7_27]⟩)))))))))
      let r9 := r8.set .x15 (lo * zu)
      have hr9_3 : r9.get .x3 = 3329#32 := by
        dsimp only [r9, r8, r7, r6]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hr5P .x3 (by decide) (by decide) (by decide),
          hPres .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
      let pHi := u32Mulhu (hi * zu) 3329#32
      let pLo := u32Mulhu (lo * zu) 3329#32
      have k10 := c2_step_alu3 (d := ⟨r9, mkCore2Mem stJ1, csrs⟩) (rd := .x13) (v := pHi)
        (by decide) (c2_fd 0x274 4 ⟨.MULHU .x13 .x13 .x3⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x13, .x3, rfl, by
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
                                            hr9_3]⟩)))))))))
      let r10 := r9.set .x13 pHi
      have k11 := c2_step_alu3 (d := ⟨r10, mkCore2Mem stJ1, csrs⟩) (rd := .x15) (v := pLo)
        (by decide) (c2_fd 0x278 4 ⟨.MULHU .x15 .x15 .x3⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x15, .x3, rfl, by
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hr9_3]⟩)))))))))
      let r11 := r10.set .x15 pLo
      have k12 := c2_step_imm (d := ⟨r11, mkCore2Mem stJ1, csrs⟩) (rd := .x13) (v := pHi <<< 16)
        (by decide) (c2_fd 0x27c 4 ⟨.SLLI .x13 .x13 16⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, 16, rfl, by decide, by
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩))))))
      let r12 := r11.set .x13 (pHi <<< 16)
      have hswEq : (pHi <<< 16) ||| pLo = swarPlantardWord diff zu := rfl
      have k13 := c2_step_alu3 (d := ⟨r12, mkCore2Mem stJ1, csrs⟩) (rd := .x13)
        (v := swarPlantardWord diff zu) (by decide) (c2_fd 0x280 2 ⟨.OR .x13 .x13 .x15⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x15, rfl, by
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide), hswEq]⟩)))))
      let r13 := r12.set .x13 (swarPlantardWord diff zu)
      have hr13P : ∀ r : Reg, r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
          r13.get r = rf.get r := by
        intro r h12r h13r h14r h15r
        dsimp only [r13, r12, r11, r10, r9, r8, r7, r6]
        rw [RegFile.get_set_of_ne _ h13r.symm, RegFile.get_set_of_ne _ h13r.symm,
          RegFile.get_set_of_ne _ h15r.symm, RegFile.get_set_of_ne _ h13r.symm,
          RegFile.get_set_of_ne _ h15r.symm, RegFile.get_set_of_ne _ h13r.symm,
          RegFile.get_set_of_ne _ h15r.symm, RegFile.get_set_of_ne _ h13r.symm,
          hr5P r h12r h13r h14r]
      have k14 := c2_step_sw_stack (regs := r13) (st := stJ1) (csrs := csrs) (idx := i1) (by decide)
        (c2_fd 0x282 2 ⟨.SW .x13 { base := .x11, offset := .int64 0 }⟩ (by decide))
        (by rw [hr13P .x11 (by decide) (by decide) (by decide) (by decide), h11]; simp [i1])
      rw [RegFile.get_set_same _ (by decide)] at k14
      let stJ2 := c2StackSet stJ1 i1 (swarPlantardWord diff zu)
      let n10 := 0x09e0#32 + BitVec.ofNat 32 (4 * (p0 + (j + 1)))
      let n11 := 0x09e0#32 + BitVec.ofNat 32 (4 * (p0 + lenW + (j + 1)))
      have hAdd10 : (0x09e0#32 + BitVec.ofNat 32 (4 * (p0 + j))) + 4#32 = n10 := by
        dsimp only [n10]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hAdd11 : (0x09e0#32 + BitVec.ofNat 32 (4 * (p0 + lenW + j))) + 4#32 = n11 := by
        dsimp only [n11]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have k15 := c2_step_imm (d := ⟨r13, mkCore2Mem stJ2, csrs⟩) (rd := .x10) (v := n10)
        (by decide) (c2_fd 0x284 2 ⟨.ADDI .x10 .x10 (.int64 4)⟩ (by decide))
        (Or.inl ⟨.x10, 4, rfl, by
          rw [hr13P .x10 (by decide) (by decide) (by decide) (by decide), h10]; exact hAdd10.symm⟩)
      let r14 := r13.set .x10 n10
      have k16 := c2_step_imm (d := ⟨r14, mkCore2Mem stJ2, csrs⟩) (rd := .x11) (v := n11)
        (by decide) (c2_fd 0x286 2 ⟨.ADDI .x11 .x11 (.int64 4)⟩ (by decide))
        (Or.inl ⟨.x11, 4, rfl, by
          rw [RegFile.get_set_of_ne _ (by decide),
            hr13P .x11 (by decide) (by decide) (by decide) (by decide), h11]; exact hAdd11.symm⟩)
      let r15 := r14.set .x11 n11
      have hr15_7 : r15.get .x7 = 0x09e0#32 + BitVec.ofNat 32 (4 * (p0 + lenW)) := by
        dsimp only [r15, r14]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hr13P .x7 (by decide) (by decide) (by decide) (by decide),
          hPres .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx7]
      have hbne : (r15.get .x10 != r15.get .x7) = decide (j + 1 ≠ lenW) := by
        dsimp only [r15]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hr15_7]
        dsimp only [n10]
        by_cases he : j + 1 = lenW
        · rw [he]; simp
        · have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (p0 + (j + 1))) ≠
              0x09e0#32 + BitVec.ofNat 32 (4 * (p0 + lenW)) := by
            intro h; have h1 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
          simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
      have k17 := c2_step_branch (d := ⟨r15, mkCore2Mem stJ2, csrs⟩) (tgt := 0x254)
        (taken := decide (j + 1 ≠ lenW)) (by decide) (by decide) (by decide)
        (c2_fd 0x288 4 ⟨.BNE .x10 .x7 (.int64 (-52))⟩ (by decide))
        (Or.inr (Or.inl ⟨.x10, .x7, rfl, hbne⟩)) (by decide)
      have hPcIf : (if decide (j + 1 ≠ lenW) = true then 0x254 else 0x288 + 4) =
          if j + 1 = lenW then 0x28c else 0x254 := by by_cases h : j + 1 = lenW <;> simp [h]
      rw [hPcIf] at k17
      refine ⟨_, ⟨r15, stJ2, rfl,
        by dsimp only [r15]; rw [RegFile.get_set_of_ne _ (by decide),
             RegFile.get_set_same _ (by decide)],
        RegFile.get_set_same _ (by decide) _,
        fun r h10r h11r h12r h13r h14r h15r => by
          dsimp only [r15, r14]
          rw [RegFile.get_set_of_ne _ h11r.symm, RegFile.get_set_of_ne _ h10r.symm,
            hr13P r h12r h13r h14r h15r, hPres r h10r h11r h12r h13r h14r h15r],
        fun i => ?_⟩, ?_⟩
      · dsimp only [stJ2, stJ1]
        by_cases hi1 : i = i1
        · subst hi1
          rw [c2StackSet_same, dite_eq_right (by dsimp only [i1]; omega),
            dite_eq_left (by dsimp only [i1]; omega)]
          have hsub : (⟨i1.val - lenW, by dsimp only [i1]; omega⟩ : Fin 392) = i0 :=
            Fin.ext (by dsimp only [i1, i0]; omega)
          rw [hsub]
        · rw [c2StackSet_ne _ hi1]
          by_cases hi0 : i = i0
          · subst hi0
            rw [c2StackSet_same, dite_eq_left (by dsimp only [i0]; omega)]
            have hadd : (⟨i0.val + lenW, by dsimp only [i0]; omega⟩ : Fin 392) = i1 :=
              Fin.ext (by dsimp only [i0, i1]; omega)
            rw [hadd]
          · rw [c2StackSet_ne _ hi0, hStJ i]
            have hne0 : i.val ≠ p0 + j := fun h => hi0 (Fin.ext h)
            have hne1 : i.val ≠ p0 + lenW + j := fun h => hi1 (Fin.ext h)
            by_cases h1 : p0 ≤ i.val ∧ i.val < p0 + j ∧ i.val + lenW < 392
            · rw [dite_eq_left h1]
              symm; rw [dite_eq_left (by omega)]
            · rw [dite_eq_right h1]
              conv => rhs; rw [dite_eq_right (by dsimp only [p0] at h1 hne0 ⊢; omega)]
              by_cases h2 : p0 + lenW ≤ i.val ∧ i.val < p0 + lenW + j
              · rw [dite_eq_left h2]
                symm; rw [dite_eq_left (by omega)]
              · rw [dite_eq_right h2]
                symm; rw [dite_eq_right (by omega)]
      · have hAll := ((((((((((((((((k0.trans k1).trans k2).trans k3).trans k4).trans k5).trans
          k6).trans k7).trans k8).trans k9).trans k10).trans k11).trans k12).trans k13).trans
          k14).trans k15).trans k16).trans k17
        have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 :=
          fun h e => e ▸ h
        exact hCast hAll (by
          simp only [c2InttJIterLeak, i0, i1, p0, List.cons_append, List.nil_append])
  rcases hInvF with ⟨rfF, stF, rfl, _, h11F, hPresF, hStF⟩
  simp only [↓reduceIte] at hLoop
  have hstEq : stF = swarInttBlockUpdate lenW blk bias zu st := by
    funext i; rw [hStF i]; unfold swarInttBlockUpdate
    by_cases h1 : p0 ≤ i.val ∧ i.val < p0 + lenW ∧ i.val + lenW < 392
    · rw [dite_eq_left h1, dite_eq_left h1]
    · rw [dite_eq_right h1, dite_eq_right h1]
      by_cases h2 : p0 + lenW ≤ i.val ∧ i.val < p0 + lenW + lenW
      · rw [dite_eq_left h2, dite_eq_left (by dsimp only [p0] at h2 ⊢; omega)]
      · rw [dite_eq_right h2, dite_eq_right (by dsimp only [p0] at h2 ⊢; omega)]
  subst hstEq
  refine ⟨rfF, hLoop, by
    simpa [p0, show lenW + lenW = 2 * lenW by omega, Nat.add_assoc] using h11F, hPresF⟩

/-! ## 5. Algebraic Soundness of GS Layers `L = 0..5` + `mid8` -/

theorem swarInttBlockUpdate_out (lenW blk : Nat) (bias zu : BitVec 32)
    (st : Fin 392 → BitVec 32) {i : Fin 392}
    (hout : ¬ (136 + blk * (2 * lenW) ≤ i.val ∧ i.val < 136 + blk * (2 * lenW) + 2 * lenW)) :
    swarInttBlockUpdate lenW blk bias zu st i = st i := by
  unfold swarInttBlockUpdate
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem swarInttLayerUpdate_out (L : Nat) (hL : L < 6) (st : Fin 392 → BitVec 32)
    (i : Fin 392) (hout : ¬ (136 ≤ i.val ∧ i.val < 264)) :
    swarInttLayerUpdate L st i = st i := by
  obtain ⟨hSL1, _, _, _, _, _, _, _, _, _, _, _⟩ := intt_layer_arith L hL
  let lenW := 2 ^ L
  let step := 64 / lenW
  let bias := BitVec.ofNat 32 (packSwar16 (inttBiasMult L * mlkemQ) (inttBiasMult L * mlkemQ))
  have hAux : ∀ m ≤ step,
      ((List.range m).foldl (fun acc blk =>
        swarInttBlockUpdate lenW blk bias
          (BitVec.ofNat 32 ((core2ZetaU16 (2 * step - 1 - blk) * mlkemQInv32) % 2 ^ 32)) acc)
        st) i = st i := by
    intro m hm; induction m with
    | zero => rfl
    | succ r ihr =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hrb : (r + 1) * (2 * lenW) ≤ 128 := by
        calc (r + 1) * (2 * lenW) ≤ step * (2 * lenW) := Nat.mul_le_mul_right _ hm
          _ = 128 := hSL1
      rw [Nat.add_mul, Nat.one_mul] at hrb
      rw [swarInttBlockUpdate_out _ _ _ _ _ (by omega)]
      exact ihr (by omega)
  dsimp only [swarInttLayerUpdate]
  split
  · unfold swarInttMid8Stack; rw [ite_eq_right (by omega)]; exact hAux step (Nat.le_refl _)
  · exact hAux step (Nat.le_refl _)

private theorem inttWordBound_step (L i : Nat) (hL : L < 6) (hi : i < 128) :
    let lenW := 2 ^ L
    let aB := inttWordBound L i
    let bB := inttWordBound L (i + lenW)
    (i % (2 * lenW) < lenW →
      aB ≤ inttBiasMult L * 3328 ∧ bB ≤ inttBiasMult L * 3328 ∧
      aB + bB ≤ (if L = 3 ∧ i % 16 < 2 then 16 * 3328 else inttWordBound (L + 1) i) ∧
      bB + inttBiasMult L * 3329 < 65536) ∧
    (lenW ≤ i % (2 * lenW) →
      3328 ≤ inttWordBound (L + 1) i) := by
  have hAll : ∀ (L : Fin 6) (i : Fin 128),
      let lenW := 2 ^ L.val
      let aB := inttWordBound L.val i.val
      let bB := inttWordBound L.val (i.val + lenW)
      (i.val % (2 * lenW) < lenW →
        aB ≤ inttBiasMult L.val * 3328 ∧ bB ≤ inttBiasMult L.val * 3328 ∧
        aB + bB ≤ (if L.val = 3 ∧ i.val % 16 <
          2 then 16 * 3328 else inttWordBound (L.val + 1) i.val) ∧
        bB + inttBiasMult L.val * 3329 < 65536) ∧
      (lenW ≤ i.val % (2 * lenW) →
        3328 ≤ inttWordBound (L.val + 1) i.val) := by
    decide
  exact hAll ⟨L, hL⟩ ⟨i, hi⟩

theorem swarInttLayerUpdate_sound (L : Nat) (hL : L < 6) (st : Fin 392 → BitVec 32)
    (hBnd : ∀ (i : Nat) (hi : i < 128),
      swarLo16 (st ⟨136 + i, by omega⟩).toNat ≤ inttWordBound L i ∧
      swarHi16 (st ⟨136 + i, by omega⟩).toNat ≤ inttWordBound L i) :
    let st' := swarInttLayerUpdate L st
    (∀ (i : Nat) (hi : i < 128),
      swarLo16 (st' ⟨136 + i, by omega⟩).toNat ≤ inttWordBound (L + 1) i ∧
      swarHi16 (st' ⟨136 + i, by omega⟩).toNat ≤ inttWordBound (L + 1) i) ∧
    PolyModEq (c2Poly st' false) (invNttLayer (c2Poly st false) (64 / 2 ^ L) (2 ^ (L + 1))) := by
  obtain ⟨hSL1, hSL2, _, h2sLt, _, _, _, _, _, _, _, _⟩ := intt_layer_arith L hL
  let lenW := 2 ^ L
  let step := 64 / lenW
  let bm := inttBiasMult L
  have hbm : bm ≤ 8 :=
    (show ∀ k : Fin 6, inttBiasMult k.val ≤ 8 by decide) ⟨L, hL⟩
  have hlenLe : lenW ≤ 32 :=
    (show ∀ k : Fin 6, 2 ^ k.val ≤ 32 by decide) ⟨L, hL⟩
  let bias := BitVec.ofNat 32 (packSwar16 (bm * mlkemQ) (bm * mlkemQ))
  let stRaw := (List.range step).foldl (fun acc blk =>
    swarInttBlockUpdate lenW blk bias
      (BitVec.ofNat 32 ((core2ZetaU16 (2 * step - 1 - blk) * mlkemQInv32) % 2 ^ 32)) acc) st
  have hBiasLo : swarLo16 bias.toNat = bm * mlkemQ := by
    have hq : mlkemQ = 3329 := rfl
    have hlt : packSwar16 (bm * mlkemQ) (bm * mlkemQ) < 2 ^ 32 := by
      unfold packSwar16; rw [hq]; omega
    dsimp only [bias]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact (swar16_unpack_pack _ _ (by rw [hq]; omega)).1
  have hBiasHi : swarHi16 bias.toNat = bm * mlkemQ := by
    have hq : mlkemQ = 3329 := rfl
    have hlt : packSwar16 (bm * mlkemQ) (bm * mlkemQ) < 2 ^ 32 := by
      unfold packSwar16; rw [hq]; omega
    dsimp only [bias]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact (swar16_unpack_pack _ _ (by rw [hq]; omega)).2
  have hFoldAt : ∀ (m : Nat) (hm : m ≤ step) (i : Nat) (hi : i < 128),
      ((List.range m).foldl (fun acc blk =>
        swarInttBlockUpdate lenW blk bias
          (BitVec.ofNat 32 ((core2ZetaU16 (2 * step - 1 - blk) * mlkemQInv32) % 2 ^ 32)) acc)
        st) ⟨136 + i, by omega⟩ =
      if i / (2 * lenW) < m then
        let blk := i / (2 * lenW)
        let zu := BitVec.ofNat 32 ((core2ZetaU16 (2 * step - 1 - blk) * mlkemQInv32) % 2 ^ 32)
        if i % (2 * lenW) < lenW then
          st ⟨136 + i, by omega⟩ + st ⟨136 + i + lenW, by omega⟩
        else
          swarPlantardWord (st ⟨136 + i, by omega⟩ + bias - st ⟨136 + i - lenW, by omega⟩) zu
      else st ⟨136 + i, by omega⟩ := by
    intro m hm; induction m with
    | zero => intro i hi; simp
    | succ r ihr =>
      intro i hi
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hdiv : ∀ k, k / (2 * lenW) = r ↔ r * (2 * lenW) ≤ k ∧ k < r * (2 * lenW) + 2 * lenW := by
        intro k
        constructor
        · intro h
          have hdm := Nat.div_add_mod k (2 * lenW)
          have hml := Nat.mod_lt k (show 0 < 2 * lenW by omega)
          rw [h, Nat.mul_comm] at hdm
          exact ⟨by omega, by omega⟩
        · intro ⟨h1, h2⟩
          have h1' : (2 * lenW) * r ≤ k := by rw [Nat.mul_comm]; exact h1
          have h2' : k < (2 * lenW) * (r + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]; exact h2
          have := Nat.div_le_div_right (c := 2 * lenW) h1'
          rw [Nat.mul_div_right _ (by omega)] at this
          have hlt := Nat.div_lt_of_lt_mul h2'
          omega
      have hrb128 : (r + 1) * (2 * lenW) ≤ 128 := by
        calc (r + 1) * (2 * lenW) ≤ step * (2 * lenW) := Nat.mul_le_mul_right _ hm
          _ = 128 := hSL1
      rw [Nat.add_mul, Nat.one_mul] at hrb128
      by_cases hEqR : i / (2 * lenW) = r
      · have ⟨hr1, hr2⟩ := (hdiv i).mp hEqR
        have hModEq : i % (2 * lenW) = i - r * (2 * lenW) := by
          have := Nat.div_add_mod i (2 * lenW); rw [hEqR, Nat.mul_comm] at this; omega
        rw [ite_eq_left (by omega)]
        conv => lhs; rw [swarInttBlockUpdate]
        by_cases hltW : i % (2 * lenW) < lenW
        · rw [dite_eq_left (by dsimp only; omega), ite_eq_left hltW]
          have hPartner : (i + lenW) / (2 * lenW) = r := (hdiv (i + lenW)).mpr (by omega)
          have hP0 := ihr (by omega) i hi
          have hP1 := ihr (by omega) (i + lenW) (by omega)
          rw [ite_eq_right (by omega)] at hP0
          rw [ite_eq_right (by omega)] at hP1
          have hfin1 : (⟨(⟨136 + i, by omega⟩ : Fin 392).val + lenW,
                                         by dsimp only; omega⟩ : Fin 392) =
              ⟨136 + (i + lenW), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hP0, hfin1, hP1]
        · rw [dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega),
            ite_eq_right hltW]
          have hPartner : (i - lenW) / (2 * lenW) = r := (hdiv (i - lenW)).mpr (by omega)
          have hP0 := ihr (by omega) i hi
          have hP1 := ihr (by omega) (i - lenW) (by omega)
          rw [ite_eq_right (by omega)] at hP0
          rw [ite_eq_right (by omega)] at hP1
          have hfin1 : (⟨(⟨136 + i, by omega⟩ : Fin 392).val - lenW,
                                         by dsimp only; omega⟩ : Fin 392) =
              ⟨136 + (i - lenW), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hP0, hfin1, hP1, hEqR]
      · have hnot : ¬ (136 + r * (2 * lenW) ≤ 136 + i ∧
          136 + i < 136 + r * (2 * lenW) + 2 * lenW) := by
          intro h; exact hEqR ((hdiv i).mpr (by omega))
        rw [swarInttBlockUpdate_out _ _ _ _ _ (by dsimp only; exact hnot), ihr (by omega) i hi]
        by_cases hlt : i / (2 * lenW) < r
        · simp only [hlt, show i / (2 * lenW) < r + 1 by omega, ↓reduceIte]
        · simp only [hlt, show ¬ (i / (2 * lenW) < r + 1) by omega, ↓reduceIte]
  have hRawAt : ∀ (i : Nat) (hi : i < 128),
      stRaw ⟨136 + i, by omega⟩ =
      let blk := i / (2 * lenW)
      let zu := BitVec.ofNat 32 ((core2ZetaU16 (2 * step - 1 - blk) * mlkemQInv32) % 2 ^ 32)
      if i % (2 * lenW) < lenW then
        st ⟨136 + i, by omega⟩ + st ⟨136 + i + lenW, by omega⟩
      else
        swarPlantardWord (st ⟨136 + i, by omega⟩ + bias - st ⟨136 + i - lenW, by omega⟩) zu := by
    intro i hi
    have h := hFoldAt step (Nat.le_refl _) i hi
    have hdivLt : i / (2 * lenW) < step := by
      have : i < step * (2 * lenW) := by rw [hSL1]; exact hi
      rw [Nat.mul_comm] at this; exact Nat.div_lt_of_lt_mul this
    rw [ite_eq_left hdivLt] at h; exact h
  have hRawLanes : ∀ (i : Nat) (hi : i < 128),
      let w := stRaw ⟨136 + i, by omega⟩
      let blk := i / (2 * lenW)
      (i % (2 * lenW) < lenW →
        let wa := st ⟨136 + i, by omega⟩
        let wb := st ⟨136 + (i + lenW), by omega⟩
        swarLo16 w.toNat = swarLo16 wa.toNat + swarLo16 wb.toNat ∧
        swarHi16 w.toNat = swarHi16 wa.toNat + swarHi16 wb.toNat ∧
        swarLo16 w.toNat ≤ (if L = 3 ∧ i % 16 < 2 then 16 * 3328 else inttWordBound (L + 1) i) ∧
        swarHi16 w.toNat ≤ (if L = 3 ∧ i % 16 < 2 then 16 * 3328 else inttWordBound (L + 1) i)) ∧
      (lenW ≤ i % (2 * lenW) →
        let wa := st ⟨136 + (i - lenW), by omega⟩
        let wb := st ⟨136 + i, by omega⟩
        swarLo16 w.toNat = (invNttRoot (step + blk) *
          ((swarLo16 wa.toNat + mlkemQ - swarLo16 wb.toNat % mlkemQ) % mlkemQ)) % mlkemQ ∧
        swarHi16 w.toNat = (invNttRoot (step + blk) *
          ((swarHi16 wa.toNat + mlkemQ - swarHi16 wb.toNat % mlkemQ) % mlkemQ)) % mlkemQ ∧
        swarLo16 w.toNat < mlkemQ ∧ swarHi16 w.toNat < mlkemQ) := by
    intro i hi
    have hRaw := hRawAt i hi
    have hBS := inttWordBound_step L i hL hi
    constructor
    · intro hlt
      have ⟨haB, hbB, hsumB, _⟩ := hBS.1 hlt
      have hhi : i + lenW < 128 := by
        have h1 := Nat.div_add_mod i (2 * lenW)
        have h2 : i / (2 * lenW) < step := by
          have : i < (2 * lenW) * step := by rw [Nat.mul_comm, hSL1]; exact hi
          exact Nat.div_lt_of_lt_mul this
        have h3 : (i / (2 * lenW) + 1) * (2 * lenW) ≤ 128 := by
          calc (i / (2 * lenW) + 1) * (2 * lenW) ≤ step * (2 * lenW) := Nat.mul_le_mul_right _ h2
            _ = 128 := hSL1
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (i / (2 * lenW))] at h3; omega
      have hba := hBnd i hi
      have hbb := hBnd (i + lenW) hhi
      have hadd := swar_bv32_add_lanes (st ⟨136 + i, by omega⟩) (st ⟨136 + (i + lenW), by omega⟩)
        (by dsimp only [bm, lenW] at hbm hba hbb haB hbB ⊢; omega)
        (by dsimp only [bm, lenW] at hbm hba hbb haB hbB ⊢; omega)
      have hfin : (⟨136 + i + lenW, by omega⟩ : Fin 392) = ⟨136 + (i + lenW), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      dsimp only
      rw [hRaw, ite_eq_left hlt, hfin, hadd.1, hadd.2]
      exact ⟨rfl, rfl, by dsimp only [lenW] at hba hbb hsumB ⊢; omega,
        by dsimp only [lenW] at hba hbb hsumB ⊢; omega⟩
    · intro hge
      have hlo : i - lenW < 128 := by omega
      have hlt0 : (i - lenW) % (2 * lenW) < lenW := by
        have h1 := Nat.div_add_mod i (2 * lenW)
        have hmodLt := Nat.mod_lt i (show 0 < 2 * lenW by omega)
        have hsub : i - lenW = (2 * lenW) * (i / (2 * lenW)) + (i % (2 * lenW) - lenW) := by omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have hiGe : lenW ≤ i := Nat.le_trans hge (Nat.mod_le i (2 * lenW))
      have hBS0 := (inttWordBound_step L (i - lenW) hL hlo).1 hlt0
      have hEqI : i - lenW + 2 ^ L = i := by dsimp only [lenW] at hiGe ⊢; omega
      rw [hEqI] at hBS0
      have ⟨haB, hbB, _, hfitB⟩ := hBS0
      have hba := hBnd (i - lenW) hlo
      have hbb := hBnd i hi
      have hq : mlkemQ = 3329 := rfl
      have hadd := swar_bv32_add_lanes (st ⟨136 + i, by omega⟩) bias
        (by rw [hBiasLo, hq]; dsimp only [bm] at hbm ⊢; omega)
        (by rw [hBiasHi, hq]; dsimp only [bm] at hbm ⊢; omega)
      have hsub := swar_bv32_sub_lanes (st ⟨136 + i, by omega⟩ + bias)
        (st ⟨136 + (i - lenW), by omega⟩)
        (by rw [hadd.1, hBiasLo, hq]; dsimp only [bm] at hbm ⊢; omega)
        (by rw [hadd.2, hBiasHi, hq]; dsimp only [bm] at hbm ⊢; omega)
      let blk := i / (2 * lenW)
      have hblkLt : blk < step := by
        have : i < (2 * lenW) * step := by rw [Nat.mul_comm, hSL1]; exact hi
        exact Nat.div_lt_of_lt_mul this
      have hzkLt : 2 * step - 1 - blk < 128 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) h2sLt
      have hzuEq := core2Zeta_mul_qInv32 ⟨2 * step - 1 - blk, hzkLt⟩
      have hstepPow : step = 2 ^ (5 - L + 1) := by
        dsimp only [step, lenW]
        have hC : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 := by omega
        rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hblk64 : blk < 64 := by
        have : step ≤ 64 := by dsimp only [step, lenW]; omega
        omega
      have hneg : (nttRootQ mlkemQ mlkemZeta (2 * step - 1 - blk) +
          invNttRoot (step + blk)) % mlkemQ = 0 := by
        have h := core2Intt_roots_neg_exact ⟨5 - L, by omega⟩ ⟨blk,
                                                         hblk64⟩ (by rw [← hstepPow]; exact hblkLt)
        rw [← hstepPow] at h; exact h
      have hfin : (⟨136 + i - lenW, by omega⟩ : Fin 392) = ⟨136 + (i - lenW), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      dsimp only
      rw [hRaw, ite_eq_right (by omega), hfin]
      let d := st ⟨136 + i, by omega⟩ + bias - st ⟨136 + (i - lenW), by omega⟩
      let zu := BitVec.ofNat 32 ((core2ZetaU16 (2 * step - 1 - blk) * mlkemQInv32) % 2 ^ 32)
      have hpl := swarPlantardWord_lanes d zu
      have hzuToNat : zu.toNat = makePlantardZu mlkemQ mlkemQInv32
          (nttRootQ mlkemQ mlkemZeta (2 * step - 1 - blk)) := by
        dsimp only [zu]; rw [BitVec.toNat_ofNat, Nat.mod_mod]; exact hzuEq
      rw [hpl.1, hpl.2, hzuToNat, hsub.1, hsub.2, hadd.1, hadd.2, hBiasLo, hBiasHi]
      have hgsLo := gs_butterfly_plantard_eq (swarLo16 (st ⟨136 + (i - lenW), by omega⟩).toNat)
        (swarLo16 (st ⟨136 + i, by omega⟩).toNat) bm
        (nttRootQ mlkemQ mlkemZeta (2 * step - 1 - blk)) (invNttRoot (step + blk))
        hneg (by rw [hq]; dsimp only [bm] at hbm ⊢; omega) (by
            rw [hq]; dsimp only [bm] at hbm ⊢
            omega)
      have hgsHi := gs_butterfly_plantard_eq (swarHi16 (st ⟨136 + (i - lenW), by omega⟩).toNat)
        (swarHi16 (st ⟨136 + i, by omega⟩).toNat) bm
        (nttRootQ mlkemQ mlkemZeta (2 * step - 1 - blk)) (invNttRoot (step + blk))
        hneg (by rw [hq]; dsimp only [bm] at hbm ⊢; omega) (by
            rw [hq]; dsimp only [bm] at hbm ⊢
            omega)
      rw [hgsLo, hgsHi]
      exact ⟨rfl, rfl, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  -- Apply optional `.Lintt_mid8` reduction when `L = 3`
  have hMid8Red : ∀ (i : Nat) (hi : i < 128),
      let w := swarInttLayerUpdate L st ⟨136 + i, by omega⟩
      let w0 := stRaw ⟨136 + i, by omega⟩
      (L = 3 ∧ i % 16 < 2 →
        swarLo16 w.toNat = swarLo16 w0.toNat % mlkemQ ∧
        swarHi16 w.toNat = swarHi16 w0.toNat % mlkemQ) ∧
      (¬ (L = 3 ∧ i % 16 < 2) → w = w0) := by
    intro i hi
    dsimp only [swarInttLayerUpdate]
    by_cases h3L : L = 3
    · rw [ite_eq_left h3L]
      unfold swarInttMid8Stack
      by_cases h16 : i % 16 < 2
      · rw [ite_eq_left (by dsimp only; omega)]
        refine ⟨fun _ => ?_, fun h => absurd ⟨h3L, h16⟩ h⟩
        have hlt16 : i % (2 * lenW) < lenW := by
          dsimp only [lenW]; subst h3L; omega
        have hb := (hRawLanes i hi).1 hlt16
        have hpl := swarPlantardWord_lanes (stRaw ⟨136 + i, by omega⟩) 0x0013afb8#32
        have h1Eq : (0x0013afb8#32 : BitVec 32).toNat = makePlantardZu mlkemQ mlkemQInv32 1 := by
          decide
        change swarLo16 (swarPlantardWord (stRaw ⟨136 + i, by omega⟩) 0x0013afb8#32).toNat = _ ∧
          swarHi16 (swarPlantardWord (stRaw ⟨136 + i, by omega⟩) 0x0013afb8#32).toNat = _
        rw [hpl.1, hpl.2, h1Eq]
        have heLo := (mlkem_plantardU_exact (swarLo16 (stRaw ⟨136 + i, by omega⟩).toNat) 1
          (by simp only [h3L, h16, and_self, ↓reduceIte] at hb; omega)).1
        have heHi := (mlkem_plantardU_exact (swarHi16 (stRaw ⟨136 + i, by omega⟩).toNat) 1
          (by simp only [h3L, h16, and_self, ↓reduceIte] at hb; omega)).1
        rw [heLo, heHi, Nat.mul_one, Nat.mul_one]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right (by dsimp only; omega)]
        exact ⟨fun h => absurd h.2 h16, fun _ => rfl⟩
    · rw [ite_eq_right h3L]
      exact ⟨fun h => absurd h.1 h3L, fun _ => rfl⟩
  refine ⟨fun i hi => ?_, fun idx hidx => ?_⟩
  · have hm := hMid8Red i hi
    have hq : mlkemQ = 3329 := rfl
    by_cases hmid : L = 3 ∧ i % 16 < 2
    · have ⟨hlo, hhi⟩ := hm.1 hmid
      rw [hlo, hhi]
      have hlt1 : swarLo16 (stRaw ⟨136 + i,
        by omega⟩).toNat % mlkemQ < 3329 := Nat.mod_lt _ (by decide)
      have hlt2 : swarHi16 (stRaw ⟨136 + i,
        by omega⟩).toNat % mlkemQ < 3329 := Nat.mod_lt _ (by decide)
      rcases hmid with ⟨rfl, _⟩
      change _ ≤ 4 * 3328 ∧ _ ≤ 4 * 3328; omega
    · rw [hm.2 hmid]
      by_cases hltW : i % (2 * lenW) < lenW
      · have h := (hRawLanes i hi).1 hltW
        simp only [hmid, ↓reduceIte] at h
        exact ⟨h.2.2.1, h.2.2.2⟩
      · have h := (hRawLanes i hi).2 (by omega)
        have hb := (inttWordBound_step L i hL hi).2 (by dsimp only [lenW] at hltW ⊢; omega)
        rw [hq] at h; omega
  · -- Exact `PolyModEq` with `invNttLayer`
    have hw : idx / 2 < 128 := by dsimp only [mlkemN] at hidx; omega
    have hOffEq : 2 ^ (L + 1) = 2 * lenW := by dsimp only [lenW]; rw [Nat.pow_succ]; omega
    rw [hOffEq]
    unfold invNttLayer
    conv => rhs; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
    dsimp only [Option.map_some, Option.getD_some, c2Poly]
    rw [polyOfWords128_getD _ hidx, c2PolyWords_getD _ false hw]
    have hFinOff : ∀ (k : Nat) (hk : k < 128),
        (⟨polyBufWordOff false + k, by simp [polyBufWordOff]; omega⟩ : Fin 392) =
          ⟨136 + k, by omega⟩ := fun k hk => Fin.ext rfl
    rw [hFinOff _ hw]
    have hModMid : swarLo16 (swarInttLayerUpdate L st ⟨136 + idx / 2, by omega⟩).toNat % mlkemQ =
        swarLo16 (stRaw ⟨136 + idx / 2, by omega⟩).toNat % mlkemQ ∧
        swarHi16 (swarInttLayerUpdate L st ⟨136 + idx / 2, by omega⟩).toNat % mlkemQ =
        swarHi16 (stRaw ⟨136 + idx / 2, by omega⟩).toNat % mlkemQ := by
      have hm := hMid8Red (idx / 2) hw
      by_cases hmid : L = 3 ∧ (idx / 2) % 16 < 2
      · have ⟨hlo, hhi⟩ := hm.1 hmid
        rw [hlo, hhi, Nat.mod_mod, Nat.mod_mod]; exact ⟨rfl, rfl⟩
      · rw [hm.2 hmid]; exact ⟨rfl, rfl⟩
    have hBlkEq : idx / (2 * (2 * lenW)) = (idx / 2) / (2 * lenW) :=
      (Nat.div_div_eq_div_mul idx 2 (2 * lenW)).symm
    have hModTwo : idx % (2 * (2 * lenW)) = 2 * ((idx / 2) % (2 * lenW)) + idx % 2 := by
      have h1 := Nat.div_add_mod idx (2 * (2 * lenW))
      have h2 := Nat.div_add_mod (idx / 2) (2 * lenW)
      have h3 := Nat.div_add_mod idx 2
      rw [hBlkEq, Nat.mul_assoc] at h1
      have h4 : 2 * (2 * lenW * (idx / 2 / (2 * lenW))) + 2 * (idx / 2 % (2 * lenW)) =
        2 * (idx / 2) := by
        rw [← Nat.mul_add, h2]
      omega
    have hHalfCond : idx % (2 * (2 * lenW)) < 2 * lenW ↔ (idx / 2) % (2 * lenW) < lenW := by
      rw [hModTwo]; omega
    by_cases hHalf : idx % (2 * (2 * lenW)) < 2 * lenW
    · have hW : (idx / 2) % (2 * lenW) < lenW := hHalfCond.mp hHalf
      have hRL := (hRawLanes (idx / 2) hw).1 hW
      have hidx2 : idx + 2 * lenW < mlkemN := by
        have h1 := Nat.div_add_mod idx (2 * (2 * lenW))
        have h2 : idx / (2 * (2 * lenW)) < step := by
          rw [hBlkEq]; have : idx / 2 < (2 * lenW) * step := by rw [Nat.mul_comm, hSL1]; exact hw
          exact Nat.div_lt_of_lt_mul this
        have h3 : (idx / (2 * (2 * lenW)) + 1) * (2 * lenW) ≤ 128 := by
          calc _ ≤ step * (2 * lenW) := Nat.mul_le_mul_right _ h2
            _ = 128 := hSL1
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (idx / (2 * (2 * lenW)))] at h3
        rw [Nat.mul_assoc] at h1
        dsimp only [mlkemN]; omega
      have hdivAdd : (idx + 2 * lenW) / 2 = idx / 2 + lenW := by omega
      have hmodAdd : (idx + 2 * lenW) % 2 = idx % 2 := by omega
      have hidx2W : (idx + 2 * lenW) / 2 < 128 := by dsimp only [mlkemN] at hidx2; omega
      simp only [hHalf, ↓reduceIte]
      rw [polyOfWords128_getD _ hidx, polyOfWords128_getD _ hidx2,
        c2PolyWords_getD _ false hw, c2PolyWords_getD _ false hidx2W,
        hFinOff _ hw, hFinOff _ hidx2W]
      have hfinP : (⟨136 + (idx + 2 * lenW) / 2, by omega⟩ : Fin 392) =
          ⟨136 + (idx / 2 + lenW), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfinP, hmodAdd]
      by_cases he : idx % 2 = 0
      · simp only [he, ↓reduceIte, hModMid.1, hRL.1, Nat.mod_mod]
      · simp only [he, ↓reduceIte, hModMid.2, hRL.2, Nat.mod_mod]
    · have hW : lenW ≤ (idx / 2) % (2 * lenW) := by
        have := mt hHalfCond.mpr hHalf; omega
      have hRL := (hRawLanes (idx / 2) hw).2 hW
      have hge : 2 * lenW ≤ idx := by
        have := Nat.div_add_mod idx (2 * (2 * lenW)); omega
      have hidx2 : idx - 2 * lenW < mlkemN := by omega
      have hdivSub : (idx - 2 * lenW) / 2 = idx / 2 - lenW := by omega
      have hmodSub : (idx - 2 * lenW) % 2 = idx % 2 := by omega
      simp only [hHalf, ↓reduceIte]
      rw [polyOfWords128_getD _ hidx, polyOfWords128_getD _ hidx2,
        c2PolyWords_getD _ false hw, c2PolyWords_getD _ false (by omega),
        hFinOff _ hw, hFinOff _ (by omega)]
      have hfinP : (⟨136 + (idx - 2 * lenW) / 2, by omega⟩ : Fin 392) =
          ⟨136 + (idx / 2 - lenW), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfinP, hmodSub, hBlkEq]
      by_cases he : idx % 2 = 0
      · simp only [he, ↓reduceIte, hModMid.1, hRL.1, Nat.mod_mod]; rfl
      · simp only [he, ↓reduceIte, hModMid.2, hRL.2, Nat.mod_mod]; rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
