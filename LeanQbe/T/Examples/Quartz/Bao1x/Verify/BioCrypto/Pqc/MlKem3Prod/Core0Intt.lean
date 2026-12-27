/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0InttLoops
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 0 `.L_intt_1c` Scalar L6 & Full INTT Composition (`MlKem3Prod.Core0Intt`)

Completes the `CtProfile.bao1x` verification of `.L_intt_1c` (`0x44c..0x5a8`):

1. **`intt_l6_loop_ct` (`0x56c..0x5a0`)**: 128-halfword scalar L6 loop fused with
   `Z_SCALE1888` and `Z_Z0_SCALE1888` (`inttL6Words`).
2. **`intt_1c_ct_spec` (`0x44c..0x5a8`)**: composes prologue, `intt_pre_loop_ct`,
   all 6 SWAR GS layers (`intt_gs_layer_ct`), `intt_mid8_loop_ct`, `intt_l6_loop_ct`,
   and epilogue, proving `polyA ↦ fwInttWords polyA`, preserving `Core0RegInv`,
   `st[0..11]`, `.rodata`, and frame `R`, with fixed secret-independent trace `intt1cLeak ra`.
3. **`intt_1c_matches_ref`**: connects `.L_intt_1c` directly to `BoringSsl.Ref.MlKem768.invNtt`
   via `Core0InttMath.fwInttWords_of_basemul_scaled`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Halfword Address & Packing Helpers -/

private theorem c0PolyA_half_aligned (j : Nat) (hj : j < 256) :
    isAligned .W16 (c0PolyABase + BitVec.ofNat 32 (2 * j)) = true := by
  apply isAligned_W16_of_mod2
  have h0 : c0PolyABase.toNat = 0xc00 := by decide
  rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * j < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0xc00 + 2 * j < 2 ^ 32)]
  omega

private theorem c0PolyA_half_off256 (j : Nat) :
    c0PolyABase + BitVec.ofNat 32 (2 * j) + 256#32 =
      c0PolyABase + BitVec.ofNat 32 (2 * (j + 128)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

private theorem c0PolyA_half_step (j : Nat) :
    c0PolyABase + BitVec.ofNat 32 (2 * j) + 2#32 =
      c0PolyABase + BitVec.ofNat 32 (2 * (j + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

private theorem bne_polyA_half_eq (j n : Nat) (hj : j ≤ 256) (hn : n ≤ 256) :
    (c0PolyABase + BitVec.ofNat 32 (2 * j) != c0PolyABase + BitVec.ofNat 32 (2 * n)) =
      (j != n) := by
  have h0 : c0PolyABase.toNat = 0xc00 := by decide
  by_cases h : j = n
  · subst h
    simp
  · rw [bne_iff_ne.mpr h, bne_iff_ne.mpr]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_add, h0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 * j < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 0xc00 + 2 * j < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 0xc00 + 2 * n < 2 ^ 32)] at hnat
    omega

private theorem bv32_hi_append_lo (w : BitVec 32) :
    w.extractLsb' 16 16 ++ w.extractLsb' 0 16 = w := by wnf_bv

private theorem bv32_append_extract_lo (hi lo : BitVec 16) :
    (hi ++ lo).extractLsb' 0 16 = lo := by wnf_bv

private theorem bv32_append_extract_hi (hi lo : BitVec 16) :
    (hi ++ lo).extractLsb' 16 16 = hi := by wnf_bv

private theorem bv32_pack_extract_lo (hi lo : BitVec 16) :
    ((hi.zeroExtend 32 <<< 16) ||| lo.zeroExtend 32).extractLsb' 0 16 = lo := by wnf_bv

private theorem bv32_pack_extract_hi (hi lo : BitVec 16) :
    ((hi.zeroExtend 32 <<< 16) ||| lo.zeroExtend 32).extractLsb' 16 16 = hi := by wnf_bv

private theorem extractLsb_0_16_eq_setWidth (w : BitVec 32) :
    w.extractLsb' 0 16 = w.setWidth 16 := by wnf_bv

private theorem extractLsb_16_16_eq_srli_setWidth (w : BitVec 32) :
    w.extractLsb' 16 16 = (w >>> 16).setWidth 16 := by wnf_bv

/-! ## 2. Scalar Halfword L6 Loop `.L_i1_p2` (`0x56c..0x5a0`) -/

private def l6Partial (ws : List (BitVec 32)) (k : Nat) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    let w := ws.getD idx 0#32
    let out := (inttL6Words ws).getD idx 0#32
    let lane := if idx < 64 then 2 * idx else 2 * (idx - 64)
    let lo : BitVec 16 := if lane < k then out.extractLsb' 0 16 else w.extractLsb' 0 16
    let hi : BitVec 16 := if lane + 1 < k then out.extractLsb' 16 16 else w.extractLsb' 16 16
    hi ++ lo

private theorem l6Partial_zero (ws : List (BitVec 32)) (h : ws.length = 128) :
    l6Partial ws 0 = ws := by
  apply List.ext_getElem (by simp [l6Partial, h])
  intro idx hi _
  simp only [l6Partial, List.length_map, List.length_range] at hi
  simp only [l6Partial, List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
    bv32_hi_append_lo]
  exact (getElem_eq_getD_of_lt ws idx 0#32 (by omega)).symm

private theorem l6Partial_128 (ws : List (BitVec 32)) :
    l6Partial ws 128 = inttL6Words ws := by
  apply List.ext_getElem (by simp [l6Partial, inttL6Words])
  intro idx hi _
  simp only [l6Partial, List.length_map, List.length_range] at hi
  have hlt1 : (if idx < 64 then 2 * idx else 2 * (idx - 64)) < 128 := by split <;> omega
  have hlt2 : (if idx < 64 then 2 * idx else 2 * (idx - 64)) + 1 < 128 := by split <;> omega
  simp only [l6Partial, List.getElem_map, List.getElem_range, hlt1, hlt2, ↓reduceIte,
    bv32_hi_append_lo]
  exact (getElem_eq_getD_of_lt (inttL6Words ws) idx 0#32 (by simp [inttL6Words]; exact hi)).symm

private theorem intt_l6_iter_ct (d : MachineData 32) (poly : List (BitVec 32)) (j : Nat)
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hp : poly.length = 128) (hj : j < 128)
    (hx3 : d.regs.get .x3 = c0Q)
    (hx5 : d.regs.get .x5 = c0PolyABase + BitVec.ofNat 32 (2 * 128))
    (hx6 : d.regs.get .x6 = c0Q <<< 4) (hx7 : d.regs.get .x7 = c0ZScale1888)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (2 * j))
    (hx27 : d.regs.get .x27 = c0ZZ0Scale1888)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes poly).At c0PolyABase) ⋆ R) :
    let u := words32GetHalf poly j (by omega)
    let v := words32GetHalf poly (j + 128) (by omega)
    let bf := inttL6Half u v
    let poly' := words32SetHalf (words32SetHalf poly j bf.1) (j + 128) bf.2
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0InttBytes 0x44c#32)
      (fun st' =>
        st'.ms.pc = (if (j + 1 != 128) then Int64.ofNat 0x56c else Int64.ofNat 0x5a0) ∧
        (st'.ms.data.dmem =⋆ Eq ((words32ToBytes poly').At c0PolyABase) ⋆ R) ∧
        (∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 →
          st'.ms.data.regs.get r = d.regs.get r) ∧
        st'.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (2 * (j + 1)) ∧
        st'.leak = k₀ ++ inttL6IterLeak j)
      ⟨⟨d, Int64.ofNat 0x56c⟩, k₀⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx3 hx5 hx6 hx7 hx10 hx27 hmem
  let u := words32GetHalf poly j (by omega)
  let v := words32GetHalf poly (j + 128) (by omega)
  let bf := inttL6Half u v
  let p1 := words32SetHalf poly j bf.1
  have hp1 : p1.length = 128 := by simp [p1, words32SetHalf, hp]
  bct_step ⟨.LHU .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10, words32_load16_sep (ws := poly) (base := c0PolyABase) (j := j)
    (by omega) (by omega) rfl (c0PolyA_half_aligned j (by omega)) hmem]
  bct_step ⟨.LHU .x13 ⟨.x10, .int64 256⟩⟩
  rw [hx10, show BitVec.setWidth 32 (Int64.toBitVec 256) = 256#32 by decide,
    words32_load16_sep (ws := poly) (base := c0PolyABase) (j := j + 128)
      (by omega) (by omega) (c0PolyA_half_off256 j)
      (by rw [c0PolyA_half_off256 j]; exact c0PolyA_half_aligned (j + 128) (by omega)) hmem]
  bct_step ⟨.ADD .x8 .x12 .x13⟩
  bct_step ⟨.ADD .x9 .x13 .x6⟩
  rw [hx6]
  bct_step ⟨.SUB .x9 .x9 .x12⟩
  bct_step ⟨.MUL .x8 .x8 .x7⟩
  rw [hx7]
  bct_step ⟨.MULHU .x8 .x8 .x3⟩
  rw [hx3]
  bct_step ⟨.MUL .x9 .x9 .x27⟩
  rw [hx27]
  bct_step ⟨.MULHU .x9 .x9 .x3⟩
  rw [hx3]
  bct_step ⟨.SH .x8 ⟨.x10, .int64 0⟩⟩
  rw [hx10]
  refine words32_store16_sep_cont (ws := poly) (base := c0PolyABase) (j := j)
    (by omega) (by omega) rfl (c0PolyA_half_aligned j (by omega)) hmem fun dm1 hdm1 => ?_
  change dm1 =⋆ Eq ((words32ToBytes p1).At c0PolyABase) ⋆ R at hdm1
  bct_step ⟨.SH .x9 ⟨.x10, .int64 256⟩⟩
  rw [hx10, show BitVec.setWidth 32 (Int64.toBitVec 256) = 256#32 by decide]
  refine words32_store16_sep_cont (ws := p1) (base := c0PolyABase) (j := j + 128)
    (by omega) (by omega) (c0PolyA_half_off256 j)
    (by rw [c0PolyA_half_off256 j]; exact c0PolyA_half_aligned (j + 128) (by omega)) hdm1
    fun dm2 hdm2 => ?_
  bct_step ⟨.ADDI .x10 .x10 (.int64 2)⟩
  rw [hx10, c0PolyA_half_step j]
  bct_step ⟨.BNE .x10 .x5 (.int64 (-48))⟩
  rw [hx5, bne_polyA_half_eq (j + 1) 128 (by omega) (by decide)]
  by_cases hmore : (j + 1 != 128) = true
  · simp only [hmore, ↓reduceIte]
    bct_jmp 0x59c 0x5a0 (-48) 0x56c
    refine .done _ ⟨rfl, hdm2, fun r h8 h9 h10 h12 h13 => by
      dsimp only
      repeat first
        | rw [RegFile.get_set_of_ne _ (Ne.symm h8)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h9)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h10)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h12)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h13)],
      by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true], ?_⟩
    simp only [inttL6IterLeak, hmore, List.append_assoc, List.cons_append, List.nil_append]
  · have hf : (j + 1 != 128) = false := Bool.eq_false_iff.mpr hmore
    simp only [hf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    refine .done _ ⟨rfl, hdm2, fun r h8 h9 h10 h12 h13 => by
      dsimp only
      repeat first
        | rw [RegFile.get_set_of_ne _ (Ne.symm h8)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h9)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h10)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h12)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h13)],
      by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true], ?_⟩
    simp only [inttL6IterLeak, hf, List.append_assoc, List.cons_append, List.nil_append]

private theorem l6Partial_step (ws : List (BitVec 32)) (j : Nat) (hj : j < 128) :
    let cur := l6Partial ws j
    have hc : cur.length = 128 := by simp [cur, l6Partial]
    let u := words32GetHalf cur j (by omega)
    let v := words32GetHalf cur (j + 128) (by omega)
    let bf := inttL6Half u v
    words32SetHalf (words32SetHalf cur j bf.1) (j + 128) bf.2 = l6Partial ws (j + 1) := by
  intro cur hc u v bf
  have huEq : u = if j % 2 = 0 then (ws.getD (j / 2) 0#32).extractLsb' 0 16
      else (ws.getD (j / 2) 0#32).extractLsb' 16 16 := by
    unfold u words32GetHalf cur l6Partial
    simp only [List.getElem_map, List.getElem_range, show j / 2 < 64 by omega, ↓reduceIte]
    by_cases hev : j % 2 = 0
    · simp only [hev, ↓reduceIte, bv32_append_extract_lo, show ¬(2 * (j / 2) < j) by omega]
    · simp only [hev, ↓reduceIte, bv32_append_extract_hi, show ¬(2 * (j / 2) + 1 < j) by omega]
  have hvEq : v = if j % 2 = 0 then (ws.getD (j / 2 + 64) 0#32).extractLsb' 0 16
      else (ws.getD (j / 2 + 64) 0#32).extractLsb' 16 16 := by
    unfold v words32GetHalf cur l6Partial
    simp only [List.getElem_map, List.getElem_range, show (j + 128) / 2 = j / 2 + 64 by omega,
      show ¬(j / 2 + 64 < 64) by omega, show j / 2 + 64 - 64 = j / 2 by omega,
      show (j + 128) % 2 = j % 2 by omega, ↓reduceIte]
    by_cases hev : j % 2 = 0
    · simp only [hev, ↓reduceIte, bv32_append_extract_lo, show ¬(2 * (j / 2) < j) by omega]
    · simp only [hev, ↓reduceIte, bv32_append_extract_hi, show ¬(2 * (j / 2) + 1 < j) by omega]
  apply List.ext_getElem (by simp [words32SetHalf, cur, l6Partial])
  intro idx hi _
  simp only [words32SetHalf, List.length_set, hc] at hi
  unfold words32SetHalf
  dsimp only
  simp only [show (j + 128) / 2 = j / 2 + 64 by omega, show (j + 128) % 2 = j % 2 by omega]
  by_cases hhi : idx = j / 2 + 64
  · subst hhi
    rw [List.getElem_set_self (by simp [hc]; omega),
      ← getElem_eq_getD_of_lt _ (j / 2 + 64) 0#32 (by simp [hc]; omega),
      List.getElem_set_ne (by omega : j / 2 ≠ j / 2 + 64)]
    have hlo_out : ((inttL6Words ws).getD (j / 2 + 64) 0#32).extractLsb' 0 16 =
        (inttL6Half ((ws.getD (j / 2) 0#32).setWidth 16)
          ((ws.getD (j / 2 + 64) 0#32).setWidth 16)).2 := by
      rw [← getElem_eq_getD_of_lt (inttL6Words ws) (j / 2 + 64) 0#32
        (by simp [inttL6Words]; omega)]
      simp only [inttL6Words, List.getElem_map, List.getElem_range,
        show ¬(j / 2 + 64 < 64) by omega, show j / 2 + 64 - 64 = j / 2 by omega, ↓reduceIte]
      exact bv32_pack_extract_lo _ _
    have hhi_out : ((inttL6Words ws).getD (j / 2 + 64) 0#32).extractLsb' 16 16 =
        (inttL6Half (((ws.getD (j / 2) 0#32) >>> 16).setWidth 16)
          (((ws.getD (j / 2 + 64) 0#32) >>> 16).setWidth 16)).2 := by
      rw [← getElem_eq_getD_of_lt (inttL6Words ws) (j / 2 + 64) 0#32
        (by simp [inttL6Words]; omega)]
      simp only [inttL6Words, List.getElem_map, List.getElem_range,
        show ¬(j / 2 + 64 < 64) by omega, show j / 2 + 64 - 64 = j / 2 by omega, ↓reduceIte]
      exact bv32_pack_extract_hi _ _
    by_cases hev : j % 2 = 0
    · simp only [cur, l6Partial, List.getElem_map, List.getElem_range, hev, ↓reduceIte,
        show ¬(j / 2 + 64 < 64) by omega, show j / 2 + 64 - 64 = j / 2 by omega,
        show 2 * (j / 2) < j + 1 by omega, show ¬(2 * (j / 2) + 1 < j) by omega,
        show ¬(2 * (j / 2) + 1 < j + 1) by omega, bv32_append_extract_hi, hlo_out]
      apply congrArg ((ws.getD (j / 2 + 64) 0#32).extractLsb' 16 16 ++ ·)
      simp only [bf, huEq, hvEq, hev, ↓reduceIte, extractLsb_0_16_eq_setWidth]
    · simp only [cur, l6Partial, List.getElem_map, List.getElem_range, hev, ↓reduceIte,
        show ¬(j / 2 + 64 < 64) by omega, show j / 2 + 64 - 64 = j / 2 by omega,
        show 2 * (j / 2) < j by omega, show 2 * (j / 2) < j + 1 by omega,
        show 2 * (j / 2) + 1 < j + 1 by omega, bv32_append_extract_lo, hhi_out]
      apply congrArg (· ++ ((inttL6Words ws).getD (j / 2 + 64) 0#32).extractLsb' 0 16)
      simp only [bf, huEq, hvEq, hev, ↓reduceIte, extractLsb_16_16_eq_srli_setWidth]
  · rw [List.getElem_set_ne (Ne.symm hhi)]
    by_cases hlo : idx = j / 2
    · subst hlo
      rw [List.getElem_set_self (by simp [hc]; omega),
        ← getElem_eq_getD_of_lt cur (j / 2) 0#32 (by simp [hc]; omega)]
      have hlo_out : ((inttL6Words ws).getD (j / 2) 0#32).extractLsb' 0 16 =
          (inttL6Half ((ws.getD (j / 2) 0#32).setWidth 16)
            ((ws.getD (j / 2 + 64) 0#32).setWidth 16)).1 := by
        rw [← getElem_eq_getD_of_lt (inttL6Words ws) (j / 2) 0#32 (by simp [inttL6Words]; omega)]
        simp only [inttL6Words, List.getElem_map, List.getElem_range,
          show j / 2 < 64 by omega, ↓reduceIte]
        exact bv32_pack_extract_lo _ _
      have hhi_out : ((inttL6Words ws).getD (j / 2) 0#32).extractLsb' 16 16 =
          (inttL6Half (((ws.getD (j / 2) 0#32) >>> 16).setWidth 16)
            (((ws.getD (j / 2 + 64) 0#32) >>> 16).setWidth 16)).1 := by
        rw [← getElem_eq_getD_of_lt (inttL6Words ws) (j / 2) 0#32 (by simp [inttL6Words]; omega)]
        simp only [inttL6Words, List.getElem_map, List.getElem_range,
          show j / 2 < 64 by omega, ↓reduceIte]
        exact bv32_pack_extract_hi _ _
      by_cases hev : j % 2 = 0
      · simp only [cur, l6Partial, List.getElem_map, List.getElem_range, hev, ↓reduceIte,
          show j / 2 < 64 by omega, show 2 * (j / 2) < j + 1 by omega,
          show ¬(2 * (j / 2) + 1 < j) by omega, show ¬(2 * (j / 2) + 1 < j + 1) by omega,
          bv32_append_extract_hi, hlo_out]
        apply congrArg ((ws.getD (j / 2) 0#32).extractLsb' 16 16 ++ ·)
        simp only [bf, huEq, hvEq, hev, ↓reduceIte, extractLsb_0_16_eq_setWidth]
      · simp only [cur, l6Partial, List.getElem_map, List.getElem_range, hev, ↓reduceIte,
          show j / 2 < 64 by omega, show 2 * (j / 2) < j by omega,
          show 2 * (j / 2) < j + 1 by omega, show 2 * (j / 2) + 1 < j + 1 by omega,
          bv32_append_extract_lo, hhi_out]
        apply congrArg (· ++ ((inttL6Words ws).getD (j / 2) 0#32).extractLsb' 0 16)
        simp only [bf, huEq, hvEq, hev, ↓reduceIte, extractLsb_16_16_eq_srli_setWidth]
    · rw [List.getElem_set_ne (Ne.symm hlo)]
      simp only [cur, l6Partial, List.getElem_map, List.getElem_range]
      have h1 : ((if idx < 64 then 2 * idx else 2 * (idx - 64)) < j) ↔
          ((if idx < 64 then 2 * idx else 2 * (idx - 64)) < j + 1) := by split <;> omega
      have h2 : ((if idx < 64 then 2 * idx else 2 * (idx - 64)) + 1 < j) ↔
          ((if idx < 64 then 2 * idx else 2 * (idx - 64)) + 1 < j + 1) := by split <;> omega
      simp [h1, h2]

private theorem intt_l6_loop_ct (d : MachineData 32) (ws : List (BitVec 32))
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hws : ws.length = 128)
    (hx3 : d.regs.get .x3 = c0Q) (hx5 : d.regs.get .x5 = c0PolyABase + 256#32)
    (hx6 : d.regs.get .x6 = c0Q <<< 4) (hx7 : d.regs.get .x7 = c0ZScale1888)
    (hx10 : d.regs.get .x10 = c0PolyABase) (hx27 : d.regs.get .x27 = c0ZZ0Scale1888)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0InttBytes 0x44c#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x5a0 ∧
        (st'.ms.data.dmem =⋆ Eq ((words32ToBytes (inttL6Words ws)).At c0PolyABase) ⋆ R) ∧
        (∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 →
          st'.ms.data.regs.get r = d.regs.get r) ∧
        st'.leak = k₀ ++ ((List.range 128).map inttL6IterLeak).flatten)
      ⟨⟨d, Int64.ofNat 0x56c⟩, k₀⟩ := by
  let onLoop (rem : Nat) (stS : MachineStateCT 32) : Prop :=
    rem ≤ 128 ∧ 0 < rem ∧ stS.ms.pc = Int64.ofNat 0x56c ∧
    (∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 →
      stS.ms.data.regs.get r = d.regs.get r) ∧
    stS.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (2 * (128 - rem)) ∧
    (stS.ms.data.dmem =⋆ Eq ((words32ToBytes (l6Partial ws (128 - rem))).At c0PolyABase) ⋆ R) ∧
    stS.leak = k₀ ++ ((List.range (128 - rem)).map inttL6IterLeak).flatten
  let onExit (_ : Nat) (stS : MachineStateCT 32) : Prop :=
    stS.ms.pc = Int64.ofNat 0x5a0 ∧
    (stS.ms.data.dmem =⋆ Eq ((words32ToBytes (inttL6Words ws)).At c0PolyABase) ⋆ R) ∧
    (∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 →
      stS.ms.data.regs.get r = d.regs.get r) ∧
    stS.leak = k₀ ++ ((List.range 128).map inttL6IterLeak).flatten
  refine tailrec_loop onLoop onExit (· < ·) Nat.lt_wfRel.wf 128 ?_ ?_ fun _ h => h
  · refine ⟨Nat.le_refl _, by decide, rfl, fun _ _ _ _ _ _ => rfl, by simpa using hx10,
      by simpa [l6Partial_zero ws hws] using hmem, by simp⟩
  · intro rem ⟨⟨ds, pc⟩, tr⟩ ⟨hremLe, hremPos, hpc, hreg, hs10, hdm, htr⟩
    subst hpc
    dsimp only at hreg hs10 hdm htr
    let j := 128 - rem
    have hj : j < 128 := by omega
    have hcurLen : (l6Partial ws j).length = 128 := by simp [l6Partial]
    refine eventually_weaken _ _ _ _ ?_
      (intt_l6_iter_ct ds (l6Partial ws j) j R tr hcurLen hj
        (by rw [hreg .x3 (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
        (by rw [hreg .x5 (by decide) (by decide) (by decide) (by decide) (by decide), hx5])
        (by rw [hreg .x6 (by decide) (by decide) (by decide) (by decide) (by decide), hx6])
        (by rw [hreg .x7 (by decide) (by decide) (by decide) (by decide) (by decide), hx7])
        hs10
        (by rw [hreg .x27 (by decide) (by decide) (by decide) (by decide) (by decide), hx27])
        hdm)
    rintro st' ⟨hpc', hdm', hreg', hx10', htr'⟩
    have hstep := l6Partial_step ws j hj
    dsimp only at hstep
    rw [hstep] at hdm'
    have hregAll : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 →
        st'.ms.data.regs.get r = d.regs.get r := fun r a1 a2 a3 a4 a5 =>
      (hreg' r a1 a2 a3 a4 a5).trans (hreg r a1 a2 a3 a4 a5)
    have htrApp : st'.leak = k₀ ++ ((List.range (j + 1)).map inttL6IterLeak).flatten := by
      rw [htr', htr, List.range_succ, List.map_append, List.flatten_append]
      simp only [List.map_singleton, List.flatten_singleton, List.append_assoc]
      rfl
    by_cases hmore : (j + 1 != 128) = true
    · have hne : j + 1 ≠ 128 := bne_iff_ne.mp hmore
      have hj1 : 128 - (rem - 1) = j + 1 := by omega
      rw [ite_eq_left hmore] at hpc'
      refine .loop (rem - 1) ⟨by omega, by omega, hpc', hregAll, by rwa [hj1],
        by rwa [hj1], by rwa [hj1]⟩ (by omega) fun _ h => h
    · have hj128 : j + 1 = 128 := by
        have : ¬(j + 1 ≠ 128) := fun h => hmore (bne_iff_ne.mpr h)
        omega
      rw [ite_eq_right hmore] at hpc'
      refine .break ⟨hpc', by rwa [hj128, l6Partial_128] at hdm', hregAll,
        by rwa [hj128] at htrApp⟩

/-! ## 3. Full `.L_intt_1c` (`0x44c..0x5a8`) & Reference Equivalence -/

/-- Helper for the GS layer-tail transition (`0x4f0..0x554`) when `offW ≠ 8` (no mid-reduce). -/
private theorem intt_gs_tail_skip_ct (d : MachineData 32) (offW biasK : Nat) (k₀ : LeakTrace 32)
    (hoff : offW = 1 ∨ offW = 2 ∨ offW = 4 ∨ offW = 16 ∨ offW = 32)
    (hx5 : d.regs.get .x5 = BitVec.ofNat 32 (4 * offW))
    (hx8 : d.regs.get .x8 = swarBiasWord biasK) :
    let cont : Bool := decide (offW ≠ 32)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0InttBytes 0x44c#32)
      (fun st' =>
        st'.ms.pc = (if cont then Int64.ofNat 0x498 else Int64.ofNat 0x554) ∧
        st'.ms.data.dmem = d.dmem ∧
        (∀ r, r ≠ .x5 → r ≠ .x8 → r ≠ .x12 → st'.ms.data.regs.get r = d.regs.get r) ∧
        st'.ms.data.regs.get .x5 = BitVec.ofNat 32 (8 * offW) ∧
        st'.ms.data.regs.get .x8 = (swarBiasWord biasK <<< 1) ∧
        st'.leak = k₀ ++
          [ .fetch 0x4f0#32 4, .fetch 0x4f4#32 4, .fetch 0x4f8#32 4, .branch true
          , .fetch 0x548#32 4, .fetch 0x54c#32 4, .fetch 0x550#32 4, .branch cont ])
      ⟨⟨d, Int64.ofNat 0x4f0⟩, k₀⟩ := by
  bct_step ⟨.SLLI .x8 .x8 1⟩
  rw [hx8]
  bct_step ⟨.ADDI .x12 .x0 (.int64 32)⟩
  bct_step ⟨.BNE .x5 .x12 (.int64 80)⟩
  have hne32 : (BitVec.ofNat 32 (4 * offW) != 32#32) = true := by
    rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hx5, show (0#32 + BitVec.setWidth 32 (Int64.toBitVec 32)) = 32#32 by decide, hne32]
  simp only [↓reduceIte]
  bct_jmp 0x4f8 0x4fc 80 0x548
  bct_step ⟨.SLLI .x5 .x5 1⟩
  have hshl5 : BitVec.ofNat 32 (4 * offW) <<< 1 = BitVec.ofNat 32 (8 * offW) := by
    rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hx5, hshl5]
  bct_step ⟨.ADDI .x12 .x0 (.int64 128)⟩
  bct_step ⟨.BGE .x12 .x5 (.int64 (-184))⟩
  have hbge : (!BitVec.slt (0#32 + BitVec.setWidth 32 (Int64.toBitVec 128))
      (BitVec.ofNat 32 (8 * offW))) = decide (offW ≠ 32) := by
    rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hbge]
  rcases hoff with rfl | rfl | rfl | rfl | rfl
  · simp only [show decide (1 ≠ 32) = true by decide, ↓reduceIte]
    bct_jmp 0x550 0x554 (-184) 0x498
    refine .done _ ⟨rfl, rfl, fun r h5 h8 h12 => by
      dsimp only
      repeat first
        | rw [RegFile.get_set_of_ne _ (Ne.symm h5)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h8)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h12)],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  · simp only [show decide (2 ≠ 32) = true by decide, ↓reduceIte]
    bct_jmp 0x550 0x554 (-184) 0x498
    refine .done _ ⟨rfl, rfl, fun r h5 h8 h12 => by
      dsimp only
      repeat first
        | rw [RegFile.get_set_of_ne _ (Ne.symm h5)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h8)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h12)],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  · simp only [show decide (4 ≠ 32) = true by decide, ↓reduceIte]
    bct_jmp 0x550 0x554 (-184) 0x498
    refine .done _ ⟨rfl, rfl, fun r h5 h8 h12 => by
      dsimp only
      repeat first
        | rw [RegFile.get_set_of_ne _ (Ne.symm h5)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h8)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h12)],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  · simp only [show decide (16 ≠ 32) = true by decide, ↓reduceIte]
    bct_jmp 0x550 0x554 (-184) 0x498
    refine .done _ ⟨rfl, rfl, fun r h5 h8 h12 => by
      dsimp only
      repeat first
        | rw [RegFile.get_set_of_ne _ (Ne.symm h5)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h8)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h12)],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  · simp only [show decide (32 ≠ 32) = false by decide, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All]
    refine .done _ ⟨rfl, rfl, fun r h5 h8 h12 => by
      dsimp only
      repeat first
        | rw [RegFile.get_set_of_ne _ (Ne.symm h5)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h8)]
        | rw [RegFile.get_set_of_ne _ (Ne.symm h12)],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl⟩

/-- **`.L_intt_1c` (`0x44c..0x5a8`) Full CT Spec (`CtProfile.bao1x`):**
executes the complete 7-layer SWAR Gentleman-Sande INTT (`inttPreRed` + L0..L3 + `inttMid8` +
L4..L5 + scalar L6) on `POLY_A`, transforming `polyA ↦ fwInttWords polyA`, preserving
`Core0RegInv`, `st[0..11]`, `.rodata`, and frame `R`, with fixed secret-independent trace
`intt1cLeak ra`. -/
theorem intt_1c_ct_spec (d : MachineData 32) (st polyA : List (BitVec 32)) (ra : BitVec 32)
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hstLen : st.length = 16) (hpLen : polyA.length = 128) (heven : ra.getLsbD 0 = false)
    (hx1 : d.regs.get .x1 = ra) (hx2 : d.regs.get .x2 = c0StackBase)
    (hx3 : d.regs.get .x3 = c0Q) (hx4 : d.regs.get .x4 = c0QInv)
    (hx8 : d.regs.get .x8 = c0RodataBase) (hx9 : d.regs.get .x9 = c0Mask16)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0InttBytes 0x44c#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ stF : List (BitVec 32), stF.length = 16 ∧
          (∀ i < 12, stF.getD i 0#32 = st.getD i 0#32) ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes stF).At c0StackBase) ⋆
            Eq ((words32ToBytes (fwInttWords polyA)).At c0PolyABase) ⋆ R)) ∧
        st'.ms.data.regs.get .x1 = ra ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x4 = c0QInv ∧ st'.ms.data.regs.get .x8 = c0RodataBase ∧
        st'.ms.data.regs.get .x9 = c0Mask16 ∧
        st'.leak = k₀ ++ intt1cLeak ra)
      ⟨⟨d, Int64.ofNat 0x44c⟩, k₀⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx1 hx2 hx3 hx4 hx8 hx9 hmem
  let st1 := st.set 14 c0RodataBase
  let st2 := st1.set 12 c0QInv
  have hst1L : st1.length = 16 := by simp [st1, hstLen]
  have hst2L : st2.length = 16 := by simp [st2, hst1L]
  have hst2_12 : st2[12]'(by omega) = c0QInv := by simp [st2]
  have hst2_14 : st2[14]'(by omega) = c0RodataBase := by simp [st2, st1]
  bct_step ⟨.SW .x8 ⟨.x2, .int64 56⟩⟩
  rw [hx2, hx8]
  refine words32_store32_2nd_cont 14 (by omega) (by omega) (by decide) (by decide) hmem
    fun m1 hm1 => ?_
  change m1 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
    Eq ((words32ToBytes st1).At c0StackBase) ⋆ Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R at hm1
  bct_step ⟨.SW .x4 ⟨.x2, .int64 48⟩⟩
  rw [hx2, hx4]
  refine words32_store32_2nd_cont 12 (by omega) (by omega) (by decide) (by decide) hm1
    fun m2 hm2 => ?_
  change m2 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
    Eq ((words32ToBytes st2).At c0StackBase) ⋆ Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R at hm2
  bct_step ⟨.ADDI .x10 .x2 (.int64 64)⟩
  rw [hx2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
  bct_step ⟨.ADDI .x11 .x10 (.int64 512)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = 512#32 by decide]
  bct_step ⟨.LW .x27 ⟨.x8, .int64 8⟩⟩
  rw [hx8, words32_load32_sep (ws := c0RodataWords) (base := c0RodataBase) (i := 2)
    (by rw [c0RodataWords_length]; decide) (by rw [c0RodataWords_length]; decide) (by decide)
    (by decide) (by ecancel), c0Rodata_consts.2.2.1]
  let w0 := inttPreRed polyA
  let w1 := swarGsLayer w0 64 1 1
  let w2 := swarGsLayer w1 32 2 2
  let w3 := swarGsLayer w2 16 4 4
  let w4 := swarGsLayer w3 8 8 8
  let w4m := inttMid8 w4
  let w5 := swarGsLayer w4m 4 16 4
  let w6 := swarGsLayer w5 2 32 8
  refine eventually_trans _ _ _ _
    (intt_pre_loop_ct _ polyA
      (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes st2).At c0StackBase) ⋆ R) _ hpLen
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx9])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true])
      (sep3_pull_3rd hm2)) ?_
  rintro ⟨⟨d0, _⟩, tr0⟩ ⟨rfl, hdm0, h0reg, htr0⟩
  dsimp only at hdm0 h0reg htr0
  have hdm0' : d0.dmem =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes w0).At c0PolyABase) ⋆
      (Eq ((words32ToBytes st2).At c0StackBase) ⋆ R) := sep3_pull_to_2nd hdm0
  have h0x1 : d0.regs.get .x1 = ra := by
    rw [h0reg .x1 (by decide) (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx1]
  have h0x2 : d0.regs.get .x2 = c0StackBase := by
    rw [h0reg .x2 (by decide) (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2]
  have h0x3 : d0.regs.get .x3 = c0Q := by
    rw [h0reg .x3 (by decide) (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3]
  have h0x4 : d0.regs.get .x4 = c0QInv := by
    rw [h0reg .x4 (by decide) (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx4]
  have h0x8 : d0.regs.get .x8 = c0RodataBase := by
    rw [h0reg .x8 (by decide) (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx8]
  have h0x9 : d0.regs.get .x9 = c0Mask16 := by
    rw [h0reg .x9 (by decide) (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx9]
  bct_step ⟨.ADDI .x15 .x8 (.int64 302)⟩
  rw [h0x8, show c0RodataBase + BitVec.setWidth 32 (Int64.toBitVec 302) = c0ZetaPtr 127 by decide]
  bct_step ⟨.ADD .x26 .x0 .x9⟩
  rw [h0x9, BitVec.zero_add]
  bct_step ⟨.ADD .x9 .x0 .x4⟩
  rw [h0x4, BitVec.zero_add]
  bct_step ⟨.ADD .x4 .x0 .x15⟩
  rw [BitVec.zero_add]
  bct_step ⟨.ADDI .x5 .x0 (.int64 4)⟩
  bct_step ⟨.SLLI .x8 .x3 16⟩
  rw [h0x3]
  bct_step ⟨.OR .x8 .x8 .x3⟩
  rw [h0x3, swarBiasWord_one]
  -- Layer 0: step=64, offW=1, biasK=1
  refine eventually_trans _ _ _ _
    (intt_gs_layer_ct _ w0 64 1 1 (Eq ((words32ToBytes st2).At c0StackBase) ⋆ R) _
      (inttPreRed_length _) (by decide) (by decide)
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h0x2])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h0x3])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]; decide)
      (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]) hdm0') ?_
  rintro ⟨⟨d1, _⟩, tr1⟩ ⟨rfl, hdm1, h1x1, h1x2, h1x3, h1x4, h1x5, h1x8, h1x9, h1x26, htr1⟩
  dsimp only at hdm1 h1x1 h1x2 h1x3 h1x4 h1x5 h1x8 h1x9 h1x26 htr1
  simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h0x1] at h1x1
  refine eventually_trans _ _ _ _
    (intt_gs_tail_skip_ct d1 1 1 tr1 (Or.inl rfl) h1x5 h1x8) ?_
  rintro ⟨⟨d1b, _⟩, tr1b⟩ ⟨rfl, hdm1b, h1breg, h1bx5, h1bx8, htr1b⟩
  dsimp only at hdm1b h1breg h1bx5 h1bx8 htr1b
  rw [swarBiasWord_shl1_1] at h1bx8
  -- Layer 1: step=32, offW=2, biasK=2
  refine eventually_trans _ _ _ _
    (intt_gs_layer_ct d1b w1 32 2 2 (Eq ((words32ToBytes st2).At c0StackBase) ⋆ R) tr1b
      (swarGsLayer_length _ _ _ _) (by decide) (by decide)
      (by rw [h1breg .x2 (by decide) (by decide) (by decide), h1x2])
      (by rw [h1breg .x3 (by decide) (by decide) (by decide), h1x3])
      (by rw [h1breg .x4 (by decide) (by decide) (by decide), h1x4])
      h1bx5 h1bx8
      (by rw [h1breg .x9 (by decide) (by decide) (by decide), h1x9])
      (by rw [h1breg .x26 (by decide) (by decide) (by decide), h1x26]) (by rwa [hdm1b])) ?_
  rintro ⟨⟨d2, _⟩, tr2⟩ ⟨rfl, hdm2, h2x1, h2x2, h2x3, h2x4, h2x5, h2x8, h2x9, h2x26, htr2⟩
  dsimp only at hdm2 h2x1 h2x2 h2x3 h2x4 h2x5 h2x8 h2x9 h2x26 htr2
  rw [h1breg .x1 (by decide) (by decide) (by decide), h1x1] at h2x1
  refine eventually_trans _ _ _ _
    (intt_gs_tail_skip_ct d2 2 2 tr2 (Or.inr (Or.inl rfl)) h2x5 h2x8) ?_
  rintro ⟨⟨d2b, _⟩, tr2b⟩ ⟨rfl, hdm2b, h2breg, h2bx5, h2bx8, htr2b⟩
  dsimp only at hdm2b h2breg h2bx5 h2bx8 htr2b
  rw [swarBiasWord_shl1_2] at h2bx8
  -- Layer 2: step=16, offW=4, biasK=4
  refine eventually_trans _ _ _ _
    (intt_gs_layer_ct d2b w2 16 4 4 (Eq ((words32ToBytes st2).At c0StackBase) ⋆ R) tr2b
      (swarGsLayer_length _ _ _ _) (by decide) (by decide)
      (by rw [h2breg .x2 (by decide) (by decide) (by decide), h2x2])
      (by rw [h2breg .x3 (by decide) (by decide) (by decide), h2x3])
      (by rw [h2breg .x4 (by decide) (by decide) (by decide), h2x4])
      h2bx5 h2bx8
      (by rw [h2breg .x9 (by decide) (by decide) (by decide), h2x9])
      (by rw [h2breg .x26 (by decide) (by decide) (by decide), h2x26]) (by rwa [hdm2b])) ?_
  rintro ⟨⟨d3, _⟩, tr3⟩ ⟨rfl, hdm3, h3x1, h3x2, h3x3, h3x4, h3x5, h3x8, h3x9, h3x26, htr3⟩
  dsimp only at hdm3 h3x1 h3x2 h3x3 h3x4 h3x5 h3x8 h3x9 h3x26 htr3
  rw [h2breg .x1 (by decide) (by decide) (by decide), h2x1] at h3x1
  refine eventually_trans _ _ _ _
    (intt_gs_tail_skip_ct d3 4 4 tr3 (Or.inr (Or.inr (Or.inl rfl))) h3x5 h3x8) ?_
  rintro ⟨⟨d3b, _⟩, tr3b⟩ ⟨rfl, hdm3b, h3breg, h3bx5, h3bx8, htr3b⟩
  dsimp only at hdm3b h3breg h3bx5 h3bx8 htr3b
  rw [swarBiasWord_shl1_4] at h3bx8
  -- Layer 3: step=8, offW=8, biasK=8
  refine eventually_trans _ _ _ _
    (intt_gs_layer_ct d3b w3 8 8 8 (Eq ((words32ToBytes st2).At c0StackBase) ⋆ R) tr3b
      (swarGsLayer_length _ _ _ _) (by decide) (by decide)
      (by rw [h3breg .x2 (by decide) (by decide) (by decide), h3x2])
      (by rw [h3breg .x3 (by decide) (by decide) (by decide), h3x3])
      (by rw [h3breg .x4 (by decide) (by decide) (by decide), h3x4])
      h3bx5 h3bx8
      (by rw [h3breg .x9 (by decide) (by decide) (by decide), h3x9])
      (by rw [h3breg .x26 (by decide) (by decide) (by decide), h3x26]) (by rwa [hdm3b])) ?_
  rintro ⟨⟨d4, _⟩, tr4⟩ ⟨rfl, hdm4, h4x1, h4x2, h4x3, h4x4, h4x5, h4x8, h4x9, h4x26, htr4⟩
  dsimp only at hdm4 h4x1 h4x2 h4x3 h4x4 h4x5 h4x8 h4x9 h4x26 htr4
  rw [h3breg .x1 (by decide) (by decide) (by decide), h3x1] at h4x1
  -- Mid-reduce branch (`x5 = 32` -> fall through to `0x4fc`)
  bct_step ⟨.SLLI .x8 .x8 1⟩
  bct_step ⟨.ADDI .x12 .x0 (.int64 32)⟩
  bct_step ⟨.BNE .x5 .x12 (.int64 80)⟩
  rw [h4x5, show (0#32 + BitVec.setWidth 32 (Int64.toBitVec 32)) = 32#32 by decide,
    show (BitVec.ofNat 32 (4 * 8) != 32#32) = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  refine eventually_trans _ _ _ _
    (intt_mid8_loop_ct _ st2 w4 R _ hst2L (swarGsLayer_length _ _ _ _) hst2_14
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4x2])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4x3])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4x26])
      (sep3_unswap23 hdm4)) ?_
  rintro ⟨⟨d4m, _⟩, tr4m⟩ ⟨rfl, hdm4m, h4mx1, h4mx2, h4mx3, h4mx4, h4mx5, h4mx8, h4mx9, h4mx26,
    htr4m⟩
  dsimp only at hdm4m h4mx1 h4mx2 h4mx3 h4mx4 h4mx5 h4mx8 h4mx9 h4mx26 htr4m
  simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4x1, h4x4, h4x5,
    h4x9] at h4mx1 h4mx4 h4mx5 h4mx9
  bct_step ⟨.SLLI .x5 .x5 1⟩
  rw [h4mx5, show BitVec.ofNat 32 (4 * 8) <<< 1 = BitVec.ofNat 32 (4 * 16) by decide]
  bct_step ⟨.ADDI .x12 .x0 (.int64 128)⟩
  bct_step ⟨.BGE .x12 .x5 (.int64 (-184))⟩
  rw [show (!BitVec.slt (0#32 + BitVec.setWidth 32 (Int64.toBitVec 128))
    (BitVec.ofNat 32 (4 * 16))) = true by decide]
  simp only [↓reduceIte]
  bct_jmp 0x550 0x554 (-184) 0x498
  -- Layer 4: step=4, offW=16, biasK=4
  refine eventually_trans _ _ _ _
    (intt_gs_layer_ct _ w4m 4 16 4 (Eq ((words32ToBytes st2).At c0StackBase) ⋆ R) _
      (inttMid8_length _) (by decide) (by decide)
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4mx2])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4mx3])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4mx4])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4mx8])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4mx9])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4mx26])
      (sep3_swap23 hdm4m)) ?_
  rintro ⟨⟨d5, _⟩, tr5⟩ ⟨rfl, hdm5, h5x1, h5x2, h5x3, h5x4, h5x5, h5x8, h5x9, h5x26, htr5⟩
  dsimp only at hdm5 h5x1 h5x2 h5x3 h5x4 h5x5 h5x8 h5x9 h5x26 htr5
  simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4mx1] at h5x1
  refine eventually_trans _ _ _ _
    (intt_gs_tail_skip_ct d5 16 4 tr5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h5x5 h5x8) ?_
  rintro ⟨⟨d5b, _⟩, tr5b⟩ ⟨rfl, hdm5b, h5breg, h5bx5, h5bx8, htr5b⟩
  dsimp only at hdm5b h5breg h5bx5 h5bx8 htr5b
  rw [swarBiasWord_shl1_4] at h5bx8
  -- Layer 5: step=2, offW=32, biasK=8
  refine eventually_trans _ _ _ _
    (intt_gs_layer_ct d5b w5 2 32 8 (Eq ((words32ToBytes st2).At c0StackBase) ⋆ R) tr5b
      (swarGsLayer_length _ _ _ _) (by decide) (by decide)
      (by rw [h5breg .x2 (by decide) (by decide) (by decide), h5x2])
      (by rw [h5breg .x3 (by decide) (by decide) (by decide), h5x3])
      (by rw [h5breg .x4 (by decide) (by decide) (by decide), h5x4])
      h5bx5 h5bx8
      (by rw [h5breg .x9 (by decide) (by decide) (by decide), h5x9])
      (by rw [h5breg .x26 (by decide) (by decide) (by decide), h5x26]) (by rwa [hdm5b])) ?_
  rintro ⟨⟨d6, _⟩, tr6⟩ ⟨rfl, hdm6, h6x1, h6x2, h6x3, h6x4, h6x5, h6x8, h6x9, h6x26, htr6⟩
  dsimp only at hdm6 h6x1 h6x2 h6x3 h6x4 h6x5 h6x8 h6x9 h6x26 htr6
  rw [h5breg .x1 (by decide) (by decide) (by decide), h5x1] at h6x1
  refine eventually_trans _ _ _ _
    (intt_gs_tail_skip_ct d6 32 8 tr6 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h6x5 h6x8) ?_
  rintro ⟨⟨⟨r6b, m6b, c6b⟩, _⟩, tr6b⟩ ⟨rfl, hdm6b, h6breg, _, _, htr6b⟩
  dsimp only at hdm6b h6breg htr6b
  have h6bx1 : r6b.get .x1 = ra := by rw [h6breg .x1 (by decide) (by decide) (by decide), h6x1]
  have h6bx2 : r6b.get .x2 = c0StackBase := by
    rw [h6breg .x2 (by decide) (by decide) (by decide), h6x2]
  have h6bx3 : r6b.get .x3 = c0Q := by rw [h6breg .x3 (by decide) (by decide) (by decide), h6x3]
  have h6bx26 : r6b.get .x26 = c0Mask16 := by
    rw [h6breg .x26 (by decide) (by decide) (by decide), h6x26]
  have hdm6b' : m6b =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st2).At c0StackBase) ⋆ Eq ((words32ToBytes w6).At c0PolyABase) ⋆ R := by
    rw [hdm6b]; exact sep3_unswap23 hdm6
  -- Scalar L6 setup (`0x554..0x56c`)
  bct_step ⟨.LW .x14 ⟨.x2, .int64 56⟩⟩
  rw [h6bx2, words32_load32_2nd 14 (by omega) (by omega) (by decide) (by decide) hdm6b', hst2_14]
  bct_step ⟨.LW .x7 ⟨.x14, .int64 16⟩⟩
  rw [words32_load32_sep (ws := c0RodataWords) (base := c0RodataBase) (i := 4)
    (by rw [c0RodataWords_length]; decide) (by rw [c0RodataWords_length]; decide) (by decide)
    (by decide) (by ecancel), c0Rodata_consts.2.2.2.2.1]
  bct_step ⟨.LW .x27 ⟨.x14, .int64 24⟩⟩
  rw [words32_load32_sep (ws := c0RodataWords) (base := c0RodataBase) (i := 6)
    (by rw [c0RodataWords_length]; decide) (by rw [c0RodataWords_length]; decide) (by decide)
    (by decide) (by ecancel), c0Rodata_consts.2.2.2.2.2.1]
  bct_step ⟨.ADDI .x10 .x2 (.int64 64)⟩
  rw [h6bx2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
  bct_step ⟨.ADDI .x5 .x10 (.int64 256)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 256) = 256#32 by decide]
  bct_step ⟨.SLLI .x6 .x3 4⟩
  rw [h6bx3]
  refine eventually_trans _ _ _ _
    (intt_l6_loop_ct _ w6
      (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes st2).At c0StackBase) ⋆ R) _ (swarGsLayer_length _ _ _ _)
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h6bx3])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (sep3_pull_3rd hdm6b')) ?_
  rintro ⟨⟨⟨r7, m7, c7⟩, _⟩, tr7⟩ ⟨rfl, hdm7, h7reg, htr7⟩
  dsimp only at hdm7 h7reg htr7
  have h7x1 : r7.get .x1 = ra := by
    rw [h7reg .x1 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h6bx1]
  have h7x2 : r7.get .x2 = c0StackBase := by
    rw [h7reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h6bx2]
  have h7x3 : r7.get .x3 = c0Q := by
    rw [h7reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h6bx3]
  have h7x26 : r7.get .x26 = c0Mask16 := by
    rw [h7reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h6bx26]
  have hdm7' : m7 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st2).At c0StackBase) ⋆
      Eq ((words32ToBytes (fwInttWords polyA)).At c0PolyABase) ⋆ R := sep3_unpull hdm7
  -- Epilogue (`0x5a0..0x5a8`)
  bct_step ⟨.LW .x8 ⟨.x2, .int64 56⟩⟩
  rw [h7x2, words32_load32_2nd 14 (by omega) (by omega) (by decide) (by decide) hdm7', hst2_14]
  bct_step ⟨.LW .x4 ⟨.x2, .int64 48⟩⟩
  rw [h7x2, words32_load32_2nd 12 (by omega) (by omega) (by decide) (by decide) hdm7', hst2_12]
  bct_step ⟨.ADD .x9 .x0 .x26⟩
  rw [h7x26, BitVec.zero_add]
  bct_step ⟨.JALR .x0 .x1 (.int64 0)⟩
  rw [h7x1]
  simp only [even_and_not1 ra heven, even_jalr_done ra heven, Kraken.Effects.All]
  refine .done _ ⟨rfl,
    ⟨st2, hst2L, fun i hi => by
      rw [← getElem_eq_getD_of_lt st2 i 0#32 (by omega),
        ← getElem_eq_getD_of_lt st i 0#32 (by omega)]
      simp [st2, st1, List.getElem_set_ne (by omega : 12 ≠ i),
        List.getElem_set_ne (by omega : 14 ≠ i)], hdm7'⟩,
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h7x1],
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h7x2],
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h7x3],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true],
    by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true], ?_⟩
  rw [htr7, htr6b, htr6, htr5b, htr5, htr4m, htr4, htr3b, htr3, htr2b, htr2, htr1b, htr1, htr0]
  unfold intt1cLeak
  simp only [show decide (1 ≠ 32) = true by decide, show decide (2 ≠ 32) = true by decide,
    show decide (4 ≠ 32) = true by decide, show decide (16 ≠ 32) = true by decide,
    show decide (32 ≠ 32) = false by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 16) = 16#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 24) = 24#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 48) = 48#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 56) = 56#32 by decide,
    List.append_assoc, List.cons_append, List.nil_append]

/-- **End-to-End `.L_intt_1c` Reference Equivalence:**
on any `1400`-scaled basemul output (as produced by `.L_bm_pair` / `basemul_mac` / `samplentt_mac`),
`.L_intt_1c` cancels the `1400` factor and produces exact canonical `BoringSsl.Ref.MlKem768.invNtt`
in `POLY_A` with fixed secret-independent `CtProfile.bao1x` leakage trace `intt1cLeak ra`. -/
theorem intt_1c_matches_ref (d : MachineData 32) (st polyA : List (BitVec 32)) (fHat : Poly)
    (ra : BitVec 32) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hstLen : st.length = 16) (hpLen : polyA.length = 128) (hfLen : fHat.length = mlkemN)
    (hscale : (wordsToU16Poly polyA).map (· % mlkemQ) =
      fHat.map (fun c => (c * mlkemNegInvPow32) % mlkemQ))
    (heven : ra.getLsbD 0 = false)
    (hx1 : d.regs.get .x1 = ra) (hx2 : d.regs.get .x2 = c0StackBase)
    (hx3 : d.regs.get .x3 = c0Q) (hx4 : d.regs.get .x4 = c0QInv)
    (hx8 : d.regs.get .x8 = c0RodataBase) (hx9 : d.regs.get .x9 = c0Mask16)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R) :
    let outW := fwInttWords polyA
    wordsToU16Poly outW = invNtt fHat ∧
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0InttBytes 0x44c#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ stF : List (BitVec 32), stF.length = 16 ∧
          (∀ i < 12, stF.getD i 0#32 = st.getD i 0#32) ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes stF).At c0StackBase) ⋆
            Eq ((words32ToBytes outW).At c0PolyABase) ⋆ R)) ∧
        st'.ms.data.regs.get .x1 = ra ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x4 = c0QInv ∧ st'.ms.data.regs.get .x8 = c0RodataBase ∧
        st'.ms.data.regs.get .x9 = c0Mask16 ∧
        st'.leak = k₀ ++ intt1cLeak ra)
      ⟨⟨d, Int64.ofNat 0x44c⟩, k₀⟩ :=
  ⟨fwInttWords_of_basemul_scaled polyA fHat hpLen hfLen hscale,
   intt_1c_ct_spec d st polyA ra R k₀ hstLen hpLen heven hx1 hx2 hx3 hx4 hx8 hx9 hmem⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
