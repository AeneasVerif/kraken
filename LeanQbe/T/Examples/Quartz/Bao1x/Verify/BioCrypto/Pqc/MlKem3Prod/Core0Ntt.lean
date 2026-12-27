/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0NttP12
import Kraken.RISCV.Regs

/-!
# Core 0 `.L_ntt_poly_a` Pass 3 & Full NTT Composition (`MlKem3Prod.Core0Ntt`)

Completes the `CtProfile.bao1x` verification of `.L_ntt_poly_a` (`0x2fc..0x44c`):

1. **`ntt_p3_loop_ct` (`0x400..0x440`)**: 64 inline SWAR CT butterflies at stride 1 (`nttPass3`).
2. **`ntt_poly_a_ct_spec` (`0x2fc..0x44c`)**: composes prologue, `ntt_pb_loop_ct`, `ntt_p1_loop_ct`,
   `ntt_p2_loop_ct`, `ntt_p3_loop_ct`, and epilogue, proving `polyA ↦ fwNttWords polyA` while
   preserving `Core0RegInv`, `st[0..5]`, `.rodata`, and frame `R`, with fixed trace `nttPolyALeak
   ra`.
3. **`ntt_poly_a_matches_ref`**: connects `.L_ntt_poly_a` to `BoringSsl.Ref.MlKem768.ntt` with
   every output lane in `[7, 49931]`.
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

/-! ## 1. Pass 3 & Full `.L_ntt_poly_a` Leakage Traces -/

def nttP3IterLeak (i : Nat) : LeakTrace 32 :=
  let a := c0PolyABase + BitVec.ofNat 32 (4 * (2 * i))
  [ .fetch 0x400#32 2, .load a .W32, .fetch 0x402#32 2, .load (a + 4#32) .W32
  , .fetch 0x404#32 4, .load (c0ZetaPtr (64 + i)) .W16
  , .fetch 0x408#32 4, .load (c0StackBase + 48#32) .W32
  , .fetch 0x40c#32 4, .fetch 0x410#32 4, .fetch 0x414#32 4, .fetch 0x418#32 4
  , .fetch 0x41c#32 4, .fetch 0x420#32 4, .fetch 0x424#32 4, .fetch 0x428#32 2
  , .fetch 0x42a#32 2, .fetch 0x42c#32 4, .fetch 0x430#32 4
  , .fetch 0x434#32 2, .store a .W32, .fetch 0x436#32 2, .store (a + 4#32) .W32
  , .fetch 0x438#32 2, .fetch 0x43a#32 2, .fetch 0x43c#32 4, .branch (i + 1 != 64) ]

def nttPolyALeak (ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x2fc#32 2, .store (c0StackBase + 24#32) .W32
  , .fetch 0x2fe#32 2, .store (c0StackBase + 56#32) .W32
  , .fetch 0x300#32 2, .store (c0StackBase + 48#32) .W32
  , .fetch 0x302#32 2, .fetch 0x304#32 4
  , .fetch 0x308#32 4, .load (c0RodataBase + 28#32) .W32 ] ++
  ((List.range 64).map nttPbIterLeak).flatten ++
  [ .fetch 0x318#32 4, .fetch 0x31c#32 4
  , .fetch 0x320#32 2, .store (c0StackBase + 32#32) .W32, .fetch 0x322#32 2
  , .fetch 0x324#32 2, .store (c0StackBase + 36#32) .W32, .fetch 0x326#32 2
  , .fetch 0x328#32 2, .store (c0StackBase + 40#32) .W32
  , .fetch 0x32a#32 2, .fetch 0x32c#32 4
  , .fetch 0x330#32 4, .store (c0StackBase + 44#32) .W32 ] ++
  ((List.range 16).map nttP1IterLeak).flatten ++
  [ .fetch 0x378#32 4, .load (c0StackBase + 56#32) .W32
  , .fetch 0x37c#32 4, .fetch 0x380#32 2
  , .fetch 0x382#32 2, .store (c0StackBase + 32#32) .W32, .fetch 0x384#32 4
  , .fetch 0x388#32 4, .store (c0StackBase + 36#32) .W32, .fetch 0x38c#32 4
  , .fetch 0x390#32 4, .store (c0StackBase + 40#32) .W32 ] ++
  ((List.range 8).map nttP2OuterLeak).flatten ++
  [ .fetch 0x3f4#32 2, .load (c0StackBase + 56#32) .W32
  , .fetch 0x3f6#32 2, .fetch 0x3f8#32 4, .fetch 0x3fc#32 4 ] ++
  ((List.range 64).map nttP3IterLeak).flatten ++
  [ .fetch 0x440#32 4, .load (c0StackBase + 56#32) .W32
  , .fetch 0x444#32 2, .load (c0StackBase + 48#32) .W32
  , .fetch 0x446#32 2
  , .fetch 0x448#32 2, .load (c0StackBase + 24#32) .W32
  , .fetch 0x44a#32 2, .jalr ra ]

/-! ## 2. Pass 3 (`0x400..0x440`, 64 Inline SWAR CT Butterflies) -/

private def p3Partial (w2 : List (BitVec 32)) (i : Nat) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    if idx < 2 * i then (nttPass3 w2).getD idx 0#32 else w2.getD idx 0#32

private theorem p3Partial_zero (w2 : List (BitVec 32)) (h : w2.length = 128) :
    p3Partial w2 0 = w2 := by
  apply List.ext_getElem (by simp [p3Partial, h])
  intro idx hi _; simp only [p3Partial, List.length_map, List.length_range] at hi
  simp [p3Partial, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : idx < w2.length)]

private theorem p3Partial_64 (w2 : List (BitVec 32)) : p3Partial w2 64 = nttPass3 w2 := by
  apply List.ext_getElem (by simp [p3Partial, nttPass3_length])
  intro idx hi _; simp only [p3Partial, List.length_map, List.length_range] at hi
  simp only [p3Partial, List.getElem_map, List.getElem_range, show idx < 128 by omega, ↓reduceIte]
  exact (getElem_eq_getD_of_lt (nttPass3 w2) idx 0#32 (by rw [nttPass3_length]; exact hi)).symm

private theorem ntt_p3_iter_ct (d : MachineData 32) (st poly : List (BitVec 32)) (i : Nat)
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hstLen : st.length = 16) (hp : poly.length = 128) (hi : i < 64)
    (hst12 : st[12]'(by omega) = c0QInv)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx3 : d.regs.get .x3 = c0Q)
    (hx4 : d.regs.get .x4 = c0ZetaPtr (64 + i))
    (hx5 : d.regs.get .x5 = c0PolyABase + BitVec.ofNat 32 (4 * 128))
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (2 * i)))
    (hx11 : d.regs.get .x11 = c0Mask16)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes poly).At c0PolyABase) ⋆ R) :
    let bf := swarCtBfly (poly[2 * i]'(by omega)) (poly[2 * i + 1]'(by omega)) (zZu (64 + i))
    let poly' := (poly.set (2 * i) bf.1).set (2 * i + 1) bf.2
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = (if (i + 1 != 64) then Int64.ofNat 0x400 else Int64.ofNat 0x440) ∧
        (st'.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes st).At c0StackBase) ⋆
          Eq ((words32ToBytes poly').At c0PolyABase) ⋆ R) ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x4 = c0ZetaPtr (64 + (i + 1)) ∧
        st'.ms.data.regs.get .x5 = c0PolyABase + BitVec.ofNat 32 (4 * 128) ∧
        st'.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (2 * (i + 1))) ∧
        st'.ms.data.regs.get .x11 = c0Mask16 ∧
        st'.leak = k₀ ++ nttP3IterLeak i)
      ⟨⟨d, Int64.ofNat 0x400⟩, k₀⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx2 hx3 hx4 hx5 hx10 hx11 hmem
  let a := poly[2 * i]'(by omega)
  let b := poly[2 * i + 1]'(by omega)
  let t := swarPlantard32 b (zZu (64 + i))
  let p1 := poly.set (2 * i) (a + t)
  have hp1 : p1.length = 128 := by simp [p1, hp]
  bct_step ⟨.LW .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10,
    words32_load32_3rd (2 * i) (by omega) (by omega) rfl (c0PolyA_aligned (2 * i) (by omega)) hmem]
  bct_step ⟨.LW .x13 ⟨.x10, .int64 4⟩⟩
  rw [hx10, words32_load32_3rd (2 * i +
    1) (by omega) (by omega) (c0PolyA_off_bv (2 * i) 1 4#32 (by decide))
    (polyA_off_aligned_bv (2 * i) 1 4#32 (by decide) (by omega)) hmem]
  bct_step ⟨.LHU .x27 ⟨.x4, .int64 0⟩⟩
  rw [hx4, words32_load16_sep (ws := c0RodataWords) (base := c0RodataBase) (j := 24 + (64 + i))
    (by rw [c0RodataWords_length]; omega) (by decide) (c0ZetaPtr_eq_rodata (64 + i))
    (c0ZetaPtr_aligned (64 + i) (by omega)) (by ecancel)]
  bct_step ⟨.LW .x8 ⟨.x2, .int64 48⟩⟩
  rw [hx2, words32_load32_2nd 12 (by omega) (by omega) (by decide) (by decide) hmem, hst12]
  bct_step ⟨.MUL .x27 .x27 .x8⟩
  rw [c0Zeta_mul_eq (64 + i) (by omega)]
  bct_step ⟨.SRLI .x8 .x13 16⟩
  bct_step ⟨.AND .x9 .x13 .x11⟩; rw [hx11]
  bct_step ⟨.MUL .x8 .x8 .x27⟩
  bct_step ⟨.MUL .x9 .x9 .x27⟩
  bct_step ⟨.MULHU .x8 .x8 .x3⟩; rw [hx3]
  bct_step ⟨.MULHU .x9 .x9 .x3⟩; rw [hx3]
  bct_step ⟨.SLLI .x8 .x8 16⟩
  bct_step ⟨.OR .x8 .x8 .x9⟩
  rw [swarPlantard32_eq_bv b (zZu (64 + i))]
  bct_step ⟨.SUB .x13 .x12 .x8⟩
  bct_step ⟨.ADD .x12 .x12 .x8⟩
  bct_step ⟨.SW .x12 ⟨.x10, .int64 0⟩⟩; rw [hx10]
  refine words32_store32_3rd_cont (2 * i) (by omega) (by omega) rfl (c0PolyA_aligned (2 * i)
    (by omega)) hmem
    fun m1 hm1 => ?_
  change m1 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
    Eq ((words32ToBytes st).At c0StackBase) ⋆ Eq ((words32ToBytes p1).At c0PolyABase) ⋆ R at hm1
  bct_step ⟨.SW .x13 ⟨.x10, .int64 4⟩⟩; rw [hx10]
  refine words32_store32_3rd_cont (2 * i +
    1) (by omega) (by omega) (c0PolyA_off_bv (2 * i) 1 4#32 (by decide))
    (polyA_off_aligned_bv (2 * i) 1 4#32 (by decide) (by omega)) hm1 fun m2 hm2 => ?_
  bct_step ⟨.ADDI .x10 .x10 (.int64 8)⟩
  rw [hx10, show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide,
    c0PolyA_off_bv (2 * i) 2 8#32 (by decide), show 2 * i + 2 = 2 * (i + 1) by omega]
  bct_step ⟨.ADDI .x4 .x4 (.int64 2)⟩
  rw [hx4, c0ZetaPtr_step_bv (64 + i) 1 2#32 (by decide), show 64 + i + 1 = 64 + (i + 1) by omega]
  bct_step ⟨.BNE .x10 .x5 (.int64 (-60))⟩
  rw [hx5, bne_polyA_eq (2 * (i + 1)) 128 (by omega) (by decide),
    show (2 * (i + 1) != 128) = (i + 1 != 64) by
      by_cases h : i + 1 = 64
      · simp [h]
      · rw [bne_iff_ne.mpr (by omega), bne_iff_ne.mpr h]]
  by_cases hmore : (i + 1 != 64) = true
  · simp only [hmore, ↓reduceIte]; bct_jmp 0x43c 0x440 (-60) 0x400
    refine .done _ ⟨rfl, hm2,
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3],
      by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx5],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11], ?_⟩
    simp only [nttP3IterLeak, hmore, show BitVec.setWidth 32 (Int64.toBitVec 48) = 48#32 by decide,
      List.append_assoc, List.cons_append, List.nil_append]
  · have hf : (i + 1 != 64) = false := Bool.eq_false_iff.mpr hmore
    simp only [hf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    refine .done _ ⟨rfl, hm2,
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3],
      by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx5],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11], ?_⟩
    simp only [nttP3IterLeak, hf, show BitVec.setWidth 32 (Int64.toBitVec 48) = 48#32 by decide,
      List.append_assoc, List.cons_append, List.nil_append]

private theorem ntt_p3_loop_ct (d : MachineData 32) (st w2 : List (BitVec 32))
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hstLen : st.length = 16) (hw2 : w2.length = 128)
    (hst12 : st[12]'(by omega) = c0QInv)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx3 : d.regs.get .x3 = c0Q)
    (hx4 : d.regs.get .x4 = c0ZetaPtr 64) (hx5 : d.regs.get .x5 = c0PolyABase + 512#32)
    (hx10 : d.regs.get .x10 = c0PolyABase) (hx11 : d.regs.get .x11 = c0Mask16)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes w2).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x440 ∧
        (st'.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes st).At c0StackBase) ⋆
          Eq ((words32ToBytes (nttPass3 w2)).At c0PolyABase) ⋆ R) ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x11 = c0Mask16 ∧
        st'.leak = k₀ ++ ((List.range 64).map nttP3IterLeak).flatten)
      ⟨⟨d, Int64.ofNat 0x400⟩, k₀⟩ := by
  let onLoop (rem : Nat) (stS : MachineStateCT 32) : Prop :=
    rem ≤ 64 ∧ 0 < rem ∧ stS.ms.pc = Int64.ofNat 0x400 ∧
    stS.ms.data.regs.get .x2 = c0StackBase ∧ stS.ms.data.regs.get .x3 = c0Q ∧
    stS.ms.data.regs.get .x4 = c0ZetaPtr (64 + (64 - rem)) ∧
    stS.ms.data.regs.get .x5 = c0PolyABase + BitVec.ofNat 32 (4 * 128) ∧
    stS.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (2 * (64 - rem))) ∧
    stS.ms.data.regs.get .x11 = c0Mask16 ∧
    (stS.ms.data.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes (p3Partial w2 (64 - rem))).At c0PolyABase) ⋆ R) ∧
    stS.leak = k₀ ++ ((List.range (64 - rem)).map nttP3IterLeak).flatten
  let onExit (_ : Nat) (stS : MachineStateCT 32) : Prop :=
    stS.ms.pc = Int64.ofNat 0x440 ∧
    (stS.ms.data.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes (nttPass3 w2)).At c0PolyABase) ⋆ R) ∧
    stS.ms.data.regs.get .x2 = c0StackBase ∧ stS.ms.data.regs.get .x3 = c0Q ∧
    stS.ms.data.regs.get .x11 = c0Mask16 ∧
    stS.leak = k₀ ++ ((List.range 64).map nttP3IterLeak).flatten
  refine tailrec_loop onLoop onExit (· < ·) Nat.lt_wfRel.wf 64 ?_ ?_ fun _ h => h
  · refine ⟨Nat.le_refl _, by decide, rfl, hx2, hx3, by simpa using hx4, hx5,
      by simpa using hx10, hx11, by simpa [p3Partial_zero w2 hw2] using hmem, by simp⟩
  · intro rem ⟨⟨ds, pc⟩, tr⟩ ⟨hremLe, hremPos, hpc, hs2, hs3, hs4, hs5, hs10, hs11, hdm, htr⟩
    subst hpc; dsimp only at hs2 hs3 hs4 hs5 hs10 hs11 hdm htr
    let i := 64 - rem
    have hi : i < 64 := by omega
    have hcurLen : (p3Partial w2 i).length = 128 := by simp [p3Partial]
    let bf := swarCtBfly ((p3Partial w2 i)[2 * i]'(by omega))
      ((p3Partial w2 i)[2 * i + 1]'(by omega)) (zZu (64 + i))
    refine eventually_weaken _ _ _ _ ?_
      (ntt_p3_iter_ct ds st (p3Partial w2 i) i R tr hstLen hcurLen hi hst12
        hs2 hs3 hs4 hs5 hs10 hs11 hdm)
    rintro st' ⟨hpc', hdm', hx2', hx3', hx4', hx5', hx10', hx11', htr'⟩
    have hpolyEq : ((p3Partial w2 i).set (2 * i) bf.1).set (2 * i + 1) bf.2 =
        p3Partial w2 (i + 1) := by
      apply List.ext_getElem (by simp [p3Partial])
      intro idx hj _; simp only [List.length_set, hcurLen] at hj
      by_cases h1 : idx = 2 * i + 1
      · subst h1; rw [List.getElem_set_self (by omega)]
        simp [bf, p3Partial, nttPass3, swarCtLayer, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega : 2 * i + 1 < (List.range 128).length),
          show 2 * i + 1 < 2 * (i + 1) by omega, show ¬(2 * i + 1 < 2 * i) by omega,
          show ¬(2 * i < 2 * i) by omega, show (2 * i + 1) / 2 = i by omega,
          show (2 * i + 1) % 2 = 1 by omega]
      · rw [List.getElem_set_ne (Ne.symm h1)]
        by_cases h0 : idx = 2 * i
        · subst h0; rw [List.getElem_set_self (by rw [List.length_set, hcurLen]; omega)]
          simp [bf, p3Partial, nttPass3, swarCtLayer, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp; omega : 2 * i < (List.range 128).length),
            show 2 * i < 2 * (i + 1) by omega, show ¬(2 * i < 2 * i) by omega,
            show ¬(2 * i + 1 < 2 * i) by omega, show (2 * i) / 2 = i by omega,
            show (2 * i) % 2 = 0 by omega]
        · rw [List.getElem_set_ne (Ne.symm h0)]
          simp only [p3Partial, List.getElem_map, List.getElem_range]
          have hiff : idx < 2 * i ↔ idx < 2 * (i + 1) := by omega
          simp [hiff]
    change st'.ms.data.dmem =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes (((p3Partial w2 i).set (2 * i) bf.1).set (2 * i +
        1) bf.2)).At c0PolyABase) ⋆
      R at hdm'
    rw [hpolyEq] at hdm'
    have htrApp : st'.leak = k₀ ++ ((List.range (i + 1)).map nttP3IterLeak).flatten := by
      rw [htr', htr, List.range_succ, List.map_append, List.flatten_append]
      simp only [List.map_singleton, List.flatten_singleton, List.append_assoc]
      rfl
    by_cases hmore : (i + 1 != 64) = true
    · have hne : i + 1 ≠ 64 := bne_iff_ne.mp hmore
      have hi1 : 64 - (rem - 1) = i + 1 := by omega
      rw [ite_eq_left hmore] at hpc'
      refine .loop (rem - 1) ⟨by omega, by omega, hpc', hx2', hx3', by rwa [hi1], hx5',
        by rwa [hi1], hx11', by rwa [hi1], by rwa [hi1]⟩ (by omega) fun _ h => h
    · have hi64 : i + 1 = 64 := by
        have : ¬(i + 1 ≠ 64) := fun h => hmore (bne_iff_ne.mpr h); omega
      rw [ite_eq_right hmore] at hpc'
      refine .break ⟨hpc', by rwa [hi64, p3Partial_64] at hdm', hx2', hx3', hx11',
        by rwa [hi64] at htrApp⟩

/-! ## 3. Full `.L_ntt_poly_a` (`0x2fc..0x44c`) & Reference Connection -/

private theorem sep3_unpull_3rd {A B C R : Mem 32 → Prop} {m : Mem 32}
    (h : (C ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by ecancel

/-- **`.L_ntt_poly_a` (`0x2fc..0x44c`) Full CT Spec (`CtProfile.bao1x`):**
executes the complete 7-layer SWAR Radix-8 NTT on `POLY_A`, transforming `polyA` into
`fwNttWords polyA`, preserving `Core0RegInv`, `st[0..5]`, `.rodata`, and frame `R`,
with fixed secret-independent leakage trace `nttPolyALeak ra`. -/
theorem ntt_poly_a_ct_spec (d : MachineData 32) (st polyA : List (BitVec 32)) (ra : BitVec 32)
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hstLen : st.length = 16) (hpLen : polyA.length = 128) (heven : ra.getLsbD 0 = false)
    (hx1 : d.regs.get .x1 = ra) (hx2 : d.regs.get .x2 = c0StackBase)
    (hx3 : d.regs.get .x3 = c0Q) (hx4 : d.regs.get .x4 = c0QInv)
    (hx8 : d.regs.get .x8 = c0RodataBase) (hx9 : d.regs.get .x9 = c0Mask16)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ stF : List (BitVec 32), stF.length = 16 ∧
          (∀ i < 6, stF.getD i 0#32 = st.getD i 0#32) ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes stF).At c0StackBase) ⋆
            Eq ((words32ToBytes (fwNttWords polyA)).At c0PolyABase) ⋆ R)) ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x4 = c0QInv ∧ st'.ms.data.regs.get .x8 = c0RodataBase ∧
        st'.ms.data.regs.get .x9 = c0Mask16 ∧
        st'.leak = k₀ ++ nttPolyALeak ra)
      ⟨⟨d, Int64.ofNat 0x2fc⟩, k₀⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx1 hx2 hx3 hx4 hx8 hx9 hmem
  let st1 := st.set 6 ra
  let st2 := st1.set 14 c0RodataBase
  let st3 := st2.set 12 c0QInv
  have hst1L : st1.length = 16 := by simp [st1, hstLen]
  have hst2L : st2.length = 16 := by simp [st2, hst1L]
  have hst3L : st3.length = 16 := by simp [st3, hst2L]
  bct_step ⟨.SW .x1 ⟨.x2, .int64 24⟩⟩; rw [hx2, hx1]
  refine words32_store32_2nd_cont 6 (by omega) (by omega) (by decide)
    (by decide) hmem fun m1 hm1 => ?_
  change m1 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
    Eq ((words32ToBytes st1).At c0StackBase) ⋆ Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R at hm1
  bct_step ⟨.SW .x8 ⟨.x2, .int64 56⟩⟩; rw [hx2, hx8]
  refine words32_store32_2nd_cont 14 (by omega) (by omega) (by decide)
    (by decide) hm1 fun m2 hm2 => ?_
  change m2 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
    Eq ((words32ToBytes st2).At c0StackBase) ⋆ Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R at hm2
  bct_step ⟨.SW .x4 ⟨.x2, .int64 48⟩⟩; rw [hx2, hx4]
  refine words32_store32_2nd_cont 12 (by omega) (by omega) (by decide)
    (by decide) hm2 fun m3 hm3 => ?_
  change m3 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
    Eq ((words32ToBytes st3).At c0StackBase) ⋆ Eq ((words32ToBytes polyA).At c0PolyABase) ⋆ R at hm3
  bct_step ⟨.ADDI .x10 .x2 (.int64 64)⟩
  rw [hx2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
  bct_step ⟨.ADDI .x11 .x10 (.int64 256)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 256) = 256#32 by decide]
  bct_step ⟨.LW .x27 ⟨.x8, .int64 28⟩⟩
  rw [hx8, words32_load32_sep (ws := c0RodataWords) (base := c0RodataBase) (i := 7)
    (by rw [c0RodataWords_length]; decide) (by rw [c0RodataWords_length]; decide) (by decide)
    (by decide) (by ecancel), c0Rodata_consts.2.2.2.2.2.2.1]
  refine eventually_trans _ _ _ _
    (ntt_pb_loop_ct _ polyA
      (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes st3).At c0StackBase) ⋆ R) _ hpLen
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]) (by ecancel)) ?_
  rintro ⟨⟨d1, _⟩, tr1⟩ ⟨rfl, hdm1, h1reg, htr1⟩
  dsimp only at hdm1 h1reg htr1
  have hdm1' : d1.dmem =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st3).At c0StackBase) ⋆
      Eq ((words32ToBytes (nttPreBias polyA)).At c0PolyABase) ⋆ R := sep3_unpull_3rd hdm1
  have h1x2 : d1.regs.get .x2 = c0StackBase := by
    rw [h1reg .x2 (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx2]
  have h1x3 : d1.regs.get .x3 = c0Q := by
    rw [h1reg .x3 (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx3]
  have h1x8 : d1.regs.get .x8 = c0RodataBase := by
    rw [h1reg .x8 (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx8]
  have h1x9 : d1.regs.get .x9 = c0Mask16 := by
    rw [h1reg .x9 (by decide) (by decide)]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx9]
  let st4 := st3.set 8 (c0ZetaPtr 1)
  let st5 := st4.set 9 (c0ZetaPtr 2)
  let st6 := st5.set 10 (c0ZetaPtr 4)
  let st7 := st6.set 11 (c0PolyABase + BitVec.ofNat 32 (4 * 16))
  have hst4L : st4.length = 16 := by simp [st4, hst3L]
  have hst5L : st5.length = 16 := by simp [st5, hst4L]
  have hst6L : st6.length = 16 := by simp [st6, hst5L]
  have hst7L : st7.length = 16 := by simp [st7, hst6L]
  bct_step ⟨.ADDI .x12 .x8 (.int64 50)⟩
  rw [h1x8, show c0RodataBase + BitVec.setWidth 32 (Int64.toBitVec 50) = c0ZetaPtr 1 by decide]
  bct_step ⟨.ADDI .x11 .x9 (.int64 0)⟩; rw [h1x9]
  bct_step ⟨.SW .x12 ⟨.x2, .int64 32⟩⟩; rw [h1x2]
  refine words32_store32_2nd_cont 8 (by omega) (by omega) (by decide)
    (by decide) hdm1' fun m4 hm4 => ?_
  change m4 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
    Eq ((words32ToBytes st4).At c0StackBase) ⋆
    Eq ((words32ToBytes (nttPreBias polyA)).At c0PolyABase) ⋆ R at hm4
  bct_step ⟨.ADDI .x12 .x12 (.int64 2)⟩
  rw [show c0ZetaPtr 1 + 2#32 = c0ZetaPtr 2 by decide]
  bct_step ⟨.SW .x12 ⟨.x2, .int64 36⟩⟩; rw [h1x2]
  refine words32_store32_2nd_cont 9 (by omega) (by omega) (by decide) (by decide) hm4 fun m5 hm5 =>
    ?_
  change m5 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
    Eq ((words32ToBytes st5).At c0StackBase) ⋆
    Eq ((words32ToBytes (nttPreBias polyA)).At c0PolyABase) ⋆ R at hm5
  bct_step ⟨.ADDI .x12 .x12 (.int64 4)⟩
  rw [show c0ZetaPtr 2 + 4#32 = c0ZetaPtr 4 by decide]
  bct_step ⟨.SW .x12 ⟨.x2, .int64 40⟩⟩; rw [h1x2]
  refine words32_store32_2nd_cont 10 (by omega) (by omega) (by decide)
    (by decide) hm5 fun m6 hm6 => ?_
  change m6 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
    Eq ((words32ToBytes st6).At c0StackBase) ⋆
    Eq ((words32ToBytes (nttPreBias polyA)).At c0PolyABase) ⋆ R at hm6
  bct_step ⟨.ADDI .x10 .x2 (.int64 64)⟩
  rw [h1x2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
  bct_step ⟨.ADDI .x12 .x10 (.int64 64)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 64) = BitVec.ofNat 32 (4 * 16) by decide]
  bct_step ⟨.SW .x12 ⟨.x2, .int64 44⟩⟩; rw [h1x2]
  refine words32_store32_2nd_cont 11 (by omega) (by omega) (by decide)
    (by decide) hm6 fun m7 hm7 => ?_
  change m7 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
    Eq ((words32ToBytes st7).At c0StackBase) ⋆
    Eq ((words32ToBytes (nttPreBias polyA)).At c0PolyABase) ⋆ R at hm7
  refine eventually_trans _ _ _ _
    (ntt_p1_loop_ct _ st7 (nttPreBias polyA) R _ hst7L (nttPreBias_length _)
      (by simp [st7, st6, st5, st4]) (by simp [st7, st6, st5])
      (by simp [st7, st6]) (by simp [st7])
      (by simp [st7, st6, st5, st4, st3])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h1x2])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h1x3])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      hm7) ?_
  rintro ⟨⟨⟨r2, m2, c2⟩, _⟩, tr2⟩ ⟨rfl, hdm2, h2x2, h2x3, h2x11, htr2⟩
  dsimp only at hdm2 h2x2 h2x3 h2x11 htr2
  let st8 := st7.set 7 0x354#32
  let st9 := st8.set 8 (c0ZetaPtr 8)
  let st10 := st9.set 9 (c0ZetaPtr 16)
  let st11 := st10.set 10 (c0ZetaPtr 32)
  have hst8L : st8.length = 16 := by simp [st8, hst7L]
  have hst9L : st9.length = 16 := by simp [st9, hst8L]
  have hst10L : st10.length = 16 := by simp [st10, hst9L]
  have hst11L : st11.length = 16 := by simp [st11, hst10L]
  change m2 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st8).At c0StackBase) ⋆
      Eq ((words32ToBytes (nttPass1 (nttPreBias polyA))).At c0PolyABase) ⋆ R at hdm2
  bct_step ⟨.LW .x8 ⟨.x2, .int64 56⟩⟩
  rw [h2x2, words32_load32_2nd 14 (by omega) (by omega) (by decide) (by decide) hdm2,
    show st8[14]'(by omega) = c0RodataBase by simp [st8, st7, st6, st5, st4, st3, st2]]
  bct_step ⟨.ADDI .x12 .x8 (.int64 64)⟩
  rw [show c0RodataBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0ZetaPtr 8 by decide]
  bct_step ⟨.ADDI .x10 .x2 (.int64 64)⟩
  rw [h2x2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
  bct_step ⟨.SW .x12 ⟨.x2, .int64 32⟩⟩; rw [h2x2]
  refine words32_store32_2nd_cont 8 (by omega) (by omega) (by decide)
    (by decide) hdm2 fun m8 hm8 => ?_
  change m8 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st9).At c0StackBase) ⋆
      Eq ((words32ToBytes (nttPass1 (nttPreBias polyA))).At c0PolyABase) ⋆ R at hm8
  bct_step ⟨.ADDI .x12 .x8 (.int64 80)⟩
  rw [show c0RodataBase + BitVec.setWidth 32 (Int64.toBitVec 80) = c0ZetaPtr 16 by decide]
  bct_step ⟨.SW .x12 ⟨.x2, .int64 36⟩⟩; rw [h2x2]
  refine words32_store32_2nd_cont 9 (by omega) (by omega) (by decide) (by decide) hm8 fun m9 hm9 =>
    ?_
  change m9 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st10).At c0StackBase) ⋆
      Eq ((words32ToBytes (nttPass1 (nttPreBias polyA))).At c0PolyABase) ⋆ R at hm9
  bct_step ⟨.ADDI .x12 .x8 (.int64 112)⟩
  rw [show c0RodataBase + BitVec.setWidth 32 (Int64.toBitVec 112) = c0ZetaPtr 32 by decide]
  bct_step ⟨.SW .x12 ⟨.x2, .int64 40⟩⟩; rw [h2x2]
  refine words32_store32_2nd_cont 10 (by omega) (by omega) (by decide)
    (by decide) hm9 fun m10 hm10 => ?_
  change m10 =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st11).At c0StackBase) ⋆
      Eq ((words32ToBytes (nttPass1 (nttPreBias polyA))).At c0PolyABase) ⋆ R at hm10
  refine eventually_trans _ _ _ _
    (ntt_p2_loop_ct _ st11 (nttPass1 (nttPreBias polyA)) R _ hst11L (nttPass1_length _)
      (by simp [st11, st10, st9]) (by simp [st11, st10]) (by simp [st11])
      (by simp [st11, st10, st9, st8, st7, st6, st5, st4, st3])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2x2])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2x3])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2x11])
      hm10) ?_
  rintro ⟨⟨⟨r3, m3, c3⟩, _⟩, tr3⟩ ⟨rfl, ⟨stF, hFL, hFpre, hF12, hF14, hdm3⟩, h3x2, h3x3, h3x11,
    htr3⟩
  dsimp only at hdm3 h3x2 h3x3 h3x11 htr3
  have hF6 : stF[6]'(by omega) = ra := by
    rw [getElem_eq_getD_of_lt stF 6 0#32 (by omega), hFpre 6 (by decide),
      ← getElem_eq_getD_of_lt st11 6 0#32 (by omega)]
    simp [st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1]
  have hF12' : stF[12]'(by omega) = c0QInv :=
    (getElem_eq_getD_of_lt stF 12 0#32 (by omega)).trans hF12
  have hF14' : stF[14]'(by omega) = c0RodataBase := by
    rw [getElem_eq_getD_of_lt stF 14 0#32 (by omega), hF14,
      ← getElem_eq_getD_of_lt st11 14 0#32 (by omega)]
    simp [st11, st10, st9, st8, st7, st6, st5, st4, st3, st2]
  bct_step ⟨.LW .x8 ⟨.x2, .int64 56⟩⟩
  rw [h3x2, words32_load32_2nd 14 (by omega) (by omega) (by decide) (by decide) hdm3, hF14']
  bct_step ⟨.ADDI .x10 .x2 (.int64 64)⟩
  rw [h3x2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
  bct_step ⟨.ADDI .x4 .x8 (.int64 176)⟩
  rw [show c0RodataBase + BitVec.setWidth 32 (Int64.toBitVec 176) = c0ZetaPtr 64 by decide]
  bct_step ⟨.ADDI .x5 .x2 (.int64 576)⟩
  rw [h3x2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 576) = c0PolyABase +
    512#32 by decide]
  refine eventually_trans _ _ _ _
    (ntt_p3_loop_ct _ stF (nttPass2 (nttPass1 (nttPreBias polyA))) R _ hFL (nttPass2_length _) hF12'
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h3x2])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h3x3])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true])
      (by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true])
      (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h3x11])
      hdm3) ?_
  rintro ⟨⟨⟨r4, m4, c4⟩, _⟩, tr4⟩ ⟨rfl, hdm4, h4x2, h4x3, h4x11, htr4⟩
  dsimp only at hdm4 h4x2 h4x3 h4x11 htr4
  bct_step ⟨.LW .x8 ⟨.x2, .int64 56⟩⟩
  rw [h4x2, words32_load32_2nd 14 (by omega) (by omega) (by decide) (by decide) hdm4, hF14']
  bct_step ⟨.LW .x4 ⟨.x2, .int64 48⟩⟩
  rw [h4x2, words32_load32_2nd 12 (by omega) (by omega) (by decide) (by decide) hdm4, hF12']
  bct_step ⟨.ADD .x9 .x0 .x11⟩; rw [h4x11, BitVec.zero_add]
  bct_step ⟨.LW .x1 ⟨.x2, .int64 24⟩⟩
  rw [h4x2, words32_load32_2nd 6 (by omega) (by omega) (by decide) (by decide) hdm4, hF6]
  bct_step ⟨.JALR .x0 .x1 (.int64 0)⟩
  simp only [even_and_not1 ra heven, even_jalr_done ra heven, Kraken.Effects.All]
  refine .done _ ⟨rfl,
    ⟨stF, hFL, fun i hi => by
      rw [hFpre i (by omega), ← getElem_eq_getD_of_lt st11 i 0#32 (by omega),
        ← getElem_eq_getD_of_lt st i 0#32 (by omega)]
      simp [st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1,
        List.getElem_set_ne (by omega : 10 ≠ i), List.getElem_set_ne (by omega : 9 ≠ i),
        List.getElem_set_ne (by omega : 8 ≠ i), List.getElem_set_ne (by omega : 7 ≠ i),
        List.getElem_set_ne (by omega : 11 ≠ i), List.getElem_set_ne (by omega : 12 ≠ i),
        List.getElem_set_ne (by omega : 14 ≠ i), List.getElem_set_ne (by omega : 6 ≠ i)],
      hdm4⟩,
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4x2],
    by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h4x3],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true],
    by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true], ?_⟩
  rw [htr4, htr3, htr2, htr1]
  unfold nttPolyALeak
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    show BitVec.setWidth 32 (Int64.toBitVec 24) = 24#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 28) = 28#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 32) = 32#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 36) = 36#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 40) = 40#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 44) = 44#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 48) = 48#32 by decide,
    show BitVec.setWidth 32 (Int64.toBitVec 56) = 56#32 by decide]

/-- **End-to-End `.L_ntt_poly_a` Reference Equivalence:**
for any 256-coeff polynomial `f` with `∀ c ∈ f, c ≤ 3332`, `.L_ntt_poly_a` produces a packed
buffer whose unpacked coefficients lie in `[7, 49931]` and match `BoringSsl.Ref.MlKem768.ntt f`
modulo `3329`, with fixed secret-independent `CtProfile.bao1x` leakage `nttPolyALeak ra`. -/
theorem ntt_poly_a_matches_ref (d : MachineData 32) (st : List (BitVec 32)) (f : Poly)
    (ra : BitVec 32) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hstLen : st.length = 16) (hfLen : f.length = 256) (hbnd : ∀ c ∈ f, c ≤ 3332)
    (heven : ra.getLsbD 0 = false)
    (hx1 : d.regs.get .x1 = ra) (hx2 : d.regs.get .x2 = c0StackBase)
    (hx3 : d.regs.get .x3 = c0Q) (hx4 : d.regs.get .x4 = c0QInv)
    (hx8 : d.regs.get .x8 = c0RodataBase) (hx9 : d.regs.get .x9 = c0Mask16)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes (u16PolyToWords f)).At c0PolyABase) ⋆ R) :
    let outW := fwNttWords (u16PolyToWords f)
    (wordsToU16Poly outW).length = 256 ∧
    (∀ c ∈ wordsToU16Poly outW, 7 ≤ c ∧ c ≤ 49931) ∧
    (wordsToU16Poly outW).map (· % mlkemQ) = ntt f ∧
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0NttFullBytes 0x1f0#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ stF : List (BitVec 32), stF.length = 16 ∧
          (∀ i < 6, stF.getD i 0#32 = st.getD i 0#32) ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes stF).At c0StackBase) ⋆
            Eq ((words32ToBytes outW).At c0PolyABase) ⋆ R)) ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x4 = c0QInv ∧ st'.ms.data.regs.get .x8 = c0RodataBase ∧
        st'.ms.data.regs.get .x9 = c0Mask16 ∧
        st'.leak = k₀ ++ nttPolyALeak ra)
      ⟨⟨d, Int64.ofNat 0x2fc⟩, k₀⟩ :=
  have ⟨h1, h2, h3⟩ := fwNttWords_eq_ntt f hfLen hbnd
  ⟨h1, h2, h3, ntt_poly_a_ct_spec d st (u16PolyToWords f) ra R k₀ hstLen
    (by rw [u16PolyToWords_length, hfLen]) heven hx1 hx2 hx3 hx4 hx8 hx9 hmem⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
