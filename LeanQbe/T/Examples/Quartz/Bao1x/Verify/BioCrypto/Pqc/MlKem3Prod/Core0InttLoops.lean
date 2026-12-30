/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0InttMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0NttP12
import Kraken.RISCV.Regs

/-!
# Core 0 `.L_intt_1c` Pre-Reduction, SWAR GS Layers, & Mid-Reduce (`MlKem3Prod.Core0InttLoops`)

Verifies the first three loop phases of `.L_intt_1c` (`0x44c..0x5a8`) on
`Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`), `KrakenKit.ByteCtStep`, and `Kraken.tailrec_loop`.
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

/-! ## 1. Sub-Image `[0x44c, 0x5a8)` & Constant-Time Leakage Traces -/

abbrev c0InttBytes : ByteArray := c0Subr 0x44c 0x5a8

theorem c0InttBytes_sub : SubImageAt c0TextBytes c0InttBytes 0#32 0x44c#32 :=
  c0Subr_subImageAt 0x44c 0x5a8 (by decide) (by decide)

def inttPreIterLeak (i : Nat) : LeakTrace 32 :=
  let a := c0PolyABase + BitVec.ofNat 32 (4 * i)
  [ .fetch 0x45c#32 4, .load a .W32, .fetch 0x460#32 4, .fetch 0x464#32 4
  , .fetch 0x468#32 4, .fetch 0x46c#32 4, .fetch 0x470#32 4, .fetch 0x474#32 4
  , .fetch 0x478#32 2, .fetch 0x47a#32 2, .fetch 0x47c#32 2, .store a .W32
  , .fetch 0x47e#32 2, .fetch 0x480#32 4, .branch (i + 1 != 128) ]

def inttGsIterLeak (offW blk j : Nat) : LeakTrace 32 :=
  let a := c0PolyABase + BitVec.ofNat 32 (4 * (blk * (2 * offW) + j))
  let b := c0PolyABase + BitVec.ofNat 32 (4 * (blk * (2 * offW) + offW + j))
  [ .fetch 0x4b0#32 2, .load a .W32, .fetch 0x4b2#32 2, .load b .W32
  , .fetch 0x4b4#32 4, .fetch 0x4b8#32 4, .fetch 0x4bc#32 2
  , .fetch 0x4be#32 2, .store a .W32, .fetch 0x4c0#32 4, .fetch 0x4c4#32 4
  , .fetch 0x4c8#32 4, .fetch 0x4cc#32 4, .fetch 0x4d0#32 4, .fetch 0x4d4#32 4
  , .fetch 0x4d8#32 4, .fetch 0x4dc#32 2, .fetch 0x4de#32 2, .store b .W32
  , .fetch 0x4e0#32 2, .fetch 0x4e2#32 2, .fetch 0x4e4#32 4, .branch (j + 1 != offW) ]

def inttGsBlkLeak (step offW blk : Nat) : LeakTrace 32 :=
  [ .fetch 0x4a0#32 4, .load (c0ZetaPtr (2 * step - 1 - blk)) .W16
  , .fetch 0x4a4#32 4, .fetch 0x4a8#32 4, .fetch 0x4ac#32 2, .fetch 0x4ae#32 2 ] ++
  ((List.range offW).map (inttGsIterLeak offW blk)).flatten ++
  [ .fetch 0x4e8#32 4, .fetch 0x4ec#32 4, .branch (blk + 1 != step) ]

def inttGsLayerLeak (step offW : Nat) : LeakTrace 32 :=
  [ .fetch 0x498#32 4, .fetch 0x49c#32 4 ] ++
  ((List.range step).map (inttGsBlkLeak step offW)).flatten

def inttMid8WordLeak (b w : Nat) : LeakTrace 32 :=
  let a := c0PolyABase + BitVec.ofNat 32 (4 * (16 * b + w))
  [ .fetch 0x508#32 4, .load a .W32, .fetch 0x50c#32 4, .fetch 0x510#32 4
  , .fetch 0x514#32 4, .fetch 0x518#32 4, .fetch 0x51c#32 4, .fetch 0x520#32 4
  , .fetch 0x524#32 2, .fetch 0x526#32 2, .fetch 0x528#32 2, .store a .W32
  , .fetch 0x52a#32 2, .fetch 0x52c#32 4, .fetch 0x530#32 4, .branch (w == 0) ]

def inttMid8BlkLeak (b : Nat) : LeakTrace 32 :=
  inttMid8WordLeak b 0 ++ inttMid8WordLeak b 1 ++
  [ .fetch 0x534#32 4, .fetch 0x538#32 4, .branch (b + 1 != 8) ]

def inttMid8FullLeak : LeakTrace 32 :=
  [ .fetch 0x4fc#32 2, .fetch 0x4fe#32 2, .load (c0StackBase + 56#32) .W32
  , .fetch 0x500#32 2, .load (c0RodataBase + 8#32) .W32
  , .fetch 0x502#32 2, .fetch 0x504#32 4 ] ++
  ((List.range 8).map inttMid8BlkLeak).flatten ++
  [ .fetch 0x53c#32 4, .fetch 0x540#32 4, .fetch 0x544#32 4 ]

def inttL6IterLeak (j : Nat) : LeakTrace 32 :=
  let a := c0PolyABase + BitVec.ofNat 32 (2 * j)
  [ .fetch 0x56c#32 4, .load a .W16, .fetch 0x570#32 4, .load (a + 256#32) .W16
  , .fetch 0x574#32 4, .fetch 0x578#32 4, .fetch 0x57c#32 4, .fetch 0x580#32 4
  , .fetch 0x584#32 4, .fetch 0x588#32 4, .fetch 0x58c#32 4
  , .fetch 0x590#32 4, .store a .W16, .fetch 0x594#32 4, .store (a + 256#32) .W16
  , .fetch 0x598#32 4, .fetch 0x59c#32 4, .branch (j + 1 != 128) ]

def intt1cLeak (ra : BitVec 32) : LeakTrace 32 :=
  let skipMid (cont : Bool) : LeakTrace 32 :=
    [ .fetch 0x4f0#32 4, .fetch 0x4f4#32 4, .fetch 0x4f8#32 4, .branch true
    , .fetch 0x548#32 4, .fetch 0x54c#32 4, .fetch 0x550#32 4, .branch cont ]
  [ .fetch 0x44c#32 4, .store (c0StackBase + 56#32) .W32
  , .fetch 0x450#32 2, .store (c0StackBase + 48#32) .W32
  , .fetch 0x452#32 2, .fetch 0x454#32 4
  , .fetch 0x458#32 4, .load (c0RodataBase + 8#32) .W32 ] ++
  ((List.range 128).map inttPreIterLeak).flatten ++
  [ .fetch 0x484#32 4, .fetch 0x488#32 2, .fetch 0x48a#32 2, .fetch 0x48c#32 2
  , .fetch 0x48e#32 2, .fetch 0x490#32 4, .fetch 0x494#32 4 ] ++
  inttGsLayerLeak 64 1 ++ skipMid true ++
  inttGsLayerLeak 32 2 ++ skipMid true ++
  inttGsLayerLeak 16 4 ++ skipMid true ++
  inttGsLayerLeak 8 8 ++
  [ .fetch 0x4f0#32 4, .fetch 0x4f4#32 4, .fetch 0x4f8#32 4, .branch false ] ++
  inttMid8FullLeak ++
  [ .fetch 0x548#32 4, .fetch 0x54c#32 4, .fetch 0x550#32 4, .branch true ] ++
  inttGsLayerLeak 4 16 ++ skipMid true ++
  inttGsLayerLeak 2 32 ++ skipMid false ++
  [ .fetch 0x554#32 4, .load (c0StackBase + 56#32) .W32
  , .fetch 0x558#32 4, .load (c0RodataBase + 16#32) .W32
  , .fetch 0x55c#32 4, .load (c0RodataBase + 24#32) .W32
  , .fetch 0x560#32 4, .fetch 0x564#32 4, .fetch 0x568#32 4 ] ++
  ((List.range 128).map inttL6IterLeak).flatten ++
  [ .fetch 0x5a0#32 2, .load (c0StackBase + 56#32) .W32
  , .fetch 0x5a2#32 2, .load (c0StackBase + 48#32) .W32
  , .fetch 0x5a4#32 2, .fetch 0x5a6#32 2, .jalr ra ]

/-! ## 2. Separation-Frame, Bias-Word, & Address Helpers -/

theorem sep3_unpull {A B C R : Mem 32 → Prop} {m : Mem 32}
    (h : (C ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by ecancel

theorem sep3_pull_to_2nd {A B C R : Mem 32 → Prop} {m : Mem 32}
    (h : (C ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ C ⋆ (B ⋆ R)) m := by ecancel

theorem sep3_swap23 {A B C R : Mem 32 → Prop} {m : Mem 32}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (A ⋆ C ⋆ (B ⋆ R)) m := by ecancel

theorem sep3_unswap23 {A B C R : Mem 32 → Prop} {m : Mem 32}
    (h : (A ⋆ C ⋆ (B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by ecancel

theorem sep2_swap {A B R : Mem 32 → Prop} {m : Mem 32}
    (h : (A ⋆ B ⋆ R) m) : (B ⋆ (A ⋆ R)) m := by ecancel

theorem sep2_unswap {A B R : Mem 32 → Prop} {m : Mem 32}
    (h : (B ⋆ (A ⋆ R)) m) : (A ⋆ B ⋆ R) m := by ecancel

theorem swarBiasWord_one : (c0Q <<< 16) ||| c0Q = swarBiasWord 1 := by decide
theorem swarBiasWord_four : ((c0Q <<< 16) ||| c0Q) <<< 2 = swarBiasWord 4 := by decide
theorem swarBiasWord_shl1_1 : swarBiasWord 1 <<< 1 = swarBiasWord 2 := by decide
theorem swarBiasWord_shl1_2 : swarBiasWord 2 <<< 1 = swarBiasWord 4 := by decide
theorem swarBiasWord_shl1_4 : swarBiasWord 4 <<< 1 = swarBiasWord 8 := by decide

theorem c0ZetaPtr_sub1 (k : Nat) (hk : 1 ≤ k) :
    c0ZetaPtr k + BitVec.setWidth 32 (Int64.toBitVec (-2)) = c0ZetaPtr (k - 1) := by
  have hneg : BitVec.setWidth 32 (Int64.toBitVec (-2)) = -(2#32) := by decide
  rw [hneg]
  unfold c0ZetaPtr
  rw [show 48 + 2 * k = 48 + 2 * (k - 1) + 2 by omega, BitVec.ofNat_add, BitVec.add_assoc,
    BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

local macro "rf_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
    not_false_eq_true])

local macro "r5 " h:ident r:term:max : term =>
  `($h $r (by decide) (by decide) (by decide) (by decide) (by decide))

local macro "r6 " h:ident r:term:max : term =>
  `($h $r (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-! ## 3. Pre-Reduction Loop `.L_i1_pre` (`0x45c..0x484`) -/

private def preRedPartial (poly : List (BitVec 32)) (k : Nat) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    if idx < k then swarPlantard32 (poly.getD idx 0#32) c0ZOne else poly.getD idx 0#32

private theorem intt_pre_iter_ct (d : MachineData 32) (poly : List (BitVec 32)) (i : Nat)
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hp : poly.length = 128) (hi : i < 128)
    (hx3 : d.regs.get .x3 = c0Q) (hx9 : d.regs.get .x9 = c0Mask16)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * i))
    (hx11 : d.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (4 * 128))
    (hx27 : d.regs.get .x27 = c0ZOne)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes poly).At c0PolyABase) ⋆ R) :
    let w' := swarPlantard32 (poly[i]'(by omega)) c0ZOne
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0InttBytes 0x44c#32)
      (fun st' =>
        st'.ms.pc = (if (i + 1 != 128) then Int64.ofNat 0x45c else Int64.ofNat 0x484) ∧
        (st'.ms.data.dmem =⋆ Eq ((words32ToBytes (poly.set i w')).At c0PolyABase) ⋆ R) ∧
        (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → st'.ms.data.regs.get r = d.regs.get r) ∧
        st'.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (i + 1)) ∧
        st'.leak = k₀ ++ inttPreIterLeak i)
      ⟨⟨d, Int64.ofNat 0x45c⟩, k₀⟩ := by
  bct_step ⟨.LW .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10, words32_load32_sep (ws := poly) (base := c0PolyABase) (i := i)
    (by omega) (by omega) rfl (c0PolyA_aligned i (by omega)) hmem]
  bct_step ⟨.AND .x13 .x12 .x9⟩
  rw [hx9]
  bct_step ⟨.SRLI .x12 .x12 16⟩
  bct_step ⟨.MUL .x13 .x13 .x27⟩
  rw [hx27]
  bct_step ⟨.MUL .x12 .x12 .x27⟩
  rw [hx27]
  bct_step ⟨.MULHU .x13 .x13 .x3⟩
  rw [hx3]
  bct_step ⟨.MULHU .x12 .x12 .x3⟩
  rw [hx3]
  bct_step ⟨.SLLI .x12 .x12 16⟩
  bct_step ⟨.OR .x12 .x12 .x13⟩
  rw [swarPlantard32_eq_bv (poly[i]'(by omega)) c0ZOne]
  bct_step ⟨.SW .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10]
  refine words32_store32_sep_cont (ws := poly) (base := c0PolyABase) (i := i)
    (by omega) (by omega) rfl (c0PolyA_aligned i (by omega)) hmem fun dm1 hdm1 => ?_
  bct_step ⟨.ADDI .x10 .x10 (.int64 4)⟩
  rw [hx10, c0PolyA_off_bv i 1 4#32 (by decide)]
  bct_step ⟨.BNE .x10 .x11 (.int64 (-36))⟩
  rw [hx11,
    bne_polyA_eq (i + 1) 128 (by omega) (by decide)]
  cases hmore : (i + 1 != 128) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] <;>
    (try bct_jmp 0x480 0x484 (-36) 0x45c) <;>
    exact .done _ ⟨rfl, hdm1,
      fun r h10 h12 h13 => by
        dsimp only
        repeat first | rw [RegFile.get_set_of_ne _ (Ne.symm h10)]
                     | rw [RegFile.get_set_of_ne _ (Ne.symm h12)]
                     | rw [RegFile.get_set_of_ne _ (Ne.symm h13)],
      by rf_simp,
      by simp only [inttPreIterLeak, hmore, List.append_assoc, List.cons_append, List.nil_append]⟩

theorem intt_pre_loop_ct (d : MachineData 32) (poly : List (BitVec 32))
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hp : poly.length = 128)
    (hx3 : d.regs.get .x3 = c0Q) (hx9 : d.regs.get .x9 = c0Mask16)
    (hx10 : d.regs.get .x10 = c0PolyABase) (hx11 : d.regs.get .x11 = c0PolyABase + 512#32)
    (hx27 : d.regs.get .x27 = c0ZOne)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes poly).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0InttBytes 0x44c#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x484 ∧
        (st'.ms.data.dmem =⋆ Eq ((words32ToBytes (inttPreRed poly)).At c0PolyABase) ⋆ R) ∧
        (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → st'.ms.data.regs.get r = d.regs.get r) ∧
        st'.leak = k₀ ++ ((List.range 128).map inttPreIterLeak).flatten)
      ⟨⟨d, Int64.ofNat 0x45c⟩, k₀⟩ := by
  let onLoop (rem : Nat) (stS : MachineStateCT 32) : Prop :=
    rem ≤ 128 ∧ 0 < rem ∧ stS.ms.pc = Int64.ofNat 0x45c ∧
    (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → stS.ms.data.regs.get r = d.regs.get r) ∧
    stS.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (128 - rem)) ∧
    (stS.ms.data.dmem =⋆ Eq ((words32ToBytes (preRedPartial poly (128 - rem))).At c0PolyABase) ⋆
      R) ∧
    stS.leak = k₀ ++ ((List.range (128 - rem)).map inttPreIterLeak).flatten
  let onExit (_ : Nat) (stS : MachineStateCT 32) : Prop :=
    stS.ms.pc = Int64.ofNat 0x484 ∧
    (stS.ms.data.dmem =⋆ Eq ((words32ToBytes (inttPreRed poly)).At c0PolyABase) ⋆ R) ∧
    (∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → stS.ms.data.regs.get r = d.regs.get r) ∧
    stS.leak = k₀ ++ ((List.range 128).map inttPreIterLeak).flatten
  refine tailrec_loop onLoop onExit (· < ·) Nat.lt_wfRel.wf 128 ?_ ?_ fun _ h => h
  · have hz : preRedPartial poly 0 = poly := by
      apply List.ext_getElem (by simp [preRedPartial, hp])
      intro idx hi _
      simp only [preRedPartial, List.length_map, List.length_range] at hi
      simp [preRedPartial, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : idx < poly.length)]
    exact ⟨Nat.le_refl _, by decide, rfl, fun _ _ _ _ => rfl, by simpa using hx10,
      by simpa [hz] using hmem, by simp⟩
  · intro rem ⟨⟨ds, pc⟩, tr⟩ ⟨hremLe, hremPos, hpc, hreg, hs10, hdm, htr⟩
    subst hpc
    dsimp only at hreg hs10 hdm htr
    let i := 128 - rem
    have hi : i < 128 := by omega
    have hcurLen : (preRedPartial poly i).length = 128 := by simp [preRedPartial]
    refine eventually_weaken _ _ _ _ ?_
      (intt_pre_iter_ct ds (preRedPartial poly i) i R tr hcurLen hi
        (by rw [hreg .x3 (by decide) (by decide) (by decide), hx3])
        (by rw [hreg .x9 (by decide) (by decide) (by decide), hx9])
        hs10 (by rw [hreg .x11 (by decide) (by decide) (by decide), hx11])
        (by rw [hreg .x27 (by decide) (by decide) (by decide), hx27]) hdm)
    rintro st' ⟨hpc', hdm', hreg', hx10', htr'⟩
    have hpolyEq : (preRedPartial poly i).set i
        (swarPlantard32 ((preRedPartial poly i)[i]'(by omega)) c0ZOne) =
        preRedPartial poly (i + 1) := by
      apply List.ext_getElem (by simp [preRedPartial])
      intro idx hj _
      simp only [List.length_set, hcurLen] at hj
      by_cases he : idx = i
      · subst he
        rw [List.getElem_set_self (by omega)]
        simp [preRedPartial]
      · rw [List.getElem_set_ne (Ne.symm he)]
        simp only [preRedPartial, List.getElem_map, List.getElem_range]
        simp [show idx < i ↔ idx < i + 1 by omega]
    rw [hpolyEq] at hdm'
    have hregAll : ∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → st'.ms.data.regs.get r = d.regs.get r :=
      fun r h1 h2 h3 => (hreg' r h1 h2 h3).trans (hreg r h1 h2 h3)
    have htrApp : st'.leak = k₀ ++ ((List.range (i + 1)).map inttPreIterLeak).flatten := by
      rw [htr', htr, List.range_succ, List.map_append, List.flatten_append]
      simp only [List.map_singleton, List.flatten_singleton, List.append_assoc]
      rfl
    by_cases hmore : (i + 1 != 128) = true
    · have hne := bne_iff_ne.mp hmore
      have hi1 : 128 - (rem - 1) = i + 1 := by omega
      rw [ite_eq_left hmore] at hpc'
      refine .loop (rem - 1) ⟨by omega, by omega, hpc', hregAll, by rwa [hi1], by rwa [hi1],
        by rwa [hi1]⟩ (by omega) fun _ h => h
    · have hi128 : i + 1 = 128 := by
        have : ¬(i + 1 ≠ 128) := fun h => hmore (bne_iff_ne.mpr h)
        omega
      have hp128 : preRedPartial poly 128 = inttPreRed poly := by
        apply List.ext_getElem (by simp [preRedPartial, inttPreRed])
        intro idx hi _
        simp only [preRedPartial, List.length_map, List.length_range] at hi
        simp [preRedPartial, inttPreRed, hi]
      rw [ite_eq_right hmore] at hpc'
      exact .break ⟨hpc', by rwa [hi128, hp128] at hdm', hregAll, by rwa [hi128] at htrApp⟩

/-! ## 4. Generic SWAR GS Layer `.L_i1_len` (`0x498..0x4f0`) -/

private def gsPartial (ws : List (BitVec 32)) (step offW biasK blk j : Nat) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    let b := idx / (2 * offW)
    let p := idx % (2 * offW)
    let pos := if p < offW then p else p - offW
    if b < blk ∨ (b = blk ∧ pos < j) then
      (swarGsLayer ws step offW biasK).getD idx 0#32
    else ws.getD idx 0#32

private theorem intt_gs_j_iter_ct (d : MachineData 32) (poly : List (BitVec 32))
    (offW blk j biasK : Nat) (zu : BitVec 32) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hp : poly.length = 128) (hoff : 0 < offW) (hj : j < offW)
    (hblk : blk * (2 * offW) + 2 * offW ≤ 128)
    (hx3 : d.regs.get .x3 = c0Q) (hx7 : d.regs.get .x7 =
      c0PolyABase + BitVec.ofNat 32 (4 * (blk * (2 * offW) + offW)))
    (hx8 : d.regs.get .x8 = swarBiasWord biasK)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (blk * (2 * offW) + j)))
    (hx11 : d.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (4 * (blk * (2 * offW) + offW + j)))
    (hx26 : d.regs.get .x26 = c0Mask16) (hx27 : d.regs.get .x27 = zu)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes poly).At c0PolyABase) ⋆ R) :
    let i0 := blk * (2 * offW) + j
    let i1 := blk * (2 * offW) + offW + j
    let bf := swarGsBfly (poly[i0]'(by omega)) (poly[i1]'(by omega)) (swarBiasWord biasK) zu
    let poly' := (poly.set i0 bf.1).set i1 bf.2
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0InttBytes 0x44c#32)
      (fun st' =>
        st'.ms.pc = (if (j + 1 != offW) then Int64.ofNat 0x4b0 else Int64.ofNat 0x4e8) ∧
        (st'.ms.data.dmem =⋆ Eq ((words32ToBytes poly').At c0PolyABase) ⋆ R) ∧
        (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
          st'.ms.data.regs.get r = d.regs.get r) ∧
        st'.ms.data.regs.get .x10 =
          c0PolyABase + BitVec.ofNat 32 (4 * (blk * (2 * offW) + (j + 1))) ∧
        st'.ms.data.regs.get .x11 =
          c0PolyABase + BitVec.ofNat 32 (4 * (blk * (2 * offW) + offW + (j + 1))) ∧
        st'.leak = k₀ ++ inttGsIterLeak offW blk j)
      ⟨⟨d, Int64.ofNat 0x4b0⟩, k₀⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx3 hx7 hx8 hx10 hx11 hx26 hx27 hmem
  let i0 := blk * (2 * offW) + j
  let i1 := blk * (2 * offW) + offW + j
  let a := poly[i0]'(by omega)
  let b := poly[i1]'(by omega)
  let p1 := poly.set i0 (a + b)
  have hp1 : p1.length = 128 := by simp [p1, hp]
  bct_step ⟨.LW .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10, words32_load32_sep (ws := poly) (base := c0PolyABase) (i := i0)
    (by omega) (by omega) rfl (c0PolyA_aligned i0 (by omega)) hmem]
  bct_step ⟨.LW .x13 ⟨.x11, .int64 0⟩⟩
  rw [hx11, words32_load32_sep (ws := poly) (base := c0PolyABase) (i := i1)
    (by omega) (by omega) rfl (c0PolyA_aligned i1 (by omega)) hmem]
  bct_step ⟨.ADD .x14 .x13 .x8⟩
  rw [hx8]
  bct_step ⟨.SUB .x14 .x14 .x12⟩
  bct_step ⟨.ADD .x12 .x12 .x13⟩
  bct_step ⟨.SW .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10]
  refine words32_store32_sep_cont (ws := poly) (base := c0PolyABase) (i := i0)
    (by omega) (by omega) rfl (c0PolyA_aligned i0 (by omega)) hmem fun m1 hm1 => ?_
  change m1 =⋆ Eq ((words32ToBytes p1).At c0PolyABase) ⋆ R at hm1
  bct_step ⟨.SRLI .x13 .x14 16⟩
  bct_step ⟨.AND .x15 .x14 .x26⟩
  rw [hx26]
  bct_step ⟨.MUL .x13 .x13 .x27⟩
  rw [hx27]
  bct_step ⟨.MUL .x15 .x15 .x27⟩
  rw [hx27]
  bct_step ⟨.MULHU .x13 .x13 .x3⟩
  rw [hx3]
  bct_step ⟨.MULHU .x15 .x15 .x3⟩
  rw [hx3]
  bct_step ⟨.SLLI .x13 .x13 16⟩
  bct_step ⟨.OR .x13 .x13 .x15⟩
  rw [swarPlantard32_eq_bv (b + swarBiasWord biasK - a) zu]
  bct_step ⟨.SW .x13 ⟨.x11, .int64 0⟩⟩
  rw [hx11]
  refine words32_store32_sep_cont (ws := p1) (base := c0PolyABase) (i := i1)
    (by omega) (by omega) rfl (c0PolyA_aligned i1 (by omega)) hm1 fun m2 hm2 => ?_
  bct_step ⟨.ADDI .x10 .x10 (.int64 4)⟩
  rw [hx10, c0PolyA_off_bv i0 1 4#32 (by decide), show i0 + 1 = blk * (2 * offW) + (j + 1) by omega]
  bct_step ⟨.ADDI .x11 .x11 (.int64 4)⟩
  rw [hx11, c0PolyA_off_bv i1 1 4#32 (by decide),
    show i1 + 1 = blk * (2 * offW) + offW + (j + 1) by omega]
  bct_step ⟨.BNE .x10 .x7 (.int64 (-52))⟩
  rw [hx7,
    bne_polyA_eq (blk * (2 * offW) + (j + 1)) (blk * (2 * offW) + offW) (by omega) (by omega),
    show (blk * (2 * offW) + (j + 1) != blk * (2 * offW) + offW) = (j + 1 != offW) by
      by_cases h : j + 1 = offW
      · simp [h]
      · rw [bne_iff_ne.mpr (by omega), bne_iff_ne.mpr h]]
  cases hmore : (j + 1 != offW) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] <;>
    (try bct_jmp 0x4e4 0x4e8 (-52) 0x4b0) <;>
    exact .done _ ⟨rfl, hm2,
      fun r h10 h11 h12 h13 h14 h15 => by
        dsimp only
        repeat first | rw [RegFile.get_set_of_ne _ (Ne.symm h10)]
                     | rw [RegFile.get_set_of_ne _ (Ne.symm h11)]
                     | rw [RegFile.get_set_of_ne _ (Ne.symm h12)]
                     | rw [RegFile.get_set_of_ne _ (Ne.symm h13)]
                     | rw [RegFile.get_set_of_ne _ (Ne.symm h14)]
                     | rw [RegFile.get_set_of_ne _ (Ne.symm h15)],
      by rf_simp, by rf_simp,
      by simp only [inttGsIterLeak, hmore, List.append_assoc, List.cons_append, List.nil_append]⟩

private theorem intt_gs_j_loop_ct (d : MachineData 32) (ws : List (BitVec 32))
    (step offW biasK blk : Nat) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (_hws : ws.length = 128) (hso : step * offW = 64) (hblk : blk < step)
    (hx3 : d.regs.get .x3 = c0Q)
    (hx7 : d.regs.get .x7 = c0PolyABase + BitVec.ofNat 32 (4 * (blk * (2 * offW) + offW)))
    (hx8 : d.regs.get .x8 = swarBiasWord biasK)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (blk * (2 * offW))))
    (hx11 : d.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (4 * (blk * (2 * offW) + offW)))
    (hx26 : d.regs.get .x26 = c0Mask16) (hx27 : d.regs.get .x27 = zZu (2 * step - 1 - blk))
    (hmem : d.dmem =⋆ Eq ((words32ToBytes (gsPartial ws step offW biasK blk 0)).At c0PolyABase) ⋆
      R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0InttBytes 0x44c#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x4e8 ∧
        (st'.ms.data.dmem =⋆
          Eq ((words32ToBytes (gsPartial ws step offW biasK (blk + 1) 0)).At c0PolyABase) ⋆ R) ∧
        (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
          st'.ms.data.regs.get r = d.regs.get r) ∧
        st'.ms.data.regs.get .x11 =
          c0PolyABase + BitVec.ofNat 32 (4 * ((blk + 1) * (2 * offW))) ∧
        st'.leak = k₀ ++ ((List.range offW).map (inttGsIterLeak offW blk)).flatten)
      ⟨⟨d, Int64.ofNat 0x4b0⟩, k₀⟩ := by
  have hoff : 0 < offW := Nat.pos_of_ne_zero fun h => by
    subst h
    simp at hso
  have hblkBound : blk * (2 * offW) + 2 * offW ≤ 128 := by
    have h1 : (blk + 1) * offW ≤ step * offW := Nat.mul_le_mul_right offW hblk
    rw [hso, Nat.add_mul, Nat.one_mul] at h1
    rw [show blk * (2 * offW) = 2 * (blk * offW) by rw [← Nat.mul_assoc, Nat.mul_comm blk 2,
      Nat.mul_assoc]]
    omega
  let onLoop (rem : Nat) (stS : MachineStateCT 32) : Prop :=
    rem ≤ offW ∧ 0 < rem ∧ stS.ms.pc = Int64.ofNat 0x4b0 ∧
    (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      stS.ms.data.regs.get r = d.regs.get r) ∧
    stS.ms.data.regs.get .x10 =
      c0PolyABase + BitVec.ofNat 32 (4 * (blk * (2 * offW) + (offW - rem))) ∧
    stS.ms.data.regs.get .x11 =
      c0PolyABase + BitVec.ofNat 32 (4 * (blk * (2 * offW) + offW + (offW - rem))) ∧
    (stS.ms.data.dmem =⋆
      Eq ((words32ToBytes (gsPartial ws step offW biasK blk (offW - rem))).At c0PolyABase) ⋆ R) ∧
    stS.leak = k₀ ++ ((List.range (offW - rem)).map (inttGsIterLeak offW blk)).flatten
  let onExit (_ : Nat) (stS : MachineStateCT 32) : Prop :=
    stS.ms.pc = Int64.ofNat 0x4e8 ∧
    (stS.ms.data.dmem =⋆
      Eq ((words32ToBytes (gsPartial ws step offW biasK (blk + 1) 0)).At c0PolyABase) ⋆ R) ∧
    (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      stS.ms.data.regs.get r = d.regs.get r) ∧
    stS.ms.data.regs.get .x11 = c0PolyABase + BitVec.ofNat 32 (4 * ((blk + 1) * (2 * offW))) ∧
    stS.leak = k₀ ++ ((List.range offW).map (inttGsIterLeak offW blk)).flatten
  refine tailrec_loop onLoop onExit (· < ·) Nat.lt_wfRel.wf offW ?_ ?_ fun _ h => h
  · exact ⟨Nat.le_refl _, hoff, rfl, fun _ _ _ _ _ _ _ => rfl, by simpa using hx10,
      by simpa using hx11, by simpa using hmem, by simp⟩
  · intro rem ⟨⟨ds, pc⟩, tr⟩ ⟨hremLe, hremPos, hpc, hreg, hs10, hs11, hdm, htr⟩
    subst hpc
    dsimp only at hreg hs10 hs11 hdm htr
    let j := offW - rem
    have hj : j < offW := by omega
    let cur := gsPartial ws step offW biasK blk j
    have hcurLen : cur.length = 128 := by simp [cur, gsPartial]
    let i0 := blk * (2 * offW) + j
    let i1 := blk * (2 * offW) + offW + j
    let zu := zZu (2 * step - 1 - blk)
    let bf := swarGsBfly (cur[i0]'(by omega)) (cur[i1]'(by omega)) (swarBiasWord biasK) zu
    refine eventually_weaken _ _ _ _ ?_
      (intt_gs_j_iter_ct ds cur offW blk j biasK zu R tr hcurLen hoff hj hblkBound
        ((r6 hreg .x3).trans hx3) ((r6 hreg .x7).trans hx7) ((r6 hreg .x8).trans hx8)
        hs10 hs11 ((r6 hreg .x26).trans hx26) ((r6 hreg .x27).trans hx27) hdm)
    rintro st' ⟨hpc', hdm', hreg', hx10', hx11', htr'⟩
    have hdiv0 : i0 / (2 * offW) = blk := by
      rw [show i0 = j + blk * (2 * offW) by omega, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod0 : i0 % (2 * offW) = j := by
      rw [show i0 = j + blk * (2 * offW) by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    have hdiv1 : i1 / (2 * offW) = blk := by
      rw [show i1 = (offW + j) + blk * (2 * offW) by omega, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod1 : i1 % (2 * offW) = offW + j := by
      rw [show i1 = (offW + j) + blk * (2 * offW) by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    have hcurRead0 : cur[i0]'(by omega) = ws.getD i0 0#32 := by
      simp [cur, gsPartial, hdiv0, hmod0, hj]
    have hcurRead1 : cur[i1]'(by omega) = ws.getD i1 0#32 := by
      simp [cur, gsPartial, hdiv1, hmod1, show ¬(offW + j < offW) by omega]
    have hpolyEq : (cur.set i0 bf.1).set i1 bf.2 = gsPartial ws step offW biasK blk (j + 1) := by
      apply List.ext_getElem (by simp [cur, gsPartial])
      intro idx hidx _
      simp only [List.length_set, hcurLen] at hidx
      by_cases h1 : idx = i1
      · subst h1
        rw [List.getElem_set_self (by omega)]
        simp only [gsPartial, List.getElem_map, List.getElem_range, hdiv1, hmod1,
          show ¬(offW + j < offW) by omega, ↓reduceIte, show offW + j - offW = j by omega,
          show j < j + 1 by omega, and_self, or_true]
        rw [← getElem_eq_getD_of_lt (swarGsLayer ws step offW biasK) i1 0#32
          (by simp [swarGsLayer]; omega)]
        simp only [swarGsLayer, List.getElem_map, List.getElem_range, hdiv1, hmod1,
          show ¬(offW + j < offW) by omega, ↓reduceIte, show i1 - offW = i0 by omega,
          bf, hcurRead0, hcurRead1, zu]
      · rw [List.getElem_set_ne (Ne.symm h1)]
        by_cases h0 : idx = i0
        · subst h0
          rw [List.getElem_set_self (by rw [List.length_set, hcurLen]; omega)]
          simp only [gsPartial, List.getElem_map, List.getElem_range, hdiv0, hmod0, hj, ↓reduceIte,
            show j < j + 1 by omega, and_self, or_true]
          rw [← getElem_eq_getD_of_lt (swarGsLayer ws step offW biasK) i0 0#32
            (by simp [swarGsLayer]; omega)]
          simp only [swarGsLayer, List.getElem_map, List.getElem_range, hdiv0, hmod0, hj,
            ↓reduceIte,
            show i0 + offW = i1 by omega, bf, hcurRead0, hcurRead1, zu]
        · rw [List.getElem_set_ne (Ne.symm h0)]
          simp only [cur, gsPartial, List.getElem_map, List.getElem_range]
          have hne : ¬(idx / (2 * offW) = blk ∧
              (if idx % (2 * offW) < offW then idx % (2 * offW)
               else idx % (2 * offW) - offW) = j) := by
            rintro ⟨hd, hp⟩
            have hdm := Nat.div_add_mod idx (2 * offW)
            rw [hd, Nat.mul_comm (2 * offW) blk] at hdm
            by_cases hlt : idx % (2 * offW) < offW
            · rw [ite_eq_left hlt] at hp
              exact h0 (by omega)
            · rw [ite_eq_right hlt] at hp
              exact h1 (by omega)
          have hiff : (idx / (2 * offW) < blk ∨ idx / (2 * offW) = blk ∧
              (if idx % (2 * offW) < offW then idx % (2 * offW)
               else idx % (2 * offW) - offW) < j) ↔
              (idx / (2 * offW) < blk ∨ idx / (2 * offW) = blk ∧
              (if idx % (2 * offW) < offW then idx % (2 * offW)
               else idx % (2 * offW) - offW) < j + 1) := by
            constructor
            · rintro (h | ⟨h1', h2'⟩)
              · exact Or.inl h
              · exact Or.inr ⟨h1', by omega⟩
            · rintro (h | ⟨h1', h2'⟩)
              · exact Or.inl h
              · refine Or.inr ⟨h1', ?_⟩
                by_cases hlt : (if idx % (2 * offW) < offW then idx % (2 * offW)
                    else idx % (2 * offW) - offW) < j
                · exact hlt
                · exact absurd ⟨h1', by omega⟩ hne
          simp [hiff]
    change st'.ms.data.dmem =⋆
      Eq ((words32ToBytes ((cur.set i0 bf.1).set i1 bf.2)).At c0PolyABase) ⋆ R at hdm'
    rw [hpolyEq] at hdm'
    have hregAll : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        st'.ms.data.regs.get r = d.regs.get r := fun r h1 h2 h3 h4 h5 h6 =>
      (hreg' r h1 h2 h3 h4 h5 h6).trans (hreg r h1 h2 h3 h4 h5 h6)
    have htrApp : st'.leak =
      k₀ ++ ((List.range (j + 1)).map (inttGsIterLeak offW blk)).flatten := by
      rw [htr', htr, List.range_succ, List.map_append, List.flatten_append]
      simp only [List.map_singleton, List.flatten_singleton, List.append_assoc]
      rfl
    by_cases hmore : (j + 1 != offW) = true
    · have hne := bne_iff_ne.mp hmore
      have hj1 : offW - (rem - 1) = j + 1 := by omega
      rw [ite_eq_left hmore] at hpc'
      refine .loop (rem - 1) ⟨by omega, by omega, hpc', hregAll, by rwa [hj1], by rwa [hj1],
        by rwa [hj1], by rwa [hj1]⟩ (by omega) fun _ h => h
    · have hjEq : j + 1 = offW := by
        have : ¬(j + 1 ≠ offW) := fun h => hmore (bne_iff_ne.mpr h)
        omega
      have hNext : gsPartial ws step offW biasK blk offW =
        gsPartial ws step offW biasK (blk + 1) 0 := by
        apply List.ext_getElem (by simp [gsPartial])
        intro idx hi _
        simp only [gsPartial, List.length_map, List.length_range] at hi ⊢
        have hmodLt := Nat.mod_lt idx (show 0 < 2 * offW by omega)
        by_cases hlt : idx % (2 * offW) < offW
        · simp [hlt, show (idx / (2 * offW) < blk ∨ idx / (2 * offW) = blk) ↔
            idx / (2 * offW) < blk + 1 by omega]
        · simp [hlt, show idx % (2 * offW) - offW < offW by omega,
            show (idx / (2 * offW) < blk ∨ idx / (2 * offW) = blk) ↔
            idx / (2 * offW) < blk + 1 by omega]
      rw [ite_eq_right hmore] at hpc'
      exact .break ⟨hpc', by rwa [hjEq, hNext] at hdm', hregAll,
        by rw [hx11', hjEq]; congr 2; rw [Nat.add_mul, Nat.one_mul]; omega, by rwa [hjEq] at htrApp⟩

theorem intt_gs_layer_ct (d : MachineData 32) (ws : List (BitVec 32))
    (step offW biasK : Nat) (R : Mem 32 → Prop) (k₀ : LeakTrace 32)
    (hws : ws.length = 128) (hso : step * offW = 64) (hstep : 1 ≤ step ∧ step ≤ 64)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx3 : d.regs.get .x3 = c0Q)
    (hx4 : d.regs.get .x4 = c0ZetaPtr (2 * step - 1))
    (hx5 : d.regs.get .x5 = BitVec.ofNat 32 (4 * offW))
    (hx8 : d.regs.get .x8 = swarBiasWord biasK)
    (hx9 : d.regs.get .x9 = c0QInv) (hx26 : d.regs.get .x26 = c0Mask16)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes ws).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0InttBytes 0x44c#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x4f0 ∧
        (st'.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes (swarGsLayer ws step offW biasK)).At c0PolyABase) ⋆ R) ∧
        st'.ms.data.regs.get .x1 = d.regs.get .x1 ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x4 = c0ZetaPtr (step - 1) ∧
        st'.ms.data.regs.get .x5 = BitVec.ofNat 32 (4 * offW) ∧
        st'.ms.data.regs.get .x8 = swarBiasWord biasK ∧
        st'.ms.data.regs.get .x9 = c0QInv ∧ st'.ms.data.regs.get .x26 = c0Mask16 ∧
        st'.leak = k₀ ++ inttGsLayerLeak step offW)
      ⟨⟨d, Int64.ofNat 0x498⟩, k₀⟩ := by
  have hoff : 0 < offW := Nat.pos_of_ne_zero fun h => by
    subst h
    simp at hso
  bct_step ⟨.ADDI .x10 .x2 (.int64 64)⟩
  rw [hx2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
  bct_step ⟨.ADDI .x6 .x10 (.int64 512)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = BitVec.ofNat 32 (4 * 128) by decide]
  let onLoop (rem : Nat) (stS : MachineStateCT 32) : Prop :=
    rem ≤ step ∧ 0 < rem ∧ stS.ms.pc = Int64.ofNat 0x4a0 ∧
    stS.ms.data.regs.get .x1 = d.regs.get .x1 ∧
    stS.ms.data.regs.get .x2 = c0StackBase ∧ stS.ms.data.regs.get .x3 = c0Q ∧
    stS.ms.data.regs.get .x4 = c0ZetaPtr (2 * step - 1 - (step - rem)) ∧
    stS.ms.data.regs.get .x5 = BitVec.ofNat 32 (4 * offW) ∧
    stS.ms.data.regs.get .x6 = c0PolyABase + BitVec.ofNat 32 (4 * 128) ∧
    stS.ms.data.regs.get .x8 = swarBiasWord biasK ∧
    stS.ms.data.regs.get .x9 = c0QInv ∧
    stS.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * ((step - rem) * (2 * offW))) ∧
    stS.ms.data.regs.get .x26 = c0Mask16 ∧
    (stS.ms.data.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes (gsPartial ws step offW biasK (step - rem) 0)).At c0PolyABase) ⋆ R) ∧
    stS.leak = k₀ ++ [ .fetch 0x498#32 4, .fetch 0x49c#32 4 ] ++
      ((List.range (step - rem)).map (inttGsBlkLeak step offW)).flatten
  let onExit (_ : Nat) (stS : MachineStateCT 32) : Prop :=
    stS.ms.pc = Int64.ofNat 0x4f0 ∧
    (stS.ms.data.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes (swarGsLayer ws step offW biasK)).At c0PolyABase) ⋆ R) ∧
    stS.ms.data.regs.get .x1 = d.regs.get .x1 ∧
    stS.ms.data.regs.get .x2 = c0StackBase ∧ stS.ms.data.regs.get .x3 = c0Q ∧
    stS.ms.data.regs.get .x4 = c0ZetaPtr (step - 1) ∧
    stS.ms.data.regs.get .x5 = BitVec.ofNat 32 (4 * offW) ∧
    stS.ms.data.regs.get .x8 = swarBiasWord biasK ∧
    stS.ms.data.regs.get .x9 = c0QInv ∧ stS.ms.data.regs.get .x26 = c0Mask16 ∧
    stS.leak = k₀ ++ inttGsLayerLeak step offW
  refine tailrec_loop onLoop onExit (· < ·) Nat.lt_wfRel.wf step ?_ ?_ fun _ h => h
  · have hz : gsPartial ws step offW biasK 0 0 = ws := by
      apply List.ext_getElem (by simp [gsPartial, hws])
      intro idx hi _
      simp only [gsPartial, List.length_map, List.length_range] at hi
      simp [gsPartial, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : idx < ws.length)]
    exact ⟨Nat.le_refl _, by omega, rfl, by rf_simp, by rf_simp; exact hx2, by rf_simp; exact hx3,
      by rf_simp; simpa using hx4, by rf_simp; exact hx5, by rf_simp, by rf_simp; exact hx8,
      by rf_simp; exact hx9, by rf_simp; simp, by rf_simp; exact hx26,
      by simpa [hz] using hmem, by simp⟩
  · intro rem ⟨⟨ds, pc⟩, tr⟩
      ⟨hremLe, hremPos, hpc, hs1, hs2, hs3, hs4, hs5, hs6, hs8, hs9, hs10, hs26, hdm, htr⟩
    subst hpc
    dsimp only at hs1 hs2 hs3 hs4 hs5 hs6 hs8 hs9 hs10 hs26 hdm htr
    let blk := step - rem
    have hblk : blk < step := by omega
    have hzk : 2 * step - 1 - blk < 128 := by omega
    bct_step ⟨.LHU .x27 ⟨.x4, .int64 0⟩⟩
    rw [hs4, words32_load16_sep (ws := c0RodataWords) (base := c0RodataBase)
      (j := 24 + (2 * step - 1 - blk)) (by rw [c0RodataWords_length]; omega) (by decide)
      (c0ZetaPtr_eq_rodata (2 * step - 1 - blk)) (c0ZetaPtr_aligned _ hzk) (by ecancel)]
    bct_step ⟨.MUL .x27 .x27 .x9⟩
    rw [hs9, c0Zeta_mul_eq (2 * step - 1 - blk) hzk]
    bct_step ⟨.ADD .x11 .x10 .x5⟩
    rw [hs10, hs5, c0PolyA_off_bv (blk * (2 * offW)) offW _ rfl]
    bct_step ⟨.ADDI .x4 .x4 (.int64 (-2))⟩
    rw [hs4, c0ZetaPtr_sub1 (2 * step - 1 - blk) (by omega)]
    bct_step ⟨.ADD .x7 .x0 .x11⟩
    rw [BitVec.zero_add]
    refine eventually_trans _ _ _ _
      (intt_gs_j_loop_ct _ ws step offW biasK blk
        (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆ R) _ hws hso hblk
        (by rf_simp; exact hs3) (by rf_simp) (by rf_simp; exact hs8)
        (by rf_simp; exact hs10) (by rf_simp) (by rf_simp; exact hs26) (by rf_simp)
        (sep2_swap hdm)) ?_
    rintro ⟨⟨d1, _⟩, tr1⟩ ⟨rfl, hdm1, h1reg, h1x11, htr1⟩
    dsimp only at hdm1 h1reg h1x11 htr1
    have hdm1' := sep2_unswap hdm1
    have h1x6 : d1.regs.get .x6 = c0PolyABase + BitVec.ofNat 32 (4 * 128) := by
      rw [r6 h1reg .x6]
      rf_simp
      exact hs6
    bct_step ⟨.ADDI .x10 .x11 (.int64 0)⟩
    rw [h1x11]
    bct_step ⟨.BNE .x10 .x6 (.int64 (-76))⟩
    have hblk1Le : (blk + 1) * (2 * offW) ≤ 128 := by
      have h1 : (blk + 1) * offW ≤ step * offW := Nat.mul_le_mul_right offW hblk
      rw [← Nat.mul_assoc, Nat.mul_comm (blk + 1) 2, Nat.mul_assoc]
      omega
    rw [h1x6, bne_polyA_eq ((blk + 1) * (2 * offW)) 128 hblk1Le (by decide),
      show ((blk + 1) * (2 * offW) != 128) = (blk + 1 != step) by
        by_cases h : blk + 1 = step
        · rw [h, show step * (2 * offW) = 128 by
            rw [← Nat.mul_assoc, Nat.mul_comm step 2, Nat.mul_assoc, hso]]
          simp
        · have h2 := Nat.mul_lt_mul_of_pos_right (show blk + 1 < step by omega) hoff
          rw [← Nat.mul_assoc, Nat.mul_comm (blk + 1) 2, Nat.mul_assoc,
            bne_iff_ne.mpr (by omega), bne_iff_ne.mpr h]]
    have htrApp : tr1 ++ [ .fetch 0x4e8#32 4 ] ++ [ .fetch 0x4ec#32 4, .branch (blk + 1 != step) ] =
        k₀ ++ [ .fetch 0x498#32 4, .fetch 0x49c#32 4 ] ++
        ((List.range (blk + 1)).map (inttGsBlkLeak step offW)).flatten := by
      rw [htr1, htr, List.range_succ, List.map_append, List.flatten_append]
      simp only [List.map_singleton, List.flatten_singleton, List.append_assoc]
      apply congrArg (k₀ ++ ·)
      apply congrArg (([ LeakEvent.fetch 0x498#32 4,
        LeakEvent.fetch 0x49c#32 4 ] : LeakTrace 32) ++ ·)
      apply congrArg (((List.range blk).map (inttGsBlkLeak step offW)).flatten ++ ·)
      simp only [inttGsBlkLeak, List.cons_append, List.nil_append]
      rfl
    have hR1 : d1.regs.get .x1 = d.regs.get .x1 := by
      rw [r6 h1reg .x1]
      rf_simp
      exact hs1
    have hR2 : d1.regs.get .x2 = c0StackBase := by
      rw [r6 h1reg .x2]
      rf_simp
      exact hs2
    have hR3 : d1.regs.get .x3 = c0Q := by
      rw [r6 h1reg .x3]
      rf_simp
      exact hs3
    have hR4 : d1.regs.get .x4 = c0ZetaPtr (2 * step - 1 - (blk + 1)) := by
      rw [r6 h1reg .x4]
      rf_simp
      congr 1
    have hR5 : d1.regs.get .x5 = BitVec.ofNat 32 (4 * offW) := by
      rw [r6 h1reg .x5]
      rf_simp
      exact hs5
    have hR8 : d1.regs.get .x8 = swarBiasWord biasK := by
      rw [r6 h1reg .x8]
      rf_simp
      exact hs8
    have hR9 : d1.regs.get .x9 = c0QInv := by
      rw [r6 h1reg .x9]
      rf_simp
      exact hs9
    have hR26 : d1.regs.get .x26 = c0Mask16 := by
      rw [r6 h1reg .x26]
      rf_simp
      exact hs26
    by_cases hmore : (blk + 1 != step) = true
    · have hne := bne_iff_ne.mp hmore
      have hb1 : step - (rem - 1) = blk + 1 := by omega
      simp only [hmore, ↓reduceIte]
      bct_jmp 0x4ec 0x4f0 (-76) 0x4a0
      exact .done _ (.loop (rem - 1) ⟨by omega, by omega, rfl, by rf_simp; exact hR1,
        by rf_simp; exact hR2, by rf_simp; exact hR3, by rf_simp; rw [hb1]; exact hR4,
        by rf_simp; exact hR5, by rf_simp; exact h1x6, by rf_simp; exact hR8,
        by rf_simp; exact hR9, by rf_simp; rw [hb1], by rf_simp; exact hR26,
        by rwa [hb1], by rw [hb1, ← htrApp, hmore]⟩ (by omega) fun _ h => h)
    · have hbEq : blk + 1 = step := by
        have : ¬(blk + 1 ≠ step) := fun h => hmore (bne_iff_ne.mpr h)
        omega
      have hf : (blk + 1 != step) = false := Bool.eq_false_iff.mpr hmore
      have hDone : gsPartial ws step offW biasK step 0 = swarGsLayer ws step offW biasK := by
        apply List.ext_getElem (by simp [gsPartial, swarGsLayer])
        intro idx hi _
        simp only [gsPartial, List.length_map, List.length_range] at hi
        have hlt : idx / (2 * offW) < step := Nat.div_lt_of_lt_mul
          (by rw [Nat.mul_assoc, Nat.mul_comm offW step, hso]; exact hi)
        simp only [gsPartial, List.getElem_map, List.getElem_range, hlt, true_or, ↓reduceIte]
        exact (getElem_eq_getD_of_lt (swarGsLayer ws step offW biasK) idx 0#32
          (by simp [swarGsLayer]; exact hi)).symm
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
      exact .done _ (.break ⟨rfl, by rwa [hbEq, hDone] at hdm1',
        by rf_simp; exact hR1, by rf_simp; exact hR2, by rf_simp; exact hR3,
        by rf_simp; rw [hR4, show 2 * step - 1 - (blk + 1) = step - 1 by omega],
        by rf_simp; exact hR5, by rf_simp; exact hR8, by rf_simp; exact hR9,
        by rf_simp; exact hR26,
          by rw [← hf, htrApp, hbEq]; simp only [inttGsLayerLeak, List.append_assoc]⟩)

/-! ## 5. Mid-Reduction `.L_i1_mid8` (`0x4fc..0x548`) -/

private def mid8Partial (ws : List (BitVec 32)) (b : Nat) : List (BitVec 32) :=
  (List.range 128).map fun idx =>
    if idx / 16 < b ∧ idx % 16 < 2 then swarPlantard32 (ws.getD idx 0#32) c0ZOne
    else ws.getD idx 0#32

private theorem intt_mid8_word_ct (d : MachineData 32) (poly : List (BitVec 32)) (b w : Nat)
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hp : poly.length = 128) (hb : b < 8) (hw : w < 2)
    (hx3 : d.regs.get .x3 = c0Q) (hx6 : d.regs.get .x6 = BitVec.ofNat 32 w)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (16 * b + w)))
    (hx11 : d.regs.get .x11 = c0ZOne) (hx26 : d.regs.get .x26 = c0Mask16)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes poly).At c0PolyABase) ⋆ R) :
    let idx := 16 * b + w
    let w' := swarPlantard32 (poly[idx]'(by omega)) c0ZOne
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0InttBytes 0x44c#32)
      (fun st' =>
        st'.ms.pc = (if (w == 0) then Int64.ofNat 0x508 else Int64.ofNat 0x534) ∧
        (st'.ms.data.dmem =⋆ Eq ((words32ToBytes (poly.set idx w')).At c0PolyABase) ⋆ R) ∧
        (∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
          st'.ms.data.regs.get r = d.regs.get r) ∧
        st'.ms.data.regs.get .x6 = BitVec.ofNat 32 (1 - w) ∧
        st'.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (16 * b + w + 1)) ∧
        st'.leak = k₀ ++ inttMid8WordLeak b w)
      ⟨⟨d, Int64.ofNat 0x508⟩, k₀⟩ := by
  let idx := 16 * b + w
  bct_step ⟨.LW .x13 ⟨.x10, .int64 0⟩⟩
  rw [hx10, words32_load32_sep (ws := poly) (base := c0PolyABase) (i := idx)
    (by omega) (by omega) rfl (c0PolyA_aligned idx (by omega)) hmem]
  bct_step ⟨.SRLI .x14 .x13 16⟩
  bct_step ⟨.AND .x15 .x13 .x26⟩
  rw [hx26]
  bct_step ⟨.MUL .x14 .x14 .x11⟩
  rw [hx11]
  bct_step ⟨.MUL .x15 .x15 .x11⟩
  rw [hx11]
  bct_step ⟨.MULHU .x14 .x14 .x3⟩
  rw [hx3]
  bct_step ⟨.MULHU .x15 .x15 .x3⟩
  rw [hx3]
  bct_step ⟨.SLLI .x14 .x14 16⟩
  bct_step ⟨.OR .x14 .x14 .x15⟩
  rw [swarPlantard32_eq_bv (poly[idx]'(by omega)) c0ZOne]
  bct_step ⟨.SW .x14 ⟨.x10, .int64 0⟩⟩
  rw [hx10]
  refine words32_store32_sep_cont (ws := poly) (base := c0PolyABase) (i := idx)
    (by omega) (by omega) rfl (c0PolyA_aligned idx (by omega)) hmem fun dm1 hdm1 => ?_
  bct_step ⟨.ADDI .x10 .x10 (.int64 4)⟩
  rw [hx10, c0PolyA_off_bv idx 1 4#32 (by decide)]
  bct_step ⟨.XORI .x6 .x6 (.int64 1)⟩
  rw [hx6, show BitVec.ofNat 32 w ^^^ BitVec.setWidth 32 (Int64.toBitVec 1) =
    BitVec.ofNat 32 (1 - w) by match w, hw with | 0, _ | 1, _ => decide]
  bct_step ⟨.BNE .x6 .x0 (.int64 (-40))⟩
  rw [show (BitVec.ofNat 32 (1 - w) != 0#32) = (w == 0) by match w, hw with | 0, _ | 1, _ => decide]
  rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl <;>
    simp only [beq_self_eq_true, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All] <;>
    (try bct_jmp 0x530 0x534 (-40) 0x508) <;>
    exact .done _ ⟨rfl, hdm1,
      fun r h6 h10 h13 h14 h15 => by
        dsimp only
        repeat first | rw [RegFile.get_set_of_ne _ (Ne.symm h6)]
                     | rw [RegFile.get_set_of_ne _ (Ne.symm h10)]
                     | rw [RegFile.get_set_of_ne _ (Ne.symm h13)]
                     | rw [RegFile.get_set_of_ne _ (Ne.symm h14)]
                     | rw [RegFile.get_set_of_ne _ (Ne.symm h15)],
      by rf_simp, by rf_simp; rfl,
      by simp only [inttMid8WordLeak, beq_self_eq_true, show (1 == 0) = false by decide,
        List.append_assoc, List.cons_append, List.nil_append]⟩

theorem intt_mid8_loop_ct (d : MachineData 32) (st ws : List (BitVec 32))
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (hstLen : st.length = 16) (hws : ws.length = 128)
    (hst14 : st[14]'(by omega) = c0RodataBase)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx3 : d.regs.get .x3 = c0Q)
    (hx26 : d.regs.get .x26 = c0Mask16)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes ws).At c0PolyABase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0InttBytes 0x44c#32)
      (fun st' =>
        st'.ms.pc = Int64.ofNat 0x548 ∧
        (st'.ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes st).At c0StackBase) ⋆
          Eq ((words32ToBytes (inttMid8 ws)).At c0PolyABase) ⋆ R) ∧
        st'.ms.data.regs.get .x1 = d.regs.get .x1 ∧
        st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
        st'.ms.data.regs.get .x4 = d.regs.get .x4 ∧ st'.ms.data.regs.get .x5 = d.regs.get .x5 ∧
        st'.ms.data.regs.get .x8 = swarBiasWord 4 ∧ st'.ms.data.regs.get .x9 = d.regs.get .x9 ∧
        st'.ms.data.regs.get .x26 = c0Mask16 ∧
        st'.leak = k₀ ++ inttMid8FullLeak)
      ⟨⟨d, Int64.ofNat 0x4fc⟩, k₀⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx2 hx3 hx26 hmem
  bct_step ⟨.ADDI .x10 .x2 (.int64 64)⟩
  rw [hx2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
  bct_step ⟨.LW .x11 ⟨.x2, .int64 56⟩⟩
  rw [hx2, words32_load32_2nd 14 (by omega) (by omega) (by decide) (by decide) hmem, hst14]
  bct_step ⟨.LW .x11 ⟨.x11, .int64 8⟩⟩
  rw [words32_load32_sep (ws := c0RodataWords) (base := c0RodataBase) (i := 2)
    (by rw [c0RodataWords_length]; decide) (by rw [c0RodataWords_length]; decide) (by decide)
    (by decide) (by ecancel), c0Rodata_consts.2.2.1]
  bct_step ⟨.ADDI .x6 .x0 (.int64 0)⟩
  bct_step ⟨.ADDI .x12 .x10 (.int64 512)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = BitVec.ofNat 32 (4 * 128) by decide]
  let hdr : LeakTrace 32 :=
    [ .fetch 0x4fc#32 2, .fetch 0x4fe#32 2, .load (c0StackBase + 56#32) .W32
    , .fetch 0x500#32 2, .load (c0RodataBase + 8#32) .W32
    , .fetch 0x502#32 2, .fetch 0x504#32 4 ]
  let onLoop (rem : Nat) (stS : MachineStateCT 32) : Prop :=
    rem ≤ 8 ∧ 0 < rem ∧ stS.ms.pc = Int64.ofNat 0x508 ∧
    stS.ms.data.regs.get .x1 = dr.get .x1 ∧ stS.ms.data.regs.get .x2 = c0StackBase ∧
    stS.ms.data.regs.get .x3 = c0Q ∧ stS.ms.data.regs.get .x4 = dr.get .x4 ∧
    stS.ms.data.regs.get .x5 = dr.get .x5 ∧ stS.ms.data.regs.get .x6 = 0#32 ∧
    stS.ms.data.regs.get .x9 = dr.get .x9 ∧
    stS.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (16 * (8 - rem))) ∧
    stS.ms.data.regs.get .x11 = c0ZOne ∧
    stS.ms.data.regs.get .x12 = c0PolyABase + BitVec.ofNat 32 (4 * 128) ∧
    stS.ms.data.regs.get .x26 = c0Mask16 ∧
    (stS.ms.data.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes (mid8Partial ws (8 - rem))).At c0PolyABase) ⋆ R) ∧
    stS.leak = k₀ ++ hdr ++ ((List.range (8 - rem)).map inttMid8BlkLeak).flatten
  let onExit (_ : Nat) (stS : MachineStateCT 32) : Prop :=
    stS.ms.pc = Int64.ofNat 0x53c ∧
    stS.ms.data.regs.get .x1 = dr.get .x1 ∧ stS.ms.data.regs.get .x2 = c0StackBase ∧
    stS.ms.data.regs.get .x3 = c0Q ∧ stS.ms.data.regs.get .x4 = dr.get .x4 ∧
    stS.ms.data.regs.get .x5 = dr.get .x5 ∧ stS.ms.data.regs.get .x9 = dr.get .x9 ∧
    stS.ms.data.regs.get .x26 = c0Mask16 ∧
    (stS.ms.data.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes (inttMid8 ws)).At c0PolyABase) ⋆ R) ∧
    stS.leak = k₀ ++ hdr ++ ((List.range 8).map inttMid8BlkLeak).flatten
  refine eventually_trans _ _ _ _
    (tailrec_loop onLoop onExit (· < ·) Nat.lt_wfRel.wf 8 ?_ ?_ fun _ h => h) ?_
  · have hz : mid8Partial ws 0 = ws := by
      apply List.ext_getElem (by simp [mid8Partial, hws])
      intro idx hi _
      simp only [mid8Partial, List.length_map, List.length_range] at hi
      simp [mid8Partial, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : idx < ws.length)]
    exact ⟨Nat.le_refl _, by decide, rfl, by rf_simp, by rf_simp; exact hx2, by rf_simp; exact hx3,
      by rf_simp, by rf_simp, by rf_simp, by rf_simp, by rf_simp; simp, by rf_simp, by rf_simp,
      by rf_simp; exact hx26, by simpa [hz] using hmem, by
      simp only [hdr, Nat.sub_self, List.range_zero, List.map_nil, List.flatten_nil,
        List.append_nil,
        show BitVec.setWidth 32 (Int64.toBitVec 56) = 56#32 by decide,
        show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide,
        List.append_assoc, List.cons_append, List.nil_append]⟩
  · intro rem ⟨⟨ds, pc⟩, tr⟩
      ⟨hremLe, hremPos, hpc, hs1, hs2, hs3, hs4, hs5, hs6, hs9, hs10, hs11, hs12, hs26, hdm, htr⟩
    subst hpc
    dsimp only at hs1 hs2 hs3 hs4 hs5 hs6 hs9 hs10 hs11 hs12 hs26 hdm htr
    let b := 8 - rem
    have hb : b < 8 := by omega
    let cur := mid8Partial ws b
    have hcurLen : cur.length = 128 := by simp [cur, mid8Partial]
    let R' := Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆ R
    refine eventually_trans _ _ _ _
      (intt_mid8_word_ct ds cur b 0 R' tr hcurLen hb (by decide) hs3 hs6
        (by simpa using hs10) hs11 hs26 (sep3_pull_3rd hdm)) ?_
    rintro ⟨⟨d1, _⟩, tr1⟩ ⟨rfl, hdm1, h1reg, h1x6, h1x10, htr1⟩
    dsimp only at hdm1 h1reg h1x6 h1x10 htr1
    let p1 := cur.set (16 * b) (swarPlantard32 (cur[16 * b]'(by omega)) c0ZOne)
    have hp1Len : p1.length = 128 := by simp [p1, hcurLen]
    refine eventually_trans _ _ _ _
      (intt_mid8_word_ct d1 p1 b 1 R' tr1 hp1Len hb (by decide)
        ((r5 h1reg .x3).trans hs3) h1x6 h1x10 ((r5 h1reg .x11).trans hs11)
        ((r5 h1reg .x26).trans hs26) hdm1) ?_
    rintro ⟨⟨d2, _⟩, tr2⟩ ⟨rfl, hdm2, h2reg, h2x6, h2x10, htr2⟩
    dsimp only at hdm2 h2reg h2x6 h2x10 htr2
    have hpolyEq : p1.set (16 * b + 1) (swarPlantard32 (p1[16 * b + 1]'(by omega)) c0ZOne) =
        mid8Partial ws (b + 1) := by
      apply List.ext_getElem (by simp [p1, cur, mid8Partial])
      intro idx hi _
      simp only [List.length_set, hp1Len] at hi
      by_cases h1 : idx = 16 * b + 1
      · subst h1
        rw [List.getElem_set_self (by omega)]
        simp [p1, cur, mid8Partial, show (16 * b + 1) / 16 = b by omega,
          show (16 * b + 1) % 16 = 1 by omega]
      · rw [List.getElem_set_ne (Ne.symm h1)]
        by_cases h0 : idx = 16 * b
        · subst h0
          rw [List.getElem_set_self (by rw [List.length_set, hcurLen]; omega)]
          simp [cur, mid8Partial, show (16 * b) / 16 = b by omega, show (16 * b) % 16 = 0 by omega]
        · rw [List.getElem_set_ne (Ne.symm h0)]
          simp only [cur, mid8Partial, List.getElem_map, List.getElem_range]
          simp [show (idx / 16 < b ∧ idx % 16 < 2) ↔ (idx / 16 < b + 1 ∧ idx % 16 < 2) by omega]
    rw [hpolyEq] at hdm2
    have hdm2' := sep3_unpull hdm2
    have h2reg' : ∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        d2.regs.get r = ds.regs.get r := fun r a1 a2 a3 a4 a5 =>
      (h2reg r a1 a2 a3 a4 a5).trans (h1reg r a1 a2 a3 a4 a5)
    bct_step ⟨.ADDI .x10 .x10 (.int64 56)⟩
    rw [h2x10, show BitVec.setWidth 32 (Int64.toBitVec 56) = 56#32 by decide,
      c0PolyA_off_bv (16 * b + 1 + 1) 14 56#32 (by decide),
      show 16 * b + 1 + 1 + 14 = 16 * (b + 1) by omega]
    bct_step ⟨.BNE .x10 .x12 (.int64 (-48))⟩
    rw [r5 h2reg' .x12, hs12, bne_polyA_eq (16 * (b + 1)) 128 (by omega) (by decide),
      show (16 * (b + 1) != 128) = (b + 1 != 8) by
        by_cases h : b + 1 = 8
        · simp [h]
        · rw [bne_iff_ne.mpr (by omega), bne_iff_ne.mpr h]]
    have htrApp : tr2 ++ [ .fetch 0x534#32 4 ] ++ [ .fetch 0x538#32 4, .branch (b + 1 != 8) ] =
        k₀ ++ hdr ++ ((List.range (b + 1)).map inttMid8BlkLeak).flatten := by
      rw [htr2, htr1, htr, List.range_succ, List.map_append, List.flatten_append]
      simp only [List.map_singleton, List.flatten_singleton, List.append_assoc]
      apply congrArg (k₀ ++ ·)
      apply congrArg (hdr ++ ·)
      apply congrArg (((List.range b).map inttMid8BlkLeak).flatten ++ ·)
      simp only [inttMid8BlkLeak, List.append_assoc, List.cons_append, List.nil_append]
    by_cases hmore : (b + 1 != 8) = true
    · have hne := bne_iff_ne.mp hmore
      have hb1 : 8 - (rem - 1) = b + 1 := by omega
      simp only [hmore, ↓reduceIte]
      bct_jmp 0x538 0x53c (-48) 0x508
      exact .done _ (.loop (rem - 1) ⟨by omega, by omega, rfl,
        by rf_simp; exact (r5 h2reg' .x1).trans hs1, by rf_simp; exact (r5 h2reg' .x2).trans hs2,
        by rf_simp; exact (r5 h2reg' .x3).trans hs3, by rf_simp; exact (r5 h2reg' .x4).trans hs4,
        by rf_simp; exact (r5 h2reg' .x5).trans hs5, by rf_simp; exact h2x6,
        by rf_simp; exact (r5 h2reg' .x9).trans hs9, by rf_simp; rw [hb1],
        by rf_simp; exact (r5 h2reg' .x11).trans hs11,
          by rf_simp; exact (r5 h2reg' .x12).trans hs12,
        by rf_simp; exact (r5 h2reg' .x26).trans hs26, by rwa [hb1],
        by rw [hb1, ← htrApp, hmore]⟩ (by omega) fun _ h => h)
    · have hb8 : b + 1 = 8 := by
        have : ¬(b + 1 ≠ 8) := fun h => hmore (bne_iff_ne.mpr h)
        omega
      have hf : (b + 1 != 8) = false := Bool.eq_false_iff.mpr hmore
      have hm8 : mid8Partial ws 8 = inttMid8 ws := by
        apply List.ext_getElem (by simp [mid8Partial, inttMid8])
        intro idx hi _
        simp only [mid8Partial, List.length_map, List.length_range] at hi
        simp [mid8Partial, inttMid8, show idx / 16 < 8 by omega]
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
      exact .done _ (.break ⟨rfl,
        by rf_simp; exact (r5 h2reg' .x1).trans hs1, by rf_simp; exact (r5 h2reg' .x2).trans hs2,
        by rf_simp; exact (r5 h2reg' .x3).trans hs3, by rf_simp; exact (r5 h2reg' .x4).trans hs4,
        by rf_simp; exact (r5 h2reg' .x5).trans hs5, by rf_simp; exact (r5 h2reg' .x9).trans hs9,
        by rf_simp; exact (r5 h2reg' .x26).trans hs26, by rwa [hb8, hm8] at hdm2',
        by rw [← hf, htrApp, hb8]⟩)
  · rintro ⟨⟨dE, _⟩, trE⟩ ⟨rfl, hEx1, hEx2, hEx3, hEx4, hEx5, hEx9, hEx26, hEdm, hEtr⟩
    dsimp only at hEx1 hEx2 hEx3 hEx4 hEx5 hEx9 hEx26 hEdm hEtr
    bct_step ⟨.SLLI .x8 .x3 16⟩
    rw [hEx3]
    bct_step ⟨.OR .x8 .x8 .x3⟩
    rw [hEx3]
    bct_step ⟨.SLLI .x8 .x8 2⟩
    rw [swarBiasWord_four]
    exact .done _ ⟨rfl, hEdm, by rf_simp; exact hEx1, by rf_simp; exact hEx2,
      by rf_simp; exact hEx3,
      by rf_simp; exact hEx4, by rf_simp; exact hEx5, by rf_simp, by rf_simp; exact hEx9,
      by rf_simp; exact hEx26,
      by rw [hEtr]; simp only [inttMid8FullLeak, hdr, List.append_assoc, List.cons_append,
        List.nil_append]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
