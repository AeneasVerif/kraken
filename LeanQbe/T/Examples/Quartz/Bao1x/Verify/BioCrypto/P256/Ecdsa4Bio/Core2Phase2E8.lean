/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2Phases12
import Kraken.RISCV.Regs

/-!
# Core 2 (`p256_4core_c2`) Phase 2 L2 E8 Parallel Root Merge B (`Ecdsa4Bio.Core2Phase2E8`)

Kraken-backed `CoreIoExec 2` wave theorems covering Core 2 Phase 2 L2 E8 (`0x0944 .. 0x0990`):
- **`c2Wave6_setupPush16_io`** (`0x0944 .. 0x0948 → 0x085a`): sets `a0 = sp + 64, a2 = 16`, calls
  `c2_push16_n` to stream `(ZZ2, ZZZ2) → x16` (depth-8-safe via `c2Push16Chunk_io`).
- **`c2Wave7a_e8MulU2_io`** (`0x094a .. 0x0952`): `s 6 := montMul X2 ZZ1 = U2`.
- **`c2Wave7b_e8WaitPushU2MulS2_io`** (`0x0952 .. 0x0960`): waits `ev1`, pushes `U2 → x16`,
  computes `s 6 := montMul Y2 ZZZ1 = S2`.
- **`c2Wave8_e8PopS1BcR_io`** (`0x0960 .. 0x096a`): pops `S1 ← x19` into `s 7`, runs `bc_e8_c2_r`
  computing `s 4 := ZZ1 * ZZ2` and `s 6 := (S2 - S1)^2 = R^2` (preserving `s 0..3 = Q23`).
- **`c2Wave9a_e8PopH2MulZZ_io`** (`0x096a .. 0x0976`): pops `H^2 ← x19` into `s 7`, computes
  `s 7 := montMul (ZZ1 * ZZ2) H^2 = ZZ_final`.
- **`c2Wave9b_e8WaitEv1SetupPush16_io`** (`0x0976 .. 0x097c → 0x085a`): waits `ev1`, sets
  `a0 = sp + 192, a2 = 16`, calls `c2_push16_n` to stream `(R^2, ZZ_final) → x16`.
- **`c2Wave10_dblXzzEv5SetupPush16_io`** (`0x097e .. 0x098e → 0x085a`): runs `bc_dbl_xzz` on
  intact `Q23` (`s 0 := (xyzzDblMont Q23).X`, `s 1 := (xyzzDblMont Q23).ZZ`), sets `ev5`, and
  calls `c2_push16_n` (`a0 = sp, a2 = 16`, `ra = 0x0990`) to stream `(dblX, dblZZ) → x16`.

Imported privately by `Core2Driver.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem pcAt_eq_e8 {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

private theorem c2_p2e8_chks :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1186)
      [(2, ⟨.ADDI .a0 .sp (.int64 64)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1188)
      [(2, ⟨.JAL .ra (.int64 (-238))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1189)
      [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADD .a1 .x0 .sp⟩),
       (2, ⟨.ADDI .a2 .sp (.int64 128)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1192)
      [(2, ⟨.JAL .ra (.int64 (-1936))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1193)
      [(2, ⟨.JAL .ra (.int64 (-206))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1194)
      [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1195)
      [(2, ⟨.JAL .ra (.int64 (-254))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1196)
      [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADDI .a1 .sp (.int64 32)⟩),
       (2, ⟨.ADDI .a2 .sp (.int64 160)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1199)
      [(2, ⟨.JAL .ra (.int64 (-1950))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1200)
      [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1201)
      [(2, ⟨.JAL .ra (.int64 (-238))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1202)
      [(4, ⟨.ADDI .a0 .x0 (.int64 (-1470))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1204)
      [(2, ⟨.JAL .ra (.int64 (-984))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1205)
      [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1206)
      [(2, ⟨.JAL .ra (.int64 (-248))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1207)
      [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩), (2, ⟨.ADDI .a1 .sp (.int64 128)⟩),
       (2, ⟨.ADD .a2 .x0 .a0⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1210)
      [(2, ⟨.JAL .ra (.int64 (-1972))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1211)
      [(2, ⟨.JAL .ra (.int64 (-242))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1212)
      [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1214)
      [(2, ⟨.JAL .ra (.int64 (-290))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1215)
      [(4, ⟨.ADDI .a0 .x0 (.int64 (-1462))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1217)
      [(2, ⟨.JAL .ra (.int64 (-1010))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1218)
      [(4, ⟨.ADDI .a3 .x0 (.int64 32)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1220 2 (.ADD .x28 .x0 .a3) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1221)
      [(2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1223)
      [(2, ⟨.JAL .ra (.int64 (-308))⟩)] = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel⟩

/-! ## 1. Secret-Independent Wave PC Lists -/

noncomputable def c2Wave6Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1186), BitVec.ofNat 32 (2 * 1187), BitVec.ofNat 32 (2 * 1188)]

noncomputable def c2Wave7aPcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1189), BitVec.ofNat 32 (2 * 1190),
   BitVec.ofNat 32 (2 * 1191), BitVec.ofNat 32 (2 * 1192)] ++ feMulPcs

noncomputable def c2Wave7bPcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1193)] ++ c2WaitEv1Pcs ++
  [BitVec.ofNat 32 (2 * 1194), BitVec.ofNat 32 (2 * 1195)] ++ c2Push16_8Pcs ++
  [BitVec.ofNat 32 (2 * 1196), BitVec.ofNat 32 (2 * 1197),
   BitVec.ofNat 32 (2 * 1198), BitVec.ofNat 32 (2 * 1199)] ++ feMulPcs

noncomputable def c2Wave8Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1200), BitVec.ofNat 32 (2 * 1201)] ++ c2Pop19_8Pcs ++
  [BitVec.ofNat 32 (2 * 1202), BitVec.ofNat 32 (2 * 1204)] ++ bcRunPcs bcE8C2RProg

noncomputable def c2Wave9aPcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1205), BitVec.ofNat 32 (2 * 1206)] ++ c2Pop19_8Pcs ++
  [BitVec.ofNat 32 (2 * 1207), BitVec.ofNat 32 (2 * 1208),
   BitVec.ofNat 32 (2 * 1209), BitVec.ofNat 32 (2 * 1210)] ++ feMulPcs

noncomputable def c2Wave9bPcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1211)] ++ c2WaitEv1Pcs ++
  [BitVec.ofNat 32 (2 * 1212), BitVec.ofNat 32 (2 * 1213), BitVec.ofNat 32 (2 * 1214)]

noncomputable def c2Wave10Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1215), BitVec.ofNat 32 (2 * 1217)] ++ bcRunPcs bcDblXzzProg ++
  [BitVec.ofNat 32 (2 * 1218), BitVec.ofNat 32 (2 * 1220),
   BitVec.ofNat 32 (2 * 1221), BitVec.ofNat 32 (2 * 1222), BitVec.ofNat 32 (2 * 1223)]

/-! ## 2. Wave 6 (`0x0944 .. 0x0948 → 0x085a`): Setup `c2_push16_n(ZZ2, ZZZ2)` -/

theorem c2Wave6_setupPush16_io {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1186))
    (hsp : ks₀.data.regs.get .sp = c2Sp) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave6Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [] c2Wave6Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1069) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = c2Sp ∧
      ks'.data.regs.get .a0 = c2Sp + 64#32 ∧
      ks'.data.regs.get .a2 = 16#32 ∧
      ks'.data.regs.get .ra = BitVec.ofNat 32 (2 * 1189) ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨cSetup, cJal, _⟩ := c2_p2e8_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, ha2_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cSetup (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1188) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 64#32 ∧ ms.data.regs.get .a2 = 16#32 ∧
      ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 64#32) (by rw [hsp]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := 16#32) (by rget_simp; rfl) fun q2 hq2 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_e8 rfl, rfl, by rw [hq2, hq1]; rget_simp,
        by rw [hq2]; rget_simp, by rw [hq2, hq1]; rget_simp; exact hsp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJal (tgtOff := 2 * 1069) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hEall := coreIoExec_chain_nilR hE1 hE2
  have hPcs : blockPcs 0#32 (2 * 1186)
      [(2, ⟨.ADDI .a0 .sp (.int64 64)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] ++
      [BitVec.ofNat 32 (2 * 1188)] = c2Wave6Pcs := by
    simp only [blockPcs, BitVec.zero_add, c2Wave6Pcs]; rfl
  exact ⟨c2, sh2, ks2,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR2, hpc2, hdm2.trans hdm1, by rw [hr2]; rget_simp; exact hsp1,
    by rw [hr2]; rget_simp; exact ha0_1, by rw [hr2]; rget_simp; exact ha2_1,
    by rw [hr2]; rget_simp; decide, by rw [hsh2f, hsh1f], by rw [hsh2e, hsh1e],
    by rw [hsh2fl, hsh1fl],
    bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2⟩

/-! ## 3. Wave 7a (`0x094a .. 0x0952`): `s 6 := montMul X2 ZZ1 = U2` -/

theorem c2Wave7a_e8MulU2_io {m2 r0 r1 : BitVec 32} {s : Fin 8 → List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1189))
    (hsp : ks₀.data.regs.get .sp = c2Sp)
    (hsL : ∀ i : Fin 8, (s i).length = 8)
    (hmem : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (u2 : List (BitVec 32)) (uPriv : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave7aPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.fifoPush 2 uPriv, .fifoPop 2 uPriv] c2Wave7aPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1193) ∧
      u2.length = 8 ∧
      evalWords32 u2 % p256 = montMul (evalWords32 (s 0)) (evalWords32 (s 4)) ∧
      (ks'.data.dmem =⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (2 * 1193))).At (c2Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec (c2Sp + 192#32)).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (c2Sp - 4#32)) ⋆
        Slots8 c2Sp (fun i => if i = 6 then u2 else s i) ⋆ R) ∧
      ks'.data.regs.get .sp = c2Sp ∧
      (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, cSet, cJal, _⟩ := c2_p2e8_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, ha1_1, ha2_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cSet (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1192) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 192#32 ∧ ms.data.regs.get .a1 = c2Sp ∧
      ms.data.regs.get .a2 = c2Sp + 128#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 192#32) (by rw [hsp]; rfl) fun q1 hq1 => ?_
      refine sl_add (v := c2Sp) (by rw [hq1]; rget_simp; exact hsp) fun q2 hq2 => ?_
      refine sl_addi (v := c2Sp + 128#32)
        (by rw [hq2, hq1]; rget_simp; rw [hsp]; rfl) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_e8 rfl, rfl,
        by rw [hq3, hq2, hq1]; rget_simp, by rw [hq3, hq2]; rget_simp,
        by rw [hq3]; rget_simp, by rw [hq3, hq2, hq1]; rget_simp; exact hsp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJal (tgtOff := 2 * 224) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm2, hdm1])
  have hFoc := slots8_focus c2Sp s 6
  have hMem2 : ks2.data.dmem =⋆ WordsAt (slotAddr c2Sp 6) (s 6) ⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ (Slots8Except c2Sp s 6 ⋆ R) := by
    rw [hdm2, hdm1]; rw [hFoc] at hmem; exact (congrFun (by ac_rfl) _).mp hmem
  obtain ⟨c3, sh3, ks3, u2, uPriv, hE3, hR3, hpc3, hu2L, _, _, hu2Mod, hdm3, _, hsp3, _, hf3, hf3o,
      hev3, hfl3, hdom3, hoff3⟩ :=
    feMul_io (cid := 2) (Or.inl rfl) (sp := c2Sp) (outPtr := c2Sp + 192#32)
      (aPtr := c2Sp) (bPtr := c2Sp + 128#32) (ra := BitVec.ofNat 32 (2 * 1193))
      (oldWs := s 6) (as_ := s 0) (bs := s 4) (R := Slots8Except c2Sp s 6 ⋆ R)
      hR2 hloc2 hpc2 c2Sp_aligned (by decide) (by decide) (by decide) (by decide) (by decide)
      (hsL 6) (hsL 0) (hsL 4) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact ha1_1)
      (by rw [hr2]; rget_simp; exact ha2_1) (by rw [hr2]; rget_simp; decide)
      hMem2 (slots8_frameRead8 c2Sp s hsL R 6 0)
      (slots8_frameRead8 c2Sp s hsL R 6 4) (by rw [hsh2f, hsh1f]; exact hf2)
  have hEall := coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3
  have hPcs : (blockPcs 0#32 (2 * 1189)
      [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADD .a1 .x0 .sp⟩),
       (2, ⟨.ADDI .a2 .sp (.int64 128)⟩)] ++ [BitVec.ofNat 32 (2 * 1192)]) ++ feMulPcs =
      c2Wave7aPcs := by
    have hb : blockPcs 0#32 (2 * 1189)
        [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADD .a1 .x0 .sp⟩),
         (2, ⟨.ADDI .a2 .sp (.int64 128)⟩)] =
        [BitVec.ofNat 32 (2 * 1189), BitVec.ofNat 32 (2 * 1190), BitVec.ofNat 32 (2 * 1191)] := by
      simp only [blockPcs, BitVec.zero_add]
    rw [hb]; simp only [c2Wave7aPcs, List.append_assoc]; rfl
  have hUpd := (slots8_update_eq c2Sp s 6 u2).symm
  have hFn : slotsUpdate s 6 u2 = (fun i => if i = 6 then u2 else s i) := rfl
  rw [hFn] at hUpd
  exact ⟨c3, sh3, ks3, u2, uPriv,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR3, by rw [hpc3]; decide, hu2L, hu2Mod,
    by rw [hUpd]; exact (congrFun (by ac_rfl) _).mp hdm3,
    hsp3, hf3, fun f hf => by rw [hf3o f hf, hsh2f, hsh1f],
    by rw [hev3, hsh2e, hsh1e], by rw [hfl3, hsh2fl, hsh1fl],
    fun a => by rw [hdom3 a, hdm2, hdm1],
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) (by rw [hsh2fl, hsh1fl])
      (bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2) hoff3⟩

/-! ## 4. Wave 7b (`0x0952 .. 0x0960`): Wait `ev1`, Push `U2 → x16`, `s 6 := S2` -/

theorem c2Wave7b_e8WaitPushU2MulS2_io {m2 r0 r1 : BitVec 32} {s : Fin 8 → List (BitVec 32)}
    {es0 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1193))
    (hsp : ks₀.data.regs.get .sp = c2Sp)
    (hsL : ∀ i : Fin 8, (s i).length = 8)
    (hmem : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s ⋆ R)
    (hready : (2#32 &&& shared₀.aggregatedEvents) ≠ 0#32)
    (hf0 : (shared₀.fifos.get 0).entries = es0) (hcap0 : es0.length = 0)
    (hf2 : (shared₀.fifos.get 2).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s2 : List (BitVec 32)) (uPriv : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave7bPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          ([.evWait 2#32 shared₀.aggregatedEvents, .evClr 2#24] ++
            (s 6).map (.fifoPush 0) ++ [.fifoPush 2 uPriv, .fifoPop 2 uPriv]) c2Wave7bPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1200) ∧
      s2.length = 8 ∧
      evalWords32 s2 % p256 = montMul (evalWords32 (s 1)) (evalWords32 (s 5)) ∧
      (ks'.data.dmem =⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (2 * 1200))).At (c2Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec (c2Sp + 192#32)).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (c2Sp - 4#32)) ⋆
        Slots8 c2Sp (fun i => if i = 6 then s2 else s i) ⋆ R) ∧
      ks'.data.regs.get .sp = c2Sp ∧
      (shared'.fifos.get 0).entries = s 6 ∧
      (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 0 → f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~2#24 ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, cJalEv1, cA0Push, cJalPush, cSetMul, cJalMul, _⟩ := c2_p2e8_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hr1, hdm1, _, hoff1⟩ :=
    step_pureJal hrel₀ hlocal₀ hpc₀ cJalEv1 (tgtOff := 2 * 1090) (by decide) (by decide)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  have hAgg1 : sh1.aggregatedEvents = shared₀.aggregatedEvents := by
    have h1 := (hE1 [0#30] rfl).comm_eq
    simp only [applyBioIoOps, List.foldl_nil] at h1
    unfold BioSharedState.aggregatedEvents evalFifoEventBits
    rw [hsh1e, h1.2.2.1, hsh1f]
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, hsp2, _, hf2_2, hev2, hfl2, hoff2⟩ :=
    c2WaitEv1_io (sp := c2Sp) (ra := BitVec.ofNat 32 (2 * 1194))
      hR1 hloc1 hpc1 (by decide) (by rw [hr1]; rget_simp; exact hsp)
      (by rw [hr1]; rget_simp; decide) (by rw [hAgg1]; exact hready)
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, ha0_3, hsp3⟩, _, hoff3⟩ :=
    step_pureSL hR2 hloc2 (by rw [hpc2]; decide) cA0Push (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1195) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 192#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 192#32) (by rw [hsp2]; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_e8 rfl, hdm2.trans hdm1,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp2⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm3])
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hr4, hdm4, _, hoff4⟩ :=
    step_pureJal hR3 hloc3 hpc3 cJalPush (tgtOff := 2 * 1068) (by decide) (by decide)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm4, hdm3])
  have hFoc := slots8_focus c2Sp s 6
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hdm5, hsp5, hf5, hf5o, hev5, hfl5, hoff5⟩ :=
    c2Push16_8_io (ptr := c2Sp + 192#32) (sp := c2Sp) (ra := BitVec.ofNat 32 (2 * 1196))
      (ws := s 6) (es0 := es0)
      (R := Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8Except c2Sp s 6 ⋆ R)
      hR4 hloc4 hpc4 (by decide) (by decide) (hsL 6) hcap0
      (by rw [hr4]; rget_simp; exact ha0_3) (by rw [hr4]; rget_simp; exact hsp3)
      (by rw [hr4]; rget_simp; decide)
      (by rw [hdm4, hdm3]; rw [hFoc] at hmem; exact (congrFun (by ac_rfl) _).mp hmem)
      (by rw [hsh4f, hsh3f, hf2_2, hsh1f]; exact hf0)
  have hloc5 : BioLocalSramDom ks5.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm5, hdm4, hdm3])
  obtain ⟨c6, sh6, ks6, hE6, hR6, ⟨hpc6, hdm6, ha0_6, ha1_6, ha2_6, hsp6⟩, _, hoff6⟩ :=
    step_pureSL hR5 hloc5 (by rw [hpc5]; decide) cSetMul (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1199) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 192#32 ∧ ms.data.regs.get .a1 = c2Sp + 32#32 ∧
      ms.data.regs.get .a2 = c2Sp + 160#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 192#32) (by rw [hsp5]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := c2Sp + 32#32) (by rw [hq1]; rget_simp; rw [hsp5]; rfl) fun q2 hq2 => ?_
      refine sl_addi (v := c2Sp + 160#32)
        (by rw [hq2, hq1]; rget_simp; rw [hsp5]; rfl) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_e8 rfl, hdm5.trans (hdm4.trans hdm3),
        by rw [hq3, hq2, hq1]; rget_simp, by rw [hq3, hq2]; rget_simp,
        by rw [hq3]; rget_simp, by rw [hq3, hq2, hq1]; rget_simp; exact hsp5⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hloc6 : BioLocalSramDom ks6.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm6])
  obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
    step_pureJal hR6 hloc6 hpc6 cJalMul (tgtOff := 2 * 224) (by decide) (by decide)
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hloc7 : BioLocalSramDom ks7.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm7, hdm6])
  have hMem7 : ks7.data.dmem =⋆ WordsAt (slotAddr c2Sp 6) (s 6) ⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ (Slots8Except c2Sp s 6 ⋆ R) := by
    rw [hdm7, hdm6]; rw [hFoc] at hmem; exact (congrFun (by ac_rfl) _).mp hmem
  obtain ⟨c8, sh8, ks8, s2, uPriv, hE8, hR8, hpc8, hs2L, _, _, hs2Mod, hdm8, _, hsp8, _, hf8, hf8o,
      hev8, hfl8, hdom8, hoff8⟩ :=
    feMul_io (cid := 2) (Or.inl rfl) (sp := c2Sp) (outPtr := c2Sp + 192#32)
      (aPtr := c2Sp + 32#32) (bPtr := c2Sp + 160#32) (ra := BitVec.ofNat 32 (2 * 1200))
      (oldWs := s 6) (as_ := s 1) (bs := s 5) (R := Slots8Except c2Sp s 6 ⋆ R)
      hR7 hloc7 hpc7 c2Sp_aligned (by decide) (by decide) (by decide) (by decide) (by decide)
      (hsL 6) (hsL 1) (hsL 5) (by rw [hr7]; rget_simp; exact hsp6)
      (by rw [hr7]; rget_simp; exact ha0_6) (by rw [hr7]; rget_simp; exact ha1_6)
      (by rw [hr7]; rget_simp; exact ha2_6) (by rw [hr7]; rget_simp; decide)
      hMem7 (slots8_frameRead8 c2Sp s hsL R 6 1)
      (slots8_frameRead8 c2Sp s hsL R 6 5)
      (by rw [hsh7f, hsh6f, hf5o 2 (by decide), hsh4f, hsh3f, hf2_2, hsh1f]; exact hf2)
  have hE15 := coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL hE1 hE2) hE3) hE4) hE5
  have hEall := coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE15 hE6) hE7) hE8
  have hPcs : (((((([BitVec.ofNat 32 (2 * 1193)] ++ c2WaitEv1Pcs) ++
      blockPcs 0#32 (2 * 1194) [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩)]) ++
      [BitVec.ofNat 32 (2 * 1195)]) ++ c2Push16_8Pcs) ++
      blockPcs 0#32 (2 * 1196) [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩),
        (2, ⟨.ADDI .a1 .sp (.int64 32)⟩), (2, ⟨.ADDI .a2 .sp (.int64 160)⟩)]) ++
      [BitVec.ofNat 32 (2 * 1199)]) ++ feMulPcs = c2Wave7bPcs := by
    have h1194 : blockPcs 0#32 (2 * 1194) [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩)] =
        [BitVec.ofNat 32 (2 * 1194)] := by simp only [blockPcs, BitVec.zero_add]
    have h1196 : blockPcs 0#32 (2 * 1196)
        [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADDI .a1 .sp (.int64 32)⟩),
         (2, ⟨.ADDI .a2 .sp (.int64 160)⟩)] =
        [BitVec.ofNat 32 (2 * 1196), BitVec.ofNat 32 (2 * 1197), BitVec.ofNat 32 (2 * 1198)] := by
      simp only [blockPcs, BitVec.zero_add]
    rw [h1194, h1196]; simp only [c2Wave7bPcs, List.append_assoc]; rfl
  have hUpd := (slots8_update_eq c2Sp s 6 s2).symm
  have hFn : slotsUpdate s 6 s2 = (fun i => if i = 6 then s2 else s i) := rfl
  rw [hFn] at hUpd
  have hoffAll : bioOffDmemPreserved 2 ks₀.data.dmem shared₀ sh8 := by
    have f2 : sh2.filter = shared₀.filter := by rw [hfl2, hsh1fl]
    have f3 : sh3.filter = shared₀.filter := by rw [hsh3fl, f2]
    have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, f3]
    have f5 : sh5.filter = shared₀.filter := by rw [hfl5, f4]
    have f6 : sh6.filter = shared₀.filter := by rw [hsh6fl, f5]
    exact bioOffDmemPreserved_trans'' (fun a => by rw [hdm7, hdm6]) (by rw [hsh7fl, f6])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm6]) f6
        (bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, hdm4, hdm3]) f5
          (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, hdm3]) f4
            (bioOffDmemPreserved_trans'' (fun a => by rw [hdm3]) f3
              (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) f2
                (bioOffDmemPreserved_trans'' (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2)
                hoff3) hoff4) hoff5) hoff6) hoff7) hoff8
  exact ⟨c8, sh8, ks8, s2, uPriv,
    fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      simpa only [hAgg1] using h,
    hR8, by rw [hpc8]; decide, hs2L, hs2Mod,
    by rw [hUpd]; exact (congrFun (by ac_rfl) _).mp hdm8, hsp8,
    by rw [hf8o 0 (by decide), hsh7f, hsh6f]; exact hf5, hf8,
    fun f h0 h2 => by rw [hf8o f h2, hsh7f, hsh6f, hf5o f h0, hsh4f, hsh3f, hf2_2, hsh1f],
    by rw [hev8, hsh7e, hsh6e, hev5, hsh4e, hsh3e, hev2, hsh1e],
    by rw [hfl8, hsh7fl, hsh6fl, hfl5, hsh4fl, hsh3fl, hfl2, hsh1fl],
    fun a => by rw [hdom8 a, hdm7, hdm6], hoffAll⟩

/-! ## 5. Wave 8 (`0x0960 .. 0x096a`): Pop `S1 ← x19` + `bc_e8_c2_r` (`ZZ1*ZZ2`, `R^2`) -/

theorem c2Wave8_e8PopS1BcR_io {m0 m1 m2 r0 r1 : BitVec 32} {s : Fin 8 → List (BitVec 32)}
    {s1Ws rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1200))
    (hsp : ks₀.data.regs.get .sp = c2Sp)
    (hsL : ∀ i : Fin 8, (s i).length = 8) (hs1L : s1Ws.length = 8)
    (hmem : ks₀.data.dmem =⋆ Core2Rodata ⋆
      Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = [])
    (hf3 : (shared₀.fifos.get 3).entries = s1Ws ++ rest3) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' uPriv : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave8Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          (s1Ws.map (.fifoPop 3) ++ [.fifoPush 2 uPriv, .fifoPop 2 uPriv]) c2Wave8Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1205) ∧
      (∀ i : Fin 8, (s' i).length = 8) ∧
      evalWords32 (s' 0) % p256 = evalWords32 (s 0) % p256 ∧
      evalWords32 (s' 1) % p256 = evalWords32 (s 1) % p256 ∧
      evalWords32 (s' 2) % p256 = evalWords32 (s 2) % p256 ∧
      evalWords32 (s' 3) % p256 = evalWords32 (s 3) % p256 ∧
      evalWords32 (s' 4) % p256 = montMul (evalWords32 (s 4)) (evalWords32 (s 2)) ∧
      evalWords32 (s' 6) % p256 = montSqr (fpSub (evalWords32 (s 6)) (evalWords32 s1Ws)) ∧
      ks'.data.regs.get .sp = c2Sp ∧
      (ks'.data.dmem =⋆ Core2Rodata ⋆
        Eq ((UInt32.ofBitVec m0').At (c2Sp - 20#32)) ⋆
          Eq ((UInt32.ofBitVec m1').At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0').At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1').At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s' ⋆ R) ∧
      (shared'.fifos.get 2).entries = [] ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 2 → f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, cA0Pop, cJalPop, cBcA0, cJalBc, _⟩ := c2_p2e8_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cA0Pop (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1201) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 224#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 224#32) (by rw [hsp]; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_e8 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJalPop (tgtOff := 2 * 1082) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm2, hdm1])
  have hFoc := slots8_focus c2Sp s 7
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, hf3', hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    c2Pop19_8_io (ptr := c2Sp + 224#32) (sp := c2Sp) (ra := BitVec.ofNat 32 (2 * 1202))
      (olds := s 7) (vs := s1Ws) (rest3 := rest3)
      (R := Core2Rodata ⋆
        Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8Except c2Sp s 7 ⋆ R)
      hR2 hloc2 hpc2 (by decide) (by decide) (hsL 7) hs1L
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp; decide)
      (by rw [hdm2, hdm1]; rw [hFoc] at hmem; exact (congrFun (by ac_rfl) _).mp hmem)
      (by rw [hsh2f, hsh1f]; exact hf3)
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  let s1 : Fin 8 → List (BitVec 32) := fun i => if i = 7 then s1Ws else s i
  have hs1Len : ∀ i : Fin 8, (s1 i).length = 8 := fun i => by
    dsimp only [s1]; by_cases h : i = 7 <;> simp [h, hs1L, hsL i]
  have hdm3' : ks3.data.dmem =⋆ Core2Rodata ⋆
      Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s1 ⋆ R := by
    have hU := (slots8_update_eq c2Sp s 7 s1Ws).symm
    have hFn : slotsUpdate s 7 s1Ws = s1 := rfl
    rw [hFn] at hU; rw [hU]; exact (congrFun (by ac_rfl) _).mp hdm3
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha0_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cBcA0 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1204) ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = 0x0a42#32 - 0x1000#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := 0x0a42#32 - 0x1000#32) (by rget_simp; decide) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_e8 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp3⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm4])
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 hloc4 hpc4 cJalBc (tgtOff := 2 * 712) (by decide) (by decide)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem :=
    bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm5, hdm4])
  have hRoBc : Core2Rodata = HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
      (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆ HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
       HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
         HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆
       WordsAt 0x0a90#32 constNWords ⋆ CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆
       CombTableAt 0x0cb0#32 (c23TblHi 2)) := by unfold Core2Rodata; ac_rfl
  have hA8 : (0x0a42#32 - 0x1000#32) + 0x1000#32 = 0x0a42#32 := by decide
  obtain ⟨c6, sh6, ks6, s', r0', r1', m0', m1', m2', uPriv, hE6, hR6, hpc6, hs'L, hs'Mod, hsp6,
      _, hdm6, hf6, hf6o, hev6, hfl6, hdom6, hoff6⟩ :=
    bcRun_io (cid := 2) (Or.inl rfl) bcE8C2RProg (sp := c2Sp) (bcOff := 0x0a42#32 - 0x1000#32)
      (ra := BitVec.ofNat 32 (2 * 1205)) (r0Old := r0) (r1Old := r1) (m0 := m0) (m1 := m1) (m2 :=
        m2) (s := s1)
      (R := (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆
        HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
        HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
          HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆
        WordsAt 0x0a90#32 constNWords ⋆ CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆
        CombTableAt 0x0cb0#32 (c23TblHi 2)) ⋆ R)
      hR5 hloc5 hpc5 c2Sp_aligned (by decide) (by decide) c2SlotNe0 hs1Len
      (by rw [hr5]; rget_simp; exact hsp4)
      (by rw [hr5]; rget_simp; exact ha0_4)
      (by rw [hr5]; rget_simp; decide)
      (by rw [hdm5, hdm4, hA8]; rw [hRoBc] at hdm3'; exact (congrFun (by ac_rfl) _).mp hdm3')
      (by rw [hsh5f, hsh4f, hf3o 2 (by decide), hsh2f, hsh1f]; exact hf2)
  have hE15 := coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5
  have hEall := coreIoExec_chain hE15 hE6
  have hPcs : (((((blockPcs 0#32 (2 * 1200) [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩)] ++
      [BitVec.ofNat 32 (2 * 1201)]) ++ c2Pop19_8Pcs) ++
      blockPcs 0#32 (2 * 1202) [(4, ⟨.ADDI .a0 .x0 (.int64 (-1470))⟩)]) ++
      [BitVec.ofNat 32 (2 * 1204)]) ++ bcRunPcs bcE8C2RProg) = c2Wave8Pcs := by
    have h1200 : blockPcs 0#32 (2 * 1200) [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩)] =
        [BitVec.ofNat 32 (2 * 1200)] := by simp only [blockPcs, BitVec.zero_add]
    have h1202 : blockPcs 0#32 (2 * 1202) [(4, ⟨.ADDI .a0 .x0 (.int64 (-1470))⟩)] =
        [BitVec.ofNat 32 (2 * 1202)] := by simp only [blockPcs, BitVec.zero_add]
    rw [h1200, h1202]; simp only [c2Wave8Pcs, List.append_assoc]; rfl
  have hE8 := evalBcMod_bcE8C2R (fun i => evalWords32 (s1 i) % p256)
  have hModEq : ∀ a b : Nat, montMul (a % p256) (b % p256) = montMul a b := fun a b => by
    change ((a % p256) * (b % p256) * p256RInv) % p256 = (a * b * p256RInv) % p256
    simp only [Nat.mul_mod, Nat.mod_mod]
  have hSubEq : ∀ a b : Nat, fpSub (a % p256) (b % p256) = fpSub a b := fun a b => by
    unfold fpSub; rw [Nat.mod_mod, Nat.mod_mod]
  have h4Mod : evalWords32 (s' 4) % p256 = montMul (evalWords32 (s 4)) (evalWords32 (s 2)) := by
    have h := (hs'Mod 4).trans hE8.1
    dsimp only [s1] at h; simpa only [Nat.mod_mod, hModEq, Fin.reduceEq, ↓reduceIte] using h
  have h6Mod : evalWords32 (s' 6) % p256 =
    montSqr (fpSub (evalWords32 (s 6)) (evalWords32 s1Ws)) := by
    have h := (hs'Mod 6).trans hE8.2
    dsimp only [s1] at h; simpa only [Nat.mod_mod, hSubEq, Fin.reduceEq, ↓reduceIte] using h
  have hKeep : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 →
      evalWords32 (s' i) % p256 = evalWords32 (s i) % p256 := by
    intro i hi
    have hm := hs'Mod i
    rcases hi with rfl | rfl | rfl | rfl <;> exact hm
  have hoffAll : bioOffDmemPreserved 2 ks₀.data.dmem shared₀ sh6 := by
    have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
    have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, hsh1fl]
    have f3 : sh3.filter = shared₀.filter := by rw [hfl3, f2]
    have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, f3]
    exact bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, hdm4, d3 a]) (by rw [hsh5fl, f4])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) f4
        (bioOffDmemPreserved_trans'' d3 f3
          (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) f2
            (bioOffDmemPreserved_trans'' (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2)
            hoff3) hoff4) hoff5) hoff6
  exact ⟨c6, sh6, ks6, s', r0', r1', m0', m1', m2', uPriv,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR6, by rw [hpc6]; decide, hs'L, hKeep 0 (Or.inl rfl), hKeep 1 (Or.inr (Or.inl rfl)),
    hKeep 2 (Or.inr (Or.inr (Or.inl rfl))), hKeep 3 (Or.inr (Or.inr (Or.inr rfl))),
    h4Mod, h6Mod, hsp6, by rw [hA8] at hdm6; rw [hRoBc]; exact (congrFun (by ac_rfl) _).mp hdm6,
    hf6, by rw [hf6o 3 (by decide), hsh5f, hsh4f]; exact hf3',
    fun f h2 h3 => by rw [hf6o f h2, hsh5f, hsh4f, hf3o f h3, hsh2f, hsh1f],
    by rw [hev6, hsh5e, hsh4e, hev3, hsh2e, hsh1e],
    by rw [hfl6, hsh5fl, hsh4fl, hfl3, hsh2fl, hsh1fl],
    fun a => by rw [hdom6 a, hdm5, hdm4, hdom3 a, hdm2, hdm1], hoffAll⟩

/-! ## 6. Wave 9a (`0x096a .. 0x0976`): Pop `H^2 ← x19`, `s 7 := ZZ_final` -/

theorem c2Wave9a_e8PopH2MulZZ_io {m2 r0 r1 : BitVec 32} {s : Fin 8 → List (BitVec 32)}
    {h2Ws rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1205))
    (hsp : ks₀.data.regs.get .sp = c2Sp)
    (hsL : ∀ i : Fin 8, (s i).length = 8) (hh2L : h2Ws.length = 8)
    (hmem : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = [])
    (hf3 : (shared₀.fifos.get 3).entries = h2Ws ++ rest3) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (zzFin : List (BitVec 32)) (uPriv : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave9aPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          (h2Ws.map (.fifoPop 3) ++ [.fifoPush 2 uPriv, .fifoPop 2 uPriv]) c2Wave9aPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1211) ∧
      zzFin.length = 8 ∧
      evalWords32 zzFin % p256 = montMul (evalWords32 (s 4)) (evalWords32 h2Ws) ∧
      (ks'.data.dmem =⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (2 * 1211))).At (c2Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec (c2Sp + 224#32)).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (c2Sp - 4#32)) ⋆
        Slots8 c2Sp (fun i => if i = 7 then zzFin else s i) ⋆ R) ∧
      ks'.data.regs.get .sp = c2Sp ∧
      (shared'.fifos.get 2).entries = [] ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 2 → f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, cA0Pop, cJalPop, cSetMul, cJalMul, _⟩ :=
    c2_p2e8_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cA0Pop (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1206) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 224#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 224#32) (by rw [hsp]; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_e8 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJalPop (tgtOff := 2 * 1082) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm2, hdm1])
  have hFoc := slots8_focus c2Sp s 7
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, hf3', hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    c2Pop19_8_io (ptr := c2Sp + 224#32) (sp := c2Sp) (ra := BitVec.ofNat 32 (2 * 1207))
      (olds := s 7) (vs := h2Ws) (rest3 := rest3)
      (R := Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8Except c2Sp s 7 ⋆ R)
      hR2 hloc2 hpc2 (by decide) (by decide) (hsL 7) hh2L
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp; decide)
      (by rw [hdm2, hdm1]; rw [hFoc] at hmem; exact (congrFun (by ac_rfl) _).mp hmem)
      (by rw [hsh2f, hsh1f]; exact hf3)
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  let s1 : Fin 8 → List (BitVec 32) := fun i => if i = 7 then h2Ws else s i
  have hs1Len : ∀ i : Fin 8, (s1 i).length = 8 := fun i => by
    dsimp only [s1]; by_cases h : i = 7 <;> simp [h, hh2L, hsL i]
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha0_4, ha1_4, ha2_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cSetMul (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1210) ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 224#32 ∧ ms.data.regs.get .a1 = c2Sp + 128#32 ∧
      ms.data.regs.get .a2 = c2Sp + 224#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 224#32) (by rw [hsp3]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := c2Sp + 128#32) (by rw [hq1]; rget_simp; rw [hsp3]; rfl) fun q2 hq2 => ?_
      refine sl_add (v := c2Sp + 224#32) (by rw [hq2, hq1]; rget_simp) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_e8 rfl, rfl,
        by rw [hq3, hq2, hq1]; rget_simp, by rw [hq3, hq2]; rget_simp,
        by rw [hq3]; rget_simp, by rw [hq3, hq2, hq1]; rget_simp; exact hsp3⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm4])
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 hloc4 hpc4 cJalMul (tgtOff := 2 * 224) (by decide) (by decide)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem :=
    bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm5, hdm4])
  have hMem5 : ks5.data.dmem =⋆ WordsAt (slotAddr c2Sp 7) (s1 7) ⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ (Slots8Except c2Sp s1 7 ⋆ R) := by
    have hU := (slots8_update_eq c2Sp s 7 h2Ws).symm
    have hFn : slotsUpdate s 7 h2Ws = s1 := rfl
    rw [hFn] at hU
    have hF1 := slots8_focus c2Sp s1 7
    have hEq : ks3.data.dmem =⋆ Slots8 c2Sp s1 ⋆
        Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ R := by
      rw [hU]; exact (congrFun (by ac_rfl) _).mp hdm3
    rw [hdm5, hdm4]; rw [hF1] at hEq; exact (congrFun (by ac_rfl) _).mp hEq
  obtain ⟨c6, sh6, ks6, zzFin, uPriv, hE6, hR6, hpc6, hzzL, _, _, hzzMod, hdm6, _, hsp6, _, hf6,
    hf6o,
      hev6, hfl6, hdom6, hoff6⟩ :=
    feMul_io (cid := 2) (Or.inl rfl) (sp := c2Sp) (outPtr := c2Sp + 224#32)
      (aPtr := c2Sp + 128#32) (bPtr := c2Sp + 224#32) (ra := BitVec.ofNat 32 (2 * 1211))
      (oldWs := s1 7) (as_ := s1 4) (bs := s1 7) (R := Slots8Except c2Sp s1 7 ⋆ R)
      hR5 hloc5 hpc5 c2Sp_aligned (by decide) (by decide) (by decide) (by decide) (by decide)
      (hs1Len 7) (hs1Len 4) (hs1Len 7) (by rw [hr5]; rget_simp; exact hsp4)
      (by rw [hr5]; rget_simp; exact ha0_4) (by rw [hr5]; rget_simp; exact ha1_4)
      (by rw [hr5]; rget_simp; exact ha2_4) (by rw [hr5]; rget_simp; decide)
      hMem5 (slots8_frameRead8 c2Sp s1 hs1Len R 7 4)
      (slots8_frameRead8 c2Sp s1 hs1Len R 7 7)
      (by rw [hsh5f, hsh4f, hf3o 2 (by decide), hsh2f, hsh1f]; exact hf2)
  have hE15 := coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5
  have hEall := coreIoExec_chain hE15 hE6
  have hPcs : (((((blockPcs 0#32 (2 * 1205) [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩)] ++
      [BitVec.ofNat 32 (2 * 1206)]) ++ c2Pop19_8Pcs) ++
      blockPcs 0#32 (2 * 1207) [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩),
        (2, ⟨.ADDI .a1 .sp (.int64 128)⟩), (2, ⟨.ADD .a2 .x0 .a0⟩)]) ++
      [BitVec.ofNat 32 (2 * 1210)]) ++ feMulPcs) = c2Wave9aPcs := by
    have h1205 : blockPcs 0#32 (2 * 1205) [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩)] =
        [BitVec.ofNat 32 (2 * 1205)] := by simp only [blockPcs, BitVec.zero_add]
    have h1207 : blockPcs 0#32 (2 * 1207)
        [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩), (2, ⟨.ADDI .a1 .sp (.int64 128)⟩),
         (2, ⟨.ADD .a2 .x0 .a0⟩)] =
        [BitVec.ofNat 32 (2 * 1207), BitVec.ofNat 32 (2 * 1208), BitVec.ofNat 32 (2 * 1209)] := by
      simp only [blockPcs, BitVec.zero_add]
    rw [h1205, h1207]; simp only [c2Wave9aPcs, List.append_assoc]; rfl
  have hUpd : Slots8 c2Sp (fun i => if i = 7 then zzFin else s i) =
      WordsAt (slotAddr c2Sp 7) zzFin ⋆ Slots8Except c2Sp s1 7 := by
    have hEqFn : (fun i => if i = 7 then zzFin else s i) = slotsUpdate s1 7 zzFin := by
      funext i; dsimp only [s1, slotsUpdate]; by_cases h : i = 7 <;> simp [h]
    rw [hEqFn, (slots8_update_eq c2Sp s1 7 zzFin).symm]
  have hoffAll : bioOffDmemPreserved 2 ks₀.data.dmem shared₀ sh6 := by
    have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
    have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, hsh1fl]
    have f3 : sh3.filter = shared₀.filter := by rw [hfl3, f2]
    have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, f3]
    exact bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, hdm4, d3 a]) (by rw [hsh5fl, f4])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) f4
        (bioOffDmemPreserved_trans'' d3 f3
          (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) f2
            (bioOffDmemPreserved_trans'' (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2)
            hoff3) hoff4) hoff5) hoff6
  exact ⟨c6, sh6, ks6, zzFin, uPriv,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR6, by rw [hpc6]; decide, hzzL, hzzMod,
    by rw [hUpd]; exact (congrFun (by ac_rfl) _).mp hdm6, hsp6,
    hf6, by rw [hf6o 3 (by decide), hsh5f, hsh4f]; exact hf3',
    fun f h2 h3 => by rw [hf6o f h2, hsh5f, hsh4f, hf3o f h3, hsh2f, hsh1f],
    by rw [hev6, hsh5e, hsh4e, hev3, hsh2e, hsh1e],
    by rw [hfl6, hsh5fl, hsh4fl, hfl3, hsh2fl, hsh1fl],
    fun a => by rw [hdom6 a, hdm5, hdm4, hdom3 a, hdm2, hdm1], hoffAll⟩

/-! ## 7. Wave 9b (`0x0976 .. 0x097c → 0x085a`): Wait `ev1` + Setup `c2_push16_n(R^2, ZZ_final)` -/

theorem c2Wave9b_e8WaitEv1SetupPush16_io {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1211))
    (hsp : ks₀.data.regs.get .sp = c2Sp)
    (hready : (2#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave9bPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.evWait 2#32 shared₀.aggregatedEvents, .evClr 2#24] c2Wave9bPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1069) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = c2Sp ∧
      ks'.data.regs.get .a0 = c2Sp + 192#32 ∧
      ks'.data.regs.get .a2 = 16#32 ∧
      ks'.data.regs.get .ra = BitVec.ofNat 32 (2 * 1215) ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~2#24 ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cJalEv1, cSetup, cJalPush, _⟩ :=
    c2_p2e8_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hr1, hdm1, _, hoff1⟩ :=
    step_pureJal hrel₀ hlocal₀ hpc₀ cJalEv1 (tgtOff := 2 * 1090) (by decide) (by decide)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  have hAgg1 : sh1.aggregatedEvents = shared₀.aggregatedEvents := by
    have h1 := (hE1 [0#30] rfl).comm_eq
    simp only [applyBioIoOps, List.foldl_nil] at h1
    unfold BioSharedState.aggregatedEvents evalFifoEventBits
    rw [hsh1e, h1.2.2.1, hsh1f]
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, hsp2, _, hf2, hev2, hfl2, hoff2⟩ :=
    c2WaitEv1_io (sp := c2Sp) (ra := BitVec.ofNat 32 (2 * 1212))
      hR1 hloc1 hpc1 (by decide) (by rw [hr1]; rget_simp; exact hsp)
      (by rw [hr1]; rget_simp; decide) (by rw [hAgg1]; exact hready)
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, ha0_3, ha2_3, hsp3⟩, _, hoff3⟩ :=
    step_pureSL hR2 hloc2 (by rw [hpc2]; decide) cSetup (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1214) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 192#32 ∧ ms.data.regs.get .a2 = 16#32 ∧
      ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 192#32) (by rw [hsp2]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := 16#32) (by rget_simp; rfl) fun q2 hq2 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_e8 rfl, hdm2.trans hdm1, by rw [hq2, hq1]; rget_simp,
        by rw [hq2]; rget_simp, by rw [hq2, hq1]; rget_simp; exact hsp2⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm3])
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hr4, hdm4, _, hoff4⟩ :=
    step_pureJal hR3 hloc3 hpc3 cJalPush (tgtOff := 2 * 1069) (by decide) (by decide)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hEall :=
    coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilL hE1 hE2) hE3) hE4
  have hPcs : ((([BitVec.ofNat 32 (2 * 1211)] ++ c2WaitEv1Pcs) ++
      blockPcs 0#32 (2 * 1212) [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2,
        ⟨.ADDI .a2 .x0 (.int64 16)⟩)]) ++
      [BitVec.ofNat 32 (2 * 1214)]) = c2Wave9bPcs := by
    have h1212 : blockPcs 0#32 (2 * 1212)
        [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] =
        [BitVec.ofNat 32 (2 * 1212), BitVec.ofNat 32 (2 * 1213)] := by
      simp only [blockPcs, BitVec.zero_add]
    rw [h1212]; simp only [c2Wave9bPcs, List.append_assoc]; rfl
  have f2 : sh2.filter = shared₀.filter := by rw [hfl2, hsh1fl]
  exact ⟨c4, sh4, ks4,
    fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      simpa only [hAgg1] using h,
    hR4, hpc4, hdm4.trans hdm3, by rw [hr4]; rget_simp; exact hsp3,
    by rw [hr4]; rget_simp; exact ha0_3, by rw [hr4]; rget_simp; exact ha2_3,
    by rw [hr4]; rget_simp; decide, by rw [hsh4f, hsh3f, hf2, hsh1f],
    by rw [hsh4e, hsh3e, hev2, hsh1e], by rw [hsh4fl, hsh3fl, f2],
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm3]) (by rw [hsh3fl, f2])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) f2
        (bioOffDmemPreserved_trans'' (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2) hoff3) hoff4⟩

/-! ## 8. Wave 10 (`0x097e .. 0x098e → 0x085a`): `bc_dbl_xzz(Q23)` + `ev5` + Setup `push16(16w)` -/

theorem c2Wave10_dblXzzEv5SetupPush16_io {m0 m1 m2 r0 r1 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1215))
    (hsp : ks₀.data.regs.get .sp = c2Sp)
    (hsL : ∀ i : Fin 8, (s i).length = 8)
    (hmem : ks₀.data.dmem =⋆ Core2Rodata ⋆
      Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = []) :
    let Q23 : XyzzPt := ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
      evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩
    let D := xyzzDblMont Q23
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' uPriv : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave10Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.fifoPush 2 uPriv, .fifoPop 2 uPriv, .evSet ((32#32).extractLsb' 0 24)] c2Wave10Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1069) ∧
      (∀ i : Fin 8, (s' i).length = 8) ∧
      evalWords32 (s' 0) % p256 = D.X ∧
      evalWords32 (s' 1) % p256 = D.ZZ ∧
      ks'.data.regs.get .sp = c2Sp ∧
      ks'.data.regs.get .a0 = c2Sp ∧
      ks'.data.regs.get .a2 = 16#32 ∧
      ks'.data.regs.get .ra = BitVec.ofNat 32 (2 * 1224) ∧
      (ks'.data.dmem =⋆ Core2Rodata ⋆
        Eq ((UInt32.ofBitVec m0').At (c2Sp - 20#32)) ⋆
          Eq ((UInt32.ofBitVec m1').At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0').At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1').At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s' ⋆ R) ∧
      (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ||| ((32#32).extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  intro Q23 D
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      cBcA0, cJalBc, cEvLi, cEvSet, cSetup, cJalPush⟩ := c2_p2e8_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cBcA0 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1217) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = 0x0a4a#32 - 0x1000#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := 0x0a4a#32 - 0x1000#32) (by rget_simp; decide) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_e8 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJalBc (tgtOff := 2 * 712) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm2, hdm1])
  have hRoBc : Core2Rodata = HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
      (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆ HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
       HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
         HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆
       WordsAt 0x0a90#32 constNWords ⋆ CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆
       CombTableAt 0x0cb0#32 (c23TblHi 2)) := by unfold Core2Rodata; ac_rfl
  have hA10 : (0x0a4a#32 - 0x1000#32) + 0x1000#32 = 0x0a4a#32 := by decide
  obtain ⟨c3, sh3, ks3, s', r0', r1', m0', m1', m2', uPriv, hE3, hR3, hpc3, hs'L, hs'Mod, hsp3,
      _, hdm3, hf3, hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    bcRun_io (cid := 2) (Or.inl rfl) bcDblXzzProg (sp := c2Sp) (bcOff := 0x0a4a#32 - 0x1000#32)
      (ra := BitVec.ofNat 32 (2 * 1218)) (r0Old := r0) (r1Old := r1) (m0 := m0) (m1 := m1) (m2 :=
        m2) (s := s)
      (R := (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆
        HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
        HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
          HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆
        WordsAt 0x0a90#32 constNWords ⋆ CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆
        CombTableAt 0x0cb0#32 (c23TblHi 2)) ⋆ R)
      hR2 hloc2 hpc2 c2Sp_aligned (by decide) (by decide) c2SlotNe0 hsL
      (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp; exact ha0_1)
      (by rw [hr2]; rget_simp; decide)
      (by rw [hdm2, hdm1, hA10]; rw [hRoBc] at hmem; exact (congrFun (by ac_rfl) _).mp hmem)
      (by rw [hsh2f, hsh1f]; exact hf2)
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha3_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cEvLi (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1220) ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a3 = 32#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := 32#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_e8 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp3⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hd5, hf5, hev5, hfl5, hoff5⟩ :=
    step_evSet_ex (v := 32#32) hR4 hpc4 (Or.inl rfl) cEvSet (by decide) ha3_4
  have hdm5 : ks5.data.dmem = ks3.data.dmem := (congrArg MachineData.dmem hd5).trans hdm4
  have hsp5 : ks5.data.regs.get .sp = c2Sp := by rw [congrArg MachineData.regs hd5]; exact hsp4
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm5])
  obtain ⟨c6, sh6, ks6, hE6, hR6, ⟨hpc6, hdm6, ha0_6, ha2_6, hsp6⟩, _, hoff6⟩ :=
    step_pureSL hR5 hloc5 (hpc5.trans (pcAt_eq_e8 rfl)) cSetup (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1223) ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp ∧ ms.data.regs.get .a2 = 16#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_add (v := c2Sp) (by rget_simp; exact hsp5) fun q1 hq1 => ?_
      refine sl_addi (v := 16#32) (by rget_simp; rfl) fun q2 hq2 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_e8 rfl, hdm5, by rw [hq2, hq1]; rget_simp,
        by rw [hq2]; rget_simp, by rw [hq2, hq1]; rget_simp; exact hsp5⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hloc6 : BioLocalSramDom ks6.data.dmem := bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm6])
  obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
    step_pureJal hR6 hloc6 hpc6 cJalPush (tgtOff := 2 * 1069) (by decide) (by decide)
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hE14 := coreIoExec_chain_nilR (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3) hE4
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain hE14 hE5) hE6) hE7
  have hPcs : (((((blockPcs 0#32 (2 * 1215) [(4, ⟨.ADDI .a0 .x0 (.int64 (-1462))⟩)] ++
      [BitVec.ofNat 32 (2 * 1217)]) ++ bcRunPcs bcDblXzzProg) ++
      blockPcs 0#32 (2 * 1218) [(4, ⟨.ADDI .a3 .x0 (.int64 32)⟩)]) ++
      [BitVec.ofNat 32 (2 * 1220)]) ++
      blockPcs 0#32 (2 * 1221) [(2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)]) ++
      [BitVec.ofNat 32 (2 * 1223)] = c2Wave10Pcs := by
    have h1215 : blockPcs 0#32 (2 * 1215) [(4, ⟨.ADDI .a0 .x0 (.int64 (-1462))⟩)] =
        [BitVec.ofNat 32 (2 * 1215)] := by simp only [blockPcs, BitVec.zero_add]
    have h1218 : blockPcs 0#32 (2 * 1218) [(4, ⟨.ADDI .a3 .x0 (.int64 32)⟩)] =
        [BitVec.ofNat 32 (2 * 1218)] := by simp only [blockPcs, BitVec.zero_add]
    have h1221 : blockPcs 0#32 (2 * 1221) [(2, ⟨.ADD .a0 .x0 .sp⟩), (2,
      ⟨.ADDI .a2 .x0 (.int64 16)⟩)] =
        [BitVec.ofNat 32 (2 * 1221), BitVec.ofNat 32 (2 * 1222)] := by
      simp only [blockPcs, BitVec.zero_add]
    rw [h1215, h1218, h1221]; simp only [c2Wave10Pcs, List.append_assoc]; rfl
  have hDbl := evalBcMod_bcDblXzz (fun i => evalWords32 (s i) % p256)
  simp only [Nat.mod_mod] at hDbl
  have hoffAll : bioOffDmemPreserved 2 ks₀.data.dmem shared₀ sh7 := by
    have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
    have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, hsh1fl]
    have f3 : sh3.filter = shared₀.filter := by rw [hfl3, f2]
    have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, f3]
    have f5 : sh5.filter = shared₀.filter := by rw [hfl5, f4]
    exact bioOffDmemPreserved_trans'' (fun a => by rw [hdm6, d3 a]) (by rw [hsh6fl, f5])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, d3 a]) f5
        (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) f4
          (bioOffDmemPreserved_trans'' d3 f3
            (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) f2
              (bioOffDmemPreserved_trans'' (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2)
              hoff3) hoff4) hoff5) hoff6) hoff7
  exact ⟨c7, sh7, ks7, s', r0', r1', m0', m1', m2', uPriv,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR7, hpc7, hs'L, (hs'Mod 0).trans hDbl.1, (hs'Mod 1).trans hDbl.2,
    by rw [hr7]; rget_simp; exact hsp6, by rw [hr7]; rget_simp; exact ha0_6,
    by rw [hr7]; rget_simp; exact ha2_6, by rw [hr7]; rget_simp; decide,
    by rw [hA10] at hdm3; rw [hdm7, hdm6, hRoBc]; exact (congrFun (by ac_rfl) _).mp hdm3,
    by rw [hsh7f, hsh6f, hf5, hsh4f]; exact hf3,
    fun f hf => by rw [hsh7f, hsh6f, hf5, hsh4f, hf3o f hf, hsh2f, hsh1f],
    by rw [hsh7e, hsh6e, hev5, hsh4e, hev3, hsh2e, hsh1e],
    by rw [hsh7fl, hsh6fl, hfl5, hsh4fl, hfl3, hsh2fl, hsh1fl],
    fun a => by rw [hdm7, hdm6, hdom3 a, hdm2, hdm1], hoffAll⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
