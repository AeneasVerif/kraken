/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2Phases12
import Kraken.RISCV.Regs

/-!
# Core 2 (`p256_4core_c2`) Phase 2 L2 E8 Parallel Root Merge B (`Ecdsa4Bio.Core2Phase2E8`)

Kraken-backed `CoreIoExec 2` wave theorems covering Core 2 Phase 2 L2 E8 (`0x0944 .. 0x0990`).
Imported privately by `Core2Driver.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken Kraken.RISCV Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local notation:max "bv32 " n:arg => BitVec.ofNat 32 n
local notation:max "pc2 " h:arg => pcAt 0#32 (2 * h)

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

local macro "sl_pcs" : tactic =>
  `(tactic| simp only [fetchPcsOfLeak_append, fetchPcsOfLeak, blockPcs,
    List.cons_append, List.nil_append])

private abbrev chkS2 (h : Nat) (b : List (Nat × Instr)) : Prop :=
  checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop h) b = true

private theorem bioOff2_eq {dm₀ dm₁ : Mem 32} {sh₀ sh₁ sh₂ : BioSharedState}
    (hd : dm₁ = dm₀) (hf : sh₁.filter = sh₀.filter)
    (h1 : bioOffDmemPreserved 2 dm₀ sh₀ sh₁) (h2 : bioOffDmemPreserved 2 dm₁ sh₁ sh₂) :
    bioOffDmemPreserved 2 dm₀ sh₀ sh₂ :=
  bioOffDmemPreserved_trans'' (fun _ => by rw [hd]) hf h1 h2

private theorem c2_p2e8_chks :
    chkS2 1186 [(2, ⟨.ADDI .a0 .sp (.int64 64)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] ∧
    chkS2 1188 [(2, ⟨.JAL .ra (.int64 (-238))⟩)] ∧
    chkS2 1189 [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADD .a1 .x0 .sp⟩),
      (2, ⟨.ADDI .a2 .sp (.int64 128)⟩)] ∧
    chkS2 1192 [(2, ⟨.JAL .ra (.int64 (-1936))⟩)] ∧
    chkS2 1193 [(2, ⟨.JAL .ra (.int64 (-206))⟩)] ∧
    chkS2 1194 [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩)] ∧
    chkS2 1195 [(2, ⟨.JAL .ra (.int64 (-254))⟩)] ∧
    chkS2 1196 [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADDI .a1 .sp (.int64 32)⟩),
      (2, ⟨.ADDI .a2 .sp (.int64 160)⟩)] ∧
    chkS2 1199 [(2, ⟨.JAL .ra (.int64 (-1950))⟩)] ∧
    chkS2 1200 [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩)] ∧
    chkS2 1201 [(2, ⟨.JAL .ra (.int64 (-238))⟩)] ∧
    chkS2 1202 [(4, ⟨.ADDI .a0 .x0 (.int64 (-1470))⟩)] ∧
    chkS2 1204 [(2, ⟨.JAL .ra (.int64 (-984))⟩)] ∧
    chkS2 1205 [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩)] ∧
    chkS2 1206 [(2, ⟨.JAL .ra (.int64 (-248))⟩)] ∧
    chkS2 1207 [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩), (2, ⟨.ADDI .a1 .sp (.int64 128)⟩),
      (2, ⟨.ADD .a2 .x0 .a0⟩)] ∧
    chkS2 1210 [(2, ⟨.JAL .ra (.int64 (-1972))⟩)] ∧
    chkS2 1211 [(2, ⟨.JAL .ra (.int64 (-242))⟩)] ∧
    chkS2 1212 [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] ∧
    chkS2 1214 [(2, ⟨.JAL .ra (.int64 (-290))⟩)] ∧
    chkS2 1215 [(4, ⟨.ADDI .a0 .x0 (.int64 (-1462))⟩)] ∧
    chkS2 1217 [(2, ⟨.JAL .ra (.int64 (-1010))⟩)] ∧
    chkS2 1218 [(4, ⟨.ADDI .a3 .x0 (.int64 32)⟩)] ∧
    checkBioInsnAt (c23TextWords 2) 1220 2 (.ADD .x28 .x0 .a3) = true ∧
    chkS2 1221 [(2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] ∧
    chkS2 1223 [(2, ⟨.JAL .ra (.int64 (-308))⟩)] := by
  repeat' (first | apply And.intro | decide +kernel)

private theorem c2_call_waitEv1 {h0 : Nat} {immJ : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 h0)
    (hsp : ks₀.data.regs.get .sp = c2Sp)
    (cJ : chkS2 h0 [(2, ⟨.JAL .ra (.int64 immJ)⟩)])
    (htgt : (0#32 + bv32 (2 * h0)) + immJ.toBitVec.setWidth 32 = 0#32 + bv32 (2 * 1090))
    (hraEv : (bv32 (2 * (h0 + 1))).getLsbD 0 = false)
    (hraEq : bv32 (2 * h0) + bv32 2 = bv32 (2 * (h0 + 1)))
    (hret : Int64.ofBitVec ((bv32 (2 * (h0 + 1))).zeroExtend 64) = pc2 (h0 + 1))
    (hready : (2#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    let pcs := [bv32 (2 * h0)] ++ c2WaitEv1Pcs
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.evWait 2#32 shared₀.aggregatedEvents, .evClr 2#24] pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 (h0 + 1) ∧ ks'.data.dmem = ks₀.data.dmem ∧ ks'.data.regs.get .sp = c2Sp ∧
      shared'.fifos = shared₀.fifos ∧ shared'.eventBits = shared₀.eventBits &&& ~~~2#24 ∧
      shared'.filter = shared₀.filter ∧ bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  intro pcs
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hr1, hdm1, _, hoff1⟩ :=
    step_pureJal hrel₀ hlocal₀ hpc₀ cJ (tgtOff := 2 * 1090) htgt (by decide)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hAgg1 : sh1.aggregatedEvents = shared₀.aggregatedEvents := by
    have h1 := (hE1 [0#30] rfl).comm_eq
    simp only [applyBioIoOps, List.foldl_nil] at h1
    unfold BioSharedState.aggregatedEvents evalFifoEventBits
    rw [hsh1e, h1.2.2.1, hsh1f]
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, hsp2, _, hf2, hev2, hfl2, hoff2⟩ :=
    c2WaitEv1_io (sp := c2Sp) (ra := bv32 (2 * (h0 + 1))) hR1 (hdm1 ▸ hlocal₀) hpc1 hraEv
      (by rw [hr1]; rget_simp; exact hsp) (by rw [hr1]; rget_simp; exact hraEq)
      (by rw [hAgg1]; exact hready)
  exact ⟨c2, sh2, ks2, fun clks hlen => by
      simpa only [hAgg1] using coreIoExec_chain_nilL hE1 hE2 clks hlen,
    hR2, hpc2.trans hret, hdm2.trans hdm1, hsp2, by rw [hf2, hsh1f], by rw [hev2, hsh1e],
    by rw [hfl2, hsh1fl], bioOff2_eq hdm1 hsh1fl hoff1 hoff2⟩

/-! ## 1. Secret-Independent Wave PC Lists -/

noncomputable def c2Wave6Pcs : List (BitVec 32) :=
  [bv32 (2 * 1186), bv32 (2 * 1187), bv32 (2 * 1188)]

noncomputable def c2Wave7aPcs : List (BitVec 32) :=
  [bv32 (2 * 1189), bv32 (2 * 1190), bv32 (2 * 1191), bv32 (2 * 1192)] ++ feMulPcs

noncomputable def c2Wave7bPcs : List (BitVec 32) :=
  [bv32 (2 * 1193)] ++ c2WaitEv1Pcs ++ [bv32 (2 * 1194), bv32 (2 * 1195)] ++ c2Push16_8Pcs ++
  [bv32 (2 * 1196), bv32 (2 * 1197), bv32 (2 * 1198), bv32 (2 * 1199)] ++ feMulPcs

noncomputable def c2Wave8Pcs : List (BitVec 32) :=
  [bv32 (2 * 1200), bv32 (2 * 1201)] ++ c2Pop19_8Pcs ++
  [bv32 (2 * 1202), bv32 (2 * 1204)] ++ bcRunPcs bcE8C2RProg

noncomputable def c2Wave9aPcs : List (BitVec 32) :=
  [bv32 (2 * 1205), bv32 (2 * 1206)] ++ c2Pop19_8Pcs ++
  [bv32 (2 * 1207), bv32 (2 * 1208), bv32 (2 * 1209), bv32 (2 * 1210)] ++ feMulPcs

noncomputable def c2Wave9bPcs : List (BitVec 32) :=
  [bv32 (2 * 1211)] ++ c2WaitEv1Pcs ++ [bv32 (2 * 1212), bv32 (2 * 1213), bv32 (2 * 1214)]

noncomputable def c2Wave10Pcs : List (BitVec 32) :=
  [bv32 (2 * 1215), bv32 (2 * 1217)] ++ bcRunPcs bcDblXzzProg ++
  [bv32 (2 * 1218), bv32 (2 * 1220), bv32 (2 * 1221), bv32 (2 * 1222), bv32 (2 * 1223)]

/-! ## 2. Wave 6 (`0x0944 .. 0x0948 → 0x085a`): Setup `c2_push16_n(ZZ2, ZZZ2)` -/

theorem c2Wave6_setupPush16_io {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1186)
    (hsp : ks₀.data.regs.get .sp = c2Sp) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave6Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [] c2Wave6Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 1069 ∧ ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = c2Sp ∧ ks'.data.regs.get .a0 = c2Sp + 64#32 ∧
      ks'.data.regs.get .a2 = 16#32 ∧ ks'.data.regs.get .ra = bv32 (2 * 1189) ∧
      shared'.fifos = shared₀.fifos ∧ shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧ bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨cSetup, cJal, _⟩ := c2_p2e8_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, ha2_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cSetup (P := fun ms =>
      ms.pc = pc2 1188 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 64#32 ∧ ms.data.regs.get .a2 = 16#32 ∧
      ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 64#32) (by rw [hsp]; rfl) ?_
      rintro _ rfl
      refine sl_addi (v := 16#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp,
        by rget_simp; exact hsp⟩, by sl_pcs⟩)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 (hdm1 ▸ hlocal₀) hpc1 cJal (tgtOff := 2 * 1069) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hPcs : blockPcs 0#32 (2 * 1186) [(2, ⟨.ADDI .a0 .sp (.int64 64)⟩),
      (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] ++ [bv32 (2 * 1188)] = c2Wave6Pcs := by
    simp only [blockPcs, BitVec.zero_add, c2Wave6Pcs]
    rfl
  exact ⟨c2, sh2, ks2, fun clks hlen =>
      coreIoExec_castPcs (coreIoExec_chain_nilR hE1 hE2 clks (by rw [hPcs]; exact hlen)) hPcs,
    hR2, hpc2, hdm2.trans hdm1, by rw [hr2]; rget_simp; exact hsp1,
    by rw [hr2]; rget_simp; exact ha0_1, by rw [hr2]; rget_simp; exact ha2_1,
    by rw [hr2]; rget_simp; decide, by rw [hsh2f, hsh1f], by rw [hsh2e, hsh1e],
    by rw [hsh2fl, hsh1fl], bioOff2_eq hdm1 hsh1fl hoff1 hoff2⟩

/-! ## 3. Wave 7a (`0x094a .. 0x0952`): `s 6 := montMul X2 ZZ1 = U2` -/

theorem c2Wave7a_e8MulU2_io {m2 r0 r1 : BitVec 32} {s : Fin 8 → List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1189)
    (hsp : ks₀.data.regs.get .sp = c2Sp) (hsL : ∀ i : Fin 8, (s i).length = 8)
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
      ks'.pc = pc2 1193 ∧ u2.length = 8 ∧
      evalWords32 u2 % p256 = montMul (evalWords32 (s 0)) (evalWords32 (s 4)) ∧
      (ks'.data.dmem =⋆
        Eq ((UInt32.ofBitVec (bv32 (2 * 1193))).At (c2Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec (c2Sp + 192#32)).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (c2Sp - 4#32)) ⋆
        Slots8 c2Sp (fun i => if i = 6 then u2 else s i) ⋆ R) ∧
      ks'.data.regs.get .sp = c2Sp ∧ (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, cSet, cJal, _⟩ := c2_p2e8_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, ha1_1, ha2_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cSet (P := fun ms =>
      ms.pc = pc2 1192 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 192#32 ∧ ms.data.regs.get .a1 = c2Sp ∧
      ms.data.regs.get .a2 = c2Sp + 128#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 192#32) (by rw [hsp]; rfl) ?_
      rintro _ rfl
      refine sl_add (v := c2Sp) (by rget_simp; exact hsp) ?_
      rintro _ rfl
      refine sl_addi (v := c2Sp + 128#32) (by rget_simp; rw [hsp]; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp, by rget_simp,
        by rget_simp; exact hsp⟩, by sl_pcs⟩)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 (hdm1 ▸ hlocal₀) hpc1 cJal (tgtOff := 2 * 224) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  obtain ⟨c3, sh3, ks3, u2, uPriv, hE3, hR3, hpc3, hu2L, _, _, hu2Mod, hdm3, _, hsp3, _, hf3, hf3o,
      hev3, hfl3, hdom3, hoff3⟩ :=
    feMul_io (cid := 2) (Or.inl rfl) (sp := c2Sp) (outPtr := c2Sp + 192#32)
      (aPtr := c2Sp) (bPtr := c2Sp + 128#32) (ra := bv32 (2 * 1193))
      (oldWs := s 6) (as_ := s 0) (bs := s 4) (R := Slots8Except c2Sp s 6 ⋆ R)
      hR2 (hdm2 ▸ hdm1 ▸ hlocal₀) hpc2 c2Sp_aligned (by decide) (by decide) (by decide) (by decide)
      (by decide) (hsL 6) (hsL 0) (hsL 4) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact ha1_1)
      (by rw [hr2]; rget_simp; exact ha2_1) (by rw [hr2]; rget_simp; decide)
      (by rw [hdm2,
        hdm1]; rw [slots8_focus c2Sp s 6] at hmem; dsimp only [slotAddr] at hmem; ecancel)
      (slots8_frameRead8 c2Sp s hsL R 6 0) (slots8_frameRead8 c2Sp s hsL R 6 4)
      (by rw [hsh2f, hsh1f]; exact hf2)
  have hEall := coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3
  have hPcs : (blockPcs 0#32 (2 * 1189) [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩),
      (2, ⟨.ADD .a1 .x0 .sp⟩), (2, ⟨.ADDI .a2 .sp (.int64 128)⟩)] ++ [bv32 (2 * 1192)]) ++
      feMulPcs = c2Wave7aPcs := by
    simp only [blockPcs, BitVec.zero_add, c2Wave7aPcs, List.cons_append, List.nil_append]
  have hUpd : Slots8 c2Sp (fun i => if i = 6 then u2 else s i) =
      WordsAt (c2Sp + 192#32) u2 ⋆ Slots8Except c2Sp s 6 := (slots8_update_eq c2Sp s 6 u2).symm
  exact ⟨c3, sh3, ks3, u2, uPriv,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR3, by rw [hpc3]; decide, hu2L, hu2Mod, by rw [hUpd]; ecancel, hsp3, hf3,
    fun f hf => by rw [hf3o f hf, hsh2f, hsh1f], by rw [hev3, hsh2e, hsh1e],
    by rw [hfl3, hsh2fl, hsh1fl], fun a => by rw [hdom3 a, hdm2, hdm1],
    bioOff2_eq (hdm2.trans hdm1) (by rw [hsh2fl, hsh1fl]) (bioOff2_eq hdm1 hsh1fl hoff1 hoff2)
      hoff3⟩

/-! ## 4. Wave 7b (`0x0952 .. 0x0960`): Wait `ev1`, Push `U2 → x16`, `s 6 := S2` -/

theorem c2Wave7b_e8WaitPushU2MulS2_io {m2 r0 r1 : BitVec 32} {s : Fin 8 → List (BitVec 32)}
    {es0 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1193)
    (hsp : ks₀.data.regs.get .sp = c2Sp) (hsL : ∀ i : Fin 8, (s i).length = 8)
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
      ks'.pc = pc2 1200 ∧ s2.length = 8 ∧
      evalWords32 s2 % p256 = montMul (evalWords32 (s 1)) (evalWords32 (s 5)) ∧
      (ks'.data.dmem =⋆
        Eq ((UInt32.ofBitVec (bv32 (2 * 1200))).At (c2Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec (c2Sp + 192#32)).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (c2Sp - 4#32)) ⋆
        Slots8 c2Sp (fun i => if i = 6 then s2 else s i) ⋆ R) ∧
      ks'.data.regs.get .sp = c2Sp ∧ (shared'.fifos.get 0).entries = s 6 ∧
      (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 0 → f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~2#24 ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, cJalEv1, cA0Push, cJalPush, cSetMul, cJalMul, _⟩ := c2_p2e8_chks
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, hsp2, hf2_2, hev2, hfl2, hoff2⟩ :=
    c2_call_waitEv1 hrel₀ hlocal₀ hpc₀ hsp cJalEv1 (by decide) (by decide) (by decide) (by decide)
      hready
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, ha0_3, hsp3⟩, _, hoff3⟩ :=
    step_pureSL hR2 (hdm2 ▸ hlocal₀) hpc2 cA0Push (P := fun ms =>
      ms.pc = pc2 1195 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 192#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 192#32) (by rw [hsp2]; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, hdm2, by rget_simp, by rget_simp; exact hsp2⟩, by sl_pcs⟩)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hr4, hdm4, _, hoff4⟩ :=
    step_pureJal hR3 (hdm3 ▸ hlocal₀) hpc3 cJalPush (tgtOff := 2 * 1068) (by decide) (by decide)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hmem4 : ∃ R5, ks4.data.dmem =⋆ WordsAt (c2Sp + 192#32) (s 6) ⋆ R5 := by
    rw [hdm4, hdm3]
    rw [slots8_focus c2Sp s 6] at hmem
    dsimp only [slotAddr] at hmem
    exact ⟨_, by ecancel⟩
  obtain ⟨R5, hmem4⟩ := hmem4
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hdm5, hsp5, hf5, hf5o, hev5, hfl5, hoff5⟩ :=
    c2Push16_8_io (ptr := c2Sp + 192#32) (sp := c2Sp) (ra := bv32 (2 * 1196))
      (ws := s 6) (es0 := es0) hR4 (hdm4 ▸ hdm3 ▸ hlocal₀) hpc4 (by decide) (by decide)
      (hsL 6) hcap0 (by rw [hr4]; rget_simp; exact ha0_3) (by rw [hr4]; rget_simp; exact hsp3)
      (by rw [hr4]; rget_simp; decide) hmem4 (by rw [hsh4f, hsh3f, hf2_2]; exact hf0)
  have hdm50 : ks5.data.dmem = ks₀.data.dmem := hdm5.trans (hdm4.trans hdm3)
  obtain ⟨c6, sh6, ks6, hE6, hR6, ⟨hpc6, hdm6, ha0_6, ha1_6, ha2_6, hsp6⟩, _, hoff6⟩ :=
    step_pureSL hR5 (hdm50 ▸ hlocal₀) (by rw [hpc5]; decide) cSetMul (P := fun ms =>
      ms.pc = pc2 1199 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 192#32 ∧ ms.data.regs.get .a1 = c2Sp + 32#32 ∧
      ms.data.regs.get .a2 = c2Sp + 160#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 192#32) (by rw [hsp5]; rfl) ?_
      rintro _ rfl
      refine sl_addi (v := c2Sp + 32#32) (by rget_simp; rw [hsp5]; rfl) ?_
      rintro _ rfl
      refine sl_addi (v := c2Sp + 160#32) (by rget_simp; rw [hsp5]; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, hdm50, by rget_simp, by rget_simp, by rget_simp,
        by rget_simp; exact hsp5⟩, by sl_pcs⟩)
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
    step_pureJal hR6 (hdm6 ▸ hlocal₀) hpc6 cJalMul (tgtOff := 2 * 224) (by decide) (by decide)
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  obtain ⟨c8, sh8, ks8, s2, uPriv, hE8, hR8, hpc8, hs2L, _, _, hs2Mod, hdm8, _, hsp8, _, hf8, hf8o,
      hev8, hfl8, hdom8, hoff8⟩ :=
    feMul_io (cid := 2) (Or.inl rfl) (sp := c2Sp) (outPtr := c2Sp + 192#32)
      (aPtr := c2Sp + 32#32) (bPtr := c2Sp + 160#32) (ra := bv32 (2 * 1200))
      (oldWs := s 6) (as_ := s 1) (bs := s 5) (R := Slots8Except c2Sp s 6 ⋆ R)
      hR7 (hdm7 ▸ hdm6 ▸ hlocal₀) hpc7 c2Sp_aligned (by decide) (by decide) (by decide) (by decide)
      (by decide) (hsL 6) (hsL 1) (hsL 5) (by rw [hr7]; rget_simp; exact hsp6)
      (by rw [hr7]; rget_simp; exact ha0_6) (by rw [hr7]; rget_simp; exact ha1_6)
      (by rw [hr7]; rget_simp; exact ha2_6) (by rw [hr7]; rget_simp; decide)
      (by rw [hdm7,
        hdm6]; rw [slots8_focus c2Sp s 6] at hmem; dsimp only [slotAddr] at hmem; ecancel)
      (slots8_frameRead8 c2Sp s hsL R 6 1) (slots8_frameRead8 c2Sp s hsL R 6 5)
      (by rw [hsh7f, hsh6f, hf5o 2 (by decide), hsh4f, hsh3f, hf2_2]; exact hf2)
  have hEall := coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE2 hE3) hE4) hE5) hE6) hE7) hE8
  have hPcs : (((((([bv32 (2 * 1193)] ++ c2WaitEv1Pcs) ++
      blockPcs 0#32 (2 * 1194) [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩)]) ++ [bv32 (2 * 1195)]) ++
      c2Push16_8Pcs) ++ blockPcs 0#32 (2 * 1196) [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩),
        (2, ⟨.ADDI .a1 .sp (.int64 32)⟩), (2, ⟨.ADDI .a2 .sp (.int64 160)⟩)]) ++
      [bv32 (2 * 1199)]) ++ feMulPcs = c2Wave7bPcs := by
    simp only [blockPcs, BitVec.zero_add, c2Wave7bPcs, List.append_assoc, List.cons_append,
      List.nil_append]
  have hUpd : Slots8 c2Sp (fun i => if i = 6 then s2 else s i) =
      WordsAt (c2Sp + 192#32) s2 ⋆ Slots8Except c2Sp s 6 := (slots8_update_eq c2Sp s 6 s2).symm
  have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, hsh3fl, hfl2]
  have f6 : sh6.filter = shared₀.filter := by rw [hsh6fl, hfl5, f4]
  have hoffAll := bioOff2_eq (hdm7.trans hdm6) (by rw [hsh7fl, f6])
    (bioOff2_eq hdm6 f6 (bioOff2_eq hdm50 (by rw [hfl5, f4])
      (bioOff2_eq (hdm4.trans hdm3) f4
        (bioOff2_eq hdm3 (by rw [hsh3fl, hfl2])
          (bioOff2_eq hdm2 hfl2 hoff2 hoff3) hoff4) hoff5) hoff6) hoff7) hoff8
  exact ⟨c8, sh8, ks8, s2, uPriv,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR8, by rw [hpc8]; decide, hs2L, hs2Mod, by rw [hUpd]; ecancel, hsp8,
    by rw [hf8o 0 (by decide), hsh7f, hsh6f]; exact hf5, hf8,
    fun f h0 h2 => by rw [hf8o f h2, hsh7f, hsh6f, hf5o f h0, hsh4f, hsh3f, hf2_2],
    by rw [hev8, hsh7e, hsh6e, hev5, hsh4e, hsh3e, hev2],
    by rw [hfl8, hsh7fl, f6], fun a => by rw [hdom8 a, hdm7, hdm6], hoffAll⟩

/-! ## 5. Wave 8 (`0x0960 .. 0x096a`): Pop `S1 ← x19` + `bc_e8_c2_r` (`ZZ1*ZZ2`, `R^2`) -/

theorem c2Wave8_e8PopS1BcR_io {m0 m1 m2 r0 r1 : BitVec 32} {s : Fin 8 → List (BitVec 32)}
    {s1Ws rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1200)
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
      ks'.pc = pc2 1205 ∧ (∀ i : Fin 8, (s' i).length = 8) ∧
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
      (shared'.fifos.get 2).entries = [] ∧ (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 2 → f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, cA0Pop, cJalPop, cBcA0, cJalBc, _⟩ := c2_p2e8_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cA0Pop (P := fun ms =>
      ms.pc = pc2 1201 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 224#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 224#32) (by rw [hsp]; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp; exact hsp⟩, by sl_pcs⟩)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 (hdm1 ▸ hlocal₀) hpc1 cJalPop (tgtOff := 2 * 1082) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := hdm2 ▸ hdm1 ▸ hlocal₀
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, hf3', hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    c2Pop19_8_io (ptr := c2Sp + 224#32) (sp := c2Sp) (ra := bv32 (2 * 1202))
      (olds := s 7) (vs := s1Ws) (rest3 := rest3)
      (R := Core2Rodata ⋆ Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆
        Slots8Except c2Sp s 7 ⋆ R)
      hR2 hloc2 hpc2 (by decide) (by decide) (hsL 7) hs1L
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp; decide)
      (by rw [hdm2,
        hdm1]; rw [slots8_focus c2Sp s 7] at hmem; dsimp only [slotAddr] at hmem; ecancel)
      (by rw [hsh2f, hsh1f]; exact hf3)
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  let s1 : Fin 8 → List (BitVec 32) := fun i => if i = 7 then s1Ws else s i
  have hs1Len : ∀ i : Fin 8, (s1 i).length = 8 := fun i => by
    dsimp only [s1]; by_cases h : i = 7 <;> simp [h, hs1L, hsL i]
  have hU1 : Slots8 c2Sp s1 = WordsAt (c2Sp + 224#32) s1Ws ⋆ Slots8Except c2Sp s 7 :=
    (slots8_update_eq c2Sp s 7 s1Ws).symm
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha0_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cBcA0 (P := fun ms =>
      ms.pc = pc2 1204 ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = 0x0a42#32 - 0x1000#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := 0x0a42#32 - 0x1000#32) (by rget_simp; decide) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp; exact hsp3⟩, by sl_pcs⟩)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 (hdm4 ▸ hloc3) hpc4 cJalBc (tgtOff := 2 * 712) (by decide) (by decide)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hRoBc : Core2Rodata = HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
      (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆ HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
       HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
       HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆ WordsAt 0x0a90#32 constNWords ⋆
       CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆ CombTableAt 0x0cb0#32 (c23TblHi 2)) := by
    unfold Core2Rodata
    ac_rfl
  have hA8 : (0x0a42#32 - 0x1000#32) + 0x1000#32 = 0x0a42#32 := by decide
  obtain ⟨c6, sh6, ks6, s', r0', r1', m0', m1', m2', uPriv, hE6, hR6, hpc6, hs'L, hs'Mod, hsp6,
      _, hdm6, hf6, hf6o, hev6, hfl6, hdom6, hoff6⟩ :=
    bcRun_io (cid := 2) (Or.inl rfl) bcE8C2RProg (sp := c2Sp) (bcOff := 0x0a42#32 - 0x1000#32)
      (ra := bv32 (2 * 1205)) (r0Old := r0) (r1Old := r1) (m0 := m0) (m1 := m1) (m2 := m2)
      (s := s1)
      (R := (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆
        HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
        HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
        HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆ WordsAt 0x0a90#32 constNWords ⋆
        CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆ CombTableAt 0x0cb0#32 (c23TblHi 2)) ⋆ R)
      hR5 (hdm5 ▸ hdm4 ▸ hloc3) hpc5 c2Sp_aligned (by decide) (by decide) c2SlotNe0 hs1Len
      (by rw [hr5]; rget_simp; exact hsp4) (by rw [hr5]; rget_simp; exact ha0_4)
      (by rw [hr5]; rget_simp; decide)
      (by rw [hdm5, hdm4, hA8, hU1]; rw [hRoBc] at hdm3; ecancel)
      (by rw [hsh5f, hsh4f, hf3o 2 (by decide), hsh2f, hsh1f]; exact hf2)
  have hEall := coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6
  have hPcs : (((((blockPcs 0#32 (2 * 1200) [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩)] ++
      [bv32 (2 * 1201)]) ++ c2Pop19_8Pcs) ++
      blockPcs 0#32 (2 * 1202) [(4, ⟨.ADDI .a0 .x0 (.int64 (-1470))⟩)]) ++
      [bv32 (2 * 1204)]) ++ bcRunPcs bcE8C2RProg) = c2Wave8Pcs := by
    simp only [blockPcs, BitVec.zero_add, c2Wave8Pcs, List.append_assoc, List.cons_append,
      List.nil_append]
  have hE8 := evalBcMod_bcE8C2R (fun i => evalWords32 (s1 i) % p256)
  have h4Mod : evalWords32 (s' 4) % p256 = montMul (evalWords32 (s 4)) (evalWords32 (s 2)) := by
    have h := (hs'Mod 4).trans hE8.1
    dsimp only [s1] at h
    have hm : ∀ a b, montMul (a % p256) (b % p256) = montMul a b := fun a b => by
      change ((a % p256) * (b % p256) * p256RInv) % p256 = (a * b * p256RInv) % p256
      simp only [Nat.mul_mod, Nat.mod_mod]
    simpa only [Nat.mod_mod, hm, Fin.reduceEq, ↓reduceIte] using h
  have h6Mod : evalWords32 (s' 6) % p256 =
      montSqr (fpSub (evalWords32 (s 6)) (evalWords32 s1Ws)) := by
    have h := (hs'Mod 6).trans hE8.2
    dsimp only [s1] at h
    simpa only [Nat.mod_mod, Fin.reduceEq, ↓reduceIte, fpSub] using h
  have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
  have f3 : sh3.filter = shared₀.filter := by rw [hfl3, hsh2fl, hsh1fl]
  have hoffAll := bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, hdm4, d3 a])
    (by rw [hsh5fl, hsh4fl, f3])
    (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) (by rw [hsh4fl, f3])
      (bioOffDmemPreserved_trans'' d3 f3
        (bioOff2_eq (hdm2.trans hdm1) (by rw [hsh2fl, hsh1fl])
          (bioOff2_eq hdm1 hsh1fl hoff1 hoff2) hoff3) hoff4) hoff5) hoff6
  exact ⟨c6, sh6, ks6, s', r0', r1', m0', m1', m2', uPriv,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR6, by rw [hpc6]; decide, hs'L, hs'Mod 0, hs'Mod 1, hs'Mod 2, hs'Mod 3, h4Mod, h6Mod, hsp6,
    by rw [hA8] at hdm6; rw [hRoBc]; ecancel, hf6,
    by rw [hf6o 3 (by decide), hsh5f, hsh4f]; exact hf3',
    fun f h2 h3 => by rw [hf6o f h2, hsh5f, hsh4f, hf3o f h3, hsh2f, hsh1f],
    by rw [hev6, hsh5e, hsh4e, hev3, hsh2e, hsh1e], by rw [hfl6, hsh5fl, hsh4fl, f3],
    fun a => by rw [hdom6 a, hdm5, hdm4, d3 a], hoffAll⟩

/-! ## 6. Wave 9a (`0x096a .. 0x0976`): Pop `H^2 ← x19`, `s 7 := ZZ_final` -/

theorem c2Wave9a_e8PopH2MulZZ_io {m2 r0 r1 : BitVec 32} {s : Fin 8 → List (BitVec 32)}
    {h2Ws rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1205)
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
      ks'.pc = pc2 1211 ∧ zzFin.length = 8 ∧
      evalWords32 zzFin % p256 = montMul (evalWords32 (s 4)) (evalWords32 h2Ws) ∧
      (ks'.data.dmem =⋆
        Eq ((UInt32.ofBitVec (bv32 (2 * 1211))).At (c2Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec (c2Sp + 224#32)).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (c2Sp - 4#32)) ⋆
        Slots8 c2Sp (fun i => if i = 7 then zzFin else s i) ⋆ R) ∧
      ks'.data.regs.get .sp = c2Sp ∧ (shared'.fifos.get 2).entries = [] ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 2 → f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, cA0Pop, cJalPop, cSetMul, cJalMul, _⟩ :=
    c2_p2e8_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cA0Pop (P := fun ms =>
      ms.pc = pc2 1206 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 224#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 224#32) (by rw [hsp]; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp; exact hsp⟩, by sl_pcs⟩)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 (hdm1 ▸ hlocal₀) hpc1 cJalPop (tgtOff := 2 * 1082) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := hdm2 ▸ hdm1 ▸ hlocal₀
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, hf3', hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    c2Pop19_8_io (ptr := c2Sp + 224#32) (sp := c2Sp) (ra := bv32 (2 * 1207))
      (olds := s 7) (vs := h2Ws) (rest3 := rest3)
      (R := Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8Except c2Sp s 7 ⋆ R)
      hR2 hloc2 hpc2 (by decide) (by decide) (hsL 7) hh2L
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp; decide)
      (by rw [hdm2,
        hdm1]; rw [slots8_focus c2Sp s 7] at hmem; dsimp only [slotAddr] at hmem; ecancel)
      (by rw [hsh2f, hsh1f]; exact hf3)
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  let s1 : Fin 8 → List (BitVec 32) := fun i => if i = 7 then h2Ws else s i
  have hs1Len : ∀ i : Fin 8, (s1 i).length = 8 := fun i => by
    dsimp only [s1]; by_cases h : i = 7 <;> simp [h, hh2L, hsL i]
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha0_4, ha1_4, ha2_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cSetMul (P := fun ms =>
      ms.pc = pc2 1210 ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 224#32 ∧ ms.data.regs.get .a1 = c2Sp + 128#32 ∧
      ms.data.regs.get .a2 = c2Sp + 224#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 224#32) (by rw [hsp3]; rfl) ?_
      rintro _ rfl
      refine sl_addi (v := c2Sp + 128#32) (by rget_simp; rw [hsp3]; rfl) ?_
      rintro _ rfl
      refine sl_add (v := c2Sp + 224#32) (by rget_simp) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp, by rget_simp,
        by rget_simp; exact hsp3⟩, by sl_pcs⟩)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 (hdm4 ▸ hloc3) hpc4 cJalMul (tgtOff := 2 * 224) (by decide) (by decide)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  obtain ⟨c6, sh6, ks6, zzFin, uPriv, hE6, hR6, hpc6, hzzL, _, _, hzzMod, hdm6, _, hsp6, _, hf6,
      hf6o, hev6, hfl6, hdom6, hoff6⟩ :=
    feMul_io (cid := 2) (Or.inl rfl) (sp := c2Sp) (outPtr := c2Sp + 224#32)
      (aPtr := c2Sp + 128#32) (bPtr := c2Sp + 224#32) (ra := bv32 (2 * 1211))
      (oldWs := s1 7) (as_ := s1 4) (bs := s1 7) (R := Slots8Except c2Sp s1 7 ⋆ R)
      hR5 (hdm5 ▸ hdm4 ▸ hloc3) hpc5 c2Sp_aligned (by decide) (by decide) (by decide) (by decide)
      (by decide) (hs1Len 7) (hs1Len 4) (hs1Len 7) (by rw [hr5]; rget_simp; exact hsp4)
      (by rw [hr5]; rget_simp; exact ha0_4) (by rw [hr5]; rget_simp; exact ha1_4)
      (by rw [hr5]; rget_simp; exact ha2_4) (by rw [hr5]; rget_simp; decide)
      (by
        have hU : Slots8 c2Sp s1 = WordsAt (c2Sp + 224#32) h2Ws ⋆ Slots8Except c2Sp s 7 :=
          (slots8_update_eq c2Sp s 7 h2Ws).symm
        have hEq : ks3.data.dmem =⋆ Slots8 c2Sp s1 ⋆
            Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆
            Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
            Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ R := by rw [hU]; ecancel
        rw [hdm5, hdm4]; rw [slots8_focus c2Sp s1 7] at hEq
        dsimp only [slotAddr] at hEq; exact (congrFun (by ac_rfl) _).mp hEq)
      (slots8_frameRead8 c2Sp s1 hs1Len R 7 4) (slots8_frameRead8 c2Sp s1 hs1Len R 7 7)
      (by rw [hsh5f, hsh4f, hf3o 2 (by decide), hsh2f, hsh1f]; exact hf2)
  have hEall := coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6
  have hPcs : (((((blockPcs 0#32 (2 * 1205) [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩)] ++
      [bv32 (2 * 1206)]) ++ c2Pop19_8Pcs) ++
      blockPcs 0#32 (2 * 1207) [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩),
        (2, ⟨.ADDI .a1 .sp (.int64 128)⟩), (2, ⟨.ADD .a2 .x0 .a0⟩)]) ++
      [bv32 (2 * 1210)]) ++ feMulPcs) = c2Wave9aPcs := by
    simp only [blockPcs, BitVec.zero_add, c2Wave9aPcs, List.append_assoc, List.cons_append,
      List.nil_append]
  have hUpd : Slots8 c2Sp (fun i => if i = 7 then zzFin else s i) =
      WordsAt (c2Sp + 224#32) zzFin ⋆ Slots8Except c2Sp s1 7 := by
    have hEqFn : (fun i => if i = 7 then zzFin else s i) = slotsUpdate s1 7 zzFin := by
      funext i; dsimp only [s1, slotsUpdate]; by_cases h : i = 7 <;> simp [h]
    rw [hEqFn, (slots8_update_eq c2Sp s1 7 zzFin).symm]
    rfl
  have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
  have f3 : sh3.filter = shared₀.filter := by rw [hfl3, hsh2fl, hsh1fl]
  have hoffAll := bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, hdm4, d3 a])
    (by rw [hsh5fl, hsh4fl, f3])
    (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) (by rw [hsh4fl, f3])
      (bioOffDmemPreserved_trans'' d3 f3
        (bioOff2_eq (hdm2.trans hdm1) (by rw [hsh2fl, hsh1fl])
          (bioOff2_eq hdm1 hsh1fl hoff1 hoff2) hoff3) hoff4) hoff5) hoff6
  exact ⟨c6, sh6, ks6, zzFin, uPriv,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR6, by rw [hpc6]; decide, hzzL, hzzMod, by rw [hUpd]; ecancel, hsp6, hf6,
    by rw [hf6o 3 (by decide), hsh5f, hsh4f]; exact hf3',
    fun f h2 h3 => by rw [hf6o f h2, hsh5f, hsh4f, hf3o f h3, hsh2f, hsh1f],
    by rw [hev6, hsh5e, hsh4e, hev3, hsh2e, hsh1e], by rw [hfl6, hsh5fl, hsh4fl, f3],
    fun a => by rw [hdom6 a, hdm5, hdm4, d3 a], hoffAll⟩

/-! ## 7. Wave 9b (`0x0976 .. 0x097c → 0x085a`): Wait `ev1` + Setup `c2_push16_n(R^2, ZZ_final)` -/

theorem c2Wave9b_e8WaitEv1SetupPush16_io {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1211)
    (hsp : ks₀.data.regs.get .sp = c2Sp)
    (hready : (2#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave9bPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.evWait 2#32 shared₀.aggregatedEvents, .evClr 2#24] c2Wave9bPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 1069 ∧ ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = c2Sp ∧ ks'.data.regs.get .a0 = c2Sp + 192#32 ∧
      ks'.data.regs.get .a2 = 16#32 ∧ ks'.data.regs.get .ra = bv32 (2 * 1215) ∧
      shared'.fifos = shared₀.fifos ∧ shared'.eventBits = shared₀.eventBits &&& ~~~2#24 ∧
      shared'.filter = shared₀.filter ∧ bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cJalEv1, cSetup, cJalPush, _⟩ :=
    c2_p2e8_chks
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, hsp2, hf2, hev2, hfl2, hoff2⟩ :=
    c2_call_waitEv1 hrel₀ hlocal₀ hpc₀ hsp cJalEv1 (by decide) (by decide) (by decide) (by decide)
      hready
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, ha0_3, ha2_3, hsp3⟩, _, hoff3⟩ :=
    step_pureSL hR2 (hdm2 ▸ hlocal₀) hpc2 cSetup (P := fun ms =>
      ms.pc = pc2 1214 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 192#32 ∧ ms.data.regs.get .a2 = 16#32 ∧
      ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 192#32) (by rw [hsp2]; rfl) ?_
      rintro _ rfl
      refine sl_addi (v := 16#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, hdm2, by rget_simp, by rget_simp,
        by rget_simp; exact hsp2⟩, by sl_pcs⟩)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hr4, hdm4, _, hoff4⟩ :=
    step_pureJal hR3 (hdm3 ▸ hlocal₀) hpc3 cJalPush (tgtOff := 2 * 1069) (by decide) (by decide)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR hE2 hE3) hE4
  have hPcs : ((([bv32 (2 * 1211)] ++ c2WaitEv1Pcs) ++
      blockPcs 0#32 (2 * 1212) [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩),
        (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)]) ++ [bv32 (2 * 1214)]) = c2Wave9bPcs := by
    simp only [blockPcs, BitVec.zero_add, c2Wave9bPcs, List.append_assoc, List.cons_append,
      List.nil_append]
  exact ⟨c4, sh4, ks4, fun clks hlen =>
      coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR4, hpc4, hdm4.trans hdm3, by rw [hr4]; rget_simp; exact hsp3,
    by rw [hr4]; rget_simp; exact ha0_3, by rw [hr4]; rget_simp; exact ha2_3,
    by rw [hr4]; rget_simp; decide, by rw [hsh4f, hsh3f, hf2], by rw [hsh4e, hsh3e, hev2],
    by rw [hsh4fl, hsh3fl, hfl2],
    bioOff2_eq hdm3 (by rw [hsh3fl, hfl2]) (bioOff2_eq hdm2 hfl2 hoff2 hoff3) hoff4⟩

/-! ## 8. Wave 10 (`0x097e .. 0x098e → 0x085a`): `bc_dbl_xzz(Q23)` + `ev5` + Setup `push16(16w)` -/

theorem c2Wave10_dblXzzEv5SetupPush16_io {m0 m1 m2 r0 r1 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1215)
    (hsp : ks₀.data.regs.get .sp = c2Sp) (hsL : ∀ i : Fin 8, (s i).length = 8)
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
      ks'.pc = pc2 1069 ∧ (∀ i : Fin 8, (s' i).length = 8) ∧
      evalWords32 (s' 0) % p256 = D.X ∧ evalWords32 (s' 1) % p256 = D.ZZ ∧
      ks'.data.regs.get .sp = c2Sp ∧ ks'.data.regs.get .a0 = c2Sp ∧
      ks'.data.regs.get .a2 = 16#32 ∧ ks'.data.regs.get .ra = bv32 (2 * 1224) ∧
      (ks'.data.dmem =⋆ Core2Rodata ⋆
        Eq ((UInt32.ofBitVec m0').At (c2Sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0').At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1').At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s' ⋆ R) ∧
      (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ||| ((32#32).extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧ (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  intro Q23 D
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      cBcA0, cJalBc, cEvLi, cEvSet, cSetup, cJalPush⟩ := c2_p2e8_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cBcA0 (P := fun ms =>
      ms.pc = pc2 1217 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = 0x0a4a#32 - 0x1000#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := 0x0a4a#32 - 0x1000#32) (by rget_simp; decide) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp; exact hsp⟩, by sl_pcs⟩)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 (hdm1 ▸ hlocal₀) hpc1 cJalBc (tgtOff := 2 * 712) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := hdm2 ▸ hdm1 ▸ hlocal₀
  have hRoBc : Core2Rodata = HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
      (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆ HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
       HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
       HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆ WordsAt 0x0a90#32 constNWords ⋆
       CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆ CombTableAt 0x0cb0#32 (c23TblHi 2)) := by
    unfold Core2Rodata
    ac_rfl
  have hA10 : (0x0a4a#32 - 0x1000#32) + 0x1000#32 = 0x0a4a#32 := by decide
  obtain ⟨c3, sh3, ks3, s', r0', r1', m0', m1', m2', uPriv, hE3, hR3, hpc3, hs'L, hs'Mod, hsp3,
      _, hdm3, hf3, hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    bcRun_io (cid := 2) (Or.inl rfl) bcDblXzzProg (sp := c2Sp) (bcOff := 0x0a4a#32 - 0x1000#32)
      (ra := bv32 (2 * 1218)) (r0Old := r0) (r1Old := r1) (m0 := m0) (m1 := m1) (m2 := m2)
      (s := s)
      (R := (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆
        HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
        HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
        HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆ WordsAt 0x0a90#32 constNWords ⋆
        CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆ CombTableAt 0x0cb0#32 (c23TblHi 2)) ⋆ R)
      hR2 hloc2 hpc2 c2Sp_aligned (by decide) (by decide) c2SlotNe0 hsL
      (by rw [hr2]; rget_simp; exact hsp1) (by rw [hr2]; rget_simp; exact ha0_1)
      (by rw [hr2]; rget_simp; decide)
      (by rw [hdm2, hdm1, hA10]; rw [hRoBc] at hmem; ecancel)
      (by rw [hsh2f, hsh1f]; exact hf2)
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha3_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cEvLi (P := fun ms =>
      ms.pc = pc2 1220 ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a3 = 32#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := 32#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp; exact hsp3⟩, by sl_pcs⟩)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hd5, hf5, hev5, hfl5, hoff5⟩ :=
    step_evSet_ex (v := 32#32) hR4 hpc4 (Or.inl rfl) cEvSet (by decide) ha3_4
  have hdm5 : ks5.data.dmem = ks3.data.dmem := (congrArg MachineData.dmem hd5).trans hdm4
  have hsp5 : ks5.data.regs.get .sp = c2Sp := by
    rw [congrArg MachineData.regs hd5]
    exact hsp4
  obtain ⟨c6, sh6, ks6, hE6, hR6, ⟨hpc6, hdm6, ha0_6, ha2_6, hsp6⟩, _, hoff6⟩ :=
    step_pureSL hR5 (hdm5 ▸ hloc3) hpc5 cSetup (P := fun ms =>
      ms.pc = pc2 1223 ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp ∧ ms.data.regs.get .a2 = 16#32 ∧
      ms.data.regs.get .sp = c2Sp) (by
      refine sl_add (v := c2Sp) (by rget_simp; exact hsp5) ?_
      rintro _ rfl
      refine sl_addi (v := 16#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, hdm5, by rget_simp, by rget_simp,
        by rget_simp; exact hsp5⟩, by sl_pcs⟩)
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
    step_pureJal hR6 (hdm6 ▸ hloc3) hpc6 cJalPush (tgtOff := 2 * 1069) (by decide) (by decide)
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain
    (coreIoExec_chain_nilR (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5)
    hE6) hE7
  have hPcs : (((((blockPcs 0#32 (2 * 1215) [(4, ⟨.ADDI .a0 .x0 (.int64 (-1462))⟩)] ++
      [bv32 (2 * 1217)]) ++ bcRunPcs bcDblXzzProg) ++
      blockPcs 0#32 (2 * 1218) [(4, ⟨.ADDI .a3 .x0 (.int64 32)⟩)]) ++ [bv32 (2 * 1220)]) ++
      blockPcs 0#32 (2 * 1221) [(2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)]) ++
      [bv32 (2 * 1223)] = c2Wave10Pcs := by
    simp only [blockPcs, BitVec.zero_add, c2Wave10Pcs, List.append_assoc, List.cons_append,
      List.nil_append]
  have hDbl := evalBcMod_bcDblXzz (fun i => evalWords32 (s i) % p256)
  simp only [Nat.mod_mod] at hDbl
  have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
  have f3 : sh3.filter = shared₀.filter := by rw [hfl3, hsh2fl, hsh1fl]
  have f5 : sh5.filter = shared₀.filter := by rw [hfl5, hsh4fl, f3]
  have hoffAll := bioOffDmemPreserved_trans'' (fun a => by rw [hdm6, d3 a]) (by rw [hsh6fl, f5])
    (bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, d3 a]) f5
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) (by rw [hsh4fl, f3])
        (bioOffDmemPreserved_trans'' d3 f3
          (bioOff2_eq (hdm2.trans hdm1) (by rw [hsh2fl, hsh1fl])
            (bioOff2_eq hdm1 hsh1fl hoff1 hoff2) hoff3) hoff4) hoff5) hoff6) hoff7
  exact ⟨c7, sh7, ks7, s', r0', r1', m0', m1', m2', uPriv,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR7, hpc7, hs'L, (hs'Mod 0).trans hDbl.1, (hs'Mod 1).trans hDbl.2,
    by rw [hr7]; rget_simp; exact hsp6, by rw [hr7]; rget_simp; exact ha0_6,
    by rw [hr7]; rget_simp; exact ha2_6, by rw [hr7]; rget_simp; decide,
    by rw [hA10] at hdm3; rw [hdm7, hdm6, hRoBc]; ecancel,
    by rw [hsh7f, hsh6f, hf5, hsh4f]; exact hf3,
    fun f hf => by rw [hsh7f, hsh6f, hf5, hsh4f, hf3o f hf, hsh2f, hsh1f],
    by rw [hsh7e, hsh6e, hev5, hsh4e, hev3, hsh2e, hsh1e], by rw [hsh7fl, hsh6fl, f5],
    fun a => by rw [hdm7, hdm6, d3 a], hoffAll⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
