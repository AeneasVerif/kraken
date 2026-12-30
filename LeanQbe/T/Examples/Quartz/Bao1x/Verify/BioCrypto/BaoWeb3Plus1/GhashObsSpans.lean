/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.GhashObsBridgeCore
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Straight-Line & Subroutine `CtReach` Spans for Core 3 GHASH Obs (`BaoWeb3Plus1.GhashObsSpans`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

local infixr:65 " ⬝ " => CtReach.trans

private theorem ctReach_eq_leak' {s1 s2 : MachineState 32} {L1 L2 : LeakTrace 32}
    (h : CtReach s1 s2 L1) (heq : L1 = L2) : CtReach s1 s2 L2 := heq ▸ h

@[local simp] private theorem gpl_nil : GhashPureLeak [] := ghashPureLeak_nil
@[local simp] private theorem gpl_append {L₁ L₂ : LeakTrace 32} :
    GhashPureLeak (L₁ ++ L₂) ↔ GhashPureLeak L₁ ∧ GhashPureLeak L₂ :=
  ⟨fun h => ⟨fun e he => h e (List.mem_append_left _ he),
    fun e he => h e (List.mem_append_right _ he)⟩, fun h => ghashPureLeak_append h.1 h.2⟩
@[local simp] private theorem gpl_fetch {pc : BitVec 32} {sz : Nat} {L : LeakTrace 32} :
    GhashPureLeak (.fetch pc sz :: L) ↔
      (pc.toNat ∈ ghashValidPcs ∧ isGhashClkPc pc = false) ∧ GhashPureLeak L :=
  ⟨fun h => ⟨h _ (List.mem_cons_self ..), fun e he => h e (List.mem_cons_of_mem _ he)⟩,
    fun ⟨h0, hL⟩ e he => (List.mem_cons.mp he).elim (· ▸ h0) (hL e)⟩
@[local simp] private theorem gpl_load {a : BitVec 32} {w : MemWidth} {L : LeakTrace 32} :
    GhashPureLeak (.load a w :: L) ↔ GhashPureLeak L :=
  ⟨fun h e he => h e (List.mem_cons_of_mem _ he),
    fun hL e he => (List.mem_cons.mp he).elim (· ▸ trivial) (hL e)⟩
@[local simp] private theorem gpl_store {a : BitVec 32} {w : MemWidth} {L : LeakTrace 32} :
    GhashPureLeak (.store a w :: L) ↔ 0x02D0 ≤ a.toNat ∧ GhashPureLeak L :=
  ⟨fun h => ⟨h _ (List.mem_cons_self ..), fun e he => h e (List.mem_cons_of_mem _ he)⟩,
    fun ⟨h0, hL⟩ e he => (List.mem_cons.mp he).elim (· ▸ h0) (hL e)⟩
@[local simp] private theorem gpl_branch {b : Bool} {L : LeakTrace 32} :
    GhashPureLeak (.branch b :: L) ↔ GhashPureLeak L :=
  ⟨fun h e he => h e (List.mem_cons_of_mem _ he),
    fun hL e he => (List.mem_cons.mp he).elim (· ▸ trivial) (hL e)⟩
@[local simp] private theorem gpl_jump {L : LeakTrace 32} :
    GhashPureLeak (.jump :: L) ↔ GhashPureLeak L :=
  ⟨fun h e he => h e (List.mem_cons_of_mem _ he),
    fun hL e he => (List.mem_cons.mp he).elim (· ▸ trivial) (hL e)⟩

private theorem bv32_and_bit (x : BitVec 32) (k : Nat) (hk : k < 32) :
    ((x &&& (1#32 <<< k)) != 0#32) = x.getLsbD k := by
  have h1 : x &&& (1#32 <<< k) = if x.getLsbD k then 1#32 <<< k else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit : (1#32 <<< k : BitVec 32).getLsbD i = decide (i = k) := by
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases hik : i = k
      · subst hik
        simp
      · by_cases hlt : i < k
        · simp [Nat.not_le_of_lt hlt, hik]
        · simp [hik, show i - k ≠ 0 by omega, BitVec.getLsbD_one]
    cases hb : x.getLsbD k <;> by_cases hik : i = k <;> simp_all
  rw [h1]
  cases x.getLsbD k with
  | false => rfl
  | true =>
    simp only [↓reduceIte, bne_iff_ne, ne_eq]
    intro h0
    have := congrArg (fun v : BitVec 32 => v.getLsbD k) h0
    simp [hk] at this

private theorem frR_get {r1 r2 : RegFile 32}
    (h : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x9 → r ≠ .x10 →
      r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r1.get r = r2.get r)
    {r : Reg} (hr : r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x12) : r1.get r = r2.get r := by
  rcases hr with rfl | rfl | rfl | rfl <;>
    exact h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)

private theorem cBeq {d : MachineData 32} {pc sz tgt : Nat} {r1 r2 : Reg} {imm : Int64}
    {taken : Bool}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.BEQ r1 r2 (.int64 imm)⟩))
    (hc : (d.regs.get r1 == d.regs.get r2) = taken)
    (ht : (Int64.ofNat pc + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt := by decide)
    (hfit : pc + sz < 2 ^ 32 := by decide) (htgtLt : tgt < 2 ^ 32 := by decide)
    (htgtEven : tgt % 2 = 0 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨d, Int64.ofNat (if taken then tgt else pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .branch taken] :=
  ct_branch hfit htgtLt htgtEven hfd (.inl ⟨r1, r2, imm, rfl, hc, ht⟩)

private theorem cBne {d : MachineData 32} {pc sz tgt : Nat} {r1 r2 : Reg} {imm : Int64}
    {taken : Bool}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.BNE r1 r2 (.int64 imm)⟩))
    (hc : (d.regs.get r1 != d.regs.get r2) = taken)
    (ht : (Int64.ofNat pc + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt := by decide)
    (hfit : pc + sz < 2 ^ 32 := by decide) (htgtLt : tgt < 2 ^ 32 := by decide)
    (htgtEven : tgt % 2 = 0 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨d, Int64.ofNat (if taken then tgt else pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .branch taken] :=
  ct_branch hfit htgtLt htgtEven hfd (.inr (.inl ⟨r1, r2, imm, rfl, hc, ht⟩))

private theorem cBltu {d : MachineData 32} {pc sz tgt : Nat} {r1 r2 : Reg} {imm : Int64}
    {taken : Bool}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.BLTU r1 r2 (.int64 imm)⟩))
    (hc : (d.regs.get r1).ult (d.regs.get r2) = taken)
    (ht : (Int64.ofNat pc + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt := by decide)
    (hfit : pc + sz < 2 ^ 32 := by decide) (htgtLt : tgt < 2 ^ 32 := by decide)
    (htgtEven : tgt % 2 = 0 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨d, Int64.ofNat (if taken then tgt else pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .branch taken] :=
  ct_branch hfit htgtLt htgtEven hfd (.inr (.inr (.inr (.inr (.inl ⟨r1, r2, imm, rfl, hc, ht⟩)))))

private theorem cBgeu {d : MachineData 32} {pc sz tgt : Nat} {r1 r2 : Reg} {imm : Int64}
    {taken : Bool}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.BGEU r1 r2 (.int64 imm)⟩))
    (hc : (!(d.regs.get r1).ult (d.regs.get r2)) = taken)
    (ht : (Int64.ofNat pc + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt := by decide)
    (hfit : pc + sz < 2 ^ 32 := by decide) (htgtLt : tgt < 2 ^ 32 := by decide)
    (htgtEven : tgt % 2 = 0 := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩ ⟨d, Int64.ofNat (if taken then tgt else pc + sz)⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .branch taken] :=
  ct_branch hfit htgtLt htgtEven hfd (.inr (.inr (.inr (.inr (.inr ⟨r1, r2, imm, rfl, hc, ht⟩)))))

private theorem cJal {d : MachineData 32} {pc sz tgt : Nat} {rd : Reg} {imm : Int64}
    (hfd : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (hfit : pc + sz < 2 ^ 32 := by decide) (htgtLt : tgt < 2 ^ 32 := by decide)
    (htgtEven : tgt % 2 = 0 := by decide)
    (htgt : ((Int64.ofNat pc + imm).toBitVec.setWidth 32) = BitVec.ofNat 32 tgt := by decide) :
    CtReach ⟨d, Int64.ofNat pc⟩
      ⟨{ d with regs := d.regs.set rd (BitVec.ofNat 32 (pc + sz)) }, Int64.ofNat tgt⟩
      [.fetch (BitVec.ofNat 32 pc) sz, .jump] :=
  ct_jal hfit htgtLt htgtEven hfd htgt

private theorem rebuild_table_step {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    {a2Old a2New : BitVec 32} {base : Nat} {v : BitVec 128}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hadd : a2Old + 0x0400#32 = a2New) (hshr : a2New >>> 12 = 0#32)
    (hbl : 12 ≤ base) (hbh : base + 4 * 64 ≤ 844)
    (hba : a2New = 0x2D0#32 + BitVec.ofNat 32 (4 * base))
    (hsp : regs.get .x2 = 0x02D0#32) (hgp : regs.get .x3 = 0xE1000000#32)
    (htp : regs.get .x4 = 32#32) (ha2 : regs.get .x12 = a2Old)
    (hv : (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11) = bv128ToWords4 v) :
    ∃ (rT : RegFile 32) (sT : Fin 844 → BitVec 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x9c⟩
        ⟨⟨rT, mkGhashMem { m with sram := sT }, csrs⟩, Int64.ofNat 0x9c⟩
        ([.fetch 0x9c#32 4, .fetch 0xa0#32 4, .fetch 0xa4#32 2, .branch true,
          .fetch 0x9a#32 2, .jump] ++ buildTableLeak base 6 0x9c#32) ∧
      (rT.get .x8, rT.get .x9, rT.get .x10, rT.get .x11) = bv128ToWords4 (mulXIter 6 v) ∧
      SramHasTable sT base 6 v ∧
      (∀ i : Fin 844, i.val < 6 ∨ (10 ≤ i.val ∧ i.val < base) ∨ base + 4 * 64 ≤ i.val →
        sT i = m.sram i) ∧
      rT.get .x2 = 0x02D0#32 ∧ rT.get .x3 = 0xE1000000#32 ∧
      rT.get .x4 = 32#32 ∧ rT.get .x12 = a2New ∧ GhashPureLeak (buildTableLeak base 6 0x9c#32) := by
  let r1 := regs.set .x12 a2New
  let r2 := r1.set .x14 0#32
  let r3 := r2.set .x1 0x9c#32
  have j0 := ct_addi_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := a2New) dec_0x9c.1
    (by simp [ha2, hadd])
  have j1 := ct_srli_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := 0#32) dec_0xa0.1 (by simp [r1, hshr])
  have j2 := cBeq (d := ⟨r2, mkGhashMem m, csrs⟩) (tgt := 0x9a) (taken := true) dec_0xa4.1
    (by simp [r2])
  have j3 := cJal (d := ⟨r2, mkGhashMem m, csrs⟩) (tgt := 0x22c) dec_0x9a.1
  obtain ⟨rT, sT, hT, hVT, hTab, hFrS, hFrR, hPT⟩ :=
    build_table_spec hcfg (regs := r3) (m := m) (csrs := csrs) hdma (base := base) (w := 6) (v := v)
      (ra := 0x9c#32) (by decide) (by decide) hbl hbh (by decide) (by simp +zetaDelta [hsp])
      (by simp +zetaDelta [hgp]) (by simp +zetaDelta [htp]) (by simp +zetaDelta [hba])
      (by simp +zetaDelta) (by simpa [r3, r2, r1] using hv)
  rw [int64_ofNat_zx 0x9c (by decide)] at hT
  exact ⟨rT, sT, ctReach_eq_leak' (j0 ⬝ j1 ⬝ j2 ⬝ j3 ⬝ hT) (by simp), hVT, hTab, hFrS,
    (frR_get hFrR (.inl rfl)).trans (by simp +zetaDelta [hsp]),
    (frR_get hFrR (.inr (.inl rfl))).trans (by simp +zetaDelta [hgp]),
    (frR_get hFrR (.inr (.inr (.inl rfl)))).trans (by simp +zetaDelta [htp]),
    (frR_get hFrR (.inr (.inr (.inr rfl)))).trans (by simp +zetaDelta), hPT⟩

@[expose] public section

theorem obs_rebuild_tables_core_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32} {h : BitVec 128}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32)
    (hH : (m.mbBody ⟨5, by decide⟩, m.mbBody ⟨6, by decide⟩,
           m.mbBody ⟨7, by decide⟩, m.mbBody ⟨8, by decide⟩) = bv128ToWords4 h) :
    ∃ (regs' : RegFile 32) (sram' : Fin 844 → BitVec 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x84⟩
        ⟨⟨regs', mkGhashMem { m with sram := sram' }, csrs⟩,
          Int64.ofNat 0xac⟩ rebuildTablesCoreLeak ∧
      SramHasShoupTables sram' h ∧ regs'.get .x2 = 0x02D0#32 ∧
      (∀ i : Fin 844, (i.val < 6 ∧ i.val ≠ 3) ∨ i.val = 10 ∨ i.val = 11 → sram' i = m.sram i) ∧
      GhashPureLeak rebuildTablesCoreLeak := by
  let m0 := { m with sram := wordArrSet m.sram ⟨3, by decide⟩ (regs.get .x15) }
  let r1 := regs.set .x8 (m.mbBody ⟨5, by decide⟩)
  let r2 := r1.set .x9 (m.mbBody ⟨6, by decide⟩)
  let r3 := r2.set .x10 (m.mbBody ⟨7, by decide⟩)
  let r4 := r3.set .x11 (m.mbBody ⟨8, by decide⟩)
  let r5 := r4.set .x3 0xE1000000#32
  let r6 := r5.set .x12 0x0400#32
  let r7 := r6.set .x4 32#32
  let r8 := r7.set .x1 0x9c#32
  have i0 := ct_sw_sram_f (idx := ⟨3, by decide⟩) (regs := regs) (m := m) (csrs := csrs)
    hcfg hdma dec_0x84.1 (by simp [hsp])
  have i1 := ct_lw_mbBody_f (idx := ⟨5, by decide⟩) (regs := regs) (m := m0) (csrs := csrs)
    hcfg hdma dec_0x86.1 (by simp [ha3])
  have i2 := ct_lw_mbBody_f (idx := ⟨6, by decide⟩) (regs := r1) (m := m0) (csrs := csrs)
    hcfg hdma dec_0x88.1 (by simp +zetaDelta [ha3])
  have i3 := ct_lw_mbBody_f (idx := ⟨7, by decide⟩) (regs := r2) (m := m0) (csrs := csrs)
    hcfg hdma dec_0x8a.1 (by simp +zetaDelta [ha3])
  have i4 := ct_lw_mbBody_f (idx := ⟨8, by decide⟩) (regs := r3) (m := m0) (csrs := csrs)
    hcfg hdma dec_0x8c.1 (by simp +zetaDelta [ha3])
  have i5 := ct_lui_v (d := ⟨r4, mkGhashMem m0, csrs⟩) (v := 0xE1000000#32) dec_0x8e.1 (by decide)
  have i6 := ct_addi_v (d := ⟨r5, mkGhashMem m0, csrs⟩) (v := 0x0400#32) dec_0x92.1 (by simp)
  have i7 := ct_addi_v (d := ⟨r6, mkGhashMem m0, csrs⟩) (v := 32#32) dec_0x96.1 (by simp)
  have i8 := cJal (d := ⟨r7, mkGhashMem m0, csrs⟩) (tgt := 0x22c) dec_0x9a.1
  obtain ⟨rT3, sT3, hT3, hVT3, hTab3, hFrST3, hFrRT3, hPT3⟩ :=
    build_table_spec hcfg (regs := r8) (m := m0) (csrs := csrs) hdma (base := 76) (w := 6) (v := h)
      (ra := 0x9c#32) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp +zetaDelta [hsp]) (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta)
      (by simp +zetaDelta) (by simpa [r8, r7, r6, r5, r4, r3, r2, r1] using hH)
  obtain ⟨rT2, sT2, hStep2, hVT2, hTab2, hFrST2, hsp2, hgp2, htp2, ha2_2, hPT2⟩ :=
    rebuild_table_step hcfg (regs := rT3) (m := { m0 with sram := sT3 }) (csrs := csrs)
      (a2Old := 0x0400#32) (a2New := 0x0800#32) (base := 332) (v := mulXIter 6 h) hdma
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((frR_get hFrRT3 (.inl rfl)).trans (by simp +zetaDelta [hsp]))
      ((frR_get hFrRT3 (.inr (.inl rfl))).trans (by simp +zetaDelta))
      ((frR_get hFrRT3 (.inr (.inr (.inl rfl)))).trans (by simp +zetaDelta))
      ((frR_get hFrRT3 (.inr (.inr (.inr rfl)))).trans (by simp +zetaDelta)) hVT3
  obtain ⟨rT1, sT1, hStep1, hVT1, hTab1, hFrST1, hsp1, hgp1, _, ha2_1, hPT1⟩ :=
    rebuild_table_step hcfg (regs := rT2) (m := { m0 with sram := sT2 }) (csrs := csrs)
      (a2Old := 0x0800#32) (a2New := 0x0C00#32) (base := 588) (v := mulXIter 12 h) hdma
      (by decide) (by decide) (by decide) (by decide) (by decide) hsp2 hgp2 htp2 ha2_2
      (by rw [hVT2, ← mulXIter_add])
  let mT1 := { m0 with sram := sT1 }
  let r15 := rT1.set .x12 0x1000#32
  let r16 := r15.set .x14 1#32
  let r17 := r16.set .x12 0x0300#32
  let r18 := r17.set .x4 8#32
  let r19 := r18.set .x1 0xac#32
  have l0 := ct_addi_v (d := ⟨rT1, mkGhashMem mT1, csrs⟩) (v := 0x1000#32) dec_0x9c.1
    (by simp [ha2_1])
  have l1 := ct_srli_v (d := ⟨r15, mkGhashMem mT1, csrs⟩) (v := 1#32) dec_0xa0.1 (by simp [r15])
  have l2 := cBeq (d := ⟨r16, mkGhashMem mT1, csrs⟩) (tgt := 0x9a) (taken := false) dec_0xa4.1
    (by simp [r16])
  have l3 := ct_addi_v (d := ⟨r16, mkGhashMem mT1, csrs⟩) (v := 0x0300#32) dec_0xa6.1
    (by simp +zetaDelta [hsp1])
  have l4 := ct_addi_v (d := ⟨r17, mkGhashMem mT1, csrs⟩) (v := 8#32) dec_0xa8.1 (by simp)
  have l5 := cJal (d := ⟨r18, mkGhashMem mT1, csrs⟩) (tgt := 0x22c) dec_0xaa.1
  obtain ⟨rT0, sT0, hT0, _, hTab0, hFrST0, hFrRT0, hPT0⟩ :=
    build_table_spec hcfg (regs := r19) (m := mT1) (csrs := csrs) hdma (base := 12) (w := 4)
      (v := mulXIter 18 h) (ra := 0xac#32) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp +zetaDelta [hsp1]) (by simp +zetaDelta [hgp1]) (by simp +zetaDelta)
      (by simp +zetaDelta) (by simp +zetaDelta)
      (by
        simp only [r19, r18, r17, r16, r15, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true]
        rw [hVT1, ← mulXIter_add])
  rw [int64_ofNat_zx 0x9c (by decide)] at hT3
  rw [int64_ofNat_zx 0xac (by decide)] at hT0
  exact ⟨rT0, sT0,
    ctReach_eq_leak'
      (i0 ⬝ i1 ⬝ i2 ⬝ i3 ⬝ i4 ⬝ i5 ⬝ i6 ⬝ i7 ⬝ i8 ⬝ hT3 ⬝ hStep2 ⬝ hStep1 ⬝ l0 ⬝ l1 ⬝ l2 ⬝ l3 ⬝
        l4 ⬝ l5 ⬝ hT0)
      (by simp [rebuildTablesCoreLeak, List.append_assoc]),
    ⟨hTab0, sramHasTable_congr hTab3 fun i _ _ =>
      (hFrST0 i (by omega)).trans ((hFrST1 i (by omega)).trans (hFrST2 i (by omega))),
      sramHasTable_congr hTab2 fun i _ _ => (hFrST0 i (by omega)).trans (hFrST1 i (by omega)),
      sramHasTable_congr hTab1 fun i _ _ => hFrST0 i (by omega)⟩,
    (frR_get hFrRT0 (.inl rfl)).trans (by simp +zetaDelta [hsp1]),
    fun i hi => ((hFrST0 i (by omega)).trans ((hFrST1 i (by omega)).trans
      ((hFrST2 i (by omega)).trans (hFrST3 i (by omega))))).trans (wordArrSet_ne m.sram (fun heq =>
        by
          subst heq
          simp at hi) _),
    by
      simp [rebuildTablesCoreLeak, isGhashClkPc, hPT3, hPT2, hPT1, hPT0,
        dec_0x84.2, dec_0x86.2, dec_0x88.2, dec_0x8a.2, dec_0x8c.2, dec_0x8e.2, dec_0x92.2,
        dec_0x96.2, dec_0x9a.2, dec_0x9c.2, dec_0xa0.2, dec_0xa4.2, dec_0xa6.2, dec_0xa8.2,
        dec_0xaa.2]⟩

theorem obs_rebuild_epilogue_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords) (hsp : regs.get .x2 = 0x02D0#32) :
    let toReset : Bool := m.sram ⟨0, by decide⟩ == 0#32
    let sram' := wordArrSet m.sram ⟨3, by decide⟩ (regs.get .x15 - m.sram ⟨3, by decide⟩)
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0xae⟩
        ⟨⟨regs', mkGhashMem { m with sram := sram' }, csrs⟩,
          Int64.ofNat (if toReset then 0x44 else 0xfa)⟩
        (rebuildEpilogueLeak toReset) ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      GhashPureLeak (rebuildEpilogueLeak toReset) := by
  let toReset : Bool := m.sram ⟨0, by decide⟩ == 0#32
  let precomp := regs.get .x15 - m.sram ⟨3, by decide⟩
  let r1 := regs.set .x14 (m.sram ⟨3, by decide⟩)
  let r2 := r1.set .x15 precomp
  let m1 := { m with sram := wordArrSet m.sram ⟨3, by decide⟩ precomp }
  let r3 := r2.set .x13 0x50000000#32
  let r4 := r3.set .x12 (m.sram ⟨0, by decide⟩)
  have i0 := ct_lw_sram_f (idx := ⟨3, by decide⟩) (regs := regs) (m := m) (csrs := csrs)
    hcfg hdma dec_0xae.1 (by simp [hsp])
  have i1 := ct_sub_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := precomp) dec_0xb0.1
    (by simp [r1, precomp])
  have i2 := ct_sw_sram_f (idx := ⟨3, by decide⟩) (regs := r2) (m := m) (csrs := csrs)
    hcfg hdma dec_0xb2.1 (by simp +zetaDelta [hsp])
  rw [show wordArrSet m.sram ⟨3, by decide⟩ (r2.get .x15) = m1.sram by simp [m1, r2]] at i2
  have i3 := ct_lui_v (d := ⟨r2, mkGhashMem m1, csrs⟩) (v := 0x50000000#32) dec_0xb4.1 (by decide)
  have i4 := ct_lw_sram_f (idx := ⟨0, by decide⟩) (regs := r3) (m := m1) (csrs := csrs)
    hcfg hdma dec_0xb8.1 (by simp +zetaDelta [hsp])
  rw [show m1.sram ⟨0, by decide⟩ = m.sram ⟨0, by decide⟩ by simp [m1]] at i4
  have i5 := cBeq (d := ⟨r4, mkGhashMem m1, csrs⟩) (tgt := 0x44) (taken := toReset) dec_0xba.1
    (by simp [r4, toReset])
  cases htr : toReset with
  | true =>
    simp only [htr, ↓reduceIte] at i5
    have htr' : (m.sram ⟨0, by decide⟩ == 0#32) = true := htr
    simp only [htr', ↓reduceIte]
    exact ⟨r4, ctReach_eq_leak' (i0 ⬝ i1 ⬝ i2 ⬝ i3 ⬝ i4 ⬝ i5) (by simp [rebuildEpilogueLeak]),
      by simp +zetaDelta [hsp], by simp +zetaDelta,
      by simp [rebuildEpilogueLeak, isGhashClkPc, dec_0xae.2, dec_0xb0.2, dec_0xb2.2, dec_0xb4.2,
        dec_0xb8.2, dec_0xba.2]⟩
  | false =>
    simp only [htr, Bool.false_eq_true, ↓reduceIte] at i5
    have htr' : (m.sram ⟨0, by decide⟩ == 0#32) = false := htr
    simp only [htr', Bool.false_eq_true, ↓reduceIte]
    have i6 := cJal (d := ⟨r4, mkGhashMem m1, csrs⟩) (tgt := 0xfa) dec_0xbc.1
    exact ⟨r4, ctReach_eq_leak' (i0 ⬝ i1 ⬝ i2 ⬝ i3 ⬝ i4 ⬝ i5 ⬝ i6) (by simp [rebuildEpilogueLeak]),
      by simp +zetaDelta [hsp], by simp +zetaDelta,
      by simp [rebuildEpilogueLeak, isGhashClkPc, dec_0xae.2, dec_0xb0.2, dec_0xb2.2, dec_0xb4.2,
        dec_0xb8.2, dec_0xba.2, dec_0xbc.2]⟩

theorem obs_store_tag_y_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords) (ha3 : regs.get .x13 = 0x50000000#32) :
    let b1 := wordArrSet m.mbBody ⟨9, by decide⟩ (regs.get .x8)
    let b2 := wordArrSet b1 ⟨10, by decide⟩ (regs.get .x9)
    let b3 := wordArrSet b2 ⟨11, by decide⟩ (regs.get .x10)
    let b4 := wordArrSet b3 ⟨12, by decide⟩ (regs.get .x11)
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x4c⟩
      ⟨⟨regs.set .x12 0x50000030#32, mkGhashMem { m with mbBody := b4 }, csrs⟩,
        Int64.ofNat 0x58⟩ storeTagYLeak ∧
    GhashPureLeak storeTagYLeak := by
  let r1 := regs.set .x12 0x50000030#32
  let m1 := { m with mbBody := wordArrSet m.mbBody ⟨9, by decide⟩ (r1.get .x8) }
  let m2 := { m1 with mbBody := wordArrSet m1.mbBody ⟨10, by decide⟩ (r1.get .x9) }
  let m3 := { m2 with mbBody := wordArrSet m2.mbBody ⟨11, by decide⟩ (r1.get .x10) }
  have i0 := ct_addi_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := 0x50000030#32) dec_0x4c.1
    (by simp [ha3])
  have i1 := ct_sw_mbBody_f (idx := ⟨9, by decide⟩) (regs := r1) (m := m) (csrs := csrs)
    hcfg hdma dec_0x50.1 (by simp [r1])
  have i2 := ct_sw_mbBody_f (idx := ⟨10, by decide⟩) (regs := r1) (m := m1) (csrs := csrs)
    hcfg hdma dec_0x52.1 (by simp [r1])
  have i3 := ct_sw_mbBody_f (idx := ⟨11, by decide⟩) (regs := r1) (m := m2) (csrs := csrs)
    hcfg hdma dec_0x54.1 (by simp [r1])
  have i4 := ct_sw_mbBody_f (idx := ⟨12, by decide⟩) (regs := r1) (m := m3) (csrs := csrs)
    hcfg hdma dec_0x56.1 (by simp [r1])
  exact ⟨by simpa [storeTagYLeak, m3, m2, m1, r1] using i0 ⬝ i1 ⬝ i2 ⬝ i3 ⬝ i4,
    by simp [storeTagYLeak, isGhashClkPc, dec_0x4c.2, dec_0x50.2, dec_0x52.2, dec_0x54.2,
      dec_0x56.2]⟩

theorem obs_reset_and_store_tag_y_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32) :
    let b1 := wordArrSet m.mbBody ⟨9, by decide⟩ 0#32
    let b2 := wordArrSet b1 ⟨10, by decide⟩ 0#32
    let b3 := wordArrSet b2 ⟨11, by decide⟩ 0#32
    let b4 := wordArrSet b3 ⟨12, by decide⟩ 0#32
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x44⟩
        ⟨⟨regs', mkGhashMem { m with mbBody := b4 }, csrs⟩,
          Int64.ofNat 0x58⟩ resetAndStoreTagYLeak ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      GhashPureLeak resetAndStoreTagYLeak := by
  let r1 := regs.set .x8 0#32
  let r2 := r1.set .x9 0#32
  let r3 := r2.set .x10 0#32
  let r4 := r3.set .x11 0#32
  have i0 := ct_addi_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x44.1 (by simp)
  have i1 := ct_addi_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x46.1 (by simp)
  have i2 := ct_addi_v (d := ⟨r2, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x48.1 (by simp)
  have i3 := ct_addi_v (d := ⟨r3, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x4a.1 (by simp)
  obtain ⟨hSt, hPSt⟩ :=
    obs_store_tag_y_ct_spec hcfg (regs := r4) (m := m) (csrs := csrs) hdma
      (by simp +zetaDelta [ha3])
  exact ⟨r4.set .x12 0x50000030#32,
    by simpa [resetAndStoreTagYLeak, r4, r3, r2, r1] using i0 ⬝ i1 ⬝ i2 ⬝ i3 ⬝ hSt,
    by simp +zetaDelta [hsp], by simp +zetaDelta [ha3],
    by simp [resetAndStoreTagYLeak, isGhashClkPc, hPSt, dec_0x44.2, dec_0x46.2, dec_0x48.2,
      dec_0x4a.2]⟩

theorem obs_finish_ok_pre_ack_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32) :
    let elapsed := regs.get .x14 - m.sram ⟨2, by decide⟩
    let precomp := m.sram ⟨3, by decide⟩
    let jobs' := m.sram ⟨10, by decide⟩ + 1#32
    let cmdSeq := m.sram ⟨4, by decide⟩
    let sram' := wordArrSet (wordArrSet m.sram ⟨10, by decide⟩ jobs') ⟨11, by decide⟩ cmdSeq
    let b1 := wordArrSet m.mbBody ⟨13, by decide⟩ elapsed
    let b2 := wordArrSet b1 ⟨14, by decide⟩ precomp
    let b3 := wordArrSet b2 ⟨15, by decide⟩ jobs'
    let b4 := wordArrSet b3 ⟨1, by decide⟩ 0#32
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x5a⟩
        ⟨⟨regs', mkGhashMem { m with sram := sram', mbBody := b4 }, csrs⟩,
          Int64.ofNat 0x7c⟩ finishOkPreAckLeak ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      GhashPureLeak finishOkPreAckLeak := by
  let elapsed := regs.get .x14 - m.sram ⟨2, by decide⟩
  let precomp := m.sram ⟨3, by decide⟩
  let jobs' := m.sram ⟨10, by decide⟩ + 1#32
  let cmdSeq := m.sram ⟨4, by decide⟩
  let r1 := regs.set .x15 (m.sram ⟨2, by decide⟩)
  let r2 := r1.set .x14 elapsed
  let r3 := r2.set .x15 precomp
  let r4 := r3.set .x12 (m.sram ⟨10, by decide⟩)
  let r5 := r4.set .x12 jobs'
  let m1 := { m with sram := wordArrSet m.sram ⟨10, by decide⟩ jobs' }
  let m2 := { m1 with mbBody := wordArrSet m1.mbBody ⟨13, by decide⟩ elapsed }
  let m3 := { m2 with mbBody := wordArrSet m2.mbBody ⟨14, by decide⟩ precomp }
  let m4 := { m3 with mbBody := wordArrSet m3.mbBody ⟨15, by decide⟩ jobs' }
  let r6 := r5.set .x12 0#32
  let r7 := r6.set .x0 0x70#32
  let m5 := { m4 with mbBody := wordArrSet m4.mbBody ⟨1, by decide⟩ 0#32 }
  let r8 := r7.set .x15 cmdSeq
  have i0 := ct_lw_sram_f (idx := ⟨2, by decide⟩) (regs := regs) (m := m) (csrs := csrs)
    hcfg hdma dec_0x5a.1 (by simp [hsp])
  have i1 := ct_sub_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := elapsed) dec_0x5c.1
    (by simp [r1, elapsed])
  have i2 := ct_lw_sram_f (idx := ⟨3, by decide⟩) (regs := r2) (m := m) (csrs := csrs)
    hcfg hdma dec_0x5e.1 (by simp +zetaDelta [hsp])
  have i3 := ct_lw_sram_f (idx := ⟨10, by decide⟩) (regs := r3) (m := m) (csrs := csrs)
    hcfg hdma dec_0x60.1 (by simp +zetaDelta [hsp])
  have i4 := ct_addi_v (d := ⟨r4, mkGhashMem m, csrs⟩) (v := jobs') dec_0x62.1 (by simp [r4, jobs'])
  have i5 := ct_sw_sram_f (idx := ⟨10, by decide⟩) (regs := r5) (m := m) (csrs := csrs)
    hcfg hdma dec_0x64.1 (by simp +zetaDelta [hsp])
  rw [show { m with sram := wordArrSet m.sram ⟨10, by decide⟩ (r5.get .x12) } =
    m1 by simp [m1, r5]] at i5
  have i6 := ct_sw_mbBody_f (idx := ⟨13, by decide⟩) (regs := r5) (m := m1) (csrs := csrs)
    hcfg hdma dec_0x66.1 (by simp +zetaDelta [ha3])
  rw [show { m1 with mbBody := wordArrSet m1.mbBody ⟨13, by decide⟩ (r5.get .x14) } =
    m2 by simp +zetaDelta] at i6
  have i7 := ct_sw_mbBody_f (idx := ⟨14, by decide⟩) (regs := r5) (m := m2) (csrs := csrs)
    hcfg hdma dec_0x68.1 (by simp +zetaDelta [ha3])
  rw [show { m2 with mbBody := wordArrSet m2.mbBody ⟨14, by decide⟩ (r5.get .x15) } =
    m3 by simp +zetaDelta] at i7
  have i8 := ct_sw_mbBody_f (idx := ⟨15, by decide⟩) (regs := r5) (m := m3) (csrs := csrs)
    hcfg hdma dec_0x6a.1 (by simp +zetaDelta [ha3])
  rw [show { m3 with mbBody := wordArrSet m3.mbBody ⟨15, by decide⟩ (r5.get .x12) } =
    m4 by simp [m4, r5]] at i8
  have i9 := ct_addi_v (d := ⟨r5, mkGhashMem m4, csrs⟩) (v := 0#32) dec_0x6c.1 (by simp)
  have i10 := cJal (d := ⟨r6, mkGhashMem m4, csrs⟩) (tgt := 0x76) dec_0x6e.1
  have i11 := ct_sw_mbBody_f (idx := ⟨1, by decide⟩) (regs := r7) (m := m4) (csrs := csrs)
    hcfg hdma dec_0x76.1 (by simp +zetaDelta [ha3])
  rw [show { m4 with mbBody := wordArrSet m4.mbBody ⟨1, by decide⟩ (r7.get .x12) } =
    m5 by simp [m5, r7, r6]] at i11
  have i12 := ct_lw_sram_f (idx := ⟨4, by decide⟩) (regs := r7) (m := m5) (csrs := csrs)
    hcfg hdma dec_0x78.1 (by simp +zetaDelta [hsp])
  rw [show m5.sram ⟨4, by decide⟩ = cmdSeq by simp +zetaDelta] at i12
  have i13 := ct_sw_sram_f (idx := ⟨11, by decide⟩) (regs := r8) (m := m5) (csrs := csrs)
    hcfg hdma dec_0x7a.1 (by simp +zetaDelta [hsp])
  have hi13 : ({ m5 with
      sram := wordArrSet m5.sram ⟨11, by decide⟩ (r8.get .x15) } : GhashMemState) =
      { m with
        sram := wordArrSet (wordArrSet m.sram ⟨10, by decide⟩ jobs') ⟨11, by decide⟩ cmdSeq,
        mbBody := wordArrSet (wordArrSet (wordArrSet (wordArrSet m.mbBody ⟨13, by decide⟩ elapsed)
          ⟨14, by decide⟩ precomp) ⟨15, by decide⟩ jobs') ⟨1, by decide⟩ 0#32 } := by
    simp +zetaDelta
  rw [hi13] at i13
  exact ⟨r8, i0 ⬝ i1 ⬝ i2 ⬝ i3 ⬝ i4 ⬝ i5 ⬝ i6 ⬝ i7 ⬝ i8 ⬝ i9 ⬝ i10 ⬝ i11 ⬝ i12 ⬝ i13,
    by simp +zetaDelta [hsp], by simp +zetaDelta [ha3],
    by simp [finishOkPreAckLeak, isGhashClkPc, dec_0x5a.2, dec_0x5c.2, dec_0x5e.2, dec_0x60.2,
      dec_0x62.2, dec_0x64.2, dec_0x66.2, dec_0x68.2, dec_0x6a.2, dec_0x6c.2, dec_0x6e.2,
      dec_0x76.2, dec_0x78.2, dec_0x7a.2]⟩

theorem obs_dispatch_ghash_val_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    {isOneShot reloadH : Bool} {n : Nat}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32)
    (hop : m.mbBody ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hptr : m.mbBody ⟨2, by decide⟩ = m.dmaBase)
    (hnum : m.mbBody ⟨3, by decide⟩ = BitVec.ofNat 32 n)
    (hnPos : 1 ≤ n) (hnLt : n < 8192) (hfit : m.dmaBase.toNat + 16 * n ≤ 0x5001F000)
    (hflg : (m.mbBody ⟨4, by decide⟩).getLsbD 1 = reloadH) :
    let s1 := wordArrSet m.sram ⟨2, by decide⟩ (regs.get .x12)
    let s2 := wordArrSet s1 ⟨3, by decide⟩ 0#32
    let s3 := wordArrSet s2 ⟨0, by decide⟩ (BitVec.ofNat 32 n)
    let s4 := wordArrSet s3 ⟨1, by decide⟩ m.dmaBase
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x28⟩
        ⟨⟨regs', mkGhashMem { m with sram := s4 }, csrs⟩,
          Int64.ofNat (if isOneShot && reloadH then 0x82 else 0xfa)⟩
        (dispatchGhashValLeak isOneShot reloadH) ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      GhashPureLeak (dispatchGhashValLeak isOneShot reloadH) := by
  let m1 := { m with sram := wordArrSet m.sram ⟨2, by decide⟩ (regs.get .x12) }
  let m2 := { m1 with sram := wordArrSet m1.sram ⟨3, by decide⟩ 0#32 }
  have i0 := ct_sw_sram_f (idx := ⟨2, by decide⟩) (regs := regs) (m := m) (csrs := csrs)
    hcfg hdma dec_0x28.1 (by simp [hsp])
  have i1 := ct_sw_sram_f (idx := ⟨3, by decide⟩) (regs := regs) (m := m1) (csrs := csrs)
    hcfg hdma dec_0x2a.1 (by simp [hsp])
  have i2 := ct_lw_mbBody_f (idx := ⟨0, by decide⟩) (regs := regs) (m := m2) (csrs := csrs)
    hcfg hdma dec_0x2c.1 (by simp [ha3])
  rw [show m2.mbBody ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32 from hop] at i2
  have hdisp : ∃ rC : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x28⟩ ⟨⟨rC, mkGhashMem m2, csrs⟩,
        Int64.ofNat 0xc0⟩
        ([ .fetch 0x28#32 2, .store 0x02D8#32 .W32, .fetch 0x2a#32 2, .store 0x02DC#32 .W32,
           .fetch 0x2c#32 2, .load 0x5000000C#32 .W32, .fetch 0x2e#32 2, .branch false,
           .fetch 0x30#32 2, .fetch 0x32#32 2, .branch false, .fetch 0x34#32 2, .fetch 0x36#32 2,
           .branch (!isOneShot) ] ++
          if isOneShot then [.fetch 0x38#32 2, .fetch 0x3a#32 2, .branch true,
            .fetch 0xbe#32 2] else []) ∧
      rC.get .x2 = 0x02D0#32 ∧ rC.get .x13 = 0x50000000#32 ∧
      rC.get .x11 = if isOneShot then 1#32 else 0#32 := by
    let vA : BitVec 32 := if isOneShot then 3#32 else 2#32
    let r1 := regs.set .x11 vA
    let r2 := r1.set .x11 (vA + (-1#32))
    let r3 := r2.set .x11 (vA + (-1#32) + (-1#32))
    have d0 := cBeq (d := ⟨r1, mkGhashMem m2, csrs⟩) (tgt := 0x58) (taken := false) dec_0x2e.1
      (by cases isOneShot <;> simp [r1, vA])
    have d1 := ct_addi_v (d := ⟨r1, mkGhashMem m2, csrs⟩) (v := vA + (-1#32)) dec_0x30.1
      (by simp [r1])
    have d2 := cBeq (d := ⟨r2, mkGhashMem m2, csrs⟩) (tgt := 0x80) (taken := false) dec_0x32.1
      (by cases isOneShot <;> simp [r2, vA])
    have d3 := ct_addi_v (d := ⟨r2, mkGhashMem m2, csrs⟩) (v := vA + (-1#32) + (-1#32)) dec_0x34.1
      (by simp [r2])
    have d4 := cBeq (d := ⟨r3, mkGhashMem m2, csrs⟩) (tgt := 0xc0) (taken := !isOneShot) dec_0x36.1
      (by cases isOneShot <;> simp [r3, vA])
    have hPreD := i0 ⬝ i1 ⬝ i2 ⬝ d0 ⬝ d1 ⬝ d2 ⬝ d3 ⬝ d4
    cases isOneShot with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hPreD ⊢
      exact ⟨r3, by simpa using hPreD, by simp +zetaDelta [hsp], by simp +zetaDelta [ha3],
        by simp [r3, vA]⟩
    | true =>
      simp only [↓reduceIte, Bool.not_true] at hPreD ⊢
      let r4 := r3.set .x11 0#32
      let r5 := r4.set .x11 1#32
      have d5 := ct_addi_v (d := ⟨r3, mkGhashMem m2, csrs⟩) (v := 0#32) dec_0x38.1
        (by simp [r3, vA])
      have d6 := cBeq (d := ⟨r4, mkGhashMem m2, csrs⟩) (tgt := 0xbe) (taken := true) dec_0x3a.1
        (by simp [r4])
      have d7 := ct_addi_v (d := ⟨r4, mkGhashMem m2, csrs⟩) (v := 1#32) dec_0xbe.1 (by simp)
      exact ⟨r5, by simpa using hPreD ⬝ d5 ⬝ d6 ⬝ d7, by simp +zetaDelta [hsp],
        by simp +zetaDelta [ha3], by simp [r5]⟩
  obtain ⟨rC, hDisp, hspC, ha3C, ha1C⟩ := hdisp
  have hal := hdma.1
  have hlo := hdma.2.1
  let flg := m.mbBody ⟨4, by decide⟩
  let v0 := rC.set .x12 0x50000010#32
  let v1 := v0.set .x8 m.dmaBase
  let v2 := v1.set .x9 (BitVec.ofNat 32 n)
  let v3 := v2.set .x10 flg
  let v4 := v3.set .x14 0#32
  let v5 := v4.set .x14 0x50000080#32
  let v6 := v5.set .x15 0x5001F000#32
  let v7 := v6.set .x14 0#32
  let m3 := { m2 with sram := wordArrSet m2.sram ⟨0, by decide⟩ (BitVec.ofNat 32 n) }
  let v8 := v7.set .x9 (BitVec.ofNat 32 (16 * n))
  let v9 := v8.set .x9 (BitVec.ofNat 32 (16 * n) + m.dmaBase)
  let m4 := { m3 with sram := wordArrSet m3.sram ⟨1, by decide⟩ m.dmaBase }
  have c0 := ct_addi_v (d := ⟨rC, mkGhashMem m2, csrs⟩) (v := 0x50000010#32) dec_0xc0.1
    (by simp [ha3C])
  have c1 := ct_lw_mbBody_f (idx := ⟨2, by decide⟩) (regs := v0) (m := m2) (csrs := csrs)
    hcfg hdma dec_0xc4.1 (by simp [v0])
  rw [show m2.mbBody ⟨2, by decide⟩ = m.dmaBase from hptr] at c1
  have c2 := ct_lw_mbBody_f (idx := ⟨3, by decide⟩) (regs := v1) (m := m2) (csrs := csrs)
    hcfg hdma dec_0xc6.1 (by simp +zetaDelta)
  rw [show m2.mbBody ⟨3, by decide⟩ = BitVec.ofNat 32 n from hnum] at c2
  have c3 := ct_lw_mbBody_f (idx := ⟨4, by decide⟩) (regs := v2) (m := m2) (csrs := csrs)
    hcfg hdma dec_0xc8.1 (by simp +zetaDelta)
  have c4 := ct_andi_v (d := ⟨v3, mkGhashMem m2, csrs⟩) (v := 0#32) dec_0xca.1
    (by simp +zetaDelta [show m.dmaBase &&& 3#32 = 0#32 by wnf_omega])
  have c5 := cBne (d := ⟨v4, mkGhashMem m2, csrs⟩) (tgt := 0x70) (taken := false) dec_0xce.1
    (by simp [v4])
  have c6 := ct_addi_v (d := ⟨v4, mkGhashMem m2, csrs⟩) (v := 0x50000080#32) dec_0xd0.1
    (by simp +zetaDelta [ha3C])
  have c7 := cBltu (d := ⟨v5, mkGhashMem m2, csrs⟩) (tgt := 0x70) (taken := false) dec_0xd4.1
    (by
      simp +zetaDelta [BitVec.ult]
      omega)
  have c8 := ct_lui_v (d := ⟨v5, mkGhashMem m2, csrs⟩) (v := 0x5001F000#32) dec_0xd8.1 (by decide)
  have c9 := cBgeu (d := ⟨v6, mkGhashMem m2, csrs⟩) (tgt := 0x70) (taken := false) dec_0xdc.1
    (by
      simp +zetaDelta [BitVec.ult]
      omega)
  have c10 := cBeq (d := ⟨v6, mkGhashMem m2, csrs⟩) (tgt := 0x74) (taken := false) dec_0xe0.1
    (by
      simp +zetaDelta [beq_eq_false_iff_ne]
      intro heq
      have := congrArg BitVec.toNat heq
      simp at this
      omega)
  have c11 := ct_srli_v (d := ⟨v6, mkGhashMem m2, csrs⟩) (v := 0#32) dec_0xe2.1
    (by
      simp +zetaDelta
      apply BitVec.eq_of_toNat_eq
      simp
      omega)
  have c12 := cBne (d := ⟨v7, mkGhashMem m2, csrs⟩) (tgt := 0x74) (taken := false) dec_0xe6.1
    (by simp [v7])
  have c13 := ct_sw_sram_f (idx := ⟨0, by decide⟩) (regs := v7) (m := m2) (csrs := csrs)
    hcfg hdma dec_0xe8.1 (by simp +zetaDelta [hspC])
  rw [show { m2 with sram := wordArrSet m2.sram ⟨0, by decide⟩ (v7.get .x9) } =
    m3 by simp +zetaDelta] at c13
  have c14 := ct_slli_v (d := ⟨v7, mkGhashMem m3, csrs⟩) (v := BitVec.ofNat 32 (16 * n)) dec_0xea.1
    (by
      simp +zetaDelta
      apply BitVec.eq_of_toNat_eq
      simp
      omega)
  have c15 := ct_add_v (d := ⟨v8, mkGhashMem m3, csrs⟩) (v := BitVec.ofNat 32 (16 * n) + m.dmaBase)
    dec_0xec.1 (by simp +zetaDelta)
  have c16 := cBltu (d := ⟨v9, mkGhashMem m3, csrs⟩) (tgt := 0x74) (taken := false) dec_0xee.1
    (by
      simp +zetaDelta [BitVec.ult]
      omega)
  have c17 := ct_sw_sram_f (idx := ⟨1, by decide⟩) (regs := v9) (m := m3) (csrs := csrs)
    hcfg hdma dec_0xf2.1 (by simp +zetaDelta [hspC])
  rw [show { m3 with sram := wordArrSet m3.sram ⟨1, by decide⟩ (v9.get .x8) } =
    m4 by simp +zetaDelta] at c17
  have c18 := cBeq (d := ⟨v9, mkGhashMem m4, csrs⟩) (tgt := 0xfa) (taken := !isOneShot) dec_0xf4.1
    (by cases isOneShot <;> simp +zetaDelta [ha1C])
  have hVal :=
    hDisp ⬝ c0 ⬝ c1 ⬝ c2 ⬝ c3 ⬝ c4 ⬝ c5 ⬝ c6 ⬝ c7 ⬝ c8 ⬝ c9 ⬝ c10 ⬝ c11 ⬝ c12 ⬝ c13 ⬝ c14 ⬝
      c15 ⬝ c16 ⬝ c17 ⬝ c18
  have hPVal : GhashPureLeak (dispatchGhashValLeak isOneShot reloadH) := by
    cases isOneShot <;>
      simp [dispatchGhashValLeak, isGhashClkPc, dec_0x28.2, dec_0x2a.2, dec_0x2c.2, dec_0x2e.2,
        dec_0x30.2, dec_0x32.2, dec_0x34.2, dec_0x36.2, dec_0x38.2, dec_0x3a.2, dec_0xbe.2,
        dec_0xc0.2, dec_0xc4.2, dec_0xc6.2, dec_0xc8.2, dec_0xca.2, dec_0xce.2, dec_0xd0.2,
        dec_0xd4.2, dec_0xd8.2, dec_0xdc.2, dec_0xe0.2, dec_0xe2.2, dec_0xe6.2, dec_0xe8.2,
        dec_0xea.2, dec_0xec.2, dec_0xee.2, dec_0xf2.2, dec_0xf4.2, dec_0xf6.2, dec_0xf8.2]
  cases isOneShot with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hVal ⊢
    exact ⟨v9, ctReach_eq_leak' hVal (by simp [dispatchGhashValLeak]),
      by simp +zetaDelta [hspC], by simp +zetaDelta [ha3C], hPVal⟩
  | true =>
    simp only [Bool.true_and, ↓reduceIte] at hVal ⊢
    let v10 := v9.set .x10 (flg &&& 2#32)
    have c19 := ct_andi_v (d := ⟨v9, mkGhashMem m4, csrs⟩) (v := flg &&& 2#32) dec_0xf6.1
      (by simp +zetaDelta)
    have c20 := cBne (d := ⟨v10, mkGhashMem m4, csrs⟩) (tgt := 0x82) (taken := reloadH) dec_0xf8.1
      (by simpa [v10] using (bv32_and_bit flg 1 (by decide)).trans hflg)
    exact ⟨v10, ctReach_eq_leak' (hVal ⬝ c19 ⬝ c20) (by simp [dispatchGhashValLeak]),
      by simp +zetaDelta [hspC], by simp +zetaDelta [ha3C], hPVal⟩

theorem obs_ghash_body_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    {h : BitVec 128} {n : Nat} {resetY : Bool}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hnPos : 1 ≤ n) (hnLt : n < 8192) (hlen : 4 * n ≤ m.dmaWords.length)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32)
    (hNum : m.sram ⟨0, by decide⟩ = BitVec.ofNat 32 n)
    (hPtr : m.sram ⟨1, by decide⟩ = m.dmaBase)
    (hTabs : SramHasShoupTables m.sram h) (hflg : (m.mbBody ⟨4, by decide⟩).getLsbD 0 = resetY) :
    ∃ (regs' : RegFile 32) (sram' : Fin 844 → BitVec 32) (b' : Fin 16 → BitVec 32)
      (Δ : LeakTrace 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0xfa⟩
        ⟨⟨regs', mkGhashMem { m with sram := sram', mbBody := b' }, csrs⟩, Int64.ofNat 0x58⟩ Δ ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      GhashPureLeak Δ ∧ fetchPcsOfLeak Δ = ghashBodyPcs n resetY ∧
      extBusLeak Δ = ghashBodyExtLeak m.dmaBase n resetY := by
  let r1 := regs.set .x5 2#32
  let r2 := r1.set .x5 0x0800#32
  let r3 := r2.set .x4 0x0C00#32
  let r4 := r3.set .x8 0#32
  let r5 := r4.set .x9 0#32
  let r6 := r5.set .x10 0#32
  let r7 := r6.set .x11 0#32
  let r8 := r7.set .x14 (m.mbBody ⟨4, by decide⟩)
  let r9 := r8.set .x14 (m.mbBody ⟨4, by decide⟩ &&& 1#32)
  have i0 := ct_addi_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := 2#32) dec_0xfa.1 (by simp)
  have i1 := ct_slli_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := 0x0800#32) dec_0xfc.1 (by simp [r1])
  have i2 := ct_addi_v (d := ⟨r2, mkGhashMem m, csrs⟩) (v := 0x0C00#32) dec_0xfe.1 (by simp [r2])
  have i3 := ct_addi_v (d := ⟨r3, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x102.1 (by simp)
  have i4 := ct_addi_v (d := ⟨r4, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x104.1 (by simp)
  have i5 := ct_addi_v (d := ⟨r5, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x106.1 (by simp)
  have i6 := ct_addi_v (d := ⟨r6, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x108.1 (by simp)
  have i7 := ct_lw_mbBody_f (idx := ⟨4, by decide⟩) (regs := r7) (m := m) (csrs := csrs)
    hcfg hdma dec_0x10a.1 (by simp +zetaDelta [ha3])
  have i8 := ct_andi_v (d := ⟨r8, mkGhashMem m, csrs⟩) (v := m.mbBody ⟨4, by decide⟩ &&& 1#32)
    dec_0x10c.1 (by simp [r8])
  have i9 := cBne (d := ⟨r9, mkGhashMem m, csrs⟩) (tgt := 0x11c) (taken := resetY) dec_0x10e.1
    (by simpa [r9] using (bv32_and_bit (m.mbBody ⟨4, by decide⟩) 0 (by decide)).trans hflg)
  have hPre := i0 ⬝ i1 ⬝ i2 ⬝ i3 ⬝ i4 ⬝ i5 ⬝ i6 ⬝ i7 ⬝ i8 ⬝ i9
  let preLeak : LeakTrace 32 :=
    [.fetch 0xfa#32 2, .fetch 0xfc#32 2, .fetch 0xfe#32 4, .fetch 0x102#32 2, .fetch 0x104#32 2,
     .fetch 0x106#32 2, .fetch 0x108#32 2, .fetch 0x10a#32 2, .load 0x5000001C#32 .W32,
     .fetch 0x10c#32 2, .fetch 0x10e#32 2, .branch resetY]
  let loadYLeak : LeakTrace 32 :=
    [.fetch 0x110#32 4, .fetch 0x114#32 2, .load 0x50000030#32 .W32, .fetch 0x116#32 2,
      .load 0x50000034#32 .W32, .fetch 0x118#32 2, .load 0x50000038#32 .W32, .fetch 0x11a#32 2,
      .load 0x5000003C#32 .W32]
  have hY0 : ∃ (rL : RegFile 32) (Δpre : LeakTrace 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0xfa⟩ ⟨⟨rL, mkGhashMem m, csrs⟩,
        Int64.ofNat 0x11c⟩ Δpre ∧
      rL.get .x2 = 0x02D0#32 ∧ rL.get .x4 = 0x0C00#32 ∧ rL.get .x5 = 0x0800#32 ∧
      GhashPureLeak Δpre ∧
      fetchPcsOfLeak Δpre =
        [0xfa#32, 0xfc#32, 0xfe#32, 0x102#32, 0x104#32, 0x106#32, 0x108#32, 0x10a#32, 0x10c#32,
          0x10e#32] ++
        (if resetY then [] else [0x110#32, 0x114#32, 0x116#32, 0x118#32, 0x11a#32]) ∧
      extBusLeak Δpre = preLeak ++ (if resetY then [] else loadYLeak) := by
    have hPP : GhashPureLeak preLeak := by
      simp [preLeak, isGhashClkPc, dec_0xfa.2, dec_0xfc.2, dec_0xfe.2, dec_0x102.2, dec_0x104.2,
        dec_0x106.2, dec_0x108.2, dec_0x10a.2, dec_0x10c.2, dec_0x10e.2]
    cases resetY with
    | true =>
      simp only [↓reduceIte] at hPre ⊢
      exact ⟨r9, preLeak, by simpa [preLeak] using hPre, by simp +zetaDelta [hsp],
        by simp +zetaDelta,
        by simp +zetaDelta, hPP, by simp [preLeak, fetchPcsOfLeak],
        by simp [extBusLeak, preLeak]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hPre ⊢
      let l0 := r9.set .x12 0x50000030#32
      let l1 := l0.set .x8 (m.mbBody ⟨9, by decide⟩)
      let l2 := l1.set .x9 (m.mbBody ⟨10, by decide⟩)
      let l3 := l2.set .x10 (m.mbBody ⟨11, by decide⟩)
      let l4 := l3.set .x11 (m.mbBody ⟨12, by decide⟩)
      have y0 := ct_addi_v (d := ⟨r9, mkGhashMem m, csrs⟩) (v := 0x50000030#32) dec_0x110.1
        (by simp +zetaDelta [ha3])
      have y1 := ct_lw_mbBody_f (idx := ⟨9, by decide⟩) (regs := l0) (m := m) (csrs := csrs)
        hcfg hdma dec_0x114.1 (by simp [l0])
      have y2 := ct_lw_mbBody_f (idx := ⟨10, by decide⟩) (regs := l1) (m := m) (csrs := csrs)
        hcfg hdma dec_0x116.1 (by simp +zetaDelta)
      have y3 := ct_lw_mbBody_f (idx := ⟨11, by decide⟩) (regs := l2) (m := m) (csrs := csrs)
        hcfg hdma dec_0x118.1 (by simp +zetaDelta)
      have y4 := ct_lw_mbBody_f (idx := ⟨12, by decide⟩) (regs := l3) (m := m) (csrs := csrs)
        hcfg hdma dec_0x11a.1 (by simp +zetaDelta)
      have hPL : GhashPureLeak loadYLeak := by
        simp [loadYLeak, isGhashClkPc, dec_0x110.2, dec_0x114.2, dec_0x116.2, dec_0x118.2,
          dec_0x11a.2]
      exact ⟨l4, _, hPre ⬝ y0 ⬝ y1 ⬝ y2 ⬝ y3 ⬝ y4, by simp +zetaDelta [hsp], by simp +zetaDelta,
        by simp +zetaDelta, ghashPureLeak_append hPP hPL, by simp [fetchPcsOfLeak],
        by simp [extBusLeak, preLeak, loadYLeak]⟩
  obtain ⟨rL, Δpre, hPreR, hspL, htpL, ht0L, hPPre, hPcPre, hExtPre⟩ := hY0
  obtain ⟨rB, sramB, Δblk, hBlk, _, hspB, _, _, _, hPBlk, hPcBlk, hExtBlk⟩ :=
    block_loop_spec hcfg n 0 hnPos hnLt rL m csrs hdma (by simpa using hlen) hspL htpL ht0L hNum
      (by simpa using hPtr) hTabs
  let mB := { m with sram := sramB }
  let rA3 := rB.set .x13 0x50000000#32
  let rJ := rA3.set .x0 0x196#32
  have j0 := ct_lui_v (d := ⟨rB, mkGhashMem mB, csrs⟩) (v := 0x50000000#32) dec_0x190.1 (by decide)
  have j1 := cJal (d := ⟨rA3, mkGhashMem mB, csrs⟩) (tgt := 0x4c) dec_0x194.1
  obtain ⟨hSt, hPSt⟩ :=
    obs_store_tag_y_ct_spec hcfg (regs := rJ) (m := mB) (csrs := csrs) hdma (by simp [rJ, rA3])
  exact ⟨rJ.set .x12 0x50000030#32, sramB, _, _, hPreR ⬝ hBlk ⬝ j0 ⬝ j1 ⬝ hSt,
    by simp [rJ, rA3, hspB], by simp [rJ, rA3],
    by simp [hPPre, hPBlk, hPSt, isGhashClkPc, dec_0x190.2, dec_0x194.2],
    by
      simp only [fetchPcsOfLeak_append, hPcPre, hPcBlk, ghashBodyPcs, storeTagYLeak,
        fetchPcsOfLeak, List.append_assoc]
      rfl,
    by
      simp only [extBusLeak_append, hExtPre, hExtBlk, ghashBodyExtLeak, List.append_assoc]
      simp [extBusLeak, storeTagYLeak, preLeak, loadYLeak]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
