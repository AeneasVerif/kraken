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

Private-helper module re-assembling the exact secret-independent `CtReach` + `GhashPureLeak` spans
for Core 3 `ghash_shoup22_dma_c3` using the public `dec_0x*`, `ct_*`, `build_table_spec`, and
`block_loop_spec` lemmas from `BioCrypto.Ghash`, enabling `GhashObsBridge` to lift EVERY job
(`boot`, `setKey`, `update`, `oneShot`) directly to `(pc, bdmaBusAddr?, status)` constant-time
(`bioBdmaObsList 3`) with ZERO edits to `Ghash/`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

private theorem ctReach_eq_leak' {s1 s2 : MachineState 32} {L1 L2 : LeakTrace 32}
    (h : CtReach s1 s2 L1) (heq : L1 = L2) : CtReach s1 s2 L2 := heq ▸ h

private theorem ghashPureLeak_eq' {L1 L2 : LeakTrace 32}
    (h : GhashPureLeak L1) (heq : L1 = L2) : GhashPureLeak L2 := heq ▸ h

private theorem bv32_and_bit0' (x : BitVec 32) : ((x &&& 1#32) != 0#32) = x.getLsbD 0 := by
  have h1 : (x &&& 1#32).toNat = x.toNat % 2 := by wnf_omega
  have h2 : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_zero]
  rw [h2]
  cases h : x.toNat % 2 with
  | zero =>
    have hz : x &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by simp [h1, h])
    simp [hz]
  | succ k =>
    have hk0 : k = 0 := by omega
    subst hk0
    have hne : x &&& 1#32 ≠ 0#32 := fun heq => by
      have := congrArg BitVec.toNat heq
      rw [h1, h] at this
      exact absurd this (by decide)
    simp [bne_iff_ne.mpr hne]

private theorem bv32_and_bit1' (x : BitVec 32) : ((x &&& 2#32) != 0#32) = x.getLsbD 1 := by
  have h1 : x &&& 2#32 = if x.getLsbD 1 then 2#32 else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    match i with
    | 0 => cases x.getLsbD 1 <;> simp
    | 1 =>
      cases h : x.getLsbD 1 <;>
        (simp only [BitVec.getLsbD_and, h]
         decide)
    | k + 2 =>
      have h2 : (2#32 : BitVec 32).getLsbD (k + 2) = false := by
        have hpow : 2 ^ 2 ≤ 2 ^ (k + 2) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k + 2 by omega)
        simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_eq_of_lt (show 2 < 2 ^ (k + 2) by omega)]
      cases x.getLsbD 1 <;> simp [BitVec.getLsbD_and, h2]
  rw [h1]
  cases x.getLsbD 1 <;> decide

private theorem frR_get {r1 r2 : RegFile 32}
    (h : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x9 → r ≠ .x10 →
      r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r1.get r = r2.get r)
    {r : Reg} (hr : r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x12) : r1.get r = r2.get r := by
  rcases hr with rfl | rfl | rfl | rfl <;>
    exact h _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)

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
  have j0 := ct_addi_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := a2New)
    dec_0x9c.1 (by simp [ha2, hadd])
  have j1 := ct_srli_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := 0#32) dec_0xa0.1 (by simp [r1, hshr])
  have j2 := ct_branch (d := ⟨r2, mkGhashMem m, csrs⟩) (pc := 0xa4) (sz := 2) (tgt := 0x9a)
    (taken := true) (by decide) (by decide) (by decide) dec_0xa4.1
    (Or.inl ⟨.x14, .x0, -10, rfl, by simp [r2], by decide⟩)
  have j3 := ct_jal (d := ⟨r2, mkGhashMem m, csrs⟩) (pc := 0x9a) (sz := 2) (tgt := 0x22c)
    (by decide) (by decide) (by decide) dec_0x9a.1 (by decide)
  obtain ⟨rT, sT, hT, hVT, hTab, hFrS, hFrR, hPT⟩ :=
    build_table_spec hcfg (regs := r3) (m := m) (csrs := csrs) hdma
      (base := base) (w := 6) (v := v) (ra := 0x9c#32)
      (by decide) (by decide) hbl hbh (by decide)
      (by simp [r3, r2, r1, hsp]) (by simp [r3, r2, r1, hgp])
      (by simp [r3, r2, r1, htp]) (by simp [r3, r2, r1, hba]) (by simp [r3])
      (by simpa [r3, r2, r1] using hv)
  rw [int64_ofNat_zx 0x9c (by decide)] at hT
  exact ⟨rT, sT, ctReach_eq_leak' (j0.trans (j1.trans (j2.trans (j3.trans hT)))) (by simp),
    hVT, hTab, hFrS,
    (frR_get hFrR (.inl rfl)).trans (by simp [r3, r2, r1, hsp]),
    (frR_get hFrR (.inr (.inl rfl))).trans (by simp [r3, r2, r1, hgp]),
    (frR_get hFrR (.inr (.inr (.inl rfl)))).trans (by simp [r3, r2, r1, htp]),
    (frR_get hFrR (.inr (.inr (.inr rfl)))).trans (by simp [r3, r2, r1]), hPT⟩

theorem obs_rebuild_tables_core_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32} {h : BitVec 128}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32)
    (hH : (m.mbBody ⟨5, by decide⟩, m.mbBody ⟨6, by decide⟩,
           m.mbBody ⟨7, by decide⟩, m.mbBody ⟨8, by decide⟩) = bv128ToWords4 h) :
    ∃ (regs' : RegFile 32) (sram' : Fin 844 → BitVec 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x84⟩
        ⟨⟨regs', mkGhashMem { m with sram := sram' }, csrs⟩, Int64.ofNat 0xac⟩
        rebuildTablesCoreLeak ∧
      SramHasShoupTables sram' h ∧
      regs'.get .x2 = 0x02D0#32 ∧
      (∀ i : Fin 844, (i.val < 6 ∧ i.val ≠ 3) ∨ i.val = 10 ∨ i.val = 11 → sram' i = m.sram i) ∧
      GhashPureLeak rebuildTablesCoreLeak := by
  let s0 := wordArrSet m.sram ⟨3, by decide⟩ (regs.get .x15)
  let m0 := { m with sram := s0 }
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
    hcfg hdma dec_0x88.1 (by simp [r1, ha3])
  have i3 := ct_lw_mbBody_f (idx := ⟨7, by decide⟩) (regs := r2) (m := m0) (csrs := csrs)
    hcfg hdma dec_0x8a.1 (by simp [r2, r1, ha3])
  have i4 := ct_lw_mbBody_f (idx := ⟨8, by decide⟩) (regs := r3) (m := m0) (csrs := csrs)
    hcfg hdma dec_0x8c.1 (by simp [r3, r2, r1, ha3])
  have i5 := ct_lui_v (d := ⟨r4, mkGhashMem m0, csrs⟩) (v := 0xE1000000#32)
    dec_0x8e.1 (by decide)
  have i6 := ct_addi_v (d := ⟨r5, mkGhashMem m0, csrs⟩) (v := 0x0400#32) dec_0x92.1 (by simp)
  have i7 := ct_addi_v (d := ⟨r6, mkGhashMem m0, csrs⟩) (v := 32#32) dec_0x96.1 (by simp)
  have i8 := ct_jal (d := ⟨r7, mkGhashMem m0, csrs⟩) (pc := 0x9a) (sz := 2) (tgt := 0x22c)
    (by decide) (by decide) (by decide) dec_0x9a.1 (by decide)
  obtain ⟨rT3, sT3, hT3, hVT3, hTab3, hFrST3, hFrRT3, hPT3⟩ :=
    build_table_spec hcfg (regs := r8) (m := m0) (csrs := csrs) hdma
      (base := 76) (w := 6) (v := h) (ra := 0x9c#32)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [r8, r7, r6, r5, r4, r3, r2, r1, hsp])
      (by simp [r8, r7, r6, r5]) (by simp [r8, r7]) (by simp [r8, r7, r6]) (by simp [r8])
      (by simpa [r8, r7, r6, r5, r4, r3, r2, r1] using hH)
  have hsp3 : rT3.get .x2 = 0x02D0#32 :=
    (frR_get hFrRT3 (.inl rfl)).trans (by simp [r8, r7, r6, r5, r4, r3, r2, r1, hsp])
  have hgp3 : rT3.get .x3 = 0xE1000000#32 :=
    (frR_get hFrRT3 (.inr (.inl rfl))).trans (by simp [r8, r7, r6, r5])
  have htp3 : rT3.get .x4 = 32#32 :=
    (frR_get hFrRT3 (.inr (.inr (.inl rfl)))).trans (by simp [r8, r7])
  have ha2_3 : rT3.get .x12 = 0x0400#32 :=
    (frR_get hFrRT3 (.inr (.inr (.inr rfl)))).trans (by simp [r8, r7, r6])
  let mT3 := { m0 with sram := sT3 }
  obtain ⟨rT2, sT2, hStep2, hVT2, hTab2, hFrST2, hsp2, hgp2, htp2, ha2_2, hPT2⟩ :=
    rebuild_table_step hcfg (regs := rT3) (m := mT3) (csrs := csrs) (a2Old := 0x0400#32)
      (a2New := 0x0800#32) (base := 332) (v := mulXIter 6 h) hdma
      (by decide) (by decide) (by decide) (by decide) (by decide) hsp3 hgp3 htp3 ha2_3 hVT3
  let mT2 := { mT3 with sram := sT2 }
  obtain ⟨rT1, sT1, hStep1, hVT1, hTab1, hFrST1, hsp1, hgp1, _, ha2_1, hPT1⟩ :=
    rebuild_table_step hcfg (regs := rT2) (m := mT2) (csrs := csrs) (a2Old := 0x0800#32)
      (a2New := 0x0C00#32) (base := 588) (v := mulXIter 12 h) hdma
      (by decide) (by decide) (by decide) (by decide) (by decide) hsp2 hgp2 htp2 ha2_2
      (by rw [hVT2, ← mulXIter_add])
  let mT1 := { mT2 with sram := sT1 }
  let r15 := rT1.set .x12 0x1000#32
  let r16 := r15.set .x14 1#32
  let r17 := r16.set .x12 0x0300#32
  let r18 := r17.set .x4 8#32
  let r19 := r18.set .x1 0xac#32
  have l0 := ct_addi_v (d := ⟨rT1, mkGhashMem mT1, csrs⟩) (v := 0x1000#32)
    dec_0x9c.1 (by simp [ha2_1])
  have l1 := ct_srli_v (d := ⟨r15, mkGhashMem mT1, csrs⟩) (v := 1#32) dec_0xa0.1 (by simp [r15])
  have l2 := ct_branch (d := ⟨r16, mkGhashMem mT1, csrs⟩) (pc := 0xa4) (sz := 2) (tgt := 0x9a)
    (taken := false) (by decide) (by decide) (by decide) dec_0xa4.1
    (Or.inl ⟨.x14, .x0, -10, rfl, by simp [r16], by decide⟩)
  have l3 := ct_addi_v (d := ⟨r16, mkGhashMem mT1, csrs⟩) (v := 0x0300#32)
    dec_0xa6.1 (by simp [r16, r15, hsp1])
  have l4 := ct_addi_v (d := ⟨r17, mkGhashMem mT1, csrs⟩) (v := 8#32) dec_0xa8.1 (by simp)
  have l5 := ct_jal (d := ⟨r18, mkGhashMem mT1, csrs⟩) (pc := 0xaa) (sz := 2) (tgt := 0x22c)
    (by decide) (by decide) (by decide) dec_0xaa.1 (by decide)
  have hVT1' : (r19.get .x8, r19.get .x9, r19.get .x10, r19.get .x11) =
      bv128ToWords4 (mulXIter 18 h) := by
    simp only [r19, r18, r17, r16, r15, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
    rw [hVT1, ← mulXIter_add]
  obtain ⟨rT0, sT0, hT0, _, hTab0, hFrST0, hFrRT0, hPT0⟩ :=
    build_table_spec hcfg (regs := r19) (m := mT1) (csrs := csrs) hdma
      (base := 12) (w := 4) (v := mulXIter 18 h) (ra := 0xac#32)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [r19, r18, r17, r16, r15, hsp1]) (by simp [r19, r18, r17, r16, r15, hgp1])
      (by simp [r19, r18]) (by simp [r19, r18, r17]) (by simp [r19]) hVT1'
  rw [int64_ofNat_zx 0x9c (by decide)] at hT3
  rw [int64_ofNat_zx 0xac (by decide)] at hT0
  have hAll :=
    i0.trans (i1.trans (i2.trans (i3.trans (i4.trans (i5.trans (i6.trans (i7.trans (i8.trans
      (hT3.trans (hStep2.trans (hStep1.trans (l0.trans (l1.trans (l2.trans (l3.trans (l4.trans
        (l5.trans hT0)))))))))))))))))
  have hPLoop : GhashPureLeak
      [.fetch 0x9c#32 4, .fetch 0xa0#32 4, .fetch 0xa4#32 2, .branch true,
       .fetch 0x9a#32 2, .jump] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> try exact True.intro
    · exact ⟨dec_0x9c.2, by decide⟩
    · exact ⟨dec_0xa0.2, by decide⟩
    · exact ⟨dec_0xa4.2, by decide⟩
    · exact ⟨dec_0x9a.2, by decide⟩
  have hPure : GhashPureLeak rebuildTablesCoreLeak := by
    unfold rebuildTablesCoreLeak
    repeat apply ghashPureLeak_append
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
        dsimp only <;> try first | exact True.intro | exact Nat.le_of_ble_eq_true rfl
      · exact ⟨dec_0x84.2, by decide⟩
      · exact ⟨dec_0x86.2, by decide⟩
      · exact ⟨dec_0x88.2, by decide⟩
      · exact ⟨dec_0x8a.2, by decide⟩
      · exact ⟨dec_0x8c.2, by decide⟩
      · exact ⟨dec_0x8e.2, by decide⟩
      · exact ⟨dec_0x92.2, by decide⟩
      · exact ⟨dec_0x96.2, by decide⟩
      · exact ⟨dec_0x9a.2, by decide⟩
    · exact hPT3
    · exact hPLoop
    · exact hPT2
    · exact hPLoop
    · exact hPT1
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only <;> try exact True.intro
      · exact ⟨dec_0x9c.2, by decide⟩
      · exact ⟨dec_0xa0.2, by decide⟩
      · exact ⟨dec_0xa4.2, by decide⟩
      · exact ⟨dec_0xa6.2, by decide⟩
      · exact ⟨dec_0xa8.2, by decide⟩
      · exact ⟨dec_0xaa.2, by decide⟩
    · exact hPT0
  have hKeepS : ∀ i : Fin 844, (i.val < 6 ∨ i.val = 10 ∨ i.val = 11) → sT0 i = s0 i :=
    fun i hi => (hFrST0 i (by omega)).trans ((hFrST1 i (by omega)).trans
      ((hFrST2 i (by omega)).trans (hFrST3 i (by omega))))
  have hTabs : SramHasShoupTables sT0 h :=
    ⟨hTab0,
     sramHasTable_congr hTab3 fun i h1 h2 =>
       (hFrST0 i (by omega)).trans ((hFrST1 i (by omega)).trans (hFrST2 i (by omega))),
     sramHasTable_congr hTab2 fun i h1 h2 => (hFrST0 i (by omega)).trans (hFrST1 i (by omega)),
     sramHasTable_congr hTab1 fun i h1 h2 => hFrST0 i (by omega)⟩
  refine ⟨rT0, sT0, ctReach_eq_leak' hAll (by simp [rebuildTablesCoreLeak, List.append_assoc]),
    hTabs, ?_, fun i hi => by
      rw [hKeepS i (by omega)]
      exact wordArrSet_ne m.sram (fun heq => by
        subst heq
        simp at hi) _,
    hPure⟩
  rw [frR_get hFrRT0 (.inl rfl)]
  simp [r19, r18, r17, r16, r15, hsp1]

theorem obs_rebuild_epilogue_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) :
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
  have i1 := ct_sub_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := precomp)
    dec_0xb0.1 (by simp [r1, precomp])
  have i2 := ct_sw_sram_f (idx := ⟨3, by decide⟩) (regs := r2) (m := m) (csrs := csrs)
    hcfg hdma dec_0xb2.1 (by simp [r2, r1, hsp])
  rw [show wordArrSet m.sram ⟨3, by decide⟩ (r2.get .x15) = m1.sram by simp [m1, r2]] at i2
  have i3 := ct_lui_v (d := ⟨r2, mkGhashMem m1, csrs⟩) (v := 0x50000000#32) dec_0xb4.1 (by decide)
  have i4 := ct_lw_sram_f (idx := ⟨0, by decide⟩) (regs := r3) (m := m1) (csrs := csrs)
    hcfg hdma dec_0xb8.1 (by simp [r3, r2, r1, hsp])
  rw [show m1.sram ⟨0, by decide⟩ = m.sram ⟨0, by decide⟩ by simp [m1]] at i4
  have i5 := ct_branch (d := ⟨r4, mkGhashMem m1, csrs⟩) (pc := 0xba) (sz := 2) (tgt := 0x44)
    (taken := toReset) (by decide) (by decide) (by decide) dec_0xba.1
    (Or.inl ⟨.x12, .x0, -118, rfl, by simp [r4, toReset], by decide⟩)
  have hPBase : GhashPureLeak
      [ .fetch 0xae#32 2, .load 0x02DC#32 .W32, .fetch 0xb0#32 2,
        .fetch 0xb2#32 2, .store 0x02DC#32 .W32, .fetch 0xb4#32 4,
        .fetch 0xb8#32 2, .load 0x02D0#32 .W32, .fetch 0xba#32 2, .branch toReset ] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> try first | exact True.intro | exact Nat.le_of_ble_eq_true rfl
    · exact ⟨dec_0xae.2, by decide⟩
    · exact ⟨dec_0xb0.2, by decide⟩
    · exact ⟨dec_0xb2.2, by decide⟩
    · exact ⟨dec_0xb4.2, by decide⟩
    · exact ⟨dec_0xb8.2, by decide⟩
    · exact ⟨dec_0xba.2, by decide⟩
  cases htr : toReset with
  | true =>
    simp only [htr, ↓reduceIte] at i5 hPBase
    have htr' : (m.sram ⟨0, by decide⟩ == 0#32) = true := htr
    simp only [htr', ↓reduceIte]
    refine ⟨r4, ctReach_eq_leak' (i0.trans (i1.trans (i2.trans (i3.trans (i4.trans i5)))))
      (by simp [rebuildEpilogueLeak]),
      by simp [r4, r3, r2, r1, hsp], by simp [r4, r3],
      ghashPureLeak_eq' hPBase (by simp [rebuildEpilogueLeak])⟩
  | false =>
    simp only [htr, Bool.false_eq_true, ↓reduceIte] at i5 hPBase
    have htr' : (m.sram ⟨0, by decide⟩ == 0#32) = false := htr
    simp only [htr', Bool.false_eq_true, ↓reduceIte]
    have i6 := ct_jal (d := ⟨r4, mkGhashMem m1, csrs⟩) (pc := 0xbc) (sz := 2) (tgt := 0xfa)
      (by decide) (by decide) (by decide) dec_0xbc.1 (by decide)
    have hP2 : GhashPureLeak [.fetch 0xbc#32 2, .jump] := by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> dsimp only <;> try exact True.intro
      exact ⟨dec_0xbc.2, by decide⟩
    refine ⟨r4,
      ctReach_eq_leak' (i0.trans (i1.trans (i2.trans (i3.trans (i4.trans (i5.trans i6))))))
        (by simp [rebuildEpilogueLeak]),
      by simp [r4, r3, r2, r1, hsp], by simp [r4, r3],
      ghashPureLeak_eq' (ghashPureLeak_append hPBase hP2) (by simp [rebuildEpilogueLeak])⟩

theorem obs_store_tag_y_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (ha3 : regs.get .x13 = 0x50000000#32) :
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
  have i0 := ct_addi_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := 0x50000030#32)
    dec_0x4c.1 (by simp [ha3])
  have i1 := ct_sw_mbBody_f (idx := ⟨9, by decide⟩) (regs := r1) (m := m) (csrs := csrs)
    hcfg hdma dec_0x50.1 (by simp [r1])
  have i2 := ct_sw_mbBody_f (idx := ⟨10, by decide⟩) (regs := r1) (m := m1) (csrs := csrs)
    hcfg hdma dec_0x52.1 (by simp [r1])
  have i3 := ct_sw_mbBody_f (idx := ⟨11, by decide⟩) (regs := r1) (m := m2) (csrs := csrs)
    hcfg hdma dec_0x54.1 (by simp [r1])
  have i4 := ct_sw_mbBody_f (idx := ⟨12, by decide⟩) (regs := r1) (m := m3) (csrs := csrs)
    hcfg hdma dec_0x56.1 (by simp [r1])
  refine ⟨by
      simpa [storeTagYLeak, m3, m2, m1, r1] using i0.trans (i1.trans (i2.trans (i3.trans i4))),
    ?_⟩
  intro e he
  simp only [storeTagYLeak, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> try exact Nat.le_of_ble_eq_true rfl
  · exact ⟨dec_0x4c.2, by decide⟩
  · exact ⟨dec_0x50.2, by decide⟩
  · exact ⟨dec_0x52.2, by decide⟩
  · exact ⟨dec_0x54.2, by decide⟩
  · exact ⟨dec_0x56.2, by decide⟩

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
        ⟨⟨regs', mkGhashMem { m with mbBody := b4 }, csrs⟩, Int64.ofNat 0x58⟩
        resetAndStoreTagYLeak ∧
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
  obtain ⟨hSt, hPSt⟩ := obs_store_tag_y_ct_spec hcfg (regs := r4) (m := m) (csrs := csrs) hdma
    (by simp [r4, r3, r2, r1, ha3])
  have hP0 : GhashPureLeak
      [.fetch 0x44#32 2, .fetch 0x46#32 2, .fetch 0x48#32 2, .fetch 0x4a#32 2] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨dec_0x44.2, by decide⟩
    · exact ⟨dec_0x46.2, by decide⟩
    · exact ⟨dec_0x48.2, by decide⟩
    · exact ⟨dec_0x4a.2, by decide⟩
  refine ⟨r4.set .x12 0x50000030#32,
    by simpa [resetAndStoreTagYLeak, r4, r3, r2, r1] using
      i0.trans (i1.trans (i2.trans (i3.trans hSt))),
    by simp [r4, r3, r2, r1, hsp], by simp [r4, r3, r2, r1, ha3],
    ghashPureLeak_append hP0 hPSt⟩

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
        ⟨⟨regs', mkGhashMem { m with sram := sram', mbBody := b4 }, csrs⟩, Int64.ofNat 0x7c⟩
        finishOkPreAckLeak ∧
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
  have i1 := ct_sub_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := elapsed)
    dec_0x5c.1 (by simp [r1, elapsed])
  have i2 := ct_lw_sram_f (idx := ⟨3, by decide⟩) (regs := r2) (m := m) (csrs := csrs)
    hcfg hdma dec_0x5e.1 (by simp [r2, r1, hsp])
  have i3 := ct_lw_sram_f (idx := ⟨10, by decide⟩) (regs := r3) (m := m) (csrs := csrs)
    hcfg hdma dec_0x60.1 (by simp [r3, r2, r1, hsp])
  have i4 := ct_addi_v (d := ⟨r4, mkGhashMem m, csrs⟩) (v := jobs') dec_0x62.1 (by simp [r4, jobs'])
  have i5 := ct_sw_sram_f (idx := ⟨10, by decide⟩) (regs := r5) (m := m) (csrs := csrs)
    hcfg hdma dec_0x64.1 (by simp [r5, r4, r3, r2, r1, hsp])
  rw [show { m with sram := wordArrSet m.sram ⟨10, by decide⟩ (r5.get .x12) } = m1 by
    simp [m1, r5]] at i5
  have i6 := ct_sw_mbBody_f (idx := ⟨13, by decide⟩) (regs := r5) (m := m1) (csrs := csrs)
    hcfg hdma dec_0x66.1 (by simp [r5, r4, r3, r2, r1, ha3])
  rw [show { m1 with mbBody := wordArrSet m1.mbBody ⟨13, by decide⟩ (r5.get .x14) } = m2 by
    simp [m2, r5, r4, r3, r2]] at i6
  have i7 := ct_sw_mbBody_f (idx := ⟨14, by decide⟩) (regs := r5) (m := m2) (csrs := csrs)
    hcfg hdma dec_0x68.1 (by simp [r5, r4, r3, r2, r1, ha3])
  rw [show { m2 with mbBody := wordArrSet m2.mbBody ⟨14, by decide⟩ (r5.get .x15) } = m3 by
    simp [m3, r5, r4, r3]] at i7
  have i8 := ct_sw_mbBody_f (idx := ⟨15, by decide⟩) (regs := r5) (m := m3) (csrs := csrs)
    hcfg hdma dec_0x6a.1 (by simp [r5, r4, r3, r2, r1, ha3])
  rw [show { m3 with mbBody := wordArrSet m3.mbBody ⟨15, by decide⟩ (r5.get .x12) } = m4 by
    simp [m4, r5]] at i8
  have i9 := ct_addi_v (d := ⟨r5, mkGhashMem m4, csrs⟩) (v := 0#32) dec_0x6c.1 (by simp)
  have i10 := ct_jal (d := ⟨r6, mkGhashMem m4, csrs⟩) (pc := 0x6e) (sz := 2) (tgt := 0x76)
    (by decide) (by decide) (by decide) dec_0x6e.1 (by decide)
  have i11 := ct_sw_mbBody_f (idx := ⟨1, by decide⟩) (regs := r7) (m := m4) (csrs := csrs)
    hcfg hdma dec_0x76.1 (by simp [r7, r6, r5, r4, r3, r2, r1, ha3])
  rw [show { m4 with mbBody := wordArrSet m4.mbBody ⟨1, by decide⟩ (r7.get .x12) } = m5 by
    simp [m5, r7, r6]] at i11
  have i12 := ct_lw_sram_f (idx := ⟨4, by decide⟩) (regs := r7) (m := m5) (csrs := csrs)
    hcfg hdma dec_0x78.1 (by simp [r7, r6, r5, r4, r3, r2, r1, hsp])
  rw [show m5.sram ⟨4, by decide⟩ = cmdSeq by simp [m5, m4, m3, m2, m1, cmdSeq]] at i12
  have i13 := ct_sw_sram_f (idx := ⟨11, by decide⟩) (regs := r8) (m := m5) (csrs := csrs)
    hcfg hdma dec_0x7a.1 (by simp [r8, r7, r6, r5, r4, r3, r2, r1, hsp])
  have hi13 :
      ({ m5 with sram := wordArrSet m5.sram ⟨11, by decide⟩ (r8.get .x15) } : GhashMemState) =
      { m with
        sram := wordArrSet (wordArrSet m.sram ⟨10, by decide⟩ jobs') ⟨11, by decide⟩ cmdSeq,
        mbBody := wordArrSet (wordArrSet (wordArrSet (wordArrSet m.mbBody
          ⟨13, by decide⟩ elapsed) ⟨14, by decide⟩ precomp) ⟨15, by decide⟩ jobs')
          ⟨1, by decide⟩ 0#32 } := by
    simp [m5, m4, m3, m2, m1, r8]
  rw [hi13] at i13
  have hall := i0.trans (i1.trans (i2.trans (i3.trans (i4.trans (i5.trans (i6.trans
    (i7.trans (i8.trans (i9.trans (i10.trans (i11.trans (i12.trans i13))))))))))))
  refine ⟨r8, ctReach_eq_leak' hall rfl,
    by simp [r8, r7, r6, r5, r4, r3, r2, r1, hsp],
    by simp [r8, r7, r6, r5, r4, r3, r2, r1, ha3], ?_⟩
  intro e he
  simp only [finishOkPreAckLeak, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> try first | exact True.intro | exact Nat.le_of_ble_eq_true rfl
  · exact ⟨dec_0x5a.2, by decide⟩
  · exact ⟨dec_0x5c.2, by decide⟩
  · exact ⟨dec_0x5e.2, by decide⟩
  · exact ⟨dec_0x60.2, by decide⟩
  · exact ⟨dec_0x62.2, by decide⟩
  · exact ⟨dec_0x64.2, by decide⟩
  · exact ⟨dec_0x66.2, by decide⟩
  · exact ⟨dec_0x68.2, by decide⟩
  · exact ⟨dec_0x6a.2, by decide⟩
  · exact ⟨dec_0x6c.2, by decide⟩
  · exact ⟨dec_0x6e.2, by decide⟩
  · exact ⟨dec_0x76.2, by decide⟩
  · exact ⟨dec_0x78.2, by decide⟩
  · exact ⟨dec_0x7a.2, by decide⟩

theorem obs_dispatch_ghash_val_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    {isOneShot reloadH : Bool} {n : Nat}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32)
    (hop : m.mbBody ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hptr : m.mbBody ⟨2, by decide⟩ = m.dmaBase)
    (hnum : m.mbBody ⟨3, by decide⟩ = BitVec.ofNat 32 n)
    (hnPos : 1 ≤ n) (hnLt : n < 8192)
    (hfit : m.dmaBase.toNat + 16 * n ≤ 0x5001F000)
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
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x28⟩
        ⟨⟨rC, mkGhashMem m2, csrs⟩, Int64.ofNat 0xc0⟩
        ([ .fetch 0x28#32 2, .store 0x02D8#32 .W32, .fetch 0x2a#32 2, .store 0x02DC#32 .W32,
           .fetch 0x2c#32 2, .load 0x5000000C#32 .W32,
           .fetch 0x2e#32 2, .branch false, .fetch 0x30#32 2,
           .fetch 0x32#32 2, .branch false, .fetch 0x34#32 2,
           .fetch 0x36#32 2, .branch (!isOneShot) ] ++
          if isOneShot then [.fetch 0x38#32 2, .fetch 0x3a#32 2, .branch true, .fetch 0xbe#32 2]
          else []) ∧
      rC.get .x2 = 0x02D0#32 ∧ rC.get .x13 = 0x50000000#32 ∧
      rC.get .x11 = if isOneShot then 1#32 else 0#32 := by
    let vA : BitVec 32 := if isOneShot then 3#32 else 2#32
    let r1 := regs.set .x11 vA
    let r2 := r1.set .x11 (vA + (-1#32))
    let r3 := r2.set .x11 (vA + (-1#32) + (-1#32))
    have d0 := ct_branch (d := ⟨r1, mkGhashMem m2, csrs⟩) (pc := 0x2e) (sz := 2) (tgt := 0x58)
      (taken := false) (by decide) (by decide) (by decide) dec_0x2e.1
      (Or.inl ⟨.x11, .x0, 42, rfl, by cases isOneShot <;> simp [r1, vA], by decide⟩)
    have d1 := ct_addi_v (d := ⟨r1, mkGhashMem m2, csrs⟩) (v := vA + (-1#32)) dec_0x30.1
      (by simp [r1])
    have d2 := ct_branch (d := ⟨r2, mkGhashMem m2, csrs⟩) (pc := 0x32) (sz := 2) (tgt := 0x80)
      (taken := false) (by decide) (by decide) (by decide) dec_0x32.1
      (Or.inl ⟨.x11, .x0, 78, rfl, by cases isOneShot <;> simp [r2, vA], by decide⟩)
    have d3 := ct_addi_v (d := ⟨r2, mkGhashMem m2, csrs⟩) (v := vA + (-1#32) + (-1#32))
      dec_0x34.1 (by simp [r2])
    have d4 := ct_branch (d := ⟨r3, mkGhashMem m2, csrs⟩) (pc := 0x36) (sz := 2) (tgt := 0xc0)
      (taken := !isOneShot) (by decide) (by decide) (by decide) dec_0x36.1
      (Or.inl ⟨.x11, .x0, 138, rfl, by cases isOneShot <;> simp [r3, vA], by decide⟩)
    have hPreD := i0.trans (i1.trans (i2.trans (d0.trans (d1.trans (d2.trans (d3.trans d4))))))
    cases isOneShot with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hPreD ⊢
      exact ⟨r3, by simpa using hPreD, by simp [r3, r2, r1, hsp], by simp [r3, r2, r1, ha3],
        by simp [r3, vA]⟩
    | true =>
      simp only [↓reduceIte, Bool.not_true] at hPreD ⊢
      let r4 := r3.set .x11 0#32
      let r5 := r4.set .x11 1#32
      have d5 := ct_addi_v (d := ⟨r3, mkGhashMem m2, csrs⟩) (v := 0#32) dec_0x38.1
        (by simp [r3, vA])
      have d6 := ct_branch (d := ⟨r4, mkGhashMem m2, csrs⟩) (pc := 0x3a) (sz := 2) (tgt := 0xbe)
        (taken := true) (by decide) (by decide) (by decide) dec_0x3a.1
        (Or.inl ⟨.x11, .x0, 132, rfl, by simp [r4], by decide⟩)
      have d7 := ct_addi_v (d := ⟨r4, mkGhashMem m2, csrs⟩) (v := 1#32) dec_0xbe.1 (by simp)
      exact ⟨r5, by simpa using hPreD.trans (d5.trans (d6.trans d7)),
        by simp [r5, r4, r3, r2, r1, hsp], by simp [r5, r4, r3, r2, r1, ha3], by simp [r5]⟩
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
  have c0 := ct_addi_v (d := ⟨rC, mkGhashMem m2, csrs⟩) (v := 0x50000010#32)
    dec_0xc0.1 (by simp [ha3C])
  have c1 := ct_lw_mbBody_f (idx := ⟨2, by decide⟩) (regs := v0) (m := m2) (csrs := csrs)
    hcfg hdma dec_0xc4.1 (by simp [v0])
  rw [show m2.mbBody ⟨2, by decide⟩ = m.dmaBase from hptr] at c1
  have c2 := ct_lw_mbBody_f (idx := ⟨3, by decide⟩) (regs := v1) (m := m2) (csrs := csrs)
    hcfg hdma dec_0xc6.1 (by simp [v1, v0])
  rw [show m2.mbBody ⟨3, by decide⟩ = BitVec.ofNat 32 n from hnum] at c2
  have c3 := ct_lw_mbBody_f (idx := ⟨4, by decide⟩) (regs := v2) (m := m2) (csrs := csrs)
    hcfg hdma dec_0xc8.1 (by simp [v2, v1, v0])
  have hand3 : m.dmaBase &&& 3#32 = 0#32 := by wnf_omega
  have c4 := ct_andi_v (d := ⟨v3, mkGhashMem m2, csrs⟩) (v := 0#32) dec_0xca.1
    (by simp [v3, v2, v1, hand3])
  have c5 := ct_branch (d := ⟨v4, mkGhashMem m2, csrs⟩) (pc := 0xce) (sz := 2) (tgt := 0x70)
    (taken := false) (by decide) (by decide) (by decide) dec_0xce.1
    (Or.inr (Or.inl ⟨.x14, .x0, -94, rfl, by simp [v4], by decide⟩))
  have c6 := ct_addi_v (d := ⟨v4, mkGhashMem m2, csrs⟩) (v := 0x50000080#32)
    dec_0xd0.1 (by simp [v4, v3, v2, v1, v0, ha3C])
  have hult1 : m.dmaBase.ult 0x50000080#32 = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega
  have c7 := ct_branch (d := ⟨v5, mkGhashMem m2, csrs⟩) (pc := 0xd4) (sz := 4) (tgt := 0x70)
    (taken := false) (by decide) (by decide) (by decide) dec_0xd4.1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x8, .x14, -100, rfl,
      by simp [v5, v4, v3, v2, v1, hult1], by decide⟩)))))
  have c8 := ct_lui_v (d := ⟨v5, mkGhashMem m2, csrs⟩) (v := 0x5001F000#32) dec_0xd8.1 (by decide)
  have hult2 : m.dmaBase.ult 0x5001F000#32 = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    omega
  have c9 := ct_branch (d := ⟨v6, mkGhashMem m2, csrs⟩) (pc := 0xdc) (sz := 4) (tgt := 0x70)
    (taken := false) (by decide) (by decide) (by decide) dec_0xdc.1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x8, .x15, -108, rfl,
      by simp [v6, v5, v4, v3, v2, v1, hult2], by decide⟩)))))
  have hnNe0 : (BitVec.ofNat 32 n == 0#32) = false :=
    beq_false_of_ne fun heq => by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
  have c10 := ct_branch (d := ⟨v6, mkGhashMem m2, csrs⟩) (pc := 0xe0) (sz := 2) (tgt := 0x74)
    (taken := false) (by decide) (by decide) (by decide) dec_0xe0.1
    (Or.inl ⟨.x9, .x0, -108, rfl, by simp [v6, v5, v4, v3, v2, hnNe0], by decide⟩)
  have hsrl13 : BitVec.ofNat 32 n >>> 13 = 0#32 := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    omega)
  have c11 := ct_srli_v (d := ⟨v6, mkGhashMem m2, csrs⟩) (v := 0#32)
    dec_0xe2.1 (by simp [v6, v5, v4, v3, v2, hsrl13])
  have c12 := ct_branch (d := ⟨v7, mkGhashMem m2, csrs⟩) (pc := 0xe6) (sz := 2) (tgt := 0x74)
    (taken := false) (by decide) (by decide) (by decide) dec_0xe6.1
    (Or.inr (Or.inl ⟨.x14, .x0, -114, rfl, by simp [v7], by decide⟩))
  have c13 := ct_sw_sram_f (idx := ⟨0, by decide⟩) (regs := v7) (m := m2) (csrs := csrs)
    hcfg hdma dec_0xe8.1 (by simp [v7, v6, v5, v4, v3, v2, v1, v0, hspC])
  rw [show { m2 with sram := wordArrSet m2.sram ⟨0, by decide⟩ (v7.get .x9) } = m3 by
    simp [m3, v7, v6, v5, v4, v3, v2]] at c13
  have hsll4 : BitVec.ofNat 32 n <<< 4 = BitVec.ofNat 32 (16 * n) := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    omega)
  have c14 := ct_slli_v (d := ⟨v7, mkGhashMem m3, csrs⟩) (v := BitVec.ofNat 32 (16 * n))
    dec_0xea.1 (by simp [v7, v6, v5, v4, v3, v2, hsll4])
  have c15 := ct_add_v (d := ⟨v8, mkGhashMem m3, csrs⟩)
    (v := BitVec.ofNat 32 (16 * n) + m.dmaBase) dec_0xec.1
    (by simp [v8, v7, v6, v5, v4, v3, v2, v1])
  have hult3 : (0x5001F000#32 : BitVec 32).ult (BitVec.ofNat 32 (16 * n) + m.dmaBase) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega
  have c16 := ct_branch (d := ⟨v9, mkGhashMem m3, csrs⟩) (pc := 0xee) (sz := 4) (tgt := 0x74)
    (taken := false) (by decide) (by decide) (by decide) dec_0xee.1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x9, -122, rfl,
      by simp [v9, v8, v7, v6, hult3], by decide⟩)))))
  have c17 := ct_sw_sram_f (idx := ⟨1, by decide⟩) (regs := v9) (m := m3) (csrs := csrs)
    hcfg hdma dec_0xf2.1 (by simp [v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, hspC])
  rw [show { m3 with sram := wordArrSet m3.sram ⟨1, by decide⟩ (v9.get .x8) } = m4 by
    simp [m4, v9, v8, v7, v6, v5, v4, v3, v2, v1]] at c17
  have c18 := ct_branch (d := ⟨v9, mkGhashMem m4, csrs⟩) (pc := 0xf4) (sz := 2) (tgt := 0xfa)
    (taken := !isOneShot) (by decide) (by decide) (by decide) dec_0xf4.1
    (Or.inl ⟨.x11, .x0, 6, rfl, by
      simp only [v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, RegFile.get_set_of_ne, ne_eq,
        reduceCtorEq, not_false_eq_true, ha1C]
      cases isOneShot <;> rfl, by decide⟩)
  have hVal := hDisp.trans (c0.trans (c1.trans (c2.trans (c3.trans (c4.trans (c5.trans (c6.trans
    (c7.trans (c8.trans (c9.trans (c10.trans (c11.trans (c12.trans (c13.trans (c14.trans
      (c15.trans (c16.trans (c17.trans c18))))))))))))))))))
  have hPVal : GhashPureLeak (dispatchGhashValLeak isOneShot reloadH) := by
    unfold dispatchGhashValLeak
    repeat apply ghashPureLeak_append
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> dsimp only <;> try first | exact True.intro | exact Nat.le_of_ble_eq_true rfl
      · exact ⟨dec_0x28.2, by decide⟩
      · exact ⟨dec_0x2a.2, by decide⟩
      · exact ⟨dec_0x2c.2, by decide⟩
      · exact ⟨dec_0x2e.2, by decide⟩
      · exact ⟨dec_0x30.2, by decide⟩
      · exact ⟨dec_0x32.2, by decide⟩
      · exact ⟨dec_0x34.2, by decide⟩
      · exact ⟨dec_0x36.2, by decide⟩
    · cases isOneShot
      · exact ghashPureLeak_nil
      · intro e he
        simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> dsimp only <;> try exact True.intro
        · exact ⟨dec_0x38.2, by decide⟩
        · exact ⟨dec_0x3a.2, by decide⟩
        · exact ⟨dec_0xbe.2, by decide⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
        dsimp only <;> try first | exact True.intro | exact Nat.le_of_ble_eq_true rfl
      · exact ⟨dec_0xc0.2, by decide⟩
      · exact ⟨dec_0xc4.2, by decide⟩
      · exact ⟨dec_0xc6.2, by decide⟩
      · exact ⟨dec_0xc8.2, by decide⟩
      · exact ⟨dec_0xca.2, by decide⟩
      · exact ⟨dec_0xce.2, by decide⟩
      · exact ⟨dec_0xd0.2, by decide⟩
      · exact ⟨dec_0xd4.2, by decide⟩
      · exact ⟨dec_0xd8.2, by decide⟩
      · exact ⟨dec_0xdc.2, by decide⟩
      · exact ⟨dec_0xe0.2, by decide⟩
      · exact ⟨dec_0xe2.2, by decide⟩
      · exact ⟨dec_0xe6.2, by decide⟩
      · exact ⟨dec_0xe8.2, by decide⟩
      · exact ⟨dec_0xea.2, by decide⟩
      · exact ⟨dec_0xec.2, by decide⟩
      · exact ⟨dec_0xee.2, by decide⟩
      · exact ⟨dec_0xf2.2, by decide⟩
      · exact ⟨dec_0xf4.2, by decide⟩
    · cases isOneShot
      · exact ghashPureLeak_nil
      · intro e he
        simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> dsimp only <;> try exact True.intro
        · exact ⟨dec_0xf6.2, by decide⟩
        · exact ⟨dec_0xf8.2, by decide⟩
  cases isOneShot with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hVal ⊢
    refine ⟨v9, ctReach_eq_leak' hVal (by simp [dispatchGhashValLeak]),
      by simp [v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, hspC],
      by simp [v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, ha3C], hPVal⟩
  | true =>
    simp only [Bool.true_and, ↓reduceIte] at hVal ⊢
    let v10 := v9.set .x10 (flg &&& 2#32)
    have hfl1 : ((flg &&& 2#32) != 0#32) = reloadH := (bv32_and_bit1' flg).trans hflg
    have c19 := ct_andi_v (d := ⟨v9, mkGhashMem m4, csrs⟩) (v := flg &&& 2#32)
      dec_0xf6.1 (by simp [v9, v8, v7, v6, v5, v4, v3])
    have c20 := ct_branch (d := ⟨v10, mkGhashMem m4, csrs⟩) (pc := 0xf8) (sz := 2) (tgt := 0x82)
      (taken := reloadH) (by decide) (by decide) (by decide) dec_0xf8.1
      (Or.inr (Or.inl ⟨.x10, .x0, -118, rfl, by
        simp only [v10, RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true]
        exact hfl1, by decide⟩))
    refine ⟨v10, ctReach_eq_leak' (hVal.trans (c19.trans c20))
      (by simp [dispatchGhashValLeak]),
      by simp [v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, hspC],
      by simp [v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, ha3C], hPVal⟩

theorem obs_ghash_body_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    {h : BitVec 128} {n : Nat} {resetY : Bool}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hnPos : 1 ≤ n) (hnLt : n < 8192) (hlen : 4 * n ≤ m.dmaWords.length)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32)
    (hNum : m.sram ⟨0, by decide⟩ = BitVec.ofNat 32 n)
    (hPtr : m.sram ⟨1, by decide⟩ = m.dmaBase)
    (hTabs : SramHasShoupTables m.sram h)
    (hflg : (m.mbBody ⟨4, by decide⟩).getLsbD 0 = resetY) :
    ∃ (regs' : RegFile 32) (sram' : Fin 844 → BitVec 32) (b' : Fin 16 → BitVec 32)
      (Δ : LeakTrace 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0xfa⟩
        ⟨⟨regs', mkGhashMem { m with sram := sram', mbBody := b' }, csrs⟩, Int64.ofNat 0x58⟩ Δ ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      GhashPureLeak Δ ∧
      fetchPcsOfLeak Δ = ghashBodyPcs n resetY ∧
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
    hcfg hdma dec_0x10a.1 (by simp [r7, r6, r5, r4, r3, r2, r1, ha3])
  have i8 := ct_andi_v (d := ⟨r8, mkGhashMem m, csrs⟩) (v := m.mbBody ⟨4, by decide⟩ &&& 1#32)
    dec_0x10c.1 (by simp [r8])
  have hfl0 : ((m.mbBody ⟨4, by decide⟩ &&& 1#32) != 0#32) = resetY :=
    (bv32_and_bit0' (m.mbBody ⟨4, by decide⟩)).trans hflg
  have i9 := ct_branch (d := ⟨r9, mkGhashMem m, csrs⟩) (pc := 0x10e) (sz := 2) (tgt := 0x11c)
    (taken := resetY) (by decide) (by decide) (by decide) dec_0x10e.1
    (Or.inr (Or.inl ⟨.x14, .x0, 14, rfl, by simpa [r9] using hfl0, by decide⟩))
  have hPre := i0.trans (i1.trans (i2.trans (i3.trans (i4.trans (i5.trans (i6.trans
    (i7.trans (i8.trans i9))))))))
  let preLeak : LeakTrace 32 :=
    [ .fetch 0xfa#32 2, .fetch 0xfc#32 2, .fetch 0xfe#32 4,
      .fetch 0x102#32 2, .fetch 0x104#32 2, .fetch 0x106#32 2, .fetch 0x108#32 2,
      .fetch 0x10a#32 2, .load 0x5000001C#32 .W32, .fetch 0x10c#32 2,
      .fetch 0x10e#32 2, .branch resetY ]
  let loadYLeak : LeakTrace 32 :=
    [ .fetch 0x110#32 4, .fetch 0x114#32 2, .load 0x50000030#32 .W32,
      .fetch 0x116#32 2, .load 0x50000034#32 .W32,
      .fetch 0x118#32 2, .load 0x50000038#32 .W32,
      .fetch 0x11a#32 2, .load 0x5000003C#32 .W32 ]
  have hY0 : ∃ (rL : RegFile 32) (Δpre : LeakTrace 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0xfa⟩
        ⟨⟨rL, mkGhashMem m, csrs⟩, Int64.ofNat 0x11c⟩ Δpre ∧
      rL.get .x2 = 0x02D0#32 ∧ rL.get .x4 = 0x0C00#32 ∧ rL.get .x5 = 0x0800#32 ∧
      GhashPureLeak Δpre ∧
      fetchPcsOfLeak Δpre =
        [ 0xfa#32, 0xfc#32, 0xfe#32, 0x102#32, 0x104#32, 0x106#32, 0x108#32,
          0x10a#32, 0x10c#32, 0x10e#32 ] ++
        (if resetY then [] else [0x110#32, 0x114#32, 0x116#32, 0x118#32, 0x11a#32]) ∧
      extBusLeak Δpre = preLeak ++ (if resetY then [] else loadYLeak) := by
    have hPP : GhashPureLeak preLeak := by
      intro e he
      simp only [preLeak, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only <;> try exact True.intro
      · exact ⟨dec_0xfa.2, by decide⟩
      · exact ⟨dec_0xfc.2, by decide⟩
      · exact ⟨dec_0xfe.2, by decide⟩
      · exact ⟨dec_0x102.2, by decide⟩
      · exact ⟨dec_0x104.2, by decide⟩
      · exact ⟨dec_0x106.2, by decide⟩
      · exact ⟨dec_0x108.2, by decide⟩
      · exact ⟨dec_0x10a.2, by decide⟩
      · exact ⟨dec_0x10c.2, by decide⟩
      · exact ⟨dec_0x10e.2, by decide⟩
    cases resetY with
    | true =>
      simp only [↓reduceIte] at hPre ⊢
      refine ⟨r9, _, by simpa using hPre,
        by simp [r9, r8, r7, r6, r5, r4, r3, r2, r1, hsp],
        by simp [r9, r8, r7, r6, r5, r4, r3], by simp [r9, r8, r7, r6, r5, r4, r3, r2],
        by simpa using hPP, by simp [fetchPcsOfLeak], by simp [extBusLeak, preLeak]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hPre ⊢
      let l0 := r9.set .x12 0x50000030#32
      let l1 := l0.set .x8 (m.mbBody ⟨9, by decide⟩)
      let l2 := l1.set .x9 (m.mbBody ⟨10, by decide⟩)
      let l3 := l2.set .x10 (m.mbBody ⟨11, by decide⟩)
      let l4 := l3.set .x11 (m.mbBody ⟨12, by decide⟩)
      have y0 := ct_addi_v (d := ⟨r9, mkGhashMem m, csrs⟩) (v := 0x50000030#32)
        dec_0x110.1 (by simp [r9, r8, r7, r6, r5, r4, r3, r2, r1, ha3])
      have y1 := ct_lw_mbBody_f (idx := ⟨9, by decide⟩) (regs := l0) (m := m) (csrs := csrs)
        hcfg hdma dec_0x114.1 (by simp [l0])
      have y2 := ct_lw_mbBody_f (idx := ⟨10, by decide⟩) (regs := l1) (m := m) (csrs := csrs)
        hcfg hdma dec_0x116.1 (by simp [l1, l0])
      have y3 := ct_lw_mbBody_f (idx := ⟨11, by decide⟩) (regs := l2) (m := m) (csrs := csrs)
        hcfg hdma dec_0x118.1 (by simp [l2, l1, l0])
      have y4 := ct_lw_mbBody_f (idx := ⟨12, by decide⟩) (regs := l3) (m := m) (csrs := csrs)
        hcfg hdma dec_0x11a.1 (by simp [l3, l2, l1, l0])
      have hPL : GhashPureLeak loadYLeak := by
        intro e he
        simp only [loadYLeak, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only <;> try exact True.intro
        · exact ⟨dec_0x110.2, by decide⟩
        · exact ⟨dec_0x114.2, by decide⟩
        · exact ⟨dec_0x116.2, by decide⟩
        · exact ⟨dec_0x118.2, by decide⟩
        · exact ⟨dec_0x11a.2, by decide⟩
      refine ⟨l4, _, hPre.trans (y0.trans (y1.trans (y2.trans (y3.trans y4)))),
        by simp [l4, l3, l2, l1, l0, r9, r8, r7, r6, r5, r4, r3, r2, r1, hsp],
        by simp [l4, l3, l2, l1, l0, r9, r8, r7, r6, r5, r4, r3],
        by simp [l4, l3, l2, l1, l0, r9, r8, r7, r6, r5, r4, r3, r2],
        ghashPureLeak_eq' (ghashPureLeak_append hPP hPL) rfl,
        by simp [fetchPcsOfLeak], by simp [extBusLeak, preLeak, loadYLeak]⟩
  obtain ⟨rL, Δpre, hPreR, hspL, htpL, ht0L, hPPre, hPcPre, hExtPre⟩ := hY0
  obtain ⟨rB, sramB, Δblk, hBlk, _, hspB, _, _, _, hPBlk, hPcBlk, hExtBlk⟩ :=
    block_loop_spec hcfg n 0 hnPos hnLt rL m csrs hdma (by simpa using hlen)
      hspL htpL ht0L hNum (by simpa using hPtr) hTabs
  let mB := { m with sram := sramB }
  let rA3 := rB.set .x13 0x50000000#32
  let rJ := rA3.set .x0 0x196#32
  have j0 := ct_lui_v (d := ⟨rB, mkGhashMem mB, csrs⟩) (v := 0x50000000#32) dec_0x190.1 (by decide)
  have j1 := ct_jal (d := ⟨rA3, mkGhashMem mB, csrs⟩) (pc := 0x194) (sz := 2) (tgt := 0x4c)
    (by decide) (by decide) (by decide) dec_0x194.1 (by decide)
  obtain ⟨hSt, hPSt⟩ := obs_store_tag_y_ct_spec hcfg (regs := rJ) (m := mB) (csrs := csrs) hdma
    (by simp [rJ, rA3])
  have hPJ : GhashPureLeak [.fetch 0x190#32 4, .fetch 0x194#32 2, .jump] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> dsimp only <;> try exact True.intro
    · exact ⟨dec_0x190.2, by decide⟩
    · exact ⟨dec_0x194.2, by decide⟩
  have hAll := hPreR.trans (hBlk.trans ((j0.trans j1).trans hSt))
  refine ⟨rJ.set .x12 0x50000030#32, sramB, _, _, hAll,
    by simp [rJ, rA3, hspB], by simp [rJ, rA3],
    ghashPureLeak_append hPPre (ghashPureLeak_append hPBlk (ghashPureLeak_append hPJ hPSt)), ?_, ?_⟩
  · simp only [fetchPcsOfLeak_append, hPcPre, hPcBlk, ghashBodyPcs, storeTagYLeak,
      fetchPcsOfLeak, List.append_assoc]
    rfl
  · simp only [extBusLeak_append, hExtPre, hExtBlk, ghashBodyExtLeak, List.append_assoc]
    simp [extBusLeak, storeTagYLeak, preLeak, loadYLeak]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
