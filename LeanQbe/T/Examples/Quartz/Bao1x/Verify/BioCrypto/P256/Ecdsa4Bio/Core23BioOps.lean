/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23IoKit
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridge
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 2 & 3 BIO Event, Direct FIFO-SRAM, & Park Wrappers (`Ecdsa4Bio.Core23BioOps`)

Provides O(1)-term-size existential `BioKrakenRelScratch` step wrappers for:
1. Event register operations: `step_evMask_ex` (`mv x27, rs`), `step_evSet_ex` (`mv x28, rs`),
   `step_evClr_ex` (`mv x29, rs`), `step_evWait_ex` (`mv rd, x30`).
2. Direct FIFO↔local-SRAM memory operations: `step_lwPushFifo_ex` (`lw x(16+fid), imm(base)`),
   `step_swPopFifo_ex` (`sw x(16+fid), imm(base)`).
3. Infinite-loop park (`c.j +0`): `bioPark_io` (for `.Lc2_done` `0x09fc` & `.Lc3_done` `0x0a48`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

private theorem pc_next_even_bo {pc : BitVec 32} (hev : pc.getLsbD 0 = false) (sz : Nat)
    (hsz : sz = 2 ∨ sz = 4) :
    (((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32) = pc + BitVec.ofNat 32 sz ∧
    (pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
  have hev' : (pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
    rcases hsz with rfl | rfl <;> wnf_bv
  have h1 : pc &&& ~~~1#32 = pc := by wnf_bv
  have h2 : (pc + BitVec.ofNat 32 sz) &&& ~~~1#32 = pc + BitVec.ofNat 32 sz := by wnf_bv
  rw [h1, h2]
  exact ⟨rfl, hev'⟩

private theorem bioOffDmemPreserved_setEventBits (cid : CoreId) (dm : Mem 32)
    (sh : BioSharedState) (eb' : BitVec 24) :
    bioOffDmemPreserved cid dm sh { sh with eventBits := eb' } :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem bioOffDmemPreserved_refl' (cid : CoreId) (dm : Mem 32) (sh : BioSharedState) :
    bioOffDmemPreserved cid dm sh sh :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem mem_loadBytes4_get? {dm : Mem 32} {addr : BitVec 32} {bs : List UInt8}
    (hload : dm.loadBytes addr 4 = some bs) {k : Nat} (hk : k < 4) :
    ∃ hkl : k < bs.length, dm.get? (addr + BitVec.ofNat 32 k) = some bs[k] := by
  rw [LeanQbe.T.mem_loadBytes_def] at hload
  simp only [List.range, List.range.loop, List.map, List.mapM, List.mapM.loop, id_eq,
    Option.bind_eq_bind] at hload
  cases hg0 : dm.get? (addr + BitVec.ofNat 32 0) with
  | none => rw [hg0] at hload; cases hload
  | some b0 =>
    rw [hg0] at hload; simp only [Option.bind_some] at hload
    cases hg1 : dm.get? (addr + BitVec.ofNat 32 1) with
    | none => rw [hg1] at hload; cases hload
    | some b1 =>
      rw [hg1] at hload; simp only [Option.bind_some] at hload
      cases hg2 : dm.get? (addr + BitVec.ofNat 32 2) with
      | none => rw [hg2] at hload; cases hload
      | some b2 =>
        rw [hg2] at hload; simp only [Option.bind_some] at hload
        cases hg3 : dm.get? (addr + BitVec.ofNat 32 3) with
        | none => rw [hg3] at hload; cases hload
        | some b3 =>
          rw [hg3] at hload
          simp only [Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append, Option.some.injEq] at hload
          subst hload
          match k, hk with
          | 0, _ => exact ⟨by simp, hg0⟩
          | 1, _ => exact ⟨by simp, hg1⟩
          | 2, _ => exact ⟨by simp, hg2⟩
          | 3, _ => exact ⟨by simp, hg3⟩

private theorem u32_toBytes_get (v : BitVec 32) {k : Nat} (hk : k < 4) :
    ((UInt32.ofBitVec v).toBytes[k]'(by rw [UInt32.toBytes_length]; exact hk)).toBitVec =
      v.extractLsb' (8 * k) 8 := by
  have hv : (UInt32.ofBitVec v).toBytes = Int.toBytes 4 v.toInt := rfl
  have h1 : ∀ j (hj : j < 4),
      ((Int.toBytes 4 v.toInt)[j]'(by rw [Int.toBytes_length]; exact hj)).toBitVec =
        v.extractLsb' (8 * j) 8 := fun j hj => by
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [Int.toBytes, List.getElem_cons_zero, List.getElem_cons_succ]
      wnf_omega
  simpa only [hv] using h1 k hk

private theorem storeInt4_mem_iff {dm : Mem 32} {addr : BitVec 32} {bs : List UInt8}
    (hload : dm.loadBytes addr 4 = some bs) (v : Int) (a : BitVec 32) :
    a ∈ Mem.storeInt dm addr 4 v ↔ a ∈ dm := by
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
      Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, mem_At_iff, Int.toBytes_length]
  constructor
  · rintro (h | ⟨k, hk, rfl⟩)
    · exact h
    · obtain ⟨_, hg⟩ := mem_loadBytes4_get? hload hk
      rw [Std.ExtHashMap.get?_eq_getElem?] at hg
      exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hg]; rfl)
  · exact Or.inl

private theorem storeInt4_get?_of_ne {dm : Mem 32} {addr a : BitVec 32} (v : Int)
    (hne : ¬(a - addr).toNat < 4) :
    (Mem.storeInt dm addr 4 v).get? a = dm.get? a := by
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
      Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union,
      get?_At (Int.toBytes 4 v) addr a (by rw [Int.toBytes_length]; decide),
      Std.ExtHashMap.get?_eq_getElem?]
  have hnone : (Int.toBytes 4 v)[(a - addr).toNat]? = none :=
    List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)
  rw [hnone]; rfl

/-! ## 1. Event Register Steps (`x27` mask, `x28` set, `x29` clear, `x30` wait) -/

/-- `mv x27, rs` (`ADD .x27 .x0 rs`, `rs < 16`): sets `eventMask := v`, `ops = []`. -/
theorem step_evMask_ex {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 sz : Nat} {rs : Reg} {v : BitVec 32}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : ks.pc = pcAt 0#32 (2 * h0)) (hsz : sz = 2 ∨ sz = 4)
    (hchk : checkBioInsnAt (c23TextWords cid) h0 sz (.ADD .x27 .x0 rs) = true)
    (hrs : rs.toNat < 16) (hv : ks.data.regs.get rs = v) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid c sh clks c' sh' [] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (2 * h0 + sz) ∧
      ks'.data.regs = ks.data.regs.set .x27 v ∧
      ks'.data.dmem = ks.data.dmem ∧
      c'.eventMask = v ∧
      sh' = sh ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  have hpcC := corePc_of_rel_pcAt hrel hpc
  obtain ⟨d, hdec, hwf, hdsz, hdop⟩ := bioDecode_of_checkBioInsnAt hrel hpcC hchk
  have ⟨hnext, hev⟩ := pc_next_even_bo hrel.pcEven sz hsz
  have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * h0 + sz) := by rw [hdsz, hnext, hpcC, ← BitVec.ofNat_add]
  have hev' : (BitVec.ofNat 32 (2 * h0 + sz)).getLsbD 0 = false := by
    rw [hpcC, ← BitVec.ofNat_add] at hev; exact hev
  have hcv : c.regs.get rs = v := by rw [← hrel.regsEq rs hrs, hv]
  have hE : ∀ clk : BitVec 30, CoreIoExec cid c sh [clk]
      { c with pc := BitVec.ofNat 32 (2 * h0 + sz), eventMask :=
        v } sh [] [BitVec.ofNat 32 (2 * h0)] := by
    intro clk
    have h := coreIoExec_cmv_deviceWrite clk hrel.notTrapped hrel.noPending hdec hwf hdop hrs
      (Or.inl rfl)
    dsimp only at h; rwa [hnextEq, hcv, hpcC] at h
  have hR : BioKrakenRelScratch cid (c23TextBytes cid) 0#32
      { c with pc := BitVec.ofNat 32 (2 * h0 + sz), eventMask := v } sh
      { data := { ks.data with regs := ks.data.regs.set .x27 v }, pc := pcAt 0#32 (2 * h0 + sz) } :=
    { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEven := hev',
      pcEq := by simp [pcAt],
      regsEq := fun r hr => by
        have hne : Reg.x27 ≠ r := fun h => by subst h; exact absurd hr (by decide)
        rw [RegFile.get_set_of_ne _ hne]; exact hrel.regsEq r hr,
      memEq := hrel.memEq, memDom := hrel.memDom, codeEq := hrel.codeEq, codeDisj := hrel.codeDisj,
      x26Eq := by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrel.x26Eq,
      x27Eq := by rw [RegFile.get_set_same _ (by decide)] }
  exact ⟨_, _, _, coreIoExec_single_of_forall hE, hR, rfl, rfl, rfl, rfl, rfl,
    bioOffDmemPreserved_refl' ..⟩

/-- `mv x28, rs` (`ADD .x28 .x0 rs`, `rs < 16`): sets `eventBits ||| m24`, `ops = [.evSet m24]`. -/
theorem step_evSet_ex {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 sz : Nat} {rs : Reg} {v : BitVec 32}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : ks.pc = pcAt 0#32 (2 * h0)) (hsz : sz = 2 ∨ sz = 4)
    (hchk : checkBioInsnAt (c23TextWords cid) h0 sz (.ADD .x28 .x0 rs) = true)
    (hrs : rs.toNat < 16) (hv : ks.data.regs.get rs = v) :
    let m24 := v.extractLsb' 0 24
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid c sh clks c' sh' [.evSet m24] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (2 * h0 + sz) ∧
      ks'.data = ks.data ∧
      sh'.fifos = sh.fifos ∧
      sh'.eventBits = sh.eventBits ||| m24 ∧
      sh'.filter = sh.filter ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  have hpcC := corePc_of_rel_pcAt hrel hpc
  obtain ⟨d, hdec, hwf, hdsz, hdop⟩ := bioDecode_of_checkBioInsnAt hrel hpcC hchk
  have ⟨hnext, hev⟩ := pc_next_even_bo hrel.pcEven sz hsz
  have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * h0 + sz) := by rw [hdsz, hnext, hpcC, ← BitVec.ofNat_add]
  have hev' : (BitVec.ofNat 32 (2 * h0 + sz)).getLsbD 0 = false := by
    rw [hpcC, ← BitVec.ofNat_add] at hev; exact hev
  have hcv : c.regs.get rs = v := by rw [← hrel.regsEq rs hrs, hv]
  have hE : ∀ clk : BitVec 30, CoreIoExec cid c sh [clk]
      { c with pc := BitVec.ofNat 32 (2 * h0 + sz) }
      { sh with eventBits := sh.eventBits ||| v.extractLsb' 0 24 }
      [.evSet (v.extractLsb' 0 24)] [BitVec.ofNat 32 (2 * h0)] := by
    intro clk
    have h := coreIoExec_cmv_deviceWrite clk hrel.notTrapped hrel.noPending hdec hwf hdop hrs
      (Or.inr (Or.inl rfl))
    dsimp only at h; rwa [hnextEq, hcv, hpcC] at h
  have hR : BioKrakenRelScratch cid (c23TextBytes cid) 0#32
      { c with pc := BitVec.ofNat 32 (2 * h0 + sz) }
      { sh with eventBits := sh.eventBits ||| v.extractLsb' 0 24 }
      { ks with pc := pcAt 0#32 (2 * h0 + sz) } :=
    { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEven := hev',
      pcEq := by simp [pcAt], regsEq := hrel.regsEq, memEq := hrel.memEq, memDom := hrel.memDom,
      codeEq := hrel.codeEq, codeDisj := hrel.codeDisj, x26Eq := hrel.x26Eq, x27Eq := hrel.x27Eq }
  exact ⟨_, _, _, coreIoExec_single_of_forall hE, hR, rfl, rfl, rfl, rfl, rfl,
    bioOffDmemPreserved_setEventBits ..⟩

/-- `mv x29, rs` (`ADD .x29 .x0 rs`, `rs < 16`): clears `eventBits &&& ~~~m24`, `ops = [.evClr
m24]`. -/
theorem step_evClr_ex {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 sz : Nat} {rs : Reg} {v : BitVec 32}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : ks.pc = pcAt 0#32 (2 * h0)) (hsz : sz = 2 ∨ sz = 4)
    (hchk : checkBioInsnAt (c23TextWords cid) h0 sz (.ADD .x29 .x0 rs) = true)
    (hrs : rs.toNat < 16) (hv : ks.data.regs.get rs = v) :
    let m24 := v.extractLsb' 0 24
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid c sh clks c' sh' [.evClr m24] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (2 * h0 + sz) ∧
      ks'.data = ks.data ∧
      sh'.fifos = sh.fifos ∧
      sh'.eventBits = sh.eventBits &&& ~~~m24 ∧
      sh'.filter = sh.filter ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  have hpcC := corePc_of_rel_pcAt hrel hpc
  obtain ⟨d, hdec, hwf, hdsz, hdop⟩ := bioDecode_of_checkBioInsnAt hrel hpcC hchk
  have ⟨hnext, hev⟩ := pc_next_even_bo hrel.pcEven sz hsz
  have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * h0 + sz) := by rw [hdsz, hnext, hpcC, ← BitVec.ofNat_add]
  have hev' : (BitVec.ofNat 32 (2 * h0 + sz)).getLsbD 0 = false := by
    rw [hpcC, ← BitVec.ofNat_add] at hev; exact hev
  have hcv : c.regs.get rs = v := by rw [← hrel.regsEq rs hrs, hv]
  have hE : ∀ clk : BitVec 30, CoreIoExec cid c sh [clk]
      { c with pc := BitVec.ofNat 32 (2 * h0 + sz) }
      { sh with eventBits := sh.eventBits &&& ~~~(v.extractLsb' 0 24) }
      [.evClr (v.extractLsb' 0 24)] [BitVec.ofNat 32 (2 * h0)] := by
    intro clk
    have h := coreIoExec_cmv_deviceWrite clk hrel.notTrapped hrel.noPending hdec hwf hdop hrs
      (Or.inr (Or.inr rfl))
    dsimp only at h; rwa [hnextEq, hcv, hpcC] at h
  have hR : BioKrakenRelScratch cid (c23TextBytes cid) 0#32
      { c with pc := BitVec.ofNat 32 (2 * h0 + sz) }
      { sh with eventBits := sh.eventBits &&& ~~~(v.extractLsb' 0 24) }
      { ks with pc := pcAt 0#32 (2 * h0 + sz) } :=
    { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEven := hev',
      pcEq := by simp [pcAt], regsEq := hrel.regsEq, memEq := hrel.memEq, memDom := hrel.memDom,
      codeEq := hrel.codeEq, codeDisj := hrel.codeDisj, x26Eq := hrel.x26Eq, x27Eq := hrel.x27Eq }
  exact ⟨_, _, _, coreIoExec_single_of_forall hE, hR, rfl, rfl, rfl, rfl, rfl,
    bioOffDmemPreserved_setEventBits ..⟩

/-- `mv rd, x30` (`ADD rd .x0 .x30`, `rd ∈ x1..x15`): waits on `eventMask`, `ops = [.evWait mask
agg]`. -/
theorem step_evWait_ex {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 sz : Nat} {rd : Reg}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : ks.pc = pcAt 0#32 (2 * h0)) (hsz : sz = 2 ∨ sz = 4)
    (hchk : checkBioInsnAt (c23TextWords cid) h0 sz (.ADD rd .x0 .x30) = true)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid c sh clks c' sh' [.evWait c.eventMask sh.aggregatedEvents]
          [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (2 * h0 + sz) ∧
      ks'.data.regs = ks.data.regs.set rd sh.aggregatedEvents ∧
      ks'.data.dmem = ks.data.dmem ∧
      sh' = sh ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  have hpcC := corePc_of_rel_pcAt hrel hpc
  obtain ⟨d, hdec, hwf, hdsz, hdop⟩ := bioDecode_of_checkBioInsnAt hrel hpcC hchk
  have ⟨hnext, hev⟩ := pc_next_even_bo hrel.pcEven sz hsz
  have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * h0 + sz) := by rw [hdsz, hnext, hpcC, ← BitVec.ofNat_add]
  have hev' : (BitVec.ofNat 32 (2 * h0 + sz)).getLsbD 0 = false := by
    rw [hpcC, ← BitVec.ofNat_add] at hev; exact hev
  have hE : ∀ clk : BitVec 30, CoreIoExec cid c sh [clk]
      { c with pc := BitVec.ofNat 32 (2 * h0 + sz), regs := c.regs.set rd sh.aggregatedEvents }
      sh [.evWait c.eventMask sh.aggregatedEvents] [BitVec.ofNat 32 (2 * h0)] := by
    intro clk
    have h := coreIoExec_cmv_evWait clk hrel.notTrapped hrel.noPending hdec hwf hdop hrd0 hrd16
      hready
    dsimp only at h; rwa [hnextEq, hpcC] at h
  have hR : BioKrakenRelScratch cid (c23TextBytes cid) 0#32
      { c with pc := BitVec.ofNat 32 (2 * h0 + sz), regs := c.regs.set rd sh.aggregatedEvents } sh
      { data := { ks.data with regs := ks.data.regs.set rd sh.aggregatedEvents },
        pc := pcAt 0#32 (2 * h0 + sz) } :=
    { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEven := hev',
      pcEq := by simp [pcAt],
      regsEq := fun r hr => by
        by_cases heq : r = rd
        · subst heq; rw [RegFile.get_set_same _ hrd0, BioRegs.get_set_same _ hrd0 hr]
        · rw [RegFile.get_set_of_ne _ (Ne.symm heq), BioRegs.get_set_of_ne _ (Ne.symm heq)]
          exact hrel.regsEq r hr,
      memEq := hrel.memEq, memDom := hrel.memDom, codeEq := hrel.codeEq, codeDisj := hrel.codeDisj,
      x26Eq := by
        have hne : rd ≠ .x26 := fun h => by subst h; exact absurd hrd16 (by decide)
        rw [RegFile.get_set_of_ne _ hne]; exact hrel.x26Eq,
      x27Eq := by
        have hne : rd ≠ .x27 := fun h => by subst h; exact absurd hrd16 (by decide)
        rw [RegFile.get_set_of_ne _ hne]; exact hrel.x27Eq }
  exact ⟨_, _, _, coreIoExec_single_of_forall hE, hR, rfl, rfl, rfl, rfl,
    bioOffDmemPreserved_refl' ..⟩

/-! ## 2. Direct Local-SRAM ↔ FIFO Steps (`lw x(16+fid)`, `sw x(16+fid)`) -/

private theorem bioReadWord32_of_sep_u32 {cid : CoreId} {sh : BioSharedState} {dm : Mem 32}
    {addr v : BitVec 32} {R : Mem 32 → Prop}
    (hmemEq : bioMemAgrees cid sh dm) (hmem : dm =⋆ Eq ((UInt32.ofBitVec v).At addr) ⋆ R)
    (hal : isAligned .W32 addr = true) :
    bioReadWord32 cid sh addr = v := by
  have hload := Mem.loadBytes_sep (UInt32.ofBitVec v).toBytes addr 4 R dm hmem
    (UInt32.toBytes_length _) (by decide)
  have hrb : ∀ k, k < 4 →
    bioReadByte cid sh (addr + BitVec.ofNat 32 k) = v.extractLsb' (8 * k) 8 := by
    intro k hk
    obtain ⟨hkl, hg⟩ := mem_loadBytes4_get? hload hk
    have h1 := hmemEq (addr + BitVec.ofNat 32 k) _ hg
    rw [← u32_toBytes_get v hk]
    exact h1
  have hal2 : addr.extractLsb' 0 2 = 0#2 := by unfold isAligned at hal; exact beq_iff_eq.mp hal
  have haddr4 : addr.toNat % 4 = 0 := by
    have := congrArg BitVec.toNat hal2; simp [BitVec.extractLsb'] at this; exact this
  have hlanes : ∀ k, k < 4 →
    (bioReadWord32 cid sh addr).extractLsb' (8 * k) 8 = v.extractLsb' (8 * k) 8 := by
    intro k hk
    have h := hrb k hk
    unfold bioReadByte at h
    have hsw : (addr + BitVec.ofNat 32 k) &&& ~~~3#32 = addr &&& ~~~3#32 := by
      match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => wnf_omega
    have hsame : bioReadWord32 cid sh (addr + BitVec.ofNat 32 k) = bioReadWord32 cid sh addr := by
      unfold bioReadWord32 routeAddr; rw [hsw]
    have hlane : ((addr + BitVec.ofNat 32 k).extractLsb' 0 2).toNat = k := by
      match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => wnf_omega
    match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rwa [hsame, hlane] at h
  have h0 := hlanes 0 (by decide)
  have h1 := hlanes 1 (by decide)
  have h2 := hlanes 2 (by decide)
  have h3 := hlanes 3 (by decide)
  wnf_bv

/-- `lw x(16+fid), imm(base)`: loads word `v` from `dmem[addr]` and pushes `v` to `fid`. -/
theorem step_lwPushFifo_ex {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 : Nat} {fid : FifoId} {base : Reg} {imm : Int64}
    {v : BitVec 32} {es : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : ks.pc = pcAt 0#32 (2 * h0))
    (hchk : checkBioInsnAt (c23TextWords cid) h0 4 (.LW (fifoReg fid) ⟨base, .int64 imm⟩) = true)
    (hbase : base.toNat < 16)
    (hmem : ks.data.dmem =⋆ Eq ((UInt32.ofBitVec v).At (ks.data.regs.get base +
      imm.toBitVec.setWidth 32)) ⋆ R)
    (hal : isAligned .W32 (ks.data.regs.get base + imm.toBitVec.setWidth 32) = true)
    (hent : (sh.fifos.get fid).entries = es) (hlen : es.length < 8) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid c sh clks c' sh' [.fifoPush fid v] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (2 * h0 + 4) ∧
      ks'.data = ks.data ∧
      (sh'.fifos.get fid).entries = es ++ [v] ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) ∧
      sh'.eventBits = sh.eventBits ∧
      sh'.filter = sh.filter ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  have hpcC := corePc_of_rel_pcAt hrel hpc
  obtain ⟨d, hdec, hwf, hdsz, hdop⟩ := bioDecode_of_checkBioInsnAt hrel hpcC hchk
  have ⟨hnext, hev⟩ := pc_next_even_bo hrel.pcEven 4 (Or.inr rfl)
  have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * h0 + 4) := by rw [hdsz, hnext, hpcC, ← BitVec.ofNat_add]
  have hev' : (BitVec.ofNat 32 (2 * h0 + 4)).getLsbD 0 = false := by
    rw [hpcC, ← BitVec.ofNat_add] at hev; exact hev
  have hbEq : c.regs.get base = ks.data.regs.get base := (hrel.regsEq base hbase).symm
  have hw := bioFifo_writable_of_len_lt8 (by rw [hent]; exact hlen)
  have hvEq : bioReadWord32 cid sh (c.regs.get base + imm.toBitVec.setWidth 32) = v := by
    rw [hbEq]; exact bioReadWord32_of_sep_u32 hrel.memEq hmem hal
  have hE : ∀ clk : BitVec 30, CoreIoExec cid c sh [clk]
      { c with pc := BitVec.ofNat 32 (2 * h0 + 4) }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [BitVec.ofNat 32 (2 * h0)] := by
    intro clk
    have h := coreIoExec_lw_pushFifo clk hrel.notTrapped hrel.noPending hdec hwf hdop hbase hw
      (by rw [hbEq]; exact hal)
    dsimp only at h; rwa [hnextEq, hvEq, hpcC] at h
  have hR := bioKrakenRelScratch_update_fifo_pc (fid := fid)
    (f' := (sh.fifos.get fid).push v) hrel hev'
  have hpcAt : pcAt 0#32 (2 * h0 + 4) =
      Int64.ofBitVec ((BitVec.ofNat 32 (2 * h0 + 4)).zeroExtend 64) := by simp [pcAt]
  rw [← hpcAt] at hR
  refine ⟨_, _, _, coreIoExec_single_of_forall hE, hR, rfl, rfl,
    ?_, fun f hf => Vec4.get_set_of_ne _ hf.symm _, rfl, rfl, bioOffDmemPreserved_setFifo ..⟩
  rw [Vec4.get_set_same, bioFifo_entries_push (by rw [hent]; exact hlen), hent]

/-- `sw`/`c.swsp x(16+fid), imm(base)`: pops `v` from `fid` and stores `v` into local SRAM
`dmem[addr]`. -/
theorem step_swPopFifo_ex {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 sz : Nat} {fid : FifoId} {base : Reg} {imm : Int64}
    {old v : BitVec 32} {rest : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hlocal : BioLocalSramDom ks.data.dmem)
    (hpc : ks.pc = pcAt 0#32 (2 * h0)) (hsz : sz = 2 ∨ sz = 4)
    (hchk : checkBioInsnAt (c23TextWords cid) h0 sz (.SW (fifoReg fid) ⟨base, .int64 imm⟩) = true)
    (hbase : base.toNat < 16)
    (hmem : ks.data.dmem =⋆ Eq ((UInt32.ofBitVec old).At (ks.data.regs.get base +
      imm.toBitVec.setWidth 32)) ⋆ R)
    (hal : isAligned .W32 (ks.data.regs.get base + imm.toBitVec.setWidth 32) = true)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let addr := ks.data.regs.get base + imm.toBitVec.setWidth 32
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid c sh clks c' sh' [.fifoPop fid v] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (2 * h0 + sz) ∧
      ks'.data.regs = ks.data.regs ∧
      (ks'.data.dmem =⋆ Eq ((UInt32.ofBitVec v).At addr) ⋆ R) ∧
      (sh'.fifos.get fid).entries = rest ∧
      (sh'.fifos.get fid).lastRead = v ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) ∧
      sh'.eventBits = sh.eventBits ∧
      sh'.filter = sh.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  let addr := ks.data.regs.get base + imm.toBitVec.setWidth 32
  have hpcC := corePc_of_rel_pcAt hrel hpc
  obtain ⟨d, hdec, hwf, hdsz, hdop⟩ := bioDecode_of_checkBioInsnAt hrel hpcC hchk
  have ⟨hnext, hev⟩ := pc_next_even_bo hrel.pcEven sz hsz
  have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * h0 + sz) := by rw [hdsz, hnext, hpcC, ← BitVec.ofNat_add]
  have hev' : (BitVec.ofNat 32 (2 * h0 + sz)).getLsbD 0 = false := by
    rw [hpcC, ← BitVec.ofNat_add] at hev; exact hev
  have hbEq : c.regs.get base = ks.data.regs.get base := (hrel.regsEq base hbase).symm
  have hloadB := Mem.loadBytes_sep (UInt32.ofBitVec old).toBytes addr 4 R ks.data.dmem hmem
    (UInt32.toBytes_length _) (by decide)
  have haddrMem : addr ∈ ks.data.dmem := by
    obtain ⟨_, h0'⟩ := mem_loadBytes4_get? hloadB (k := 0) (by decide)
    rw [BitVec.add_zero, Std.ExtHashMap.get?_eq_getElem?] at h0'
    exact (Std.ExtHashMap.mem_iff_isSome_getElem?).mpr (by rw [h0']; rfl)
  have hlocAddr : addr.toNat < 0x1000 := hlocal addr haddrMem
  let shPop := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  let sh' := bioWriteWord32 cid shPop addr v
  let dm' := Mem.storeInt ks.data.dmem addr 4 v.toInt
  have hE : ∀ clk : BitVec 30, CoreIoExec cid c sh [clk]
      { c with pc :=
        BitVec.ofNat 32 (2 * h0 + sz) } sh' [.fifoPop fid v] [BitVec.ofNat 32 (2 * h0)] := by
    intro clk
    have h := coreIoExec_sw_popFifo clk hrel.notTrapped hrel.noPending hdec hwf hdop hbase hent
      (by rw [hbEq]; exact hal) (by rw [hbEq]; exact hlocAddr)
    dsimp only at h; rwa [hnextEq, hbEq, hpcC] at h
  have hmem' : dm' =⋆ Eq ((UInt32.ofBitVec v).At addr) ⋆ R := storeInt_sep_u32 hmem v
  have hdom : ∀ a, a ∈ dm' ↔ a ∈ ks.data.dmem := storeInt4_mem_iff hloadB v.toInt
  have hal2 : addr.extractLsb' 0 2 = 0#2 := by unfold isAligned at hal; exact beq_iff_eq.mp hal
  have haddr4 : addr.toNat % 4 = 0 := by
    have := congrArg BitVec.toNat hal2; simp [BitVec.extractLsb'] at this; exact this
  have hflatAddr : isFlatBioAddr sh.filter addr := hrel.memDom addr haddrMem
  have hrouteLoc : routeAddr sh.filter addr = .localRam ((addr &&& ~~~3#32).extractLsb' 2 10) := by
    have htop : ((addr &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
    unfold routeAddr; dsimp only; rw [htop]; rfl
  have hsh'F : sh'.fifos = shPop.fifos ∧ sh'.eventBits = sh.eventBits ∧ sh'.filter = sh.filter := by
    dsimp only [sh', bioWriteWord32, bioWriteMasked]; rw [show shPop.filter = sh.filter from rfl,
      hrouteLoc]
    exact ⟨rfl, rfl, rfl⟩
  have hbyte : ∀ a, isFlatBioAddr sh.filter a →
      bioReadByte cid sh' a =
        if (a - addr).toNat < 4 then v.extractLsb' (8 * (a - addr).toNat) 8
        else bioReadByte cid sh a := fun a hfa => by
    dsimp only [sh', bioWriteWord32]
    rw [bioReadByte_bioWriteMasked cid shPop (by simpa [shPop] using hflatAddr)
      (by simpa [shPop] using hfa)]
    by_cases hlt : (a - addr).toNat < 4
    · have hdiv : a.toNat / 4 = addr.toNat / 4 := by
        have := a.isLt; have := addr.isLt; rw [BitVec.toNat_sub] at hlt; omega
      have hsw : a &&& ~~~3#32 = addr &&& ~~~3#32 := by wnf_omega
      have hlane : (a.extractLsb' 0 2).toNat = (a - addr).toNat := by wnf_omega
      have hstrb : (15#4 : BitVec 4).getLsbD (a - addr).toNat = true := by
        match (a - addr).toNat, hlt with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      simp only [hlt, ↓reduceIte, hsw, hlane, hstrb]
    · have hsw : ¬(a &&& ~~~3#32 = addr &&& ~~~3#32) := fun heq => hlt (by wnf_omega)
      simp only [hlt, ↓reduceIte, hsw]; rfl
  have hmemEq' : bioMemAgrees cid sh' dm' := by
    intro a b hget
    have haMem : a ∈ ks.data.dmem := (hdom a).mp
      ((Std.ExtHashMap.mem_iff_isSome_getElem?).mpr
        (by rw [← Std.ExtHashMap.get?_eq_getElem?, hget]; rfl))
    have hfa := hrel.memDom a haMem
    rw [hbyte a hfa]
    by_cases hlt : (a - addr).toNat < 4
    · simp only [hlt, ↓reduceIte]
      have haEq : a = addr + BitVec.ofNat 32 (a - addr).toNat := by wnf_omega
      have hlb' := Mem.loadBytes_sep (UInt32.ofBitVec v).toBytes addr 4 R dm' hmem'
        (UInt32.toBytes_length _) (by decide)
      obtain ⟨_, h0'⟩ := mem_loadBytes4_get? hlb' hlt
      rw [← haEq, hget] at h0'
      have hbEq : b =
        (UInt32.ofBitVec v).toBytes[(a - addr).toNat]'(by rw [UInt32.toBytes_length]; exact hlt) :=
        Option.some.inj h0'
      rw [hbEq]; exact (u32_toBytes_get v hlt).symm
    · simp only [hlt, ↓reduceIte]
      have hget0 : ks.data.dmem.get? a = some b := by
        rw [← hget]; exact (storeInt4_get?_of_ne v.toInt hlt).symm
      exact hrel.memEq a b hget0
  have hcodeEq' : bioCodeMatchesImage cid sh' (c23TextBytes cid) 0#32 := by
    refine ⟨hrel.codeEq.1, by rw [hsh'F.2.2]; exact hrel.codeEq.2.1, fun off hoff => ?_⟩
    have hsz : (c23TextBytes cid).size ≤ 0x1000 := by
      simp only [c23TextBytes, wordsToByteArray_size, c23TextWords_length, c23TextWordCount]
      rcases cid with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp only; omega
    have hfa : isFlatBioAddr sh.filter (0#32 + BitVec.ofNat 32 off) := hrel.codeEq.2.1 off hoff
    rw [hbyte _ hfa]
    have hnot4 : ¬((0#32 + BitVec.ofNat 32 off) - addr).toNat < 4 := by
      intro hlt4
      have hmem4 : (0#32 + BitVec.ofNat 32 off) ∈ ks.data.dmem := by
        have haEq : 0#32 + BitVec.ofNat 32 off =
          addr + BitVec.ofNat 32 ((0#32 + BitVec.ofNat 32 off) - addr).toNat := by
          wnf_omega
        obtain ⟨_, h0'⟩ := mem_loadBytes4_get? hloadB hlt4
        rw [← haEq, Std.ExtHashMap.get?_eq_getElem?] at h0'
        exact (Std.ExtHashMap.mem_iff_isSome_getElem?).mpr (by rw [h0']; rfl)
      apply hrel.codeDisj _ hmem4
      simp only [BitVec.zero_add, BitVec.toNat_ofNat]; omega
    simp only [hnot4, ↓reduceIte]
    exact hrel.codeEq.2.2 off hoff
  have hoff' : bioOffDmemPreserved cid ks.data.dmem sh sh' := by
    refine ⟨fun a hnot hfa => ?_, fun idx hnot => ?_, fun idx _ => ?_⟩
    · rw [hbyte a hfa]
      have hnot4 : ¬(a - addr).toNat < 4 := fun hlt4 => by
        apply hnot
        have haEq : a = addr + BitVec.ofNat 32 (a - addr).toNat := by wnf_omega
        obtain ⟨_, h0'⟩ := mem_loadBytes4_get? hloadB hlt4
        rw [← haEq, Std.ExtHashMap.get?_eq_getElem?] at h0'
        exact (Std.ExtHashMap.mem_iff_isSome_getElem?).mpr (by rw [h0']; rfl)
      simp only [hnot4, ↓reduceIte]
    · dsimp only [sh', bioWriteWord32, bioWriteMasked]
      rw [show shPop.filter = sh.filter from rfl, hrouteLoc, Vec4.get_set_same]
      have hne : (addr &&& ~~~3#32).extractLsb' 2 10 ≠ idx := by
        intro heq; apply hnot 0 (by decide)
        have hEqA : (0#20 ++ idx ++ 0#2) + BitVec.ofNat 32 0 = addr := by
          rw [BitVec.add_zero, ← heq]; wnf_omega
        rw [hEqA]; exact haddrMem
      exact WordMem.readWord_writeWord_ne _ hne _
    · dsimp only [sh', bioWriteWord32, bioWriteMasked]
      rw [show shPop.filter = sh.filter from rfl, hrouteLoc]
  have hR' : BioKrakenRelScratch cid (c23TextBytes cid) 0#32
      { c with pc := BitVec.ofNat 32 (2 * h0 + sz) } sh'
      { data := { ks.data with dmem := dm' }, pc := pcAt 0#32 (2 * h0 + sz) } :=
    { notTrapped := hrel.notTrapped, noPending := hrel.noPending, pcEven := hev',
      pcEq := by simp [pcAt], regsEq := hrel.regsEq, memEq := hmemEq',
      memDom := fun a ha => by rw [hsh'F.2.2]; exact hrel.memDom a ((hdom a).mp ha),
      codeEq := hcodeEq', codeDisj := fun a ha => hrel.codeDisj a ((hdom a).mp ha),
      x26Eq := hrel.x26Eq, x27Eq := hrel.x27Eq }
  exact ⟨_, _, _, coreIoExec_single_of_forall hE, hR', rfl, rfl, hmem',
    by rw [hsh'F.1]; dsimp only [shPop]; rw [Vec4.get_set_same]; exact bioFifo_entries_pop hent,
    by rw [hsh'F.1]; dsimp only [shPop]; rw [Vec4.get_set_same]; simp [BioFifo.pop, hent],
    fun f hf => by rw [hsh'F.1]; dsimp only [shPop]; exact Vec4.get_set_of_ne _ hf.symm _,
    hsh'F.2.1, hsh'F.2.2, hdom, hoff'⟩

/-- `c.j +0` infinite-loop park at `h0` (`.Lc2_done` `0x09fc` / `.Lc3_done` `0x0a48`). -/
theorem bioPark_io {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 : Nat} (n : Nat)
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hlocal : BioLocalSramDom ks.data.dmem)
    (hpc : ks.pc = pcAt 0#32 (2 * h0))
    (hchk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h0)
      [(2, ⟨.JAL .x0 (.int64 0)⟩)] = true) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = n →
        CoreIoExec cid c sh clks c' sh' [] (List.replicate n (BitVec.ofNat 32 (2 * h0)))) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (2 * h0) ∧
      ks'.data.regs = ks.data.regs ∧ ks'.data.dmem = ks.data.dmem ∧
      sh'.fifos = sh.fifos ∧ sh'.eventBits = sh.eventBits ∧ sh'.filter = sh.filter := by
  induction n generalizing c sh ks with
  | zero =>
    exact ⟨c, sh, ks, fun clks hlen => by
      cases clks with
      | nil => exact CoreIoExec.refl cid c sh
      | cons _ _ => simp at hlen,
      hrel, hpc, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    have htgt : (0#32 + BitVec.ofNat 32 (2 * h0)) + (0 : Int64).toBitVec.setWidth 32 =
        0#32 + BitVec.ofNat 32 (2 * h0) := by change _ + 0#32 = _; exact BitVec.add_zero _
    have heven : (0#32 + BitVec.ofNat 32 (2 * h0)).toNat % 2 = 0 := by
      simp only [BitVec.zero_add, BitVec.toNat_ofNat]; omega
    obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hr1, hdm1, _, _⟩ :=
      step_pureJal hrel hlocal hpc hchk (tgtOff := 2 * h0) htgt heven
    have ⟨hf1, he1, hfl1⟩ := coreIoExec_comm_nil hE1
    rw [RegFile.set_x0] at hr1
    have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal
      (by intro a; rw [hdm1])
    obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, hf2, he2, hfl2⟩ := ih hR1 hloc1 hpc1
    have hChain := coreIoExec_chain_nilR hE1 (fun clks hlen => hE2 clks (by simpa using hlen))
    exact ⟨c2, sh2, ks2, fun clks hlen =>
        coreIoExec_castPcs (hChain clks (by simpa [List.replicate_succ] using hlen))
          (by simp [List.replicate_succ]),
      hR2, hpc2, hr2.trans hr1, hdm2.trans hdm1, hf2.trans hf1, he2.trans he1, hfl2.trans hfl1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
