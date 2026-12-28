/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.Lane3FusedExec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared 3-Core Event Barrier (`barrier_3core`) Machine-Code Execution (`Pqc.MlDsa3Bio.BarrierExec`)

Reusable `CoreIoExec` building blocks (`evWait3`, `evSet2`, `evClr2`, `nop1`, `ret1`,
`restoreQinvRet3`) and exact phase-decomposed `barrier_3core` segment proofs across ALL **9**
event-synchronized 3-BIO ML-DSA firmware binaries:
- `lane3_v5_c{0,1,2}` (3 binaries, restoring `x27 = 58728449 = qInv` before `c.jr ra`)
- `w5_dz3_{4487,65}_c{0,1,2}` (6 binaries, sharing identical 36B/28B/40B `barrier_3core` code)

Every segment touches ONLY event bits `0..5` (`ev0..ev5`), preserves every register except `x14`
(and `eventMask`), leaves all FIFOs, all IMEMs, `extMem`, `filter`, and Core `3` 100% untouched,
and executes an input-independent fixed PC trace.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

@[expose] public section

/-! ## 1. Reusable `barrier_3core` Micro-Primitives (`nop1`, `evWait3`, `evSet2`, `evClr2`) -/

private theorem regs_get_set14_ne (r : BioRegs) {reg : Reg} (hne : reg ≠ .x14) (v : BitVec 32) :
    (r.set .x14 v).get reg = r.get reg := by
  cases r
  cases reg <;> first | exact absurd rfl hne | rfl

private theorem regs_get_set14_same (r : BioRegs) (v : BitVec 32) :
    (r.set .x14 v).get .x14 = v := by
  cases r
  rfl

private theorem pc_align_add (base : BitVec 32) (off sz : Nat)
    (he : (base.toNat + off) % 2 = 0) (hs : sz % 2 = 0) :
    (((base + BitVec.ofNat 32 off) &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      base + BitVec.ofNat 32 (off + sz) := by
  have hev : ∀ x : BitVec 32, x.toNat % 2 = 0 → x &&& ~~~1#32 = x := fun x hx => by wnf_omega
  have h1 : (base + BitVec.ofNat 32 off).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hev _ h1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h2 : (base + BitVec.ofNat 32 (off + sz)).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact hev _ h2

/-- 1-step `c.nop` (`ADDI x0, x0, 0`, size 2) helper. -/
theorem coreIoExec_nop1 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {subr : ByteArray} {base : BitVec 32} {off : Nat} (k0 : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = base + BitVec.ofNat 32 off)
    (hcm : bioCodeMatchesImage cid sh subr base)
    (he0 : (base.toNat + off) % 2 = 0) (hb0 : off + 4 ≤ subr.size)
    (hsz : base.toNat + subr.size ≤ 0x1000)
    (hchk : checkSubInstr3 subr off (.ADDI .x0 .x0 (.int64 0)) 2 = true) :
    CoreIoExec cid c sh [k0] { c with pc := base + BitVec.ofNat 32 (off + 2) } sh []
      [base + BitVec.ofNat 32 off] := by
  obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm he0 hb0 hsz hchk
  have hs0 := coreIoExec_addi (cid := cid) (c := c) (sh := sh) k0 hnt hnp (hpc ▸ hd0) hwf0 hng0
    hop0 (by decide) (by decide)
  rw [hpc, hsz0] at hs0
  dsimp only at hs0
  simp only [↓reduceIte, pc_align_add base off 2 he0 (by decide)] at hs0
  exact hs0

/-- 3-step `evWait` helper (`addi/c.li x14, mask; c.mv x27, x14; c.mv x14, x30`). -/
theorem coreIoExec_evWait3 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {subr : ByteArray} {base : BitVec 32} {off s0 bit : Nat} {imm : Int64}
    (k0 k1 k2 : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = base + BitVec.ofNat 32 off)
    (hcm : bioCodeMatchesImage cid sh subr base)
    (he0 : (base.toNat + off) % 2 = 0) (hs0e : s0 % 2 = 0)
    (hb0 : off + 4 ≤ subr.size) (hb1 : off + s0 + 4 ≤ subr.size)
    (hb2 : off + s0 + 2 + 4 ≤ subr.size) (hsz : base.toNat + subr.size ≤ 0x1000)
    (hchk0 : checkSubInstr3 subr off (.ADDI .x14 .x0 (.int64 imm)) s0 = true)
    (hchk1 : checkSubInstr3 subr (off + s0) (.ADD .x27 .x0 .x14) 2 = true)
    (hchk2 : checkSubInstr3 subr (off + s0 + 2) (.ADD .x14 .x0 .x30) 2 = true)
    (hbit : bit < 24) (hmbit : (BitVec.setWidth 32 imm.toBitVec).getLsbD bit = true)
    (hev : sh.eventBits.getLsbD bit = true) :
    let m32 := BitVec.setWidth 32 imm.toBitVec
    ∃ r' : BioRegs,
      CoreIoExec cid c sh [k0, k1, k2]
        { c with pc := base + BitVec.ofNat 32 (off + s0 + 4), regs := r', eventMask := m32 }
        sh [.evWait m32 sh.aggregatedEvents]
        [base + BitVec.ofNat 32 off, base + BitVec.ofNat 32 (off + s0),
         base + BitVec.ofNat 32 (off + s0 + 2)] ∧
      (∀ r, r ≠ .x14 → r'.get r = c.regs.get r) := by
  have he1 : (base.toNat + (off + s0)) % 2 = 0 := by omega
  have he2 : (base.toNat + (off + s0 + 2)) % 2 = 0 := by omega
  obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm he0 hb0 hsz hchk0
  obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm he1 hb1 hsz hchk1
  obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcm he2 hb2 hsz hchk2
  let m32 := BitVec.setWidth 32 imm.toBitVec
  have h0add : c.regs.get .x0 + BitVec.setWidth 32 imm.toBitVec = m32 := by
    rw [show c.regs.get .x0 = 0#32 from by cases c.regs <;> rfl, BitVec.zero_add]
  have hs0 := coreIoExec_addi (cid := cid) (c := c) (sh := sh) k0 hnt hnp (hpc ▸ hd0) hwf0 hng0
    hop0 (by decide) (by decide)
  rw [hpc, hsz0] at hs0
  dsimp only at hs0
  simp only [show ¬(Reg.x14 = Reg.x0) by decide, ↓reduceIte,
    pc_align_add base off s0 he0 hs0e] at hs0
  rw [h0add] at hs0
  let r0 := c.regs.set .x14 m32
  have hs1 := coreIoExec_evMask (cid := cid)
    (c := { c with pc := base + BitVec.ofNat 32 (off + s0), regs := r0 }) (sh := sh) k1 hnt hnp
    hd1 hwf1 hng1 (.inl hop1) (by decide)
  rw [hsz1] at hs1
  dsimp only at hs1
  rw [regs_get_set14_same, pc_align_add base (off + s0) 2 he1 (by decide)] at hs1
  have hfire : (m32 &&& sh.aggregatedEvents) ≠ 0#32 :=
    evMask_and_agg_ne_zero hbit hmbit hev
  have hs2 := coreIoExec_evWait (cid := cid)
    (c := { c with pc := base + BitVec.ofNat 32 (off + s0 + 2), regs := r0, eventMask := m32 })
    (sh := sh) k2 hnt hnp hd2 hwf2 hng2 hop2 (by decide) (by decide) hfire
  rw [hsz2] at hs2
  dsimp only at hs2
  rw [pc_align_add base (off + s0 + 2) 2 he2 (by decide),
    show off + s0 + 2 + 2 = off + s0 + 4 by omega] at hs2
  have hchain := (hs0.trans hs1).trans hs2
  simp only [List.cons_append, List.nil_append] at hchain
  exact ⟨r0.set .x14 sh.aggregatedEvents, hchain,
    fun r hne => (regs_get_set14_ne _ hne _).trans (regs_get_set14_ne _ hne _)⟩

/-- 2-step `evSet` helper (`addi/c.li x14, mask; c.mv/addi x28, x14`). -/
theorem coreIoExec_evSet2 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {subr : ByteArray} {base : BitVec 32} {off s0 s1 : Nat} {imm : Int64} (useAddi : Bool)
    (k0 k1 : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = base + BitVec.ofNat 32 off)
    (hcm : bioCodeMatchesImage cid sh subr base)
    (he0 : (base.toNat + off) % 2 = 0) (hs0e : s0 % 2 = 0) (hs1e : s1 % 2 = 0)
    (hb0 : off + 4 ≤ subr.size) (hb1 : off + s0 + 4 ≤ subr.size)
    (hsz : base.toNat + subr.size ≤ 0x1000)
    (hchk0 : checkSubInstr3 subr off (.ADDI .x14 .x0 (.int64 imm)) s0 = true)
    (hchk1 : checkSubInstr3 subr (off + s0)
      (if useAddi then .ADDI .x28 .x14 (.int64 0) else .ADD .x28 .x0 .x14) s1 = true) :
    let m24 := (BitVec.setWidth 32 imm.toBitVec).extractLsb' 0 24
    let sh' := { sh with eventBits := sh.eventBits ||| m24 }
    ∃ r' : BioRegs,
      CoreIoExec cid c sh [k0, k1]
        { c with pc := base + BitVec.ofNat 32 (off + s0 + s1), regs := r' }
        sh' [.evSet m24] [base + BitVec.ofNat 32 off, base + BitVec.ofNat 32 (off + s0)] ∧
      (∀ r, r ≠ .x14 → r'.get r = c.regs.get r) := by
  have he1 : (base.toNat + (off + s0)) % 2 = 0 := by omega
  obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm he0 hb0 hsz hchk0
  obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm he1 hb1 hsz hchk1
  let m32 := BitVec.setWidth 32 imm.toBitVec
  have h0add : c.regs.get .x0 + BitVec.setWidth 32 imm.toBitVec = m32 := by
    rw [show c.regs.get .x0 = 0#32 from by cases c.regs <;> rfl, BitVec.zero_add]
  have hs0 := coreIoExec_addi (cid := cid) (c := c) (sh := sh) k0 hnt hnp (hpc ▸ hd0) hwf0 hng0
    hop0 (by decide) (by decide)
  rw [hpc, hsz0] at hs0
  dsimp only at hs0
  simp only [show ¬(Reg.x14 = Reg.x0) by decide, ↓reduceIte,
    pc_align_add base off s0 he0 hs0e] at hs0
  rw [h0add] at hs0
  let r0 := c.regs.set .x14 m32
  have hop1' : d1.instr.op = .ADD .x28 .x0 .x14 ∨ d1.instr.op = .ADDI .x28 .x14 (.int64 0) := by
    cases useAddi with
    | false => exact .inl hop1
    | true => exact .inr hop1
  have hs1 := coreIoExec_evSet (cid := cid)
    (c := { c with pc := base + BitVec.ofNat 32 (off + s0), regs := r0 }) (sh := sh) k1 hnt hnp
    hd1 hwf1 hng1 hop1' (by decide)
  rw [hsz1] at hs1
  dsimp only at hs1
  rw [regs_get_set14_same, pc_align_add base (off + s0) s1 he1 hs1e] at hs1
  have hchain := hs0.trans hs1
  simp only [List.cons_append, List.nil_append] at hchain
  exact ⟨r0, hchain, fun r hne => regs_get_set14_ne _ hne _⟩

/-- 2-step `evClr` helper (`addi/c.li x14, mask; c.mv x29, x14`). -/
theorem coreIoExec_evClr2 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {subr : ByteArray} {base : BitVec 32} {off s0 : Nat} {imm : Int64}
    (k0 k1 : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = base + BitVec.ofNat 32 off)
    (hcm : bioCodeMatchesImage cid sh subr base)
    (he0 : (base.toNat + off) % 2 = 0) (hs0e : s0 % 2 = 0)
    (hb0 : off + 4 ≤ subr.size) (hb1 : off + s0 + 4 ≤ subr.size)
    (hsz : base.toNat + subr.size ≤ 0x1000)
    (hchk0 : checkSubInstr3 subr off (.ADDI .x14 .x0 (.int64 imm)) s0 = true)
    (hchk1 : checkSubInstr3 subr (off + s0) (.ADD .x29 .x0 .x14) 2 = true) :
    let m24 := (BitVec.setWidth 32 imm.toBitVec).extractLsb' 0 24
    let sh' := { sh with eventBits := sh.eventBits &&& ~~~m24 }
    ∃ r' : BioRegs,
      CoreIoExec cid c sh [k0, k1]
        { c with pc := base + BitVec.ofNat 32 (off + s0 + 2), regs := r' }
        sh' [.evClr m24] [base + BitVec.ofNat 32 off, base + BitVec.ofNat 32 (off + s0)] ∧
      (∀ r, r ≠ .x14 → r'.get r = c.regs.get r) := by
  have he1 : (base.toNat + (off + s0)) % 2 = 0 := by omega
  obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm he0 hb0 hsz hchk0
  obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm he1 hb1 hsz hchk1
  let m32 := BitVec.setWidth 32 imm.toBitVec
  have h0add : c.regs.get .x0 + BitVec.setWidth 32 imm.toBitVec = m32 := by
    rw [show c.regs.get .x0 = 0#32 from by cases c.regs <;> rfl, BitVec.zero_add]
  have hs0 := coreIoExec_addi (cid := cid) (c := c) (sh := sh) k0 hnt hnp (hpc ▸ hd0) hwf0 hng0
    hop0 (by decide) (by decide)
  rw [hpc, hsz0] at hs0
  dsimp only at hs0
  simp only [show ¬(Reg.x14 = Reg.x0) by decide, ↓reduceIte,
    pc_align_add base off s0 he0 hs0e] at hs0
  rw [h0add] at hs0
  let r0 := c.regs.set .x14 m32
  have hs1 := coreIoExec_evClr (cid := cid)
    (c := { c with pc := base + BitVec.ofNat 32 (off + s0), regs := r0 }) (sh := sh) k1 hnt hnp
    hd1 hwf1 hng1 hop1 (by decide)
  rw [hsz1] at hs1
  dsimp only at hs1
  rw [regs_get_set14_same, pc_align_add base (off + s0) 2 he1 (by decide)] at hs1
  have hchain := hs0.trans hs1
  simp only [List.cons_append, List.nil_append] at hchain
  exact ⟨r0, hchain, fun r hne => regs_get_set14_ne _ hne _⟩

/-- 3-step `lane3_v5` barrier epilogue (`lui x27, 0x3802; c.addi x27, 1; c.jr ra`). -/
theorem coreIoExec_restoreQinvRet3 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {subr : ByteArray} {base : BitVec 32} {off : Nat} (k0 k1 k2 : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = base + BitVec.ofNat 32 off)
    (hcm : bioCodeMatchesImage cid sh subr base)
    (he0 : (base.toNat + off) % 2 = 0)
    (hb0 : off + 4 ≤ subr.size) (hb1 : off + 4 + 4 ≤ subr.size)
    (hb2 : off + 6 + 4 ≤ subr.size) (hsz : base.toNat + subr.size ≤ 0x1000)
    (hchk0 : checkSubInstr3 subr off (.LUI .x27 (.int64 0x3802)) 4 = true)
    (hchk1 : checkSubInstr3 subr (off + 4) (.ADDI .x27 .x27 (.int64 1)) 2 = true)
    (hchk2 : checkSubInstr3 subr (off + 6) (.JALR .x0 .ra (.int64 0)) 2 = true) :
    CoreIoExec cid c sh [k0, k1, k2]
      { c with pc := c.regs.get .ra &&& ~~~1#32, eventMask := 58728449#32 } sh []
      [base + BitVec.ofNat 32 off, base + BitVec.ofNat 32 (off + 4),
       base + BitVec.ofNat 32 (off + 6)] := by
  have he1 : (base.toNat + (off + 4)) % 2 = 0 := by omega
  have he2 : (base.toNat + (off + 6)) % 2 = 0 := by omega
  obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm he0 hb0 hsz hchk0
  obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm he1 hb1 hsz hchk1
  obtain ⟨d2, hd2, hop2, _, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcm he2 hb2 hsz hchk2
  have hs0 := coreIoExec_lui_scratch (cid := cid) (c := c) (sh := sh) k0 hnt hnp (hpc ▸ hd0)
    hwf0 hng0 hop0 (.inr rfl)
  rw [hpc, hsz0] at hs0
  dsimp only at hs0
  rw [pc_align_add base off 4 he0 (by decide),
    show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 0x3802) <<< 12) = 0x3802000#32
      by decide] at hs0
  have hs1 := coreIoExec_addi_scratch (cid := cid)
    (c := { c with pc := base + BitVec.ofNat 32 (off + 4), eventMask := 0x3802000#32 }) (sh := sh)
    k1 hnt hnp hd1 hwf1 hng1 hop1 (.inr rfl)
  rw [hsz1] at hs1
  dsimp only at hs1
  rw [pc_align_add base (off + 4) 2 he1 (by decide),
    show off + 4 + 2 = off + 6 by omega,
    show (0x3802000#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 1) = 58728449#32 by
      decide] at hs1
  have hs2 := coreIoExec_jalr_x0 (cid := cid)
    (c := { c with pc := base + BitVec.ofNat 32 (off + 6), eventMask := 58728449#32 }) (sh := sh)
    k2 hnt hnp hd2 hwf2 hng2 hop2 (by decide)
  dsimp only at hs2
  rw [show BitVec.setWidth 32 (Int64.toBitVec 0) = 0#32 by decide, BitVec.add_zero] at hs2
  have hchain := (hs0.trans hs1).trans hs2
  simp only [List.cons_append, List.nil_append] at hchain
  exact hchain

/-- 1-step `c.jr ra` (`JALR x0, ra, 0`, size 2) helper. -/
theorem coreIoExec_ret1 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {subr : ByteArray} {base : BitVec 32} {off : Nat} (k0 : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = base + BitVec.ofNat 32 off)
    (hcm : bioCodeMatchesImage cid sh subr base)
    (he0 : (base.toNat + off) % 2 = 0) (hb0 : off + 4 ≤ subr.size)
    (hsz : base.toNat + subr.size ≤ 0x1000)
    (hchk : checkSubInstr3 subr off (.JALR .x0 .ra (.int64 0)) 2 = true) :
    CoreIoExec cid c sh [k0] { c with pc := c.regs.get .ra &&& ~~~1#32 } sh []
      [base + BitVec.ofNat 32 off] := by
  obtain ⟨d0, hd0, hop0, _, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm he0 hb0 hsz hchk
  have hs0 := coreIoExec_jalr_x0 (cid := cid) (c := c) (sh := sh) k0 hnt hnp (hpc ▸ hd0) hwf0
    hng0 hop0 (by decide)
  dsimp only at hs0
  rw [hpc, show BitVec.setWidth 32 (Int64.toBitVec 0) = 0#32 by decide, BitVec.add_zero] at hs0
  exact hs0

/-! ## 2. Exact Phase-Decomposed `lane3_v5_c{0,1,2}` `barrier_3core` Segments -/

theorem lane3_barrier_c1_segA (core : BioCoreState) (sh : BioSharedState) (k0 k1 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x05a4#32)
    (him : ImemMatchesImage (sh.imems.get 1) lane3_v5_c1) :
    ∃ r' : BioRegs,
      CoreIoExec 1 core sh [k0, k1] { core with pc := 0x05aa#32, regs := r' }
        { sh with eventBits := sh.eventBits ||| 1#24 } [.evSet 1#24] [0x05a4#32, 0x05a8#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  have hcm := bioCodeMatchesImage_of_subImageAt
    (mldsa3Bio_codeMatchesImage (by decide : lane3_v5_c1 ∈ allMlDsa3BioImages) him)
    (lane3_subimages 1).2.2.2
  exact coreIoExec_evSet2 (off := 0) (s0 := 4) (s1 := 2) (imm := 1) false k0 k1 hnt hnp
    (hpc.trans (by decide)) hcm (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem lane3_barrier_c2_segA (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 k4 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x05a8#32)
    (him : ImemMatchesImage (sh.imems.get 2) lane3_v5_c2)
    (hev0 : sh.eventBits.getLsbD 0 = true) :
    ∃ r' : BioRegs,
      CoreIoExec 2 core sh [k0, k1, k2, k3, k4]
        { core with pc := 0x05b4#32, regs := r', eventMask := 1#32 }
        { sh with eventBits := sh.eventBits ||| 2#24 }
        [.evWait 1#32 sh.aggregatedEvents, .evSet 2#24]
        [0x05a8#32, 0x05ac#32, 0x05ae#32, 0x05b0#32, 0x05b2#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  have hcm := bioCodeMatchesImage_of_subImageAt
    (mldsa3Bio_codeMatchesImage (by decide : lane3_v5_c2 ∈ allMlDsa3BioImages) him)
    (lane3_subimages 2).2.2.2
  obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 0) (s0 := 4) (bit := 0) (imm := 1) k0 k1 k2
    hnt hnp (hpc.trans (by decide)) hcm (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hev0
  obtain ⟨r2, h2, hr2⟩ := coreIoExec_evSet2 (off := 8) (s0 := 2) (s1 := 2) (imm := 2) false k3 k4
    hnt hnp rfl hcm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (c := { core with pc := 0x05a8#32 + BitVec.ofNat 32 8, regs := r1, eventMask := 1#32 })
  have hc := h1.trans h2
  simp only [List.cons_append, List.nil_append] at hc
  exact ⟨r2, hc, fun r hne => (hr2 r hne).trans (hr1 r hne)⟩

theorem lane3_barrier_c0_segA (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 k4 k5 k6 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x05bc#32)
    (him : ImemMatchesImage (sh.imems.get 0) lane3_v5_c0)
    (hev1 : sh.eventBits.getLsbD 1 = true) :
    let sh' := { sh with eventBits := (sh.eventBits &&& ~~~35#24) ||| 4#24 }
    ∃ r' : BioRegs,
      CoreIoExec 0 core sh [k0, k1, k2, k3, k4, k5, k6]
        { core with pc := 0x05ce#32, regs := r', eventMask := 2#32 } sh'
        [.evWait 2#32 sh.aggregatedEvents, .evClr 35#24, .evSet 4#24]
        [0x05bc#32, 0x05c0#32, 0x05c2#32, 0x05c4#32, 0x05c8#32, 0x05ca#32, 0x05cc#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  have hcm := bioCodeMatchesImage_of_subImageAt
    (mldsa3Bio_codeMatchesImage (by decide : lane3_v5_c0 ∈ allMlDsa3BioImages) him)
    (lane3_subimages 0).2.2.2
  obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 0) (s0 := 4) (bit := 1) (imm := 2) k0 k1 k2
    hnt hnp (hpc.trans (by decide)) hcm (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hev1
  obtain ⟨r2, h2, hr2⟩ := coreIoExec_evClr2 (off := 8) (s0 := 4) (imm := 35) k3 k4 hnt hnp rfl hcm
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (c := { core with pc := 0x05bc#32 + BitVec.ofNat 32 8, regs := r1, eventMask := 2#32 })
  let sh1 := { sh with eventBits := sh.eventBits &&& ~~~35#24 }
  have hcm1 := bioCodeMatchesImage_of_imem_eq hcm (by decide) (sh₂ := sh1) rfl
  obtain ⟨r3, h3, hr3⟩ := coreIoExec_evSet2 (off := 14) (s0 := 2) (s1 := 2) (imm := 4) false k5 k6
    hnt hnp rfl hcm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (c := { core with pc := 0x05bc#32 + BitVec.ofNat 32 14, regs := r2, eventMask := 2#32 })
  have hc := (h1.trans h2).trans h3
  simp only [List.cons_append, List.nil_append] at hc
  exact ⟨r3, hc, fun r hne => (hr3 r hne).trans ((hr2 r hne).trans (hr1 r hne))⟩

theorem lane3_barrier_c1_segB (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 k4 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x05aa#32)
    (him : ImemMatchesImage (sh.imems.get 1) lane3_v5_c1)
    (hev2 : sh.eventBits.getLsbD 2 = true) :
    ∃ r' : BioRegs,
      CoreIoExec 1 core sh [k0, k1, k2, k3, k4]
        { core with pc := 0x05b4#32, regs := r', eventMask := 4#32 }
        { sh with eventBits := sh.eventBits ||| 8#24 }
        [.evWait 4#32 sh.aggregatedEvents, .evSet 8#24]
        [0x05aa#32, 0x05ac#32, 0x05ae#32, 0x05b0#32, 0x05b2#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  have hcm := bioCodeMatchesImage_of_subImageAt
    (mldsa3Bio_codeMatchesImage (by decide : lane3_v5_c1 ∈ allMlDsa3BioImages) him)
    (lane3_subimages 1).2.2.2
  obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 6) (s0 := 2) (bit := 2) (imm := 4) k0 k1 k2
    hnt hnp (hpc.trans (by decide)) hcm (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hev2
  obtain ⟨r2, h2, hr2⟩ := coreIoExec_evSet2 (off := 12) (s0 := 2) (s1 := 2) (imm := 8) false k3 k4
    hnt hnp rfl hcm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (c := { core with pc := 0x05a4#32 + BitVec.ofNat 32 12, regs := r1, eventMask := 4#32 })
  have hc := h1.trans h2
  simp only [List.cons_append, List.nil_append] at hc
  exact ⟨r2, hc, fun r hne => (hr2 r hne).trans (hr1 r hne)⟩

theorem lane3_barrier_c2_segB (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 k4 k5 k6 k7 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x05b4#32)
    (him : ImemMatchesImage (sh.imems.get 2) lane3_v5_c2)
    (hev2 : sh.eventBits.getLsbD 2 = true) (hev3 : sh.eventBits.getLsbD 3 = true) :
    ∃ r' : BioRegs,
      CoreIoExec 2 core sh [k0, k1, k2, k3, k4, k5, k6, k7]
        { core with pc := 0x05c4#32, regs := r', eventMask := 8#32 }
        { sh with eventBits := sh.eventBits ||| 16#24 }
        [.evWait 4#32 sh.aggregatedEvents, .evWait 8#32 sh.aggregatedEvents, .evSet 16#24]
        [0x05b4#32, 0x05b6#32, 0x05b8#32, 0x05ba#32, 0x05bc#32, 0x05be#32, 0x05c0#32, 0x05c2#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  have hcm := bioCodeMatchesImage_of_subImageAt
    (mldsa3Bio_codeMatchesImage (by decide : lane3_v5_c2 ∈ allMlDsa3BioImages) him)
    (lane3_subimages 2).2.2.2
  obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 12) (s0 := 2) (bit := 2) (imm := 4) k0 k1 k2
    hnt hnp (hpc.trans (by decide)) hcm (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hev2
  obtain ⟨r2, h2, hr2⟩ := coreIoExec_evWait3 (off := 18) (s0 := 2) (bit := 3) (imm := 8) k3 k4 k5
    hnt hnp rfl hcm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hev3
    (c := { core with pc := 0x05a8#32 + BitVec.ofNat 32 18, regs := r1, eventMask := 4#32 })
  obtain ⟨r3, h3, hr3⟩ := coreIoExec_evSet2 (off := 24) (s0 := 2) (s1 := 2) (imm := 16) false k6 k7
    hnt hnp rfl hcm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (c := { core with pc := 0x05a8#32 + BitVec.ofNat 32 24, regs := r2, eventMask := 8#32 })
  have hc := (h1.trans h2).trans h3
  simp only [List.cons_append, List.nil_append] at hc
  exact ⟨r3, hc, fun r hne => (hr3 r hne).trans ((hr2 r hne).trans (hr1 r hne))⟩

theorem lane3_barrier_c0_segB (core : BioCoreState) (sh : BioSharedState)
    (clks : List (BitVec 30)) (hclks : clks.length = 10)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x05ce#32)
    (him : ImemMatchesImage (sh.imems.get 0) lane3_v5_c0)
    (hev4 : sh.eventBits.getLsbD 4 = true) :
    let sh' := { sh with eventBits := (sh.eventBits &&& ~~~28#24) ||| 32#24 }
    ∃ r' : BioRegs,
      CoreIoExec 0 core sh clks
        { core with pc := core.regs.get .ra &&& ~~~1#32, regs := r', eventMask := 58728449#32 } sh'
        [.evWait 16#32 sh.aggregatedEvents, .evClr 28#24, .evSet 32#24]
        [0x05ce#32, 0x05d0#32, 0x05d2#32, 0x05d4#32, 0x05d6#32,
         0x05d8#32, 0x05dc#32, 0x05e0#32, 0x05e4#32, 0x05e6#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9], _ =>
    have hcm := bioCodeMatchesImage_of_subImageAt
      (mldsa3Bio_codeMatchesImage (by decide : lane3_v5_c0 ∈ allMlDsa3BioImages) him)
      (lane3_subimages 0).2.2.2
    obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 18) (s0 := 2) (bit := 4) (imm := 16) k0 k1 k2
      hnt hnp (hpc.trans (by decide)) hcm (by decide) (by decide) (by decide) (by decide)
        (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hev4
    obtain ⟨r2, h2, hr2⟩ := coreIoExec_evClr2 (off := 24) (s0 := 2) (imm := 28) k3 k4 hnt hnp rfl
      hcm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (c := { core with pc := 0x05bc#32 + BitVec.ofNat 32 24, regs := r1, eventMask := 16#32 })
    let sh1 := { sh with eventBits := sh.eventBits &&& ~~~28#24 }
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm (by decide) (sh₂ := sh1) rfl
    obtain ⟨r3, h3, hr3⟩ := coreIoExec_evSet2 (off := 28) (s0 := 4) (s1 := 4) (imm := 32) true k5 k6
      hnt hnp rfl hcm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (c := { core with pc := 0x05bc#32 + BitVec.ofNat 32 28, regs := r2, eventMask := 16#32 })
    let sh2 := { sh1 with eventBits := sh1.eventBits ||| 32#24 }
    have hcm2 := bioCodeMatchesImage_of_imem_eq hcm1 (by decide) (sh₂ := sh2) rfl
    have h4 := coreIoExec_restoreQinvRet3 (off := 36) k7 k8 k9 hnt hnp rfl hcm2 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (c := { core with pc := 0x05bc#32 + BitVec.ofNat 32 36, regs := r3, eventMask := 16#32 })
    have hra : r3.get .ra = core.regs.get .ra :=
      (hr3 .ra (by decide)).trans ((hr2 .ra (by decide)).trans (hr1 .ra (by decide)))
    rw [hra] at h4
    have hc := ((h1.trans h2).trans h3).trans h4
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨r3, hc, fun r hne => (hr3 r hne).trans ((hr2 r hne).trans (hr1 r hne))⟩

theorem lane3_barrier_c1_segC (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 k4 k5 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x05b4#32)
    (him : ImemMatchesImage (sh.imems.get 1) lane3_v5_c1)
    (hev5 : sh.eventBits.getLsbD 5 = true) :
    ∃ r' : BioRegs,
      CoreIoExec 1 core sh [k0, k1, k2, k3, k4, k5]
        { core with pc := core.regs.get .ra &&& ~~~1#32, regs := r', eventMask := 58728449#32 } sh
        [.evWait 32#32 sh.aggregatedEvents]
        [0x05b4#32, 0x05b8#32, 0x05ba#32, 0x05bc#32, 0x05c0#32, 0x05c2#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  have hcm := bioCodeMatchesImage_of_subImageAt
    (mldsa3Bio_codeMatchesImage (by decide : lane3_v5_c1 ∈ allMlDsa3BioImages) him)
    (lane3_subimages 1).2.2.2
  obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 16) (s0 := 4) (bit := 5) (imm := 32) k0 k1 k2
    hnt hnp (hpc.trans (by decide)) hcm (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hev5
  have h2 := coreIoExec_restoreQinvRet3 (off := 24) k3 k4 k5 hnt hnp rfl hcm (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (c := { core with pc := 0x05a4#32 + BitVec.ofNat 32 24, regs := r1, eventMask := 32#32 })
  rw [hr1 .ra (by decide)] at h2
  have hc := h1.trans h2
  simp only [List.cons_append, List.nil_append] at hc
  exact ⟨r1, hc, hr1⟩

theorem lane3_barrier_c2_segC (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 k4 k5 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x05c4#32)
    (him : ImemMatchesImage (sh.imems.get 2) lane3_v5_c2)
    (hev5 : sh.eventBits.getLsbD 5 = true) :
    ∃ r' : BioRegs,
      CoreIoExec 2 core sh [k0, k1, k2, k3, k4, k5]
        { core with pc := core.regs.get .ra &&& ~~~1#32, regs := r', eventMask := 58728449#32 } sh
        [.evWait 32#32 sh.aggregatedEvents]
        [0x05c4#32, 0x05c8#32, 0x05ca#32, 0x05cc#32, 0x05d0#32, 0x05d2#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  have hcm := bioCodeMatchesImage_of_subImageAt
    (mldsa3Bio_codeMatchesImage (by decide : lane3_v5_c2 ∈ allMlDsa3BioImages) him)
    (lane3_subimages 2).2.2.2
  obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 28) (s0 := 4) (bit := 5) (imm := 32) k0 k1 k2
    hnt hnp (hpc.trans (by decide)) hcm (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hev5
  have h2 := coreIoExec_restoreQinvRet3 (off := 36) k3 k4 k5 hnt hnp rfl hcm (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (c := { core with pc := 0x05a8#32 + BitVec.ofNat 32 36, regs := r1, eventMask := 32#32 })
  rw [hr1 .ra (by decide)] at h2
  have hc := h1.trans h2
  simp only [List.cons_append, List.nil_append] at hc
  exact ⟨r1, hc, hr1⟩

/-! ## 3. Exact Phase-Decomposed `w5_dz3_{4487,65}_c{0,1,2}` `barrier_3core` Segments (ALL 6) -/

/-- Exact `barrier_3core` sub-images (+ 4B shared `eval_batch` tail) identical across BOTH
`w5_dz3_4487_c{0,1,2}` and `w5_dz3_65_c{0,1,2}`! -/
def dz3BarrierSubr : Lane3 → ByteArray
  | ⟨0, _⟩ => ByteArray.mk #[
      0x09, 0x47, 0xba, 0x8d, 0x7a, 0x87, 0x01, 0x00, 0x13, 0x07, 0x30, 0x02,
      0xba, 0x8e, 0x11, 0x47, 0x3a, 0x8e, 0x41, 0x47, 0xba, 0x8d, 0x7a, 0x87,
      0x71, 0x47, 0xba, 0x8e, 0x13, 0x07, 0x00, 0x02, 0x3a, 0x8e, 0x82, 0x80,
      0x06, 0xd0, 0x01, 0x00 ]
  | ⟨1, _⟩ => ByteArray.mk #[
      0x05, 0x47, 0x3a, 0x8e, 0x11, 0x47, 0xba, 0x8d, 0x7a, 0x87, 0x21, 0x47,
      0x3a, 0x8e, 0x01, 0x00, 0x13, 0x07, 0x00, 0x02, 0xba, 0x8d, 0x7a, 0x87,
      0x82, 0x80, 0x01, 0x00, 0x06, 0xd0, 0x01, 0x00 ]
  | ⟨2, _⟩ => ByteArray.mk #[
      0x05, 0x47, 0xba, 0x8d, 0x7a, 0x87, 0x09, 0x47, 0x3a, 0x8e, 0x11, 0x47,
      0xba, 0x8d, 0x7a, 0x87, 0x21, 0x47, 0xba, 0x8d, 0x7a, 0x87, 0x41, 0x47,
      0x3a, 0x8e, 0x01, 0x00, 0x13, 0x07, 0x00, 0x02, 0xba, 0x8d, 0x7a, 0x87,
      0x82, 0x80, 0x01, 0x00, 0x06, 0xd0, 0x01, 0x00 ]

theorem dz3_barrier_subimage (v : Dz3Variant) (c : Lane3) :
    SubImageAt (bioImageTextBytes (dz3Img v c)) (dz3BarrierSubr c) 0#32
      (dz3Layout v c).barrierPc := by
  cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;>
    exact subImageAt_of_checkBio (by decide +kernel)

private theorem dz3_barrier_code {v : Dz3Variant} {c : Lane3} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get (laneCoreId c)) (dz3Img v c)) :
    bioCodeMatchesImage (laneCoreId c) sh (dz3BarrierSubr c) (dz3Layout v c).barrierPc := by
  have hmem : dz3Img v c ∈ allMlDsa3BioImages := by
    cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  exact bioCodeMatchesImage_of_subImageAt (mldsa3Bio_codeMatchesImage hmem him)
    (dz3_barrier_subimage v c)

theorem dz3_barrier_c1_segA (v : Dz3Variant) (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = (dz3Layout v 1).barrierPc)
    (him : ImemMatchesImage (sh.imems.get 1) (dz3Img v 1)) :
    let b := (dz3Layout v 1).barrierPc
    ∃ r' : BioRegs,
      CoreIoExec 1 core sh [k0, k1] { core with pc := b + 4#32, regs := r' }
        { sh with eventBits := sh.eventBits ||| 1#24 } [.evSet 1#24] [b + 0#32, b + 2#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) :=
  coreIoExec_evSet2 (off := 0) (s0 := 2) (s1 := 2) (imm := 1) false k0 k1 hnt hnp
    (hpc.trans (BitVec.add_zero _).symm) (dz3_barrier_code him) (by cases v <;> decide)
    (by decide) (by decide)
    (by decide) (by decide) (by cases v <;> decide) (by decide) (by decide)

theorem dz3_barrier_c2_segA (v : Dz3Variant) (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 k4 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = (dz3Layout v 2).barrierPc)
    (him : ImemMatchesImage (sh.imems.get 2) (dz3Img v 2))
    (hev0 : sh.eventBits.getLsbD 0 = true) :
    let b := (dz3Layout v 2).barrierPc
    ∃ r' : BioRegs,
      CoreIoExec 2 core sh [k0, k1, k2, k3, k4]
        { core with pc := b + 10#32, regs := r', eventMask := 1#32 }
        { sh with eventBits := sh.eventBits ||| 2#24 }
        [.evWait 1#32 sh.aggregatedEvents, .evSet 2#24]
        [b + 0#32, b + 2#32, b + 4#32, b + 6#32, b + 8#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  have hcm := dz3_barrier_code him
  have hsz : (dz3Layout v 2).barrierPc.toNat + (dz3BarrierSubr 2).size ≤ 0x1000 := by
    cases v <;> decide
  obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 0) (s0 := 2) (bit := 0) (imm := 1) k0 k1 k2
    hnt hnp (hpc.trans (BitVec.add_zero _).symm) hcm (by cases v <;> decide) (by decide)
      (by decide) (by decide)
    (by decide) hsz (by decide) (by decide) (by decide) (by decide) (by decide) hev0
  obtain ⟨r2, h2, hr2⟩ := coreIoExec_evSet2 (off := 6) (s0 := 2) (s1 := 2) (imm := 2) false k3 k4
    hnt hnp rfl hcm (by cases v <;> decide) (by decide) (by decide) (by decide) (by decide) hsz
    (by decide) (by decide)
    (c := { core with pc := (dz3Layout v 2).barrierPc + 6#32, regs := r1, eventMask := 1#32 })
  have hc := h1.trans h2
  simp only [List.cons_append, List.nil_append] at hc
  exact ⟨r2, hc, fun r hne => (hr2 r hne).trans (hr1 r hne)⟩

theorem dz3_barrier_c0_segA (v : Dz3Variant) (core : BioCoreState) (sh : BioSharedState)
    (clks : List (BitVec 30)) (hclks : clks.length = 8)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = (dz3Layout v 0).barrierPc)
    (him : ImemMatchesImage (sh.imems.get 0) (dz3Img v 0))
    (hev1 : sh.eventBits.getLsbD 1 = true) :
    let b := (dz3Layout v 0).barrierPc
    let sh' := { sh with eventBits := (sh.eventBits &&& ~~~35#24) ||| 4#24 }
    ∃ r' : BioRegs,
      CoreIoExec 0 core sh clks
        { core with pc := b + 18#32, regs := r', eventMask := 2#32 } sh'
        [.evWait 2#32 sh.aggregatedEvents, .evClr 35#24, .evSet 4#24]
        [b + 0#32, b + 2#32, b + 4#32, b + 6#32, b + 8#32, b + 12#32, b + 14#32, b + 16#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7], _ =>
    have hcm := dz3_barrier_code him
    have hsz : (dz3Layout v 0).barrierPc.toNat + (dz3BarrierSubr 0).size ≤ 0x1000 := by
      cases v <;> decide
    obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 0) (s0 := 2) (bit := 1) (imm := 2) k0 k1 k2
      hnt hnp (hpc.trans (BitVec.add_zero _).symm) hcm (by cases v <;> decide) (by decide)
      (by decide) (by decide)
      (by decide) hsz (by decide) (by decide) (by decide) (by decide) (by decide) hev1
    have hn := coreIoExec_nop1 (off := 6) k3 hnt hnp rfl hcm (by cases v <;> decide) (by decide)
      hsz (by decide)
      (c := { core with pc := (dz3Layout v 0).barrierPc + 6#32, regs := r1, eventMask := 2#32 })
    obtain ⟨r2, h2, hr2⟩ := coreIoExec_evClr2 (off := 8) (s0 := 4) (imm := 35) k4 k5 hnt hnp rfl
      hcm (by cases v <;> decide) (by decide) (by decide) (by decide) hsz (by decide) (by decide)
      (c := { core with pc := (dz3Layout v 0).barrierPc + 8#32, regs := r1, eventMask := 2#32 })
    let sh1 := { sh with eventBits := sh.eventBits &&& ~~~35#24 }
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm hsz (sh₂ := sh1) rfl
    obtain ⟨r3, h3, hr3⟩ := coreIoExec_evSet2 (off := 14) (s0 := 2) (s1 := 2) (imm := 4) false k6 k7
      hnt hnp rfl hcm1 (by cases v <;> decide) (by decide) (by decide) (by decide) (by decide) hsz
      (by decide) (by decide)
      (c := { core with pc := (dz3Layout v 0).barrierPc + 14#32, regs := r2, eventMask := 2#32 })
    have hc := ((h1.trans hn).trans h2).trans h3
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨r3, hc, fun r hne => (hr3 r hne).trans ((hr2 r hne).trans (hr1 r hne))⟩

theorem dz3_barrier_c1_segB (v : Dz3Variant) (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 k4 k5 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = (dz3Layout v 1).barrierPc + 4#32)
    (him : ImemMatchesImage (sh.imems.get 1) (dz3Img v 1))
    (hev2 : sh.eventBits.getLsbD 2 = true) :
    let b := (dz3Layout v 1).barrierPc
    ∃ r' : BioRegs,
      CoreIoExec 1 core sh [k0, k1, k2, k3, k4, k5]
        { core with pc := b + 16#32, regs := r', eventMask := 4#32 }
        { sh with eventBits := sh.eventBits ||| 8#24 }
        [.evWait 4#32 sh.aggregatedEvents, .evSet 8#24]
        [b + 4#32, b + 6#32, b + 8#32, b + 10#32, b + 12#32, b + 14#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  have hcm := dz3_barrier_code him
  have hsz : (dz3Layout v 1).barrierPc.toNat + (dz3BarrierSubr 1).size ≤ 0x1000 := by
    cases v <;> decide
  obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 4) (s0 := 2) (bit := 2) (imm := 4) k0 k1 k2
    hnt hnp hpc hcm (by cases v <;> decide) (by decide) (by decide) (by decide) (by decide) hsz
    (by decide) (by decide) (by decide) (by decide) (by decide) hev2
  obtain ⟨r2, h2, hr2⟩ := coreIoExec_evSet2 (off := 10) (s0 := 2) (s1 := 2) (imm := 8) false k3 k4
    hnt hnp rfl hcm (by cases v <;> decide) (by decide) (by decide) (by decide) (by decide) hsz
    (by decide) (by decide)
    (c := { core with pc := (dz3Layout v 1).barrierPc + 10#32, regs := r1, eventMask := 4#32 })
  let sh1 := { sh with eventBits := sh.eventBits ||| 8#24 }
  have hcm1 := bioCodeMatchesImage_of_imem_eq hcm hsz (sh₂ := sh1) rfl
  have hn := coreIoExec_nop1 (off := 14) k5 hnt hnp rfl hcm1 (by cases v <;> decide) (by decide)
    hsz (by decide)
    (c := { core with pc := (dz3Layout v 1).barrierPc + 14#32, regs := r2, eventMask := 4#32 })
  have hc := (h1.trans h2).trans hn
  simp only [List.cons_append, List.nil_append] at hc
  exact ⟨r2, hc, fun r hne => (hr2 r hne).trans (hr1 r hne)⟩

theorem dz3_barrier_c2_segB (v : Dz3Variant) (core : BioCoreState) (sh : BioSharedState)
    (clks : List (BitVec 30)) (hclks : clks.length = 9)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = (dz3Layout v 2).barrierPc + 10#32)
    (him : ImemMatchesImage (sh.imems.get 2) (dz3Img v 2))
    (hev2 : sh.eventBits.getLsbD 2 = true) (hev3 : sh.eventBits.getLsbD 3 = true) :
    let b := (dz3Layout v 2).barrierPc
    ∃ r' : BioRegs,
      CoreIoExec 2 core sh clks
        { core with pc := b + 28#32, regs := r', eventMask := 8#32 }
        { sh with eventBits := sh.eventBits ||| 16#24 }
        [.evWait 4#32 sh.aggregatedEvents, .evWait 8#32 sh.aggregatedEvents, .evSet 16#24]
        [b + 10#32, b + 12#32, b + 14#32, b + 16#32, b + 18#32,
         b + 20#32, b + 22#32, b + 24#32, b + 26#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8], _ =>
    have hcm := dz3_barrier_code him
    have hsz : (dz3Layout v 2).barrierPc.toNat + (dz3BarrierSubr 2).size ≤ 0x1000 := by
      cases v <;> decide
    obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 10) (s0 := 2) (bit := 2) (imm := 4) k0 k1 k2
      hnt hnp hpc hcm (by cases v <;> decide) (by decide) (by decide) (by decide) (by decide) hsz
      (by decide) (by decide) (by decide) (by decide) (by decide) hev2
    obtain ⟨r2, h2, hr2⟩ := coreIoExec_evWait3 (off := 16) (s0 := 2) (bit := 3) (imm := 8) k3 k4 k5
      hnt hnp rfl hcm (by cases v <;> decide) (by decide) (by decide) (by decide) (by decide) hsz
      (by decide) (by decide) (by decide) (by decide) (by decide) hev3
      (c := { core with pc := (dz3Layout v 2).barrierPc + 16#32, regs := r1, eventMask := 4#32 })
    obtain ⟨r3, h3, hr3⟩ := coreIoExec_evSet2 (off := 22) (s0 := 2) (s1 := 2) (imm := 16) false k6
      k7 hnt hnp rfl hcm (by cases v <;> decide) (by decide) (by decide) (by decide) (by decide)
      hsz (by decide) (by decide)
      (c := { core with pc := (dz3Layout v 2).barrierPc + 22#32, regs := r2, eventMask := 8#32 })
    let sh1 := { sh with eventBits := sh.eventBits ||| 16#24 }
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm hsz (sh₂ := sh1) rfl
    have hn := coreIoExec_nop1 (off := 26) k8 hnt hnp rfl hcm1 (by cases v <;> decide) (by decide)
      hsz (by decide)
      (c := { core with pc := (dz3Layout v 2).barrierPc + 26#32, regs := r3, eventMask := 8#32 })
    have hc := ((h1.trans h2).trans h3).trans hn
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨r3, hc, fun r hne => (hr3 r hne).trans ((hr2 r hne).trans (hr1 r hne))⟩

theorem dz3_barrier_c0_segB (v : Dz3Variant) (core : BioCoreState) (sh : BioSharedState)
    (clks : List (BitVec 30)) (hclks : clks.length = 8)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = (dz3Layout v 0).barrierPc + 18#32)
    (him : ImemMatchesImage (sh.imems.get 0) (dz3Img v 0))
    (hev4 : sh.eventBits.getLsbD 4 = true) :
    let b := (dz3Layout v 0).barrierPc
    let sh' := { sh with eventBits := (sh.eventBits &&& ~~~28#24) ||| 32#24 }
    ∃ r' : BioRegs,
      CoreIoExec 0 core sh clks
        { core with pc := core.regs.get .ra &&& ~~~1#32, regs := r', eventMask := 16#32 } sh'
        [.evWait 16#32 sh.aggregatedEvents, .evClr 28#24, .evSet 32#24]
        [b + 18#32, b + 20#32, b + 22#32, b + 24#32, b + 26#32, b + 28#32, b + 32#32, b + 34#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7], _ =>
    have hcm := dz3_barrier_code him
    have hsz : (dz3Layout v 0).barrierPc.toNat + (dz3BarrierSubr 0).size ≤ 0x1000 := by
      cases v <;> decide
    obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 18) (s0 := 2) (bit := 4) (imm := 16) k0 k1 k2
      hnt hnp hpc hcm (by cases v <;> decide) (by decide) (by decide) (by decide) (by decide) hsz
      (by decide) (by decide) (by decide) (by decide) (by decide) hev4
    obtain ⟨r2, h2, hr2⟩ := coreIoExec_evClr2 (off := 24) (s0 := 2) (imm := 28) k3 k4 hnt hnp rfl
      hcm (by cases v <;> decide) (by decide) (by decide) (by decide) hsz (by decide) (by decide)
      (c := { core with pc := (dz3Layout v 0).barrierPc + 24#32, regs := r1, eventMask := 16#32 })
    let sh1 := { sh with eventBits := sh.eventBits &&& ~~~28#24 }
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm hsz (sh₂ := sh1) rfl
    obtain ⟨r3, h3, hr3⟩ :=
      coreIoExec_evSet2 (off := 28) (s0 := 4) (s1 := 2) (imm := 32) false k5 k6
      hnt hnp rfl hcm1 (by cases v <;> decide) (by decide) (by decide) (by decide) (by decide) hsz
      (by decide) (by decide)
      (c := { core with pc := (dz3Layout v 0).barrierPc + 28#32, regs := r2, eventMask := 16#32 })
    let sh2 := { sh1 with eventBits := sh1.eventBits ||| 32#24 }
    have hcm2 := bioCodeMatchesImage_of_imem_eq hcm1 hsz (sh₂ := sh2) rfl
    have h4 := coreIoExec_ret1 (off := 34) k7 hnt hnp rfl hcm2 (by cases v <;> decide) (by decide)
      hsz (by decide)
      (c := { core with pc := (dz3Layout v 0).barrierPc + 34#32, regs := r3, eventMask := 16#32 })
    rw [(hr3 .ra (by decide)).trans ((hr2 .ra (by decide)).trans (hr1 .ra (by decide)))] at h4
    have hc := ((h1.trans h2).trans h3).trans h4
    simp only [List.cons_append, List.nil_append] at hc
    exact ⟨r3, hc, fun r hne => (hr3 r hne).trans ((hr2 r hne).trans (hr1 r hne))⟩

theorem dz3_barrier_c1_segC (v : Dz3Variant) (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = (dz3Layout v 1).barrierPc + 16#32)
    (him : ImemMatchesImage (sh.imems.get 1) (dz3Img v 1))
    (hev5 : sh.eventBits.getLsbD 5 = true) :
    let b := (dz3Layout v 1).barrierPc
    ∃ r' : BioRegs,
      CoreIoExec 1 core sh [k0, k1, k2, k3]
        { core with pc := core.regs.get .ra &&& ~~~1#32, regs := r', eventMask := 32#32 } sh
        [.evWait 32#32 sh.aggregatedEvents] [b + 16#32, b + 20#32, b + 22#32, b + 24#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  have hcm := dz3_barrier_code him
  have hsz : (dz3Layout v 1).barrierPc.toNat + (dz3BarrierSubr 1).size ≤ 0x1000 := by
    cases v <;> decide
  obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 16) (s0 := 4) (bit := 5) (imm := 32) k0 k1 k2
    hnt hnp hpc hcm (by cases v <;> decide) (by decide) (by decide) (by decide) (by decide) hsz
    (by decide) (by decide) (by decide) (by decide) (by decide) hev5
  have h2 := coreIoExec_ret1 (off := 24) k3 hnt hnp rfl hcm (by cases v <;> decide) (by decide)
    hsz (by decide)
    (c := { core with pc := (dz3Layout v 1).barrierPc + 24#32, regs := r1, eventMask := 32#32 })
  rw [hr1 .ra (by decide)] at h2
  have hc := h1.trans h2
  simp only [List.cons_append, List.nil_append] at hc
  exact ⟨r1, hc, hr1⟩

theorem dz3_barrier_c2_segC (v : Dz3Variant) (core : BioCoreState) (sh : BioSharedState)
    (k0 k1 k2 k3 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hpc : core.pc = (dz3Layout v 2).barrierPc + 28#32)
    (him : ImemMatchesImage (sh.imems.get 2) (dz3Img v 2))
    (hev5 : sh.eventBits.getLsbD 5 = true) :
    let b := (dz3Layout v 2).barrierPc
    ∃ r' : BioRegs,
      CoreIoExec 2 core sh [k0, k1, k2, k3]
        { core with pc := core.regs.get .ra &&& ~~~1#32, regs := r', eventMask := 32#32 } sh
        [.evWait 32#32 sh.aggregatedEvents] [b + 28#32, b + 32#32, b + 34#32, b + 36#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) := by
  have hcm := dz3_barrier_code him
  have hsz : (dz3Layout v 2).barrierPc.toNat + (dz3BarrierSubr 2).size ≤ 0x1000 := by
    cases v <;> decide
  obtain ⟨r1, h1, hr1⟩ := coreIoExec_evWait3 (off := 28) (s0 := 4) (bit := 5) (imm := 32) k0 k1 k2
    hnt hnp hpc hcm (by cases v <;> decide) (by decide) (by decide) (by decide) (by decide) hsz
    (by decide) (by decide) (by decide) (by decide) (by decide) hev5
  have h2 := coreIoExec_ret1 (off := 36) k3 hnt hnp rfl hcm (by cases v <;> decide) (by decide)
    hsz (by decide)
    (c := { core with pc := (dz3Layout v 2).barrierPc + 36#32, regs := r1, eventMask := 32#32 })
  rw [hr1 .ra (by decide)] at h2
  have hc := h1.trans h2
  simp only [List.cons_append, List.nil_append] at hc
  exact ⟨r1, hc, hr1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
