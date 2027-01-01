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

Reusable `CoreIoExec` building blocks and phase-decomposed `barrier_3core` segment proofs across
`lane3_v5_c{0,1,2}` and `w5_dz3_{4487,65}_c{0,1,2}`.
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
  exact hev _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem step_li14 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {subr : ByteArray} {base : BitVec 32} {off s0 : Nat} {imm : Int64} (k0 : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = base + BitVec.ofNat 32 off)
    (hcm : bioCodeMatchesImage cid sh subr base)
    (he0 : (base.toNat + off) % 2 = 0) (hs0e : s0 % 2 = 0)
    (hb0 : off + 4 ≤ subr.size) (hsz : base.toNat + subr.size ≤ 0x1000)
    (hchk0 : checkSubInstr3 subr off (.ADDI .x14 .x0 (.int64 imm)) s0 = true) :
    CoreIoExec cid c sh [k0]
      { c with pc := base + BitVec.ofNat 32 (off + s0),
               regs := c.regs.set .x14 (BitVec.setWidth 32 imm.toBitVec) } sh []
      [base + BitVec.ofNat 32 off] := by
  obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm he0 hb0 hsz hchk0
  have hs0 := coreIoExec_addi (cid := cid) (c := c) (sh := sh) k0 hnt hnp (hpc ▸ hd0) hwf0 hng0
    hop0 (by decide) (by decide)
  dsimp only at hs0
  rw [hpc, hsz0, pc_align_add base off s0 he0 hs0e,
    show c.regs.get .x0 + BitVec.setWidth 32 imm.toBitVec = BitVec.setWidth 32 imm.toBitVec from by
      rw [show c.regs.get .x0 = 0#32 from by cases c.regs <;> rfl, BitVec.zero_add]] at hs0
  simpa only [show ¬(Reg.x14 = Reg.x0) by decide, ↓reduceIte] using hs0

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
  obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm he0 hb0 hsz hchk
  have hs0 := coreIoExec_addi (cid := cid) (c := c) (sh := sh) k0 hnt hnp (hpc ▸ hd0) hwf0 hng0
    hop0 (by decide) (by decide)
  dsimp only at hs0
  rw [hpc, hsz0, pc_align_add base off 2 he0 (by decide)] at hs0
  simpa only [↓reduceIte] using hs0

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
  have hs0 := step_li14 k0 hnt hnp hpc hcm he0 hs0e hb0 hsz hchk0
  have he1 : (base.toNat + (off + s0)) % 2 = 0 := by omega
  have he2 : (base.toNat + (off + s0 + 2)) % 2 = 0 := by omega
  obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm he1 hb1 hsz hchk1
  obtain ⟨_, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcm he2 hb2 hsz hchk2
  let m32 := BitVec.setWidth 32 imm.toBitVec
  let r0 := c.regs.set .x14 m32
  have hs1 := coreIoExec_evMask (cid := cid)
    (c := { c with pc := base + BitVec.ofNat 32 (off + s0), regs := r0 }) (sh := sh) k1 hnt hnp
    hd1 hwf1 hng1 (.inl hop1) (by decide)
  dsimp only at hs1
  rw [hsz1, regs_get_set14_same,
    pc_align_add base (off + s0) 2 he1 (by decide)] at hs1
  have hs2 := coreIoExec_evWait (cid := cid)
    (c := { c with pc := base + BitVec.ofNat 32 (off + s0 + 2), regs := r0, eventMask := m32 })
    (sh := sh) k2 hnt hnp hd2 hwf2 hng2 hop2 (by decide) (by decide)
    (evMask_and_agg_ne_zero hbit hmbit hev)
  dsimp only at hs2
  rw [hsz2, pc_align_add base (off + s0 + 2) 2 he2 (by decide),
    show off + s0 + 2 + 2 = off + s0 + 4 by omega] at hs2
  exact ⟨r0.set .x14 sh.aggregatedEvents, (hs0.trans hs1).trans hs2,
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
  have hs0 := step_li14 k0 hnt hnp hpc hcm he0 hs0e hb0 hsz hchk0
  have he1 : (base.toNat + (off + s0)) % 2 = 0 := by omega
  obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm he1 hb1 hsz hchk1
  let r0 := c.regs.set .x14 (BitVec.setWidth 32 imm.toBitVec)
  have hs1 := coreIoExec_evSet (cid := cid) (rs := .x14)
    (c := { c with pc := base + BitVec.ofNat 32 (off + s0), regs := r0 }) (sh := sh) k1 hnt hnp
    hd1 hwf1 hng1 (by cases useAddi <;> simp_all) (by decide)
  dsimp only at hs1
  rw [hsz1, regs_get_set14_same, pc_align_add base (off + s0) s1 he1 hs1e] at hs1
  exact ⟨r0, hs0.trans hs1, fun r hne => regs_get_set14_ne _ hne _⟩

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
  have hs0 := step_li14 k0 hnt hnp hpc hcm he0 hs0e hb0 hsz hchk0
  have he1 : (base.toNat + (off + s0)) % 2 = 0 := by omega
  obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm he1 hb1 hsz hchk1
  let r0 := c.regs.set .x14 (BitVec.setWidth 32 imm.toBitVec)
  have hs1 := coreIoExec_evClr (cid := cid)
    (c := { c with pc := base + BitVec.ofNat 32 (off + s0), regs := r0 }) (sh := sh) k1 hnt hnp
    hd1 hwf1 hng1 hop1 (by decide)
  dsimp only at hs1
  rw [hsz1, regs_get_set14_same,
    pc_align_add base (off + s0) 2 he1 (by decide)] at hs1
  exact ⟨r0, hs0.trans hs1, fun r hne => regs_get_set14_ne _ hne _⟩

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
  obtain ⟨_, hd0, hop0, _, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm he0 hb0 hsz hchk
  have hs0 := coreIoExec_jalr_x0 (cid := cid) (c := c) (sh := sh) k0 hnt hnp (hpc ▸ hd0) hwf0
    hng0 hop0 (by decide)
  dsimp only at hs0
  rw [hpc, show BitVec.setWidth 32 (Int64.toBitVec 0) = 0#32 by decide, BitVec.add_zero] at hs0
  exact hs0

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
  obtain ⟨_, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm he0 hb0 hsz hchk0
  obtain ⟨_, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm he1 hb1 hsz hchk1
  have hs0 := coreIoExec_lui_scratch (cid := cid) (c := c) (sh := sh) k0 hnt hnp (hpc ▸ hd0)
    hwf0 hng0 hop0 (.inr rfl)
  dsimp only at hs0
  rw [hpc, hsz0, pc_align_add base off 4 he0 (by decide),
    show BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 0x3802) <<< 12) = 0x3802000#32
      by decide] at hs0
  have hs1 := coreIoExec_addi_scratch (cid := cid)
    (c := { c with pc := base + BitVec.ofNat 32 (off + 4), eventMask := 0x3802000#32 }) (sh := sh)
    k1 hnt hnp hd1 hwf1 hng1 hop1 (.inr rfl)
  dsimp only at hs1
  rw [hsz1, pc_align_add base (off + 4) 2 he1 (by decide), show off + 4 + 2 = off + 6 by omega,
    show (0x3802000#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 1) = 58728449#32 by
      decide] at hs1
  have hs2 := coreIoExec_ret1 (off := off + 6) k2 hnt hnp rfl hcm he2 hb2 hsz hchk2
    (c := { c with pc := base + BitVec.ofNat 32 (off + 6), eventMask := 58728449#32 })
  exact (hs0.trans hs1).trans hs2

/-! ## 2. Exact Phase-Decomposed `lane3_v5_c{0,1,2}` `barrier_3core` Segments -/

private theorem lane3_barrier_code (c : Lane3) {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get (laneCoreId c)) (lane3Img c)) :
    bioCodeMatchesImage (laneCoreId c) sh (lane3BarrierSubr c) (lane3Layout c).barrierPc :=
  bioCodeMatchesImage_of_subImageAt
    (mldsa3Bio_codeMatchesImage
      (by rcases lane3_three_cases c with rfl | rfl | rfl <;> decide) him)
    (lane3_subimages c).2.2.2

local macro "evW3 " c:term:max off:term:max s0:term:max bit:term:max imm:term:max
    k0:term:max k1:term:max k2:term:max hpc:term:max hcm:term:max he:term:max hsz:term:max
    hev:term:max : term =>
  `(coreIoExec_evWait3 (c := $c) (off := $off) (s0 := $s0) (bit := $bit) (imm := $imm) $k0 $k1 $k2
    (by assumption) (by assumption) $hpc $hcm $he (by decide) (by decide) (by decide) (by decide)
    $hsz (by decide) (by decide) (by decide) (by decide) (by decide) $hev)

local macro "evS2 " c:term:max off:term:max s0:term:max s1:term:max imm:term:max ua:term:max
    k0:term:max k1:term:max hpc:term:max hcm:term:max he:term:max hsz:term:max : term =>
  `(coreIoExec_evSet2 (c := $c) (off := $off) (s0 := $s0) (s1 := $s1) (imm := $imm) $ua $k0 $k1
    (by assumption) (by assumption) $hpc $hcm $he (by decide) (by decide) (by decide) (by decide)
    $hsz (by decide) (by decide))

local macro "evC2 " c:term:max off:term:max s0:term:max imm:term:max
    k0:term:max k1:term:max hpc:term:max hcm:term:max he:term:max hsz:term:max : term =>
  `(coreIoExec_evClr2 (c := $c) (off := $off) (s0 := $s0) (imm := $imm) $k0 $k1
    (by assumption) (by assumption) $hpc $hcm $he (by decide) (by decide) (by decide) $hsz
    (by decide) (by decide))

local macro "rq3 " c:term:max off:term:max k0:term:max k1:term:max k2:term:max hcm:term:max : term
  =>
  `(coreIoExec_restoreQinvRet3 (c := $c) (off := $off) $k0 $k1 $k2 (by assumption) (by assumption)
    rfl $hcm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide))

theorem lane3_barrier_c1_segA (core : BioCoreState) (sh : BioSharedState) (k0 k1 : BitVec 30)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none) (hpc : core.pc = 0x05a4#32)
    (him : ImemMatchesImage (sh.imems.get 1) lane3_v5_c1) :
    ∃ r' : BioRegs,
      CoreIoExec 1 core sh [k0, k1] { core with pc := 0x05aa#32, regs := r' }
        { sh with eventBits := sh.eventBits ||| 1#24 } [.evSet 1#24] [0x05a4#32, 0x05a8#32] ∧
      (∀ r, r ≠ .x14 → r'.get r = core.regs.get r) :=
  evS2 core 0 4 2 1 false k0 k1 (hpc.trans (by decide)) (lane3_barrier_code 1 him) (by decide)
    (by decide)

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
  have hcm := lane3_barrier_code 2 him
  obtain ⟨r1, h1, hr1⟩ := evW3 core 0 4 0 1 k0 k1 k2 (hpc.trans (by decide)) hcm (by decide)
    (by decide) hev0
  obtain ⟨r2, h2, hr2⟩ :=
    evS2 { core with pc := 0x05a8#32 + BitVec.ofNat 32 8, regs := r1, eventMask :=
      1#32 } 8 2 2 2 false k3 k4 rfl hcm (by decide) (by decide)
  exact ⟨r2, h1.trans h2, fun r hne => (hr2 r hne).trans (hr1 r hne)⟩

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
  have hcm := lane3_barrier_code 0 him
  obtain ⟨r1, h1, hr1⟩ := evW3 core 0 4 1 2 k0 k1 k2 (hpc.trans (by decide)) hcm (by decide)
    (by decide) hev1
  obtain ⟨r2, h2, hr2⟩ :=
    evC2 { core with pc := 0x05bc#32 + BitVec.ofNat 32 8, regs := r1, eventMask :=
      2#32 } 8 4 35 k3 k4 rfl hcm (by decide) (by decide)
  have hcm1 := bioCodeMatchesImage_of_imem_eq hcm (by decide)
    (sh₂ := { sh with eventBits := sh.eventBits &&& ~~~35#24 }) rfl
  obtain ⟨r3, h3, hr3⟩ :=
    evS2 { core with pc := 0x05bc#32 + BitVec.ofNat 32 14, regs := r2, eventMask :=
      2#32 } 14 2 2 4 false k5 k6 rfl hcm1 (by decide) (by decide)
  exact ⟨r3, (h1.trans h2).trans h3, fun r hne => (hr3 r hne).trans ((hr2 r hne).trans (hr1 r hne))⟩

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
  have hcm := lane3_barrier_code 1 him
  obtain ⟨r1, h1, hr1⟩ := evW3 core 6 2 2 4 k0 k1 k2 (hpc.trans (by decide)) hcm (by decide)
    (by decide) hev2
  obtain ⟨r2, h2, hr2⟩ :=
    evS2 { core with pc := 0x05a4#32 + BitVec.ofNat 32 12, regs := r1, eventMask :=
      4#32 } 12 2 2 8 false k3 k4 rfl hcm (by decide) (by decide)
  exact ⟨r2, h1.trans h2, fun r hne => (hr2 r hne).trans (hr1 r hne)⟩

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
  have hcm := lane3_barrier_code 2 him
  obtain ⟨r1, h1, hr1⟩ := evW3 core 12 2 2 4 k0 k1 k2 (hpc.trans (by decide)) hcm (by decide)
    (by decide) hev2
  obtain ⟨r2, h2, hr2⟩ :=
    evW3 { core with pc := 0x05a8#32 + BitVec.ofNat 32 18, regs := r1, eventMask :=
      4#32 } 18 2 3 8 k3 k4 k5 rfl hcm (by decide) (by decide) hev3
  obtain ⟨r3, h3, hr3⟩ :=
    evS2 { core with pc := 0x05a8#32 + BitVec.ofNat 32 24, regs := r2, eventMask :=
      8#32 } 24 2 2 16 false k6 k7 rfl hcm (by decide) (by decide)
  exact ⟨r3, (h1.trans h2).trans h3, fun r hne => (hr3 r hne).trans ((hr2 r hne).trans (hr1 r hne))⟩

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
    have hcm := lane3_barrier_code 0 him
    obtain ⟨r1, h1, hr1⟩ := evW3 core 18 2 4 16 k0 k1 k2 (hpc.trans (by decide)) hcm (by decide)
      (by decide) hev4
    obtain ⟨r2, h2, hr2⟩ :=
      evC2 { core with pc := 0x05bc#32 + BitVec.ofNat 32 24, regs := r1, eventMask :=
        16#32 } 24 2 28 k3 k4 rfl hcm (by decide) (by decide)
    let sh1 := { sh with eventBits := sh.eventBits &&& ~~~28#24 }
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm (by decide) (sh₂ := sh1) rfl
    obtain ⟨r3, h3, hr3⟩ :=
      evS2 { core with pc := 0x05bc#32 + BitVec.ofNat 32 28, regs := r2, eventMask :=
        16#32 } 28 4 4 32 true k5 k6 rfl hcm1 (by decide) (by decide)
    have hcm2 := bioCodeMatchesImage_of_imem_eq hcm1 (by decide)
      (sh₂ := { sh1 with eventBits := sh1.eventBits ||| 32#24 }) rfl
    have h4 :=
      rq3 { core with pc := 0x05bc#32 + BitVec.ofNat 32 36, regs := r3, eventMask :=
        16#32 } 36 k7 k8 k9 hcm2
    rw [(hr3 .ra (by decide)).trans ((hr2 .ra (by decide)).trans (hr1 .ra (by decide)))] at h4
    exact ⟨r3, ((h1.trans h2).trans h3).trans h4,
      fun r hne => (hr3 r hne).trans ((hr2 r hne).trans (hr1 r hne))⟩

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
  have hcm := lane3_barrier_code 1 him
  obtain ⟨r1, h1, hr1⟩ := evW3 core 16 4 5 32 k0 k1 k2 (hpc.trans (by decide)) hcm (by decide)
    (by decide) hev5
  have h2 := rq3 { core with pc := 0x05a4#32 + BitVec.ofNat 32 24, regs := r1, eventMask := 32#32 }
    24 k3 k4 k5 hcm
  rw [hr1 .ra (by decide)] at h2
  exact ⟨r1, h1.trans h2, hr1⟩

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
  have hcm := lane3_barrier_code 2 him
  obtain ⟨r1, h1, hr1⟩ := evW3 core 28 4 5 32 k0 k1 k2 (hpc.trans (by decide)) hcm (by decide)
    (by decide) hev5
  have h2 := rq3 { core with pc := 0x05a8#32 + BitVec.ofNat 32 36, regs := r1, eventMask := 32#32 }
    36 k3 k4 k5 hcm
  rw [hr1 .ra (by decide)] at h2
  exact ⟨r1, h1.trans h2, hr1⟩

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
    bioCodeMatchesImage (laneCoreId c) sh (dz3BarrierSubr c) (dz3Layout v c).barrierPc :=
  bioCodeMatchesImage_of_subImageAt
    (mldsa3Bio_codeMatchesImage
      (by cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide) him)
    (dz3_barrier_subimage v c)

private theorem dz3_bsz (v : Dz3Variant) (c : Lane3) :
    (dz3Layout v c).barrierPc.toNat + (dz3BarrierSubr c).size ≤ 0x1000 := by
  cases v <;> rcases lane3_three_cases c with rfl | rfl | rfl <;> decide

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
  evS2 core 0 2 2 1 false k0 k1 (hpc.trans (BitVec.add_zero _).symm) (dz3_barrier_code him)
    (by cases v <;> decide) (dz3_bsz v 1)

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
  obtain ⟨r1, h1, hr1⟩ := evW3 core 0 2 0 1 k0 k1 k2 (hpc.trans (BitVec.add_zero _).symm) hcm
    (by cases v <;> decide) (dz3_bsz v 2) hev0
  obtain ⟨r2, h2, hr2⟩ :=
    evS2 { core with pc := (dz3Layout v 2).barrierPc + 6#32, regs := r1, eventMask :=
      1#32 } 6 2 2 2 false k3 k4 rfl hcm (by cases v <;> decide) (dz3_bsz v 2)
  exact ⟨r2, h1.trans h2, fun r hne => (hr2 r hne).trans (hr1 r hne)⟩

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
    obtain ⟨r1, h1, hr1⟩ := evW3 core 0 2 1 2 k0 k1 k2 (hpc.trans (BitVec.add_zero _).symm) hcm
      (by cases v <;> decide) (dz3_bsz v 0) hev1
    have hn := coreIoExec_nop1 (off := 6) k3 hnt hnp rfl hcm (by cases v <;> decide) (by decide)
      (dz3_bsz v 0) (by decide)
      (c := { core with pc := (dz3Layout v 0).barrierPc + 6#32, regs := r1, eventMask := 2#32 })
    obtain ⟨r2, h2, hr2⟩ :=
      evC2 { core with pc := (dz3Layout v 0).barrierPc + 8#32, regs := r1, eventMask :=
        2#32 } 8 4 35 k4 k5 rfl hcm (by cases v <;> decide) (dz3_bsz v 0)
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm (dz3_bsz v 0)
      (sh₂ := { sh with eventBits := sh.eventBits &&& ~~~35#24 }) rfl
    obtain ⟨r3, h3, hr3⟩ :=
      evS2 { core with pc := (dz3Layout v 0).barrierPc + 14#32, regs := r2, eventMask :=
        2#32 } 14 2 2 4 false k6 k7 rfl hcm1 (by cases v <;> decide) (dz3_bsz v 0)
    exact ⟨r3, ((h1.trans hn).trans h2).trans h3,
      fun r hne => (hr3 r hne).trans ((hr2 r hne).trans (hr1 r hne))⟩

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
  obtain ⟨r1, h1, hr1⟩ := evW3 core 4 2 2 4 k0 k1 k2 hpc hcm (by cases v <;> decide) (dz3_bsz v 1)
    hev2
  obtain ⟨r2, h2, hr2⟩ :=
    evS2 { core with pc := (dz3Layout v 1).barrierPc + 10#32, regs := r1, eventMask :=
      4#32 } 10 2 2 8 false k3 k4 rfl hcm (by cases v <;> decide) (dz3_bsz v 1)
  have hcm1 := bioCodeMatchesImage_of_imem_eq hcm (dz3_bsz v 1)
    (sh₂ := { sh with eventBits := sh.eventBits ||| 8#24 }) rfl
  have hn := coreIoExec_nop1 (off := 14) k5 hnt hnp rfl hcm1 (by cases v <;> decide) (by decide)
    (dz3_bsz v 1) (by decide)
    (c := { core with pc := (dz3Layout v 1).barrierPc + 14#32, regs := r2, eventMask := 4#32 })
  exact ⟨r2, (h1.trans h2).trans hn, fun r hne => (hr2 r hne).trans (hr1 r hne)⟩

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
    obtain ⟨r1, h1, hr1⟩ := evW3 core 10 2 2 4 k0 k1 k2 hpc hcm (by cases v <;> decide)
      (dz3_bsz v 2) hev2
    obtain ⟨r2, h2, hr2⟩ :=
      evW3 { core with pc := (dz3Layout v 2).barrierPc + 16#32, regs := r1, eventMask :=
        4#32 } 16 2 3 8 k3 k4 k5 rfl hcm (by cases v <;> decide) (dz3_bsz v 2) hev3
    obtain ⟨r3, h3, hr3⟩ :=
      evS2 { core with pc := (dz3Layout v 2).barrierPc + 22#32, regs := r2, eventMask :=
        8#32 } 22 2 2 16 false k6 k7 rfl hcm (by cases v <;> decide) (dz3_bsz v 2)
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm (dz3_bsz v 2)
      (sh₂ := { sh with eventBits := sh.eventBits ||| 16#24 }) rfl
    have hn := coreIoExec_nop1 (off := 26) k8 hnt hnp rfl hcm1 (by cases v <;> decide) (by decide)
      (dz3_bsz v 2) (by decide)
      (c := { core with pc := (dz3Layout v 2).barrierPc + 26#32, regs := r3, eventMask := 8#32 })
    exact ⟨r3, ((h1.trans h2).trans h3).trans hn,
      fun r hne => (hr3 r hne).trans ((hr2 r hne).trans (hr1 r hne))⟩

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
    obtain ⟨r1, h1, hr1⟩ := evW3 core 18 2 4 16 k0 k1 k2 hpc hcm (by cases v <;> decide)
      (dz3_bsz v 0) hev4
    obtain ⟨r2, h2, hr2⟩ :=
      evC2 { core with pc := (dz3Layout v 0).barrierPc + 24#32, regs := r1, eventMask :=
        16#32 } 24 2 28 k3 k4 rfl hcm (by cases v <;> decide) (dz3_bsz v 0)
    let sh1 := { sh with eventBits := sh.eventBits &&& ~~~28#24 }
    have hcm1 := bioCodeMatchesImage_of_imem_eq hcm (dz3_bsz v 0) (sh₂ := sh1) rfl
    obtain ⟨r3, h3, hr3⟩ :=
      evS2 { core with pc := (dz3Layout v 0).barrierPc + 28#32, regs := r2, eventMask :=
        16#32 } 28 4 2 32 false k5 k6 rfl hcm1 (by cases v <;> decide) (dz3_bsz v 0)
    have hcm2 := bioCodeMatchesImage_of_imem_eq hcm1 (dz3_bsz v 0)
      (sh₂ := { sh1 with eventBits := sh1.eventBits ||| 32#24 }) rfl
    have h4 := coreIoExec_ret1 (off := 34) k7 hnt hnp rfl hcm2 (by cases v <;> decide) (by decide)
      (dz3_bsz v 0) (by decide)
      (c := { core with pc := (dz3Layout v 0).barrierPc + 34#32, regs := r3, eventMask := 16#32 })
    rw [(hr3 .ra (by decide)).trans ((hr2 .ra (by decide)).trans (hr1 .ra (by decide)))] at h4
    exact ⟨r3, ((h1.trans h2).trans h3).trans h4,
      fun r hne => (hr3 r hne).trans ((hr2 r hne).trans (hr1 r hne))⟩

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
  obtain ⟨r1, h1, hr1⟩ := evW3 core 16 4 5 32 k0 k1 k2 hpc hcm (by cases v <;> decide)
    (dz3_bsz v 1) hev5
  have h2 := coreIoExec_ret1 (off := 24) k3 hnt hnp rfl hcm (by cases v <;> decide) (by decide)
    (dz3_bsz v 1) (by decide)
    (c := { core with pc := (dz3Layout v 1).barrierPc + 24#32, regs := r1, eventMask := 32#32 })
  rw [hr1 .ra (by decide)] at h2
  exact ⟨r1, h1.trans h2, hr1⟩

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
  obtain ⟨r1, h1, hr1⟩ := evW3 core 28 4 5 32 k0 k1 k2 hpc hcm (by cases v <;> decide)
    (dz3_bsz v 2) hev5
  have h2 := coreIoExec_ret1 (off := 36) k3 hnt hnp rfl hcm (by cases v <;> decide) (by decide)
    (dz3_bsz v 2) (by decide)
    (c := { core with pc := (dz3Layout v 2).barrierPc + 36#32, regs := r1, eventMask := 32#32 })
  rw [hr1 .ra (by decide)] at h2
  exact ⟨r1, h1.trans h2, hr1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
