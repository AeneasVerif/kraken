/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrMontRedMath

/-!
# 1-Core P-256 ECDH: `.Lmont_red8_fifo_lazy` Low Phase (`0x518..0x59c`)

Pops `T.lo.l0..l7` from `FIFO0`, computing `(s0, s1, gp, tp, x26, x27, a1, a2) =
(l0, l1, l2, m3, m4, m5, m6, m7)`, `t0 = c8in`, `a5 = n1`, preserving `sp, t2, dmem, FIFO1..3`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

theorem montRedLo_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {T : Fe16}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x518)
    (hf0 : (sh₀.fifos.get 0).entries =
      [T.lo.l0, T.lo.l1, T.lo.l2, T.lo.l3, T.lo.l4, T.lo.l5, T.lo.l6, T.lo.l7]) :
    let (pcs, obs) := montRedLoPcsObs
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x59c ∧ ks₁.data.dmem = ks₀.data.dmem ∧
      ks₁.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks₁.data.regs.get .t2 = ks₀.data.regs.get .t2 ∧
      ks₁.data.regs.get .s0 = T.lo.l0 ∧ ks₁.data.regs.get .s1 = T.lo.l1 ∧
      ks₁.data.regs.get .gp = T.lo.l2 ∧
      (sh₁.fifos.get 0).entries = [] ∧
      sh₁.fifos.get 1 = sh₀.fifos.get 1 ∧ sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ m3 m4 m5 m6 m7 c4 c5 c6 c7 c8in n1 : BitVec 32,
        ks₁.data.regs.get .tp = m3 ∧ ks₁.data.regs.get .x26 = m4 ∧
        ks₁.data.regs.get .x27 = m5 ∧ ks₁.data.regs.get .a1 = m6 ∧
        ks₁.data.regs.get .a2 = m7 ∧ ks₁.data.regs.get .t0 = c8in ∧
        ks₁.data.regs.get .a5 = n1 ∧
        m3.toNat + 2 ^ 32 * c4.toNat = T.lo.l3.toNat + T.lo.l0.toNat ∧
        m4.toNat + 2 ^ 32 * c5.toNat = T.lo.l4.toNat + T.lo.l1.toNat + c4.toNat ∧
        m5.toNat + 2 ^ 32 * c6.toNat = T.lo.l5.toNat + T.lo.l2.toNat + c5.toNat ∧
        m6.toNat + 2 ^ 32 * c7.toNat = T.lo.l6.toNat + m3.toNat + T.lo.l0.toNat + c6.toNat ∧
        m7.toNat + T.lo.l0.toNat + 2 ^ 32 * c8in.toNat =
          T.lo.l7.toNat + 2 ^ 32 + m4.toNat + T.lo.l1.toNat + c7.toNat ∧
        n1.toNat + T.lo.l1.toNat + 1 = 2 ^ 32 := by
  have hP0 := ecdhRun_addFifo_at (pc := 0x518#32) (rd := .s0) (rs1 := .x0) (fid := 0) (sz := 2)
    hrel₀ hdom₀ him₀ (EcdhRun.pc_eq_of_rel hrel₀ hpc) (by decide) (by decide)
    (by decide +kernel) (Or.inl rfl) (by decide) (by decide) (by decide) hf0 (by decide)
  dsimp only [montRedLoPcsObs]
  refine hP0.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨hks1, hsh1⟩ => ?_
  have hP1 := ecdhRun_addFifo_at (pc := 0x51a#32) (rd := .s1) (rs1 := .x0) (fid := 0) (sz := 2)
    hrel1 hdom1 him1 (EcdhRun.pc_eq_of_rel hrel1 (by rw [hks1]; dsimp only [pcAt]; decide))
    (by decide) (by decide) (by decide +kernel) (Or.inl rfl) (by decide) (by decide) (by decide)
    (by rw [hsh1, Vec4.get_set_same]) (by decide)
  refine hP1.trans fun c2 sh2 ks2 hrel2 hdom2 him2 ⟨hks2, hsh2⟩ => ?_
  have hP2 := ecdhRun_addFifo_at (pc := 0x51c#32) (rd := .gp) (rs1 := .x0) (fid := 0) (sz := 2)
    hrel2 hdom2 him2 (EcdhRun.pc_eq_of_rel hrel2 (by rw [hks2]; dsimp only [pcAt]; decide))
    (by decide) (by decide) (by decide +kernel) (Or.inl rfl) (by decide) (by decide) (by decide)
    (by rw [hsh2, Vec4.get_set_same]) (by decide)
  refine hP2.trans fun c3 sh3 ks3 hrel3 hdom3 him3 ⟨hks3, hsh3⟩ => ?_
  have hA0 := ecdhRun_aluBlock_at (off := 0x51e) (byteLen := 2) [(2, .ADDI .x0 .x0 (.int64 0))]
    hrel3 hdom3 him3 (by rw [hks3]; dsimp only [pcAt]; decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)
  refine hA0.trans fun c4 sh4 ks4 hrel4 hdom4 him4 ⟨hpc4, hdm4, hrf4, hfif4⟩ => ?_
  have hP3 := ecdhRun_addFifo_at (pc := 0x520#32) (rd := .tp) (rs1 := .s0) (fid := 0) (sz := 4)
    hrel4 hdom4 him4 (EcdhRun.pc_eq_of_rel hrel4 hpc4) (by decide) (by decide)
    (by decide +kernel) (Or.inr rfl) (by decide) (by decide) (by decide)
    (by rw [hfif4, hsh3, Vec4.get_set_same]) (by decide)
  refine hP3.trans fun c5 sh5 ks5 hrel5 hdom5 him5 ⟨hks5, hsh5⟩ => ?_
  have hA1 := ecdhRun_aluBlock_at (off := 0x524) (byteLen := 4) [(4, .SLTU .t0 .tp .s0)]
    hrel5 hdom5 him5 (by rw [hks5]; dsimp only [pcAt]; decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)
  refine hA1.trans fun c6 sh6 ks6 hrel6 hdom6 him6 ⟨hpc6, hdm6, hrf6, hfif6⟩ => ?_
  have hr6 : ks6.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks6.data.regs.get .t2 = ks₀.data.regs.get .t2 ∧
      ks6.data.regs.get .s0 = T.lo.l0 ∧ ks6.data.regs.get .s1 = T.lo.l1 ∧
      ks6.data.regs.get .gp = T.lo.l2 ∧ ks6.data.regs.get .tp = T.lo.l0 + T.lo.l3 ∧
      ks6.data.regs.get .t0 = cond ((T.lo.l0 + T.lo.l3).ult T.lo.l0) 1#32 0#32 := by
    rw [hrf6, hks5, hrf4, hks3, hks2, hks1]
    dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.set_x0]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, RegFile.get_x0, BitVec.zero_add, and_self]
  have hL3 : (ks6.data.regs.get .tp).toNat + 2 ^ 32 * (ks6.data.regs.get .t0).toNat =
      T.lo.l3.toNat + T.lo.l0.toNat := by
    rw [hr6.2.2.2.2.2.1, hr6.2.2.2.2.2.2]
    have := bv32_add_sltu_left T.lo.l0 T.lo.l3
    omega
  have hP4 := ecdhRun_addFifo_at (pc := 0x528#32) (rd := .x26) (rs1 := .s1) (fid := 0) (sz := 4)
    hrel6 hdom6 him6 (EcdhRun.pc_eq_of_rel hrel6 hpc6) (by decide) (by decide)
    (by decide +kernel) (Or.inr rfl) (by decide) (by decide) (by decide)
    (by rw [hfif6, hsh5, Vec4.get_set_same]) (by decide)
  refine hP4.trans fun c7 sh7 ks7 hrel7 hdom7 him7 ⟨hks7, hsh7⟩ => ?_
  have hA2 := ecdhRun_aluBlock_at (off := 0x52c) (byteLen := 16)
    [(4, .SLTU .a4 .x26 .s1), (4, .ADD .x26 .x26 .t0),
     (4, .SLTU .t0 .x26 .t0), (4, .ADD .t0 .t0 .a4)]
    hrel7 hdom7 him7 (by rw [hks7]; dsimp only [pcAt]; decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)
  refine hA2.trans fun c8 sh8 ks8 hrel8 hdom8 him8 ⟨hpc8, hdm8, hrf8, hfif8⟩ => ?_
  have hm4 := montLo_m4_eval ks7.data.regs .x26 .s1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) T.lo.l4 (by
      rw [hks7]; dsimp only
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide)])
  dsimp only at hm4
  rw [← hrf8] at hm4
  have hpres8 : ∀ r, r ≠ .x26 → r ≠ .a4 → r ≠ .t0 → ks8.data.regs.get r = ks6.data.regs.get r :=
    fun r h1 h2 h3 => by
      rw [hm4.2 r h1 h2 h3, hks7]; dsimp only; rw [RegFile.get_set_of_ne _ h1.symm]
  have hL4 : (ks8.data.regs.get .x26).toNat + 2 ^ 32 * (ks8.data.regs.get .t0).toNat =
      T.lo.l4.toNat + T.lo.l1.toNat + (ks6.data.regs.get .t0).toNat := by
    have h := hm4.1
    rw [hks7] at h; dsimp only at h
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr6.2.2.2.1] at h
    exact h
  have hP5 := ecdhRun_addFifo_at (pc := 0x53c#32) (rd := .x27) (rs1 := .gp) (fid := 0) (sz := 4)
    hrel8 hdom8 him8 (EcdhRun.pc_eq_of_rel hrel8 hpc8) (by decide) (by decide)
    (by decide +kernel) (Or.inr rfl) (by decide) (by decide) (by decide)
    (by rw [hfif8, hsh7, Vec4.get_set_same]) (by decide)
  refine hP5.trans fun c9 sh9 ks9 hrel9 hdom9 him9 ⟨hks9, hsh9⟩ => ?_
  have hA3 := ecdhRun_aluBlock_at (off := 0x540) (byteLen := 16)
    [(4, .SLTU .a4 .x27 .gp), (4, .ADD .x27 .x27 .t0),
     (4, .SLTU .t0 .x27 .t0), (4, .ADD .t0 .t0 .a4)]
    hrel9 hdom9 him9 (by rw [hks9]; dsimp only [pcAt]; decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)
  refine hA3.trans fun c10 sh10 ks10 hrel10 hdom10 him10 ⟨hpc10, hdm10, hrf10, hfif10⟩ => ?_
  have hm5 := montLo_m4_eval ks9.data.regs .x27 .gp (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) T.lo.l5 (by
      rw [hks9]; dsimp only
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide)])
  dsimp only at hm5
  rw [← hrf10] at hm5
  have hpres10 : ∀ r, r ≠ .x27 → r ≠ .a4 → r ≠ .t0 → ks10.data.regs.get r = ks8.data.regs.get r :=
    fun r h1 h2 h3 => by
      rw [hm5.2 r h1 h2 h3, hks9]; dsimp only; rw [RegFile.get_set_of_ne _ h1.symm]
  have hL5 : (ks10.data.regs.get .x27).toNat + 2 ^ 32 * (ks10.data.regs.get .t0).toNat =
      T.lo.l5.toNat + T.lo.l2.toNat + (ks8.data.regs.get .t0).toNat := by
    have h := hm5.1
    rw [hks9] at h; dsimp only at h
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hpres8 .gp (by decide) (by decide) (by decide), hr6.2.2.2.2.1] at h
    exact h
  have hP6 := ecdhRun_addFifo_at (pc := 0x550#32) (rd := .a1) (rs1 := .tp) (fid := 0) (sz := 4)
    hrel10 hdom10 him10 (EcdhRun.pc_eq_of_rel hrel10 hpc10) (by decide) (by decide)
    (by decide +kernel) (Or.inr rfl) (by decide) (by decide) (by decide)
    (by rw [hfif10, hsh9, Vec4.get_set_same]) (by decide)
  refine hP6.trans fun c11 sh11 ks11 hrel11 hdom11 him11 ⟨hks11, hsh11⟩ => ?_
  have hA4 := ecdhRun_aluBlock_at (off := 0x554) (byteLen := 24)
    [(4, .SLTU .a4 .a1 .tp), (4, .ADD .a1 .a1 .s0), (4, .SLTU .a5 .a1 .s0),
     (2, .ADD .a4 .a4 .a5), (2, .ADD .a1 .a1 .t0), (4, .SLTU .t0 .a1 .t0),
     (4, .ADD .t0 .t0 .a4)]
    hrel11 hdom11 him11 (by rw [hks11]; dsimp only [pcAt]; decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)
  refine hA4.trans fun c12 sh12 ks12 hrel12 hdom12 him12 ⟨hpc12, hdm12, hrf12, hfif12⟩ => ?_
  have hm6 := montLo_m6_eval ks11.data.regs T.lo.l6 (by
    rw [hks11]; dsimp only
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide)])
  dsimp only at hm6
  rw [← hrf12] at hm6
  have hpres12 : ∀ r, r ≠ .a1 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 →
      ks12.data.regs.get r = ks10.data.regs.get r := fun r h1 h2 h3 h4 => by
    rw [hm6.2 r h1 h2 h3 h4, hks11]; dsimp only; rw [RegFile.get_set_of_ne _ h1.symm]
  have hL6 : (ks12.data.regs.get .a1).toNat + 2 ^ 32 * (ks12.data.regs.get .t0).toNat =
      T.lo.l6.toNat + (ks6.data.regs.get .tp).toNat + T.lo.l0.toNat +
        (ks10.data.regs.get .t0).toNat := by
    have h := hm6.1
    rw [hks11] at h; dsimp only at h
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide),
      hpres10 .tp (by decide) (by decide) (by decide),
      hpres8 .tp (by decide) (by decide) (by decide),
      hpres10 .s0 (by decide) (by decide) (by decide),
      hpres8 .s0 (by decide) (by decide) (by decide), hr6.2.2.1] at h
    exact h
  have hP7 := ecdhRun_addFifo_at (pc := 0x56c#32) (rd := .a3) (rs1 := .x0) (fid := 0) (sz := 2)
    hrel12 hdom12 him12 (EcdhRun.pc_eq_of_rel hrel12 hpc12) (by decide) (by decide)
    (by decide +kernel) (Or.inl rfl) (by decide) (by decide) (by decide)
    (by rw [hfif12, hsh11, Vec4.get_set_same]) (by decide)
  refine hP7.trans fun c13 sh13 ks13 hrel13 hdom13 him13 ⟨hks13, hsh13⟩ => ?_
  have hA5 := ecdhRun_aluBlock_at (off := 0x56e) (byteLen := 24)
    [(2, .ADDI .x0 .x0 (.int64 0)), (4, .SUB .a2 .a3 .s0), (4, .SLTU .a5 .a3 .s0),
     (4, .XORI .a5 .a5 (.int64 1)), (4, .ADD .a2 .a2 .x26), (4, .SLTU .a4 .a2 .x26),
     (2, .ADD .a5 .a5 .a4)]
    hrel13 hdom13 him13 (by rw [hks13]; dsimp only [pcAt]; decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)
  refine hA5.trans fun c14 sh14 ks14 hrel14 hdom14 him14 ⟨hpc14, hdm14, hrf14, hfif14⟩ => ?_
  have hA6 := ecdhRun_aluBlock_at (off := 0x586) (byteLen := 22)
    [(2, .ADD .a2 .a2 .s1), (4, .SLTU .a4 .a2 .s1), (2, .ADD .a5 .a5 .a4),
     (2, .ADD .a2 .a2 .t0), (4, .SLTU .t0 .a2 .t0), (4, .ADD .t0 .t0 .a5),
     (4, .XORI .a5 .s1 (.int64 (-1)))]
    hrel14 hdom14 him14 hpc14
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)
  refine hA6.conseq fun ks15 sh15 ⟨hpc15, hdm15, hrf15, hfif15⟩ => ?_
  have hm7 := montLo_m7_eval ks13.data.regs
  dsimp only at hm7
  rw [← hrf14, ← hrf15] at hm7
  have hpres15 : ∀ r, r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 →
      ks15.data.regs.get r = ks12.data.regs.get r := fun r h1 h2 h3 h4 h5 => by
    rw [hm7.2.2 r h1 h3 h4 h5, hks13]; dsimp only; rw [RegFile.get_set_of_ne _ h2.symm]
  have hdmAll : ks15.data.dmem = ks₀.data.dmem := by
    rw [hdm15, hdm14, hks13, hdm12, hks11, hdm10, hks9, hdm8, hks7, hdm6, hks5, hdm4, hks3, hks2,
      hks1]
  have hfOther : ∀ i : FifoId, i ≠ 0 → sh15.fifos.get i = sh₀.fifos.get i := fun i hi => by
    rw [hfif15, hfif14, hsh13, Vec4.get_set_of_ne _ hi.symm, hfif12, hsh11,
      Vec4.get_set_of_ne _ hi.symm, hfif10, hsh9, Vec4.get_set_of_ne _ hi.symm,
      hfif8, hsh7, Vec4.get_set_of_ne _ hi.symm, hfif6, hsh5, Vec4.get_set_of_ne _ hi.symm,
      hfif4, hsh3, Vec4.get_set_of_ne _ hi.symm, hsh2, Vec4.get_set_of_ne _ hi.symm,
      hsh1, Vec4.get_set_of_ne _ hi.symm]
  have hf0End : (sh15.fifos.get 0).entries = [] := by
    rw [hfif15, hfif14, hsh13, Vec4.get_set_same]
  have hs0E : ks15.data.regs.get .s0 = T.lo.l0 := by
    rw [hpres15 .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
      hpres12 .s0 (by decide) (by decide) (by decide) (by decide),
      hpres10 .s0 (by decide) (by decide) (by decide),
      hpres8 .s0 (by decide) (by decide) (by decide), hr6.2.2.1]
  have hs1E : ks15.data.regs.get .s1 = T.lo.l1 := by
    rw [hpres15 .s1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hpres12 .s1 (by decide) (by decide) (by decide) (by decide),
      hpres10 .s1 (by decide) (by decide) (by decide),
      hpres8 .s1 (by decide) (by decide) (by decide), hr6.2.2.2.1]
  have hgpE : ks15.data.regs.get .gp = T.lo.l2 := by
    rw [hpres15 .gp (by decide) (by decide) (by decide) (by decide) (by decide),
      hpres12 .gp (by decide) (by decide) (by decide) (by decide),
      hpres10 .gp (by decide) (by decide) (by decide),
      hpres8 .gp (by decide) (by decide) (by decide), hr6.2.2.2.2.1]
  have htpE : ks15.data.regs.get .tp = ks6.data.regs.get .tp := by
    rw [hpres15 .tp (by decide) (by decide) (by decide) (by decide) (by decide),
      hpres12 .tp (by decide) (by decide) (by decide) (by decide),
      hpres10 .tp (by decide) (by decide) (by decide),
      hpres8 .tp (by decide) (by decide) (by decide)]
  have hx26E : ks15.data.regs.get .x26 = ks8.data.regs.get .x26 := by
    rw [hpres15 .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
      hpres12 .x26 (by decide) (by decide) (by decide) (by decide),
      hpres10 .x26 (by decide) (by decide) (by decide)]
  have hx27E : ks15.data.regs.get .x27 = ks10.data.regs.get .x27 := by
    rw [hpres15 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
      hpres12 .x27 (by decide) (by decide) (by decide) (by decide)]
  have ha1E : ks15.data.regs.get .a1 = ks12.data.regs.get .a1 :=
    hpres15 .a1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL7 : (ks15.data.regs.get .a2).toNat + T.lo.l0.toNat +
      2 ^ 32 * (ks15.data.regs.get .t0).toNat =
      T.lo.l7.toNat + 2 ^ 32 + (ks8.data.regs.get .x26).toNat + T.lo.l1.toNat +
        (ks12.data.regs.get .t0).toNat := by
    have h := hm7.1
    rw [hks13] at h; dsimp only at h
    rw [RegFile.get_set_same _ (by decide), RegFile.get_x0, BitVec.zero_add,
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)] at h
    rw [hpres12 .s0 (by decide) (by decide) (by decide) (by decide),
      hpres10 .s0 (by decide) (by decide) (by decide),
      hpres8 .s0 (by decide) (by decide) (by decide), hr6.2.2.1,
      hpres12 .x26 (by decide) (by decide) (by decide) (by decide),
      hpres10 .x26 (by decide) (by decide) (by decide),
      hpres12 .s1 (by decide) (by decide) (by decide) (by decide),
      hpres10 .s1 (by decide) (by decide) (by decide),
      hpres8 .s1 (by decide) (by decide) (by decide), hr6.2.2.2.1] at h
    exact h
  have hn1 : (ks15.data.regs.get .a5).toNat + T.lo.l1.toNat + 1 = 2 ^ 32 := by
    have h := hm7.2.1
    rw [hks13] at h; dsimp only at h
    rw [RegFile.get_set_of_ne _ (by decide),
      hpres12 .s1 (by decide) (by decide) (by decide) (by decide),
      hpres10 .s1 (by decide) (by decide) (by decide),
      hpres8 .s1 (by decide) (by decide) (by decide), hr6.2.2.2.1] at h
    exact h
  exact ⟨hpc15, hdmAll,
    by rw [hpres15 .sp (by decide) (by decide) (by decide) (by decide) (by decide),
        hpres12 .sp (by decide) (by decide) (by decide) (by decide),
        hpres10 .sp (by decide) (by decide) (by decide),
        hpres8 .sp (by decide) (by decide) (by decide), hr6.1],
    by rw [hpres15 .t2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hpres12 .t2 (by decide) (by decide) (by decide) (by decide),
        hpres10 .t2 (by decide) (by decide) (by decide),
        hpres8 .t2 (by decide) (by decide) (by decide), hr6.2.1],
    hs0E, hs1E, hgpE, hf0End,
    hfOther 1 (by decide), hfOther 2 (by decide), hfOther 3 (by decide),
    ks6.data.regs.get .tp, ks8.data.regs.get .x26, ks10.data.regs.get .x27,
    ks12.data.regs.get .a1, ks15.data.regs.get .a2,
    ks6.data.regs.get .t0, ks8.data.regs.get .t0, ks10.data.regs.get .t0,
    ks12.data.regs.get .t0, ks15.data.regs.get .t0, ks15.data.regs.get .a5,
    htpE, hx26E, hx27E, ha1E, rfl, rfl, rfl, hL3, hL4, hL5, hL6, hL7, hn1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
