/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrMontRedLo
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrMontRedHi
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# 1-Core P-256 ECDH: Full `fe_mul` (`0x3c2`) & `to_mont` (`0x3b8`) `EcdhRun` Specs

Composes `feMul_prod_exec`, `montRedLo_exec`, `montRedHi_exec`, and landed `ecdh_lazyFoldAdd_spec`
(`0x88c`) to prove alias-safe end-to-end `EcdhRun` specifications for `fe_mul` and `to_mont`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

private theorem sp_sub16_aligned {sp0 : BitVec 32} (hspAl : isAligned .W32 sp0 = true) :
    isAligned .W32 (sp0 - 16#32) = true := by
  rw [isAligned_iff_mod] at hspAl ⊢
  simp only [MemWidth.bytes, BitVec.toNat_sub, BitVec.toNat_ofNat] at hspAl ⊢
  omega

private theorem sp_sub16_add4 (sp0 : BitVec 32) : sp0 - 16#32 + 4#32 = sp0 - 12#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem sp_sub16_add16 (sp0 : BitVec 32) :
    sp0 - 16#32 + BitVec.setWidth 32 (16 : Int64).toBitVec = sp0 := by
  have h16 : BitVec.setWidth 32 (16 : Int64).toBitVec = 16#32 := by decide
  rw [h16]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv32_sub_toNat_of_le {a b : BitVec 32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]; omega

private theorem pc_setWidth_of_ret {pc : Int64} {ra : BitVec 32}
    (h : pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64)) :
    pc.toBitVec.setWidth 32 = ra &&& ~~~1#32 := by
  rw [h]
  unfold BitVec.zeroExtend
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth]
  have := (ra &&& ~~~1#32).isLt
  omega

theorem montRedFifo_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp0 savedRa outPtr aPtr : BitVec 32} {a b old : Fe8} {T : Fe16} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x518)
    (hspAl : isAligned .W32 sp0 = true)
    (houtAl : isAligned .W32 outPtr = true)
    (houtRng : 0x0d30 ≤ outPtr.toNat ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hraValid : isValidEcdhPc (savedRa &&& ~~~1#32) = true)
    (hsp : ks₀.data.regs.get .sp = sp0 - 16#32)
    (ht2 : ks₀.data.regs.get .t2 = T.hi.l7)
    (hT : T.val = a.val * b.val)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt sp0 savedRa outPtr aPtr ⋆ fe8At outPtr old ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries =
      [T.lo.l0, T.lo.l1, T.lo.l2, T.lo.l3, T.lo.l4, T.lo.l5, T.lo.l6, T.lo.l7])
    (hf1 : (sh₀.fifos.get 1).entries =
      [T.hi.l0, T.hi.l1, T.hi.l2, T.hi.l3, T.hi.l4, T.hi.l5, T.hi.l6]) :
    let (pcs, obs) := montRedFifoPcsObs sp0 outPtr savedRa
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = Int64.ofBitVec ((savedRa &&& ~~~1#32).zeroExtend 64) ∧
      ks₁.data.regs.get .sp = sp0 ∧ ks₁.data.regs.get .ra = savedRa ∧
      ks₁.data.regs.get .a0 = outPtr ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ out : Fe8, out.val % p256 = montMul a.val b.val ∧
        (ks₁.data.dmem =⋆ feMulFrameAt sp0 savedRa outPtr aPtr ⋆ fe8At outPtr out ⋆ R) := by
  dsimp only [montRedFifoPcsObs]
  simp only [List.append_assoc]
  have hLo := montRedLo_exec hrel₀ hdom₀ him₀ hpc hf0
  refine hLo.trans fun c1 sh1 ks1 hrel1 hdom1 him1
      ⟨hpc1, hdm1, hsp1, ht2_1, hs0_1, hs1_1, hgp_1, hf0_1, hf1_1, hf2_1, hf3_1,
       m3, m4, m5, m6, m7, c4, c5, c6, c7, c8in, n1,
       htp_1, hx26_1, hx27_1, ha1_1, ha2_1, ht0_1, ha5_1, hL3, hL4, hL5, hL6, hL7, hn1⟩ => ?_
  have hHi := montRedHi_exec hrel1 hdom1 him1 hpc1 hs0_1 hs1_1 hgp_1 htp_1 hx26_1 hx27_1
    ha1_1 ha2_1 ht0_1 ha5_1 (by rw [hf1_1, hf1])
  refine hHi.trans fun c2 sh2 ks2 hrel2 hdom2 him2
      ⟨hpc2, hdm2, hsp2, ht2_2, ha2_2, hf1_2, hf0_2, hf2_2, hf3_2,
       u0, u1, u2, u3, u4, u5, u6, c9, c10, c11, c12, c13, c14, c15, n2, n3, n4, n5, n6, n7,
       hs0_2, hs1_2, hgp_2, htp_2, hx26_2, hx27_2, ha1_2, ht0_2,
       hn2, hn3, hn4, hn5, hn6, hn7, hL8, hL9, hL10, hL11, hL12, hL13, hL14⟩ => ?_
  have hsp16Al : isAligned .W32 (sp0 - 16#32) = true := sp_sub16_aligned hspAl
  have hsp12Eq : sp0 - 16#32 + 4#32 = sp0 - 12#32 := sp_sub16_add4 sp0
  have hspBack : sp0 - 16#32 + BitVec.setWidth 32 (16 : Int64).toBitVec = sp0 := sp_sub16_add16 sp0
  have hdm2' : ks2.data.dmem =⋆ feMulFrameAt sp0 savedRa outPtr aPtr ⋆ fe8At outPtr old ⋆ R := by
    rw [hdm2, hdm1]; exact hmem
  have hsp2' : ks2.data.regs.get .sp = sp0 - 16#32 := by rw [hsp2, hsp1, hsp]
  let tailOps : List (Nat × Operation) :=
    [(4, .ADD .a3 .t2 .t0), (4, .SLTU .t0 .a3 .t0), (4, .ADD .a2 .a2 .a3),
     (4, .SLTU .a4 .a2 .a3), (4, .SLTIU .a5 .a2 (.int64 1)), (2, .ADD .t0 .t0 .a4),
     (2, .ADDI .a2 .a2 (.int64 (-1))), (4, .SUB .a5 .t0 .a5)]
  have hEvT : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0x88c#32 0 ∧ st.ms.data.dmem = ks2.data.dmem ∧
        st.ms.data.regs =
          (((evalAluOps ks2.data.regs tailOps).set .ra savedRa).set .a0 outPtr).set .sp sp0) ∧
        st.leak = [] ++ montTailLeak sp0) ⟨ks2, []⟩ := by
    rcases ks2 with ⟨⟨rf2, dm2, csrs2⟩, pc2⟩
    dsimp only at hpc2 hsp2' hdm2'
    subst hpc2
    refine ecdh_aluBlock_step (byteLen := 28) tailOps
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    have hspT : (evalAluOps rf2 tailOps).get .sp = sp0 - 16#32 := by
      have ⟨_, _, _, _, _, _, _, _, hpr⟩ := montTail_eval rf2
      exact (hpr .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp2'
    refine reloc_lw_off (sz := 4) (off := 0) (rd := .ra) (rs1 := .sp) (v := savedRa)
      (R := Eq ((UInt32.ofBitVec outPtr).At (sp0 - 12#32)) ⋆
            Eq ((UInt32.ofBitVec aPtr).At (sp0 - 8#32)) ⋆ fe8At outPtr old ⋆ R)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hspT, BitVec.add_zero]; unfold feMulFrameAt at hdm2'; ecancel)
      (by rw [hspT, BitVec.add_zero]; exact hsp16Al) ?_
    have hspT1 : ((evalAluOps rf2 tailOps).set .ra savedRa).get .sp = sp0 - 16#32 := by
      rw [RegFile.get_set_of_ne _ (by decide), hspT]
    refine reloc_lw_off (sz := 2) (off := 4) (rd := .a0) (rs1 := .sp) (v := outPtr)
      (R := Eq ((UInt32.ofBitVec savedRa).At (sp0 - 16#32)) ⋆
            Eq ((UInt32.ofBitVec aPtr).At (sp0 - 8#32)) ⋆ fe8At outPtr old ⋆ R)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by dsimp only; rw [hspT1, hsp12Eq]; unfold feMulFrameAt at hdm2'; ecancel)
      (by rw [hspT1]; exact isAligned32_add_const hsp16Al 4 (by decide)) ?_
    refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .sp .sp (.int64 16))]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine reloc_jal_step (off := 0x6e4) (sz := 4) (rd := .x0) (delta := 424)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide) ?_
    rw [RegFile.set_x0]
    refine .done _ ⟨⟨by dsimp only [pcAt]; decide, rfl, ?_⟩, ?_⟩
    · dsimp only [evalAluOps, evalAluOp32]
      rw [RegFile.get_set_of_ne _ (by decide), hspT1, hspBack]
    · rw [hspT, hspT1, BitVec.add_zero, hsp12Eq]
      dsimp only [montTailLeak, tailOps, aluBlockLeak, blockByteSize]
      simp only [List.cons_append, List.nil_append, BitVec.zero_add]
  have hOkT : EcdhPureLeakOk (montTailLeak sp0) :=
    ecdhPureLeakOk_of_noStore
      (by simp only [montTailLeak, aluBlockLeak, fetchPcsOfLeak, List.cons_append, List.nil_append]
          decide +kernel)
      (fun _ _ h => by
        dsimp only [montTailLeak, aluBlockLeak] at h
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false, reduceCtorEq] at h)
  have hRunT := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0x88c#32 0 ∧ ms.data.dmem = ks2.data.dmem ∧
      ms.data.regs =
        (((evalAluOps ks2.data.regs tailOps).set .ra savedRa).set .a0 outPtr).set .sp sp0)
    hrel2 hdom2 him2 (isValidEcdhPc_of_fast (by
      rw [EcdhRun.pc_eq_of_rel (pc := 0x6c0#32) hrel2 (by rw [hpc2]; rfl)]; decide))
    hEvT hOkT (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hRunT.trans fun c3 sh3 ks3 hrel3 hdom3 him3 ⟨⟨hpc3, hdm3, hrf3⟩, hfif3⟩ => ?_
  have ⟨u7p, c16p, bor, hL15, hu7, ha5_3, hc16, hbor, hprT⟩ := montTail_eval ks2.data.regs
  rw [ht2_2, ht2_1, ht2, ht0_2, ha2_2] at hL15
  have hTle : T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) := by
    rw [hT]; exact Nat.mul_le_mul (Nat.le_sub_one_of_lt a.val_lt) (Nat.le_sub_one_of_lt b.val_lt)
  have ⟨hpos, hkle1, hred⟩ := montRedFifo_arith hL3 hL4 hL5 hL6 hL7 hn1 hn2 hn3 hn4 hn5 hn6 hn7
    hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15 hu7 hTle
  generalize hu7Def : (evalAluOps ks2.data.regs tailOps).get .a2 = u7 at hu7 hred
  generalize hkBvDef : c16p - bor = kBv at ha5_3
  have hkVal : kBv.toNat = c16p.toNat - bor.toNat := by
    rw [← hkBvDef]; exact bv32_sub_toNat_of_le hpos
  have hkLe4 : kBv.toNat ≤ 4 := Nat.le_trans (Nat.le_of_eq hkVal) (Nat.le_trans hkle1 (by decide))
  let uFe : Fe8 := ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  have hget3 : ∀ r, r ≠ .sp → r ≠ .a0 → r ≠ .ra →
      ks3.data.regs.get r = (evalAluOps ks2.data.regs tailOps).get r := fun r h1 h2 h3 => by
    rw [hrf3, RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h2.symm,
      RegFile.get_set_of_ne _ h3.symm]
  have ha2_3 : ks3.data.regs.get .a2 = u7 :=
    (hget3 .a2 (by decide) (by decide) (by decide)).trans hu7Def
  have ha5_3' : ks3.data.regs.get .a5 = kBv :=
    (hget3 .a5 (by decide) (by decide) (by decide)).trans ha5_3
  have hEvF : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        (st.ms.pc = Int64.ofBitVec ((savedRa &&& ~~~1#32).zeroExtend 64) ∧
         st.ms.data.regs.get .a0 = outPtr ∧ st.ms.data.regs.get .sp = sp0 ∧
         st.ms.data.regs.get .ra = savedRa ∧
         ∃ out : Fe8, out.val = (uFe.val + kBv.toNat * p256Delta) % 2 ^ 256 ∧
           (st.ms.data.dmem =⋆ fe8At outPtr out ⋆ (feMulFrameAt sp0 savedRa outPtr aPtr ⋆ R))) ∧
        st.leak = [] ++ lazyFoldAddLeak 0x88c#32 outPtr savedRa) ⟨ks3, []⟩ := by
    rcases ks3 with ⟨d3, pc3⟩
    dsimp only at hpc3 hdm3 hrf3 hget3 ha2_3 ha5_3'
    subst hpc3
    have hsp3 : d3.regs.get .sp = sp0 := by rw [hrf3, RegFile.get_set_same _ (by decide)]
    have hra3 : d3.regs.get .ra = savedRa := by
      rw [hrf3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]
    have ha03 : d3.regs.get .a0 = outPtr := by
      rw [hrf3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
    have hmem3 : d3.dmem =⋆ fe8At outPtr old ⋆ (feMulFrameAt sp0 savedRa outPtr aPtr ⋆ R) := by
      rw [hdm3]; ecancel
    refine eventually_trans _ _ _ _ (ecdh_lazyFoldAdd_spec (u := uFe) (k := kBv) houtAl
      hkLe4 ha03
      ((hget3 .s0 (by decide) (by decide) (by decide)).trans
        ((hprT .s0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs0_2))
      ((hget3 .s1 (by decide) (by decide) (by decide)).trans
        ((hprT .s1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1_2))
      ((hget3 .gp (by decide) (by decide) (by decide)).trans
        ((hprT .gp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgp_2))
      ((hget3 .tp (by decide) (by decide) (by decide)).trans
        ((hprT .tp (by decide) (by decide) (by decide) (by decide) (by decide)).trans htp_2))
      ((hget3 .x26 (by decide) (by decide) (by decide)).trans
        ((hprT .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26_2))
      ((hget3 .x27 (by decide) (by decide) (by decide)).trans
        ((hprT .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27_2))
      ((hget3 .a1 (by decide) (by decide) (by decide)).trans
        ((hprT .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha1_2))
      ha2_3 ha5_3'
      hmem3) fun st4 ⟨hp4, ha04, hsp4, hra4, ⟨out, houtV, hdm4⟩, hlk4⟩ => .done _
      ⟨⟨by rw [hra3] at hp4; exact hp4, ha04, by rw [hsp3] at hsp4; exact hsp4,
        by rw [hra3] at hra4; exact hra4, out, houtV, hdm4⟩,
       by rw [hra3] at hlk4; exact hlk4⟩
  have hRunF := EcdhRun.of_pure
    (P := fun ms => ms.pc = Int64.ofBitVec ((savedRa &&& ~~~1#32).zeroExtend 64) ∧
      ms.data.regs.get .a0 = outPtr ∧ ms.data.regs.get .sp = sp0 ∧ ms.data.regs.get .ra = savedRa ∧
      ∃ out : Fe8, out.val = (uFe.val + kBv.toNat * p256Delta) % 2 ^ 256 ∧
        (ms.data.dmem =⋆ fe8At outPtr out ⋆ (feMulFrameAt sp0 savedRa outPtr aPtr ⋆ R)))
    hrel3 hdom3 him3 (isValidEcdhPc_of_fast (by
      rw [EcdhRun.pc_eq_of_rel (pc := 0x88c#32) hrel3 (by rw [hpc3]; unfold pcAt; decide)]; decide))
    hEvF (ecdhPureLeakOk_lazyFoldAdd houtRng)
    (fun ks h => by rw [pc_setWidth_of_ret h.1]; exact hraValid)
  refine hRunF.conseq fun ks4 sh4 ⟨⟨hp4, ha04, hsp4, hra4, out, houtV, hdm4⟩, hff4⟩ => ?_
  refine ⟨hp4, hsp4, hra4, ha04,
    by rw [hff4, hfif3, hf0_2, hf0_1], by rw [hff4, hfif3, hf1_2],
    by rw [hff4, hfif3, hf2_2, hf2_1], by rw [hff4, hfif3, hf3_2, hf3_1],
    out, ?_, by ecancel⟩
  rw [hkVal] at houtV
  rw [hT] at hred
  exact montRed_lazyFold_mod hkle1 houtV hred

/-- **Full `fe_mul` (`0x3c2`) `EcdhRun` Spec:** alias-safe (`Fe8Readable` inputs `a, b`),
computes `out.val % p256 = montMul a.val b.val`, empties `FIFO0/1`, preserves `FIFO2/3`. -/
theorem ecdh_feMul_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp0 oldRa oldOut oldA outPtr aPtr bPtr : BitVec 32} {a b old : Fe8} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x3c2)
    (hspAl : isAligned .W32 sp0 = true)
    (hspRng : 0x0d30 ≤ (sp0 - 16#32).toNat ∧ (sp0 - 16#32).toNat + 12 ≤ 0x1000)
    (houtAl : isAligned .W32 outPtr = true)
    (houtRng : 0x0d30 ≤ outPtr.toNat ∧ outPtr.toNat + 32 ≤ 0x1000)
    (haAl : isAligned .W32 aPtr = true) (hbAl : isAligned .W32 bPtr = true)
    (hraValid : isValidEcdhPc ((ks₀.data.regs.get .ra) &&& ~~~1#32) = true)
    (hsp : ks₀.data.regs.get .sp = sp0)
    (ha0 : ks₀.data.regs.get .a0 = outPtr)
    (ha1 : ks₀.data.regs.get .a1 = aPtr)
    (ha2 : ks₀.data.regs.get .a2 = bPtr)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆ fe8At outPtr old ⋆ R)
    (haR : ∀ (F : Mem 32 → Prop) (dm : Mem 32), (dm =⋆ F ⋆ (fe8At outPtr old ⋆ R)) →
      Fe8Readable dm aPtr a)
    (hbR : ∀ (F : Mem 32 → Prop) (dm : Mem 32), (dm =⋆ F ⋆ (fe8At outPtr old ⋆ R)) →
      Fe8Readable dm bPtr b)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := feMulPcsObs sp0 outPtr aPtr bPtr (ks₀.data.regs.get .ra)
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = Int64.ofBitVec (((ks₀.data.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
      ks₁.data.regs.get .sp = sp0 ∧ ks₁.data.regs.get .ra = ks₀.data.regs.get .ra ∧
      ks₁.data.regs.get .a0 = outPtr ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ out : Fe8, out.val % p256 = montMul a.val b.val ∧
        (ks₁.data.dmem =⋆ feMulFrameAt sp0 (ks₀.data.regs.get .ra) outPtr aPtr ⋆
          fe8At outPtr out ⋆ R) := by
  dsimp only [feMulPcsObs]
  have hProd := feMul_prod_exec (R := fe8At outPtr old ⋆ R)
    hrel₀ hdom₀ him₀ hpc hspAl hspRng haAl hbAl hsp ha0 ha1 ha2 (by ecancel) haR hbR hf0 hf1
  refine hProd.trans fun c1 sh1 ks1 hrel1 hdom1 him1
      ⟨hpc1, hsp1, hdm1, hf21, hf31, T, hT, hf01, hf11, ht21⟩ => ?_
  refine (montRedFifo_exec hrel1 hdom1 him1 hpc1 hspAl houtAl houtRng hraValid
    hsp1 ht21 hT (by ecancel) hf01 hf11).conseq fun ks2 sh2
      ⟨hp2, hsp2, hra2, ha02, hf02, hf12, hf22, hf32, out, houtM, hdm2⟩ =>
    ⟨hp2, hsp2, hra2, ha02, hf02, hf12, hf22.trans hf21, hf32.trans hf31, out, houtM, hdm2⟩

/-- **Full `to_mont` (`0x3b8`) `EcdhRun` Spec:** converts `Fe8` at `ptr` in-place to
Montgomery form (`out.val % p256 = toMont a.val`), using `.rodata` `const_r2_mod_p` (`0x0c10`). -/
theorem ecdh_toMont_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp0 oldRa oldOut oldA ptr : BitVec 32} {a : Fe8} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x3b8)
    (hspAl : isAligned .W32 sp0 = true)
    (hspRng : 0x0d30 ≤ (sp0 - 16#32).toNat ∧ (sp0 - 16#32).toNat + 12 ≤ 0x1000)
    (hpAl : isAligned .W32 ptr = true)
    (hpRng : 0x0d30 ≤ ptr.toNat ∧ ptr.toNat + 32 ≤ 0x1000)
    (hraValid : isValidEcdhPc ((ks₀.data.regs.get .ra) &&& ~~~1#32) = true)
    (hsp : ks₀.data.regs.get .sp = sp0)
    (ha0 : ks₀.data.regs.get .a0 = ptr)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆ fe8At ptr a ⋆ R)
    (hr2R : ∀ (F : Mem 32 → Prop) (dm : Mem 32), (dm =⋆ F ⋆ (fe8At ptr a ⋆ R)) →
      Fe8Readable dm 0x0c10#32 constR2ModPFe8)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := toMontPcsObs sp0 ptr (ks₀.data.regs.get .ra)
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = Int64.ofBitVec (((ks₀.data.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
      ks₁.data.regs.get .sp = sp0 ∧ ks₁.data.regs.get .ra = ks₀.data.regs.get .ra ∧
      ks₁.data.regs.get .a0 = ptr ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ out : Fe8, out.val % p256 = toMont a.val ∧
        (ks₁.data.dmem =⋆ feMulFrameAt sp0 (ks₀.data.regs.get .ra) ptr ptr ⋆
          fe8At ptr out ⋆ R) := by
  dsimp only [toMontPcsObs]
  have hpcC0 : c₀.pc = 0x3b8#32 := EcdhRun.pc_eq_of_rel hrel₀ hpc
  let preL : LeakTrace 32 := [.fetch 0x3b8#32 2, .fetch 0x3ba#32 4, .fetch 0x3be#32 4]
  have hEvPre : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x3c2 ∧ st.ms.data.dmem = ks₀.data.dmem ∧
        st.ms.data.regs = (ks₀.data.regs.set .a1 ptr).set .a2 0x0c10#32) ∧
        st.leak = [] ++ preL) ⟨ks₀, []⟩ := by
    rcases ks₀ with ⟨d0, pc0⟩
    dsimp only at hpc ha0
    subst hpc
    refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADD .a1 .x0 .a0)]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine reloc_auipc_step (off := 0x3ba) (sz := 4) (rd := .a2) (imm := 1)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
    refine ecdh_aluBlock_step (byteLen := 4) [(4, .ADDI .a2 .a2 (.int64 (-1962)))]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine .done _ ⟨⟨by dsimp only [pcAt, blockByteSize], rfl, ?_⟩, ?_⟩
    · dsimp only [evalAluOps, evalAluOp32]
      rw [RegFile.get_x0, ha0, BitVec.zero_add, RegFile.get_set_same _ (by decide),
        RegFile.set_set_same]
      have haddr : (0#32 + BitVec.ofNat 32 0x3ba) + ((1 : Int64).toBitVec.setWidth 32 <<< 12) +
          (-1962 : Int64).toBitVec.setWidth 32 = 0x0c10#32 := by decide
      rw [haddr]
    · dsimp only [preL, aluBlockLeak, blockByteSize]
      simp only [List.cons_append, List.nil_append, BitVec.zero_add]
  have hOkPre : EcdhPureLeakOk preL :=
    ecdhPureLeakOk_of_noStore (by dsimp only [preL, fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by simp [preL] at h)
  have hRunPre := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x3c2 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = (ks₀.data.regs.set .a1 ptr).set .a2 0x0c10#32)
    hrel₀ hdom₀ him₀ (isValidEcdhPc_of_fast (by rw [hpcC0]; decide)) hEvPre hOkPre
    (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hRunPre.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨⟨hpc1, hdm1, hrf1⟩, hfif1⟩ => ?_
  have hra1 : ks1.data.regs.get .ra = ks₀.data.regs.get .ra := by
    rw [hrf1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
  have hMul := ecdh_feMul_exec (outPtr := ptr) (aPtr := ptr) (bPtr := 0x0c10#32)
    (a := a) (b := constR2ModPFe8) (old := a) (R := R)
    hrel1 hdom1 him1 hpc1 hspAl hspRng hpAl hpRng hpAl (by decide)
    (by rw [hra1]; exact hraValid)
    (by rw [hrf1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp])
    (by rw [hrf1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha0])
    (by rw [hrf1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
    (by rw [hrf1, RegFile.get_set_same _ (by decide)])
    (by rw [hdm1]; exact hmem)
    (fun F dm h => fe8Readable_of_sep (R := F ⋆ R) (by ecancel))
    hr2R (by rw [hfif1, hf0]) (by rw [hfif1, hf1])
  rw [hra1] at hMul
  refine hMul.conseq fun ks2 sh2 ⟨hp2, hsp2, hra2, ha02, hf02, hf12, hf22, hf32, out, houtM,
    hdm2⟩ =>
    ⟨hp2, hsp2, hra2, ha02, hf02, hf12, by rw [hf22, hfif1], by rw [hf32, hfif1], out, ?_, hdm2⟩
  rw [houtM, constR2ModPFe8_val]
  unfold montMul toMont FiatCrypto.P256.P256AddSubMath.p256MontMul p256R
  have hinv : (2 ^ 256 * p256RInv) % p256 = 1 := by decide
  have h1 : a.val * (2 ^ 256 * 2 ^ 256 % p256) * p256RInv % p256 =
      a.val * (2 ^ 256 * 2 ^ 256) * p256RInv % p256 := by
    rw [Nat.mul_mod (a.val * _), Nat.mul_mod a.val, Nat.mod_mod, ← Nat.mul_mod a.val,
      ← Nat.mul_mod]
  rw [h1, show a.val * (2 ^ 256 * 2 ^ 256) * p256RInv =
      a.val * 2 ^ 256 * (2 ^ 256 * p256RInv) by
    rw [← Nat.mul_assoc, Nat.mul_assoc (a.val * 2 ^ 256)],
    Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
