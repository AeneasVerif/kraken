/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrRunBcOp

/-!
# 1-Core P-256 ECDH: `run_bc` (`0x2d8`) & `run_dbl_2y` (`0x2d0`) `EcdhRun` Specs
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

private theorem sep_of_ac {P Q : Mem 32 → Prop} {m : Mem 32} (h : P = Q) (hp : P m) : Q m :=
  h ▸ hp

private theorem hwsAt_nil (a : BitVec 32) : hwsAt a [] = Eq ∅ := rfl

private theorem hwsAt_cons (a : BitVec 32) (h : BitVec 16) (hs : List (BitVec 16)) :
    hwsAt a (h :: hs) = (Eq ((UInt16.ofBitVec h).At a) ⋆ hwsAt (a + 2#32) hs) := rfl

private theorem encodeBc9Prog_nil : encodeBc9Prog [] = [0xf000#16] := rfl

private theorem encodeBc9Prog_cons (op : Bc9Op) (rest : List Bc9Op) :
    encodeBc9Prog (op :: rest) = op.encode :: encodeBc9Prog rest := rfl

/-! ## 4. Loop Induction (`bcLoop_exec`), `run_bc` (`0x2d8`), & `run_dbl_2y` (`0x2d0`) -/

private theorem bcLoop_exec {sp0 savedRa : BitVec 32} (ops : List Bc9Op) :
    ∀ {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
      {ptr oldRa oldOut oldA : BitVec 32} {S : Fin 9 → Fe8} {R : Mem 32 → Prop},
      BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀ →
      EcdhDmemDom ks₀.data.dmem → EcdhImemLoaded sh₀.imems →
      ks₀.pc = pcAt 0#32 0x2dc →
      isAligned .W32 sp0 = true → isAligned .W16 ptr = true →
      (0x0d30 ≤ (sp0 - 16#32).toNat ∧ sp0.toNat + 0x140 ≤ 0x1000 ∧ 0x0d30 ≤ sp0.toNat) →
      isValidEcdhPc (savedRa &&& ~~~1#32) = true →
      ks₀.data.regs.get .sp = sp0 →
      (ks₀.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
        Eq ((UInt32.ofBitVec ptr).At sp0) ⋆
        Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
        slots9At sp0 S ⋆ hwsAt ptr (encodeBc9Prog ops) ⋆ R) →
      (sh₀.fifos.get 0).entries = [] → (sh₀.fifos.get 1).entries = [] →
      let (pcs, obs) := bcLoopPcsObs sp0 savedRa ptr ops
      EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
        ks₁.pc = Int64.ofBitVec ((savedRa &&& ~~~1#32).zeroExtend 64) ∧
        ks₁.data.regs.get .sp = sp0 ∧ ks₁.data.regs.get .ra = savedRa ∧
        (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
        sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
        ∃ (S' : Fin 9 → Fe8) (fRa fOut fA finPtr : BitVec 32),
          (∀ i, (S' i).val % p256 = evalBc9Mont ops (fun j => (S j).val) i % p256) ∧
          (ks₁.data.dmem =⋆ feMulFrameAt sp0 fRa fOut fA ⋆
            Eq ((UInt32.ofBitVec finPtr).At sp0) ⋆
            Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
            slots9At sp0 S' ⋆ hwsAt ptr (encodeBc9Prog ops) ⋆ R) := by
  induction ops with
  | nil =>
    intro c₀ sh₀ ks₀ ptr oldRa oldOut oldA S R hrel₀ hdom₀ him₀ hpc hspAl hpAl hspRng hraValid
      hsp hmem hf0 hf1
    dsimp only [bcLoopPcsObs]
    let endL : LeakTrace 32 :=
      [.fetch 0x2dc#32 2, .load sp0 .W32, .fetch 0x2de#32 4, .load ptr .W16,
       .fetch 0x2e2#32 2, .fetch 0x2e4#32 2, .store sp0 .W32,
       .fetch 0x2e6#32 4, .fetch 0x2ea#32 2, .fetch 0x2ec#32 4, .branch true,
       .fetch 0x320#32 2, .load (sp0 + 4#32) .W32, .fetch 0x322#32 2,
       .jalr (savedRa &&& ~~~1#32)]
    have hEvEnd : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
        (fun st => (st.ms.pc = Int64.ofBitVec ((savedRa &&& ~~~1#32).zeroExtend 64) ∧
          st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .ra = savedRa ∧
          (st.ms.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
            Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
            Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
            slots9At sp0 S ⋆ hwsAt ptr (encodeBc9Prog []) ⋆ R)) ∧
          st.leak = [] ++ endL) ⟨ks₀, []⟩ := by
      rcases ks₀ with ⟨d0, pc0⟩; dsimp only at hpc hsp hmem; subst hpc
      have hmem0 : d0.dmem =⋆ Eq ((UInt32.ofBitVec ptr).At sp0) ⋆
          (feMulFrameAt sp0 oldRa oldOut oldA ⋆ Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
           slots9At sp0 S ⋆ Eq ((UInt16.ofBitVec 0xf000#16).At ptr) ⋆ Eq ∅ ⋆ R) := by
        rw [encodeBc9Prog_nil, hwsAt_cons, hwsAt_nil] at hmem
        exact sep_of_ac (by ac_rfl) hmem
      refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .sp) (v := ptr)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by rw [hsp, BitVec.add_zero]; exact hmem0) (by rw [hsp, BitVec.add_zero]; exact hspAl) ?_
      have ha3_0 : (d0.regs.set .a3 ptr).get .a3 = ptr := RegFile.get_set_same _ (by decide) _
      refine reloc_lhu_off (sz := 4) (off := 0) (rd := .a4) (rs1 := .a3) (v := 0xf000#16)
        (R := Eq ((UInt32.ofBitVec ptr).At sp0) ⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
          Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ slots9At sp0 S ⋆ Eq ∅ ⋆ R)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by dsimp only; rw [ha3_0, BitVec.add_zero]; exact sep_of_ac (by ac_rfl) hmem0)
        (by rw [ha3_0, BitVec.add_zero]; exact hpAl) ?_
      refine ecdh_aluBlock_step (byteLen := 2) [(2, .ADDI .a3 .a3 (.int64 2))]
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      have hrf1_sp : (evalAluOps ((d0.regs.set .a3 ptr).set .a4 ((0xf000#16).zeroExtend 32))
          [(2, .ADDI .a3 .a3 (.int64 2))]).get .sp = sp0 := by
        dsimp only [evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp]
      have hrf1_a3 : (evalAluOps ((d0.regs.set .a3 ptr).set .a4 ((0xf000#16).zeroExtend 32))
          [(2, .ADDI .a3 .a3 (.int64 2))]).get .a3 = ptr + 2#32 := by
        dsimp only [evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true]
        rfl
      refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a3) (rs1 := .sp) (old := ptr)
        (R := feMulFrameAt sp0 oldRa oldOut oldA ⋆ Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
          slots9At sp0 S ⋆ Eq ((UInt16.ofBitVec 0xf000#16).At ptr) ⋆ Eq ∅ ⋆ R)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by dsimp only; rw [hrf1_sp, BitVec.add_zero]; exact hmem0)
        (by rw [hrf1_sp, BitVec.add_zero]; exact hspAl) fun dm1 hdm1 => ?_
      rw [hrf1_sp, hrf1_a3, BitVec.add_zero] at hdm1
      refine ecdh_aluBlock_step (byteLen := 6)
        [(4, .SRLI .t0 .a4 12), (2, .ADDI .a5 .x0 (.int64 15))]
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      have ht0v : (evalAluOps (evalAluOps ((d0.regs.set .a3 ptr).set .a4
        ((0xf000#16).zeroExtend 32))
          [(2, .ADDI .a3 .a3 (.int64 2))])
          [(4, .SRLI .t0 .a4 12), (2, .ADDI .a5 .x0 (.int64 15))]).get .t0 = 15#32 := by
        dsimp only [evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true]; decide
      have ha5v : (evalAluOps (evalAluOps ((d0.regs.set .a3 ptr).set .a4
        ((0xf000#16).zeroExtend 32))
          [(2, .ADDI .a3 .a3 (.int64 2))])
          [(4, .SRLI .t0 .a4 12), (2, .ADDI .a5 .x0 (.int64 15))]).get .a5 = 15#32 := by
        dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide
      refine reloc_beq_step (off := 0x2ec) (sz := 4) (rs1 := .t0) (rs2 := .a5) (delta := 52)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only; rw [ht0v, ha5v]; simp only [beq_self_eq_true, ↓reduceIte]
      have hpc320 : pcAt 0#32 (((0x2ec : Nat) : Int) + (52 : Int64).toInt).toNat =
        pcAt 0#32 0x320 := by
        unfold pcAt; decide
      rw [hpc320]
      have hsp2 : (evalAluOps (evalAluOps ((d0.regs.set .a3 ptr).set .a4
        ((0xf000#16).zeroExtend 32))
          [(2, .ADDI .a3 .a3 (.int64 2))])
          [(4, .SRLI .t0 .a4 12), (2, .ADDI .a5 .x0 (.int64 15))]).get .sp = sp0 := by
        dsimp only [evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp]
      refine reloc_lw_off (sz := 2) (off := 4) (rd := .ra) (rs1 := .sp) (v := savedRa)
        (R := Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
          slots9At sp0 S ⋆ Eq ((UInt16.ofBitVec 0xf000#16).At ptr) ⋆ Eq ∅ ⋆ R)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by dsimp only; rw [hsp2]; exact sep_of_ac (by ac_rfl) hdm1)
        (by rw [hsp2]; exact isAligned32_add_const hspAl 4 (by decide)) ?_
      refine reloc_ret_step (off := 0x322) (sz := 2)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
      refine .done _ ⟨⟨by rw [RegFile.get_set_same _ (by decide)],
        by rw [RegFile.get_set_of_ne _ (by decide), hsp2],
        RegFile.get_set_same (r := .ra) _ (by decide) savedRa, ?_⟩, ?_⟩
      · rw [encodeBc9Prog_nil, hwsAt_cons, hwsAt_nil]
        exact sep_of_ac (by ac_rfl) hdm1
      · rw [hsp, ha3_0, hrf1_sp, hsp2, RegFile.get_set_same _ (by decide)]
        dsimp only [endL, aluBlockLeak, blockByteSize]
        simp only [List.cons_append, List.nil_append, BitVec.zero_add, BitVec.add_zero]
    have hOkEnd : EcdhPureLeakOk endL :=
      ecdhPureLeakOk_of_fetch_store
        (by dsimp only [endL, fetchPcsOfLeak]; decide +kernel)
        (fun a w h => by
          dsimp only [endL] at h
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
            LeakEvent.store.injEq] at h
          rcases h with ⟨rfl, _⟩; exact ⟨hspRng.2.2, by omega⟩)
    refine (EcdhRun.of_pure
      (P := fun ms => ms.pc = Int64.ofBitVec ((savedRa &&& ~~~1#32).zeroExtend 64) ∧
        ms.data.regs.get .sp = sp0 ∧ ms.data.regs.get .ra = savedRa ∧
        (ms.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
          Eq ((UInt32.ofBitVec (ptr + 2#32)).At sp0) ⋆
          Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
          slots9At sp0 S ⋆ hwsAt ptr (encodeBc9Prog []) ⋆ R))
      hrel₀ hdom₀ him₀
        (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x2dc#32) hrel₀ hpc]; decide))
      hEvEnd hOkEnd (fun ks h =>
        by rw [pc_setWidth_of_ret_bc h.1]; exact hraValid)).conseq fun ks1 sh1 ⟨⟨hp1, hsp1, hra1,
          hdm1⟩, hff1⟩ =>
      ⟨hp1, hsp1, hra1, by rw [hff1, hf0], by rw [hff1, hf1], by rw [hff1], by rw [hff1],
        S, oldRa, oldOut, oldA, ptr + 2#32, fun _ => rfl, hdm1⟩
  | cons op rest ih =>
    intro c₀ sh₀ ks₀ ptr oldRa oldOut oldA S R hrel₀ hdom₀ him₀ hpc hspAl hpAl hspRng hraValid
      hsp hmem hf0 hf1
    dsimp only [bcLoopPcsObs]
    have hmem' : ks₀.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
        Eq ((UInt32.ofBitVec ptr).At sp0) ⋆
        Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆
        slots9At sp0 S ⋆ (Eq ((UInt16.ofBitVec op.encode).At ptr) ⋆
        hwsAt (ptr + 2#32) (encodeBc9Prog rest) ⋆ R) := by
      rw [encodeBc9Prog_cons, hwsAt_cons] at hmem
      exact sep_of_ac (by ac_rfl) hmem
    have hOp := bcOp_exec (op := op)
      (R := Eq ((UInt16.ofBitVec op.encode).At ptr) ⋆ hwsAt (ptr + 2#32) (encodeBc9Prog rest) ⋆ R)
      hrel₀ hdom₀ him₀ hpc hspAl hspRng hpAl hsp hmem'
      ⟨feMulFrameAt sp0 oldRa oldOut oldA ⋆ Eq ((UInt32.ofBitVec ptr).At sp0) ⋆
        Eq ((UInt32.ofBitVec savedRa).At (sp0 + 4#32)) ⋆ slots9At sp0 S ⋆
        hwsAt (ptr + 2#32) (encodeBc9Prog rest) ⋆ R, sep_of_ac (by ac_rfl) hmem'⟩ hf0 hf1
    refine hOp.trans fun c1 sh1 ks1 hrel1 hdom1 him1
        ⟨hpc1, hsp1, hf01, hf11, hf21, hf31, S1, fRa1, fOut1, fA1, hS1, hdm1⟩ => ?_
    have hpAl2 := isAligned_u16_add2 hpAl
    have hRest := ih (R := Eq ((UInt16.ofBitVec op.encode).At ptr) ⋆ R)
      hrel1 hdom1 him1 hpc1 hspAl hpAl2 hspRng hraValid hsp1
      (sep_of_ac (by ac_rfl) hdm1) hf01 hf11
    refine hRest.conseq fun ks2 sh2
        ⟨hp2, hsp2, hra2, hf02, hf12, hf22, hf32, S2, fRa2, fOut2, fA2, finPtr, hS2, hdm2⟩ => ?_
    refine ⟨hp2, hsp2, hra2, hf02, hf12, hf22.trans hf21, hf32.trans hf31,
      S2, fRa2, fOut2, fA2, finPtr, ?_, ?_⟩
    · intro i
      rw [hS2 i]
      exact evalBc9Mont_congr rest hS1 i
    · rw [encodeBc9Prog_cons, hwsAt_cons]
      exact sep_of_ac (by ac_rfl) hdm2

/-- **Full `run_bc` (`0x2d8`) `EcdhRun` Spec:** executes any `Bc9Op` bytecode program at `progPtr`
over the 9 stack slots `S0..S8`, returning to `ra` with slots matching `evalBc9Mont ops`. -/
theorem ecdh_runBc_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp0 progPtr oldRa oldOut oldA oldSlot0 oldSlot4 : BitVec 32}
    {ops : List Bc9Op} {S : Fin 9 → Fe8} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x2d8)
    (hspAl : isAligned .W32 sp0 = true) (hpAl : isAligned .W16 progPtr = true)
    (hspRng : 0x0d30 ≤ (sp0 - 16#32).toNat ∧ sp0.toNat + 0x140 ≤ 0x1000 ∧ 0x0d30 ≤ sp0.toNat)
    (hraValid : isValidEcdhPc ((ks₀.data.regs.get .ra) &&& ~~~1#32) = true)
    (hsp : ks₀.data.regs.get .sp = sp0)
    (ha0 : ks₀.data.regs.get .a0 = progPtr)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
      Eq ((UInt32.ofBitVec oldSlot0).At sp0) ⋆
      Eq ((UInt32.ofBitVec oldSlot4).At (sp0 + 4#32)) ⋆
      slots9At sp0 S ⋆ hwsAt progPtr (encodeBc9Prog ops) ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := runBcPcsObs sp0 progPtr (ks₀.data.regs.get .ra) ops
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = Int64.ofBitVec (((ks₀.data.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
      ks₁.data.regs.get .sp = sp0 ∧ ks₁.data.regs.get .ra = ks₀.data.regs.get .ra ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (S' : Fin 9 → Fe8) (fRa fOut fA finPtr : BitVec 32),
        (∀ i, (S' i).val % p256 = evalBc9Mont ops (fun j => (S j).val) i % p256) ∧
        (ks₁.data.dmem =⋆ feMulFrameAt sp0 fRa fOut fA ⋆
          Eq ((UInt32.ofBitVec finPtr).At sp0) ⋆
          Eq ((UInt32.ofBitVec (ks₀.data.regs.get .ra)).At (sp0 + 4#32)) ⋆
          slots9At sp0 S' ⋆ hwsAt progPtr (encodeBc9Prog ops) ⋆ R) := by
  dsimp only [runBcPcsObs]
  let proL : LeakTrace 32 :=
    [.fetch 0x2d8#32 2, .store (sp0 + 4#32) .W32, .fetch 0x2da#32 2, .store sp0 .W32]
  have hEvPro : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x2dc ∧ st.ms.data.regs = ks₀.data.regs ∧
        (st.ms.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
          Eq ((UInt32.ofBitVec progPtr).At sp0) ⋆
          Eq ((UInt32.ofBitVec (ks₀.data.regs.get .ra)).At (sp0 + 4#32)) ⋆
          slots9At sp0 S ⋆ hwsAt progPtr (encodeBc9Prog ops) ⋆ R)) ∧
        st.leak = [] ++ proL) ⟨ks₀, []⟩ := by
    rcases ks₀ with ⟨d0, pc0⟩; dsimp only at hpc hsp ha0 hmem; subst hpc
    refine reloc_sw_off (sz := 2) (off := 4) (rs2 := .ra) (rs1 := .sp) (old := oldSlot4)
      (R := feMulFrameAt sp0 oldRa oldOut oldA ⋆ Eq ((UInt32.ofBitVec oldSlot0).At sp0) ⋆
        slots9At sp0 S ⋆ hwsAt progPtr (encodeBc9Prog ops) ⋆ R)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hsp]; exact sep_of_ac (by ac_rfl) hmem)
      (by rw [hsp]; exact isAligned32_add_const hspAl 4 (by decide))
      fun dm1 hdm1 => ?_
    rw [hsp] at hdm1
    refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a0) (rs1 := .sp) (old := oldSlot0)
      (R := feMulFrameAt sp0 oldRa oldOut oldA ⋆
        Eq ((UInt32.ofBitVec (d0.regs.get .ra)).At (sp0 + 4#32)) ⋆
        slots9At sp0 S ⋆ hwsAt progPtr (encodeBc9Prog ops) ⋆ R)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hsp, BitVec.add_zero]; exact sep_of_ac (by ac_rfl) hdm1)
      (by rw [hsp, BitVec.add_zero]; exact hspAl)
      fun dm2 hdm2 => ?_
    rw [hsp, ha0, BitVec.add_zero] at hdm2
    exact .done _ ⟨⟨by dsimp only [pcAt], rfl, sep_of_ac (by ac_rfl) hdm2⟩,
      by rw [hsp, BitVec.add_zero]; rfl⟩
  have hOkPro : EcdhPureLeakOk proL :=
    ecdhPureLeakOk_of_fetch_store
      (by dsimp only [proL, fetchPcsOfLeak]; decide +kernel)
      (fun a w h => by
        dsimp only [proL] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact stackOff_in_range (lim := 0x140) ⟨hspRng.2.2, hspRng.2.1⟩ (k := 4) (by decide)
        · exact ⟨hspRng.2.2, by omega⟩)
  have hRunPro := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x2dc ∧ ms.data.regs = ks₀.data.regs ∧
      (ms.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
        Eq ((UInt32.ofBitVec progPtr).At sp0) ⋆
        Eq ((UInt32.ofBitVec (ks₀.data.regs.get .ra)).At (sp0 + 4#32)) ⋆
        slots9At sp0 S ⋆ hwsAt progPtr (encodeBc9Prog ops) ⋆ R))
    hrel₀ hdom₀ him₀
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x2d8#32) hrel₀ hpc]; decide))
    hEvPro hOkPro (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  refine hRunPro.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨⟨hpc1, hrf1, hdm1⟩, hfif1⟩ => ?_
  refine (bcLoop_exec (savedRa := ks₀.data.regs.get .ra) ops hrel1 hdom1 him1 hpc1 hspAl hpAl
    hspRng hraValid (by rw [hrf1, hsp]) hdm1 (by rw [hfif1, hf0]) (by rw [hfif1, hf1])).conseq
    fun ks2 sh2 ⟨hp2, hsp2, hra2, hf02, hf12, hf22, hf32, S', fRa, fOut, fA, finPtr, hS', hdm2⟩ =>
      ⟨hp2, hsp2, hra2, hf02, hf12, by rw [hf22, hfif1], by rw [hf32, hfif1],
        S', fRa, fOut, fA, finPtr, hS', hdm2⟩

private theorem runDbl2y_pre_rf (rf : RegFile 32) (v : BitVec 32) :
    evalAluOps (rf.set .a0 v) [(4, .ADDI .a0 .a0 (.int64 (-1552)))] =
      rf.set .a0 (v + (-1552 : Int64).toBitVec.setWidth 32) := by
  dsimp only [evalAluOps, evalAluOp32]
  rw [RegFile.get_set_same _ (by decide), RegFile.set_set_same]

private theorem runDbl2y_pre_pure {rf0 : RegFile 32} {dm0 : Mem 32} {cs0 : CsrFile 32} :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x2d8 ∧ st.ms.data.dmem = dm0 ∧
        st.ms.data.regs = rf0.set .a0 0x0cc0#32) ∧
        st.leak = [] ++ [.fetch 0x2d0#32 4, .fetch 0x2d4#32 4])
      ⟨⟨⟨rf0, dm0, cs0⟩, pcAt 0#32 0x2d0⟩, []⟩ := by
  refine reloc_auipc_step (off := 0x2d0) (sz := 4) (rd := .a0) (imm := 1)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
  refine ecdh_aluBlock_step (off := 0x2d4) (byteLen := 4) [(4, .ADDI .a0 .a0 (.int64 (-1552)))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have haddr : (0#32 + BitVec.ofNat 32 0x2d0) + ((1 : Int64).toBitVec.setWidth 32 <<< 12) +
      (-1552 : Int64).toBitVec.setWidth 32 = 0x0cc0#32 := by decide
  refine .done _ ⟨⟨rfl, rfl, (runDbl2y_pre_rf rf0 _).trans (congrArg (rf0.set .a0) haddr)⟩, ?_⟩
  dsimp only [aluBlockLeak, blockByteSize]
  simp only [List.cons_append, List.nil_append, BitVec.zero_add]

private theorem runDbl2y_pre_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x2d0) :
    EcdhRun c₀ sh₀ ks₀ [0x2d0#32, 0x2d4#32] [mkStepObs 0x2d0#32, mkStepObs 0x2d4#32]
      fun ks₁ sh₁ =>
        ks₁.pc = pcAt 0#32 0x2d8 ∧ ks₁.data.dmem = ks₀.data.dmem ∧
        ks₁.data.regs = ks₀.data.regs.set .a0 0x0cc0#32 ∧ sh₁.fifos = sh₀.fifos := by
  let preL : LeakTrace 32 := [.fetch 0x2d0#32 4, .fetch 0x2d4#32 4]
  have hEvPre : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x2d8 ∧ st.ms.data.dmem = ks₀.data.dmem ∧
        st.ms.data.regs = ks₀.data.regs.set .a0 0x0cc0#32) ∧
        st.leak = [] ++ preL) ⟨ks₀, []⟩ := by
    rcases ks₀ with ⟨⟨rf0, dm0, cs0⟩, pc0⟩; dsimp only at hpc; subst hpc; exact runDbl2y_pre_pure
  have hOkPre : EcdhPureLeakOk preL :=
    ecdhPureLeakOk_of_noStore (by dsimp only [preL, fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by simp [preL] at h)
  have hRunPre := EcdhRun.of_pure
    (P := fun ms => ms.pc = pcAt 0#32 0x2d8 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = ks₀.data.regs.set .a0 0x0cc0#32)
    hrel₀ hdom₀ him₀
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x2d0#32) hrel₀ hpc]; decide))
    hEvPre hOkPre (fun ks h => isValidEcdhPc_of_fast (by rw [h.1]; decide))
  have hfpPre : fetchPcsOfLeak preL = [0x2d0#32, 0x2d4#32] := rfl
  have hobPre : obsTraceOfLeak preL = [mkStepObs 0x2d0#32, mkStepObs 0x2d4#32] := rfl
  rw [hfpPre, hobPre] at hRunPre
  exact hRunPre.conseq fun ks₁ sh₁ ⟨⟨hpc1, hdm1, hrf1⟩, hfif1⟩ => ⟨hpc1, hdm1, hrf1, hfif1⟩

private theorem ecdh_runDbl2y_aux (prog : List Bc9Op)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp0 oldRa oldOut oldA oldSlot0 oldSlot4 : BitVec 32}
    {S : Fin 9 → Fe8} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x2d0)
    (hspAl : isAligned .W32 sp0 = true)
    (hspRng : 0x0d30 ≤ (sp0 - 16#32).toNat ∧ sp0.toNat + 0x140 ≤ 0x1000 ∧ 0x0d30 ≤ sp0.toNat)
    (hraValid : isValidEcdhPc ((ks₀.data.regs.get .ra) &&& ~~~1#32) = true)
    (hsp : ks₀.data.regs.get .sp = sp0)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
      Eq ((UInt32.ofBitVec oldSlot0).At sp0) ⋆
      Eq ((UInt32.ofBitVec oldSlot4).At (sp0 + 4#32)) ⋆
      slots9At sp0 S ⋆ hwsAt 0x0cc0#32 (encodeBc9Prog prog) ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (rp, ro) := runBcPcsObs sp0 0x0cc0#32 (ks₀.data.regs.get .ra) prog
    EcdhRun c₀ sh₀ ks₀ ([0x2d0#32, 0x2d4#32] ++ rp)
      ([mkStepObs 0x2d0#32, mkStepObs 0x2d4#32] ++ ro) fun ks₁ sh₁ =>
      ks₁.pc = Int64.ofBitVec (((ks₀.data.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
      ks₁.data.regs.get .sp = sp0 ∧ ks₁.data.regs.get .ra = ks₀.data.regs.get .ra ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (S' : Fin 9 → Fe8) (fRa fOut fA finPtr : BitVec 32),
        (∀ i, (S' i).val % p256 = evalBc9Mont prog (fun j => (S j).val) i % p256) ∧
        (ks₁.data.dmem =⋆ feMulFrameAt sp0 fRa fOut fA ⋆
          Eq ((UInt32.ofBitVec finPtr).At sp0) ⋆
          Eq ((UInt32.ofBitVec (ks₀.data.regs.get .ra)).At (sp0 + 4#32)) ⋆
          slots9At sp0 S' ⋆ hwsAt 0x0cc0#32 (encodeBc9Prog prog) ⋆ R) := by
  dsimp only
  refine (runDbl2y_pre_exec hrel₀ hdom₀ him₀ hpc).trans
    fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨hpc1, hdm1, hrf1, hfif1⟩ => ?_
  have hra1 : ks1.data.regs.get .ra = ks₀.data.regs.get .ra := by
    rw [hrf1, RegFile.get_set_of_ne _ (by decide)]
  have hBc := ecdh_runBc_exec (progPtr := 0x0cc0#32) (ops := prog)
    hrel1 hdom1 him1 hpc1 hspAl (by decide) hspRng (by rw [hra1]; exact hraValid)
    (by rw [hrf1, RegFile.get_set_of_ne _ (by decide), hsp])
    (by rw [hrf1, RegFile.get_set_same _ (by decide)])
    (by rw [hdm1]; exact hmem) (by rw [hfif1, hf0]) (by rw [hfif1, hf1])
  rw [hra1] at hBc
  refine hBc.conseq fun ks2 sh2
      ⟨hp2, hsp2, hra2, hf02, hf12, hf22, hf32, S', fRa, fOut, fA, finPtr, hS', hdm2⟩ =>
    ⟨hp2, hsp2, hra2, hf02, hf12, by rw [hf22, hfif1], by rw [hf32, hfif1],
      S', fRa, fOut, fA, finPtr, hS', hdm2⟩

/-- **Full `run_dbl_2y` (`0x2d0`) `EcdhRun` Spec:** loads `bc_dbl_2y` (`0x0cc0`) and runs `run_bc`
on `bcDbl2yProg`. -/
theorem ecdh_runDbl2y_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp0 oldRa oldOut oldA oldSlot0 oldSlot4 : BitVec 32}
    {S : Fin 9 → Fe8} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x2d0)
    (hspAl : isAligned .W32 sp0 = true)
    (hspRng : 0x0d30 ≤ (sp0 - 16#32).toNat ∧ sp0.toNat + 0x140 ≤ 0x1000 ∧ 0x0d30 ≤ sp0.toNat)
    (hraValid : isValidEcdhPc ((ks₀.data.regs.get .ra) &&& ~~~1#32) = true)
    (hsp : ks₀.data.regs.get .sp = sp0)
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt sp0 oldRa oldOut oldA ⋆
      Eq ((UInt32.ofBitVec oldSlot0).At sp0) ⋆
      Eq ((UInt32.ofBitVec oldSlot4).At (sp0 + 4#32)) ⋆
      slots9At sp0 S ⋆ hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := runDbl2yPcsObs sp0 (ks₀.data.regs.get .ra)
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = Int64.ofBitVec (((ks₀.data.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
      ks₁.data.regs.get .sp = sp0 ∧ ks₁.data.regs.get .ra = ks₀.data.regs.get .ra ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (S' : Fin 9 → Fe8) (fRa fOut fA finPtr : BitVec 32),
        (∀ i, (S' i).val % p256 = evalBc9Mont bcDbl2yProg (fun j => (S j).val) i % p256) ∧
        (ks₁.data.dmem =⋆ feMulFrameAt sp0 fRa fOut fA ⋆
          Eq ((UInt32.ofBitVec finPtr).At sp0) ⋆
          Eq ((UInt32.ofBitVec (ks₀.data.regs.get .ra)).At (sp0 + 4#32)) ⋆
          slots9At sp0 S' ⋆ hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆ R) :=
  ecdh_runDbl2y_aux bcDbl2yProg hrel₀ hdom₀ him₀ hpc hspAl hspRng hraValid hsp hmem hf0 hf1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
