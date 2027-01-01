/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.CtTrace
import LeanQbe.T.Arm64.Native.CtCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# AArch64 Native CT Indirect Call Non-Vacuity Witness (`NativeCtCallIndArm64NonVacTest`)

Arch-isolated AArch64 leaf test (`0` X64 imports, `<= std3`) proving non-vacuity of
`arm64_byteSem_constantTime_of_ctCheckInd_prefix` (`StepsCTInd` + `IndTargetStepValid`):
constructs the kernel-verified AArch64 `CodeImage` `posBlrImg` (`arm64_image_check`) and two
concrete 9-step executions on distinct secret `X0` values (`10#64 ≠ 20#64`) emitting identical
non-empty hardware `LeakTrace`s (`tr₁ = tr₂ ∧ tr₁ ≠ []`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NativeCtCallIndArm64NonVacTest

open Kraken.AArch64
open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64
open LeanQbe.T.Arm64.Native LeanQbe.T.Arm64.AsmV2.NativeBridge

private noncomputable def entrySecX0PubX1 : CtEnv :=
  { gpr := fun | .X0 => .sec | .X1 => .pub | .X30 => .retAddr | _ => .pub
    sp := .spRel 0
    flags := .sec
    slots := [] }

private def xreg64 (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
private def xsp64 : RegOrSp .W64 := .low .SP .W64
private def xregSp64 (r : XReg) : RegOrSp .W64 := .low (.reg r) .W64

private def spZeroAddr : AddrExpr :=
  { base := xsp64, off := .imm { imm := .int64 0, index := none } }

private def retX30 : Arm64Dir :=
  .instr { operation_size := .W64, operation := .RET (xreg64 .X30) }

private def posBlrProgArm64 : List Arm64Dir :=
  [ .label "callee"
  , .instr { operation_size := .W64
             operation := .ADD_e (xregSp64 .X0) (xregSp64 .X0)
               (.imm { imm := .int64 7, shift := .S0 }) }
  , retX30
  , .label "caller"
  , .instr { operation_size := .W64
             operation := .SUB_e xsp64 xsp64 (.imm { imm := .int64 16, shift := .S0 }) }
  , .instr { operation_size := .W64
             operation := .STR (xreg64 .X30) spZeroAddr }
  , .instr { operation_size := .W64
             operation := .ADD_e (xregSp64 .X9) (xregSp64 .X1)
               (.imm { imm := .int64 0, shift := .S0 }) }
  , .instr { operation_size := .W64
             operation := .BLR (xreg64 .X9) }
  , .instr { operation_size := .W64
             operation := .LDR (xreg64 .X30) (.addr spZeroAddr) }
  , .instr { operation_size := .W64
             operation := .ADD_e xsp64 xsp64 (.imm { imm := .int64 16, shift := .S0 }) }
  , retX30 ]

private noncomputable def calleeSpecArm64 : CtFnSpec :=
  { name := "callee", entryEnv := entrySecX0PubX1, postEnv := CtEnv.aapcsPostEnv,
    inv := [], frameBound := 16, indTargets := [] }

private noncomputable def callerSpecArm64 : CtFnSpec :=
  { name := "caller", entryEnv := entrySecX0PubX1, postEnv := CtEnv.aapcsPostEnv,
    inv := [], frameBound := 64, indTargets := ["callee"] }

private theorem posBlr_ctCheck :
    ctCheckProgInd [] [calleeSpecArm64, callerSpecArm64] posBlrProgArm64 = true := by
  t_kernel_rfl

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check posBlrImg := posBlrProgArm64 exports ["callee", "caller"]

private def nvBaseArm : Int64 := Int64.ofNat (2 ^ 63)
private def nvRaArm : Int64 := 0x1234
private def nvSpArm : BitVec 64 := 0x20000#64

private theorem posBlrImg_ok : ImageOk posBlrImg.image ["callee", "caller"] :=
  ImageOk.of_checkValidNat (LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_validNat posBlrImg.core)

private theorem nvBaseArm_nat : nvBaseArm.toUInt64.toNat = 2 ^ 63 := by
  change (Int64.ofNat (2 ^ 63)).toBitVec.toNat = 2 ^ 63
  rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]

private theorem posBlr_hfit :
    nvBaseArm.toUInt64.toNat + posBlrImg.image.text.size < 2 ^ 64 := by
  have hsz := posBlrImg_ok.size_lt; rw [nvBaseArm_nat]; omega

private theorem posBlr_hno : noLitAddrProg posBlrProgArm64 = true := by t_kernel_rfl

@[instance_reducible] private noncomputable def posBlrHost : _root_.Host :=
  LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf posBlrImg.core nvBaseArm

private theorem posBlr_hprog :
    posBlrHost.prog = posBlrProgArm64 ++ posBlrImg.poolTail :=
  LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf_prog posBlrImg.core nvBaseArm

private theorem posBlr_hload :
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel posBlrImg.image nvBaseArm posBlrHost :=
  posBlrImg.loaded nvBaseArm posBlr_hfit

private theorem posBlr_hnoHost : noLitAddrProg posBlrHost.prog = true :=
  noLitAddrProg_imageHostOf posBlrImg.core posBlr_hno nvBaseArm

private theorem posBlr_entry_caller : posBlrImg.image.entry? "caller" = some 8 := by decide

private theorem posBlr_addrOf (k : Nat) (hk : k < posBlrProgArm64.length) :
    @Host.addrOf posBlrHost k =
      nvBaseArm + Int64.ofNat (((posBlrProgArm64.take k).map arm64DirSize).sum) := by
  change posBlrHost.layout.start +
    Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe posBlrHost) k) = _
  have hst : posBlrHost.layout.start = nvBaseArm := posBlr_hload.layout_start
  have hlay : posBlrHost.layout.toSpec = mkArm64V2Layout nvBaseArm := rfl
  have hsb : Kraken.Executable.sizeBefore (@Host.exe posBlrHost) k =
      ((posBlrProgArm64.take k).map arm64DirSize).sum := by
    change (posBlrHost.layout.toSpec.apply posBlrHost.prog).sizeBefore k = _
    rw [hlay, posBlr_hprog, arm64V2Layout_sizeBefore_eq_sum,
      List.take_append_of_le_length (Nat.le_of_lt hk)]
  rw [hst, hsb]

private theorem posBlr_label_callee :
    arm64CtCheckOps.labelOf posBlrHost "callee" = nvBaseArm + Int64.ofNat 0 := by
  letI : _root_.Host := posBlrHost
  change Kraken.Labels.label! "callee" = nvBaseArm + Int64.ofNat 0
  have hpk : posBlrHost.prog[0]? = some (.label "callee") := by rw [posBlr_hprog]; rfl
  rw [@Host.label!_eq_addrOf_of_unique posBlrHost posBlr_hload.labels_unique "callee" 0 hpk,
    posBlr_addrOf 0 (by decide)]
  rfl

private theorem posBlr_indValid_nonBlr {st st' : MachineState} {off : Nat}
    (hpc : st.pc = nvBaseArm + Int64.ofNat off) (hne20 : off ≠ 20) (hlt : off < 64) :
    IndTargetStepValid arm64CtCheckCfg arm64CtCheckOps posBlrHost posBlrProgArm64 []
      [calleeSpecArm64, callerSpecArm64] st st' := by
  intro fn hfn k ins env spOff envBefore hpk hpcK hci _
  have hklt : k < 11 := (List.getElem?_eq_some_iff.mp hpk).1
  match k, hklt with
  | 0, _ | 3, _ => simp [posBlrProgArm64] at hpk
  | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ | 8, _ | 9, _ | 10, _ =>
    simp only [posBlrProgArm64, retX30, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Kraken.Directive.instr.injEq] at hpk
    subst hpk
    simp only [ctCheckInstr, ctCheckOp, ctCheckAddSubE, bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hci
    all_goals (try repeat (rcases hci with ⟨_, _, hci⟩))
    all_goals (try split at hci <;> cases hci)
    all_goals (try cases hci)
  | 7, _ =>
    have haddr7 : @Host.addrOf posBlrHost 7 = nvBaseArm + Int64.ofNat 20 := by
      rw [posBlr_addrOf 7 (by decide)]; rfl
    have heq := hpc.symm.trans (hpcK.trans haddr7)
    have hnat := congrArg (fun x : Int64 => x.toUInt64.toNat) heq
    have hadd : ∀ n < 64, (nvBaseArm + Int64.ofNat n).toUInt64.toNat = 2 ^ 63 + n := fun n hn => by
      change (nvBaseArm.toBitVec + (Int64.ofNat n).toBitVec).toNat = 2 ^ 63 + n
      have hb : nvBaseArm.toBitVec.toNat = 2 ^ 63 := nvBaseArm_nat
      rw [BitVec.toNat_add, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, hb]; omega
    rw [hadd off hlt, hadd 20 (by decide)] at hnat
    omega

private theorem posBlr_step_det {k off : Nat} {ins : Kraken.AArch64.Instr}
    {st stNext : MachineState}
    (hklt : k < posBlrProgArm64.length)
    (hpk0 : posBlrProgArm64[k]? = some (.instr ins))
    (hoff : ((posBlrProgArm64.take k).map arm64DirSize).sum = off)
    (hpc : st.pc = nvBaseArm + Int64.ofNat off)
    (hall : (@Kraken.AArch64.Instr.interp (Kraken.Executable.labels (@Host.exe posBlrHost))
      ins st.data
      ⟨st.pc, st.pc + Int64.ofNat 4⟩
      (fun data' => .done ⟨data', st.pc + Int64.ofNat 4⟩)
      (fun tgt data' => .done ⟨data', tgt⟩)).All (fun s' => s' = stNext)) :
    ∃ tr, byteStepCT posBlrImg.image nvBaseArm st tr stNext ∧ tr ≠ [] := by
  have hpk : posBlrHost.prog[k]? = some (.instr ins) := by
    rw [posBlr_hprog, List.getElem?_append_left hklt]; exact hpk0
  have hpcK : st.pc = @Host.addrOf posBlrHost k := by rw [posBlr_addrOf k hklt, hoff]; exact hpc
  have hstep1 : byteStep1 posBlrImg.image nvBaseArm st (fun s' => s' = stNext) := by
    unfold byteStep1
    rw [stepB_eq_instr_interp_of_loaded posBlr_hload posBlrImg_ok.size_lt
      (by rw [nvBaseArm_nat]) posBlr_hnoHost hpk hpcK]
    exact hall
  obtain ⟨tr, st', hct, rfl⟩ := byteStepCT_exists hstep1
  exact ⟨tr, hct, effectsTrace_ne_nil _ hct⟩

private theorem posBlr_pc_ne_ra {off : Nat} (hlt : off < 64) :
    nvBaseArm + Int64.ofNat off ≠ nvRaArm := by
  intro heq
  have hnat := congrArg (fun x : Int64 => x.toUInt64.toNat) heq
  change (nvBaseArm.toBitVec + (Int64.ofNat off).toBitVec).toNat = 0x1234 at hnat
  have hb : nvBaseArm.toBitVec.toNat = 2 ^ 63 := nvBaseArm_nat
  rw [BitVec.toNat_add, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, hb] at hnat
  omega

private def mkPosBlrData (x : BitVec 64) : MachineData :=
  { regs :=
      { SP := UInt64.ofBitVec nvSpArm
        X30 := nvRaArm.toUInt64
        X0 := UInt64.ofBitVec x
        X1 := nvBaseArm.toUInt64 }
    dmem := (Int.toBytes 8 0).At (nvSpArm - 16#64) }

private theorem posBlr_run (x : BitVec 64) :
    ∃ (tr : LeakTrace) (st' : MachineState),
      StepsCTInd arm64CtCheckCfg arm64CtCheckOps posBlrImg.image nvBaseArm posBlrHost
        posBlrProgArm64 [] [calleeSpecArm64, callerSpecArm64] nvRaArm
        ⟨mkPosBlrData x, nvBaseArm + Int64.ofNat 8⟩ tr st' ∧
      tr ≠ [] := by
  let d0 := mkPosBlrData x
  let d1 : MachineData :=
    { d0 with regs := { d0.regs with SP := UInt64.ofBitVec (nvSpArm - 16#64) } }
  let m2 : Mem 64 := (Int.toBytes 8 nvRaArm.toBitVec.toInt).At (nvSpArm - 16#64)
  let d2 : MachineData := { d1 with dmem := m2 }
  let d3 : MachineData := { d2 with regs := { d2.regs with X9 := nvBaseArm.toUInt64 } }
  let d4 : MachineData :=
    { d3 with regs := { d3.regs with X30 := (nvBaseArm + Int64.ofNat 24).toUInt64 } }
  let d5 : MachineData := { d4 with regs := { d4.regs with X0 := UInt64.ofBitVec (x + 7#64) } }
  let d6 : MachineData := { d5 with regs := { d5.regs with X30 := nvRaArm.toUInt64 } }
  let d7 : MachineData := { d6 with regs := { d6.regs with SP := UInt64.ofBitVec nvSpArm } }
  have hs4 : ∃ tr, byteStepCT posBlrImg.image nvBaseArm ⟨d0, nvBaseArm + Int64.ofNat 8⟩ tr
      ⟨d1, nvBaseArm + Int64.ofNat 12⟩ ∧ tr ≠ [] :=
    posBlr_step_det (k := 4) (off := 8) (by decide) rfl rfl rfl (by
      simp only [d0, d1, mkPosBlrData, xsp64, nvSpArm, t_step_simp, Reg64s.setRegOrSp_sp64,
        Reg64s.getRegOrSp_sp64]
      exact congrArg (Kraken.MachineState.mk _) (by unfold nvBaseArm; decide))
  have hspMod : ((nvSpArm - 16#64) % 16#64 != 0#64) = false := by unfold nvSpArm; decide
  have hsp0 : BitVec.ofInt 64 ((nvSpArm - 16#64).signed + Int64.toInt 0) = nvSpArm - 16#64 := by
    unfold nvSpArm; decide
  have hs5 : ∃ tr, byteStepCT posBlrImg.image nvBaseArm ⟨d1, nvBaseArm + Int64.ofNat 12⟩ tr
      ⟨d2, nvBaseArm + Int64.ofNat 16⟩ ∧ tr ≠ [] :=
    posBlr_step_det (k := 5) (off := 12) (by decide) rfl rfl rfl (by
      simp only [d1, d2, d0, m2, mkPosBlrData, spZeroAddr, xsp64, xreg64, t_step_simp,
        Reg64s.getRegOrSp_sp64, Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base,
        Reg64s.getXReg, hspMod, hsp0, Bool.false_eq_true, ↓reduceIte]
      have hsep : (Eq ((Int.toBytes 8 0).At (nvSpArm - 16#64)) ⋆ emp)
          ((Int.toBytes 8 0).At (nvSpArm - 16#64)) := by simp [sep_emp]
      have hvRa : nvRaArm.toUInt64.toBitVec.take RegWidth.W64.bits = nvRaArm.toBitVec := by
        unfold nvRaArm; decide
      simp only [hvRa]
      rw [store_All_of_sep _ (nvSpArm - 16#64) .W64 _ _ _ (Int.toBytes 8 0) emp hsep
        (Int.toBytes_length _ _)]
      have hst := Mem.storeInt_sep (nvSpArm - 16#64) 8 (Int.toBytes 8 0) emp
        ((Int.toBytes 8 0).At (nvSpArm - 16#64)) ⟨hsep, Int.toBytes_length _ _⟩
        nvRaArm.toBitVec.toInt
      simp only [sep_emp] at hst
      have hpc16 : nvBaseArm + Int64.ofNat 12 + Int64.ofNat 4 = nvBaseArm + Int64.ofNat 16 := by
        unfold nvBaseArm; decide
      rw [hpc16, ← hst]; rfl)
  have hs6 : ∃ tr, byteStepCT posBlrImg.image nvBaseArm ⟨d2, nvBaseArm + Int64.ofNat 16⟩ tr
      ⟨d3, nvBaseArm + Int64.ofNat 20⟩ ∧ tr ≠ [] :=
    posBlr_step_det (k := 6) (off := 16) (by decide) rfl rfl rfl (by
      simp only [d2, d3, d1, d0, mkPosBlrData, xregSp64, t_step_simp, Reg64s.setRegOrSp,
        Reg64s.setRegOrSp64, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base,
        Reg64s.setXReg, Reg64s.getXReg]
      have h9 : { toBitVec := nvBaseArm.toUInt64.toBitVec.take RegWidth.W64.bits +
          BitVec.ofInt RegWidth.W64.bits (Int64.toInt 0) : UInt64 } = nvBaseArm.toUInt64 := by
        unfold nvBaseArm; decide
      have hpc20 : nvBaseArm + Int64.ofNat 16 + Int64.ofNat 4 = nvBaseArm + Int64.ofNat 20 := by
        unfold nvBaseArm; decide
      try rw [h9, hpc20])
  have hs7 : ∃ tr, byteStepCT posBlrImg.image nvBaseArm ⟨d3, nvBaseArm + Int64.ofNat 20⟩ tr
      ⟨d4, nvBaseArm + Int64.ofNat 0⟩ ∧ tr ≠ [] :=
    posBlr_step_det (k := 7) (off := 20) (by decide) rfl rfl rfl (by
      simp only [d3, d4, d2, d1, d0, mkPosBlrData, xreg64, t_step_simp, Reg64s.setRegOrZr,
        Reg64s.setRegOrZr64, Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base,
        Reg64s.setXReg, Reg64s.getXReg]
      have hlr :
          ({ toBitVec := BitVec.ofInt 64 (nvBaseArm + Int64.ofNat 20 + Int64.ofNat 4).toInt } :
            UInt64) = (nvBaseArm + Int64.ofNat 24).toUInt64 := by unfold nvBaseArm; decide
      have htgt : Int64.ofInt (nvBaseArm.toUInt64.toBitVec.take RegWidth.W64.bits).signed =
          nvBaseArm + Int64.ofNat 0 := by unfold nvBaseArm; decide
      rw [hlr, htgt])
  have hs1 : ∃ tr, byteStepCT posBlrImg.image nvBaseArm ⟨d4, nvBaseArm + Int64.ofNat 0⟩ tr
      ⟨d5, nvBaseArm + Int64.ofNat 4⟩ ∧ tr ≠ [] :=
    posBlr_step_det (k := 1) (off := 0) (by decide) rfl rfl rfl (by
      simp only [d4, d5, d3, d2, d1, d0, mkPosBlrData, xregSp64, t_step_simp,
        Reg64s.setRegOrSp, Reg64s.setRegOrSp64, Reg64s.getRegOrSp, Reg64s.getRegOrSp64,
        RegOrSp.base, Reg64s.setXReg, Reg64s.getXReg]
      have htake : x.take RegWidth.W64.bits = x := by
        exact BitVec.eq_of_toNat_eq (by simp [BitVec.take, RegWidth.bits])
      have h7 : BitVec.ofInt RegWidth.W64.bits (Int64.toInt 7) = 7#64 := rfl
      have hpc4 : nvBaseArm + Int64.ofNat 0 + Int64.ofNat 4 = nvBaseArm + Int64.ofNat 4 := by
        unfold nvBaseArm; decide
      rw [htake, h7, hpc4])
  have hs2 : ∃ tr, byteStepCT posBlrImg.image nvBaseArm ⟨d5, nvBaseArm + Int64.ofNat 4⟩ tr
      ⟨d5, nvBaseArm + Int64.ofNat 24⟩ ∧ tr ≠ [] :=
    posBlr_step_det (k := 2) (off := 4) (by decide) rfl rfl rfl (by
      simp only [d5, d4, d3, d2, d1, d0, mkPosBlrData, xreg64, t_step_simp, Reg64s.getXReg]
      exact congrArg (Kraken.MachineState.mk _) (by unfold nvBaseArm; decide))
  have hs8 : ∃ tr, byteStepCT posBlrImg.image nvBaseArm ⟨d5, nvBaseArm + Int64.ofNat 24⟩ tr
      ⟨d6, nvBaseArm + Int64.ofNat 28⟩ ∧ tr ≠ [] :=
    posBlr_step_det (k := 8) (off := 24) (by decide) rfl rfl rfl (by
      simp only [d5, d6, d4, d3, d2, d1, d0, m2, mkPosBlrData, spZeroAddr, xsp64, xreg64,
        t_step_simp, Reg64s.getRegOrSp_sp64, hspMod, hsp0, Bool.false_eq_true, ↓reduceIte]
      have hsep : (Eq ((Int.toBytes 8 nvRaArm.toBitVec.toInt).At (nvSpArm - 16#64)) ⋆ emp)
          ((Int.toBytes 8 nvRaArm.toBitVec.toInt).At (nvSpArm - 16#64)) := by simp [sep_emp]
      rw [load_All_of_sep _ (nvSpArm - 16#64) .W64 _ _ (Int.toBytes 8 nvRaArm.toBitVec.toInt) emp
        hsep (Int.toBytes_length _ _), BitVec.ofInt_ofBytes_toBytes 64 8 rfl nvRaArm.toBitVec]
      simp only [Kraken.Effects.All, Reg64s.setXReg]
      have hpc28 : nvBaseArm + Int64.ofNat 24 + Int64.ofNat 4 = nvBaseArm + Int64.ofNat 28 := by
        unfold nvBaseArm; decide
      have hswRa : UInt64.ofBitVec (BitVec.setWidth 64 nvRaArm.toBitVec) = nvRaArm.toUInt64 := by
        unfold nvRaArm; decide
      rw [hpc28, hswRa])
  have hs9 : ∃ tr, byteStepCT posBlrImg.image nvBaseArm ⟨d6, nvBaseArm + Int64.ofNat 28⟩ tr
      ⟨d7, nvBaseArm + Int64.ofNat 32⟩ ∧ tr ≠ [] :=
    posBlr_step_det (k := 9) (off := 28) (by decide) rfl rfl rfl (by
      simp only [d6, d7, d5, d4, d3, d2, d1, d0, mkPosBlrData, xsp64, nvSpArm, t_step_simp,
        Reg64s.setRegOrSp_sp64, Reg64s.getRegOrSp_sp64]
      exact congrArg (Kraken.MachineState.mk _) (by unfold nvBaseArm; decide))
  have hs10 : ∃ tr, byteStepCT posBlrImg.image nvBaseArm ⟨d7, nvBaseArm + Int64.ofNat 32⟩ tr
      ⟨d7, nvRaArm⟩ ∧ tr ≠ [] :=
    posBlr_step_det (k := 10) (off := 32) (by decide) rfl rfl rfl (by
      simp only [d7, d6, d5, d4, d3, d2, d1, d0, mkPosBlrData, xreg64, t_step_simp, Reg64s.getXReg]
      exact congrArg (Kraken.MachineState.mk _) (by unfold nvRaArm; decide))
  obtain ⟨t4, h4, hne4⟩ := hs4
  obtain ⟨t5, h5, _⟩ := hs5
  obtain ⟨t6, h6, _⟩ := hs6
  obtain ⟨t7, h7, _⟩ := hs7
  obtain ⟨t1, h1, _⟩ := hs1
  obtain ⟨t2, h2, _⟩ := hs2
  obtain ⟨t8, h8, _⟩ := hs8
  obtain ⟨t9, h9, _⟩ := hs9
  obtain ⟨t10, h10, _⟩ := hs10
  have hind7 : IndTargetStepValid arm64CtCheckCfg arm64CtCheckOps posBlrHost posBlrProgArm64 []
      [calleeSpecArm64, callerSpecArm64] ⟨d3, nvBaseArm + Int64.ofNat 20⟩
      ⟨d4, nvBaseArm + Int64.ofNat 0⟩ := by
    intro fn hfn _ _ _ _ _ _ _ _ hne
    rcases List.mem_cons.mp hfn with rfl | hfn'
    · exact absurd rfl hne
    · rcases List.mem_cons.mp hfn' with rfl | hnil
      · exact ⟨"callee", List.mem_cons_self, posBlr_label_callee.symm⟩
      · cases hnil
  have hsteps : StepsCTInd arm64CtCheckCfg arm64CtCheckOps posBlrImg.image nvBaseArm posBlrHost
      posBlrProgArm64 [] [calleeSpecArm64, callerSpecArm64] nvRaArm
      ⟨d0, nvBaseArm + Int64.ofNat 8⟩
      (t4 ++ (t5 ++ (t6 ++ (t7 ++ (t1 ++ (t2 ++ (t8 ++ (t9 ++ (t10 ++ [])))))))))
      ⟨d7, nvRaArm⟩ :=
    .step (posBlr_pc_ne_ra (by decide)) ⟨h4, posBlr_indValid_nonBlr rfl (by decide) (by decide)⟩ <|
    .step (posBlr_pc_ne_ra (by decide)) ⟨h5, posBlr_indValid_nonBlr rfl (by decide) (by decide)⟩ <|
    .step (posBlr_pc_ne_ra (by decide)) ⟨h6, posBlr_indValid_nonBlr rfl (by decide) (by decide)⟩ <|
    .step (posBlr_pc_ne_ra (by decide)) ⟨h7, hind7⟩ <|
    .step (posBlr_pc_ne_ra (by decide)) ⟨h1, posBlr_indValid_nonBlr rfl (by decide) (by decide)⟩ <|
    .step (posBlr_pc_ne_ra (by decide)) ⟨h2, posBlr_indValid_nonBlr rfl (by decide) (by decide)⟩ <|
    .step (posBlr_pc_ne_ra (by decide)) ⟨h8, posBlr_indValid_nonBlr rfl (by decide) (by decide)⟩ <|
    .step (posBlr_pc_ne_ra (by decide)) ⟨h9, posBlr_indValid_nonBlr rfl (by decide) (by decide)⟩ <|
    .step (posBlr_pc_ne_ra (by decide)) ⟨h10, posBlr_indValid_nonBlr rfl (by decide) (by decide)⟩ <|
    .refl rfl
  exact ⟨_, ⟨d7, nvRaArm⟩, hsteps, List.append_ne_nil_of_left_ne_nil hne4 _⟩

/-- Concrete non-vacuity witness for `arm64_byteSem_constantTime_of_ctCheckInd_prefix` (`<= std3`):
exhibits the kernel-verified AArch64 image `posBlrImg` and two 9-step executions on distinct
secret `X0` values (`10#64 ≠ 20#64`) with identical non-empty leakage traces
(`tr₁ = tr₂ ∧ tr₁ ≠ []`). -/
theorem arm64_indCall_nonvacuous :
    ∃ (img : CodeImage) (baseAddr ra : Int64) (h : _root_.Host) (sp₀ : BitVec 64)
      (off : Nat)
      (s₁ s₂ : MachineData) (st₁' st₂' : MachineState) (tr₁ tr₂ : LeakTrace),
      posBlrProgArm64 <+: h.prog ∧
      Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h ∧
      img.text.size < 2 ^ 63 ∧
      noLitAddrProg h.prog = true ∧
      RaOutsideImage baseAddr img.text.size ra ∧
      img.entry? "caller" = some off ∧
      ctCheckProgInd [] [calleeSpecArm64, callerSpecArm64] posBlrProgArm64 = true ∧
      CtLowEq sp₀ [] ra callerSpecArm64.entryEnv s₁ s₂ ∧
      s₁.regs.getXReg .X0 ≠ s₂.regs.getXReg .X0 ∧
      StepsCTInd arm64CtCheckCfg arm64CtCheckOps img baseAddr h posBlrProgArm64 []
        [calleeSpecArm64, callerSpecArm64] ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁' ∧
      ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂' ∧
      tr₁ = tr₂ ∧ tr₁ ≠ [] := by
  obtain ⟨tr₁, st₁', hs1, hne1⟩ := posBlr_run 10#64
  obtain ⟨tr₂, st₂', hs2, _⟩ := posBlr_run 20#64
  have hlow : CtLowEq nvSpArm [] nvRaArm callerSpecArm64.entryEnv
      (mkPosBlrData 10#64) (mkPosBlrData 20#64) := by
    refine ⟨fun r => ?_, ?_, (fun hp => by cases hp), (fun _ => Iff.rfl),
      (fun _ hp => by cases hp)⟩
    · cases r <;> first | trivial | rfl | exact ⟨rfl, rfl⟩
    · dsimp only [callerSpecArm64, entrySecX0PubX1, TaintVal, mkPosBlrData]
      exact ⟨by simp [nvSpArm], by simp [nvSpArm]⟩
  have hpref : posBlrProgArm64 <+: posBlrHost.prog := ⟨posBlrImg.poolTail, posBlr_hprog.symm⟩
  have hraOut : RaOutsideImage nvBaseArm posBlrImg.image.text.size nvRaArm :=
    Or.inl (by rw [nvBaseArm_nat]; decide)
  have htr : tr₁ = tr₂ :=
    arm64_byteSem_constantTime_of_ctCheckInd_prefix (scrBufs := [])
      hpref posBlr_hload posBlrImg_ok.size_lt posBlr_hnoHost hraOut (fun _ hi => nomatch hi)
      posBlr_ctCheck (List.mem_cons_of_mem _ List.mem_cons_self) posBlr_entry_caller hlow
      hs1 hs2.toStepsCT
  have hsec : (mkPosBlrData 10#64).regs.getXReg .X0 ≠
      (mkPosBlrData 20#64).regs.getXReg .X0 := by
    unfold mkPosBlrData Reg64s.getXReg; decide
  exact ⟨posBlrImg.image, nvBaseArm, nvRaArm, posBlrHost, nvSpArm, 8,
    mkPosBlrData 10#64, mkPosBlrData 20#64, st₁', st₂', tr₁, tr₂,
    hpref, posBlr_hload, posBlrImg_ok.size_lt, posBlr_hnoHost, hraOut, posBlr_entry_caller,
    posBlr_ctCheck, hlow, hsec, hs1, hs2.toStepsCT, htr, hne1⟩
#assert_std3 arm64_indCall_nonvacuous

end LeanQbeTest.T.NativeCtCallIndArm64NonVacTest
