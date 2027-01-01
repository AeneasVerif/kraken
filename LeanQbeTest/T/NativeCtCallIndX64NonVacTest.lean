/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.CtTrace
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 Native CT Indirect Call Non-Vacuity Witness (`NativeCtCallIndX64NonVacTest`)

Arch-isolated x86-64 leaf test (`0` Arm64 imports, `<= std3`) proving non-vacuity of
`x64_byteSem_constantTime_of_ctCheckInd_prefix` (`StepsCTInd` + `IndTargetStepValid`):
constructs the kernel-verified x86-64 `CodeImage` `posIndCallImg` (`x64_native_image`) and two
concrete 8-step executions on distinct secret `%rdi` values (`10#64 ≠ 20#64`) emitting identical
non-empty hardware `LeakTrace`s (`tr₁ = tr₂ ∧ tr₁ ≠ []`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NativeCtCallIndX64NonVacTest

open Kraken.X64
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native

private noncomputable def entrySecRdiPubRsi : CtEnv :=
  { gpr := fun | .rdi => .sec | .rsi => .pub | .rsp => .spRel 0 | _ => .pub
    zmm := fun _ => .sec
    flags := .sec
    slots := [(0, .retAddr)] }

private def x64Reg64 (r : Reg64) : RegOrMem .W64 :=
  .reg (.low r .W64)

private def posIndCallProgX64 : List X64Dir :=
  [ .label "callee"
  , .instr (.regular .W64 .W64 (.mov (x64Reg64 .rax) (.regOrMem (x64Reg64 .rdi))))
  , .instr (.regular .W64 .W64 (.add (x64Reg64 .rax) (.imm (.int64 7))))
  , .instr (.regular .W64 .W64 .ret)
  , .label "caller"
  , .instr (.regular .W64 .W64 (.sub (x64Reg64 .rsp) (.imm (.int64 8))))
  , .instr (.regular .W64 .W64 (.mov (x64Reg64 .rax) (.regOrMem (x64Reg64 .rsi))))
  , .instr (.regular .W64 .W64 (.call (.reg (.low .rax .W64))))
  , .instr (.regular .W64 .W64 (.add (x64Reg64 .rsp) (.imm (.int64 8))))
  , .instr (.regular .W64 .W64 .ret) ]

private noncomputable def calleeSpecX64 : CtFnSpec :=
  { name := "callee", entryEnv := entrySecRdiPubRsi, postEnv := CtEnv.sysvPostEnv,
    inv := [], frameBound := 16, indTargets := [] }

private noncomputable def callerSpecX64 : CtFnSpec :=
  { name := "caller", entryEnv := entrySecRdiPubRsi, postEnv := CtEnv.sysvPostEnv,
    inv := [], frameBound := 64, indTargets := ["callee"] }

private theorem posIndCall_ctCheck :
    ctCheckProgInd [] [calleeSpecX64, callerSpecX64] posIndCallProgX64 = true := by
  t_kernel_rfl

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image posIndCallImg := posIndCallProgX64 exports ["callee", "caller"]

private def nvBaseX64 : Int64 := Int64.ofNat (2 ^ 63)
private def nvRaX64 : Int64 := 0x1234
private def nvSpX64 : BitVec 64 := 0x20008#64

private theorem nvBaseX64_nat : nvBaseX64.toUInt64.toNat = 2 ^ 63 := by
  change (Int64.ofNat (2 ^ 63)).toBitVec.toNat = 2 ^ 63
  rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]

private theorem posIndCallImg_ok : ImageOk posIndCallImg ["callee", "caller"] :=
  ImageOk.of_checkValidNat posIndCallImg.valid

private theorem posIndCall_hfit :
    nvBaseX64.toUInt64.toNat + posIndCallImg.text.size < 2 ^ 64 := by
  have hsz := posIndCallImg_ok.size_lt; rw [nvBaseX64_nat]; omega

private theorem posIndCall_hno : noBareRelLabelProg posIndCallProgX64 = true := by t_kernel_rfl

@[instance_reducible] private noncomputable def posIndCallHost : _root_.Host :=
  posIndCallImg.hostOf nvBaseX64

private theorem posIndCall_loaded :
    posIndCallHost.prog = posIndCallProgX64 ∧
    posIndCallHost.layout.toSpec =
      LeanQbe.T.Amd64.AsmV2.mkX64V2Layout {} posIndCallProgX64 nvBaseX64 ∧
    LeanQbe.T.Amd64.AsmV2.NativeBridge.X64V2CodeLoaded
      LeanQbe.T.Amd64.AsmV2.XedKrakenDecodeRel posIndCallImg nvBaseX64 posIndCallHost :=
  LeanQbe.T.Amd64.AsmV2.ImageCheck.checkImage_loaded posIndCallImg.check nvBaseX64 posIndCall_hfit

private theorem posIndCall_hprog : posIndCallHost.prog = posIndCallProgX64 :=
  posIndCall_loaded.1

private theorem posIndCall_hload :
    LeanQbe.T.Amd64.AsmV2.NativeBridge.X64V2CodeLoaded
      LeanQbe.T.Amd64.AsmV2.XedKrakenDecodeRel posIndCallImg nvBaseX64 posIndCallHost :=
  posIndCall_loaded.2.2

private theorem posIndCall_hnoHost : noBareRelLabelProg posIndCallHost.prog = true := by
  rw [posIndCall_hprog]; exact posIndCall_hno

private theorem posIndCall_entry_caller :
    ∃ off, posIndCallImg.entry? "caller" = some off ∧ off < posIndCallImg.text.size :=
  posIndCallImg_ok.entry_ok "caller" (by decide)

private noncomputable def posIndCallOff : Nat := posIndCall_entry_caller.choose

private theorem posIndCall_label_callee :
    x64CtCheckOps.labelOf posIndCallHost "callee" = @Host.addrOf posIndCallHost 1 := by
  letI : _root_.Host := posIndCallHost
  change Kraken.Labels.label! "callee" = @Host.addrOf posIndCallHost 1
  have hpk : posIndCallHost.prog[0]? = some (.label "callee") := by rw [posIndCall_hprog]; rfl
  rw [@Host.label!_eq_addrOf_of_unique posIndCallHost posIndCall_hload.labels_unique "callee" 0 hpk]
  exact (addrOf_succ_label_of_exe (@Host.exe_getElem? posIndCallHost) hpk).symm

private theorem posIndCall_caller_entry_addr :
    nvBaseX64 + Int64.ofNat posIndCallOff = @Host.addrOf posIndCallHost 5 := by
  letI : _root_.Host := posIndCallHost
  have hpk : posIndCallHost.prog[4]? = some (.label "caller") := by rw [posIndCall_hprog]; rfl
  have hlbl := (posIndCall_hload.entry_label_eq posIndCall_entry_caller.choose_spec.1).1
  unfold posIndCallOff
  rw [← hlbl,
    @Host.label!_eq_addrOf_of_unique posIndCallHost posIndCall_hload.labels_unique "caller" 4 hpk]
  exact (addrOf_succ_label_of_exe (@Host.exe_getElem? posIndCallHost) hpk).symm

private theorem posIndCall_addrOf_eq (k : Nat) :
    @Host.addrOf posIndCallHost k = nvBaseX64 +
      Int64.ofNat (((LeanQbe.T.Amd64.AsmV2.mkX64V2Layout {} posIndCallProgX64 nvBaseX64).apply
        posIndCallProgX64).sizeBefore k) := by
  change posIndCallHost.layout.start +
    Int64.ofNat ((posIndCallHost.layout.toSpec.apply posIndCallHost.prog).sizeBefore k) = _
  rw [posIndCall_hload.layout_start, posIndCall_loaded.2.1, posIndCall_hprog]

private theorem posIndCall_addrOf_ne7 {k0 : Nat}
    (hk0 : k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 5 ∨ k0 = 6 ∨ k0 = 8 ∨ k0 = 9) :
    @Host.addrOf posIndCallHost k0 ≠ @Host.addrOf posIndCallHost 7 := by
  rw [posIndCall_addrOf_eq k0, posIndCall_addrOf_eq 7]
  intro heq
  have hnat := congrArg (fun x : Int64 => x.toUInt64.toNat) heq
  have hadd : ∀ n < 100, (nvBaseX64 + Int64.ofNat n).toUInt64.toNat = 2 ^ 63 + n := fun n hn => by
    change (nvBaseX64.toBitVec + (Int64.ofNat n).toBitVec).toNat = 2 ^ 63 + n
    have hb : nvBaseX64.toBitVec.toNat = 2 ^ 63 := nvBaseX64_nat
    rw [BitVec.toNat_add, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, hb]; omega
  have hcheck : ∀ k, k < 10 →
      (((LeanQbe.T.Amd64.AsmV2.mkX64V2Layout {} posIndCallProgX64 nvBaseX64).apply
          posIndCallProgX64).sizeBefore k < 100) ∧
      (k ≠ 7 →
        ((LeanQbe.T.Amd64.AsmV2.mkX64V2Layout {} posIndCallProgX64 nvBaseX64).apply
          posIndCallProgX64).sizeBefore k ≠
        ((LeanQbe.T.Amd64.AsmV2.mkX64V2Layout {} posIndCallProgX64 nvBaseX64).apply
          posIndCallProgX64).sizeBefore 7) := by
    intro k hk
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
      exact ⟨by decide, fun hne => by first | exact absurd rfl hne | decide⟩
  have h7lt := (hcheck 7 (by decide)).1
  have hklt : k0 < 10 ∧ k0 ≠ 7 := by
    rcases hk0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hk1 := (hcheck k0 hklt.1).1
  have hne := (hcheck k0 hklt.1).2 hklt.2
  rw [hadd _ hk1, hadd _ h7lt] at hnat
  omega

private theorem posIndCall_indValid_nonCall {st st' : MachineState} {k0 : Nat}
    (hpc : st.pc = @Host.addrOf posIndCallHost k0)
    (hk0 : k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 5 ∨ k0 = 6 ∨ k0 = 8 ∨ k0 = 9) :
    IndTargetStepValid x64CtCheckCfg x64CtCheckOps posIndCallHost posIndCallProgX64 []
      [calleeSpecX64, callerSpecX64] st st' := by
  intro _ _ k ins env spOff envBefore hpk hpcK hci _
  have hklt : k < 10 := (List.getElem?_eq_some_iff.mp hpk).1
  match k, hklt with
  | 0, _ | 4, _ => simp [posIndCallProgX64] at hpk
  | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 8, _ | 9, _ =>
    simp only [posIndCallProgX64, x64Reg64, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Kraken.Directive.instr.injEq] at hpk
    subst hpk
    simp only [ctCheckInstr, ctCheckOp, ctCheckAdd, ctCheckSub] at hci
    all_goals (try repeat (rcases hci with ⟨_, _, hci⟩))
    all_goals (try split at hci <;> cases hci)
    all_goals (try cases hci)
  | 7, _ =>
    exact absurd (hpc.symm.trans hpcK) (posIndCall_addrOf_ne7 hk0)

private theorem posIndCall_addrOf_succ {k : Nat} {ins : Kraken.X64.Instr}
    (hpk0 : posIndCallProgX64[k]? = some (.instr ins)) :
    @Host.addrOf posIndCallHost (k + 1) =
      @Host.addrOf posIndCallHost k + Int64.ofNat (posIndCallHost.layout.size k) := by
  have hpk : posIndCallHost.prog[k]? = some (.instr ins) := by rw [posIndCall_hprog]; exact hpk0
  have hcProg : (Kraken.Executable.program (@Host.exe posIndCallHost))[k]? =
      some { directive := .instr ins, size := posIndCallHost.layout.size k } := by
    have := @Host.exe_getElem? posIndCallHost k; rw [hpk] at this; exact this
  exact Kraken.Executable.addrOf_succ (@Host.exe posIndCallHost) hcProg

private theorem posIndCall_step_all {k : Nat} {ins : Kraken.X64.Instr} {st : MachineState}
    {P : MachineState → Prop}
    (hpk0 : posIndCallProgX64[k]? = some (.instr ins))
    (hpc : st.pc = @Host.addrOf posIndCallHost k)
    (hall : (@Kraken.X64.Instr.interp (Kraken.Executable.labels (@Host.exe posIndCallHost))
      ins st.data
      ⟨st.pc, st.pc + Int64.ofNat (posIndCallHost.layout.size k)⟩
      (fun data' => .done ⟨data', st.pc + Int64.ofNat (posIndCallHost.layout.size k)⟩)
      (fun tgt data' => .done ⟨data', tgt⟩)).All P) :
    ∃ tr st', byteStepCT posIndCallImg nvBaseX64 st tr st' ∧ P st' ∧ tr ≠ [] := by
  have hpk : posIndCallHost.prog[k]? = some (.instr ins) := by rw [posIndCall_hprog]; exact hpk0
  have hstep1 : byteStep1 posIndCallImg nvBaseX64 st P := by
    unfold byteStep1
    rw [stepB_eq_instr_interp_of_loaded posIndCall_hload posIndCall_hnoHost hpk hpc]
    exact hall
  obtain ⟨tr, st', hct, hp⟩ := byteStepCT_exists hstep1
  exact ⟨tr, st', hct, hp, effectsTrace_ne_nil _ hct⟩

private theorem posIndCall_pc_ne_ra {k : Nat} {ins : Kraken.X64.Instr}
    (hpk0 : posIndCallProgX64[k]? = some (.instr ins)) :
    @Host.addrOf posIndCallHost k ≠ nvRaX64 := by
  have hpk : posIndCallHost.prog[k]? = some (.instr ins) := by rw [posIndCall_hprog]; exact hpk0
  have hklt : k < posIndCallHost.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
  have hdk : posIndCallHost.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
  rcases posIndCall_hload.refines_prog with ⟨htot, _, href⟩
  have hrefK := href k hklt; simp only [hdk] at hrefK
  have hszEq : posIndCallHost.layout.size k = posIndCallHost.layout.toSpec.size (.instr ins) k := by
    unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
  have hprogLen : (Kraken.Executable.program (@Host.exe posIndCallHost)).length =
      posIndCallHost.prog.length := by simp [Host.exe, Kraken.Layout.apply]
  have hcProg : (Kraken.Executable.program (@Host.exe posIndCallHost))[k]? =
      some { directive := .instr ins, size := posIndCallHost.layout.size k } := by
    have := @Host.exe_getElem? posIndCallHost k; rwa [hpk] at this
  exact addrOf_ne_ra_of_pos_dir posIndCall_hload.layout_start posIndCall_hload.fits_addr
    (by rw [hprogLen]; exact htot.symm) (Or.inl (by rw [nvBaseX64_nat]; decide)) hcProg
    (by have := hrefK.1; omega)

private def nvInitMemX64 : Mem 64 :=
  (Int.toBytes 8 0 ++ Int.toBytes 8 0 ++ Int.toBytes 8 nvRaX64.toBitVec.toInt).At (nvSpX64 - 16#64)

private noncomputable def mkPosIndCallData (x : BitVec 64) : MachineData :=
  { regs :=
      { rsp := UInt64.ofBitVec nvSpX64
        rdi := UInt64.ofBitVec x
        rsi := (@Host.addrOf posIndCallHost 1).toUInt64 }
    zmms := {}
    dmem := nvInitMemX64 }

private theorem nvInitMemX64_split :
    (cell64 (nvSpX64 - 16#64) 0#64 ⋆
      (cell64 (nvSpX64 - 8#64) 0#64 ⋆ cell64 nvSpX64 nvRaX64.toBitVec)) nvInitMemX64 := by
  have h1 : (Eq ((Int.toBytes 8 0).At (nvSpX64 - 16#64)) ⋆
      Eq ((Int.toBytes 8 0 ++ Int.toBytes 8 nvRaX64.toBitVec.toInt).At (nvSpX64 - 8#64)))
      nvInitMemX64 := by
    unfold nvInitMemX64
    rw [List.append_assoc,
      show (nvSpX64 - 8#64) = (nvSpX64 - 16#64) + BitVec.ofNat 64 (Int.toBytes 8 0).length by
        rw [Int.toBytes_length]; unfold nvSpX64; decide]
    rw [← Mem.At_append_sep (Int.toBytes 8 0) _ (nvSpX64 - 16#64)
      (by simp [Int.toBytes_length])]
  have h2 : Eq ((Int.toBytes 8 0 ++ Int.toBytes 8 nvRaX64.toBitVec.toInt).At (nvSpX64 - 8#64)) =
      (Eq ((Int.toBytes 8 0).At (nvSpX64 - 8#64)) ⋆
        Eq ((Int.toBytes 8 nvRaX64.toBitVec.toInt).At nvSpX64)) := by
    rw [show nvSpX64 = (nvSpX64 - 8#64) + BitVec.ofNat 64 (Int.toBytes 8 0).length by
      rw [Int.toBytes_length]; unfold nvSpX64; decide]
    exact Mem.At_append_sep (Int.toBytes 8 0) _ (nvSpX64 - 8#64) (by simp [Int.toBytes_length])
  rw [h2] at h1
  simpa [cell64] using h1

private theorem posIndCall_run (x : BitVec 64) :
    ∃ (tr : LeakTrace) (st' : MachineState),
      StepsCTInd x64CtCheckCfg x64CtCheckOps posIndCallImg nvBaseX64 posIndCallHost
        posIndCallProgX64 [] [calleeSpecX64, callerSpecX64] nvRaX64
        ⟨mkPosIndCallData x, nvBaseX64 + Int64.ofNat posIndCallOff⟩ tr st' ∧
      tr ≠ [] := by
  let d0 := mkPosIndCallData x
  let hnext := fun (k : Nat) (ins : Kraken.X64.Instr)
      (hpk : posIndCallProgX64[k]? = some (.instr ins)) =>
    (posIndCall_addrOf_succ hpk).symm
  -- k = 5: sub rsp, 8
  obtain ⟨t5, st5, h5, ⟨h5pc, h5rsp, h5rdi, h5rsi, h5mem⟩, hne5⟩ :=
    posIndCall_step_all (k := 5) (st := ⟨d0, @Host.addrOf posIndCallHost 5⟩)
      (P := fun s' => s'.pc = @Host.addrOf posIndCallHost 6 ∧
        s'.data.regs.get64 .rsp = nvSpX64 - 8#64 ∧
        s'.data.regs.get64 .rdi = x ∧
        s'.data.regs.get64 .rsi = (@Host.addrOf posIndCallHost 1).toBitVec ∧
        s'.data.dmem = nvInitMemX64) rfl rfl (by
      simp [d0, mkPosIndCallData, x64Reg64, t_step_simp, hnext 5 _ rfl,
        Reg64s.get64, Reg64s.set64, nvSpX64])
  -- k = 6: mov rax, rsi
  obtain ⟨t6, st6, h6, ⟨h6pc, h6rsp, h6rdi, h6rax, h6mem⟩, _⟩ :=
    posIndCall_step_all (k := 6) (st := st5)
      (P := fun s' => s'.pc = @Host.addrOf posIndCallHost 7 ∧
        s'.data.regs.get64 .rsp = nvSpX64 - 8#64 ∧
        s'.data.regs.get64 .rdi = x ∧
        s'.data.regs.get64 .rax = (@Host.addrOf posIndCallHost 1).toBitVec ∧
        s'.data.dmem = nvInitMemX64) rfl h5pc (by
      simp only [x64Reg64, t_step_simp, h5pc, hnext 6 _ rfl, h5mem, Reg64s.get64_set64]
      exact ⟨trivial, h5rsp, h5rdi, h5rsi, trivial⟩)
  -- k = 7: call *%rax
  let retAddr7 : BitVec 64 := (@Host.addrOf posIndCallHost 8).toBitVec
  obtain ⟨t7, st7, h7, ⟨h7pc, h7rsp, h7rdi, h7mem⟩, _⟩ :=
    posIndCall_step_all (k := 7) (st := st6)
      (P := fun s' => s'.pc = @Host.addrOf posIndCallHost 1 ∧
        s'.data.regs.get64 .rsp = nvSpX64 - 16#64 ∧
        s'.data.regs.get64 .rdi = x ∧
        (cell64 (nvSpX64 - 16#64) retAddr7 ⋆
          (cell64 (nvSpX64 - 8#64) 0#64 ⋆ cell64 nvSpX64 nvRaX64.toBitVec)) s'.data.dmem)
      rfl h6pc (by
      simp only [t_step_simp, Width.bytesv, Width.bytes, Width.bits, h6pc, hnext 7 _ rfl,
        h6rsp, h6rax]
      have hsub16 : nvSpX64 - 8#64 - 8#64 = nvSpX64 - 16#64 := by unfold nvSpX64; decide
      rw [hsub16]
      have hmem6 : (Eq ((Int.toBytes 8 0).At (nvSpX64 - 16#64)) ⋆
          (cell64 (nvSpX64 - 8#64) 0#64 ⋆ cell64 nvSpX64 nvRaX64.toBitVec)) st6.data.dmem := by
        rw [h6mem]; exact nvInitMemX64_split
      rw [store_All_of_sep { st6.data with regs := st6.data.regs.set64 .rsp (nvSpX64 - 16#64) }
        (nvSpX64 - 16#64) .W64 _ _ _ (Int.toBytes 8 0)
        (cell64 (nvSpX64 - 8#64) 0#64 ⋆ cell64 nvSpX64 nvRaX64.toBitVec) hmem6
        (Int.toBytes_length _ _)]
      refine ⟨Int64.ofBitVec_toBitVec _, rfl, ?_, ?_⟩
      · simpa [Reg64s.get64_set64] using h6rdi
      · exact Mem.storeInt_sep (nvSpX64 - 16#64) 8 (Int.toBytes 8 0) _ st6.data.dmem
          ⟨hmem6, Int.toBytes_length _ _⟩ retAddr7.toInt)
  -- k = 1: mov rax, rdi
  obtain ⟨t1, st1, h1, ⟨h1pc, h1rsp, h1rax, h1mem⟩, _⟩ :=
    posIndCall_step_all (k := 1) (st := st7)
      (P := fun s' => s'.pc = @Host.addrOf posIndCallHost 2 ∧
        s'.data.regs.get64 .rsp = nvSpX64 - 16#64 ∧
        s'.data.regs.get64 .rax = x ∧
        (cell64 (nvSpX64 - 16#64) retAddr7 ⋆
          (cell64 (nvSpX64 - 8#64) 0#64 ⋆ cell64 nvSpX64 nvRaX64.toBitVec)) s'.data.dmem)
      rfl h7pc (by
      simp only [x64Reg64, t_step_simp, h7pc, hnext 1 _ rfl, Reg64s.get64_set64]
      exact ⟨trivial, h7rsp, h7rdi, h7mem⟩)
  -- k = 2: add rax, 7
  obtain ⟨t2, st2, h2, ⟨h2pc, h2rsp, h2mem⟩, _⟩ :=
    posIndCall_step_all (k := 2) (st := st1)
      (P := fun s' => s'.pc = @Host.addrOf posIndCallHost 3 ∧
        s'.data.regs.get64 .rsp = nvSpX64 - 16#64 ∧
        (cell64 (nvSpX64 - 16#64) retAddr7 ⋆
          (cell64 (nvSpX64 - 8#64) 0#64 ⋆ cell64 nvSpX64 nvRaX64.toBitVec)) s'.data.dmem)
      rfl h1pc (by
      simp only [x64Reg64, t_step_simp, h1pc, hnext 2 _ rfl, Reg64s.get64_set64]
      exact ⟨trivial, h1rsp, h1mem⟩)
  -- k = 3: ret (returns to @Host.addrOf posIndCallHost 8)
  obtain ⟨t3, st3, h3, ⟨h3pc, h3rsp, h3mem⟩, _⟩ :=
    posIndCall_step_all (k := 3) (st := st2)
      (P := fun s' => s'.pc = @Host.addrOf posIndCallHost 8 ∧
        s'.data.regs.get64 .rsp = nvSpX64 - 8#64 ∧
        (cell64 (nvSpX64 - 16#64) retAddr7 ⋆
          (cell64 (nvSpX64 - 8#64) 0#64 ⋆ cell64 nvSpX64 nvRaX64.toBitVec)) s'.data.dmem)
      rfl h2pc (by
      simp only [t_step_simp, h2rsp]
      rw [load_All_of_sep _ (nvSpX64 - 16#64) .W64 _ _ (Int.toBytes 8 retAddr7.toInt)
        (cell64 (nvSpX64 - 8#64) 0#64 ⋆ cell64 nvSpX64 nvRaX64.toBitVec) h2mem
        (Int.toBytes_length _ _), BitVec.ofInt_ofBytes_toBytes 64 8 rfl retAddr7]
      refine ⟨Int64.ofBitVec_toBitVec _, ?_, h2mem⟩
      simp [Reg64s.get64, Reg64s.set64, nvSpX64])
  -- k = 8: add rsp, 8
  obtain ⟨t8, st8, h8, ⟨h8pc, h8rsp, h8mem⟩, _⟩ :=
    posIndCall_step_all (k := 8) (st := st3)
      (P := fun s' => s'.pc = @Host.addrOf posIndCallHost 9 ∧
        s'.data.regs.get64 .rsp = nvSpX64 ∧
        (cell64 nvSpX64 nvRaX64.toBitVec ⋆
          (cell64 (nvSpX64 - 16#64) retAddr7 ⋆ cell64 (nvSpX64 - 8#64) 0#64)) s'.data.dmem)
      rfl h3pc (by
      simp only [x64Reg64, t_step_simp, h3pc, hnext 8 _ rfl, h3rsp, Reg64s.get64_set64]
      exact ⟨trivial, (by unfold nvSpX64; decide), sep_cast h3mem (by ac_rfl)⟩)
  -- k = 9: ret (returns to nvRaX64)
  obtain ⟨t9, st9, h9, h9pc, _⟩ :=
    posIndCall_step_all (k := 9) (st := st8) (P := fun s' => s'.pc = nvRaX64) rfl h8pc (by
      simp only [t_step_simp, h8rsp]
      rw [load_All_of_sep _ nvSpX64 .W64 _ _ (Int.toBytes 8 nvRaX64.toBitVec.toInt)
        (cell64 (nvSpX64 - 16#64) retAddr7 ⋆ cell64 (nvSpX64 - 8#64) 0#64) h8mem
        (Int.toBytes_length _ _), BitVec.ofInt_ofBytes_toBytes 64 8 rfl nvRaX64.toBitVec]
      exact Int64.ofBitVec_toBitVec _)
  have hind7 : IndTargetStepValid x64CtCheckCfg x64CtCheckOps posIndCallHost posIndCallProgX64 []
      [calleeSpecX64, callerSpecX64] st6 st7 := by
    intro fn hfn _ _ _ _ _ _ _ _ hne
    rcases List.mem_cons.mp hfn with rfl | hfn'
    · exact absurd rfl hne
    · rcases List.mem_cons.mp hfn' with rfl | hnil
      · exact ⟨"callee", List.mem_cons_self, h7pc.trans posIndCall_label_callee.symm⟩
      · cases hnil
  have hne6 : st5.pc ≠ nvRaX64 := by rw [h5pc]; exact posIndCall_pc_ne_ra (k := 6) rfl
  have hne7 : st6.pc ≠ nvRaX64 := by rw [h6pc]; exact posIndCall_pc_ne_ra (k := 7) rfl
  have hne1 : st7.pc ≠ nvRaX64 := by rw [h7pc]; exact posIndCall_pc_ne_ra (k := 1) rfl
  have hne2 : st1.pc ≠ nvRaX64 := by rw [h1pc]; exact posIndCall_pc_ne_ra (k := 2) rfl
  have hne3 : st2.pc ≠ nvRaX64 := by rw [h2pc]; exact posIndCall_pc_ne_ra (k := 3) rfl
  have hne8 : st3.pc ≠ nvRaX64 := by rw [h3pc]; exact posIndCall_pc_ne_ra (k := 8) rfl
  have hne9 : st8.pc ≠ nvRaX64 := by rw [h8pc]; exact posIndCall_pc_ne_ra (k := 9) rfl
  have hsteps : StepsCTInd x64CtCheckCfg x64CtCheckOps posIndCallImg nvBaseX64 posIndCallHost
      posIndCallProgX64 [] [calleeSpecX64, callerSpecX64] nvRaX64
      ⟨d0, @Host.addrOf posIndCallHost 5⟩
      (t5 ++ (t6 ++ (t7 ++ (t1 ++ (t2 ++ (t3 ++ (t8 ++ (t9 ++ [])))))))) st9 :=
    .step (posIndCall_pc_ne_ra (k := 5) rfl) ⟨h5, posIndCall_indValid_nonCall rfl (by simp)⟩ <|
    .step hne6 ⟨h6, posIndCall_indValid_nonCall h5pc (by simp)⟩ <|
    .step hne7 ⟨h7, hind7⟩ <|
    .step hne1 ⟨h1, posIndCall_indValid_nonCall h7pc (by simp)⟩ <|
    .step hne2 ⟨h2, posIndCall_indValid_nonCall h1pc (by simp)⟩ <|
    .step hne3 ⟨h3, posIndCall_indValid_nonCall h2pc (by simp)⟩ <|
    .step hne8 ⟨h8, posIndCall_indValid_nonCall h3pc (by simp)⟩ <|
    .step hne9 ⟨h9, posIndCall_indValid_nonCall h8pc (by simp)⟩ <|
    .refl h9pc
  rw [posIndCall_caller_entry_addr]
  exact ⟨_, st9, hsteps, List.append_ne_nil_of_left_ne_nil hne5 _⟩

/-- Concrete non-vacuity witness for `x64_byteSem_constantTime_of_ctCheckInd_prefix` (`<= std3`):
exhibits the kernel-verified x86-64 image `posIndCallImg` and two 8-step executions on distinct
secret `%rdi` values (`10#64 ≠ 20#64`) with identical non-empty leakage traces
(`tr₁ = tr₂ ∧ tr₁ ≠ []`). -/
theorem x64_indCall_nonvacuous :
    ∃ (img : CodeImage) (baseAddr ra : Int64) (h : _root_.Host) (sp₀ : BitVec 64) (off : Nat)
      (s₁ s₂ : MachineData) (st₁' st₂' : MachineState) (tr₁ tr₂ : LeakTrace),
      posIndCallProgX64 <+: h.prog ∧
      LeanQbe.T.Amd64.AsmV2.NativeBridge.X64V2CodeLoaded
        LeanQbe.T.Amd64.AsmV2.XedKrakenDecodeRel img baseAddr h ∧
      noBareRelLabelProg h.prog = true ∧
      RaOutsideImage baseAddr img.text.size ra ∧
      img.entry? "caller" = some off ∧
      ctCheckProgInd [] [calleeSpecX64, callerSpecX64] posIndCallProgX64 = true ∧
      CtLowEq sp₀ [] ra callerSpecX64.entryEnv s₁ s₂ ∧
      s₁.regs.get64 .rdi ≠ s₂.regs.get64 .rdi ∧
      StepsCTInd x64CtCheckCfg x64CtCheckOps img baseAddr h posIndCallProgX64 []
        [calleeSpecX64, callerSpecX64] ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁' ∧
      ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂' ∧
      tr₁ = tr₂ ∧ tr₁ ≠ [] := by
  obtain ⟨tr₁, st₁', hs1, hne1⟩ := posIndCall_run 10#64
  obtain ⟨tr₂, st₂', hs2, _⟩ := posIndCall_run 20#64
  have hlow : CtLowEq nvSpX64 [] nvRaX64 callerSpecX64.entryEnv
      (mkPosIndCallData 10#64) (mkPosIndCallData 20#64) := by
    refine ⟨fun r => ?_, (fun _ hp => by cases hp), (fun hp => by cases hp), (fun _ => Iff.rfl),
      fun off hp => ?_⟩
    · cases r <;>
        first | trivial | rfl | exact ⟨by simp [mkPosIndCallData], by simp [mkPosIndCallData]⟩
    · unfold CtEnv.lookupSlot callerSpecX64 entrySecRdiPubRsi at hp ⊢
      dsimp only [List.find?_cons] at hp ⊢
      by_cases h0 : (0 : Int64) == off
      · simp only [h0] at hp ⊢; have h0e := beq_iff_eq.mp h0; subst h0e
        have hcell : (Eq ((Int.toBytes 8 nvRaX64.toBitVec.toInt).At nvSpX64) ⋆
            (cell64 (nvSpX64 - 16#64) 0#64 ⋆ cell64 (nvSpX64 - 8#64) 0#64)) nvInitMemX64 :=
          sep_cast nvInitMemX64_split (by ac_rfl)
        have hload := Mem.loadInt_sep _ nvSpX64 8 _ nvInitMemX64 hcell (Int.toBytes_length _ _)
          (by decide)
        rw [Int64.toBitVec_zero, BitVec.add_zero]
        refine ⟨_, _, hload, hload, ?_⟩
        rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl nvRaX64.toBitVec]
        exact ⟨rfl, rfl⟩
      · simp only [h0, List.find?_nil] at hp; cases hp
  have hraOut : RaOutsideImage nvBaseX64 posIndCallImg.text.size nvRaX64 :=
    Or.inl (by rw [nvBaseX64_nat]; decide)
  have hpref : posIndCallProgX64 <+: posIndCallHost.prog := posIndCall_hprog ▸ List.prefix_refl _
  have hent : posIndCallImg.entry? "caller" = some posIndCallOff :=
    posIndCall_entry_caller.choose_spec.1
  have htr : tr₁ = tr₂ :=
    x64_byteSem_constantTime_of_ctCheckInd_prefix (scrBufs := [])
      hpref posIndCall_hload posIndCall_hnoHost hraOut (fun _ hi => nomatch hi)
      posIndCall_ctCheck (List.mem_cons_of_mem _ List.mem_cons_self) hent hlow hs1 hs2.toStepsCT
  have hsec : (mkPosIndCallData 10#64).regs.get64 .rdi ≠
      (mkPosIndCallData 20#64).regs.get64 .rdi := by
    simp [mkPosIndCallData, Reg64s.get64]
  exact ⟨posIndCallImg, nvBaseX64, nvRaX64, posIndCallHost, nvSpX64, posIndCallOff,
    mkPosIndCallData 10#64, mkPosIndCallData 20#64, st₁', st₂', tr₁, tr₂,
    hpref, posIndCall_hload, posIndCall_hnoHost, hraOut, hent, posIndCall_ctCheck,
    hlow, hsec, hs1, hs2.toStepsCT, htr, hne1⟩
#assert_std3 x64_indCall_nonvacuous

end LeanQbeTest.T.NativeCtCallIndX64NonVacTest
