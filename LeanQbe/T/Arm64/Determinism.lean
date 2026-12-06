/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.KissatAbi
public import LeanQbe.T.Arm64.KissatFidelity
public import LeanQbe.T.Arm64.BitblastPlanFidelity
public import LeanQbe.T.Examples.Kissat.DetReloc.Target
public import LeanQbe.T.Examples.Bitblast.DetReloc.Target
public import LeanQbe.T.Examples.Vibesat.DetReloc.Target
public import LeanQbe.T.Examples.Vibesat.Link.Arm64
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# AAPCS64 Arm64 Machine-Level Determinism Instantiations (`Arm64.Determinism`)

Thin ISA instantiations of Theorem B determinism over arbitrary `[hh : Host]`:
1. Kissat 4.0.4 (`454` fns, `Build.Arm64.Full.fullCert`): `kissat_solve_bytes_det_arm64` & 0-work.
2. Bitblast + Kissat (`518` fns, `KLinked.kbCert`): `bv_solve_bytes_det_arm64` & zero-work.
3. Vibesat (`472` host fns + acyclic Wasm guest, `vibesatArm64HostCert`):
   `vibesat_solve_bytes_det_arm64` & zero-work.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.Determinism

open Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Build.Arm64.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Build.Arm64
open LeanQbe.T.Examples.Bitblast.DetReloc
open LeanQbe.T.Examples.Vibesat.DetReloc
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.Link.Arm64

private theorem mem_sep_union_of_bytes {p1 p2 : BitVec 64} {b1 b2 : List UInt8}
    {E R : Mem 64 → Prop} {m : Mem 64}
    (h : (bytes p1 b1 ⋆ bytes p2 b2 ⋆ E ⋆ R) m) :
    (Eq ((b1.At p1).union (b2.At p2)) ⋆ E ⋆ R) m := by
  obtain ⟨m12e, mr, hu, hdj, hm12e, hmr⟩ := sep_iff.mp h
  obtain ⟨m12, me, hu12e, hdj12e, hm12, hme⟩ := sep_iff.mp hm12e
  obtain ⟨m1, m2, hu12, _, hm1, hm2⟩ := sep_iff.mp hm12
  change b1.At p1 = m1 at hm1
  change b2.At p2 = m2 at hm2
  subst hm1; subst hm2
  rw [← hu12] at hu12e hdj12e
  exact sep_iff.mpr ⟨m12e, mr, hu, hdj,
    sep_iff.mpr ⟨(b1.At p1).union (b2.At p2), me, hu12e, hdj12e, rfl, hme⟩, hmr⟩

private theorem arm64_entry_sep_of_mem {s : MachineData} {ra : Int64} {b : Nat}
    {P R : Mem 64 → Prop}
    (h : (P ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 b) b ⋆ R) s.dmem) :
    (P ⋆ armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra b ⋆ R)
      (armTarget.mach.mem s) := by
  obtain ⟨mpe, mr, hu, hdj, hmpe, hmr⟩ := sep_iff.mp h
  obtain ⟨mp, me, hu', hdj', hmp, hme⟩ := sep_iff.mp hmpe
  exact sep_iff.mpr ⟨mpe, mr, hu, hdj,
    sep_iff.mpr ⟨mp, me, hu', hdj', hmp, arm64KissatAbi.entry_of_entryFrame hme⟩, hmr⟩

private theorem arm64_exit_sep_of_mem {s : MachineData} {b : Nat} {P R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (P ⋆ armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp) b ⋆ R) m) :
    (P ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 b) b ⋆ R) m := by
  obtain ⟨mpe, mr, hu, hdj, hmpe, hmr⟩ := sep_iff.mp h
  obtain ⟨mp, me, hu', hdj', hmp, hme⟩ := sep_iff.mp hmpe
  exact sep_iff.mpr ⟨mpe, mr, hu, hdj,
    sep_iff.mpr ⟨mp, me, hu', hdj', hmp, arm64KissatAbi.exitFrame_of_exit hme⟩, hmr⟩

/-! ### 1. Kissat (`kissat_solve_bytes`, `454` fns, `fullCert`, arbitrary `Host`) -/

/-- Arbitrary-`Host` AAPCS64 Arm64 buffer-address-independent determinism for 454-fn Kissat
`fullCert`. -/
theorem kissat_solve_bytes_det_arm64 :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ [Host] (k₀ : Nat),
        fullCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length workInit.length →
          (s.regs.getXReg .X0).toBitVec = cnfPtr →
          (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length →
          (s.regs.getXReg .X2).toBitVec = workPtr →
          (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 workInit.length →
          (s.regs.getXReg .X4).toBitVec = fuel →
          s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr workInit ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
              (fullCert.bound "kissat_solve_bytes") ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              (st.data.regs.getXReg .X0).toBitVec = (F cnfBytes workInit fuel).1 ∧
              (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
                st.data.regs.getXReg r = s.regs.getXReg r) ∧
              st.data.regs.SP = s.regs.SP ∧
              ∃ workOut : List UInt8,
                workOut.length = workInit.length ∧
                ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes workInit fuel).2.1) ∧
                kissatScalarBytesEq workOut (F cnfBytes workInit fuel).2.2 ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.SP.toBitVec -
                    BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
                    (fullCert.bound "kissat_solve_bytes") ⋆ R) st.data.dmem)
            ⟨s, Labels.label "kissat_solve_bytes"⟩ := by
  obtain ⟨solveDet, hdet⟩ := kissat_solve_bytes_det_of_cert fullCert KissatFidelity.legalSigAll
  let F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8 :=
    fun cb wi fl =>
      if h : cb.length + wi.length < 2 ^ 56 then
        let res := solveDet ⟨(cb, maskKissatScalars wi, fl),
          by rw [maskKissatScalars_length]; exact h⟩
        (res.1, res.2.2, res.2.1)
      else (0#64, [], [])
  refine ⟨F, fun [hh : Host] k₀ hc hu cnfPtr workPtr fuel cnfBytes workInit s ra R hbuf
      hx0 hx1 hx2 hx3 hx4 hsp hmem => ?_⟩
  have hfit : cnfBytes.length + workInit.length < 2 ^ 56 := hbuf.2.2.2.2.2
  have hdj : DisjointBytes cnfPtr cnfBytes.length workPtr workInit.length :=
    disjointBytes_of_bytes_sep hbuf.in_fit hbuf.work_fit (by rw [sep_assoc] at hmem; exact hmem)
  have hmem' := arm64_entry_sep_of_mem (ra := ra) (mem_sep_union_of_bytes hmem)
  have ha := arm64KissatAbi.argsIn_of_args5 ⟨hx0, hx1, hx2, hx3, hx4⟩
  have hst := arm64KissatAbi.raReg_spEntry_of_stackPre hsp
  have hev := hdet hh k₀ hc hu cnfBytes workInit fuel cnfPtr workPtr hfit hbuf hdj s ra R ha
    hst.1 hst.2 hmem'
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, _, hrets, hrest, wOut, hwl, hmask, hmod, hmemOut⟩
  have hx0' : (st.data.regs.getXReg .X0).toBitVec = (F cnfBytes workInit fuel).1 := by
    have h1 := arm64KissatAbi.retGpr_eq_of_retsIn hrets
    dsimp only [F]; simp only [hfit, ↓reduceDIte]; exact h1
  have hcal := arm64KissatAbi.calleeSpOk_of_restored hrest
  refine ⟨hpc, hx0', hcal.1, hcal.2, wOut, hwl, fun h10 => ?_, ?_, ?_⟩
  · have h10' : (solveDet ⟨(cnfBytes, maskKissatScalars workInit, fuel),
        by rw [maskKissatScalars_length]; exact hfit⟩).1 = 10#64 := by
      have := hx0'.symm.trans h10
      dsimp only [F] at this; simp only [hfit, ↓reduceDIte] at this; exact this
    dsimp only [F]; simp only [hfit, ↓reduceDIte]; exact hmod h10'
  · dsimp only [F]; simp only [hfit, ↓reduceDIte]
    rw [← hmask]; exact kissatScalarBytesEq_mask_self wOut
  · exact arm64_exit_sep_of_mem hmemOut

/-- Zero-initialized work buffer (`workInit := List.replicate wlen 0`) specialization for
AAPCS64 Arm64 Kissat `fullCert`. -/
theorem kissat_solve_bytes_zero_work_det_arm64 :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × List UInt8,
      ∀ [_hh : Host] (k₀ : Nat),
        fullCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length wlen →
          (s.regs.getXReg .X0).toBitVec = cnfPtr →
          (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length →
          (s.regs.getXReg .X2).toBitVec = workPtr →
          (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen →
          (s.regs.getXReg .X4).toBitVec = fuel →
          s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
              (fullCert.bound "kissat_solve_bytes") ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              (st.data.regs.getXReg .X0).toBitVec = (F cnfBytes wlen fuel).1 ∧
              (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
                st.data.regs.getXReg r = s.regs.getXReg r) ∧
              st.data.regs.SP = s.regs.SP ∧
              ∃ workOut : List UInt8,
                workOut.length = wlen ∧
                ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes wlen fuel).2) ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.SP.toBitVec -
                    BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
                    (fullCert.bound "kissat_solve_bytes") ⋆ R) st.data.dmem)
            ⟨s, Labels.label "kissat_solve_bytes"⟩ := by
  obtain ⟨F0, hdet⟩ := kissat_solve_bytes_det_arm64
  refine ⟨fun cb wl fl =>
      ((F0 cb (List.replicate wl 0) fl).1, (F0 cb (List.replicate wl 0) fl).2.1),
    fun [_hh : Host] k₀ hc hu cnfPtr workPtr fuel cnfBytes wlen s ra R hbuf hx0 hx1 hx2 hx3 hx4
      hsp hmem => ?_⟩
  have hw_len : (List.replicate wlen (0 : UInt8)).length = wlen := List.length_replicate
  have hev := hdet k₀ hc hu cnfPtr workPtr fuel cnfBytes (List.replicate wlen 0) s ra R
    (by rw [hw_len]; exact hbuf) hx0 hx1 hx2 (by rw [hw_len]; exact hx3) hx4 hsp hmem
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hx0', hcal, hsp', wOut, hwl, hmod, _, hmemOut⟩
  exact ⟨hpc, hx0', hcal, hsp', wOut, hwl.trans hw_len, hmod, hmemOut⟩

/-! ### 2. Bitblast (`bv_solve_bytes`, `518` fns, `KLinked.kbCert`, arbitrary `Host`) -/

/-- Arbitrary-`Host` AAPCS64 Arm64 buffer-address-independent determinism for 518-fn Bitblast +
Kissat `KLinked.kbCert`. -/
theorem bv_solve_bytes_det_arm64 :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ [Host] (k₀ : Nat),
        KLinked.kbCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (progPtr workPtr fuel : BitVec 64) (progBytes workInit : List UInt8)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk progPtr workPtr progBytes.length workInit.length →
          (s.regs.getXReg .X0).toBitVec = progPtr →
          (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 progBytes.length →
          (s.regs.getXReg .X2).toBitVec = workPtr →
          (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 workInit.length →
          (s.regs.getXReg .X4).toBitVec = fuel →
          s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0 →
          (bytes progPtr progBytes ⋆ bytes workPtr workInit ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
              (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              (st.data.regs.getXReg .X0).toBitVec = (F progBytes workInit fuel).1 ∧
              (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
                st.data.regs.getXReg r = s.regs.getXReg r) ∧
              st.data.regs.SP = s.regs.SP ∧
              ∃ workOut : List UInt8,
                workOut.length = workInit.length ∧
                ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
                  readU64LE workOut 0 = (F progBytes workInit fuel).2.1 ∧
                  (readU64LE workOut 0 ≠ bvTrivialSatMagic →
                    extractSolverModel workPtr workOut = (F progBytes workInit fuel).2.2)) ∧
                (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.SP.toBitVec -
                    BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
                    (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R) st.data.dmem)
            ⟨s, Labels.label "bv_solve_bytes"⟩ := by
  obtain ⟨F, hdet⟩ := bv_solve_bytes_det_of_cert KLinked.kbCert
    BitblastPlanFidelity.kb_arm64_legalSigAll
  refine ⟨F, fun [hh : Host] k₀ hc hu progPtr workPtr fuel progBytes workInit s ra R hbuf
      hx0 hx1 hx2 hx3 hx4 hsp hmem => ?_⟩
  have hmem' := arm64_entry_sep_of_mem (ra := ra) hmem
  have ha := arm64KissatAbi.argsIn_of_args5 ⟨hx0, hx1, hx2, hx3, hx4⟩
  have hst := arm64KissatAbi.raReg_spEntry_of_stackPre hsp
  have hev := hdet hh k₀ hc hu progBytes workInit fuel progPtr workPtr hbuf s ra R ha hst.1 hst.2
    hmem'
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hrets, hrest, workOut, hwl, h10, hmemOut⟩
  have hx0' := arm64KissatAbi.retGpr_eq_of_retsIn hrets
  have hcal := arm64KissatAbi.calleeSpOk_of_restored hrest
  refine ⟨hpc, hx0', hcal.1, hcal.2, workOut, hwl, fun hr => h10 (hx0'.symm.trans hr), ?_⟩
  exact arm64_exit_sep_of_mem hmemOut

/-- Zero-initialized work buffer (`workInit := List.replicate wlen 0`) specialization for
AAPCS64 Arm64 Bitblast + Kissat `KLinked.kbCert`. -/
theorem bv_solve_bytes_zero_work_det_arm64 :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ [_hh : Host] (k₀ : Nat),
        KLinked.kbCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (progPtr workPtr fuel : BitVec 64) (progBytes : List UInt8) (wlen : Nat)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk progPtr workPtr progBytes.length wlen →
          (s.regs.getXReg .X0).toBitVec = progPtr →
          (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 progBytes.length →
          (s.regs.getXReg .X2).toBitVec = workPtr →
          (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen →
          (s.regs.getXReg .X4).toBitVec = fuel →
          s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0 →
          (bytes progPtr progBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
              (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              (st.data.regs.getXReg .X0).toBitVec = (F progBytes wlen fuel).1 ∧
              (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
                st.data.regs.getXReg r = s.regs.getXReg r) ∧
              st.data.regs.SP = s.regs.SP ∧
              ∃ workOut : List UInt8,
                workOut.length = wlen ∧
                ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
                  readU64LE workOut 0 = (F progBytes wlen fuel).2.1 ∧
                  (readU64LE workOut 0 ≠ bvTrivialSatMagic →
                    extractSolverModel workPtr workOut = (F progBytes wlen fuel).2.2)) ∧
                (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.SP.toBitVec -
                    BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
                    (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R) st.data.dmem)
            ⟨s, Labels.label "bv_solve_bytes"⟩ := by
  obtain ⟨F0, hdet⟩ := bv_solve_bytes_det_arm64
  refine ⟨fun pb wl fl => F0 pb (List.replicate wl 0) fl,
    fun [hh : Host] k₀ hc hu progPtr workPtr fuel progBytes wlen s ra R hbuf hx0 hx1 hx2 hx3 hx4
      hsp hmem => ?_⟩
  have hw_len : (List.replicate wlen (0 : UInt8)).length = wlen := List.length_replicate
  have hev := hdet k₀ hc hu progPtr workPtr fuel progBytes (List.replicate wlen 0) s ra R
    (by rw [hw_len]; exact hbuf) hx0 hx1 hx2 (by rw [hw_len]; exact hx3) hx4 hsp hmem
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hx0', hcal, hsp', wOut, hwl, h10, hmemOut⟩
  exact ⟨hpc, hx0', hcal, hsp', wOut, hwl.trans hw_len, h10, hmemOut⟩

/-! ### 3. Vibesat (`vibesat_solve_bytes`, `472` host fns + acyclic Wasm guest, arbitrary `Host`) -/

/-- Guest-parametric arbitrary-`Host` AAPCS64 Arm64 buffer-address-independent determinism for
472-fn `vibesatArm64HostCert` composed with any acyclic reloc-checked Wasm `XorGauss` guest. -/
theorem vibesat_solve_bytes_det_arm64 {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0
      maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ [Host] (k_g k_h : Nat),
        guestCert.code.IsInfixAt Host.prog k_g →
        vibesatArm64HostCert.code.IsInfixAt Host.prog k_h → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length workInit.length →
          (s.regs.getXReg .X0).toBitVec = cnfPtr →
          (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length →
          (s.regs.getXReg .X2).toBitVec = workPtr →
          (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 workInit.length →
          (s.regs.getXReg .X4).toBitVec = fuel →
          s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr workInit ⋆
            region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
              (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              (st.data.regs.getXReg .X0).toBitVec = (F cnfBytes workInit fuel).1 ∧
              (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
                st.data.regs.getXReg r = s.regs.getXReg r) ∧
              st.data.regs.SP = s.regs.SP ∧
              ∃ workOut : List UInt8,
                workOut.length = workInit.length ∧
                ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes workInit fuel).2.1) ∧
                vibesatScalarBytesEq workOut (F cnfBytes workInit fuel).2.2 ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.SP.toBitVec -
                    BitVec.ofNat 64 (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
                    (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) st.data.dmem)
            ⟨s, Labels.label "vibesat_solve_bytes"⟩ := by
  have hmax : vibesatArm64GuestBound + armTarget.frame.raBytes ≤ 2 ^ 64 := by decide
  obtain ⟨F, hdet⟩ := vibesat_solve_bytes_det_of_cert hdec haux hsub hwf hnm hmem hty hfEntry hdisj
    hGuestEntrySig hGuestReloc guestCert hacyc hble hmax vibesatArm64HostCert rfl rfl
  refine ⟨F, fun [hh : Host] k_g k_h hc_g hc_h hu cnfPtr workPtr fuel cnfBytes workInit s ra R
      hbuf hx0 hx1 hx2 hx3 hx4 hsp hmemPre => ?_⟩
  have hmem' := arm64_entry_sep_of_mem (ra := ra) hmemPre
  have ha := arm64KissatAbi.argsIn_of_args5 ⟨hx0, hx1, hx2, hx3, hx4⟩
  have hst := arm64KissatAbi.raReg_spEntry_of_stackPre hsp
  have hev := hdet hh k_g k_h hc_g hc_h hu cnfBytes workInit fuel cnfPtr workPtr hbuf s ra R ha
    hst.1 hst.2 hmem'
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hrets, hrest, workOut, hwl, h10, hsc, hmemOut⟩
  have hx0' := arm64KissatAbi.retGpr_eq_of_retsIn hrets
  have hcal := arm64KissatAbi.calleeSpOk_of_restored hrest
  refine ⟨hpc, hx0', hcal.1, hcal.2, workOut, hwl, fun hr => h10 (hx0'.symm.trans hr), hsc, ?_⟩
  exact arm64_exit_sep_of_mem hmemOut

/-- Zero-initialized work buffer (`workInit := List.replicate wlen 0`) specialization for
AAPCS64 Arm64 Vibesat (`vibesatArm64HostCert` + acyclic Wasm guest). -/
theorem vibesat_solve_bytes_zero_work_det_arm64 {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0
      maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound) :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × List UInt8,
      ∀ [_hh : Host] (k_g k_h : Nat),
        guestCert.code.IsInfixAt Host.prog k_g →
        vibesatArm64HostCert.code.IsInfixAt Host.prog k_h → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length wlen →
          (s.regs.getXReg .X0).toBitVec = cnfPtr →
          (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length →
          (s.regs.getXReg .X2).toBitVec = workPtr →
          (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen →
          (s.regs.getXReg .X4).toBitVec = fuel →
          s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
            region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
              (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              (st.data.regs.getXReg .X0).toBitVec = (F cnfBytes wlen fuel).1 ∧
              (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
                st.data.regs.getXReg r = s.regs.getXReg r) ∧
              st.data.regs.SP = s.regs.SP ∧
              ∃ workOut : List UInt8,
                workOut.length = wlen ∧
                ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes wlen fuel).2) ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.SP.toBitVec -
                    BitVec.ofNat 64 (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
                    (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) st.data.dmem)
            ⟨s, Labels.label "vibesat_solve_bytes"⟩ := by
  obtain ⟨F0, hdet⟩ := vibesat_solve_bytes_det_arm64 hdec haux hsub hwf hnm hmem hty hfEntry hdisj
    hGuestEntrySig hGuestReloc guestCert hacyc hble
  refine ⟨fun cb wl fl =>
      ((F0 cb (List.replicate wl 0) fl).1, (F0 cb (List.replicate wl 0) fl).2.1),
    fun [hh : Host] k_g k_h hc_g hc_h hu cnfPtr workPtr fuel cnfBytes wlen s ra R hbuf hx0 hx1
      hx2 hx3 hx4 hsp hmemPre => ?_⟩
  have hw_len : (List.replicate wlen (0 : UInt8)).length = wlen := List.length_replicate
  have hev := hdet k_g k_h hc_g hc_h hu cnfPtr workPtr fuel cnfBytes (List.replicate wlen 0) s ra R
    (by rw [hw_len]; exact hbuf) hx0 hx1 hx2 (by rw [hw_len]; exact hx3) hx4 hsp hmemPre
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hx0', hcal, hsp', wOut, hwl, h10, _, hmemOut⟩
  exact ⟨hpc, hx0', hcal, hsp', wOut, hwl.trans hw_len, h10, hmemOut⟩

end LeanQbe.T.Arm64.Determinism
