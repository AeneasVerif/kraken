/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.KissatAbi
public import LeanQbe.T.Amd64.KissatFidelity
public import LeanQbe.T.Amd64.BitblastPlanFidelity
public import LeanQbe.T.Examples.Kissat.DetReloc.Target
public import LeanQbe.T.Examples.Bitblast.DetReloc.Target
public import LeanQbe.T.Examples.Vibesat.DetReloc.Target
public import LeanQbe.T.Examples.Vibesat.Link.Amd64
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# SysV x86-64 Machine-Level Determinism Instantiations (`Amd64.Determinism`)

Thin ISA instantiations of Theorem B determinism over arbitrary `[hh : Host]`:
1. Kissat 4.0.4 (`454` fns, `Build.Amd64.Full.fullCert`): `kissat_solve_bytes_det_x64` & zero-work.
2. Bitblast + Kissat (`518` fns, `KLinked.kbCert`): `bv_solve_bytes_det_x64` & zero-work.
3. Vibesat (`472` host fns + acyclic Wasm guest, `vibesatX64HostCert`):
   `vibesat_solve_bytes_det_x64` & zero-work.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Determinism

open Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Build.Amd64.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Bitblast.DetReloc
open LeanQbe.T.Examples.Vibesat.DetReloc
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.Link.Amd64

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

private theorem x64_entry_sep_of_mem {s : MachineData} {ra : Int64} {b : Nat}
    {P R : Mem 64 → Prop}
    (h : (P ⋆ (region (s.regs.get64 .rsp - BitVec.ofNat 64 b) b ⋆
      cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    (P ⋆ x64Target.Entry (x64Target.mach.getGpr s x64Target.frame.sp) ra b ⋆ R)
      (x64Target.mach.mem s) := by
  obtain ⟨mpe, mr, hu, hdj, hmpe, hmr⟩ := sep_iff.mp h
  obtain ⟨mp, me, hu', hdj', hmp, hme⟩ := sep_iff.mp hmpe
  exact sep_iff.mpr ⟨mpe, mr, hu, hdj,
    sep_iff.mpr ⟨mp, me, hu', hdj', hmp, x64KissatAbi.entry_of_entryFrame hme⟩, hmr⟩

private theorem x64_exit_sep_of_mem {s : MachineData} {b : Nat} {P R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ x64Target.Exit (x64Target.mach.getGpr s x64Target.frame.sp) b ⋆ R) m) :
    (P ⋆ region (s.regs.get64 .rsp - BitVec.ofNat 64 b) (b + 8) ⋆ R) m := by
  obtain ⟨mpe, mr, hu, hdj, hmpe, hmr⟩ := sep_iff.mp h
  obtain ⟨mp, me, hu', hdj', hmp, hme⟩ := sep_iff.mp hmpe
  exact sep_iff.mpr ⟨mpe, mr, hu, hdj,
    sep_iff.mpr ⟨mp, me, hu', hdj', hmp, x64KissatAbi.exitFrame_of_exit hme⟩, hmr⟩

/-! ### 1. Kissat (`kissat_solve_bytes`, `454` fns, `fullCert`, arbitrary `Host`) -/

/-- Arbitrary-`Host` SysV x86-64 buffer-address-independent determinism for 454-fn Kissat
`fullCert`. -/
theorem kissat_solve_bytes_det_x64 :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ [Host] (k₀ : Nat),
        fullCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length workInit.length →
          s.regs.get64 .rdi = cnfPtr →
          s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length →
          s.regs.get64 .rdx = workPtr →
          s.regs.get64 .rcx = BitVec.ofNat 64 workInit.length →
          s.regs.get64 .r8 = fuel →
          (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr workInit ⋆
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
              (fullCert.bound "kissat_solve_bytes") ⋆
              cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              st.data.regs.get64 .rax = (F cnfBytes workInit fuel).1 ∧
              (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
                st.data.regs.get64 r = s.regs.get64 r) ∧
              st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
              ∃ workOut : List UInt8,
                workOut.length = workInit.length ∧
                (st.data.regs.get64 .rax = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes workInit fuel).2.1) ∧
                kissatScalarBytesEq workOut (F cnfBytes workInit fuel).2.2 ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
                    (fullCert.bound "kissat_solve_bytes" + 8) ⋆ R) st.data.dmem)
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
      hrdi hrsi hrdx hrcx hr8 hsp hmem => ?_⟩
  have hfit : cnfBytes.length + workInit.length < 2 ^ 56 := hbuf.2.2.2.2.2
  have hdj : DisjointBytes cnfPtr cnfBytes.length workPtr workInit.length :=
    disjointBytes_of_bytes_sep hbuf.in_fit hbuf.work_fit (by rw [sep_assoc] at hmem; exact hmem)
  have hmem' := x64_entry_sep_of_mem (mem_sep_union_of_bytes hmem)
  have ha := x64KissatAbi.argsIn_of_args5 ⟨hrdi, hrsi, hrdx, hrcx, hr8⟩
  have hst := x64KissatAbi.raReg_spEntry_of_stackPre (ra := ra) hsp
  have hev := hdet hh k₀ hc hu cnfBytes workInit fuel cnfPtr workPtr hfit hbuf hdj s ra R ha
    hst.1 hst.2 hmem'
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, _, hrets, hrest, wOut, hwl, hmask, hmod, hmemOut⟩
  have hrax : st.data.regs.get64 .rax = (F cnfBytes workInit fuel).1 := by
    have h1 := x64KissatAbi.retGpr_eq_of_retsIn hrets
    dsimp only [F]; simp only [hfit, ↓reduceDIte]; exact h1
  have hcal := x64KissatAbi.calleeSpOk_of_restored hrest
  refine ⟨hpc, hrax, hcal.1, hcal.2, wOut, hwl, fun h10 => ?_, ?_, ?_⟩
  · have h10' : (solveDet ⟨(cnfBytes, maskKissatScalars workInit, fuel),
        by rw [maskKissatScalars_length]; exact hfit⟩).1 = 10#64 := by
      have := hrax.symm.trans h10
      dsimp only [F] at this; simp only [hfit, ↓reduceDIte] at this; exact this
    dsimp only [F]; simp only [hfit, ↓reduceDIte]; exact hmod h10'
  · dsimp only [F]; simp only [hfit, ↓reduceDIte]
    rw [← hmask]; exact kissatScalarBytesEq_mask_self wOut
  · exact x64_exit_sep_of_mem hmemOut

/-- Zero-initialized work buffer (`workInit := List.replicate wlen 0`) specialization for
SysV x86-64 Kissat `fullCert`. -/
theorem kissat_solve_bytes_zero_work_det_x64 :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × List UInt8,
      ∀ [_hh : Host] (k₀ : Nat),
        fullCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length wlen →
          s.regs.get64 .rdi = cnfPtr →
          s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length →
          s.regs.get64 .rdx = workPtr →
          s.regs.get64 .rcx = BitVec.ofNat 64 wlen →
          s.regs.get64 .r8 = fuel →
          (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
              (fullCert.bound "kissat_solve_bytes") ⋆
              cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              st.data.regs.get64 .rax = (F cnfBytes wlen fuel).1 ∧
              (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
                st.data.regs.get64 r = s.regs.get64 r) ∧
              st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
              ∃ workOut : List UInt8,
                workOut.length = wlen ∧
                (st.data.regs.get64 .rax = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes wlen fuel).2) ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
                    (fullCert.bound "kissat_solve_bytes" + 8) ⋆ R) st.data.dmem)
            ⟨s, Labels.label "kissat_solve_bytes"⟩ := by
  obtain ⟨F0, hdet⟩ := kissat_solve_bytes_det_x64
  refine ⟨fun cb wl fl =>
      ((F0 cb (List.replicate wl 0) fl).1, (F0 cb (List.replicate wl 0) fl).2.1),
    fun [_hh : Host] k₀ hc hu cnfPtr workPtr fuel cnfBytes wlen s ra R hbuf hrdi hrsi hrdx hrcx
      hr8 hsp hmem => ?_⟩
  have hw_len : (List.replicate wlen (0 : UInt8)).length = wlen := List.length_replicate
  have hev := hdet k₀ hc hu cnfPtr workPtr fuel cnfBytes (List.replicate wlen 0) s ra R
    (by rw [hw_len]; exact hbuf) hrdi hrsi hrdx (by rw [hw_len]; exact hrcx) hr8 hsp hmem
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hrax, hcal, hrsp, wOut, hwl, hmod, _, hmemOut⟩
  exact ⟨hpc, hrax, hcal, hrsp, wOut, hwl.trans hw_len, hmod, hmemOut⟩

/-! ### 2. Bitblast (`bv_solve_bytes`, `518` fns, `KLinked.kbCert`, arbitrary `Host`) -/

/-- Arbitrary-`Host` SysV x86-64 buffer-address-independent determinism for 518-fn Bitblast +
Kissat `KLinked.kbCert`. -/
theorem bv_solve_bytes_det_x64 :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ [Host] (k₀ : Nat),
        KLinked.kbCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (progPtr workPtr fuel : BitVec 64) (progBytes workInit : List UInt8)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk progPtr workPtr progBytes.length workInit.length →
          s.regs.get64 .rdi = progPtr →
          s.regs.get64 .rsi = BitVec.ofNat 64 progBytes.length →
          s.regs.get64 .rdx = workPtr →
          s.regs.get64 .rcx = BitVec.ofNat 64 workInit.length →
          s.regs.get64 .r8 = fuel →
          (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
          (bytes progPtr progBytes ⋆ bytes workPtr workInit ⋆
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
              (KLinked.kbCert.bound "bv_solve_bytes") ⋆
              cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              st.data.regs.get64 .rax = (F progBytes workInit fuel).1 ∧
              (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
                st.data.regs.get64 r = s.regs.get64 r) ∧
              st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
              ∃ workOut : List UInt8,
                workOut.length = workInit.length ∧
                (st.data.regs.get64 .rax = 10#64 →
                  readU64LE workOut 0 = (F progBytes workInit fuel).2.1 ∧
                  (readU64LE workOut 0 ≠ bvTrivialSatMagic →
                    extractSolverModel workPtr workOut = (F progBytes workInit fuel).2.2)) ∧
                (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.get64 .rsp -
                    BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
                    (KLinked.kbCert.bound "bv_solve_bytes" + 8) ⋆ R) st.data.dmem)
            ⟨s, Labels.label "bv_solve_bytes"⟩ := by
  obtain ⟨F, hdet⟩ :=
    bv_solve_bytes_det_of_cert KLinked.kbCert BitblastPlanFidelity.kb_x64_legalSigAll
  refine ⟨F, fun [hh : Host] k₀ hc hu progPtr workPtr fuel progBytes workInit s ra R hbuf
      hrdi hrsi hrdx hrcx hr8 hsp hmem => ?_⟩
  have hmem' := x64_entry_sep_of_mem hmem
  have ha := x64KissatAbi.argsIn_of_args5 ⟨hrdi, hrsi, hrdx, hrcx, hr8⟩
  have hst := x64KissatAbi.raReg_spEntry_of_stackPre (ra := ra) hsp
  have hev := hdet hh k₀ hc hu progBytes workInit fuel progPtr workPtr hbuf s ra R ha hst.1 hst.2
    hmem'
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hrets, hrest, workOut, hwl, h10, hmemOut⟩
  have hrax := x64KissatAbi.retGpr_eq_of_retsIn hrets
  have hcal := x64KissatAbi.calleeSpOk_of_restored hrest
  refine ⟨hpc, hrax, hcal.1, hcal.2, workOut, hwl, fun hr => h10 (hrax.symm.trans hr), ?_⟩
  exact x64_exit_sep_of_mem hmemOut

/-- Zero-initialized work buffer (`workInit := List.replicate wlen 0`) specialization for
SysV x86-64 Bitblast + Kissat `KLinked.kbCert`. -/
theorem bv_solve_bytes_zero_work_det_x64 :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ [_hh : Host] (k₀ : Nat),
        KLinked.kbCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (progPtr workPtr fuel : BitVec 64) (progBytes : List UInt8) (wlen : Nat)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk progPtr workPtr progBytes.length wlen →
          s.regs.get64 .rdi = progPtr →
          s.regs.get64 .rsi = BitVec.ofNat 64 progBytes.length →
          s.regs.get64 .rdx = workPtr →
          s.regs.get64 .rcx = BitVec.ofNat 64 wlen →
          s.regs.get64 .r8 = fuel →
          (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
          (bytes progPtr progBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
              (KLinked.kbCert.bound "bv_solve_bytes") ⋆
              cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              st.data.regs.get64 .rax = (F progBytes wlen fuel).1 ∧
              (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
                st.data.regs.get64 r = s.regs.get64 r) ∧
              st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
              ∃ workOut : List UInt8,
                workOut.length = wlen ∧
                (st.data.regs.get64 .rax = 10#64 →
                  readU64LE workOut 0 = (F progBytes wlen fuel).2.1 ∧
                  (readU64LE workOut 0 ≠ bvTrivialSatMagic →
                    extractSolverModel workPtr workOut = (F progBytes wlen fuel).2.2)) ∧
                (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.get64 .rsp -
                    BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
                    (KLinked.kbCert.bound "bv_solve_bytes" + 8) ⋆ R) st.data.dmem)
            ⟨s, Labels.label "bv_solve_bytes"⟩ := by
  obtain ⟨F0, hdet⟩ := bv_solve_bytes_det_x64
  refine ⟨fun pb wl fl => F0 pb (List.replicate wl 0) fl,
    fun [hh : Host] k₀ hc hu progPtr workPtr fuel progBytes wlen s ra R hbuf hrdi hrsi hrdx hrcx
      hr8 hsp hmem => ?_⟩
  have hw_len : (List.replicate wlen (0 : UInt8)).length = wlen := List.length_replicate
  have hev := hdet k₀ hc hu progPtr workPtr fuel progBytes (List.replicate wlen 0) s ra R
    (by rw [hw_len]; exact hbuf) hrdi hrsi hrdx (by rw [hw_len]; exact hrcx) hr8 hsp hmem
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hrax, hcal, hrsp, wOut, hwl, h10, hmemOut⟩
  exact ⟨hpc, hrax, hcal, hrsp, wOut, hwl.trans hw_len, h10, hmemOut⟩

/-! ### 3. Vibesat (`vibesat_solve_bytes`, `472` host fns + acyclic Wasm guest, arbitrary `Host`) -/

/-- Guest-parametric arbitrary-`Host` SysV x86-64 buffer-address-independent determinism for
472-fn `vibesatX64HostCert` composed with any acyclic reloc-checked Wasm `XorGauss` guest. -/
theorem vibesat_solve_bytes_det_x64 {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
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
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0
      maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ [Host] (k_g k_h : Nat),
        guestCert.code.IsInfixAt Host.prog k_g →
        vibesatX64HostCert.code.IsInfixAt Host.prog k_h → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length workInit.length →
          s.regs.get64 .rdi = cnfPtr →
          s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length →
          s.regs.get64 .rdx = workPtr →
          s.regs.get64 .rcx = BitVec.ofNat 64 workInit.length →
          s.regs.get64 .r8 = fuel →
          (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr workInit ⋆
            (region (s.regs.get64 .rsp -
              BitVec.ofNat 64 (vibesatX64HostCert.bound "vibesat_solve_bytes"))
              (vibesatX64HostCert.bound "vibesat_solve_bytes") ⋆
              cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              st.data.regs.get64 .rax = (F cnfBytes workInit fuel).1 ∧
              (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
                st.data.regs.get64 r = s.regs.get64 r) ∧
              st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
              ∃ workOut : List UInt8,
                workOut.length = workInit.length ∧
                (st.data.regs.get64 .rax = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes workInit fuel).2.1) ∧
                vibesatScalarBytesEq workOut (F cnfBytes workInit fuel).2.2 ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.get64 .rsp -
                    BitVec.ofNat 64 (vibesatX64HostCert.bound "vibesat_solve_bytes"))
                    (vibesatX64HostCert.bound "vibesat_solve_bytes" + 8) ⋆ R) st.data.dmem)
            ⟨s, Labels.label "vibesat_solve_bytes"⟩ := by
  have hmax : vibesatX64GuestBound + x64Target.frame.raBytes ≤ 2 ^ 64 := by decide
  obtain ⟨F, hdet⟩ := vibesat_solve_bytes_det_of_cert hdec haux hsub hwf hnm hmem hty hfEntry hdisj
    hGuestEntrySig hGuestReloc guestCert hacyc hble hmax vibesatX64HostCert rfl rfl
  refine ⟨F, fun [hh : Host] k_g k_h hc_g hc_h hu cnfPtr workPtr fuel cnfBytes workInit s ra R
      hbuf hrdi hrsi hrdx hrcx hr8 hsp hmemPre => ?_⟩
  have hmem' := x64_entry_sep_of_mem hmemPre
  have ha := x64KissatAbi.argsIn_of_args5 ⟨hrdi, hrsi, hrdx, hrcx, hr8⟩
  have hst := x64KissatAbi.raReg_spEntry_of_stackPre (ra := ra) hsp
  have hev := hdet hh k_g k_h hc_g hc_h hu cnfBytes workInit fuel cnfPtr workPtr hbuf s ra R ha
    hst.1 hst.2 hmem'
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hrets, hrest, workOut, hwl, h10, hsc, hmemOut⟩
  have hrax := x64KissatAbi.retGpr_eq_of_retsIn hrets
  have hcal := x64KissatAbi.calleeSpOk_of_restored hrest
  refine ⟨hpc, hrax, hcal.1, hcal.2, workOut, hwl, fun hr => h10 (hrax.symm.trans hr), hsc, ?_⟩
  exact x64_exit_sep_of_mem hmemOut

/-- Zero-initialized work buffer (`workInit := List.replicate wlen 0`) specialization for
SysV x86-64 Vibesat (`vibesatX64HostCert` + acyclic Wasm guest). -/
theorem vibesat_solve_bytes_zero_work_det_x64 {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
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
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0
      maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound) :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × List UInt8,
      ∀ [_hh : Host] (k_g k_h : Nat),
        guestCert.code.IsInfixAt Host.prog k_g →
        vibesatX64HostCert.code.IsInfixAt Host.prog k_h → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length wlen →
          s.regs.get64 .rdi = cnfPtr →
          s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length →
          s.regs.get64 .rdx = workPtr →
          s.regs.get64 .rcx = BitVec.ofNat 64 wlen →
          s.regs.get64 .r8 = fuel →
          (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
            (region (s.regs.get64 .rsp -
              BitVec.ofNat 64 (vibesatX64HostCert.bound "vibesat_solve_bytes"))
              (vibesatX64HostCert.bound "vibesat_solve_bytes") ⋆
              cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              st.data.regs.get64 .rax = (F cnfBytes wlen fuel).1 ∧
              (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
                st.data.regs.get64 r = s.regs.get64 r) ∧
              st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
              ∃ workOut : List UInt8,
                workOut.length = wlen ∧
                (st.data.regs.get64 .rax = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes wlen fuel).2) ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.get64 .rsp -
                    BitVec.ofNat 64 (vibesatX64HostCert.bound "vibesat_solve_bytes"))
                    (vibesatX64HostCert.bound "vibesat_solve_bytes" + 8) ⋆ R) st.data.dmem)
            ⟨s, Labels.label "vibesat_solve_bytes"⟩ := by
  obtain ⟨F0, hdet⟩ := vibesat_solve_bytes_det_x64 hdec haux hsub hwf hnm hmem hty hfEntry hdisj
    hGuestEntrySig hGuestReloc guestCert hacyc hble
  refine ⟨fun cb wl fl =>
      ((F0 cb (List.replicate wl 0) fl).1, (F0 cb (List.replicate wl 0) fl).2.1),
    fun [hh : Host] k_g k_h hc_g hc_h hu cnfPtr workPtr fuel cnfBytes wlen s ra R hbuf hrdi hrsi
      hrdx hrcx hr8 hsp hmemPre => ?_⟩
  have hw_len : (List.replicate wlen (0 : UInt8)).length = wlen := List.length_replicate
  have hev := hdet k_g k_h hc_g hc_h hu cnfPtr workPtr fuel cnfBytes (List.replicate wlen 0) s ra R
    (by rw [hw_len]; exact hbuf) hrdi hrsi hrdx (by rw [hw_len]; exact hrcx) hr8 hsp hmemPre
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hrax, hcal, hrsp, wOut, hwl, h10, _, hmemOut⟩
  exact ⟨hpc, hrax, hcal, hrsp, wOut, hwl.trans hw_len, h10, hmemOut⟩

end LeanQbe.T.Amd64.Determinism
