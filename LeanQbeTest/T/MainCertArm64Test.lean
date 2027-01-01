module

import LeanQbe.T.MainCertProof
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.BenchmarkCertKit
import LeanQbeTest.T.Common.Fixtures
import LeanQbe.T.FlatLemmas
meta import Lean
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Chunked Native Compilation Certificate Test on AAPCS64 Arm64 (`MainCert`)

Tests `LeanQbe.T.MainCert` (`LinkedCert` + `compile_linked_chunks!`) end-to-end on `armTarget`
(`armLegalTarget`, `armLayout`, `armLabelClean`, `armInit`):
1. Compiles a 6-function callee-first module (`certMod`) across 3 chunks (`K = 2`) and 2 chunks
   (`K = 4`), exercising cross-chunk calls (chunk 2 → chunk 1 and chunk 2 → chunk 0), intra-chunk
   calls, and memory-mutating (`cell64`) + pure functions.
2. Tests optional clauses (`maxBound := 1024`, `exits := ["bail"]`, `nX := 32`) and empty-module
   compilation.
3. Proves whole-module arbitrary-`Host` `FnSpec` via `cert.fnSpec_noExit_of_legalSigAll`,
   linked-host `FnSpec` via `cert.fnSpec_host_of_legalSigAll` (`linkCompiledList_fnSpec`),
   concrete Kraken Arm64 `Eventually (step1 Host.exe)` via `arm64_of_returns`, and closed execution
   witnesses via `cert.eventually_ret1_sep_i64` (`X0 = 75`, `cell64 0x1000 21`).
4. Audits single-line `#print axioms` (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.MainCertArm64Test

open Kraken.AArch64
open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Arm64
open Kraken (Labels)
open LeanQbeTest.T.Common.Fixtures

def extCalleesSample : List (SigEntry × Nat) := extCalleesSampleArm

theorem certMod_legalSig : LegalSigAll armLegalTarget certMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-! ## 2. Chunked native certificates via `linked_seg_cert!` -/

linked_seg_cert! armCert3
  armTarget armLayout armLegalTarget armLabelClean certMod (hints := live) (chunkSize := 2)

linked_seg_cert! armCert2
  armTarget armLayout armLegalTarget armLabelClean certMod (hints := live) (chunkSize := 4)

linked_seg_cert! armExitCert
  armTarget armLayout armLegalTarget armLabelClean exitMod (hints := live)
  (maxBound := 1024) (exits := ["bail"]) (nX := 32) (chunkSize := 1)

linked_seg_cert! armEmptyCert
  armTarget armLayout armLegalTarget armLabelClean emptyMod (hints := live) (chunkSize := 4)

linked_seg_cert! armExtCert
  armTarget armLayout armLegalTarget armLabelClean extSubMod (hints := live)
  (ext := extCalleesSample) (chunkSize := 1)

linked_seg_cert! armAdaptiveCert
  armTarget armLayout armLegalTarget armLabelClean certMod (hints := live)
  (chunkSize := 6) (maxDirs := 20)

linked_seg_cert! armPart1
  armTarget armLayout armLegalTarget armLabelClean part1Mod (hints := live)
  (chunkSize := 2) (compileExt := true)

linked_seg_cert! armPart2
  armTarget armLayout armLegalTarget armLabelClean part2Mod (hints := live)
  (ext := armPart1.exportedExt) (chunkSize := 2)

noncomputable def armAppendedCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean certMod [] [] 0
      (Nat.max 2048 2048) :=
  armPart1.append armPart2 rfl (by t_kernel_rfl)

theorem armCert3_chunks : armCert3.numChunks = 3 := rfl
theorem armCert2_chunks : armCert2.numChunks = 2 := rfl
theorem armExitCert_chunks : armExitCert.numChunks = 2 := rfl
theorem armEmptyCert_chunks : armEmptyCert.numChunks = 1 := rfl
theorem armExtCert_chunks : armExtCert.numChunks = 2 := rfl
theorem armAppended_chunks : armAppendedCert.numChunks = 4 := rfl
theorem armAdaptive_ge : 2 ≤ armAdaptiveCert.numChunks := by decide

theorem armCert3_bound_le : armCert3.bound "main_entry" ≤ 2048 :=
  armCert3.bound_le_max "main_entry"

/-! ## 3. Whole-module `FnSpec` & concrete Kraken Arm64 `Eventually` theorems -/

/-- Arbitrary-`Host` whole-module `FnSpec` via `LinkedCert.fnSpec_noExit_of_legalSigAll`. -/
theorem arm_module_fnspec [hh : Host] (k₀ : Nat)
    (hc : armCert3.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ certMod.fns) :
    armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (certΓ f.name f.as f.rs) (armCert3.bound f.name) 0 :=
  armCert3.fnSpec_noExit_of_legalSigAll hh certΓ k₀ hc hu
    certMod_acyclic certMod_wf certMod_legalSig certMod_wp hf (certΓ_noExit f.name f.as f.rs)

/-- Linked-host `FnSpec` for `main_entry` via `linkCompiledList_fnSpec`. -/
theorem arm_main_fnSpec :
    armTarget.Defined armCert3.host "main_entry" ∧
      armTarget.FnSpec armCert3.host "main_entry" mainSpec
        (armCert3.bound "main_entry") 0 :=
  armCert3.fnSpec_host_of_legalSigAll certΓ certMod_acyclic certMod_wf certMod_legalSig
    certMod_wp (f := fnMain) fnMain_mem_certMod (certΓ_noExit "main_entry" [i64, i64] [i64])

/-- Arbitrary-`Host` concrete Kraken Arm64 `Eventually (step1 Host.exe)` theorem. -/
theorem arm_main_eventually [hh : Host] (k₀ : Nat)
    (hc : armCert3.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (p v d : BitVec 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = p) (hx1 : (s.regs.getXReg .X1).toBitVec = d)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ cell64 p v ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armCert3.bound "main_entry"))
        (armCert3.bound "main_entry") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (st.data.regs.getXReg .X0).toBitVec = mainVal v d ∧
        (st.data.dmem =⋆ cell64 p (pairMem v d) ⋆
          region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armCert3.bound "main_entry"))
            (armCert3.bound "main_entry") ⋆ R))
      ⟨s, Labels.label! "main_entry"⟩ := by
  obtain ⟨m, hm, hmEq⟩ := BenchmarkCertKit.sep_extract_eq hmem
  have hfn : armTarget.FnSpec hh "main_entry" mainSpec (armCert3.bound "main_entry") 0 :=
    (arm_module_fnspec k₀ hc hu (f := fnMain) fnMain_mem_certMod).2
  have hargs : armTarget.ArgsIn (as := [i64, i64]) (p, d, ()) s :=
    ⟨_, rfl,
      .cons ⟨by decide, by simpa [get_reg] using hx0⟩
        (.cons ⟨by decide, by simpa [get_reg] using hx1⟩ .nil)⟩
  have hspec : mainSpec (p, d, ()) m
      (fun (r, ()) m' => r = mainVal v d ∧ cell64 p (pairMem v d) m') (fun _ _ _ _ => False) :=
    ⟨v, emp, by rwa [sep_emp], fun _ hm' => ⟨rfl, by rwa [sep_emp] at hm'⟩⟩
  refine eventually_weaken _ _ _ _ ?_ (arm64_of_returns hfn hspec s ra R hargs hra hsp hmEq)
  rintro st ⟨hpc, _, _, ⟨r, ⟨⟩⟩, m', ⟨rfl, hm'⟩, hrets, hmem'⟩
  have hx0' : (st.data.regs.getXReg .X0).toBitVec = mainVal v d := by
    simpa [armInit, get_reg] using armInit.retsIn_singleton (mainVal v d) st.data hrets
  exact ⟨hpc, hx0', sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hmem'⟩

/-- Concrete end-to-end Arm64 execution witness on `armCert3.host` via `eventually_ret1_sep_i64`
(`main_entry(0x1000, 5) = 75`, updating `cell64 0x1000 21`). -/
theorem arm_run_main_sep :
    Eventually (armTarget.mach.step armCert3.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 75#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (cell64 0x1000#64 21#64 ⋆ emp) ⋆
          armTarget.Exit armInit.sp0 (armCert3.bound "main_entry") ⋆ emp))
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64]) (armCert3.bound "main_entry") (initMemBytesOf 10#64)
          (0x1000#64, 5#64, ()))
        (armTarget.mach.labelAddr armCert3.host "main_entry")) := by
  refine armCert3.eventually_ret1_sep_i64 armInit certΓ certMod_acyclic certMod_wf certMod_wp
    (f := fnMain) fnMain_mem_certMod rfl rfl rfl (certΓ_noExit "main_entry" [i64, i64] [i64])
    (initMemBytesOf 10#64) (0x1000#64, 5#64, ()) 75#64 (cell64 0x1000#64 21#64 ⋆ emp)
    (initMemBytesOf_len 10#64) rfl
    (Q := fun rets m' => rets = (75#64, ()) ∧ (cell64 0x1000#64 21#64 ⋆ emp) m') ?_
    (fun _ _ h => h) (by decide)
  refine ⟨10#64, emp, initMemBytesOf_cell 10#64, fun m' hm' => ⟨rfl, ?_⟩⟩
  simpa [pairMem] using hm'

/-- Concrete 2-chunk (`K = 4`) Arm64 execution witness on `armCert2.host`. -/
theorem arm_cert2_run_sep :
    Eventually (armTarget.mach.step armCert2.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 75#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (cell64 0x1000#64 21#64 ⋆ emp) ⋆
          armTarget.Exit armInit.sp0 (armCert2.bound "main_entry") ⋆ emp))
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64]) (armCert2.bound "main_entry") (initMemBytesOf 10#64)
          (0x1000#64, 5#64, ()))
        (armTarget.mach.labelAddr armCert2.host "main_entry")) := by
  refine armCert2.eventually_ret1_sep_i64 armInit certΓ certMod_acyclic certMod_wf certMod_wp
    (f := fnMain) fnMain_mem_certMod rfl rfl rfl (certΓ_noExit "main_entry" [i64, i64] [i64])
    (initMemBytesOf 10#64) (0x1000#64, 5#64, ()) 75#64 (cell64 0x1000#64 21#64 ⋆ emp)
    (initMemBytesOf_len 10#64) rfl
    (Q := fun rets m' => rets = (75#64, ()) ∧ (cell64 0x1000#64 21#64 ⋆ emp) m') ?_
    (fun _ _ h => h) (by decide)
  refine ⟨10#64, emp, initMemBytesOf_cell 10#64, fun m' hm' => ⟨rfl, ?_⟩⟩
  simpa [pairMem] using hm'

/-- Concrete appended-cert (`LinkedCert.append`) Arm64 execution witness on `armAppendedCert`. -/
theorem arm_appended_run_sep :
    Eventually (armTarget.mach.step armAppendedCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 75#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (cell64 0x1000#64 21#64 ⋆ emp) ⋆
          armTarget.Exit armInit.sp0 (armAppendedCert.bound "main_entry") ⋆ emp))
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64]) (armAppendedCert.bound "main_entry")
          (initMemBytesOf 10#64) (0x1000#64, 5#64, ()))
        (armTarget.mach.labelAddr armAppendedCert.host "main_entry")) := by
  refine armAppendedCert.eventually_ret1_sep_i64_of_legalSigAll armInit certΓ certMod_acyclic
    certMod_wf certMod_legalSig certMod_wp (f := fnMain) fnMain_mem_certMod rfl
    (certΓ_noExit "main_entry" [i64, i64] [i64]) (initMemBytesOf 10#64) (0x1000#64, 5#64, ())
    75#64 (cell64 0x1000#64 21#64 ⋆ emp) (initMemBytesOf_len 10#64) rfl
    (Q := fun rets m' => rets = (75#64, ()) ∧ (cell64 0x1000#64 21#64 ⋆ emp) m') ?_
    (fun _ _ h => h) (by decide)
  refine ⟨10#64, emp, initMemBytesOf_cell 10#64, fun m' hm' => ⟨rfl, ?_⟩⟩
  simpa [pairMem] using hm'

/-! ## 4. Axiom Audit -/

#assert_std3 armCert3
#assert_std3 armCert2
#assert_std3 armExitCert
#assert_std3 armEmptyCert
#assert_std3 armExtCert
#assert_std3 armAdaptiveCert
#assert_std3 armAppendedCert
#assert_std3 arm_module_fnspec
#assert_std3 arm_main_fnSpec
#assert_std3 arm_run_main_sep
#assert_std3 arm_cert2_run_sep
#assert_std3 arm_appended_run_sep

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [``arm_main_eventually]
end LeanQbeTest.T.MainCertArm64Test
