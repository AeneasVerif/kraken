module

import LeanQbe.T.MainCertInline
import LeanQbe.T.MainCertFlat
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.BenchmarkCertKit
import LeanQbeTest.T.Common.Fixtures
import Std.Internal.Sat.CNF
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbe.T.MainHints

/-!
# Certified Inlined Compilation Bridge Tests on AAPCS64 Arm64 (`MainCertInline`)

Arm64 counterpart to `LeanQbeTest.T.MainCertInlineTest`, testing `MainCertInline` end-to-end on
`armTarget`:
1. 4-function module `inlSrcMod` with `inline_mod! inlModB5` (`InlinePolicy.b5`) and `#guard`
   inlining assertions, 2-slice `compile_linked_chunks!` + `eval_prefix_ext!` +
   `LinkedCert.append` + `LinkedCert.castModule inlModB5.eq`, `Kraken.AArch64` `arm64_of_returns`,
   and closed `armInit` `Eventually` (`X0 = 85`, `cell64 0x1000 25`).
2. Kissat-shaped mini-module witness linking `X0 = 85` to `miniUnsatCnf.Unsat` on the inlined
   machine code.
3. Audits single-line standard-axiom `#print axioms`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.MainCertInlineArm64Test

open Kraken.AArch64
open Std Std.ExtHashMap Std.Internal.Sat
open LeanQbe.T LeanQbe.T.Arm64
open Kraken (Labels)
open LeanQbeTest.T.Common.Fixtures

abbrev fnStep := fnStepInl
abbrev fnEntry := fnEntryInl

inline_mod! inlModB5 inlSrcMod InlinePolicy.b5 (compile := true)

def dummyFn : Fn := ⟨"", [], [], fun _ _ _ => .hlt⟩

#guard (inlModB5.fns.getD 3 dummyFn).checkCallsOk [] []

theorem inlSrcMod_legalSig : LegalSigAll armLegalTarget inlSrcMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-! ## 2. Multi-slice `compile_linked_chunks!` + `castModule` + `arm64_of_returns` -/

def slice1Mod : Module := { fns := inlModB5.fns.take 2 }
def slice2Mod : Module := { fns := inlModB5.fns.drop 2 }

linked_seg_cert! armB5Slice1
  armTarget armLayout armLegalTarget armLabelClean slice1Mod
  (hints := live) (chunkSize := 1) (compileExt := true)

linked_seg_cert! armB5Slice2
  armTarget armLayout armLegalTarget armLabelClean slice2Mod
  (hints := live) (ext := armB5Slice1.exportedExt) (chunkSize := 1)

noncomputable def armCertB5Mat :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean inlModB5 [] [] 0 2048 :=
  armB5Slice1.append armB5Slice2
    (by exact (List.take_append_drop 2 inlModB5.fns).symm)
    (by t_kernel_rfl)

noncomputable def armCertB5 :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      (inlSrcMod.optInlinePolicy InlinePolicy.b5) [] [] 0 2048 :=
  armCertB5Mat.castModule inlModB5.eq

theorem armCertB5_fnspec [hh : Host] (k₀ : Nat)
    (hc : armCertB5.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ inlSrcMod.fns) :
    armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (inlΓ f.name f.as f.rs) (armCertB5.bound f.name) 0 :=
  armCertB5.fnSpec_noExit_of_legalSigAll_optInlinePolicy hh inlΓ k₀ hc hu
    inlSrcMod_modOk inlSrcMod_legalSig hf (inlΓ_noExit f.name f.as f.rs)

theorem entry_arm64_ev [hh : Host] (k₀ : Nat)
    (hc : armCertB5.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (p d v₀ : BitVec 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = p) (hx1 : (s.regs.getXReg .X1).toBitVec = d)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ cell64 p v₀ ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armCertB5.bound "entry"))
        (armCertB5.bound "entry") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧ (st.data.regs.getXReg .X0).toBitVec = entryVal v₀ d)
      ⟨s, Labels.label! "entry"⟩ := by
  have hfn : armTarget.FnSpec hh "entry" entrySpec (armCertB5.bound "entry") 0 :=
    (armCertB5_fnspec k₀ hc hu (f := fnEntry) (by simp [inlSrcMod])).2
  have hargs : armTarget.ArgsIn (as := [i64, i64]) (p, d, ()) s :=
    ⟨_, rfl, .cons ⟨by decide, by simpa [get_reg] using hx0⟩
      (.cons ⟨by decide, by simpa [get_reg] using hx1⟩ .nil)⟩
  obtain ⟨mCell, hmCell, hmEq⟩ := BenchmarkCertKit.sep_extract_eq hmem
  have hspec : entrySpec (p, d, ()) mCell (fun r m' => r = (entryVal v₀ d, ()) ∧ True)
      (fun _ _ _ _ => False) :=
    ⟨v₀, emp, by rwa [sep_emp], fun _ _ => ⟨rfl, trivial⟩⟩
  refine eventually_weaken _ _ _ _ ?_ (arm64_of_returns hfn hspec s ra R hargs hra hsp hmEq)
  rintro st ⟨hpc, _, _, _, _, ⟨rfl, _⟩, hrets, _⟩
  have hx0' : (st.data.regs.getXReg .X0).toBitVec = entryVal v₀ d := by
    simpa [armInit, get_reg] using armInit.retsIn_singleton (entryVal v₀ d) st.data hrets
  exact ⟨hpc, hx0'⟩

theorem arm_run_b5_sep :
    Eventually (armTarget.mach.step armCertB5.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 85#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (cell64 0x1000#64 25#64 ⋆ emp) ⋆
          armTarget.Exit armInit.sp0 (armCertB5.bound "entry") ⋆ emp))
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64]) (armCertB5.bound "entry") (initMemBytesOf 20#64)
          (0x1000#64, 5#64, ()))
        (armTarget.mach.labelAddr armCertB5.host "entry")) := by
  refine armCertB5.eventually_ret1_sep_i64_of_legalSigAll_optInlinePolicy armInit inlΓ
    inlSrcMod_modOk inlSrcMod_legalSig (f := fnEntry) (by simp [inlSrcMod]) rfl
    (inlΓ_noExit "entry" [i64, i64] [i64]) (initMemBytesOf 20#64) (0x1000#64, 5#64, ()) 85#64
    (cell64 0x1000#64 25#64 ⋆ emp) (initMemBytesOf_len 20#64) rfl
    (Q := fun rets m' => rets = (85#64, ()) ∧ (cell64 0x1000#64 25#64 ⋆ emp) m') ?_
    (fun _ _ h => h) (by decide)
  refine ⟨20#64, emp, initMemBytesOf_cell 20#64, fun m' hm' => ⟨rfl, ?_⟩⟩
  simpa using hm'

/-! ## 3. Mini UNSAT Witness (`cnf.Unsat` from Inlined Machine Code) -/

theorem arm_run_b5_unsat :
    Eventually (armTarget.mach.step armCertB5.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 85#64 ∧
        miniUnsatCnf.Unsat)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64]) (armCertB5.bound "entry") (initMemBytesOf 20#64)
          (0x1000#64, 5#64, ()))
        (armTarget.mach.labelAddr armCertB5.host "entry")) :=
  eventually_weaken _ _ _ _
    (fun _ h => ⟨h.1, h.2.1, miniUnsatCnf_unsat⟩) arm_run_b5_sep

/-! ## 4. Axiom Audit -/

#assert_std3 armCertB5
#assert_std3 armCertB5_fnspec
#assert_std3 entry_arm64_ev
#assert_std3 arm_run_b5_sep
#assert_std3 arm_run_b5_unsat

end LeanQbeTest.T.MainCertInlineArm64Test
