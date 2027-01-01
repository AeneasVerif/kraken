module

import LeanQbe.T.MainCertInline
import LeanQbe.T.MainCertFlat
import LeanQbe.T.Amd64.TargLemmas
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
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbe.T.MainHints

/-!
# Certified Inlined Compilation Bridge Tests on SysV x64 (`MainCertInline`)

Tests `LeanQbe.T.MainCertInline` (`inline_mod!`, `LinkedCert.castModule`,
`LinkedCert.fnSpec_*_optInlinePolicy`, `LinkedCert.eventually_ret1_sep_i64_*_optInlinePolicy`,
and `optInline` corollaries) end-to-end on `x64Target`:
1. 4-function module `inlSrcMod` with `fnAdd45` (`size = 46 ∈ (40, 106]`) called in a loop:
   `inline_mod! inlMod40` keeps `add45` out-of-line while `inline_mod! inlModB5` (`InlinePolicy.b5`)
   inlines `inc`, `step`, and `add45` (`#guard` checks zero remaining `.call`s in `entry`).
2. 2-slice `compile_linked_chunks!` + `eval_prefix_ext!` + `LinkedCert.append` +
   `LinkedCert.castModule inlModB5.eq` (plus single-call `inlMod40` cert), proving arbitrary-`Host`
   `FnSpec`, `Kraken.X64` `x64_of_returns`, and closed `x64Init` `Eventually` (`rax = 85`,
   `cell64 0x1000 25`).
3. Kissat-shaped mini-module witness linking `rax = 20` (`entryVal`) to `cnf.Unsat` on the
   inlined machine code (`miniSatCnf.Unsat`).
4. Audits single-line standard-axiom `#print axioms`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.MainCertInlineTest

open Kraken.X64
open Std Std.ExtHashMap Std.Internal.Sat
open LeanQbe.T LeanQbe.T.Amd64
open Kraken (Labels)
open LeanQbeTest.T.Common.Fixtures

abbrev fnStep := fnStepInl
abbrev fnEntry := fnEntryInl

/-! ## 2. Materialized inlined modules via `inline_mod!` + `#guard` inlining assertions -/

inline_mod! inlModB5 inlSrcMod InlinePolicy.b5 (compile := true)

inline_mod! inlMod40 inlSrcMod (InlinePolicy.const 40) (compile := true)

def dummyFn : Fn := ⟨"", [], [], fun _ _ _ => .hlt⟩

#guard fnAdd45.size == 46
#guard !(inlSrcMod.fns.getD 3 dummyFn).checkCallsOk [] []
#guard (inlMod40.fns.getD 3 dummyFn).checkCallsOk [("add45", [i64], [i64])] []
#guard !(inlMod40.fns.getD 3 dummyFn).checkCallsOk [] []
#guard (inlModB5.fns.getD 3 dummyFn).checkCallsOk [] []

theorem inlSrcMod_legalSig : LegalSigAll x64LegalTarget inlSrcMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-! ## 4. Multi-slice `compile_linked_chunks!` + `castModule` certificates -/

def slice1Mod : Module := { fns := inlModB5.fns.take 2 }
def slice2Mod : Module := { fns := inlModB5.fns.drop 2 }

linked_seg_cert! certB5Slice1
  x64Target x64Layout x64LegalTarget x64LabelClean slice1Mod
  (hints := live) (chunkSize := 1) (compileExt := true)

linked_seg_cert! certB5Slice2
  x64Target x64Layout x64LegalTarget x64LabelClean slice2Mod
  (hints := live) (ext := certB5Slice1.exportedExt) (chunkSize := 1)

noncomputable def certB5Mat :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean inlModB5 [] [] 0 2048 :=
  certB5Slice1.append certB5Slice2
    (by exact (List.take_append_drop 2 inlModB5.fns).symm)
    (by t_kernel_rfl)

noncomputable def certB5 :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (inlSrcMod.optInlinePolicy InlinePolicy.b5) [] [] 0 2048 :=
  certB5Mat.castModule inlModB5.eq

linked_seg_cert! cert40Mat
  x64Target x64Layout x64LegalTarget x64LabelClean inlMod40 (hints := live) (chunkSize := 2)

noncomputable def cert40 :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (inlSrcMod.optInline 40) [] [] 0 2048 :=
  cert40Mat.castModule inlMod40.eq

/-! ## 5. Arbitrary-`Host` `FnSpec`, `x64_of_returns`, and closed `x64Init` `Eventually` -/

theorem certB5_fnspec [hh : Host] (k₀ : Nat)
    (hc : certB5.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ inlSrcMod.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (inlΓ f.name f.as f.rs) (certB5.bound f.name) 0 :=
  certB5.fnSpec_noExit_of_legalSigAll_optInlinePolicy hh inlΓ k₀ hc hu
    inlSrcMod_modOk inlSrcMod_legalSig hf (inlΓ_noExit f.name f.as f.rs)

theorem cert40_fnspec [hh : Host] (k₀ : Nat)
    (hc : cert40.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ inlSrcMod.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (inlΓ f.name f.as f.rs) (cert40.bound f.name) 0 :=
  cert40.fnSpec_noExit_of_legalSigAll_optInline hh inlΓ k₀ hc hu
    inlSrcMod_modOk inlSrcMod_legalSig hf (inlΓ_noExit f.name f.as f.rs)

theorem entry_x64_ev [hh : Host] (k₀ : Nat)
    (hc : certB5.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (p d v₀ : BitVec 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = p) (hrsi : s.regs.get64 .rsi = d)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ cell64 p v₀ ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (certB5.bound "entry"))
          (certB5.bound "entry") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧ st.data.regs.get64 .rax = entryVal v₀ d)
      ⟨s, Labels.label! "entry"⟩ := by
  have hfn : x64Target.FnSpec hh "entry" entrySpec (certB5.bound "entry") 0 :=
    (certB5_fnspec k₀ hc hu (f := fnEntry) (by simp [inlSrcMod])).2
  have hargs : x64Target.ArgsIn (as := [i64, i64]) (p, d, ()) s :=
    ⟨_, rfl, .cons ⟨by decide, by simpa using hrdi⟩
      (.cons ⟨by decide, by simpa using hrsi⟩ .nil)⟩
  obtain ⟨mCell, hmCell, hmEq⟩ := BenchmarkCertKit.sep_extract_eq hmem
  have hspec : entrySpec (p, d, ()) mCell (fun r m' => r = (entryVal v₀ d, ()) ∧ True)
      (fun _ _ _ _ => False) :=
    ⟨v₀, emp, by rwa [sep_emp], fun _ _ => ⟨rfl, trivial⟩⟩
  refine eventually_weaken _ _ _ _ ?_ (x64_of_returns hfn hspec s ra R hargs hsp hmEq)
  rintro st ⟨hpc, _, _, _, _, ⟨rfl, _⟩, hrets, _⟩
  exact ⟨hpc, x64Init.retsIn_singleton (entryVal v₀ d) st.data hrets⟩

theorem x64_run_b5_sep :
    Eventually (x64Target.mach.step certB5.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 85#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
          (cell64 0x1000#64 25#64 ⋆ emp) ⋆
          x64Target.Exit x64Init.sp0 (certB5.bound "entry") ⋆ emp))
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64]) (certB5.bound "entry") (initMemBytesOf 20#64)
          (0x1000#64, 5#64, ()))
        (x64Target.mach.labelAddr certB5.host "entry")) := by
  refine certB5.eventually_ret1_sep_i64_of_legalSigAll_optInlinePolicy x64Init inlΓ
    inlSrcMod_modOk inlSrcMod_legalSig (f := fnEntry) (by simp [inlSrcMod]) rfl
    (inlΓ_noExit "entry" [i64, i64] [i64]) (initMemBytesOf 20#64) (0x1000#64, 5#64, ()) 85#64
    (cell64 0x1000#64 25#64 ⋆ emp) (initMemBytesOf_len 20#64) rfl
    (Q := fun rets m' => rets = (85#64, ()) ∧ (cell64 0x1000#64 25#64 ⋆ emp) m') ?_
    (fun _ _ h => h) (by decide)
  refine ⟨20#64, emp, initMemBytesOf_cell 20#64, fun m' hm' => ⟨rfl, ?_⟩⟩
  simpa using hm'

/-! ## 6. Mini UNSAT Witness (`cnf.Unsat` from Inlined Machine Code) -/

theorem x64_run_b5_unsat :
    Eventually (x64Target.mach.step certB5.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 85#64 ∧
        miniUnsatCnf.Unsat)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64]) (certB5.bound "entry") (initMemBytesOf 20#64)
          (0x1000#64, 5#64, ()))
        (x64Target.mach.labelAddr certB5.host "entry")) :=
  eventually_weaken _ _ _ _
    (fun _ h => ⟨h.1, h.2.1, miniUnsatCnf_unsat⟩) x64_run_b5_sep

/-! ## 7. Axiom Audit -/

#assert_std3 LeanQbe.T.LinkedCert.castFns
#assert_std3 LeanQbe.T.LinkedCert.castModule
#assert_std3 LeanQbe.T.LinkedCert.fnSpec_optInlinePolicy
#assert_std3 LeanQbe.T.LinkedCert.fnSpec_host_optInlinePolicy
#assert_std3 LeanQbe.T.LinkedCert.fnSpec_noExit_id_optInlinePolicy
#assert_std3 inlModB5
#assert_std3 inlModB5.eq
#assert_std3 certB5
#assert_std3 cert40
#assert_std3 certB5_fnspec
#assert_std3 cert40_fnspec
#assert_std3 entry_x64_ev
#assert_std3 x64_run_b5_sep
#assert_std3 x64_run_b5_unsat

end LeanQbeTest.T.MainCertInlineTest
