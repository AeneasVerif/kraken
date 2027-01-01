module

public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Examples.BenchmarkCertKit
public import LeanQbe.T.Amd64.CompilerOracle
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Logic.MemLemmas
import Kraken.Mem
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.CompilerOracle
meta import LeanQbe.T.Examples.LitmusProgs

/-!
# Scalar Litmus Suite on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Litmus

open Std Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Examples.Litmus LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.BenchmarkCertKit LeanQbe.T.Amd64
open Kraken (Labels)

open scoped LeanQbe.T

linked_seg_cert! tracerCert  x64Target x64Layout x64LegalTarget x64LabelClean
  tracerModule (hints := CompilerOracle.tracerHints) (compile := true)
linked_seg_cert! ifelseCert  x64Target x64Layout x64LegalTarget x64LabelClean
  ifelseModule (hints := CompilerOracle.ifelseHints) (compile := true)
linked_seg_cert! sumtoCert   x64Target x64Layout x64LegalTarget x64LabelClean
  sumtoModule (hints := CompilerOracle.sumtoHints) (compile := true)
linked_seg_cert! evenoddCert x64Target x64Layout x64LegalTarget x64LabelClean
  evenoddModule (hints := CompilerOracle.evenoddHints) (compile := true)
linked_seg_cert! nestedCert  x64Target x64Layout x64LegalTarget x64LabelClean
  nestedModule (hints := CompilerOracle.nestedHints) (compile := true)
linked_seg_cert! swapCert    x64Target x64Layout x64LegalTarget x64LabelClean
  swapModule (hints := CompilerOracle.swapHints) (compile := true)
linked_seg_cert! spill10Cert x64Target x64Layout x64LegalTarget x64LabelClean
  spill10Module (hints := CompilerOracle.spill10Hints) (compile := true)
linked_seg_cert! callincCert x64Target x64Layout x64LegalTarget x64LabelClean
  callincModule (hints := CompilerOracle.callincHints) (compile := true)
linked_seg_cert! twiceCert   x64Target x64Layout x64LegalTarget x64LabelClean
  twiceModule (hints := CompilerOracle.twiceHints) (exits := ["fail"]) (compile := true)
linked_seg_cert! sumcallCert x64Target x64Layout x64LegalTarget x64LabelClean
  sumcallModule (hints := CompilerOracle.sumcallHints) (compile := true)

@[expose] def tracerHints  : List x64Target.toIsa.Hints := chunksHints tracerCert.chunks
@[expose] def ifelseHints  : List x64Target.toIsa.Hints := chunksHints ifelseCert.chunks
@[expose] def sumtoHints   : List x64Target.toIsa.Hints := chunksHints sumtoCert.chunks
@[expose] def evenoddHints : List x64Target.toIsa.Hints := chunksHints evenoddCert.chunks
@[expose] def nestedHints  : List x64Target.toIsa.Hints := chunksHints nestedCert.chunks
@[expose] def swapHints    : List x64Target.toIsa.Hints := chunksHints swapCert.chunks
@[expose] def spill10Hints : List x64Target.toIsa.Hints := chunksHints spill10Cert.chunks
@[expose] def callincHints : List x64Target.toIsa.Hints := chunksHints callincCert.chunks
@[expose] def twiceHints   : List x64Target.toIsa.Hints := chunksHints twiceCert.chunks
@[expose] def sumcallHints : List x64Target.toIsa.Hints := chunksHints sumcallCert.chunks

/-! ## 1. Compiled Kernel Certificates -/

theorem tracer_check :
    checkCompile x64Target x64Layout x64LegalTarget [] [] 0 tracerModule.fns tracerHints 2048 =
      true := linkedCert_checkCompile tracerCert
theorem ifelse_check :
    checkCompile x64Target x64Layout x64LegalTarget [] [] 0 ifelseModule.fns ifelseHints 2048 =
      true := linkedCert_checkCompile ifelseCert
theorem sumto_check :
    checkCompile x64Target x64Layout x64LegalTarget [] [] 0 sumtoModule.fns sumtoHints 2048 =
      true := linkedCert_checkCompile sumtoCert
theorem evenodd_check :
    checkCompile x64Target x64Layout x64LegalTarget [] [] 0 evenoddModule.fns evenoddHints 2048 =
      true := linkedCert_checkCompile evenoddCert
theorem nested_check :
    checkCompile x64Target x64Layout x64LegalTarget [] [] 0 nestedModule.fns nestedHints 2048 =
      true := linkedCert_checkCompile nestedCert
theorem swap_check :
    checkCompile x64Target x64Layout x64LegalTarget [] [] 0 swapModule.fns swapHints 2048 =
      true := linkedCert_checkCompile swapCert
theorem spill10_check :
    checkCompile x64Target x64Layout x64LegalTarget [] [] 0 spill10Module.fns spill10Hints 2048 =
      true := linkedCert_checkCompile spill10Cert
theorem callinc_check :
    checkCompile x64Target x64Layout x64LegalTarget [] [] 0 callincModule.fns callincHints 2048 =
      true := linkedCert_checkCompile callincCert
theorem twice_check :
    checkCompile x64Target x64Layout x64LegalTarget [] ["fail"] 0 twiceModule.fns twiceHints 2048 =
      true := linkedCert_checkCompile twiceCert
theorem sumcall_check :
    checkCompile x64Target x64Layout x64LegalTarget [] [] 0 sumcallModule.fns sumcallHints 2048 =
      true := linkedCert_checkCompile sumcallCert

@[expose] def tracerCompiled :
    Compiled x64Target x64LegalTarget [] [] 0 tracerModule.fns tracerHints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    [] [] 0 tracerModule.fns tracerHints 2048
    (chunksCode tracerCert.chunks) (chunksBounds tracerCert.chunks)
    (linkedCert_compileModule tracerCert) (linkedCert_checkLit tracerCert)
@[expose] def ifelseCompiled :
    Compiled x64Target x64LegalTarget [] [] 0 ifelseModule.fns ifelseHints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    [] [] 0 ifelseModule.fns ifelseHints 2048
    (chunksCode ifelseCert.chunks) (chunksBounds ifelseCert.chunks)
    (linkedCert_compileModule ifelseCert) (linkedCert_checkLit ifelseCert)
@[expose] def sumtoCompiled :
    Compiled x64Target x64LegalTarget [] [] 0 sumtoModule.fns sumtoHints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    [] [] 0 sumtoModule.fns sumtoHints 2048
    (chunksCode sumtoCert.chunks) (chunksBounds sumtoCert.chunks)
    (linkedCert_compileModule sumtoCert) (linkedCert_checkLit sumtoCert)
@[expose] def evenoddCompiled :
    Compiled x64Target x64LegalTarget [] [] 0 evenoddModule.fns evenoddHints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    [] [] 0 evenoddModule.fns evenoddHints 2048
    (chunksCode evenoddCert.chunks) (chunksBounds evenoddCert.chunks)
    (linkedCert_compileModule evenoddCert) (linkedCert_checkLit evenoddCert)
@[expose] def nestedCompiled :
    Compiled x64Target x64LegalTarget [] [] 0 nestedModule.fns nestedHints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    [] [] 0 nestedModule.fns nestedHints 2048
    (chunksCode nestedCert.chunks) (chunksBounds nestedCert.chunks)
    (linkedCert_compileModule nestedCert) (linkedCert_checkLit nestedCert)
@[expose] def swapCompiled :
    Compiled x64Target x64LegalTarget [] [] 0 swapModule.fns swapHints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    [] [] 0 swapModule.fns swapHints 2048
    (chunksCode swapCert.chunks) (chunksBounds swapCert.chunks)
    (linkedCert_compileModule swapCert) (linkedCert_checkLit swapCert)
@[expose] def spill10Compiled :
    Compiled x64Target x64LegalTarget [] [] 0 spill10Module.fns spill10Hints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    [] [] 0 spill10Module.fns spill10Hints 2048
    (chunksCode spill10Cert.chunks) (chunksBounds spill10Cert.chunks)
    (linkedCert_compileModule spill10Cert) (linkedCert_checkLit spill10Cert)
@[expose] def callincCompiled :
    Compiled x64Target x64LegalTarget [] [] 0 callincModule.fns callincHints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    [] [] 0 callincModule.fns callincHints 2048
    (chunksCode callincCert.chunks) (chunksBounds callincCert.chunks)
    (linkedCert_compileModule callincCert) (linkedCert_checkLit callincCert)
@[expose] def twiceCompiled :
    Compiled x64Target x64LegalTarget [] ["fail"] 0 twiceModule.fns twiceHints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    [] ["fail"] 0 twiceModule.fns twiceHints 2048
    (chunksCode twiceCert.chunks) (chunksBounds twiceCert.chunks)
    (linkedCert_compileModule twiceCert) (linkedCert_checkLit twiceCert)
@[expose] def sumcallCompiled :
    Compiled x64Target x64LegalTarget [] [] 0 sumcallModule.fns sumcallHints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean
    [] [] 0 sumcallModule.fns sumcallHints 2048
    (chunksCode sumcallCert.chunks) (chunksBounds sumcallCert.chunks)
    (linkedCert_compileModule sumcallCert) (linkedCert_checkLit sumcallCert)

/-! ## 2. Module Linking Helpers (`allFns` `Wf` & `supportsSource`) -/

private theorem allFns_supportsSource :
    ∀ f ∈ allFns, (f.earlyOpt).body.supportsSource x64LegalTarget = true := by
  intro f hf
  simp only [allFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tracerCert.supportsAll _ List.mem_cons_self
  · exact ifelseCert.supportsAll _ List.mem_cons_self
  · exact sumtoCert.supportsAll _ List.mem_cons_self
  · exact evenoddCert.supportsAll _ List.mem_cons_self
  · exact nestedCert.supportsAll _ List.mem_cons_self
  · exact swapCert.supportsAll _ List.mem_cons_self
  · exact callincCert.supportsAll _ List.mem_cons_self
  · exact callincCert.supportsAll _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact twiceCert.supportsAll _ List.mem_cons_self
  · exact twiceCert.supportsAll _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact spill10Cert.supportsAll _ List.mem_cons_self
  · exact sumcallCert.supportsAll _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem litmus_single_x64 {hh : Host} {f : Fn} {hints : List x64Target.toIsa.Hints}
    (M : Compiled x64Target x64LegalTarget [] [] 0 [f] hints 2048)
    (hacyc : ({ fns := [f], externs := [], exits := [] } : Module).checkAcyclic = true)
    (hf : f ∈ allFns) (k₀ : Nat) (hc : M.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (has : x64LegalTarget.legalSig f.as = f.as)
    (hrs : x64LegalTarget.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X',
      litmusEnv f.name f.as f.rs args m Q X → litmusEnv f.name f.as f.rs args m Q X') :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (litmusEnv f.name f.as f.rs) (M.bound f.name) 0 :=
  litmus_single_fnspec_gen M hh allFns_supportsSource
    hacyc hf k₀ hc hu has hrs hnoex

/-! ## 3. Generic `FnSpec` and Closed Kraken x64 Theorems -/

section Generic
variable [hh : Host]

theorem tracer_fnspec (k₀ : Nat) (hc : tracerCompiled.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "tracer" ∧
      x64Target.FnSpec hh "tracer" tracerContract (tracerCompiled.bound "tracer") 0 :=
  litmus_single_x64 tracerCompiled tracerModule_acyclic (by simp [allFns]) k₀ hc hu rfl rfl
    (fun _ _ _ _ _ h => h)

theorem ifelse_fnspec (k₀ : Nat) (hc : ifelseCompiled.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "ifelse" ∧
      x64Target.FnSpec hh "ifelse" ifelseContract (ifelseCompiled.bound "ifelse") 0 :=
  litmus_single_x64 ifelseCompiled ifelseModule_acyclic (by simp [allFns]) k₀ hc hu rfl rfl
    (fun _ _ _ _ _ h => h)

theorem sumto_fnspec (k₀ : Nat) (hc : sumtoCompiled.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "sumto" ∧
      x64Target.FnSpec hh "sumto" sumtoContract (sumtoCompiled.bound "sumto") 0 :=
  litmus_single_x64 sumtoCompiled sumtoModule_acyclic (by simp [allFns]) k₀ hc hu rfl rfl
    (fun _ _ _ _ _ h => h)

theorem evenodd_fnspec (k₀ : Nat) (hc : evenoddCompiled.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "evenodd" ∧
      x64Target.FnSpec hh "evenodd" evenoddContract (evenoddCompiled.bound "evenodd") 0 :=
  litmus_single_x64 evenoddCompiled evenoddModule_acyclic (by simp [allFns]) k₀ hc hu rfl rfl
    (fun _ _ _ _ _ h => h)

theorem nested_fnspec (k₀ : Nat) (hc : nestedCompiled.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "nested" ∧
      x64Target.FnSpec hh "nested" nestedContract (nestedCompiled.bound "nested") 0 :=
  litmus_single_x64 nestedCompiled nestedModule_acyclic (by simp [allFns]) k₀ hc hu rfl rfl
    (fun _ _ _ _ _ h => h)

theorem swap_fnspec (k₀ : Nat) (hc : swapCompiled.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "swap" ∧
      x64Target.FnSpec hh "swap" swapContract (swapCompiled.bound "swap") 0 :=
  litmus_single_x64 swapCompiled swapModule_acyclic (by simp [allFns]) k₀ hc hu rfl rfl
    (fun _ _ _ _ _ h => h)

theorem spill10_fnspec (k₀ : Nat) (hc : spill10Compiled.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "spill10" ∧
      x64Target.FnSpec hh "spill10" spill10Contract (spill10Compiled.bound "spill10") 0 :=
  litmus_single_x64 spill10Compiled spill10Module_acyclic (by simp [allFns]) k₀ hc hu rfl rfl
    (fun _ _ _ _ _ h => h)

theorem callinc_module_fnspec (k₀ : Nat)
    (hc : callincCompiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {fn : Fn} (hf : fn ∈ callincModule.fns) :
    x64Target.Defined hh fn.name ∧
      x64Target.FnSpec hh fn.name (litmusEnv fn.name fn.as fn.rs)
        (callincCompiled.bound fn.name) 0 :=
  litmus_twoFn_fnspec_gen callincModule rfl callincModule_acyclic ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (fun g hg => by simp [callincModule] at hg; rcases hg with rfl | rfl <;> simp [allFns])
    (fun g hg => by
      simp [callincModule] at hg; rcases hg with rfl | rfl <;> exact fun _ _ _ _ _ h => h)
    callincCompiled hh rfl allFns_supportsSource k₀ hc hu hf

theorem sumcall_module_fnspec (k₀ : Nat)
    (hc : sumcallCompiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {fn : Fn} (hf : fn ∈ sumcallModule.fns) :
    x64Target.Defined hh fn.name ∧
      x64Target.FnSpec hh fn.name (litmusEnv fn.name fn.as fn.rs)
        (sumcallCompiled.bound fn.name) 0 :=
  litmus_twoFn_fnspec_gen sumcallModule rfl sumcallModule_acyclic ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (fun g hg => by simp [sumcallModule] at hg; rcases hg with rfl | rfl <;> simp [allFns])
    (fun g hg => by
      simp [sumcallModule] at hg; rcases hg with rfl | rfl <;> exact fun _ _ _ _ _ h => h)
    sumcallCompiled hh rfl allFns_supportsSource k₀ hc hu hf

theorem twice_module_fnspec (k₀ : Nat)
    (hc : twiceCompiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hfail : x64Target.Defined hh "fail") {fn : Fn} (hf : fn ∈ twiceModule.fns) :
    x64Target.Defined hh fn.name ∧
      x64Target.FnSpec hh fn.name (litmusEnv fn.name fn.as fn.rs)
        (twiceCompiled.bound fn.name) 0 :=
  twice_module_fnspec_gen twiceCompiled hh rfl
    allFns_supportsSource k₀ hc hu hfail hf

/-- End-to-end correctness of `tracer` on Kraken x64 (`cell64 p v0 ↦ cell64 p (a + b)`). -/
theorem tracer_x64_correct (k₀ : Nat) (hc : tracerCompiled.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (a b p v0 : BitVec 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (ha : s.regs.get64 .rdi = a) (hb : s.regs.get64 .rsi = b) (hpp : s.regs.get64 .rdx = p)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ cell64 p v0 ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (tracerCompiled.bound "tracer"))
          (tracerCompiled.bound "tracer") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧ st.data.regs.get64 .rax = a + b ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.dmem =⋆ cell64 p (a + b) ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (tracerCompiled.bound "tracer"))
            (tracerCompiled.bound "tracer" + 8) ⋆ R))
      ⟨s, Labels.label! "tracer"⟩ :=
  litmus_tracer_abi_correct x64BenchAbi hh tracerCompiled
    allFns_supportsSource k₀ hc hu a b p v0 s ra R ha hb hpp hsp hmem

/-- End-to-end correctness of `sumto` on Kraken x64. -/
theorem sumto_x64_correct (k₀ : Nat) (hc : sumtoCompiled.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (n : BitVec 64) (hn : n.toNat < 2 ^ 32)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = n) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (sumtoCompiled.bound "sumto"))
          (sumtoCompiled.bound "sumto") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧ st.data.regs.get64 .rax = tri n.toNat ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.dmem =⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (sumtoCompiled.bound "sumto"))
            (sumtoCompiled.bound "sumto" + 8) ⋆ R))
      ⟨s, Labels.label! "sumto"⟩ :=
  litmus_ret1_abi_correct x64BenchAbi hh (sumto_fnspec k₀ hc hu).2
    ⟨hn, rfl, emp_iff.mpr rfl⟩ s ra R hrdi hsp hmem

/-- End-to-end correctness of `callinc` on Kraken x64. -/
theorem callinc_x64_correct (k₀ : Nat)
    (hc : callincCompiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (a b : BitVec 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (ha : s.regs.get64 .rdi = a) (hb : s.regs.get64 .rsi = b)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (callincCompiled.bound "callinc"))
          (callincCompiled.bound "callinc") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧ st.data.regs.get64 .rax = a + 1 + b ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.dmem =⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (callincCompiled.bound "callinc"))
            (callincCompiled.bound "callinc" + 8) ⋆ R))
      ⟨s, Labels.label! "callinc"⟩ :=
  litmus_ret2_abi_correct x64BenchAbi hh
    (sym := "callinc") (b := callincCompiled.bound "callinc") (spec := callincContract)
    (callinc_module_fnspec k₀ hc hu (fn := callinc) (by simp [callincModule])).2
    ⟨rfl, emp_iff.mpr rfl⟩ s ra R ha hb hsp hmem

/-- End-to-end correctness of `twice` (including abnormal exit `"fail"`) on Kraken x64. -/
theorem twice_x64_correct (k₀ : Nat)
    (hc : twiceCompiled.code.IsInfixAt Host.prog k₀)
    (hfail : x64Target.Defined hh "fail") (hu : Host.LabelsUnique)
    (a b : BitVec 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (ha : s.regs.get64 .rdi = a) (hb : s.regs.get64 .rsi = b)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (twiceCompiled.bound "twice"))
          (twiceCompiled.bound "twice") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        (Truthy a ∧ Truthy b ∧ st.pc = ra ∧ st.data.regs.get64 .rax = a + b ∧
          (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
            st.data.regs.get64 r = s.regs.get64 r) ∧
          st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64) ∨
        ((¬Truthy a ∧ st.pc = Labels.label! "fail" ∧ st.data.regs.get64 .rdi = a ∧
          (st.data.regs.get64 .rsp + 8#64).toNat % 16 = 0) ∨
         (Truthy a ∧ ¬Truthy b ∧ st.pc = Labels.label! "fail" ∧ st.data.regs.get64 .rdi = b ∧
          (st.data.regs.get64 .rsp + 8#64).toNat % 16 = 0)))
      ⟨s, Labels.label! "twice"⟩ :=
  litmus_twice_abi_correct x64BenchAbi hh twiceCompiled
    allFns_supportsSource k₀ hc hfail hu a b s ra R ha hb hsp hmem

/-- End-to-end correctness of `spill10` on Kraken x64. -/
theorem spill10_x64_correct (k₀ : Nat) (hc : spill10Compiled.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (a b : BitVec 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (ha : s.regs.get64 .rdi = a) (hb : s.regs.get64 .rsi = b)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (spill10Compiled.bound "spill10"))
          (spill10Compiled.bound "spill10") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧ st.data.regs.get64 .rax = spill10Val a b ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.dmem =⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (spill10Compiled.bound "spill10"))
            (spill10Compiled.bound "spill10" + 8) ⋆ R))
      ⟨s, Labels.label! "spill10"⟩ :=
  litmus_ret2_abi_correct x64BenchAbi hh (spill10_fnspec k₀ hc hu).2
    ⟨rfl, emp_iff.mpr rfl⟩ s ra R ha hb hsp hmem

/-- End-to-end correctness of `sumcall` (call in loop body) on Kraken x64. -/
theorem sumcall_x64_correct (k₀ : Nat)
    (hc : sumcallCompiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (n b : BitVec 64) (hn : n.toNat < 2 ^ 32)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = n) (hrsi : s.regs.get64 .rsi = b)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (sumcallCompiled.bound "sumcall"))
          (sumcallCompiled.bound "sumcall") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧ st.data.regs.get64 .rax = tri n.toNat + n + b ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.dmem =⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (sumcallCompiled.bound "sumcall"))
            (sumcallCompiled.bound "sumcall" + 8) ⋆ R))
      ⟨s, Labels.label! "sumcall"⟩ :=
  litmus_ret2_abi_correct x64BenchAbi hh
    (sym := "sumcall") (b := sumcallCompiled.bound "sumcall") (spec := sumcallContract)
    (sumcall_module_fnspec k₀ hc hu (fn := sumcall) (by simp [sumcallModule])).2
    ⟨hn, rfl, emp_iff.mpr rfl⟩ s ra R hrdi hrsi hsp hmem

end Generic

/-! ## 4. Concrete SysV x64 Execution Witnesses -/

abbrev zeros8 : List UInt8 := Examples.BenchmarkCertKit.zeros8

abbrev tracerHost : Host := tracerCompiled.host
@[expose] def tracerState0 : MachineData :=
  x64Init.initState (as := [i64, i64, i64]) (tracerCompiled.bound "tracer") zeros8
    (40#64, 2#64, 0x1000#64, ())

attribute [local instance] tracerHost in
theorem tracer_x64_nonvacuous :
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 42#64 ∧
        (st.data.dmem =⋆ cell64 0x1000#64 42#64 ⋆
          region (0x0ff8#64 - BitVec.ofNat 64 (tracerCompiled.bound "tracer"))
            (tracerCompiled.bound "tracer" + 8) ⋆ emp))
      ⟨tracerState0, Labels.label! "tracer"⟩ :=
  abi_run_ret1_sep_i64 x64BenchAbi tracerCompiled
    (tracer_fnspec 0 tracerCompiled.code_infix_host tracerCompiled.labelsUnique).2
    zeros8 (40#64, 2#64, 0x1000#64, ()) 42#64 (cell64 0x1000#64 42#64) (by decide)
    (x64BenchAbi.assignArgs_i64 3 (by decide))
    (tracer_spec_ok 40#64 2#64 0x1000#64 0#64 rfl) fun _ _ h => h

abbrev sumtoHost : Host := sumtoCompiled.host
@[expose] def sumtoState : MachineData :=
  x64Init.initState (as := [i64]) (sumtoCompiled.bound "sumto") [] (3#64, ())

attribute [local instance] sumtoHost in
theorem sumto_x64_nonvacuous :
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 6#64)
      ⟨sumtoState, Labels.label! "sumto"⟩ :=
  abi_run_ret1_i64 x64BenchAbi sumtoCompiled
    (sumto_fnspec 0 sumtoCompiled.code_infix_host sumtoCompiled.labelsUnique).2
    [] (3#64, ()) 6#64 (by decide) (x64BenchAbi.assignArgs_i64 1 (by decide))
    (Q := fun r _ => r = (6#64, ())) ⟨by decide, rfl⟩ fun _ _ h => h

abbrev callincHost : Host := callincCompiled.host
@[expose] def callincState : MachineData :=
  x64Init.initState (as := [i64, i64]) (callincCompiled.bound "callinc") [] (40#64, 1#64, ())

attribute [local instance] callincHost in
theorem callinc_x64_nonvacuous :
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 42#64)
      ⟨callincState, Labels.label! "callinc"⟩ :=
  abi_run_ret1_i64 x64BenchAbi callincCompiled
    (callinc_module_fnspec 0 callincCompiled.code_infix_host callincCompiled.labelsUnique
      (fn := callinc) (by simp [callincModule])).2
    [] (40#64, 1#64, ()) 42#64 (by decide) (x64BenchAbi.assignArgs_i64 2 (by decide))
    (Q := fun r _ => r = (42#64, ())) rfl fun _ _ h => h

abbrev twiceHost : Host := twiceCompiled.host
@[expose] def twiceState (a b : BitVec 64) : MachineData :=
  x64Init.initState (as := [i64, i64]) (twiceCompiled.bound "twice") [] (a, b, ())

attribute [local instance] twiceHost in
theorem twice_x64_nonvacuous_exit :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Labels.label! "fail" ∧ st.data.regs.get64 .rdi = 0#64)
      ⟨twiceState 20#64 0#64, Labels.label! "twice"⟩ :=
  litmus_twice_exit_abi_nonvacuous x64BenchAbi twiceCompiled
    allFns_supportsSource

abbrev spill10Host : Host := spill10Compiled.host
@[expose] def spill10State : MachineData :=
  x64Init.initState (as := [i64, i64]) (spill10Compiled.bound "spill10") [] (10#64, 7#64, ())

attribute [local instance] spill10Host in
theorem spill10_x64_nonvacuous :
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = spill10Val 10#64 7#64)
      ⟨spill10State, Labels.label! "spill10"⟩ :=
  abi_run_ret1_i64 x64BenchAbi spill10Compiled
    (spill10_fnspec 0 spill10Compiled.code_infix_host spill10Compiled.labelsUnique).2
    [] (10#64, 7#64, ()) (spill10Val 10#64 7#64) (by decide)
    (x64BenchAbi.assignArgs_i64 2 (by decide))
    (Q := fun r _ => r = (spill10Val 10#64 7#64, ())) rfl fun _ _ h => h

abbrev sumcallHost : Host := sumcallCompiled.host
@[expose] def sumcallState : MachineData :=
  x64Init.initState (as := [i64, i64]) (sumcallCompiled.bound "sumcall") [] (3#64, 10#64, ())

attribute [local instance] sumcallHost in
theorem sumcall_x64_nonvacuous :
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 19#64)
      ⟨sumcallState, Labels.label! "sumcall"⟩ :=
  abi_run_ret1_i64 x64BenchAbi sumcallCompiled
    (sumcall_module_fnspec 0 sumcallCompiled.code_infix_host sumcallCompiled.labelsUnique
      (fn := sumcall) (by simp [sumcallModule])).2
    [] (3#64, 10#64, ()) 19#64 (by decide) (x64BenchAbi.assignArgs_i64 2 (by decide))
    (Q := fun r _ => r = (19#64, ())) ⟨by decide, rfl⟩ fun _ _ h => h

end LeanQbe.T.Amd64.Litmus
