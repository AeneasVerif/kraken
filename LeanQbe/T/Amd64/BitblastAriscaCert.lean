/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.MainCertInlineProof
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.ALinked
import LeanQbe.T.FlatLemmas

/-!
# SysV x64 Modular Certificate & `ModuleOk`-Parametric Lifts for `Bitblast + ARiSCA`

Exports standalone signature legality (`ba_x64_legalSigAll`), stack-bound (`ba_x64_bound_le`), and
emitter equality (`ba_x64_emit_eq`), together with `ModuleOk`-parameterized `Defined` + `FnSpec`
and concrete Kraken x64 `Eventually` lifts for `"bv_solve_bytes_art"` over `ALinked.baCert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.BitblastAriscaCert

open LeanQbe.T LeanQbe.T.BenchmarkCertKit LeanQbe.T.Amd64 Kraken
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Build.Amd64

/-- Static signature legality for `ALinked.baMod` (`114` fns) under `x64LegalTarget`. -/
theorem ba_x64_legalSigAll : LegalSigAll x64LegalTarget ALinked.baMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee for `"bv_solve_bytes_art"` in `ALinked.baCert`. -/
theorem ba_x64_bound_le : ALinked.baCert.bound "bv_solve_bytes_art" ≤ 2048 :=
  ALinked.ba_bound_le

/-- Kernel-proven emission equality tying `AEmitData.{fns, hints}` to `ALinked.baCert`. -/
theorem ba_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        AEmitData.fns AEmitData.hints =
      Except.ok (ALinked.baCert.code, ALinked.baCert.bounds) :=
  ALinked.ba_emit_eq

section Generic
variable [hh : Host]

/-- Whole-module `x64Target.Defined` + `x64Target.FnSpec` over any `ModuleOk Γ ALinked.baMod`. -/
theorem ba_x64_module_fnSpec_of_moduleOk (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) (k₀ : Nat)
    (hc : ALinked.baCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ ALinked.baMod.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (Γ f.name f.as f.rs) (ALinked.baCert.bound f.name) 0 := by
  have ⟨hacyc, hwf, hwp⟩ := moduleOk_parts hM
  exact ALinked.baCert.fnSpec_noExit_of_legalSigAll hh Γ k₀ hc hu hacyc hwf
    ba_x64_legalSigAll hwp hf (hnoex f hf)

/-- Entry `Defined` + `FnSpec` for `"bv_solve_bytes_art"`, parametric over `ModuleOk`. -/
theorem ba_x64_entry_fnSpec_of_moduleOk (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) (k₀ : Nat)
    (hc : ALinked.baCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique) :
    x64Target.Defined hh "bv_solve_bytes_art" ∧
      x64Target.FnSpec hh "bv_solve_bytes_art"
        (Γ "bv_solve_bytes_art" [i64, i64, i64, i64, i64, i64] [i64])
        (ALinked.baCert.bound "bv_solve_bytes_art") 0 :=
  ba_x64_module_fnSpec_of_moduleOk Γ hM hnoex k₀ hc hu bvSolveBytesArtFn_mem

/-- Closed SysV x64 Kraken `Eventually` lift for `"bv_solve_bytes_art"` (`rdi..r9 → rax`). -/
theorem ba_x64_entry_eventually_of_moduleOk (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) (k₀ : Nat)
    (hc : ALinked.baCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (prog_ptr prog_len art_ptr art_len work_ptr work_cap : BitVec 64)
    {m : Mem 64} {Q : Post [i64]}
    (hspec : Γ "bv_solve_bytes_art" [i64, i64, i64, i64, i64, i64] [i64]
      (prog_ptr, prog_len, art_ptr, art_len, work_ptr, work_cap, ()) m Q
      (fun _ _ _ _ => False))
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = prog_ptr) (hrsi : s.regs.get64 .rsi = prog_len)
    (hrdx : s.regs.get64 .rdx = art_ptr) (hrcx : s.regs.get64 .rcx = art_len)
    (hr8 : s.regs.get64 .r8 = work_ptr) (hr9 : s.regs.get64 .r9 = work_cap)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_art"))
        (ALinked.baCert.bound "bv_solve_bytes_art") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ m', Q (st.data.regs.get64 .rax, ()) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_art"))
              (ALinked.baCert.bound "bv_solve_bytes_art" + 8) ⋆ R))
      ⟨s, Labels.label "bv_solve_bytes_art"⟩ :=
  abi_of_returns_ret1_q x64BenchAbi hh
    (ba_x64_entry_fnSpec_of_moduleOk Γ hM hnoex k₀ hc hu).2
    hspec s ra R (x64BenchAbi.argsIn_6 hrdi hrsi hrdx hrcx hr8 hr9) hsp hmem

end Generic

/-- Self-contained `Defined` + `FnSpec` for every function on `ALinked.baCert.host`. -/
theorem ba_x64_host_module_fnSpec_of_moduleOk (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) {f : Fn} (hf : f ∈ ALinked.baMod.fns) :
    x64Target.Defined ALinked.baCert.host f.name ∧
      x64Target.FnSpec ALinked.baCert.host f.name (Γ f.name f.as f.rs)
        (ALinked.baCert.bound f.name) 0 :=
  ba_x64_module_fnSpec_of_moduleOk (hh := ALinked.baCert.host) Γ hM hnoex 0
    ALinked.baCert.code_infix_host ALinked.baCert.labelsUnique hf

/-- Self-contained `Defined` + `FnSpec` for `"bv_solve_bytes_art"` on `ALinked.baCert.host`. -/
theorem ba_x64_host_entry_fnSpec_of_moduleOk (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) :
    x64Target.Defined ALinked.baCert.host "bv_solve_bytes_art" ∧
      x64Target.FnSpec ALinked.baCert.host "bv_solve_bytes_art"
        (Γ "bv_solve_bytes_art" [i64, i64, i64, i64, i64, i64] [i64])
        (ALinked.baCert.bound "bv_solve_bytes_art") 0 :=
  ba_x64_host_module_fnSpec_of_moduleOk Γ hM hnoex bvSolveBytesArtFn_mem

/-- Concrete `x64Init` execution runner on `ALinked.baCert.host` for `"bv_solve_bytes_art"`. -/
theorem ba_x64_entry_run_ret1_of_moduleOk (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g)
    (bsMem : List UInt8) (args : Tup Val [i64, i64, i64, i64, i64, i64])
    (v : BitVec 64) (hlen : bsMem.length ≤ 8192) {Q : Post [i64]}
    (hspec : Γ "bv_solve_bytes_art" [i64, i64, i64, i64, i64, i64] [i64]
      args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) :
    Eventually (x64Target.mach.step ALinked.baCert.host)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = v)
      ⟨x64Init.initState (ALinked.baCert.bound "bv_solve_bytes_art") bsMem args,
        x64Target.mach.labelAddr ALinked.baCert.host "bv_solve_bytes_art"⟩ :=
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, hrets⟩ => ⟨hpc, x64BenchAbi.retGpr_eq_of_retsIn hrets⟩)
    (ALinked.baCert.run_ret1 x64BenchAbi.init (ba_x64_host_entry_fnSpec_of_moduleOk Γ hM hnoex).2
      bsMem args v (Nat.le_trans hlen x64BenchAbi.maxMem_ge)
      (x64BenchAbi.assignArgs_i64 6 (by decide)) hspec hQ x64BenchAbi.maxStack_ge)

end LeanQbe.T.Amd64.BitblastAriscaCert
