/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.BenchAbi
public import LeanQbe.T.MainCertInlineProof
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked
import LeanQbe.T.FlatLemmas

/-!
# AAPCS64 Arm64 Modular Certificate & `ModuleOk`-Parametric Lifts for `Bitblast + ARiSCA`

Exports standalone signature legality (`ba_arm64_legalSigAll`), stack-bound (`ba_arm64_bound_le`),
and emitter equality (`ba_arm64_emit_eq`), together with `ModuleOk`-parameterized `Defined` +
`FnSpec` and concrete Kraken AArch64 `Eventually` lifts for `"bv_solve_bytes_art"` over
`ALinked.baCert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.BitblastAriscaCert

open LeanQbe.T LeanQbe.T.BenchmarkCertKit LeanQbe.T.Arm64 Kraken
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Build.Arm64

/-- Static signature legality for `ALinked.baMod` (`114` fns) under `armLegalTarget`. -/
theorem ba_arm64_legalSigAll : LegalSigAll armLegalTarget ALinked.baMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee for `"bv_solve_bytes_art"` in `ALinked.baCert`. -/
theorem ba_arm64_bound_le : ALinked.baCert.bound "bv_solve_bytes_art" ≤ 2048 :=
  ALinked.ba_bound_le

/-- Kernel-proven emission equality tying `AEmitData.{fns, hints}` to `ALinked.baCert`. -/
theorem ba_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        AEmitData.fns AEmitData.hints =
      Except.ok (ALinked.baCert.code, ALinked.baCert.bounds) :=
  ALinked.ba_emit_eq

section Generic
variable [hh : Host]

/-- Whole-module `armTarget.Defined` + `armTarget.FnSpec` over any `ModuleOk Γ ALinked.baMod`. -/
theorem ba_arm64_module_fnSpec_of_moduleOk (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) (k₀ : Nat)
    (hc : ALinked.baCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ ALinked.baMod.fns) :
    armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (Γ f.name f.as f.rs) (ALinked.baCert.bound f.name) 0 := by
  have ⟨hacyc, hwf, hwp⟩ := moduleOk_parts hM
  exact ALinked.baCert.fnSpec_noExit_of_legalSigAll hh Γ k₀ hc hu hacyc hwf
    ba_arm64_legalSigAll hwp hf (hnoex f hf)

/-- Entry `Defined` + `FnSpec` for `"bv_solve_bytes_art"`, parametric over `ModuleOk`. -/
theorem ba_arm64_entry_fnSpec_of_moduleOk (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) (k₀ : Nat)
    (hc : ALinked.baCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique) :
    armTarget.Defined hh "bv_solve_bytes_art" ∧
      armTarget.FnSpec hh "bv_solve_bytes_art"
        (Γ "bv_solve_bytes_art" [i64, i64, i64, i64, i64, i64] [i64])
        (ALinked.baCert.bound "bv_solve_bytes_art") 0 :=
  ba_arm64_module_fnSpec_of_moduleOk Γ hM hnoex k₀ hc hu bvSolveBytesArtFn_mem

/-- Closed AAPCS64 Arm64 Kraken `Eventually` lift for `"bv_solve_bytes_art"` (`X0..X5 → X0`). -/
theorem ba_arm64_entry_eventually_of_moduleOk (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) (k₀ : Nat)
    (hc : ALinked.baCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (prog_ptr prog_len art_ptr art_len work_ptr work_cap : BitVec 64)
    {m : Mem 64} {Q : Post [i64]}
    (hspec : Γ "bv_solve_bytes_art" [i64, i64, i64, i64, i64, i64] [i64]
      (prog_ptr, prog_len, art_ptr, art_len, work_ptr, work_cap, ()) m Q
      (fun _ _ _ _ => False))
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = prog_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = prog_len)
    (hx2 : (s.regs.getXReg .X2).toBitVec = art_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = art_len)
    (hx4 : (s.regs.getXReg .X4).toBitVec = work_ptr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = work_cap)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_art"))
        (ALinked.baCert.bound "bv_solve_bytes_art") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ∃ m', Q ((st.data.regs.getXReg .X0).toBitVec, ()) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_art"))
              (ALinked.baCert.bound "bv_solve_bytes_art") ⋆ R))
      ⟨s, Labels.label "bv_solve_bytes_art"⟩ :=
  abi_of_returns_ret1_q arm64BenchAbi hh
    (ba_arm64_entry_fnSpec_of_moduleOk Γ hM hnoex k₀ hc hu).2
    hspec s ra R (arm64BenchAbi.argsIn_6 hx0 hx1 hx2 hx3 hx4 hx5) ⟨hra, hsp⟩ hmem

end Generic

/-- Self-contained `Defined` + `FnSpec` for every function on `ALinked.baCert.host`. -/
theorem ba_arm64_host_module_fnSpec_of_moduleOk (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) {f : Fn} (hf : f ∈ ALinked.baMod.fns) :
    armTarget.Defined ALinked.baCert.host f.name ∧
      armTarget.FnSpec ALinked.baCert.host f.name (Γ f.name f.as f.rs)
        (ALinked.baCert.bound f.name) 0 :=
  ba_arm64_module_fnSpec_of_moduleOk (hh := ALinked.baCert.host) Γ hM hnoex 0
    ALinked.baCert.code_infix_host ALinked.baCert.labelsUnique hf

/-- Self-contained `Defined` + `FnSpec` for `"bv_solve_bytes_art"` on `ALinked.baCert.host`. -/
theorem ba_arm64_host_entry_fnSpec_of_moduleOk (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g) :
    armTarget.Defined ALinked.baCert.host "bv_solve_bytes_art" ∧
      armTarget.FnSpec ALinked.baCert.host "bv_solve_bytes_art"
        (Γ "bv_solve_bytes_art" [i64, i64, i64, i64, i64, i64] [i64])
        (ALinked.baCert.bound "bv_solve_bytes_art") 0 :=
  ba_arm64_host_module_fnSpec_of_moduleOk Γ hM hnoex bvSolveBytesArtFn_mem

/-- Concrete `armInit` execution runner on `ALinked.baCert.host` for `"bv_solve_bytes_art"`. -/
theorem ba_arm64_entry_run_ret1_of_moduleOk (Γ : Env) (hM : ModuleOk Γ ALinked.baMod)
    (hnoex : ∀ g ∈ ALinked.baMod.fns, InlNoExit Γ g)
    (bsMem : List UInt8) (args : Tup Val [i64, i64, i64, i64, i64, i64])
    (v : BitVec 64) (hlen : bsMem.length ≤ 8192) {Q : Post [i64]}
    (hspec : Γ "bv_solve_bytes_art" [i64, i64, i64, i64, i64, i64] [i64]
      args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) :
    Eventually (armTarget.mach.step ALinked.baCert.host)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = v)
      ⟨armInit.initState (ALinked.baCert.bound "bv_solve_bytes_art") bsMem args,
        armTarget.mach.labelAddr ALinked.baCert.host "bv_solve_bytes_art"⟩ :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hrets⟩ => ⟨hpc, arm64BenchAbi.retGpr_eq_of_retsIn hrets⟩)
    (ALinked.baCert.run_ret1 arm64BenchAbi.init
      (ba_arm64_host_entry_fnSpec_of_moduleOk Γ hM hnoex).2
      bsMem args v (Nat.le_trans hlen arm64BenchAbi.maxMem_ge)
      (arm64BenchAbi.assignArgs_i64 6 (by decide)) hspec hQ arm64BenchAbi.maxStack_ge)

end LeanQbe.T.Arm64.BitblastAriscaCert
