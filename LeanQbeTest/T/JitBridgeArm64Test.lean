module

import LeanQbe.T.Arm64.Asm.JitBridge
import LeanQbe.T.Arm64.LratBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.BenchmarkCertKit
import LeanQbe.T.Examples.LratBytes
import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
import LeanQbeTest.T.Common.Fixtures
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertElab
meta import Lean
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.TargLemmas
meta import LeanQbe.T.Arm64.Asm.Lower
meta import LeanQbe.T.Arm64.Asm.LowerSound
meta import LeanQbe.T.Arm64.Asm.Decode
meta import LeanQbe.T.Arm64.Asm.JitImage
meta import LeanQbe.T.Arm64.Asm.JitBridge
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Arm64.LratBytes
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End AAPCS64 AArch64 `JitBridge` Verification Tests (`JitBridgeArm64Test`)

Exercises `LeanQbe.T.Arm64.Asm.JitBridge` end-to-end (`<= std3`, zero FFI externs, `0`
`Kissat/Build/*` rebuilds):
1. Compiles a real 6-function AArch64 `LinkedCert` (`armJitCert` on `certMod`) and 2-function
   `LinkedCertScc` (`armJitScc` on `sccSampleMod`), instantiating `jitImage_linkedCert_sound_src`,
   `jitImage_linkedCertScc_sound_src`, `jitImage_ofObj_linkedCert_sound_src`, and
   `JitExecSpec.eventually_returns` at exact JIT entry PC `baseAddr + Int64.ofNat off`.
2. Upgrades pre-verified `LeanQbe.T.Arm64.LratBytes.lratCert` with zero re-proofs to
   `jit_lrat_check_bytes_unsat_sound` and `jit_ofObj_lrat_check_bytes_unsat_sound`.
3. Proves the parametric `KissatUnsatPkg` JIT UNSAT soundness corollaries
   (`jit_kissat_unsat_sound` and `jit_ofObj_kissat_unsat_sound`), showing how ANY closed
   `KissatPlain` / `KissatFidelity` / `bv_solve` AArch64 `LinkedCert` plugs in with zero re-proofs.
4. Exercises `.p2align 4` + 8-byte aligned inline literal-pool bytes
   (`jitImage_ofArm64_refines_host` + `JitCodeLoaded.pool_sound`), live `MetaM` lowering +
   `toObj`/`ofObj` roundtrips, `Common.AxiomAudit.checkAllowedAxioms` (`<= std3`, `0 unsafe`),
   `Common.AxiomAudit.checkNoForbiddenMods` (`0` x86-64 leakage), and `#print axioms`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.JitBridgeArm64Test

open Std Std.ExtHashMap Std.Sat
open Lean Lean.Meta
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Asm LeanQbe.T.Asm
open LeanQbe.T.LinkRec
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Spec
open Kraken
open LeanQbeTest.T.Common.Fixtures
open LeanQbeTest.T.Common.AxiomAudit

/-! ## 1. Compiled `LinkedCert` & `LinkedCertScc` Certificates on `armTarget` -/

compile_linked_chunks! armJitCert
  armTarget armLayout armLegalTarget armLabelClean certMod 2 (compile := true)

theorem certMod_legalSig_arm : LegalSigAll armLegalTarget certMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

def sccSampleMod : BudgetModule :=
  { fns := [⟨fnScale, 8, 8⟩, ⟨fnInc, 8, 8⟩] }

theorem sccSampleMod_wf : ∀ f ∈ sccSampleMod.toModule.fns, f.Wf := by
  intro f hf
  simp [sccSampleMod, BudgetModule.toModule] at hf
  rcases hf with rfl | rfl
  · exact fnScale_wf
  · exact fnInc_wf

theorem sccSampleMod_legalSig_arm : LegalSigAll armLegalTarget sccSampleMod.toModule.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

compile_linked_budget_scc! armJitScc
  armTarget armLayout armLegalTarget armLabelClean sccSampleMod 1 (maxBound := 256)
  (compile := true)

/-! ## 2. Concrete `LinkedCert` & `LinkedCertScc` JIT Soundness at Exact Entry PC -/

/-- Concrete Kraken AArch64 `Eventually (step1 h.exe)` JIT execution theorem for `armJitCert`
(`main_entry(p, d) = mainVal v d`) starting at exact JIT function pointer
`baseAddr + Int64.ofNat off`, together with `JitCodeLoaded` (code + literal pool). -/
theorem armJitCert_main_jit_eventually
    {img : JitImage}
    (himg : ofArm64 ["main_entry"] armJitCert.code false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (p v d : BitVec 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = p) (hx1 : (s.regs.getXReg .X1).toBitVec = d)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ cell64 p v ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armJitCert.bound "main_entry"))
        (armJitCert.bound "main_entry") ⋆ R) :
    ∃ (lm : LoweredModule) (h : _root_.Host) (off : Nat),
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      img.entry? "main_entry" = some off ∧
      off ≤ img.text.size ∧
      Eventually (step1 h.exe)
        (fun st =>
          st.pc = ra ∧
          (st.data.regs.getXReg .X0).toBitVec = mainVal v d ∧
          (st.data.dmem =⋆ cell64 p (pairMem v d) ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (armJitCert.bound "main_entry"))
              (armJitCert.bound "main_entry") ⋆ R))
        ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have himg' : ofArm64 ["main_entry"]
      (armJitCert.code ++ ([] : List Sym).map armTarget.frame.label) false = .ok img := by
    simpa only [List.map_nil, List.append_nil] using himg
  obtain ⟨_, _, _, _, _, hexecAll⟩ :=
    jitImage_linkedCert_sound_src armJitCert himg' baseAddr hfit certΓ
      certMod_acyclic certMod_wf certMod_wp certMod_legalSig_arm
      (fun f _ => certΓ_noExit f.name f.as f.rs)
  have hexec := hexecAll fnMain fnMain_mem_certMod (by simp [fnMain])
  change JitExecSpec Arm64DecodeRel img baseAddr "main_entry" mainSpec
    (armJitCert.bound "main_entry") 0 at hexec
  obtain ⟨m, hm, hmEq⟩ := BenchmarkCertKit.sep_extract_eq hmem
  have hargs : armTarget.ArgsIn (as := [i64, i64]) (p, d, ()) s :=
    ⟨_, rfl,
      .cons ⟨by decide, by simpa [get_reg] using hx0⟩
        (.cons ⟨by decide, by simpa [get_reg] using hx1⟩ .nil)⟩
  have hspec : mainSpec (p, d, ()) m
      (fun (r, ()) m' => r = mainVal v d ∧ cell64 p (pairMem v d) m')
      (fun _ _ _ _ => False) :=
    ⟨v, emp, by rwa [sep_emp], fun _ hm' => ⟨rfl, by rwa [sep_emp] at hm'⟩⟩
  obtain ⟨lm, h, off, hload, hent, hoff, hev⟩ :=
    hexec.eventually_returns hspec s ra R hargs hra hsp hmEq
  refine ⟨lm, h, off, hload, hent, hoff, eventually_weaken _ _ _ _ ?_ hev⟩
  rintro st ⟨hpc, _, _, ⟨r, ⟨⟩⟩, m', ⟨rfl, hm'⟩, hrets, hmem'⟩
  have hx0' : (st.data.regs.getXReg .X0).toBitVec = mainVal v d := by
    simpa [armInit, get_reg] using armInit.retsIn_singleton (mainVal v d) st.data hrets
  exact ⟨hpc, hx0', sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hmem'⟩

/-- Concrete AArch64 `LinkedCertScc` JIT soundness witness (`armJitScc`) at ANY `baseAddr`. -/
theorem armJitScc_jit_sound
    {img : JitImage}
    (himg : ofArm64 ["scale"] armJitScc.code false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ₀ : Env) :
    JitExecSpec Arm64DecodeRel img baseAddr "scale"
      (legalEnv armLegalTarget (Env.onlyFn fnScale (armJitScc.sem Γ₀))
        "scale" fnScale.as fnScale.rs)
      (armJitScc.bound "scale") 0 := by
  have himg' : ofArm64 ["scale"]
      (armJitScc.code ++ ([] : List Sym).map armTarget.frame.label) false = .ok img := by
    simpa only [List.map_nil, List.append_nil] using himg
  obtain ⟨_, _, _, _, _, hexecAll⟩ :=
    jitImage_linkedCertScc_sound_src armJitScc himg' baseAddr hfit Γ₀
      sccSampleMod_wf sccSampleMod_legalSig_arm
  exact hexecAll fnScale (by simp [sccSampleMod, BudgetModule.toModule]) (by simp [fnScale])

/-- ELF64 `.o` roundtrip JIT soundness theorem for `armJitCert`. -/
theorem armJitCert_ofObj_jit_sound
    {img₀ img : JitImage} {objBytes : ByteArray}
    (himg₀ : ofArm64 ["main_entry"] armJitCert.code false = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    img = img₀ ∧
    JitExecSpec Arm64DecodeRel img baseAddr "main_entry" mainSpec
      (armJitCert.bound "main_entry") 0 := by
  have himg₀' : ofArm64 ["main_entry"]
      (armJitCert.code ++ ([] : List Sym).map armTarget.frame.label) false = .ok img₀ := by
    simpa only [List.map_nil, List.append_nil] using himg₀
  obtain ⟨heq, _, _, _, _, _, _, hexecAll⟩ :=
    jitImage_ofObj_linkedCert_sound_src armJitCert himg₀' hobj hmatch baseAddr hfit certΓ
      certMod_acyclic certMod_wf certMod_wp certMod_legalSig_arm
      (fun f _ => certΓ_noExit f.name f.as f.rs)
  exact ⟨heq, hexecAll fnMain fnMain_mem_certMod (by simp [fnMain])⟩

/-! ## 3. Zero-Reproof JIT UNSAT Soundness for `lratCert` (`lrat_check_bytes`) -/

/-- Zero-reproof AArch64 JIT UNSAT soundness for pre-verified `LeanQbe.T.Arm64.LratBytes.lratCert`:
calling `baseAddr + off` on `img.text` returns `X0 ∈ {0, 1}`, and `X0 = 1` implies
`∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat`. -/
theorem jit_lrat_check_bytes_unsat_sound
    {img : JitImage}
    (himg : ofArm64 ["lrat_check_bytes"] LeanQbe.T.Arm64.LratBytes.lratCert.code false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (cnf_ptr prf_ptr work_ptr : BitVec 64)
    (cnfBytes prfBytes : List UInt8) (work_len : Nat)
    (hcnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hprf : prf_ptr.toNat + prfBytes.length < 2 ^ 64)
    (hwork : work_ptr.toNat + work_len < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = prf_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 prfBytes.length)
    (hx4 : (s.regs.getXReg .X4).toBitVec = work_ptr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = BitVec.ofNat 64 work_len)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
      region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (LeanQbe.T.Arm64.LratBytes.compiled.bound "lrat_check_bytes"))
        (LeanQbe.T.Arm64.LratBytes.compiled.bound "lrat_check_bytes") ⋆ R) :
    ∃ (lm : LoweredModule) (h : _root_.Host) (off : Nat),
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      img.entry? "lrat_check_bytes" = some off ∧
      off ≤ img.text.size ∧
      Eventually (step1 h.exe)
        (fun st =>
          st.pc = ra ∧
          ((st.data.regs.getXReg .X0).toBitVec = 0 ∨
            (st.data.regs.getXReg .X0).toBitVec = 1) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 1 →
            ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
            st.data.regs.getXReg r = s.regs.getXReg r) ∧
          st.data.regs.SP = s.regs.SP ∧
          (st.data.dmem =⋆
            (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
            region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (LeanQbe.T.Arm64.LratBytes.compiled.bound "lrat_check_bytes"))
              (LeanQbe.T.Arm64.LratBytes.compiled.bound "lrat_check_bytes") ⋆ R))
        ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨lm, hlow, hsz, hload⟩ := jitImage_ofArm64_refines_host himg baseAddr hfit
  have hcov :=
    (ofArm64_spec ["lrat_check_bytes"] _ false img himg).choose_spec.2.2.2.2.2.2.2.2.2.2
  obtain ⟨off, hent, hoff⟩ := hcov "lrat_check_bytes" (by simp)
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
  let h := loweredHost baseAddr ["lrat_check_bytes"]
    LeanQbe.T.Arm64.LratBytes.lratCert.code false lm hlow hsz
  refine ⟨lm, h, off, hload, hent, hoff, ?_⟩
  letI : _root_.Host := h
  rw [← hlbl]
  have hc : LeanQbe.T.Arm64.LratBytes.compiled.code.IsInfixAt h.prog 0 := by
    refine ⟨poolTailDirectives lm, ?_⟩
    change LeanQbe.T.Arm64.LratBytes.lratCert.code ++ poolTailDirectives lm =
      assembledProg false LeanQbe.T.Arm64.LratBytes.lratCert.code lm
    rw [assembledProg, alignDirs_false]
  exact LeanQbe.T.Arm64.LratBytes.lrat_check_bytes_arm64_correct (hh := h) 0 hc
    hload.labels_unique cnf_ptr prf_ptr work_ptr cnfBytes prfBytes work_len
    hcnf hprf hwork s ra R hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmem

/-- ELF64 `.o` roundtrip JIT UNSAT soundness for AArch64 `lratCert`. -/
theorem jit_ofObj_lrat_check_bytes_unsat_sound
    {img₀ img : JitImage} {objBytes : ByteArray}
    (himg₀ : ofArm64 ["lrat_check_bytes"] LeanQbe.T.Arm64.LratBytes.lratCert.code false = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (cnf_ptr prf_ptr work_ptr : BitVec 64)
    (cnfBytes prfBytes : List UInt8) (work_len : Nat)
    (hcnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hprf : prf_ptr.toNat + prfBytes.length < 2 ^ 64)
    (hwork : work_ptr.toNat + work_len < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = prf_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 prfBytes.length)
    (hx4 : (s.regs.getXReg .X4).toBitVec = work_ptr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = BitVec.ofNat 64 work_len)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
      region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (LeanQbe.T.Arm64.LratBytes.compiled.bound "lrat_check_bytes"))
        (LeanQbe.T.Arm64.LratBytes.compiled.bound "lrat_check_bytes") ⋆ R) :
    img = img₀ ∧
    ∃ (lm : LoweredModule) (h : _root_.Host) (off : Nat),
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      img.entry? "lrat_check_bytes" = some off ∧
      off ≤ img.text.size ∧
      Eventually (step1 h.exe)
        (fun st =>
          st.pc = ra ∧
          ((st.data.regs.getXReg .X0).toBitVec = 0 ∨
            (st.data.regs.getXReg .X0).toBitVec = 1) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 1 →
            ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
            st.data.regs.getXReg r = s.regs.getXReg r) ∧
          st.data.regs.SP = s.regs.SP ∧
          (st.data.dmem =⋆
            (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
            region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (LeanQbe.T.Arm64.LratBytes.compiled.bound "lrat_check_bytes"))
              (LeanQbe.T.Arm64.LratBytes.compiled.bound "lrat_check_bytes") ⋆ R))
        ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨heq, _, _⟩ := jitImage_ofObj_refines_host himg₀ hobj hmatch baseAddr hfit
  have hres := jit_lrat_check_bytes_unsat_sound himg₀ baseAddr (by rwa [← heq])
    cnf_ptr prf_ptr work_ptr cnfBytes prfBytes work_len hcnf hprf hwork s ra R
    hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmem
  exact ⟨heq, heq.symm ▸ hres⟩

/-! ## 4. Parametric `KissatUnsatPkg` JIT UNSAT Corollary (`Kissat` / `bv_solve`) -/

private theorem pkg_wf_and_wp_arm (P : KissatUnsatPkg) :
    (∀ f ∈ P.mod.fns, f.Wf) ∧
    (∀ f ∈ P.mod.fns, ∀ xs m Q X,
      P.env f.name f.as f.rs xs m Q X → Func.wp P.env f.body xs m Q X) := by
  refine ⟨fun f hf => ?_, fun f hf xs m Q X h => ?_⟩
  · rcases List.append_of_mem hf with ⟨pre, post, hsp⟩
    exact (P.moduleOk.fnsOk pre f post hsp).1
  · rcases List.append_of_mem hf with ⟨pre, post, hsp⟩
    exact (P.moduleOk.fnsOk pre f post hsp).2.2 xs m Q X h

/-- Zero-reproof AAPCS64 AArch64 JIT UNSAT soundness corollary parameterized over ANY
`P : KissatUnsatPkg` and ANY closed AArch64 `LinkedCert` for `P.mod` (plugging in `KissatPlain`,
`KissatFidelity`, or `bv_solve` certs with zero re-proofs): calling `baseAddr + off` on `img.text`
returns `X0 ∈ {0, 10, 20}`, and `X0 = 20#64` implies `∃ cnf, parseDimacs cnfBytes = some cnf ∧
cnf.Unsat` while preserving callee-saved `X19..X29`, `SP`, and frame `R` (with inline literal-pool
integrity proved by `JitCodeLoaded`). -/
theorem jit_kissat_unsat_sound
    (P : KissatUnsatPkg) {maxBound : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean P.mod [] [] 0 maxBound)
    (hacyc : P.mod.checkAcyclic = true)
    {img : JitImage}
    (himg : ofArm64 [P.entryFn] cert.code false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (cnf_ptr work_ptr fuel : BitVec 64)
    (cnfBytes : List UInt8) (wlen : Nat) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (hcnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwork : work_ptr.toNat + wlen < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ Rm) m)
    (s : MachineData) (ra : Int64)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cert.bound P.entryFn))
        (cert.bound P.entryFn) ⋆ R) :
    ∃ (lm : LoweredModule) (h : _root_.Host) (off : Nat),
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      img.entry? P.entryFn = some off ∧
      off ≤ img.text.size ∧
      Eventually (step1 h.exe)
        (fun st =>
          st.pc = ra ∧
          ((st.data.regs.getXReg .X0).toBitVec = 0#64 ∨
            (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
            (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
            ∃ cnf, LeanQbe.T.Examples.Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
            st.data.regs.getXReg r = s.regs.getXReg r) ∧
          st.data.regs.SP = s.regs.SP ∧
          ∃ m', (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ Rm) m' ∧
            (st.data.dmem =⋆ Eq m' ⋆
              region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cert.bound P.entryFn))
                (cert.bound P.entryFn) ⋆ R))
        ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have himg' : ofArm64 [P.entryFn]
      (cert.code ++ ([] : List Sym).map armTarget.frame.label) false = .ok img := by
    simpa only [List.map_nil, List.append_nil] using himg
  obtain ⟨hwf, hwp⟩ := pkg_wf_and_wp_arm P
  obtain ⟨_, _, _, _, _, hexecAll⟩ :=
    jitImage_linkedCert_sound cert himg' baseAddr hfit P.env hacyc hwf hwp
  rcases P.entryFn_sig with ⟨hnm, hasEq, hrsEq⟩
  have hexec := hexecAll P.entryFn_fn P.entry_mem (by rw [hnm]; exact List.mem_singleton_self _)
  rcases hexec with ⟨lm, h', off, hload', hent, hoff, hlbl, hdef, hfn⟩
  have has : armLegalTarget.legalSig P.entryFn_fn.as = P.entryFn_fn.as := by
    rw [hasEq]; decide
  have hrs : armLegalTarget.legalSig P.entryFn_fn.rs = P.entryFn_fn.rs := by
    rw [hrsEq]; decide
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
    (List.mem_append_left _ (List.mem_map_of_mem P.entry_mem))
    (P.noExit P.entryFn_fn P.entry_mem) hfn
  rw [hnm] at hent hlbl hdef hsrc
  have hsrc' : armTarget.FnSpec h' P.entryFn
      (P.env P.entryFn [i64, i64, i64, i64, i64] [i64]) (cert.bound P.entryFn) 0 := by
    cases hfnEq : P.entryFn_fn with
    | mk nm as rs body =>
      rw [hfnEq] at hnm hasEq hrsEq hsrc
      dsimp only at hnm hasEq hrsEq hsrc
      subst hasEq; subst hrsEq
      exact hsrc
  have hexecSrc : JitExecSpec Arm64DecodeRel img baseAddr P.entryFn
      (P.env P.entryFn [i64, i64, i64, i64, i64] [i64]) (cert.bound P.entryFn) 0 :=
    ⟨lm, h', off, hload', hent, hoff, hlbl, hdef, hsrc'⟩
  have hargs : armTarget.ArgsIn (as := [i64, i64, i64, i64, i64])
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ()) s :=
    ⟨_, rfl,
      .cons ⟨by decide, by simpa [get_reg] using hx0⟩
        (.cons ⟨by decide, by simpa [get_reg] using hx1⟩
          (.cons ⟨by decide, by simpa [get_reg] using hx2⟩
            (.cons ⟨by decide, by simpa [get_reg] using hx3⟩
              (.cons ⟨by decide, by simpa [get_reg] using hx4⟩ .nil))))⟩
  let Q : Post [i64] := fun (r, ()) m' =>
    (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
    (r = 20#64 →
      ∃ cnf, LeanQbe.T.Examples.Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ Rm) m'
  have hspec := P.solve_intro (fuel := fuel) hcnf hwork hm (Q := Q) (X := fun _ _ _ _ => False)
    (fun r m' hcode hunsat _ hm' => ⟨hcode, hunsat, hm'⟩)
  obtain ⟨lm', h'', off', hload'', hent', hoff', hev⟩ :=
    hexecSrc.eventually_returns hspec s ra R hargs hra hsp hmem
  refine ⟨lm', h'', off', hload'', hent', hoff', eventually_weaken _ _ _ _ ?_ hev⟩
  rintro st ⟨hpc, hcal, hsp', ⟨r, ⟨⟩⟩, m', ⟨hcode, hunsat, hm'⟩, hrets, hmem'⟩
  have hx0' : (st.data.regs.getXReg .X0).toBitVec = r := by
    simpa [armInit, get_reg] using armInit.retsIn_singleton r st.data hrets
  rw [← hx0'] at hcode hunsat
  exact ⟨hpc, hcode, hunsat, hcal, hsp', m', hm', hmem'⟩

/-- ELF64 `.o` roundtrip corollary of `jit_kissat_unsat_sound` for AArch64. -/
theorem jit_ofObj_kissat_unsat_sound
    (P : KissatUnsatPkg) {maxBound : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean P.mod [] [] 0 maxBound)
    (hacyc : P.mod.checkAcyclic = true)
    {img₀ img : JitImage} {objBytes : ByteArray}
    (himg₀ : ofArm64 [P.entryFn] cert.code false = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (cnf_ptr work_ptr fuel : BitVec 64)
    (cnfBytes : List UInt8) (wlen : Nat) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (hcnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwork : work_ptr.toNat + wlen < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ Rm) m)
    (s : MachineData) (ra : Int64)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cert.bound P.entryFn))
        (cert.bound P.entryFn) ⋆ R) :
    img = img₀ ∧
    ∃ (lm : LoweredModule) (h : _root_.Host) (off : Nat),
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      img.entry? P.entryFn = some off ∧
      off ≤ img.text.size ∧
      Eventually (step1 h.exe)
        (fun st =>
          st.pc = ra ∧
          ((st.data.regs.getXReg .X0).toBitVec = 0#64 ∨
            (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
            (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
            ∃ cnf, LeanQbe.T.Examples.Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
            st.data.regs.getXReg r = s.regs.getXReg r) ∧
          st.data.regs.SP = s.regs.SP ∧
          ∃ m', (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ Rm) m' ∧
            (st.data.dmem =⋆ Eq m' ⋆
              region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cert.bound P.entryFn))
                (cert.bound P.entryFn) ⋆ R))
        ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨heq, _, _⟩ := jitImage_ofObj_refines_host himg₀ hobj hmatch baseAddr hfit
  have hres := jit_kissat_unsat_sound P cert hacyc himg₀ baseAddr (by rwa [← heq])
    cnf_ptr work_ptr fuel cnfBytes wlen m Rm R hcnf hwork hm s ra
    hx0 hx1 hx2 hx3 hx4 hra hsp hmem
  exact ⟨heq, heq.symm ▸ hres⟩

/-- Standalone literal-pool + `.p2align 4` `JitCodeLoaded.pool_sound` witness. -/
theorem loopPool_jit_pool_sound
    {globals : List String} {dirs : List _root_.Directive} {img : JitImage}
    (himg : ofArm64 globals dirs true = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∃ (lm : LoweredModule) (h : _root_.Host),
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      ∀ (i : Nat) (hi : i < lm.insns.length) (slot : Nat),
        lm.insns[i].poolSlot? = some slot →
        ∃ (imm19 : BitVec 19) (_ : slot < lm.poolEntries.length),
          ((∃ w rt, lm.insns[i].resolved = .ldr w rt (.lit imm19)) ∨
           (∃ rt, lm.insns[i].resolved = .ldrsw rt (.lit imm19))) ∧
          lm.poolStart % 8 = 0 ∧
          (lm.insns[i].offset : Int) + (imm19.signExtend 64).toInt * 4 =
            (lm.poolStart + 8 * slot : Int) ∧
          Arm64.Asm.readU64LE img.text (lm.poolStart + 8 * slot) = lm.poolEntries[slot] := by
  obtain ⟨lm, hlow, hsz, hload⟩ := jitImage_ofArm64_refines_host himg baseAddr hfit
  exact ⟨lm, loweredHost baseAddr globals dirs true lm hlow hsz, hload,
    fun i hi slot hs => hload.pool_sound i hi slot hs⟩

/-! ## 5. Live `MetaM` Lowering, Literal-Pool, ELF64 Roundtrip, & Axiom Audits -/

private meta def checkJitRoundtripArm64 (tag : String) (globals : List String)
    (dirs : List _root_.Directive) (loopAlign : Bool := false) : MetaM JitImage := do
  let img ← match ofArm64 globals dirs loopAlign with
    | .ok i => pure i
    | .error e => throwError "{tag}: ofArm64 failed: {e}"
  if !img.verifyDigest then
    throwError "{tag}: verifyDigest failed"
  let objBytes ← match img.toObj with
    | .ok bs => pure bs
    | .error e => throwError "{tag}: toObj failed: {e}"
  let img2 ← match JitImage.ofObj objBytes with
    | .ok i => pure i
    | .error e => throwError "{tag}: ofObj failed: {e}"
  if img2 != img then
    throwError "{tag}: toObj/ofObj roundtrip mismatch"
  for g in globals do
    if (img.entry? g).isNone then
      throwError "{tag}: missing exported entry '{g}'"
  return img

private meta def loopPoolDirs : List _root_.Directive :=
  let r0 : RegOrZr .W64 := .low (.reg .X0) .W64
  let r1 : RegOrZr .W64 := .low (.reg .X1) .W64
  let r30 : RegOrZr .W64 := .low (.reg .X30) .W64
  [ .label "loop_pool_fn"
  , .instr ⟨.W64, .LDR r0 (.lit (.pool { expr := .int64 0x1122334455667788 }))⟩
  , .label "loop_pool_fn.Lhdr"
  , .instr ⟨.W64, .CBZ r1 (.label "loop_pool_fn.Ldone")⟩
  , .instr ⟨.W64, .B (.label "loop_pool_fn.Lhdr")⟩
  , .label "loop_pool_fn.Ldone"
  , .instr ⟨.W64, .RET r30⟩ ]

run_meta do
  let certCode := armJitCert.aux.c0_code ++ armJitCert.aux.c1_code ++ armJitCert.aux.c2_code
  let _ ← checkJitRoundtripArm64 "armJitCert" ["main_entry"] certCode false
  let sccCode := armJitScc.aux.c0_code ++ armJitScc.aux.c1_code
  let _ ← checkJitRoundtripArm64 "armJitScc" ["scale"] sccCode false
  let lratFns := LeanQbe.T.Examples.LratBytes.lratBytesModule.fns
  let lratCode ← match Driver.compileFns armIsa armLegalTarget lratFns with
    | .ok dirs => pure dirs
    | .error e => throwError "lratBytes compileFns failed: {e}"
  let _ ← checkJitRoundtripArm64 "lratBytes" ["lrat_check_bytes"] lratCode false
  let _ ← checkJitRoundtripArm64 "loopPool" ["loop_pool_fn"] loopPoolDirs true
  checkAllowedAxioms
    [ ``LeanQbe.T.Arm64.Asm.jitImage_eq_of_parts
    , ``LeanQbe.T.Arm64.Asm.codeImageRefinesHost_mono
    , ``LeanQbe.T.Arm64.Asm.JitCodeLoaded.mono
    , ``LeanQbe.T.Arm64.Asm.JitCodeLoaded.entry_label_eq
    , ``LeanQbe.T.Arm64.Asm.JitCodeLoaded.pool_sound
    , ``LeanQbe.T.Arm64.Asm.JitExecSpec.mono
    , ``LeanQbe.T.Arm64.Asm.JitExecSpec.eventually_returns
    , ``LeanQbe.T.Arm64.Asm.jitImage_ofArm64_refines_host
    , ``LeanQbe.T.Arm64.Asm.jitImage_ofObj_refines_host
    , ``LeanQbe.T.Arm64.Asm.jitImage_linkedCert_sound
    , ``LeanQbe.T.Arm64.Asm.jitImage_linkedCert_sound_src
    , ``LeanQbe.T.Arm64.Asm.jitImage_linkedCert_sound_noAlignNop
    , ``LeanQbe.T.Arm64.Asm.jitImage_linkedCertScc_sound
    , ``LeanQbe.T.Arm64.Asm.jitImage_linkedCertScc_sound_src
    , ``LeanQbe.T.Arm64.Asm.jitImage_ofObj_linkedCert_sound
    , ``LeanQbe.T.Arm64.Asm.jitImage_ofObj_linkedCert_sound_src
    , ``LeanQbe.T.Arm64.Asm.jitImage_ofObj_linkedCertScc_sound
    , ``LeanQbeTest.T.JitBridgeArm64Test.armJitCert_main_jit_eventually
    , ``LeanQbeTest.T.JitBridgeArm64Test.armJitScc_jit_sound
    , ``LeanQbeTest.T.JitBridgeArm64Test.armJitCert_ofObj_jit_sound
    , ``LeanQbeTest.T.JitBridgeArm64Test.jit_lrat_check_bytes_unsat_sound
    , ``LeanQbeTest.T.JitBridgeArm64Test.jit_ofObj_lrat_check_bytes_unsat_sound
    , ``LeanQbeTest.T.JitBridgeArm64Test.jit_kissat_unsat_sound
    , ``LeanQbeTest.T.JitBridgeArm64Test.jit_ofObj_kissat_unsat_sound
    , ``LeanQbeTest.T.JitBridgeArm64Test.loopPool_jit_pool_sound
    ]
  let env ← getEnv
  checkNoForbiddenMods "JitBridgeArm64Test" env.header.moduleNames
    (fun m => isForbiddenX64Mod m || isForbiddenVecMod m || isForbiddenVllMod m)
  IO.println ("OK (JitBridgeArm64Test): armJitCert, armJitScc, lratCert, " ++
    "KissatUnsatPkg, pool, ofObj PASS")

#print axioms jitImage_ofArm64_refines_host
#print axioms jitImage_linkedCert_sound
#print axioms jitImage_linkedCertScc_sound
#print axioms jitImage_ofObj_linkedCert_sound
#print axioms armJitCert_main_jit_eventually
#print axioms jit_lrat_check_bytes_unsat_sound
#print axioms jit_kissat_unsat_sound
#print axioms loopPool_jit_pool_sound

end LeanQbeTest.T.JitBridgeArm64Test
