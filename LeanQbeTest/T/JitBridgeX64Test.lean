module

import LeanQbe.T.Amd64.Asm.JitBridge
import LeanQbe.T.Amd64.Asm.LayoutElab
import LeanQbe.T.Amd64.LratBytes
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertScc
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.BenchmarkCertKit
import LeanQbe.T.Examples.LratBytes
import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
import LeanQbeTest.T.Common.Fixtures
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.MainCertElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Asm.JitImage
meta import LeanQbe.T.Amd64.Asm.JitBridge
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Amd64.LratBytes
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End SysV x86-64 `JitBridge` Verification Tests (`JitBridgeX64Test`)

Exercises `LeanQbe.T.Amd64.Asm.JitBridge` end-to-end (`<= std3`, zero FFI externs, `0`
`Kissat/Build/*` rebuilds):
1. Compiles a real multi-function SysV x86-64 `LinkedCert` (`x64JitCert` on `certMod`) and
   `LinkedCertScc` (`x64JitScc`), instantiates `jitImage_linkedCertLit_sound`,
   `jitImage_linkedCertSccLit_sound`, `jitImage_linkedCert_sound_src`,
   `jitImage_ofObj_linkedCert_sound_src`, and `JitExecSpec.eventually_returns` at exact JIT
   entry PC `baseAddr + Int64.ofNat off`.
2. Upgrades pre-verified `LeanQbe.T.Amd64.LratBytes.lratCert` with zero re-proofs to
   `jit_lrat_check_bytes_unsat_sound` and `jit_ofObj_lrat_check_bytes_unsat_sound`.
3. Proves the parametric `KissatUnsatPkg` JIT UNSAT soundness corollaries
   (`jit_kissat_unsat_sound` and `jit_ofObj_kissat_unsat_sound`), showing how ANY closed
   `KissatPlain` / `KissatFidelity` / `bv_solve` `LinkedCert` plugs in with zero re-proofs.
4. Runs live `MetaM` checks lowering `x64JitCert.code` and `lratCert.code` via `ofAmd64Validated`,
   checking `0` relocations, digest integrity, and `toObj` -> `JitImage.ofObj` exact roundtrip,
   plus `Common.AxiomAudit.checkAllowedAxioms` (`<= std3`, `0 unsafe`),
   `Common.AxiomAudit.checkNoForbiddenMods` (`0` Arm64 leakage), and `#print axioms`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.JitBridgeX64Test

open Lean Lean.Meta
open Std Std.ExtHashMap Std.Sat
open Kraken Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Asm LeanQbe.T.Asm
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbeTest.T.Common.Fixtures
open LeanQbeTest.T.Common.AxiomAudit

/-! ## 1. Verified X64 `LinkedCert` & `LinkedCertScc` + Kernel-Fast `JitImage` -/

theorem certMod_legalSig : LegalSigAll x64LegalTarget certMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

compile_linked_chunks! x64JitCert
  x64Target x64Layout x64LegalTarget x64LabelClean certMod 2 (compile := true)

private theorem x64JitCert_calls :
    checkChunksCalls [] [] (x64JitCert.chunks.map Chunk.acyc) = true := by
  rfl

noncomputable def x64JitScc :
    LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean certMod [] [] 0 2048 [] :=
  LinkedCertScc.ofLinkedCert x64JitCert rfl x64JitCert_calls

assemble_lit! x64JitLmRaw x64JitCert.code

/-- Export `"main_entry"` as global symbol in the literal lowered module. -/
def x64JitLm : LoweredModule :=
  { x64JitLmRaw with
    globals := ["main_entry"]
    labels := x64JitLmRaw.labels.map fun l =>
      if l.name == "main_entry" then { l with isGlobal := true } else l }

theorem x64JitLm_lit_check : checkLoweredLit x64JitCert.code x64JitLm = true := by
  t_kernel_rfl

theorem x64JitLm_labels_check : checkLabelsMatchProg x64JitCert.code x64JitLm = true := by
  t_kernel_rfl

/-- Concrete relocation-free x86-64 `JitImage` built from `x64JitLm`. -/
def x64JitImg : JitImage :=
  JitImage.mkChecked .x86_64 (emitText x64JitLm) (collectGlobalEntries x64JitLm.labels)

theorem x64JitImg_ofLowered : ofLoweredAmd64 x64JitLm = .ok x64JitImg := by
  t_kernel_rfl

/-! ## 2. Concrete `LinkedCert` & `LinkedCertScc` JIT Soundness at Exact Entry PC -/

/-- Unconditional concrete JIT execution theorem for `x64JitCert` (`main_entry(p, d) = mainVal v d`)
starting at exact JIT function pointer `baseAddr + Int64.ofNat off` for ANY `baseAddr : Int64`
satisfying `baseAddr + x64JitImg.text.size < 2^64`. -/
theorem x64JitCert_main_jit_eventually (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + x64JitImg.text.size < 2 ^ 64)
    (p v d : BitVec 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = p) (hrsi : s.regs.get64 .rsi = d)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ cell64 p v ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64JitCert.bound "main_entry"))
          (x64JitCert.bound "main_entry") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    ∃ (h : _root_.Host) (off : Nat),
      JitCodeLoaded M0DecodeRel x64JitImg baseAddr h ∧
      x64JitImg.entry? "main_entry" = some off ∧
      off ≤ x64JitImg.text.size ∧
      Eventually (step1 h.exe)
        (fun st =>
          st.pc = ra ∧
          st.data.regs.get64 .rax = mainVal v d ∧
          (st.data.dmem =⋆ cell64 p (pairMem v d) ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64JitCert.bound "main_entry"))
              (x64JitCert.bound "main_entry" + 8) ⋆ R))
        ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨h, _, hload, _, hexecAll⟩ :=
    jitImage_linkedCertLit_sound x64JitCert x64JitLm_lit_check x64JitLm_labels_check
      x64JitImg_ofLowered baseAddr hfit certΓ certMod_acyclic certMod_wf certMod_wp
  have hexec := hexecAll fnMain fnMain_mem_certMod (by decide)
  rcases hexec with ⟨h', off, hload', hent, hoff, hlbl, hdef, hfn⟩
  have ⟨has, hrs⟩ := certMod_legalSig fnMain fnMain_mem_certMod
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
    (List.mem_append_left _ (List.mem_map_of_mem fnMain_mem_certMod))
    (certΓ_noExit "main_entry" [i64, i64] [i64]) hfn
  have hexecSrc : JitExecSpec M0DecodeRel x64JitImg baseAddr "main_entry" mainSpec
      (x64JitCert.bound "main_entry") 0 :=
    ⟨h', off, hload', hent, hoff, hlbl, hdef, hsrc⟩
  obtain ⟨m, hm, hmEq⟩ := BenchmarkCertKit.sep_extract_eq hmem
  have hargs : x64Target.ArgsIn (as := [i64, i64]) (p, d, ()) s :=
    ⟨_, rfl,
      .cons ⟨by decide, by simpa using hrdi⟩
        (.cons ⟨by decide, by simpa using hrsi⟩ .nil)⟩
  have hspec : mainSpec (p, d, ()) m
      (fun (r, ()) m' => r = mainVal v d ∧ cell64 p (pairMem v d) m')
      (fun _ _ _ _ => False) :=
    ⟨v, emp, by rwa [sep_emp], fun _ hm' => ⟨rfl, by rwa [sep_emp] at hm'⟩⟩
  obtain ⟨h'', off', hload'', hent', hoff', hev⟩ :=
    hexecSrc.eventually_returns hspec s ra R hargs hsp hmEq
  refine ⟨h'', off', hload'', hent', hoff', eventually_weaken _ _ _ _ ?_ hev⟩
  rintro st ⟨hpc, _, _, ⟨r, ⟨⟩⟩, m', ⟨rfl, hm'⟩, hrets, hmem'⟩
  have hrax : st.data.regs.get64 .rax = mainVal v d :=
    x64Init.retsIn_singleton (mainVal v d) st.data hrets
  exact ⟨hpc, hrax, sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hmem'⟩

/-- Unconditional concrete JIT soundness theorem for `LinkedCertScc` (`x64JitScc`) at ANY
`baseAddr : Int64`. -/
theorem x64JitScc_jit_sound (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + x64JitImg.text.size < 2 ^ 64) :
    ∃ h : _root_.Host,
      h.prog = x64JitScc.code ∧
      JitCodeLoaded M0DecodeRel x64JitImg baseAddr h ∧
      JitExecSpec M0DecodeRel x64JitImg baseAddr "main_entry"
        (legalEnv x64LegalTarget
          (LinkRec.Env.onlyFn fnMain (x64JitScc.sem (fun _ _ _ _ _ _ _ => False)))
          "main_entry" (x64LegalTarget.legalSig fnMain.as) (x64LegalTarget.legalSig fnMain.rs))
        (x64JitScc.bound "main_entry") 0 := by
  obtain ⟨h, hprog, hload, _, hexecAll⟩ :=
    jitImage_linkedCertSccLit_sound x64JitScc x64JitLm_lit_check x64JitLm_labels_check
      x64JitImg_ofLowered baseAddr hfit certMod_wf
  exact ⟨h, hprog, hload, hexecAll fnMain fnMain_mem_certMod (by decide)⟩

/-- ELF64 `.o` roundtrip JIT soundness theorem for `x64JitCert`. -/
theorem x64JitCert_ofObj_jit_sound
    {lm : LoweredModule} {img₀ img : JitImage} {objBytes : ByteArray}
    (hlow : lowerDirectives ["main_entry"] x64JitCert.code false = .ok lm)
    (hchk : checkProgLowered x64JitCert.code lm = true)
    (himg₀ : ofAmd64 ["main_entry"] x64JitCert.code false = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    img = img₀ ∧
    JitExecSpec M0DecodeRel img baseAddr "main_entry" mainSpec
      (x64JitCert.bound "main_entry") 0 := by
  obtain ⟨heq, _, _, _, _, _, hexecAll⟩ :=
    jitImage_ofObj_linkedCert_sound_src x64JitCert hlow hchk himg₀ hobj hmatch baseAddr hfit
      certΓ certMod_acyclic certMod_wf certMod_wp certMod_legalSig
      (fun f _ => certΓ_noExit f.name f.as f.rs)
  exact ⟨heq, hexecAll fnMain fnMain_mem_certMod (by simp [fnMain])⟩

/-! ## 3. Zero-Reproof JIT UNSAT Soundness for `lratCert` (`lrat_check_bytes`) -/

/-- Zero-reproof JIT UNSAT soundness for pre-verified `LeanQbe.T.Amd64.LratBytes.lratCert`:
calling `baseAddr + off` on the exact bytes in `img.text` returns `0` or `1`, and `rax = 1`
implies `∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat`. -/
theorem jit_lrat_check_bytes_unsat_sound
    {lm : LoweredModule} {img : JitImage}
    (hlow : lowerDirectives ["lrat_check_bytes"] LeanQbe.T.Amd64.LratBytes.lratCert.code false =
      .ok lm)
    (hchk : checkProgLowered LeanQbe.T.Amd64.LratBytes.lratCert.code lm = true)
    (himg : ofAmd64 ["lrat_check_bytes"] LeanQbe.T.Amd64.LratBytes.lratCert.code false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (cnf_ptr prf_ptr work_ptr : BitVec 64)
    (cnfBytes prfBytes : List UInt8) (work_len : Nat)
    (hcnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hprf : prf_ptr.toNat + prfBytes.length < 2 ^ 64)
    (hwork : work_ptr.toNat + work_len < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = prf_ptr)
    (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 prfBytes.length)
    (hr8 : s.regs.get64 .r8 = work_ptr)
    (hr9 : s.regs.get64 .r9 = BitVec.ofNat 64 work_len)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes"))
          (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    ∃ (h : _root_.Host) (off : Nat),
      JitCodeLoaded M0DecodeRel img baseAddr h ∧
      img.entry? "lrat_check_bytes" = some off ∧
      off ≤ img.text.size ∧
      Eventually (step1 h.exe)
        (fun st =>
          st.pc = ra ∧
          (st.data.regs.get64 .rax = 0 ∨ st.data.regs.get64 .rax = 1) ∧
          (st.data.regs.get64 .rax = 1 →
            ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
            st.data.regs.get64 r = s.regs.get64 r) ∧
          st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
          (st.data.dmem =⋆
            (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
            region (s.regs.get64 .rsp -
              BitVec.ofNat 64 (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes"))
              (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes" + 8) ⋆ R))
        ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨h, hprog, _, hload⟩ := jitImage_ofAmd64_refines_host hlow hchk himg baseAddr hfit
  have hcov :=
    (ofAmd64_spec ["lrat_check_bytes"] _ false img himg).choose_spec.2.2.2.2.2.2.2.2.2.2
  obtain ⟨off, hent, hoff⟩ := hcov "lrat_check_bytes" (by simp)
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
  refine ⟨h, off, hload, hent, hoff, ?_⟩
  letI : _root_.Host := h
  rw [← hlbl]
  have hc : LeanQbe.T.Amd64.LratBytes.compiled.code.IsInfixAt h.prog 0 := by
    rw [hprog]; exact List.prefix_refl _
  exact LeanQbe.T.Amd64.LratBytes.lrat_check_bytes_x64_correct (hh := h) 0 hc
    hload.labels_unique cnf_ptr prf_ptr work_ptr cnfBytes prfBytes work_len
    hcnf hprf hwork s ra R hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

/-- ELF64 `.o` roundtrip JIT UNSAT soundness for `lratCert`. -/
theorem jit_ofObj_lrat_check_bytes_unsat_sound
    {lm : LoweredModule} {img₀ img : JitImage} {objBytes : ByteArray}
    (hlow : lowerDirectives ["lrat_check_bytes"] LeanQbe.T.Amd64.LratBytes.lratCert.code false =
      .ok lm)
    (hchk : checkProgLowered LeanQbe.T.Amd64.LratBytes.lratCert.code lm = true)
    (himg₀ : ofAmd64 ["lrat_check_bytes"] LeanQbe.T.Amd64.LratBytes.lratCert.code false = .ok img₀)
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
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = prf_ptr)
    (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 prfBytes.length)
    (hr8 : s.regs.get64 .r8 = work_ptr)
    (hr9 : s.regs.get64 .r9 = BitVec.ofNat 64 work_len)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes"))
          (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    img = img₀ ∧
    ∃ (h : _root_.Host) (off : Nat),
      JitCodeLoaded M0DecodeRel img baseAddr h ∧
      img.entry? "lrat_check_bytes" = some off ∧
      off ≤ img.text.size ∧
      Eventually (step1 h.exe)
        (fun st =>
          st.pc = ra ∧
          (st.data.regs.get64 .rax = 0 ∨ st.data.regs.get64 .rax = 1) ∧
          (st.data.regs.get64 .rax = 1 →
            ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
            st.data.regs.get64 r = s.regs.get64 r) ∧
          st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
          (st.data.dmem =⋆
            (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
            region (s.regs.get64 .rsp -
              BitVec.ofNat 64 (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes"))
              (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes" + 8) ⋆ R))
        ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨heq, _, _⟩ :=
    jitImage_ofObj_refines_host hlow hchk himg₀ hobj hmatch baseAddr hfit
  have hres := jit_lrat_check_bytes_unsat_sound hlow hchk himg₀ baseAddr (by rwa [← heq])
    cnf_ptr prf_ptr work_ptr cnfBytes prfBytes work_len hcnf hprf hwork s ra R
    hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem
  exact ⟨heq, heq.symm ▸ hres⟩

/-! ## 4. Parametric `KissatUnsatPkg` JIT UNSAT Corollary (`Kissat` / `bv_solve`) -/

private theorem pkg_wf_and_wp (P : KissatUnsatPkg) :
    (∀ f ∈ P.mod.fns, f.Wf) ∧
    (∀ f ∈ P.mod.fns, ∀ xs m Q X,
      P.env f.name f.as f.rs xs m Q X → Func.wp P.env f.body xs m Q X) := by
  refine ⟨fun f hf => ?_, fun f hf xs m Q X h => ?_⟩
  · rcases List.append_of_mem hf with ⟨pre, post, hsp⟩
    exact (P.moduleOk.fnsOk pre f post hsp).1
  · rcases List.append_of_mem hf with ⟨pre, post, hsp⟩
    exact (P.moduleOk.fnsOk pre f post hsp).2.2 xs m Q X h

/-- Zero-reproof SysV x86-64 JIT UNSAT soundness corollary parameterized over ANY
`P : KissatUnsatPkg` and ANY closed x86-64 `LinkedCert` for `P.mod` (plugging in `KissatPlain`,
`KissatFidelity`, or `bv_solve` certs with zero re-proofs): calling `baseAddr + off` on `img.text`
returns `rax ∈ {0, 10, 20}`, and `rax = 20#64` implies `∃ cnf, parseDimacs cnfBytes = some cnf ∧
cnf.Unsat` while preserving callee-saved registers and frame `R`. -/
theorem jit_kissat_unsat_sound
    (P : KissatUnsatPkg) {maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean P.mod [] [] 0 maxBound)
    (hacyc : P.mod.checkAcyclic = true)
    {lm : LoweredModule} {img : JitImage}
    (hlow : lowerDirectives [P.entryFn] cert.code false = .ok lm)
    (hchk : checkProgLowered cert.code lm = true)
    (himg : ofAmd64 [P.entryFn] cert.code false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (cnf_ptr work_ptr fuel : BitVec 64)
    (cnfBytes : List UInt8) (wlen : Nat) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (hcnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwork : work_ptr.toNat + wlen < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ Rm) m)
    (s : MachineData) (ra : Int64)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = work_ptr)
    (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 wlen)
    (hr8 : s.regs.get64 .r8 = fuel)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (cert.bound P.entryFn))
          (cert.bound P.entryFn) ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    ∃ (h : _root_.Host) (off : Nat),
      JitCodeLoaded M0DecodeRel img baseAddr h ∧
      img.entry? P.entryFn = some off ∧
      off ≤ img.text.size ∧
      Eventually (step1 h.exe)
        (fun st =>
          st.pc = ra ∧
          (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 10#64 ∨
            st.data.regs.get64 .rax = 20#64) ∧
          (st.data.regs.get64 .rax = 20#64 →
            ∃ cnf, LeanQbe.T.Examples.Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
            st.data.regs.get64 r = s.regs.get64 r) ∧
          st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
          ∃ m', (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ Rm) m' ∧
            (st.data.dmem =⋆ Eq m' ⋆
              region (s.regs.get64 .rsp - BitVec.ofNat 64 (cert.bound P.entryFn))
                (cert.bound P.entryFn + 8) ⋆ R))
        ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨hwf, hwp⟩ := pkg_wf_and_wp P
  obtain ⟨_, _, _, _, hexecAll⟩ :=
    jitImage_linkedCert_sound cert hlow hchk himg baseAddr hfit P.env hacyc hwf hwp
  rcases P.entryFn_sig with ⟨hnm, hasEq, hrsEq⟩
  have hexec := hexecAll P.entryFn_fn P.entry_mem (by rw [hnm]; exact List.mem_singleton_self _)
  rcases hexec with ⟨h', off, hload', hent, hoff, hlbl, hdef, hfn⟩
  have has : x64LegalTarget.legalSig P.entryFn_fn.as = P.entryFn_fn.as := by
    rw [hasEq]; decide
  have hrs : x64LegalTarget.legalSig P.entryFn_fn.rs = P.entryFn_fn.rs := by
    rw [hrsEq]; decide
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
    (List.mem_append_left _ (List.mem_map_of_mem P.entry_mem))
    (P.noExit P.entryFn_fn P.entry_mem) hfn
  rw [hnm] at hent hlbl hdef hsrc
  have hsrc' : x64Target.FnSpec h' P.entryFn
      (P.env P.entryFn [i64, i64, i64, i64, i64] [i64]) (cert.bound P.entryFn) 0 := by
    cases hfnEq : P.entryFn_fn with
    | mk nm as rs body =>
      rw [hfnEq] at hnm hasEq hrsEq hsrc
      dsimp only at hnm hasEq hrsEq hsrc
      subst hasEq; subst hrsEq
      exact hsrc
  have hexecSrc : JitExecSpec M0DecodeRel img baseAddr P.entryFn
      (P.env P.entryFn [i64, i64, i64, i64, i64] [i64]) (cert.bound P.entryFn) 0 :=
    ⟨h', off, hload', hent, hoff, hlbl, hdef, hsrc'⟩
  have hargs : x64Target.ArgsIn (as := [i64, i64, i64, i64, i64])
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ()) s :=
    ⟨_, rfl,
      .cons ⟨by decide, by simpa using hrdi⟩
        (.cons ⟨by decide, by simpa using hrsi⟩
          (.cons ⟨by decide, by simpa using hrdx⟩
            (.cons ⟨by decide, by simpa using hrcx⟩
              (.cons ⟨by decide, by simpa using hr8⟩ .nil))))⟩
  let Q : Post [i64] := fun (r, ()) m' =>
    (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
    (r = 20#64 →
      ∃ cnf, LeanQbe.T.Examples.Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ Rm) m'
  have hspec := P.solve_intro (fuel := fuel) hcnf hwork hm (Q := Q) (X := fun _ _ _ _ => False)
    (fun r m' hcode hunsat _ hm' => ⟨hcode, hunsat, hm'⟩)
  obtain ⟨h'', off', hload'', hent', hoff', hev⟩ :=
    hexecSrc.eventually_returns hspec s ra R hargs hsp hmem
  refine ⟨h'', off', hload'', hent', hoff', eventually_weaken _ _ _ _ ?_ hev⟩
  rintro st ⟨hpc, hcal, hrsp, ⟨r, ⟨⟩⟩, m', ⟨hcode, hunsat, hm'⟩, hrets, hmem'⟩
  have hrax : st.data.regs.get64 .rax = r := x64Init.retsIn_singleton r st.data hrets
  rw [← hrax] at hcode hunsat
  exact ⟨hpc, hcode, hunsat, hcal, hrsp, m', hm', hmem'⟩

/-- ELF64 `.o` roundtrip corollary of `jit_kissat_unsat_sound`. -/
theorem jit_ofObj_kissat_unsat_sound
    (P : KissatUnsatPkg) {maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean P.mod [] [] 0 maxBound)
    (hacyc : P.mod.checkAcyclic = true)
    {lm : LoweredModule} {img₀ img : JitImage} {objBytes : ByteArray}
    (hlow : lowerDirectives [P.entryFn] cert.code false = .ok lm)
    (hchk : checkProgLowered cert.code lm = true)
    (himg₀ : ofAmd64 [P.entryFn] cert.code false = .ok img₀)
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
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = work_ptr)
    (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 wlen)
    (hr8 : s.regs.get64 .r8 = fuel)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (cert.bound P.entryFn))
          (cert.bound P.entryFn) ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    img = img₀ ∧
    ∃ (h : _root_.Host) (off : Nat),
      JitCodeLoaded M0DecodeRel img baseAddr h ∧
      img.entry? P.entryFn = some off ∧
      off ≤ img.text.size ∧
      Eventually (step1 h.exe)
        (fun st =>
          st.pc = ra ∧
          (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 10#64 ∨
            st.data.regs.get64 .rax = 20#64) ∧
          (st.data.regs.get64 .rax = 20#64 →
            ∃ cnf, LeanQbe.T.Examples.Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
            st.data.regs.get64 r = s.regs.get64 r) ∧
          st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
          ∃ m', (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ Rm) m' ∧
            (st.data.dmem =⋆ Eq m' ⋆
              region (s.regs.get64 .rsp - BitVec.ofNat 64 (cert.bound P.entryFn))
                (cert.bound P.entryFn + 8) ⋆ R))
        ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨heq, _, _⟩ :=
    jitImage_ofObj_refines_host hlow hchk himg₀ hobj hmatch baseAddr hfit
  have hres := jit_kissat_unsat_sound P cert hacyc hlow hchk himg₀ baseAddr (by rwa [← heq])
    cnf_ptr work_ptr fuel cnfBytes wlen m Rm R hcnf hwork hm s ra
    hrdi hrsi hrdx hrcx hr8 hsp hmem
  exact ⟨heq, heq.symm ▸ hres⟩

/-! ## 5. Live `MetaM` End-to-End Lowering, ELF64 Roundtrip, & Axiom Audits -/

private meta def checkJitRoundtripX64 (tag : String) (globals : List String)
    (prog : _root_.Program) : MetaM Unit := do
  let (lm, img) ← match ofAmd64Validated globals prog with
    | .ok p => pure p
    | .error e => throwError "{tag}: ofAmd64Validated failed: {e}"
  if !lm.relocs.isEmpty then
    throwError "{tag}: expected 0 relocs, got {lm.relocs.length}"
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

run_meta do
  checkJitRoundtripX64 "x64JitCert" ["main_entry"]
    (x64JitCert.aux.c0_code ++ x64JitCert.aux.c1_code ++ x64JitCert.aux.c2_code)
  let lratFns := LeanQbe.T.Examples.LratBytes.lratBytesModule.fns
  let lratCode ← match Driver.compileFns x64Isa x64LegalTarget lratFns with
    | .ok dirs => pure dirs
    | .error e => throwError "lratBytes compileFns failed: {e}"
  checkJitRoundtripX64 "lratBytes" ["lrat_check_bytes"] lratCode
  checkAllowedAxioms
    [ ``LeanQbe.T.Amd64.Asm.jitImage_eq_of_parts
    , ``LeanQbe.T.Amd64.Asm.JitCodeLoaded.mono
    , ``LeanQbe.T.Amd64.Asm.JitCodeLoaded.entry_label_eq
    , ``LeanQbe.T.Amd64.Asm.JitExecSpec.mono
    , ``LeanQbe.T.Amd64.Asm.JitExecSpec.eventually_returns
    , ``LeanQbe.T.Amd64.Asm.lowerDirectives_false_labels_eq_progLabelOffsets
    , ``LeanQbe.T.Amd64.Asm.jitImage_ofAmd64_refines_host
    , ``LeanQbe.T.Amd64.Asm.jitImage_ofAmd64Validated_refines_host
    , ``LeanQbe.T.Amd64.Asm.jitImage_ofLit_refines_host
    , ``LeanQbe.T.Amd64.Asm.jitImage_ofObj_refines_host
    , ``LeanQbe.T.Amd64.Asm.jitImage_linkedCert_sound
    , ``LeanQbe.T.Amd64.Asm.jitImage_linkedCert_sound_src
    , ``LeanQbe.T.Amd64.Asm.jitImage_linkedCertLit_sound
    , ``LeanQbe.T.Amd64.Asm.jitImage_linkedCertScc_sound
    , ``LeanQbe.T.Amd64.Asm.jitImage_linkedCertSccLit_sound
    , ``LeanQbe.T.Amd64.Asm.jitImage_ofObj_linkedCert_sound
    , ``LeanQbe.T.Amd64.Asm.jitImage_ofObj_linkedCert_sound_src
    , ``LeanQbe.T.Amd64.Asm.jitImage_ofObj_linkedCertScc_sound
    , ``LeanQbeTest.T.JitBridgeX64Test.x64JitCert_main_jit_eventually
    , ``LeanQbeTest.T.JitBridgeX64Test.x64JitScc_jit_sound
    , ``LeanQbeTest.T.JitBridgeX64Test.x64JitCert_ofObj_jit_sound
    , ``LeanQbeTest.T.JitBridgeX64Test.jit_lrat_check_bytes_unsat_sound
    , ``LeanQbeTest.T.JitBridgeX64Test.jit_ofObj_lrat_check_bytes_unsat_sound
    , ``LeanQbeTest.T.JitBridgeX64Test.jit_kissat_unsat_sound
    , ``LeanQbeTest.T.JitBridgeX64Test.jit_ofObj_kissat_unsat_sound
    ]
  let env ← getEnv
  checkNoForbiddenMods "JitBridgeX64Test" env.header.moduleNames
    (fun m => isForbiddenArmMod m || isForbiddenVllMod m)
  IO.println "OK (JitBridgeX64Test): x64JitCert, lratCert, KissatUnsatPkg, ofObj, axioms PASS"

#print axioms jitImage_ofAmd64_refines_host
#print axioms jitImage_linkedCert_sound
#print axioms jitImage_linkedCertScc_sound
#print axioms jitImage_ofObj_linkedCert_sound
#print axioms x64JitCert_main_jit_eventually
#print axioms jit_lrat_check_bytes_unsat_sound
#print axioms jit_kissat_unsat_sound

end LeanQbeTest.T.JitBridgeX64Test
