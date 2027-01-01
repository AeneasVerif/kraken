module

import LeanQbe.T.BinaryLayout
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Amd64.BinaryLayout
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.FlatLemmas

set_option autoImplicit false

namespace LeanQbeTest.T.BinaryLayoutTest

open Kraken.X64

private abbrev jmpTo (L : Label) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label L) .after_current_instruction))))

private abbrev jmpReg (r : Kraken.X64.Reg .W64) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.reg r)))

private abbrev dirRet : Directive := .instr (.regular .W64 .W64 .ret)

private def sampleProg : Kraken.X64.Program :=
  [ .label "entry"
  , jmpTo "step2"
  , .label "step2"
  , jmpReg Kraken.X64.Reg.rax
  , .label "step3"
  , dirRet
  ]

private def sampleSizes : Array Nat :=
  #[1, 5, 1, 2, 1, 1]

private theorem sampleSizes_pos : sampleSizes.all (· > 0) = true :=
  LeanQbe.T.all_pos_of_toList (by rfl)

private theorem sampleProg_small :
    LeanQbe.T.tableProgSmall sampleSizes sampleProg = true := by
  rfl

private theorem sampleProg_nodup :
    LeanQbe.T.labelsNodupBy LeanQbe.T.dirLabel? sampleProg = true := by
  rfl

@[reducible] private def sampleHost : _root_.Host :=
  LeanQbe.T.Amd64.x64HostOfBinary (Int64.ofInt 0x401000) sampleSizes sampleSizes_pos
    sampleProg sampleProg_small

attribute [local instance] sampleHost

private theorem sampleHost_prog :
    _root_.Host.prog = sampleProg :=
  LeanQbe.T.Amd64.x64HostOfBinary_prog (Int64.ofInt 0x401000) sampleSizes sampleSizes_pos
    sampleProg sampleProg_small

private theorem sampleHost_labelsUnique :
    _root_.Host.LabelsUnique :=
  LeanQbe.T.Amd64.x64HostOfBinary_labelsUnique (Int64.ofInt 0x401000) sampleSizes
    sampleSizes_pos sampleProg_small sampleProg_nodup

private theorem step_ok (s0 : Kraken.X64.MachineData) (ra : Int64)
    (R : _root_.DataMem → Prop)
    (hrax : s0.regs.get Kraken.X64.Reg.rax = (_root_.Host.addrOf 4).toBitVec)
    (hmem : s0.dmem =⋆ Eq (ra.toUInt64.At s0.regs.rsp.toBitVec) ⋆ R) :
    Eventually (Kraken.X64.step1 _root_.Host.exe)
      (fun st => st.pc = ra ∧ st.data.regs.rsp = s0.regs.rsp + 8)
      ⟨s0, _root_.Host.addrOf 0⟩ := by
  refine _root_.Host.eventually_of_interp_cps (i := 0) (by rfl) ?_
  simp only [Directive.interp, Kraken.Effects.All]
  refine _root_.Host.eventually_of_interp_cps (i := 1) (by rfl) ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!]
  simp only [Kraken.Effects.All]
  have hfirst : ∀ j, j < 2 → _root_.Host.prog[j]? ≠ some (.label "step2") := by
    intro j hj
    have hcases : j = 0 ∨ j = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [sampleHost_prog, sampleProg]
  rw [_root_.Host.label!_eq_addrOf (k := 2) (by rfl) hfirst, Int64.ofBitVec_toBitVec,
    Int64.add_comm, Int64.sub_add_cancel]
  refine _root_.Host.eventually_of_interp_cps (i := 2) (by rfl) ?_
  simp only [Directive.interp, Kraken.Effects.All]
  refine _root_.Host.eventually_of_interp_cps (i := 3) (by rfl) ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp]
  simp only [Kraken.Effects.All, hrax, Int64.ofBitVec_toBitVec]
  refine _root_.Host.eventually_of_interp_cps (i := 4) (by rfl) ?_
  simp only [Directive.interp, Kraken.Effects.All]
  refine _root_.Host.eventually_of_interp_cps (i := 5) (by rfl) ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp]
  simp only [Kraken.Effects.All]
  have hmem' : (Eq (ra.toUInt64.At (s0.regs.get64 .rsp)) ⋆ R) s0.dmem := hmem
  rw [Kraken.X64.load_sep _ _ .W64 _ ra.toUInt64.toBytes R hmem' (UInt64.toBytes_length _),
    Kraken.Effects.All_require_read_access]
  have hra : BitVec.ofInt 64 (Int.ofBytes ra.toUInt64.toBytes) = ra.toBitVec :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec
  rw [hra, Int64.ofBitVec_toBitVec]
  exact Eventually.done _ ⟨rfl, rfl⟩

/-- info:
'_private.LeanQbeTest.T.BinaryLayoutTest.0.LeanQbeTest.T.BinaryLayoutTest.step_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_ok

section CertHostBridge

open LeanQbe.T LeanQbe.T.Amd64

private def noopFn : Fn := ⟨"noop", [], [], fun _ _ () => .ret ()⟩

private def noopMod : Module := { fns := [noopFn] }

private def noopCode : List x64Target.Directive :=
  [ .label "noop", .instr (.regular .W64 .W64 .ret) ]

private def noopBounds : List (Sym × Nat) := [("noop", 0)]

private theorem noop_cm :
    compileModule x64Target.toIsa x64LegalTarget x64Target.frame.raBytes [] [] 0
      [noopFn] [{}] = .ok (noopCode, noopBounds) := by
  t_kernel_rfl

private theorem noop_meta :
    checkCompileLit x64Target.frame.label x64Layout.progSmall noopCode noopBounds
      ([noopFn].map Fn.name) [] 2048 = true := by
  t_kernel_rfl

private def noopCompiled : Compiled x64Target x64LegalTarget [] [] 0 [noopFn] [{}] 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean [] [] 0 [noopFn] [{}]
    2048 noopCode noopBounds noop_cm noop_meta

private def noopChunks : List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  [⟨[], [noopFn], [{}], 2048, noopCompiled⟩]

private theorem noop_link : checkLinkList x64Layout [] noopChunks = true := by
  t_kernel_rfl

private def noopCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean noopMod [] [] 0 2048 where
  chunks := noopChunks
  linkCheck := noop_link
  fns_eq := rfl
  supportsAll := supportsAll_of_eq rfl (supportsAll_of_chunks noopChunks)
  maxBound_le := by decide

private theorem noopCert_code_eq : noopCert.code = noopCode := rfl

private def noopCertSizes : Array Nat := #[1, 1]

private theorem noopCertSizes_pos : noopCertSizes.all (· > 0) = true :=
  all_pos_of_toList (by rfl)

private theorem noopCert_small : tableProgSmall noopCertSizes noopCert.code = true := by
  rfl

@[reducible] private noncomputable def noopCertHost : _root_.Host :=
  x64HostOfBinary (Int64.ofInt 0x402000) noopCertSizes noopCertSizes_pos
    noopCert.code noopCert_small

private theorem noopCertHost_prog : @_root_.Host.prog noopCertHost = noopCert.code := rfl

private theorem noopCertHost_labelsUnique : @_root_.Host.LabelsUnique noopCertHost :=
  noopCert.labelsUnique_of_prog noopCertHost noopCertHost_prog

private theorem noopCertHost_infix :
    noopCert.code.IsInfixAt (@_root_.Host.prog noopCertHost) 0 :=
  noopCert.code_infix_of_prog noopCertHost noopCertHost_prog

/-- info:
'_private.LeanQbeTest.T.BinaryLayoutTest.0.LeanQbeTest.T.BinaryLayoutTest.noopCertHost_labelsUnique'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms noopCertHost_labelsUnique

/-- info:
'_private.LeanQbeTest.T.BinaryLayoutTest.0.LeanQbeTest.T.BinaryLayoutTest.noopCertHost_infix'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms noopCertHost_infix

end CertHostBridge

end LeanQbeTest.T.BinaryLayoutTest
