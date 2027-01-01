/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.BenchAbi
public import LeanQbe.T.Arm64.AriscaCertWasmFull
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked
public import LeanQbe.T.Examples.Bitblast.Build.BaCommon
public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
import LeanQbe.T.FlatLemmas

/-!
# AAPCS64 Arm64 End-to-End UNSAT Certificate for `Bitblast + ARiSCA + WasmFull`

Exports closed signature legality (`ba_arm64_legalSigAll`), stack-bound guarantees
(`ba_arm64_bound_le`, `ba_arm64_bounds_le`), emitter equality (`ba_arm64_emit_eq`), closed
guest-linked `Defined` + `FnSpec` (`ba_arm64_linked_certScc_fnSpec`), AAPCS64 Arm64 machine-code
`Eventually` UNSAT soundness (`ba_arm64_unsat_eventually`), and parametric termination + frame +
static `nvMiterProgBytes` UNSAT witness (`ba_arm64_unsat_nv` / `ba_arm64_terminates_nv`, no
`X0 = 20#64` verdict) over `ALinked.baCert` (`0` `ModuleOk` hypotheses).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.BitblastAriscaCert

open Std Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.BenchmarkCertKit LeanQbe.T.Arm64
open Kraken (Labels)
open LeanQbe.T.Arm64.AriscaCertWasmFull
open LeanQbe.T.Examples.Bitblast
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
open LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Bitblast.Build.Arm64

/-- Static signature legality for `ALinked.baMod` (`114` fns) under `armLegalTarget`. -/
theorem ba_arm64_legalSigAll : LegalSigAll armLegalTarget ALinked.baMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee for `"bv_solve_bytes_arisca"` in `ALinked.baCert`. -/
theorem ba_arm64_bound_le : ALinked.baCert.bound "bv_solve_bytes_arisca" ≤ 32768 :=
  ALinked.ba_bound_le

/-- Whole-module stack bound check (`≤ 32768` B across all `114` host functions). -/
theorem ba_arm64_bounds_le : ALinked.baCert.bounds.all (fun p => Nat.ble p.2 32768) = true :=
  ALinked.ba_bounds_le

/-- Kernel-proven emission equality tying `AEmitData.{fns, hints}` to `ALinked.baCert`. -/
theorem ba_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes ALinked.baExt [] 0
        AEmitData.fns AEmitData.hints =
      Except.ok (ALinked.baCert.code, ALinked.baCert.bounds) :=
  ALinked.ba_emit_eq

section Generic
variable [hh : Host]

/-- Closed AAPCS64 Arm64 `Defined` + `FnSpec` for `"bv_solve_bytes_arisca"` on any host
`[hh : Host]` containing both a validated `.wasm` guest `LinkedCertScc` (`≤ 30720` B) and
`ALinked.baCert`. -/
theorem ba_arm64_linked_certScc_fnSpec {maxBG : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    armTarget.Defined hh "bv_solve_bytes_arisca" ∧
      armTarget.FnSpec hh "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec
        (ALinked.baCert.bound "bv_solve_bytes_arisca") 0 :=
  BaCommon.ba_linked_certScc_fnSpec_gen hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc
    hbound (by decide) ALinked.baCert hh k_g k_h hc_g hc_h hu rfl rfl rfl

/-- Closed AAPCS64 Arm64 Kraken `Eventually` UNSAT theorem for `"bv_solve_bytes_arisca"`
(`X0..X5`, `X0 = 20#64 → prog.Unsat`) preserving `WasmMemInv`, callee-saved `X19..X29`,
`SP`, and `(Eq m' ⋆ region ... bound ⋆ Rext)`. -/
theorem ba_arm64_unsat_eventually {maxBG : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique)
    (progPtr progLen vmCtx fuel workPtr workCap : BitVec 64) (progBytes : List UInt8)
    (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (hplen : progLen.toNat = progBytes.length)
    (hwmem : Wasm.WasmMemInv true vmCtx memBase memLen memCap
      (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m)
    (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = progPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = progLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = vmCtx)
    (hx3 : (s.regs.getXReg .X3).toBitVec = fuel)
    (hx4 : (s.regs.getXReg .X4).toBitVec = workPtr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = workCap)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmemS : (Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
        (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆ Rext) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr,
            Ref.BVProg.parse progBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen',
            memLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true vmCtx memBase memLen' memCap
              (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m') ∧
          (Eq m' ⋆
            region (s.regs.SP.toBitVec -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
              (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆ Rext) st.data.dmem)
      ⟨s, Labels.label! "bv_solve_bytes_arisca"⟩ :=
  BaCommon.ba_unsat_eventually_of_abi arm64BenchAbi hh
    (ba_arm64_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc
      hbound k_g k_h hc_g hc_h hu).2
    progPtr progLen vmCtx fuel workPtr workCap progBytes memBase memLen memCap R hplen hwmem
    s ra Rext hx0 hx1 hx2 hx3 hx4 hx5 ⟨hra, hsp⟩ hmemS

/-- Concrete AAPCS64 Arm64 initial machine state for the parametric termination + frame witness on
`nvMiterProgBytes` (`sp0 = 0x20000#64`, `ra0 = 0x1234`, `nvVmCtx = 0x100000#64`, `nvMem`). -/
@[expose] noncomputable def ba_arm64_nv_state : MachineData :=
  { regs :=
      { SP := (0x20000 : UInt64)
        X30 := (0x1234 : Int64).toUInt64
        X0 := UInt64.ofBitVec nvProgPtr
        X1 := UInt64.ofBitVec nvProgLen
        X2 := UInt64.ofBitVec nvVmCtx
        X3 := UInt64.ofBitVec nvFuel
        X4 := UInt64.ofBitVec nvWorkPtr
        X5 := UInt64.ofBitVec nvWorkCap }
    dmem := BaCommon.nvHostMem 0x20000#64 (ALinked.baCert.bound "bv_solve_bytes_arisca") [] }

/-- Parametric AAPCS64 Arm64 termination + frame + static `nvMiterProgBytes` (`!(0#1 = 0#1)`)
UNSAT witness on `step1 Host.exe`. Proves return to `ra`, callee-saved/`SP`/`WasmMemInv` framing,
and static input UNSAT over any validated `.wasm` guest; does NOT assert `X0 = 20#64` (since
`bvSolveBytesAriscaSpec` is soundness-only over an abstract guest). -/
theorem ba_arm64_unsat_nv {maxBG : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    let gap := List.replicate (nvVmCtx.toNat - (0x20000#64 : BitVec 64).toNat) 0
    let Rext := Eq (gap.At (0x20000#64 : BitVec 64))
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = ba_arm64_nv_state.regs.getXReg r) ∧
        st.data.regs.SP = (0x20000 : UInt64) ∧
        (∀ prog : Std.Tactic.BVDecide.BVLogicalExpr,
          Ref.BVProg.parse nvMiterProgBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen',
            nvMemLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true nvVmCtx nvMemBase memLen' nvMemCap
              (bytes nvProgPtr nvMiterProgBytes ⋆ region nvWorkPtr nvWorkCap.toNat ⋆ emp) m') ∧
          (Eq m' ⋆
            region (0x20000#64 -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
              (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆ Rext) st.data.dmem)
      ⟨ba_arm64_nv_state, Labels.label! "bv_solve_bytes_arisca"⟩ := by
  have hb : ALinked.baCert.bound "bv_solve_bytes_arisca" ≤ (0x20000#64 : BitVec 64).toNat := by
    have hbd := ALinked.ba_bound_le
    have hspVal : (0x20000#64 : BitVec 64).toNat = 131072 := rfl
    omega
  have hfit : (0x20000#64 : BitVec 64).toNat + ([] : List UInt8).length ≤ nvVmCtx.toNat := by
    decide
  have hspEq : ba_arm64_nv_state.regs.SP = (0x20000 : UInt64) := rfl
  have hspBit : ba_arm64_nv_state.regs.SP.toBitVec = 0x20000#64 := rfl
  have hspAlign : ba_arm64_nv_state.regs.SP.toNat % 16 = 0 := by
    rw [hspEq]; decide
  have hra : ba_arm64_nv_state.regs.X30 = (0x1234 : Int64).toUInt64 := rfl
  have hmemS := BaCommon.nvHostMem_sep 0x20000#64
    (ALinked.baCert.bound "bv_solve_bytes_arisca") [] hb hfit
  have hmemS' :
      (Eq nvMem ⋆
        arm64BenchAbi.entryFrame ba_arm64_nv_state (0x1234 : Int64)
          (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆
        Eq ((List.replicate (nvVmCtx.toNat - (0x20000#64 : BitVec 64).toNat) 0).At
          (0x20000#64 : BitVec 64)))
        (arm64BenchAbi.T.mach.mem ba_arm64_nv_state) := by
    dsimp only [arm64BenchAbi, BenchmarkCertKit.BenchAbi.entryFrame]
    change (Eq nvMem ⋆
      region (ba_arm64_nv_state.regs.SP.toBitVec -
          BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
        (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆ _)
      (BaCommon.nvHostMem 0x20000#64 (ALinked.baCert.bound "bv_solve_bytes_arisca") [])
    rw [hspBit]
    have hEmp : Eq (([] : List UInt8).At (0x20000#64 : BitVec 64)) = emp := by
      rw [list_At_nil_eq_empty]
      exact eq_empty_eq_emp
    refine sep_mono_mid (fun _ hm => ?_) hmemS
    rw [hEmp, sep_emp] at hm
    exact hm
  have hev := BaCommon.ba_unsat_nv_of_abi arm64BenchAbi hh
    (ba_arm64_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc
      hbound k_g k_h hc_g hc_h hu).2
    ba_arm64_nv_state (0x1234 : Int64) _ rfl rfl rfl rfl rfl rfl ⟨hra, hspAlign⟩ hmemS'
  dsimp only [arm64BenchAbi, BenchmarkCertKit.BenchAbi.spRestored,
    BenchmarkCertKit.BenchAbi.exitFrame] at hev
  have hspBit' : UInt64.toBitVec (0x20000 : UInt64) = 0x20000#64 := rfl
  rw [hspEq, hspBit'] at hev
  exact hev

end Generic

/-- Honest-name alias for `ba_arm64_unsat_nv` (termination + frame; no `X0 = 20#64` verdict). -/
abbrev ba_arm64_terminates_nv := @ba_arm64_unsat_nv

end LeanQbe.T.Arm64.BitblastAriscaCert
