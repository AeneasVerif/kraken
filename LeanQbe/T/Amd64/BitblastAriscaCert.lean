/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Amd64.AriscaCertWasmFull
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.ALinked
public import LeanQbe.T.Examples.Bitblast.Build.BaCommon
public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
import LeanQbe.T.FlatLemmas

/-!
# SysV x64 End-to-End UNSAT Certificate for `Bitblast + ARiSCA + WasmFull`

Exports closed signature legality (`ba_x64_legalSigAll`), stack-bound guarantees
(`ba_x64_bound_le`, `ba_x64_bounds_le`), emitter equality (`ba_x64_emit_eq`), closed
guest-linked `Defined` + `FnSpec` (`ba_x64_linked_certScc_fnSpec`), SysV x64 machine-code
`Eventually` UNSAT soundness (`ba_x64_unsat_eventually`), and parametric termination + frame +
static `nvMiterProgBytes` UNSAT witness (`ba_x64_unsat_nv` / `ba_x64_terminates_nv`, no
`%rax = 20#64` verdict) over `ALinked.baCert` (`0` `ModuleOk` hypotheses).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.BitblastAriscaCert

open Std Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.BenchmarkCertKit LeanQbe.T.Amd64
open Kraken (Labels)
open LeanQbe.T.Amd64.AriscaCertWasmFull
open LeanQbe.T.Examples.Bitblast
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
open LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Bitblast.Build.Amd64

/-- Static signature legality for `ALinked.baMod` (`114` fns) under `x64LegalTarget`. -/
theorem ba_x64_legalSigAll : LegalSigAll x64LegalTarget ALinked.baMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee for `"bv_solve_bytes_arisca"` in `ALinked.baCert`. -/
theorem ba_x64_bound_le : ALinked.baCert.bound "bv_solve_bytes_arisca" ≤ 32768 :=
  ALinked.ba_bound_le

/-- Whole-module stack bound check (`≤ 32768` B across all `114` host functions). -/
theorem ba_x64_bounds_le : ALinked.baCert.bounds.all (fun p => Nat.ble p.2 32768) = true :=
  ALinked.ba_bounds_le

/-- Kernel-proven emission equality tying `AEmitData.{fns, hints}` to `ALinked.baCert`. -/
theorem ba_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes ALinked.baExt [] 0
        AEmitData.fns AEmitData.hints =
      Except.ok (ALinked.baCert.code, ALinked.baCert.bounds) :=
  ALinked.ba_emit_eq

section Generic
variable [hh : Host]

/-- Closed SysV x64 `Defined` + `FnSpec` for `"bv_solve_bytes_arisca"` on any host `[hh : Host]`
containing both a validated `.wasm` guest `LinkedCertScc` (`≤ 30720` B) and `ALinked.baCert`. -/
theorem ba_x64_linked_certScc_fnSpec {maxBG : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "bv_solve_bytes_arisca" ∧
      x64Target.FnSpec hh "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec
        (ALinked.baCert.bound "bv_solve_bytes_arisca") 0 :=
  BaCommon.ba_linked_certScc_fnSpec_gen hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc
    hbound (by decide) ALinked.baCert hh k_g k_h hc_g hc_h hu rfl rfl rfl

/-- Closed SysV x64 Kraken `Eventually` UNSAT theorem for `"bv_solve_bytes_arisca"` (`rdi..r9`,
`rax = 20#64 → prog.Unsat`) preserving `WasmMemInv`, callee-saved registers, `rsp + 8`, and
`(Eq m' ⋆ region ... (bound + 8) ⋆ Rext)`. -/
theorem ba_x64_unsat_eventually {maxBG : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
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
    (hrdi : s.regs.get64 .rdi = progPtr) (hrsi : s.regs.get64 .rsi = progLen)
    (hrdx : s.regs.get64 .rdx = vmCtx) (hrcx : s.regs.get64 .rcx = fuel)
    (hr8 : s.regs.get64 .r8 = workPtr) (hr9 : s.regs.get64 .r9 = workCap)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemS : (Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
        (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ Rext) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 20#64 →
          ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr,
            Ref.BVProg.parse progBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen',
            memLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true vmCtx memBase memLen' memCap
              (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m') ∧
          (Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
              (ALinked.baCert.bound "bv_solve_bytes_arisca" + 8) ⋆ Rext) st.data.dmem)
      ⟨s, Labels.label! "bv_solve_bytes_arisca"⟩ :=
  BaCommon.ba_unsat_eventually_of_abi x64BenchAbi hh
    (ba_x64_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc
      hbound k_g k_h hc_g hc_h hu).2
    progPtr progLen vmCtx fuel workPtr workCap progBytes memBase memLen memCap R hplen hwmem
    s ra Rext hrdi hrsi hrdx hrcx hr8 hr9 hsp hmemS

/-- Concrete SysV x64 initial machine state for the parametric termination + frame witness on
`nvMiterProgBytes` (`sp0 = 0x20008#64`, `ra0 = 0x1234`, `nvVmCtx = 0x100000#64`, `nvMem`). -/
@[expose] noncomputable def ba_x64_nv_state : MachineData :=
  { regs :=
      { rsp := (0x20008 : UInt64)
        rdi := UInt64.ofBitVec nvProgPtr
        rsi := UInt64.ofBitVec nvProgLen
        rdx := UInt64.ofBitVec nvVmCtx
        rcx := UInt64.ofBitVec nvFuel
        r8  := UInt64.ofBitVec nvWorkPtr
        r9  := UInt64.ofBitVec nvWorkCap }
    zmms := {}
    dmem := BaCommon.nvHostMem 0x20008#64 (ALinked.baCert.bound "bv_solve_bytes_arisca")
      (Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt) }

/-- Parametric SysV x64 termination + frame + static `nvMiterProgBytes` (`!(0#1 = 0#1)`) UNSAT
witness on `step1 Host.exe`. Proves return to `ra`, callee-saved/`rsp`/`WasmMemInv` framing, and
static input UNSAT over any validated `.wasm` guest; does NOT assert `%rax = 20#64` (since
`bvSolveBytesAriscaSpec` is soundness-only over an abstract guest). -/
theorem ba_x64_unsat_nv {maxBG : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    let gap := List.replicate
      (nvVmCtx.toNat - ((0x20008#64 : BitVec 64).toNat +
        (Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt).length)) 0
    let Rext := Eq (gap.At ((0x20008#64 : BitVec 64) +
      BitVec.ofNat 64 (Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt).length))
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = ba_x64_nv_state.regs.get64 r) ∧
        st.data.regs.get64 .rsp = 0x20008#64 + 8#64 ∧
        (∀ prog : Std.Tactic.BVDecide.BVLogicalExpr,
          Ref.BVProg.parse nvMiterProgBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen',
            nvMemLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true nvVmCtx nvMemBase memLen' nvMemCap
              (bytes nvProgPtr nvMiterProgBytes ⋆ region nvWorkPtr nvWorkCap.toNat ⋆ emp) m') ∧
          (Eq m' ⋆
            region (0x20008#64 -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
              (ALinked.baCert.bound "bv_solve_bytes_arisca" + 8) ⋆ Rext) st.data.dmem)
      ⟨ba_x64_nv_state, Labels.label! "bv_solve_bytes_arisca"⟩ := by
  have hb : ALinked.baCert.bound "bv_solve_bytes_arisca" ≤ (0x20008#64 : BitVec 64).toNat := by
    have hbd := ALinked.ba_bound_le
    have hspVal : (0x20008#64 : BitVec 64).toNat = 131080 := rfl
    omega
  have hfit : (0x20008#64 : BitVec 64).toNat +
      (Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt).length ≤ nvVmCtx.toNat := by
    rw [Int.toBytes_length]
    decide
  have hspEq : ba_x64_nv_state.regs.get64 .rsp = 0x20008#64 := rfl
  have hspAlign : (ba_x64_nv_state.regs.get64 .rsp + 8#64).toNat % 16 = 0 := by
    rw [hspEq]; decide
  have hmemS := BaCommon.nvHostMem_sep 0x20008#64
    (ALinked.baCert.bound "bv_solve_bytes_arisca")
    (Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt) hb hfit
  have hmemS' :
      (Eq nvMem ⋆
        x64BenchAbi.entryFrame ba_x64_nv_state (0x1234 : Int64)
          (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆
        Eq ((List.replicate (nvVmCtx.toNat - ((0x20008#64 : BitVec 64).toNat +
            (Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt).length)) 0).At
          ((0x20008#64 : BitVec 64) +
            BitVec.ofNat 64 (Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt).length)))
        (x64BenchAbi.T.mach.mem ba_x64_nv_state) := by
    dsimp only [x64BenchAbi, BenchmarkCertKit.BenchAbi.entryFrame]
    change (Eq nvMem ⋆
      (region (ba_x64_nv_state.regs.get64 .rsp -
          BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
        (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆
        cell64 (ba_x64_nv_state.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆ _)
      (BaCommon.nvHostMem 0x20008#64 (ALinked.baCert.bound "bv_solve_bytes_arisca")
        (Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt))
    rw [hspEq]
    exact hmemS
  have hev := BaCommon.ba_unsat_nv_of_abi x64BenchAbi hh
    (ba_x64_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc
      hbound k_g k_h hc_g hc_h hu).2
    ba_x64_nv_state (0x1234 : Int64) _ rfl rfl rfl rfl rfl rfl hspAlign hmemS'
  dsimp only [x64BenchAbi, BenchmarkCertKit.BenchAbi.spRestored,
    BenchmarkCertKit.BenchAbi.exitFrame] at hev
  rw [hspEq] at hev
  exact hev

end Generic

/-- Honest-name alias for `ba_x64_unsat_nv` (termination + frame; no `%rax = 20#64` verdict). -/
abbrev ba_x64_terminates_nv := @ba_x64_unsat_nv

end LeanQbe.T.Amd64.BitblastAriscaCert
