/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.BitblastAriscaCert

/-!
# Bitvector Bitblasting + ARiSCA on AAPCS64 Arm64 (`LeanQbe/Claims/Arm64/BitblastArisca.lean`)

**Assurance Level:** **Assembly** (Kraken AAPCS64 Arm64 directives, layout-polymorphic over any
`[hh : Host]`, guest-parametric over any validated `.wasm` `LinkedCertScc` with stack `≤ 30720 B`;
`0` `ModuleOk` hypotheses).

## Plain-English Claim
Links `ariscaArm64WasmFullCert` with `Core` and `ArtSolver` (`≤ 32768 B`, `ba_arm64_legalSigAll`,
`ba_arm64_bound_le`, `ba_arm64_bounds_le`, `ba_arm64_emit_eq`), discharging `ModuleOk` via
`Proofs.AriscaFull` (`ba_arm64_linked_certScc_fnSpec`, `ba_arm64_unsat_eventually`, plus
parametric termination + frame + static `nvMiterProgBytes` UNSAT witness `ba_arm64_unsat_nv` /
`ba_arm64_terminates_nv`, without asserting `X0 = 20#64`).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.BitblastArisca

open Std.Tactic.BVDecide Std.ExtHashMap LeanQbe.T LeanQbe.T.Arm64
open Kraken.AArch64
open Kraken (Labels)
open LeanQbe.T.Arm64.AriscaCertWasmFull LeanQbe.T.Arm64.BitblastAriscaCert
open LeanQbe.T.Examples.Bitblast LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
open LeanQbe.T.Examples.Bitblast.Build.Arm64 LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked

public section

section KeyDefinitions
/-- `bvSolveBytesAriscaSpec`: Wasm-sandboxed bitblaster+ARiSCA UNSAT contract preserving
`WasmMemInv` and guaranteeing `20#64 → ∀ prog, BVProg.parse progBytes = some prog → prog.Unsat`. -/
public theorem bvSolveBytesAriscaSpec_def :
    bvSolveBytesAriscaSpec = fun ⟨progPtr, progLen, vmCtx, _fuel, workPtr, workCap, ⟨⟩⟩ m Q _ =>
      ∃ progBytes memBase memLen memCap R, progLen.toNat = progBytes.length ∧
        let Rhost := bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R
        Wasm.WasmMemInv true vmCtx memBase memLen memCap Rhost m ∧
          ∀ (ret : BitVec 64) (m' : Mem 64),
            (ret = 20#64 →
              ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
            (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
              Wasm.WasmMemInv true vmCtx memBase memLen' memCap Rhost m') →
            Q (ret, ⟨⟩) m' := rfl
end KeyDefinitions

/-- Signature legality for `114`-fn `ALinked.baMod` under `armLegalTarget`. -/
theorem ba_arm64_legalSigAll : LegalSigAll armLegalTarget ALinked.baMod.fns :=
  T.Arm64.BitblastAriscaCert.ba_arm64_legalSigAll

/-- Entry stack bound guarantee (`≤ 32768`) for `"bv_solve_bytes_arisca"` in `ALinked.baCert`. -/
theorem ba_arm64_bound_le : ALinked.baCert.bound "bv_solve_bytes_arisca" ≤ 32768 :=
  T.Arm64.BitblastAriscaCert.ba_arm64_bound_le

/-- Whole-module stack bound check (`≤ 32768` B across all `114` host functions). -/
theorem ba_arm64_bounds_le : ALinked.baCert.bounds.all (fun p => Nat.ble p.2 32768) = true :=
  T.Arm64.BitblastAriscaCert.ba_arm64_bounds_le

/-- Kernel emission equality tying `AEmitData.{fns, hints}` to `ALinked.baCert`. -/
theorem ba_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes ALinked.baExt [] 0 AEmitData.fns
      AEmitData.hints = Except.ok (ALinked.baCert.code, ALinked.baCert.bounds) :=
  T.Arm64.BitblastAriscaCert.ba_arm64_emit_eq

/-- Closed `Defined` + `FnSpec` for `"bv_solve_bytes_arisca"` linking any validated `.wasm` guest
`LinkedCertScc` (`≤ 30720` B) onto `[hh : Host]`. -/
theorem ba_arm64_linked_certScc_fnSpec [hh : Host] {maxBG : Nat}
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
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    armTarget.Defined hh "bv_solve_bytes_arisca" ∧
      armTarget.FnSpec hh "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec
        (ALinked.baCert.bound "bv_solve_bytes_arisca") 0 :=
  T.Arm64.BitblastAriscaCert.ba_arm64_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft
    hmemTopo guestCert hacyc hbound k_g k_h hc_g hc_h hu

/-- Closed AAPCS64 Arm64 Kraken `Eventually` UNSAT soundness (`X0 = 20#64 → prog.Unsat`)
linking any validated `.wasm` guest `LinkedCertScc` onto `[hh : Host]`. -/
theorem ba_arm64_unsat_eventually [hh : Host] {maxBG : Nat}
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
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique)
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
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∀ prog : BVLogicalExpr, Ref.BVProg.parse progBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true vmCtx memBase memLen' memCap
              (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m') ∧
          (Eq m' ⋆
            region (s.regs.SP.toBitVec -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
              (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆ Rext) st.data.dmem)
      ⟨s, Labels.label! "bv_solve_bytes_arisca"⟩ :=
  T.Arm64.BitblastAriscaCert.ba_arm64_unsat_eventually hdec haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu progPtr progLen vmCtx fuel workPtr workCap progBytes
    memBase memLen memCap R hplen hwmem s ra Rext hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmemS

/-- Parametric AAPCS64 Arm64 termination + frame + static `nvMiterProgBytes` UNSAT witness (does
NOT assert `X0 = 20#64`; `bvSolveBytesAriscaSpec` is soundness-only over an abstract guest). -/
theorem ba_arm64_unsat_nv [hh : Host] {maxBG : Nat}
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
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    let gap := List.replicate (nvVmCtx.toNat - (0x20000#64 : BitVec 64).toNat) 0
    let Rext := Eq (gap.At (0x20000#64 : BitVec 64))
    Eventually (step1 Host.exe)
      (fun st => st.pc = (0x1234 : Int64) ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = ba_arm64_nv_state.regs.getXReg r) ∧
        st.data.regs.SP = (0x20000 : UInt64) ∧
        (∀ prog : BVLogicalExpr, Ref.BVProg.parse nvMiterProgBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen', nvMemLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true nvVmCtx nvMemBase memLen' nvMemCap
              (bytes Proofs.AriscaFull.nvProgPtr nvMiterProgBytes ⋆
                region Proofs.AriscaFull.nvWorkPtr Proofs.AriscaFull.nvWorkCap.toNat ⋆ emp) m') ∧
          (Eq m' ⋆
            region (0x20000#64 -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
              (ALinked.baCert.bound "bv_solve_bytes_arisca") ⋆ Rext) st.data.dmem)
      ⟨ba_arm64_nv_state, Labels.label! "bv_solve_bytes_arisca"⟩ :=
  T.Arm64.BitblastAriscaCert.ba_arm64_unsat_nv hdec haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu
/-- Honest-name alias for `ba_arm64_unsat_nv` (termination + frame; no `X0 = 20#64` verdict). -/
abbrev ba_arm64_terminates_nv := @LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_unsat_nv
end

example : ALinked.baMod.fns.length = 114 := rfl

/-- info: 'LeanQbe.Claims.Arm64.BitblastArisca.bvSolveBytesAriscaSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastArisca.bvSolveBytesAriscaSpec_def
/-- info: 'LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_legalSigAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_legalSigAll
/-- info: 'LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_bound_le
/-- info: 'LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_bounds_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_bounds_le
/-- info: 'LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_linked_certScc_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_linked_certScc_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_unsat_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_unsat_eventually
/-- info: 'LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_unsat_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastArisca.ba_arm64_unsat_nv
end LeanQbe.Claims.Arm64.BitblastArisca
