/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BitblastAriscaCert

/-!
# Bitblast + ARiSCA + WasmFull Certificate on x86-64 (`LeanQbe/Claims/X64/BitblastArisca.lean`)

**Assurance Level:** **Assembly** (Kraken SysV x86-64 directives, layout-polymorphic over any
`[hh : Host]`, guest-parametric over any validated `.wasm` `LinkedCertScc` with stack `≤ 30720 B`;
`0` `ModuleOk` hypotheses).

## Plain-English Claim
* `ba_x64_legalSigAll`, `ba_x64_bound_le` (`≤ 32768 B`), `ba_x64_bounds_le`, & `ba_x64_emit_eq`:
  Kernel legality, stack bounds across `ariscaX64WasmFullCert ++ coreLC ++ artLC`, and
  `compileModule` emission equality for `AEmitData.{fns, hints}`.
* `ba_x64_linked_certScc_fnSpec` & `ba_x64_unsat_eventually`: Closed end-to-end guest-linked
  soundness (`0` `ModuleOk` hypotheses) for any validated `.wasm` guest `LinkedCertScc`
  (`≤ 30720 B`), proving `prog.Unsat` whenever `%rax = 20#64` + `WasmMemInv` preservation.
* `ba_x64_unsat_nv` (`ba_x64_terminates_nv`): Parametric termination + frame + static
  `nvMiterProgBytes` UNSAT witness (does NOT assert `%rax = 20#64` over an abstract guest).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.BitblastArisca

open Std.Internal.Sat Std.Tactic.BVDecide Std.ExtHashMap LeanQbe.T LeanQbe.T.Amd64
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T.BenchmarkCertKit LeanQbe.T.Amd64.AriscaCertWasmFull
open LeanQbe.T.Amd64.BitblastAriscaCert
open LeanQbe.T.Examples.Bitblast LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
open LeanQbe.T.Examples.Bitblast.Build.Amd64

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

/-- Signature legality for `114`-fn `ALinked.baMod` under `x64LegalTarget`. -/
theorem ba_x64_legalSigAll : LegalSigAll x64LegalTarget ALinked.baMod.fns :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_legalSigAll
/-- Stack bound (`≤ 32768` B) for `"bv_solve_bytes_arisca"` in `ALinked.baCert`. -/
theorem ba_x64_bound_le : ALinked.baCert.bound "bv_solve_bytes_arisca" ≤ 32768 :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_bound_le
/-- Whole-module stack bound check (`≤ 32768` B across all `114` host functions). -/
theorem ba_x64_bounds_le : ALinked.baCert.bounds.all (fun p => Nat.ble p.2 32768) = true :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_bounds_le
/-- Kernel `compileModule` equality for `AEmitData.{fns, hints}` (`baCert`). -/
theorem ba_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes ALinked.baExt [] 0
        AEmitData.fns AEmitData.hints = Except.ok (ALinked.baCert.code, ALinked.baCert.bounds) :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_emit_eq

/-- Closed `Defined` + `FnSpec` for `"bv_solve_bytes_arisca"` linking any validated `.wasm` guest
`LinkedCertScc` (`≤ 30720` B) onto `[hh : Host]`. -/
theorem ba_x64_linked_certScc_fnSpec [hh : Host] {maxBG : Nat}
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
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    x64Target.Defined hh "bv_solve_bytes_arisca" ∧
      x64Target.FnSpec hh "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec
        (ALinked.baCert.bound "bv_solve_bytes_arisca") 0 :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft
    hmemTopo guestCert hacyc hbound k_g k_h hc_g hc_h hu

/-- Closed SysV x64 Kraken `Eventually` UNSAT soundness (`%rax = 20#64 → prog.Unsat`)
linking any validated `.wasm` guest `LinkedCertScc` onto `[hh : Host]`. -/
theorem ba_x64_unsat_eventually [hh : Host] {maxBG : Nat}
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
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique)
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
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 20#64 →
          ∀ prog : BVLogicalExpr, Ref.BVProg.parse progBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true vmCtx memBase memLen' memCap
              (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m') ∧
          (Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
              (ALinked.baCert.bound "bv_solve_bytes_arisca" + 8) ⋆ Rext) st.data.dmem)
      ⟨s, Labels.label! "bv_solve_bytes_arisca"⟩ :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_unsat_eventually hdec haux hsub hwf hname hmem hft
    hmemTopo guestCert hacyc hbound k_g k_h hc_g hc_h hu progPtr progLen vmCtx fuel workPtr workCap
    progBytes memBase memLen memCap R hplen hwmem s ra Rext hrdi hrsi hrdx hrcx hr8 hr9 hsp hmemS

/-- Parametric SysV x64 termination + frame + static `nvMiterProgBytes` UNSAT witness (does NOT
assert `%rax = 20#64`; `bvSolveBytesAriscaSpec` is soundness-only over an abstract guest). -/
theorem ba_x64_unsat_nv [hh : Host] {maxBG : Nat}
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
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ALinked.baCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    let gap := List.replicate
      (nvVmCtx.toNat - ((0x20008#64 : BitVec 64).toNat +
        (Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt).length)) 0
    let Rext := Eq (gap.At ((0x20008#64 : BitVec 64) +
      BitVec.ofNat 64 (Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt).length))
    Eventually (step1 Host.exe)
      (fun st => st.pc = (0x1234 : Int64) ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = ba_x64_nv_state.regs.get64 r) ∧
        st.data.regs.get64 .rsp = 0x20008#64 + 8#64 ∧
        (∀ prog : BVLogicalExpr, Ref.BVProg.parse nvMiterProgBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen', nvMemLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true nvVmCtx nvMemBase memLen' nvMemCap
              (bytes Proofs.AriscaFull.nvProgPtr nvMiterProgBytes ⋆
                region Proofs.AriscaFull.nvWorkPtr Proofs.AriscaFull.nvWorkCap.toNat ⋆ emp) m') ∧
          (Eq m' ⋆
            region (0x20008#64 -
                BitVec.ofNat 64 (ALinked.baCert.bound "bv_solve_bytes_arisca"))
              (ALinked.baCert.bound "bv_solve_bytes_arisca" + 8) ⋆ Rext) st.data.dmem)
      ⟨ba_x64_nv_state, Labels.label! "bv_solve_bytes_arisca"⟩ :=
  LeanQbe.T.Amd64.BitblastAriscaCert.ba_x64_unsat_nv hdec haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu
/-- Honest-name alias for `ba_x64_unsat_nv` (termination + frame; no `%rax = 20#64` verdict). -/
abbrev ba_x64_terminates_nv := @LeanQbe.Claims.X64.BitblastArisca.ba_x64_unsat_nv
end

/-- info: 'LeanQbe.Claims.X64.BitblastArisca.bvSolveBytesAriscaSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastArisca.bvSolveBytesAriscaSpec_def
/-- info: 'LeanQbe.Claims.X64.BitblastArisca.ba_x64_legalSigAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastArisca.ba_x64_legalSigAll
/-- info: 'LeanQbe.Claims.X64.BitblastArisca.ba_x64_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastArisca.ba_x64_bound_le
/-- info: 'LeanQbe.Claims.X64.BitblastArisca.ba_x64_bounds_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastArisca.ba_x64_bounds_le
/-- info: 'LeanQbe.Claims.X64.BitblastArisca.ba_x64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastArisca.ba_x64_emit_eq
/-- info: 'LeanQbe.Claims.X64.BitblastArisca.ba_x64_linked_certScc_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastArisca.ba_x64_linked_certScc_fnSpec
/-- info: 'LeanQbe.Claims.X64.BitblastArisca.ba_x64_unsat_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastArisca.ba_x64_unsat_eventually
/-- info: 'LeanQbe.Claims.X64.BitblastArisca.ba_x64_unsat_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastArisca.ba_x64_unsat_nv
end LeanQbe.Claims.X64.BitblastArisca
