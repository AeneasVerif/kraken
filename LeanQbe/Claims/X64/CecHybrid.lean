/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.CecHybCert

/-!
# Hybrid CEC v2 Certificate (`CEC + Kissat + Bitblast + ARiSCA + Wasm32`) on x86-64

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic over directives) for
`HybLinked.cecHybCert` (`ALinked.baCert` + deduplicated `Kissat.Build.Amd64.Full.fullCert` +
`Core.cecCoreLC` + `Art.cecArtLC`, sole extern `wasmGuestExtern`, `0` `ModuleOk` hypotheses, no
LRAT, strictly `.checked` Wasm32 guest via `decodeNormalizeAndLowerWasm` + `LinkedCertScc`).

## Plain-English Claim
1. `cecHyb_x64_legalSigAll`, `cecHyb_x64_bound_le` (`≤ 34816` B), `cecHyb_x64_bound_eq`
   (`31120` B), `cecHyb_x64_bounds_le`, & `cecHyb_x64_emit_eq`: Kernel legality, stack bounds,
   and `compileModule` directive equality tying computable `HybEmitData.{fns, hints}` directly
   to `HybLinked.cecHybCert`.
2. `cecHyb_x64_fnSpec`, `cecHyb_x64_accept_sound`, & `cecHyb_x64_cex_sound`: For any `[hh : Host]`
   embedding both `HybLinked.cecHybCert.code` and a validated `.wasm` guest `LinkedCertScc`
   (`bound ≤ 30720` B) with `LabelsUnique`, `"cec_check_bytes_hybrid"` satisfies
   `cecCheckBytesHybridSpec`, frames callee-saved regs / `rsp + 8` / hybrid descriptor + Wasm SFI
   memory, proves `MiterEquiv` on `%rax = 20#64`, and proves `MiterNonEquiv` on `%rax = 10#64`.

## Trusted Definitions (TCB)
* `Aig`, `CecMiter`, `MiterEquiv`, `MiterNonEquiv`, `CecProb`, `parseCecProb`, `bytesMem`,
  `WasmMemInv`, `cecWasmMem`, `cecHybDescMem`, `cecCheckBytesHybridSpec`, `HybLinked.cecHybCert`,
  `decodeNormalizeAndLowerWasm`, `HybEmitData.{fns, hints}`, `x64Target`, `Host`, `step1`.

## Explicit Non-Claims / Known Gaps
* **Assembly Kraken scope (`step1`, not `stepB`)** & **guest-parametric**: Machine-byte ELF/JIT
  assembly belongs in `Claims/X64/AsmV2.lean` / `ByteSem.lean`. Concrete Wasm32 guest
  instantiation must supply a validated `.wasm` module and its `LinkedCertScc` (`≤ 30720` B).
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) via `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.CecHybrid

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64 LeanQbe.T.Amd64.CecHybCert
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T.Amd64.AriscaCertWasmFull
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Spec LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge LeanQbe.T.Examples.Cec.Build.Amd64

public section

section KeyDefinitions
/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl
/-- `x64Target.FnSpec h sym spec n nX`: SysV execution satisfies `spec` on `n`-byte frame `R`. -/
public theorem x64Target_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    x64Target.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
        x64Target.ArgsIn args s → x64Target.frameSpec.raReg s ra →
        x64Target.frameSpec.spEntry (s.regs.get64 .rsp) →
        (s.dmem =⋆ Eq m ⋆ x64Target.Entry (s.regs.get64 .rsp) ra n ⋆ R) →
        Eventually (step1 h.exe) (fun st =>
          (st.pc = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64), Q rets m' ∧
            x64Target.RetsIn rets st.data ∧ x64Target.Restored s st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆ x64Target.Exit (s.regs.get64 .rsp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
            X sym' cs xs m' ∧ x64Target.Defined h sym' ∧
            st.pc = x64Target.mach.labelAddr h sym' ∧ x64Target.ArgsIn xs st.data ∧
            x64Target.frameSpec.spEntry (st.data.regs.get64 .rsp) ∧
            ∃ (ra' : Int64) (n' : Nat) (F : Mem 64 → Prop),
              nX ≤ n' ∧ n' + 8 ≤ 2 ^ 64 ∧ x64Target.frameSpec.raReg st.data ra' ∧
              (st.data.dmem =⋆ Eq m' ⋆
                x64Target.Entry (st.data.regs.get64 .rsp) ra' n' ⋆ F ⋆ R)))
          ⟨s, x64Target.mach.labelAddr h sym⟩ := Iff.rfl
/-- Combinational equivalence of a dual-output AIG miter under every primary-input valuation `ρ`. -/
public theorem MiterEquiv_def (m : CecMiter) :
    MiterEquiv m ↔
      ∀ ρ : Nat → Bool, ∀ p ∈ m.outs, m.orig.evalLit ρ p.1 = m.orig.evalLit ρ p.2 := Iff.rfl
/-- Combinational non-equivalence: existence of a distinguishing primary-input assignment `ρ`. -/
public theorem MiterNonEquiv_def (m : CecMiter) :
    MiterNonEquiv m ↔ ∃ ρ : Nat → Bool, MiterCounterexample m ρ := Iff.rfl
/-- Certificate-opaque Wasm sandbox linear-memory ownership at `vmCtx`. -/
public theorem cecWasmMem_def (vmCtx memBase memCap : BitVec 64) (m : Mem 64) :
    cecWasmMem vmCtx memBase memCap m ↔
      ∃ memLen : BitVec 64, WasmMemInv true vmCtx memBase memLen memCap emp m := Iff.rfl
/-- Separation-logic footprint of the `48`-byte `CecHybDesc` struct (`6 × cell64`). -/
public theorem cecHybDescMem_def (hdPtr : BitVec 64) (d : CecHybDescState) :
    cecHybDescMem hdPtr d =
      (cell64 hdPtr d.work_ptr ⋆ cell64 (hdPtr + 8#64) d.work_cap ⋆
       cell64 (hdPtr + 16#64) d.ar_work_ptr ⋆ cell64 (hdPtr + 24#64) d.ar_work_cap ⋆
       cell64 (hdPtr + 32#64) d.wasm_fuel ⋆ cell64 (hdPtr + 40#64) d.reserved) := rfl
/-- Top-level hybrid `cec_check_bytes_hybrid` contract (`cecCheckBytesHybridSpec`). -/
public theorem cecCheckBytesHybridSpec_def
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    cecCheckBytesHybridSpec (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q X ↔
      ∃ (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
        (memBase memCap : BitVec 64) (R : Mem 64 → Prop),
        probBs.length = probLen.toNat ∧ hintsBs.length = hintsLen.toNat ∧
        workBs.length = d.work_cap.toNat ∧
        (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
          bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
          cecWasmMem vmCtx memBase memCap ⋆ R) m ∧
        ∀ (res : BitVec 64) (workBs' : List UInt8) m',
          workBs'.length = d.work_cap.toNat →
          (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
          (res = cecAccept64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
          (res = cecSat64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ R) m' → Q (res, ()) m' := Iff.rfl
end KeyDefinitions

/-- Signature legality for `HybLinked.cecHybMod` under `x64LegalTarget`. -/
theorem cecHyb_x64_legalSigAll : LegalSigAll x64LegalTarget HybLinked.cecHybMod.fns :=
  LeanQbe.T.Amd64.CecHybCert.cecHyb_x64_legalSigAll
/-- Stack bound (`≤ 34816` B) for `"cec_check_bytes_hybrid"` in `HybLinked.cecHybCert`. -/
theorem cecHyb_x64_bound_le : HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" ≤ 34816 :=
  LeanQbe.T.Amd64.CecHybCert.cecHyb_x64_bound_le
/-- Exact stack bound (`31120` B) for `"cec_check_bytes_hybrid"` in `HybLinked.cecHybCert`. -/
theorem cecHyb_x64_bound_eq : HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" = 31120 :=
  LeanQbe.T.Amd64.CecHybCert.cecHyb_x64_bound_eq
/-- Whole-module stack bound check (`≤ 34816` B across all hybrid host functions). -/
theorem cecHyb_x64_bounds_le :
    HybLinked.cecHybCert.bounds.all (fun p => Nat.ble p.2 34816) = true :=
  LeanQbe.T.Amd64.CecHybCert.cecHyb_x64_bounds_le
/-- Kernel `compileModule` equality tying `HybEmitData.{fns, hints}` to `HybLinked.cecHybCert`. -/
theorem cecHyb_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes ALinked.baExt [] 0
        HybEmitData.fns HybEmitData.hints =
      Except.ok (HybLinked.cecHybCert.code, HybLinked.cecHybCert.bounds) :=
  LeanQbe.T.Amd64.CecHybCert.cecHyb_x64_emit_eq

/-- Arbitrary-`Host` `Defined` + `FnSpec` for `"cec_check_bytes_hybrid"` composing
`HybLinked.cecHybCert` with any validated `.wasm` guest `LinkedCertScc`. -/
theorem cecHyb_x64_fnSpec [hh : Host] {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : WFunc}
    (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert :
      LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    x64Target.Defined hh "cec_check_bytes_hybrid" ∧
      x64Target.FnSpec hh "cec_check_bytes_hybrid" cecCheckBytesHybridSpec
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") 0 :=
  LeanQbe.T.Amd64.CecHybCert.cecHyb_x64_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu

/-- Arbitrary-`Host` SysV x64 accept soundness (`%rax = 20#64 → MiterEquiv`) + framing. -/
theorem cecHyb_x64_accept_sound [hh : Host] {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : WFunc}
    (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert :
      LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8) (memBase memCap : BitVec 64)
    (m : Mem 64) (Rm R : Mem 64 → Prop) (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat) (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr) (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr) (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = vmCtx) (hr9 : s.regs.get64 .r9 = hdPtr)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 20#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
              (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" + 8) ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  LeanQbe.T.Amd64.CecHybCert.cecHyb_x64_accept_sound hdec haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu probPtr probLen hintsPtr hintsLen vmCtx hdPtr d
    probBs hintsBs workBs memBase memCap m Rm R s ra hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8
    hr9 hsp hmemS

/-- Arbitrary-`Host` SysV x64 CEX soundness (`%rax = 10#64 → MiterNonEquiv`) + framing. -/
theorem cecHyb_x64_cex_sound [hh : Host] {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : WFunc}
    (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert :
      LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8) (memBase memCap : BitVec 64)
    (m : Mem 64) (Rm R : Mem 64 → Prop) (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat) (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr) (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr) (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = vmCtx) (hr9 : s.regs.get64 .r9 = hdPtr)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 10#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
              (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" + 8) ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  LeanQbe.T.Amd64.CecHybCert.cecHyb_x64_cex_sound hdec haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu probPtr probLen hintsPtr hintsLen vmCtx hdPtr d
    probBs hintsBs workBs memBase memCap m Rm R s ra hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8
    hr9 hsp hmemS
end

/-- info: 'LeanQbe.Claims.X64.CecHybrid.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.CecHybrid.x64Target_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.x64Target_FnSpec_def
/-- info: 'LeanQbe.Claims.X64.CecHybrid.MiterEquiv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.MiterEquiv_def
/-- info: 'LeanQbe.Claims.X64.CecHybrid.MiterNonEquiv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.MiterNonEquiv_def
/-- info: 'LeanQbe.Claims.X64.CecHybrid.cecWasmMem_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.cecWasmMem_def
/-- info: 'LeanQbe.Claims.X64.CecHybrid.cecHybDescMem_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.cecHybDescMem_def
/-- info: 'LeanQbe.Claims.X64.CecHybrid.cecCheckBytesHybridSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.cecCheckBytesHybridSpec_def
/-- info: 'LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_legalSigAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_legalSigAll
/-- info: 'LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_bound_le
/-- info: 'LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_bound_eq
/-- info: 'LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_bounds_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_bounds_le
/-- info: 'LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_emit_eq
/-- info: 'LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_fnSpec
/-- info: 'LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_accept_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_accept_sound
/-- info: 'LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_cex_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybrid.cecHyb_x64_cex_sound
end LeanQbe.Claims.X64.CecHybrid
