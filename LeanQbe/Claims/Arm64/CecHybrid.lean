/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.CecHybCert

/-!
# Hybrid CEC v2 Certificate (`CEC + Kissat + Bitblast + ARiSCA + Wasm32`) on AAPCS64 Arm64

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic over directives) for
`HybLinked.cecHybCert` (`ALinked.baCert` + deduplicated `Kissat.Build.Arm64.Full.fullCert` +
`Core.cecCoreLC` + `Art.cecArtLC`, sole extern `wasmGuestExtern`, `0` `ModuleOk` hypotheses, no
LRAT, strictly `.checked` Wasm32 guest via `decodeNormalizeAndLowerWasm` + `LinkedCertScc`).

## Plain-English Claim
1. `cecHyb_arm64_legalSigAll`, `cecHyb_arm64_bound_le` (`≤ 34816` B), `cecHyb_arm64_bound_eq`
   (`31120` B), `cecHyb_arm64_bounds_le`, & `cecHyb_arm64_emit_eq`: Kernel legality, stack bounds,
   and `compileModule` directive equality tying computable `HybEmitData.{fns, hints}` directly
   to `HybLinked.cecHybCert`.
2. `cecHyb_arm64_fnSpec`, `cecHyb_arm64_accept_sound`, & `cecHyb_arm64_cex_sound`: For any
   `[hh : Host]` embedding both `HybLinked.cecHybCert.code` and a validated `.wasm` guest
   `LinkedCertScc` (`bound ≤ 30720` B) with `LabelsUnique`, `"cec_check_bytes_hybrid"` satisfies
   `cecCheckBytesHybridSpec`, frames callee-saved `X19..X29` / `SP` / hybrid descriptor + Wasm SFI
   memory, proves `MiterEquiv` on `X0 = 20#64`, and proves `MiterNonEquiv` on `X0 = 10#64`.

## Trusted Definitions (TCB)
* `Aig`, `CecMiter`, `MiterEquiv`, `MiterNonEquiv`, `CecProb`, `parseCecProb`, `bytesMem`,
  `WasmMemInv`, `cecWasmMem`, `cecHybDescMem`, `cecCheckBytesHybridSpec`, `HybLinked.cecHybCert`,
  `decodeNormalizeAndLowerWasm`, `HybEmitData.{fns, hints}`, `armTarget`, `Host`, `step1`.

## Explicit Non-Claims / Known Gaps
* **Assembly Kraken scope (`step1`, not `stepB`)** & **guest-parametric**: Machine-byte ELF/JIT
  assembly belongs in `Claims/Arm64/AsmV2.lean` / `ByteSem.lean`. Concrete Wasm32 guest
  instantiation must supply a validated `.wasm` module and its `LinkedCertScc` (`≤ 30720` B).
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) via `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.CecHybrid

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64 LeanQbe.T.Arm64.CecHybCert
open Kraken.AArch64
open Kraken (Labels)
open LeanQbe.T.Arm64.AriscaCertWasmFull
open LeanQbe.T.Examples.Bitblast.Build.Arm64
open LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Spec LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge LeanQbe.T.Examples.Cec.Build.Arm64

public section

section KeyDefinitions
/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem armTarget_Defined_def (h : Host) (l : Sym) :
    armTarget.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (armTarget.frame.label l) := Iff.rfl
/-- `armTarget.FnSpec h sym spec n nX`: AAPCS64 execution satisfies `spec` on `n`-byte frame `R`. -/
public theorem armTarget_FnSpec_def (h : Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    armTarget.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
        armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
        armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
        (armTarget.mach.mem s =⋆ Eq m ⋆
          armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra n ⋆ R) →
        Eventually (armTarget.mach.step h) (fun st =>
          (armTarget.mach.pc st = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64), Q rets m' ∧
            armTarget.RetsIn rets (armTarget.mach.data st) ∧
            armTarget.Restored s (armTarget.mach.data st) ∧
            (armTarget.mach.mem (armTarget.mach.data st) =⋆
              Eq m' ⋆ armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
            X sym' cs xs m' ∧ armTarget.Defined h sym' ∧
            armTarget.mach.pc st = armTarget.mach.labelAddr h sym' ∧
            armTarget.ArgsIn xs (armTarget.mach.data st) ∧
            armTarget.frameSpec.spEntry
              (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ∧
            ∃ (ra' : armTarget.mach.Addr) (n' : Nat) (F : Mem 64 → Prop), nX ≤ n' ∧
              n' + armTarget.frame.raBytes ≤ 2 ^ 64 ∧
              armTarget.frameSpec.raReg (armTarget.mach.data st) ra' ∧
              (armTarget.mach.mem (armTarget.mach.data st) =⋆ Eq m' ⋆
                armTarget.Entry (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp)
                  ra' n' ⋆ F ⋆ R)))
          (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) := Iff.rfl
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

/-- Signature legality for `HybLinked.cecHybMod` under `armLegalTarget`. -/
theorem cecHyb_arm64_legalSigAll : LegalSigAll armLegalTarget HybLinked.cecHybMod.fns :=
  LeanQbe.T.Arm64.CecHybCert.cecHyb_arm64_legalSigAll
/-- Stack bound (`≤ 34816` B) for `"cec_check_bytes_hybrid"` in `HybLinked.cecHybCert`. -/
theorem cecHyb_arm64_bound_le : HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" ≤ 34816 :=
  LeanQbe.T.Arm64.CecHybCert.cecHyb_arm64_bound_le
/-- Exact stack bound (`31120` B) for `"cec_check_bytes_hybrid"` in `HybLinked.cecHybCert`. -/
theorem cecHyb_arm64_bound_eq : HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" = 31120 :=
  LeanQbe.T.Arm64.CecHybCert.cecHyb_arm64_bound_eq
/-- Whole-module stack bound check (`≤ 34816` B across all hybrid host functions). -/
theorem cecHyb_arm64_bounds_le :
    HybLinked.cecHybCert.bounds.all (fun p => Nat.ble p.2 34816) = true :=
  LeanQbe.T.Arm64.CecHybCert.cecHyb_arm64_bounds_le
/-- Kernel `compileModule` equality tying `HybEmitData.{fns, hints}` to `HybLinked.cecHybCert`. -/
theorem cecHyb_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes ALinked.baExt [] 0
        HybEmitData.fns HybEmitData.hints =
      Except.ok (HybLinked.cecHybCert.code, HybLinked.cecHybCert.bounds) :=
  LeanQbe.T.Arm64.CecHybCert.cecHyb_arm64_emit_eq

/-- Arbitrary-`Host` `Defined` + `FnSpec` for `"cec_check_bytes_hybrid"` composing
`HybLinked.cecHybCert` with any validated `.wasm` guest `LinkedCertScc`. -/
theorem cecHyb_arm64_fnSpec [hh : Host] {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : WFunc}
    (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns) (guestCert :
      LinkedCertScc armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    armTarget.Defined hh "cec_check_bytes_hybrid" ∧
      armTarget.FnSpec hh "cec_check_bytes_hybrid" cecCheckBytesHybridSpec
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") 0 :=
  LeanQbe.T.Arm64.CecHybCert.cecHyb_arm64_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu

/-- Arbitrary-`Host` AAPCS64 Arm64 accept soundness (`X0 = 20#64 → MiterEquiv`) + framing. -/
theorem cecHyb_arm64_accept_sound [hh : Host] {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : WFunc}
    (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns) (guestCert :
      LinkedCertScc armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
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
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = vmCtx)
    (hx5 : (s.regs.getXReg .X5).toBitVec = hdPtr)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
      (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆ region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
            (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  LeanQbe.T.Arm64.CecHybCert.cecHyb_arm64_accept_sound hdec haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu probPtr probLen hintsPtr hintsLen vmCtx hdPtr d
    probBs hintsBs workBs memBase memCap m Rm R s ra hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5
    hra hsp hmemS

/-- Arbitrary-`Host` AAPCS64 Arm64 CEX soundness (`X0 = 10#64 → MiterNonEquiv`) + framing. -/
theorem cecHyb_arm64_cex_sound [hh : Host] {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : WFunc}
    (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns) (guestCert :
      LinkedCertScc armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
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
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = vmCtx)
    (hx5 : (s.regs.getXReg .X5).toBitVec = hdPtr)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
      (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆ region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
            (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  LeanQbe.T.Arm64.CecHybCert.cecHyb_arm64_cex_sound hdec haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu probPtr probLen hintsPtr hintsLen vmCtx hdPtr d
    probBs hintsBs workBs memBase memCap m Rm R s ra hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5
    hra hsp hmemS
end

/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.armTarget_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.armTarget_Defined_def
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.armTarget_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.armTarget_FnSpec_def
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.MiterEquiv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.MiterEquiv_def
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.MiterNonEquiv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.MiterNonEquiv_def
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.cecWasmMem_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.cecWasmMem_def
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.cecHybDescMem_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.cecHybDescMem_def
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.cecCheckBytesHybridSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.cecCheckBytesHybridSpec_def
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_legalSigAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_legalSigAll
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_bound_le
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_bound_eq
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_bounds_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_bounds_le
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_accept_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_accept_sound
/-- info: 'LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_cex_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybrid.cecHyb_arm64_cex_sound
end LeanQbe.Claims.Arm64.CecHybrid
