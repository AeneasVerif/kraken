/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.Separation
public import LeanQbe.T.Arm64.AriscaCertWasmFull
public import LeanQbe.T.Arm64.AriscaCertWasmGuest
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasm

/-!
# Verified Wasm-Sandboxed ARiSCA Checker & 310-Fn Guest on AAPCS64 (`Claims/Arm64/AriscaWasm.lean`)

## Plain-English Claim
1. **`47`-fn Wasm-guest-parametric host wrapper (`ariscaArm64WasmFullCert`, parametric):**
   `ariscaArm64WasmFull_bounds_len` (`47`), `_bytes_bound_le` (`≤ 32768 B`),
   `_linked_certScc_fnSpec`, `_bytes_eventually`: links any `.acyc` guest (`≤ 30720 B`).
2. **Closed `310`-fn C++ Wasm guest (`guestArm64CertScc`, landed):**
   `ariscaArm64WasmGuest_stack_bound` (`6656 B ≤ 30720 B`), `_linked_fnSpec`, `_bytes_eventually`
   discharge guest hypotheses on `guestWm`. `ariscaArm64WasmGuest_wasmBytes_decode`
   (`_wasmBytes_size`) kernel-proves (`≤ std3`) that `guestWmWasmBytes` (`225,273` B)
   decodes, normalizes, and lowers to `guestWm`; C++20→`.wasm` compilation (`clang`/`wasm-ld`
   via `build_wasm.py`) sits outside Lean.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.AriscaWasm

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Wasm
open Kraken.AArch64
open Kraken (Labels)
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Spec LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Arm64.AriscaCertWasmFull LeanQbe.T.Arm64.AriscaCertWasmGuest
open LeanQbe.T.Examples.Arisca.Build.GuestWm LeanQbe.T.Examples.Arisca.Build.GuestWmWasm

public section

section KeyDefinitions
/-- Target circuit property: `spec = 2#32` (`w`-bit miter) vs `0`/`1` (un/signed multiplier). -/
public theorem ariscaCircuitProp_def (spec : BitVec 32) (g : Aig) :
    ariscaCircuitProp spec g =
      if spec = 2#32 then
        g.outs.length % 2 = 0 ∧ 2 ≤ g.outs.length ∧ g.outs.length ≤ 256 ∧
          ∀ ρ : Nat → Bool,
            BitVec.ofNat (g.outs.length / 2) (outSlice g ρ 0 (g.outs.length / 2)) =
            BitVec.ofNat (g.outs.length / 2)
              (outSlice g ρ (g.outs.length / 2) (g.outs.length / 2))
      else
        (spec = 0#32 ∨ spec = 1#32) ∧
          ∀ ρ : Nat → Bool,
            BitVec.ofNat g.outs.length (outWord g ρ) =
            BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ 0) *
            BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ (g.I / 2)) :=
  rfl

/-- `WasmMemInv`: Wasm guest linear-memory SFI frame separated cleanly from host frame `R`. -/
public theorem WasmMemInv_def (hasMem : Bool) (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) :
    WasmMemInv hasMem vmCtx memBase memLen memCap R mem =
      if hasMem then
        memLen.toNat ≤ memCap.toNat ∧
          (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
            cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) mem
      else R mem :=
  rfl

/-- `ariscaFullSolveAndCheckBytesSpec`: preserves host descriptor/AIG/scratch + `WasmMemInv`. -/
public theorem ariscaFullSolveAndCheckBytesSpec_def
    (bytesDescPtr vmCtx fuel workPtr workLen : BitVec 64) (mem : Mem 64)
    (Q : Post [i64]) (X : XPost) :
    ariscaFullSolveAndCheckBytesSpec (bytesDescPtr, vmCtx, fuel, workPtr, workLen, ()) mem Q X ↔
      ∃ (aigPtr aigLen spec : BitVec 64) (aigBytes : List UInt8)
        (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
        aigLen.toNat = aigBytes.length ∧
        let Rhost :=
          arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
            region workPtr workLen.toNat ⋆ R
        WasmMemInv true vmCtx memBase memLen memCap Rhost mem ∧
          ∀ (ret : BitVec 64) (m' : Mem 64),
            (ret = 20#64 →
              spec.toNat ≤ 2 ∧
                ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
                  ariscaCircuitProp (spec.setWidth 32) g) →
            (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
              WasmMemInv true vmCtx memBase memLen' memCap Rhost m') →
            Q (ret, ()) m' :=
  Iff.rfl
end KeyDefinitions

/-- `47`-function host cert (`45` checker + `2` wrappers) and stack bound `≤ 32768`. -/
theorem ariscaArm64WasmFull_bounds_len : ariscaArm64WasmFullCert.bounds.length = 47 :=
  AriscaCertWasmFull.ariscaArm64WasmFull_bounds_len

/-- Entry stack bound (`≤ 32768`) for `"arisca_full_solve_and_check_bytes"`. -/
theorem ariscaArm64WasmFull_bytes_bound_le :
    ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes" ≤ 32768 :=
  AriscaCertWasmFull.ariscaArm64WasmFull_bytes_bound_le

/-- Parametric `LinkedCertScc` `FnSpec` composition linking any `.acyc` Wasm guest cert. -/
theorem ariscaArm64WasmFull_linked_certScc_fnSpec [hh : Host] {maxBG : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : (wm.types[wf.typeIdx]?).getD {} = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean topoMod
      [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    (armTarget.Defined hh "arisca_full_solve_and_check_aig" ∧
      armTarget.FnSpec hh "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (armTarget.Defined hh "arisca_full_solve_and_check_bytes" ∧
      armTarget.FnSpec hh "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  AriscaCertWasmFull.ariscaArm64WasmFull_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft
    hmemTopo guestCert hacyc hbound k_g k_h hc_g hc_h hu

/-- Closed Kraken `Eventually` theorem for `arisca_full_solve_and_check_bytes` over Wasm. -/
theorem ariscaArm64WasmFull_bytes_eventually [hh : Host] {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : (wm.types[wf.typeIdx]?).getD {} = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk armTarget armLegalTarget [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk armTarget armLegalTarget [] 0}
    (hcEntry : cEntry ∈ guestChunks) (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat) (hc_g : (sccChunksCode guestChunks).IsInfixAt Host.prog k_g)
    (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique)
    (bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
        region workPtr workLen.toNat ⋆ R) m)
    (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = bytesDescPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = vmCtx)
    (hx2 : (s.regs.getXReg .X2).toBitVec = fuel)
    (hx3 : (s.regs.getXReg .X3).toBitVec = workPtr)
    (hx4 : (s.regs.getXReg .X4).toBitVec = workLen)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec -
          BitVec.ofNat 64 (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
      (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        st.data.regs.getXReg r = s.regs.getXReg r) ∧
      st.data.regs.SP = s.regs.SP ∧
      ∃ m', ((st.data.regs.getXReg .X0).toBitVec = 20#64 → spec.toNat ≤ 2 ∧
        ∃ g, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp (spec.setWidth 32) g) ∧
      (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧ WasmMemInv true vmCtx memBase memLen' memCap
        (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
          region workPtr workLen.toNat ⋆ R) m') ∧
      (st.data.dmem =⋆ Eq m' ⋆
        region (s.regs.SP.toBitVec -
            BitVec.ofNat 64 (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
          (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext))
      ⟨s, Labels.label! "arisca_full_solve_and_check_bytes"⟩ :=
  AriscaCertWasmFull.ariscaArm64WasmFull_bytes_eventually hdec haux hwf hname hmem hft
    guestChunks hacyc hsub hchkExt hcalls hnd hcEntry hfEntry hbound k_g k_h hc_g hc_h hu
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R
    haigLen hmemPre s ra Rext hx0 hx1 hx2 hx3 hx4 hra hsp hmemS

/-- Closed `310`-fn Wasm guest entry stack bound (`6656 B ≤ 30,720 B`) for `guestArm64CertScc`. -/
theorem ariscaArm64WasmGuest_stack_bound :
    guestArm64CertScc.bound "arisca_wasm_solve_aig" = 6656 := guestArm64_entry_bound_val

/-- Closed arbitrary-`Host` Arm64 `FnSpec`: `guestArm64CertScc` with `ariscaArm64WasmFullCert`. -/
theorem ariscaArm64WasmGuest_linked_fnSpec [hh : Host] (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    (armTarget.Defined hh "arisca_full_solve_and_check_aig" ∧
      armTarget.FnSpec hh "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (armTarget.Defined hh "arisca_full_solve_and_check_bytes" ∧
      armTarget.FnSpec hh "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  AriscaCertWasmGuest.ariscaArm64WasmGuest_linked_fnSpec k_g k_h hc_g hc_h hu

/-- Closed arbitrary-`Host` AAPCS64 `Eventually` soundness for `arisca_certgen_cpp.wasm`. -/
theorem ariscaArm64WasmGuest_bytes_eventually [hh : Host] (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique)
    (bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
        region workPtr workLen.toNat ⋆ R) m)
    (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hx0 : (s.regs.X0).toBitVec = bytesDescPtr) (hx1 : (s.regs.X1).toBitVec = vmCtx)
    (hx2 : (s.regs.X2).toBitVec = fuel) (hx3 : (s.regs.X3).toBitVec = workPtr)
    (hx4 : (s.regs.X4).toBitVec = workLen) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec -
          BitVec.ofNat 64 (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
      (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        st.data.regs.getXReg r = s.regs.getXReg r) ∧
      st.data.regs.SP = s.regs.SP ∧
      ∃ m', ((st.data.regs.getXReg .X0).toBitVec = 20#64 → spec.toNat ≤ 2 ∧
        ∃ g, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp (spec.setWidth 32) g) ∧
      (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧ WasmMemInv true vmCtx memBase memLen' memCap
        (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
          region workPtr workLen.toNat ⋆ R) m') ∧
      (st.data.dmem =⋆ Eq m' ⋆
        region (s.regs.SP.toBitVec -
            BitVec.ofNat 64 (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
          (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext))
      ⟨s, Labels.label! "arisca_full_solve_and_check_bytes"⟩ :=
  AriscaCertWasmGuest.ariscaArm64WasmGuest_bytes_eventually k_g k_h hc_g hc_h hu bytesDescPtr vmCtx
    fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R haigLen hmemPre s ra
    Rext hx0 hx1 hx2 hx3 hx4 hra hsp hmemS

/-- Kernel-checked `.wasm` binary provenance (`≤ std3`): `guestWmWasmBytes` (`225,273` B)
decodes, normalizes, and lowers directly to `guestWm` (`guestArm64CertScc`). -/
theorem ariscaArm64WasmGuest_wasmBytes_decode :
    decodeNormalizeAndLowerWasm coreNormCfg guestWmWasmBytes =
      .ok (guestWm, lowerModule guestWm) :=
  guestWm_decodeNormalizeAndLowerWasm

/-- Exact canonical `.wasm` binary size (`225,273` bytes) for `guestWmWasmBytes`. -/
theorem ariscaArm64WasmGuest_wasmBytes_size :
    guestWmWasmBytes.size = 225273 :=
  guestWmWasmBytes_size
end

/-- info: 'LeanQbe.Claims.Arm64.AriscaWasm.ariscaCircuitProp_def' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AriscaWasm.ariscaCircuitProp_def
/-- info: 'LeanQbe.Claims.Arm64.AriscaWasm.WasmMemInv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AriscaWasm.WasmMemInv_def
/-- info: 'LeanQbe.Claims.Arm64.AriscaWasm.ariscaFullSolveAndCheckBytesSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AriscaWasm.ariscaFullSolveAndCheckBytesSpec_def
/-- info: 'LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmFull_bounds_len' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmFull_bounds_len
/-- info: 'LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmFull_bytes_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmFull_bytes_bound_le
/-- info: 'LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmFull_linked_certScc_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmFull_linked_certScc_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmFull_bytes_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmFull_bytes_eventually
/-- info: 'LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmGuest_stack_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmGuest_stack_bound
/-- info: 'LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmGuest_linked_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmGuest_linked_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmGuest_bytes_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmGuest_bytes_eventually
/-- info: 'LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmGuest_wasmBytes_decode'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmGuest_wasmBytes_decode
/-- info: 'LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmGuest_wasmBytes_size'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AriscaWasm.ariscaArm64WasmGuest_wasmBytes_size
end LeanQbe.Claims.Arm64.AriscaWasm
