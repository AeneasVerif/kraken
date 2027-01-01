/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.Separation
public import LeanQbe.T.Amd64.AriscaCertWasmFull
public import LeanQbe.T.Amd64.AriscaCertWasmGuest
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasm

/-!
# Verified Wasm-Sandboxed ARiSCA Checker & 310-Fn Guest on x86-64 (`Claims/X64/AriscaWasm.lean`)

## Plain-English Claim
1. **`47`-fn Wasm-guest-parametric host wrapper (`ariscaX64WasmFullCert`, parametric):**
   `ariscaX64WasmFull_bounds_len` (`47`), `_bytes_bound_le` (`≤ 32768 B`),
   `_linked_certScc_fnSpec`, and `_bytes_eventually`: links with ANY `.acyc` Wasm guest
   (`≤ 30720 B`) on `[hh : Host]`.
2. **Closed `310`-fn C++ Wasm guest (`guestX64CertScc`, landed):**
   `ariscaX64WasmGuest_stack_bound` (`6272 B ≤ 30720 B`), `ariscaX64WasmGuest_linked_fnSpec`, and
   `ariscaX64WasmGuest_bytes_eventually` discharge guest hypotheses on `guestWm`.
   `ariscaX64WasmGuest_wasmBytes_decode` (`_wasmBytes_size`) kernel-proves (`≤ std3`) that
   `guestWmWasmBytes` (`225,273` B) decodes, normalizes, and lowers to `guestWm`;
   C++20→`.wasm` compilation (`clang`/`wasm-ld` via `build_wasm.py`) sits outside Lean.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.AriscaWasm

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Wasm
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Spec LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Amd64.AriscaCertWasmFull LeanQbe.T.Amd64.AriscaCertWasmGuest
open LeanQbe.T.Examples.Arisca.Build.GuestWm LeanQbe.T.Examples.Arisca.Build.GuestWmWasm

public section

section KeyDefinitions
/-- ARiSCA v1.5 circuit property (`spec = 2#32` miter; `spec = 0/1` un/signed multiplier). -/
public theorem ariscaCircuitProp_def (spec : BitVec 32) (g : Aig) :
    ariscaCircuitProp spec g ↔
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
  Iff.rfl

/-- Host-guest Wasm memory isolation (`WasmMemInv`): `[memBase, memLen, memCap]` + memory. -/
public theorem WasmMemInv_def (hasMem : Bool) (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) :
    WasmMemInv hasMem vmCtx memBase memLen memCap R mem ↔
      if hasMem then
        memLen.toNat ≤ memCap.toNat ∧
          (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
            cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) mem
      else R mem :=
  Iff.rfl

/-- Wasm-guest-linked wrapper contract (`ariscaFullSolveAndCheckBytesSpec`). -/
public theorem ariscaFullSolveAndCheckBytesSpec_def :
    ariscaFullSolveAndCheckBytesSpec =
      fun ⟨bytesDescPtr, vmCtx, _fuel, workPtr, workLen, ⟨⟩⟩ m Q _ =>
        ∃ (aigPtr aigLen spec : BitVec 64) (aigBytes : List UInt8)
          (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
          aigLen.toNat = aigBytes.length ∧
          let Rhost :=
            arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
              region workPtr workLen.toNat ⋆ R
          WasmMemInv true vmCtx memBase memLen memCap Rhost m ∧
            ∀ (ret : BitVec 64) (m' : Mem 64),
              (ret = 20#64 →
                spec.toNat ≤ 2 ∧
                  ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
                    ariscaCircuitProp (spec.setWidth 32) g) →
              (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
                WasmMemInv true vmCtx memBase memLen' memCap Rhost m') →
              Q (ret, ⟨⟩) m' :=
  rfl
end KeyDefinitions

/-- All `47` host functions (`45` C0 checker + `2` wrappers) carry verified stack bounds. -/
theorem ariscaX64WasmFull_bounds_len : ariscaX64WasmFullCert.bounds.length = 47 :=
  LeanQbe.T.Amd64.AriscaCertWasmFull.ariscaX64WasmFull_bounds_len

/-- Entry stack bound (`≤ 32768` B) for `"arisca_full_solve_and_check_bytes"`. -/
theorem ariscaX64WasmFull_bytes_bound_le :
    ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes" ≤ 32768 :=
  LeanQbe.T.Amd64.AriscaCertWasmFull.ariscaX64WasmFull_bytes_bound_le

/-- Guest-linked host wrapper `FnSpec` for any `.acyc` `LinkedCertScc` Wasm guest (`≤ 30720 B`). -/
theorem ariscaX64WasmFull_linked_certScc_fnSpec [hh : Host] {maxBG : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : (wm.types[wf.typeIdx]?).getD {} = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean topoMod
      [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    (x64Target.Defined hh "arisca_full_solve_and_check_aig" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (x64Target.Defined hh "arisca_full_solve_and_check_bytes" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  LeanQbe.T.Amd64.AriscaCertWasmFull.ariscaX64WasmFull_linked_certScc_fnSpec hdec haux hsub hwf
    hname hmem hft hmemTopo guestCert hacyc hbound k_g k_h hc_g hc_h hu

/-- Host-only guest-parametric `Eventually` soundness for `"arisca_full_solve_and_check_bytes"`.
-/
theorem ariscaX64WasmFull_bytes_eventually [hh : Host] {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : (wm.types[wf.typeIdx]?).getD {} = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk x64Target x64LegalTarget [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk x64Target x64LegalTarget [] 0}
    (hcEntry : cEntry ∈ guestChunks) (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat) (hc_g : (sccChunksCode guestChunks).IsInfixAt Host.prog k_g)
    (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique)
    (bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
        region workPtr workLen.toNat ⋆ R) m)
    (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = bytesDescPtr) (hrsi : s.regs.get64 .rsi = vmCtx)
    (hrdx : s.regs.get64 .rdx = fuel) (hrcx : s.regs.get64 .rcx = workPtr)
    (hr8 : s.regs.get64 .r8 = workLen) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ Rext) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
      st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
      ∃ m', (st.data.regs.get64 .rax = 20#64 → spec.toNat ≤ 2 ∧
        ∃ g, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp (spec.setWidth 32) g) ∧
      (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧ WasmMemInv true vmCtx memBase memLen' memCap
        (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
          region workPtr workLen.toNat ⋆ R) m') ∧
      (st.data.dmem =⋆ Eq m' ⋆
        region (s.regs.get64 .rsp -
            BitVec.ofNat 64 (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
          (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes" + 8) ⋆ Rext))
      ⟨s, Labels.label! "arisca_full_solve_and_check_bytes"⟩ :=
  LeanQbe.T.Amd64.AriscaCertWasmFull.ariscaX64WasmFull_bytes_eventually hdec haux hwf hname hmem
    hft guestChunks hacyc hsub hchkExt hcalls hnd hcEntry hfEntry hbound k_g k_h hc_g hc_h hu
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R
    haigLen hmemPre s ra Rext hrdi hrsi hrdx hrcx hr8 hsp hmemS

/-- Closed `310`-fn Wasm guest entry stack bound (`6272 B ≤ 30,720 B`) for `guestX64CertScc`. -/
theorem ariscaX64WasmGuest_stack_bound :
    guestX64CertScc.bound "arisca_wasm_solve_aig" = 6272 := guestX64_entry_bound_val

/-- Closed arbitrary-`Host` x86-64 `FnSpec`: `guestX64CertScc` with `ariscaX64WasmFullCert`. -/
theorem ariscaX64WasmGuest_linked_fnSpec [hh : Host] (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    (x64Target.Defined hh "arisca_full_solve_and_check_aig" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (x64Target.Defined hh "arisca_full_solve_and_check_bytes" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  LeanQbe.T.Amd64.AriscaCertWasmGuest.ariscaX64WasmGuest_linked_fnSpec k_g k_h hc_g hc_h hu

/-- Closed arbitrary-`Host` x86-64 `Eventually` soundness for `guestWm` (`guestX64CertScc`). -/
theorem ariscaX64WasmGuest_bytes_eventually [hh : Host] (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique)
    (bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
        region workPtr workLen.toNat ⋆ R) m)
    (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = bytesDescPtr) (hrsi : s.regs.get64 .rsi = vmCtx)
    (hrdx : s.regs.get64 .rdx = fuel) (hrcx : s.regs.get64 .rcx = workPtr)
    (hr8 : s.regs.get64 .r8 = workLen) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ Rext) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
      st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
      ∃ m', (st.data.regs.get64 .rax = 20#64 → spec.toNat ≤ 2 ∧
        ∃ g, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp (spec.setWidth 32) g) ∧
      (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧ WasmMemInv true vmCtx memBase memLen' memCap
        (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
          region workPtr workLen.toNat ⋆ R) m') ∧
      (st.data.dmem =⋆ Eq m' ⋆
        region (s.regs.get64 .rsp -
            BitVec.ofNat 64 (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
          (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes" + 8) ⋆ Rext))
      ⟨s, Labels.label! "arisca_full_solve_and_check_bytes"⟩ :=
  LeanQbe.T.Amd64.AriscaCertWasmGuest.ariscaX64WasmGuest_bytes_eventually k_g k_h hc_g hc_h hu
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R
    haigLen hmemPre s ra Rext hrdi hrsi hrdx hrcx hr8 hsp hmemS

/-- Kernel-checked `.wasm` binary provenance (`≤ std3`): `guestWmWasmBytes` (`225,273` B)
decodes, normalizes, and lowers directly to `guestWm` (`guestX64CertScc`). -/
theorem ariscaX64WasmGuest_wasmBytes_decode :
    decodeNormalizeAndLowerWasm coreNormCfg guestWmWasmBytes =
      .ok (guestWm, lowerModule guestWm) :=
  guestWm_decodeNormalizeAndLowerWasm

/-- Exact canonical `.wasm` binary size (`225,273` bytes) for `guestWmWasmBytes`. -/
theorem ariscaX64WasmGuest_wasmBytes_size :
    guestWmWasmBytes.size = 225273 :=
  guestWmWasmBytes_size
end

/-- info: 'LeanQbe.Claims.X64.AriscaWasm.ariscaCircuitProp_def' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AriscaWasm.ariscaCircuitProp_def
/-- info: 'LeanQbe.Claims.X64.AriscaWasm.WasmMemInv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AriscaWasm.WasmMemInv_def
/-- info: 'LeanQbe.Claims.X64.AriscaWasm.ariscaFullSolveAndCheckBytesSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AriscaWasm.ariscaFullSolveAndCheckBytesSpec_def
/-- info: 'LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmFull_bounds_len' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmFull_bounds_len
/-- info: 'LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmFull_bytes_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmFull_bytes_bound_le
/-- info: 'LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmFull_linked_certScc_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmFull_linked_certScc_fnSpec
/-- info: 'LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmFull_bytes_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmFull_bytes_eventually
/-- info: 'LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmGuest_stack_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmGuest_stack_bound
/-- info: 'LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmGuest_linked_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmGuest_linked_fnSpec
/-- info: 'LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmGuest_bytes_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmGuest_bytes_eventually
/-- info: 'LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmGuest_wasmBytes_decode'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmGuest_wasmBytes_decode
/-- info: 'LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmGuest_wasmBytes_size'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AriscaWasm.ariscaX64WasmGuest_wasmBytes_size
end LeanQbe.Claims.X64.AriscaWasm
