module

public import Kraken.Separation
public import LeanQbe.T.Amd64.Arisca
public import LeanQbe.T.Amd64.AriscaCertWasmFull

/-!
# Verified C0 ARiSCA Checker & Wasm-Guest Host Wrapper on x86-64 (`LeanQbe/Claims/X64/Arisca.lean`)

## Plain-English Claim
1. **Standalone `45`-fn pure-C0 checker (`ariscaX64Cert`, entry `arisca_check_bytes`):**
   `ariscaX64_entry_bound` (`704 B`), `module_fnspec` (`45` fns on any `[hh : Host]`),
   `check_bytes_x64_correct` / `_sound` (`%rax = 20#64 → ∃ g, parseAig ... = some g ∧
   ariscaCircuitProp ... g`), and `x64_nonvacuous`.
2. **`47`-fn Wasm-guest-parametric host wrapper (`ariscaX64WasmFullCert`):**
   `ariscaX64WasmFull_bounds_len` (`47`), `_bytes_bound_le` (`≤ 32768 B`), `_linked_certScc_fnSpec`,
   and `_bytes_eventually`: links with ANY `.acyc` Wasm guest (`≤ 30720 B`) on `[hh : Host]`.

## Trusted Definitions (TCB)
* `parseAig`, `ariscaCircuitProp`, `wordAt`, `ariscaEnv`, `decodeNormalizeAndLowerWasm`,
  `WasmMemInv`, `x64Target`, `Host`, `step1`, `Eventually`.

## Explicit Non-Claims / Known Gaps (at `7b775244`)
* **`x64_nonvacuous` is conditional**: `%rax = 20#64 → ...` on `[0,0,0,0]`, NOT unconditional.
* **Host-only Wasm theorem**: guest `arisca_certgen_cpp` is only compile-guarded; tactic
  `arisca_wasm_decide` runs `python3` + `cc` and emits `_leanqbe.arisca_wasm.ax_N` (`H3`). `std3`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.Arisca

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proofs.Full LeanQbe.T.Examples.Arisca.Proofs.CertBridge
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Spec.Driver LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Amd64.AriscaCert LeanQbe.T.Amd64.Arisca LeanQbe.T.Amd64.AriscaCertWasmFull

public section

section KeyDefinitions

/-- ARiSCA v1.5 mathematical circuit property (`ariscaCircuitProp`): `spec = 2#32` asserts
`w`-bit miter equivalence (`1 ≤ w ≤ 128`); `spec = 0/1` checks `outWord = a * b mod 2^O`. -/
public theorem ariscaCircuitProp_def (spec : BitVec 32) (g : Aig) :
    ariscaCircuitProp spec g ↔
      if spec = 2#32 then
        g.outs.length % 2 = 0 ∧ 2 ≤ g.outs.length ∧ g.outs.length ≤ 256 ∧
          ∀ ρ : Nat → Bool,
            BitVec.ofNat (g.outs.length / 2) (outSlice g ρ 0 (g.outs.length / 2)) =
              BitVec.ofNat (g.outs.length / 2)
                (outSlice g ρ (g.outs.length / 2) (g.outs.length / 2))
      else
        (spec = 0#32 ∨ spec = 1#32) ∧ ∀ ρ : Nat → Bool,
          BitVec.ofNat g.outs.length (outWord g ρ) =
            BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ 0) *
              BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ (g.I / 2)) :=
  Iff.rfl

/-- Host-guest Wasm memory isolation (`WasmMemInv`): when `hasMem = true`, `memLen ≤ memCap` and
`vmCtx` holds `[memBase, memLen, memCap]` separated (`⋆`) from `region memBase memCap` and `R`. -/
public theorem WasmMemInv_def (hasMem : Bool) (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) :
    WasmMemInv hasMem vmCtx memBase memLen memCap R mem ↔
      if hasMem then memLen.toNat ≤ memCap.toNat ∧
        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) mem
      else R mem := Iff.rfl

/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl

/-- `x64Target.FnSpec h sym spec n nX`: machine execution satisfies `spec` on valid SysV
entry states with `n`-byte stack + frame `R`, returning via `Q` or exiting cleanly via `X`. -/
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

/-- Wasm-guest-linked wrapper contract (`ariscaFullSolveAndCheckBytesSpec`): preserves `WasmMemInv`
over host descriptor/AIG/work buffers (`memLen ≤ memLen'`) and `ret = 20#64` certifies `Aig`. -/
public theorem ariscaFullSolveAndCheckBytesSpec_def :
    ariscaFullSolveAndCheckBytesSpec =
      fun ⟨bytesDescPtr, vmCtx, _fuel, workPtr, workLen, ⟨⟩⟩ m Q _ =>
      ∃ (aigPtr aigLen spec : BitVec 64) (aigBytes : List UInt8)
        (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
        aigLen.toNat = aigBytes.length ∧
        let Rhost := arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
          bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R
        WasmMemInv true vmCtx memBase memLen memCap Rhost m ∧
        (∀ (ret : BitVec 64) (m' : Mem 64),
          (ret = 20#64 → spec.toNat ≤ 2 ∧ ∃ g : Aig,
            parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp (spec.setWidth 32) g) →
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap Rhost m') → Q (ret, ⟨⟩) m') := rfl

/-- Standalone C0 checker contract (`ariscaCheckBytesSpec`): preserves buffers, `ret = 20#64`
certifies `parseAig` + `ariscaCircuitProp (wordAt artBytes 2)`. -/
public theorem ariscaCheckBytesSpec_def :
    ariscaCheckBytesSpec = fun ⟨aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩⟩ m Q _ =>
      ∃ (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
        aigLen.toNat = aigBytes.length ∧ artLen.toNat = artBytes.length ∧
        (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ region workPtr workLen.toNat ⋆ R) m ∧
        (∀ (ret : BitVec 64) (m' : Mem 64),
          (ret = 20#64 → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
            ariscaCircuitProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
          (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ region workPtr workLen.toNat ⋆ R) m' →
          Q (ret, ⟨⟩) m') := rfl

end KeyDefinitions

/-- Exact compiled SysV x86-64 stack bound (`704` B) for `"arisca_check_bytes"`. -/
theorem ariscaX64_entry_bound : ariscaX64Cert.bound "arisca_check_bytes" = 704 :=
  LeanQbe.T.Amd64.AriscaCert.ariscaX64_entry_bound
/-- Arbitrary-`Host` `FnSpec` for all `45` functions of `ariscaModule` (`nX = 0`). -/
theorem module_fnspec [hh : Host] (k₀ : Nat) (hc : ariscaX64Cert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ ariscaModule.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (ariscaEnv f.name f.as f.rs) (ariscaX64Cert.bound f.name) 0 :=
  LeanQbe.T.Amd64.Arisca.module_fnspec k₀ hc hu hf
/-- Arbitrary-`Host` x86-64 soundness + framing for `"arisca_check_bytes"` (`704 B`). -/
theorem check_bytes_x64_correct [hh : Host] (k₀ : Nat)
    (hc : ariscaX64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (aig_ptr aig_len art_ptr art_len work_ptr work_len : BitVec 64) (aigBytes artBytes : List UInt8)
    (haig : aig_len.toNat = aigBytes.length) (hart : art_len.toNat = artBytes.length)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = aig_ptr) (hrsi : s.regs.get64 .rsi = aig_len)
    (hrdx : s.regs.get64 .rdx = art_ptr) (hrcx : s.regs.get64 .rcx = art_len)
    (hr8 : s.regs.get64 .r8 = work_ptr) (hr9 : s.regs.get64 .r9 = work_len)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (ariscaX64Cert.bound "arisca_check_bytes"))
          (ariscaX64Cert.bound "arisca_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
        (st.data.regs.get64 .rax = 20#64 → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
          ariscaCircuitProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧ (st.data.dmem =⋆
          (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (ariscaX64Cert.bound "arisca_check_bytes"))
            (ariscaX64Cert.bound "arisca_check_bytes" + 8) ⋆ R))
      ⟨s, Labels.label "arisca_check_bytes"⟩ :=
  LeanQbe.T.Amd64.Arisca.check_bytes_x64_correct k₀ hc hu aig_ptr aig_len art_ptr art_len work_ptr
    work_len aigBytes artBytes haig hart s ra R hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem
/-- Answer-only arbitrary-`Host` x86-64 soundness corollary of `check_bytes_x64_correct`. -/
theorem check_bytes_x64_sound [hh : Host] (k₀ : Nat)
    (hc : ariscaX64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (aig_ptr aig_len art_ptr art_len work_ptr work_len : BitVec 64) (aigBytes artBytes : List UInt8)
    (haig : aig_len.toNat = aigBytes.length) (hart : art_len.toNat = artBytes.length)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = aig_ptr) (hrsi : s.regs.get64 .rsi = aig_len)
    (hrdx : s.regs.get64 .rdx = art_ptr) (hrcx : s.regs.get64 .rcx = art_len)
    (hr8 : s.regs.get64 .r8 = work_ptr) (hr9 : s.regs.get64 .r9 = work_len)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (ariscaX64Cert.bound "arisca_check_bytes"))
          (ariscaX64Cert.bound "arisca_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (st.data.regs.get64 .rax = 20#64 →
        ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
          ariscaCircuitProp (BitVec.ofNat 32 (wordAt artBytes 2)) g))
      ⟨s, Labels.label "arisca_check_bytes"⟩ :=
  LeanQbe.T.Amd64.Arisca.check_bytes_x64_sound k₀ hc hu aig_ptr aig_len art_ptr art_len work_ptr
    work_len aigBytes artBytes haig hart s ra R hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem
/-- Closed `ariscaX64Cert.host` trace witness (conditional `rax = 20#64 → ...`). -/
theorem x64_nonvacuous :
    letI : Host := ariscaX64Cert.host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧
        (st.data.regs.get64 .rax = 20#64 → ∃ g : Aig, parseAig (toNatBytes nvAigBytes) = some g ∧
          ariscaCircuitProp (BitVec.ofNat 32 (wordAt nvArtBytes 2)) g) ∧
        (st.data.dmem =⋆ (bytes ariscaNvAigPtr nvAigBytes ⋆ bytes ariscaNvArtPtr nvArtBytes ⋆
            region ariscaNvWorkPtr ariscaNvWorkCap.toNat) ⋆
          region (0x0ff8#64 - BitVec.ofNat 64 (ariscaX64Cert.bound "arisca_check_bytes"))
            (ariscaX64Cert.bound "arisca_check_bytes" + 8) ⋆ emp))
      ⟨ariscaNvState0, Labels.label "arisca_check_bytes"⟩ := LeanQbe.T.Amd64.Arisca.x64_nonvacuous
/-- All `47` host functions (`45` C0 checker + `2` wrappers) carry verified stack bounds. -/
theorem ariscaX64WasmFull_bounds_len : ariscaX64WasmFullCert.bounds.length = 47 :=
  LeanQbe.T.Amd64.AriscaCertWasmFull.ariscaX64WasmFull_bounds_len
/-- Entry stack bound (`≤ 32768` B) for `"arisca_full_solve_and_check_bytes"`. -/
theorem ariscaX64WasmFull_bytes_bound_le :
    ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes" ≤ 32768 :=
  LeanQbe.T.Amd64.AriscaCertWasmFull.ariscaX64WasmFull_bytes_bound_le
/-- Guest-linked host wrapper `FnSpec` for any `.acyc` `LinkedCertScc` Wasm guest (`≤ 30720 B`). -/
theorem ariscaX64WasmFull_linked_certScc_fnSpec [hh : Host]
    {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns) (guestCert : LinkedCertScc x64Target x64Layout
      x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) :
    (x64Target.Defined hh "arisca_full_solve_and_check_aig" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (x64Target.Defined hh "arisca_full_solve_and_check_bytes" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  LeanQbe.T.Amd64.AriscaCertWasmFull.ariscaX64WasmFull_linked_certScc_fnSpec hdec hsub hwf hname
    hmem hft hmemTopo guestCert hacyc hbound k_g k_h hc_g hc_h hu

/-- Host-only guest-parametric `Eventually` soundness for `"arisca_full_solve_and_check_bytes"`. -/
theorem ariscaX64WasmFull_bytes_eventually [hh : Host]
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk x64Target x64LegalTarget [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk x64Target x64LegalTarget [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat) (hc_g : (sccChunksCode guestChunks).IsInfixAt Host.prog k_g)
    (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique)
    (bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap (arBytesDescMem bytesDescPtr aigPtr
        aigLen spec ⋆ bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m)
    (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = bytesDescPtr) (hrsi : s.regs.get64 .rsi = vmCtx)
    (hrdx : s.regs.get64 .rdx = fuel) (hrcx : s.regs.get64 .rcx = workPtr)
    (hr8 : s.regs.get64 .r8 = workLen) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆ (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ Rext) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ m', (st.data.regs.get64 .rax = 20#64 → spec.toNat ≤ 2 ∧ ∃ g,
            parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp (spec.setWidth 32) g) ∧
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧ WasmMemInv true vmCtx memBase memLen' memCap
              (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
                region workPtr workLen.toNat ⋆ R) m') ∧
          (st.data.dmem =⋆ Eq m' ⋆ region (s.regs.get64 .rsp - BitVec.ofNat 64
              (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
            (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes" + 8) ⋆ Rext))
      ⟨s, Labels.label "arisca_full_solve_and_check_bytes"⟩ :=
  LeanQbe.T.Amd64.AriscaCertWasmFull.ariscaX64WasmFull_bytes_eventually hdec hwf hname hmem hft
    guestChunks hacyc hsub hchkExt hcalls hnd hcEntry hfEntry hbound k_g k_h hc_g hc_h hu
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R
    haigLen hmemPre s ra Rext hrdi hrsi hrdx hrcx hr8 hsp hmemS

end

#print axioms LeanQbe.Claims.X64.Arisca.ariscaCircuitProp_def
#print axioms LeanQbe.Claims.X64.Arisca.WasmMemInv_def
#print axioms LeanQbe.Claims.X64.Arisca.x64Target_Defined_def
#print axioms LeanQbe.Claims.X64.Arisca.x64Target_FnSpec_def
#print axioms LeanQbe.Claims.X64.Arisca.ariscaFullSolveAndCheckBytesSpec_def
#print axioms LeanQbe.Claims.X64.Arisca.ariscaCheckBytesSpec_def
#print axioms LeanQbe.Claims.X64.Arisca.ariscaX64_entry_bound
#print axioms LeanQbe.Claims.X64.Arisca.module_fnspec
#print axioms LeanQbe.Claims.X64.Arisca.check_bytes_x64_correct
#print axioms LeanQbe.Claims.X64.Arisca.check_bytes_x64_sound
#print axioms LeanQbe.Claims.X64.Arisca.x64_nonvacuous
#print axioms LeanQbe.Claims.X64.Arisca.ariscaX64WasmFull_bounds_len
#print axioms LeanQbe.Claims.X64.Arisca.ariscaX64WasmFull_bytes_bound_le
#print axioms LeanQbe.Claims.X64.Arisca.ariscaX64WasmFull_linked_certScc_fnSpec
#print axioms LeanQbe.Claims.X64.Arisca.ariscaX64WasmFull_bytes_eventually

end LeanQbe.Claims.X64.Arisca
