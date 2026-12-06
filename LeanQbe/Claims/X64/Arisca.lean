module

public import Kraken.Separation
public import LeanQbe.T.Amd64.Arisca
public import LeanQbe.T.Amd64.AriscaCertWasmFull
public import LeanQbe.T.Amd64.AriscaCertWasmGuest
public import LeanQbe.T.Examples.Arisca.Proofs.FullWf
public import LeanQbe.T.Examples.Arisca.Proofs.FullNv
import LeanQbe.T.Logic.Bytes

/-!
# Verified C0 ARiSCA Checker & Wasm Host Wrapper on x86-64 (`LeanQbe/Claims/X64/Arisca.lean`)

## Plain-English Claim
1. **Standalone `45`-fn pure-C0 checker (`ariscaX64Cert`, `arisca_check_bytes`, Assembly
   directive-level, layout-polymorphic over any `[hh : Host]`):**
   `ariscaX64_entry_bound` (`704 B`), `module_fnspec` (`45` fns), `check_bytes_x64_correct` /
   `_sound` (`%rax = 20#64 → ∃ g, parseAig ... = some g ∧ ariscaCircuitProp ... g`),
   certificate-opaque multiplier corollaries `check_bytes_x64_unsigned_mul` (`spec = 0`) and
   `check_bytes_x64_signed_mul` (`spec = 1`, fixing `wordAt artBytes 2`) with `AigRep.outs_wf` and
   non-vacuous dimensions (`g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ≤ 128`), unconditional
   rejecting witness `x64_nonvacuous` (`%rax = 0#64` on `[0,0,0,0]`), and unconditional accepting
   witness `x64_accept_mul2_nonvacuous` (`%rax = 20#64` on a valid `2×2` unsigned multiplier).
2. **`47`-fn Wasm-guest-parametric host wrapper (`ariscaX64WasmFullCert`, parametric):**
   `ariscaX64WasmFull_bounds_len` (`47`), `_bytes_bound_le` (`≤ 32768 B`), `_linked_certScc_fnSpec`,
   and `_bytes_eventually`: links with ANY `.acyc` Wasm guest (`≤ 30720 B`) on `[hh : Host]`.
3. **Closed `310`-fn C++ Wasm guest (`guestX64CertScc`, landed):**
   `ariscaX64WasmGuest_stack_bound` (`6352 B ≤ 30720 B`), `ariscaX64WasmGuest_linked_fnSpec`, and
   `ariscaX64WasmGuest_bytes_eventually` discharge guest hypotheses on `guestWm` (`build_wasm.py`
   constant; correspondence to the `.wasm` binary comes from the generator, not kernel-proved).

## Trusted Definitions (TCB)
* `parseAig`, `ariscaCircuitProp`, `wordAt`, `ariscaEnv`, `decodeNormalizeAndLowerWasm`,
  `WasmMemInv`, `x64Target`, `Host`, `step1`, `Eventually`.

## Explicit Non-Claims / Known Gaps
* **Assembly directive level**: `step1` models Kraken x86-64 assembly directives over a layout-
  polymorphic `Host`, not raw ELF `.text` bytes.
* **Guest-parametric host wrapper vs closed guest**: `ariscaX64WasmFull_*` are parametric over
  guest hypotheses, whereas `ariscaX64WasmGuest_*` discharge them for `guestWm`/`guestX64CertScc`
  (emitted by `build_wasm.py`; `.wasm` provenance is not kernel-proved). Tactic
  `arisca_wasm_decide` runs external `python3` + `cc` and emits a fresh tactic axiom.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.Arisca

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proofs.Full LeanQbe.T.Examples.Arisca.Proofs.CertBridge
open LeanQbe.T.Examples.Arisca.Proofs.FullWf LeanQbe.T.Examples.Arisca.Proofs.FullNvMem
open LeanQbe.T.Examples.Arisca.Proofs.FullNv LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Spec.Driver LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Amd64.AriscaCert LeanQbe.T.Amd64.Arisca
open LeanQbe.T.Amd64.AriscaCertWasmFull LeanQbe.T.Amd64.AriscaCertWasmGuest

public section
section KeyDefinitions
/-- ARiSCA v1.5 circuit property (`spec = 2#32` miter; `spec = 0/1` un/signed multiplier). -/
public theorem ariscaCircuitProp_def (spec : BitVec 32) (g : Aig) : ariscaCircuitProp spec g ↔ if
    spec = 2#32 then g.outs.length % 2 = 0 ∧ 2 ≤ g.outs.length ∧ g.outs.length ≤ 256 ∧ ∀ ρ : Nat
    → Bool, BitVec.ofNat (g.outs.length / 2) (outSlice g ρ 0 (g.outs.length / 2)) = BitVec.ofNat
    (g.outs.length / 2) (outSlice g ρ (g.outs.length / 2) (g.outs.length / 2)) else (spec = 0#32
    ∨ spec = 1#32) ∧ ∀ ρ : Nat → Bool, BitVec.ofNat g.outs.length (outWord g ρ) = BitVec.ofInt
    g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ 0) * BitVec.ofInt g.outs.length
    (inWord (decide (spec = 1#32)) (g.I / 2) ρ (g.I / 2)) := Iff.rfl
/-- Host-guest Wasm memory isolation (`WasmMemInv`): `[memBase, memLen, memCap]` + memory. -/
public theorem WasmMemInv_def (hasMem : Bool) (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) : WasmMemInv hasMem vmCtx memBase memLen memCap R mem ↔
      if hasMem then memLen.toNat ≤ memCap.toNat ∧ (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64)
        memLen ⋆ cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) mem else R mem :=
  Iff.rfl
/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl
/-- `x64Target.FnSpec h sym spec n nX`: Kraken x86-64 execution satisfies `spec` on SysV entry. -/
public theorem x64Target_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) : x64Target.FnSpec h sym spec n nX ↔ ∀ (args : Tup Val as)
      (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X → ∀ (s : MachineData) (ra : Int64)
      (R : Mem 64 → Prop), x64Target.ArgsIn args s → x64Target.frameSpec.raReg s ra →
      x64Target.frameSpec.spEntry (s.regs.get64 .rsp) → (s.dmem =⋆ Eq m ⋆ x64Target.Entry
      (s.regs.get64 .rsp) ra n ⋆ R) → Eventually (step1 h.exe) (fun st => (st.pc = ra ∧ ∃ (rets :
      Tup Val bs) (m' : Mem 64), Q rets m' ∧ x64Target.RetsIn rets st.data ∧ x64Target.Restored s
      st.data ∧ (st.data.dmem =⋆ Eq m' ⋆ x64Target.Exit (s.regs.get64 .rsp) n ⋆ R)) ∨ (∃ (sym' :
      Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64), X sym' cs xs m' ∧ x64Target.Defined h
      sym' ∧ st.pc = x64Target.mach.labelAddr h sym' ∧ x64Target.ArgsIn xs st.data ∧
      x64Target.frameSpec.spEntry (st.data.regs.get64 .rsp) ∧ ∃ (ra' : Int64) (n' : Nat) (F : Mem
      64 → Prop), nX ≤ n' ∧ n' + 8 ≤ 2 ^ 64 ∧ x64Target.frameSpec.raReg st.data ra' ∧
      (st.data.dmem =⋆ Eq m' ⋆ x64Target.Entry (st.data.regs.get64 .rsp) ra' n' ⋆ F ⋆ R)))
      ⟨s, x64Target.mach.labelAddr h sym⟩ := Iff.rfl
/-- Wasm-guest-linked wrapper contract (`ariscaFullSolveAndCheckBytesSpec`). -/
public theorem ariscaFullSolveAndCheckBytesSpec_def : ariscaFullSolveAndCheckBytesSpec = fun
    ⟨bytesDescPtr, vmCtx, _fuel, workPtr, workLen, ⟨⟩⟩ m Q _ => ∃ (aigPtr aigLen spec : BitVec 64)
      (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      aigLen.toNat = aigBytes.length ∧
      (let Rhost := arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
        region workPtr workLen.toNat ⋆ R
      WasmMemInv true vmCtx memBase memLen memCap Rhost m ∧ (∀ (ret : BitVec 64) (m' : Mem 64), (ret
      = 20#64 → spec.toNat ≤ 2 ∧ ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
      ariscaCircuitProp (spec.setWidth 32) g) → (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
      WasmMemInv true vmCtx memBase memLen' memCap Rhost m') → Q (ret, ⟨⟩) m')) := rfl
/-- Standalone C0 checker contract (`ariscaCheckBytesSpec`). -/
public theorem ariscaCheckBytesSpec_def : ariscaCheckBytesSpec = fun ⟨aigPtr, aigLen, artPtr,
    artLen, workPtr, workLen, ⟨⟩⟩ m Q _ => ∃ (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
      aigLen.toNat = aigBytes.length ∧ artLen.toNat = artBytes.length ∧ (bytes aigPtr aigBytes ⋆
      bytes artPtr artBytes ⋆ region workPtr workLen.toNat ⋆ R) m ∧ (∀ (ret : BitVec 64) (m' : Mem
      64), (ret = 20#64 → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp
      (BitVec.ofNat 32 (wordAt artBytes 2)) g) → (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
      region workPtr workLen.toNat ⋆ R) m' → Q (ret, ⟨⟩) m') := rfl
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
theorem check_bytes_x64_correct [hh : Host] (k₀ : Nat) (hc : ariscaX64Cert.code.IsInfixAt Host.prog
    k₀) (hu : Host.LabelsUnique) (aig_ptr aig_len art_ptr art_len work_ptr work_len : BitVec 64)
    (aigBytes artBytes : List UInt8) (haig : aig_len.toNat = aigBytes.length) (hart : art_len.toNat
    = artBytes.length) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (hrdi : s.regs.get64
    .rdi = aig_ptr) (hrsi : s.regs.get64 .rsi = aig_len) (hrdx : s.regs.get64 .rdx = art_ptr)
    (hrcx : s.regs.get64 .rcx = art_len) (hr8 : s.regs.get64 .r8 = work_ptr) (hr9 : s.regs.get64
    .r9 = work_len) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0) (hmem : s.dmem =⋆ (bytes
    aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆ (region
    (s.regs.get64 .rsp - BitVec.ofNat 64 (ariscaX64Cert.bound "arisca_check_bytes"))
    (ariscaX64Cert.bound "arisca_check_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (st.data.regs.get64 .rax = 20#64 → ∃ g :
      Aig, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp (BitVec.ofNat 32 (wordAt
      artBytes 2)) g) ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r =
      s.regs.get64 r) ∧ st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧ (st.data.dmem =⋆
      (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆ region
      (s.regs.get64 .rsp - BitVec.ofNat 64 (ariscaX64Cert.bound "arisca_check_bytes"))
      (ariscaX64Cert.bound "arisca_check_bytes" + 8) ⋆ R)) ⟨s, Labels.label "arisca_check_bytes"⟩
    := LeanQbe.T.Amd64.Arisca.check_bytes_x64_correct k₀ hc hu aig_ptr aig_len art_ptr art_len
  work_ptr work_len aigBytes artBytes haig hart s ra R hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem
/-- Answer-only arbitrary-`Host` x86-64 soundness corollary of `check_bytes_x64_correct`. -/
theorem check_bytes_x64_sound [hh : Host] (k₀ : Nat) (hc : ariscaX64Cert.code.IsInfixAt Host.prog
    k₀) (hu : Host.LabelsUnique) (aig_ptr aig_len art_ptr art_len work_ptr work_len : BitVec 64)
    (aigBytes artBytes : List UInt8) (haig : aig_len.toNat = aigBytes.length) (hart : art_len.toNat
    = artBytes.length) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (hrdi : s.regs.get64
    .rdi = aig_ptr) (hrsi : s.regs.get64 .rsi = aig_len) (hrdx : s.regs.get64 .rdx = art_ptr)
    (hrcx : s.regs.get64 .rcx = art_len) (hr8 : s.regs.get64 .r8 = work_ptr) (hr9 : s.regs.get64
    .r9 = work_len) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0) (hmem : s.dmem =⋆ (bytes
    aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆ (region
    (s.regs.get64 .rsp - BitVec.ofNat 64 (ariscaX64Cert.bound "arisca_check_bytes"))
    (ariscaX64Cert.bound "arisca_check_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (st.data.regs.get64 .rax = 20#64 → ∃ g :
      Aig, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp (BitVec.ofNat 32 (wordAt
      artBytes 2)) g)) ⟨s, Labels.label "arisca_check_bytes"⟩ :=
  LeanQbe.T.Amd64.Arisca.check_bytes_x64_sound k₀ hc hu aig_ptr aig_len art_ptr art_len work_ptr
    work_len aigBytes artBytes haig hart s ra R hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem
/-- Certificate-opaque unsigned-multiplier corollary (`wordAt artBytes 2 = 0`) + `outs_wf`. -/
theorem check_bytes_x64_unsigned_mul [hh : Host] (k₀ : Nat) (hc : ariscaX64Cert.code.IsInfixAt
    Host.prog k₀) (hu : Host.LabelsUnique) (aig_ptr aig_len art_ptr art_len work_ptr work_len :
    BitVec 64) (aigBytes artBytes : List UInt8) (haig : aig_len.toNat = aigBytes.length) (hart :
    art_len.toNat = artBytes.length) (hspec : wordAt artBytes 2 = 0) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (hrdi : s.regs.get64 .rdi = aig_ptr) (hrsi : s.regs.get64 .rsi = aig_len)
    (hrdx : s.regs.get64 .rdx = art_ptr) (hrcx : s.regs.get64 .rcx = art_len) (hr8 : s.regs.get64
    .r8 = work_ptr) (hr9 : s.regs.get64 .r9 = work_len) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16
    = 0) (hmem : s.dmem =⋆ (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr
    work_len.toNat) ⋆ (region (s.regs.get64 .rsp - BitVec.ofNat 64 (ariscaX64Cert.bound
    "arisca_check_bytes")) (ariscaX64Cert.bound "arisca_check_bytes") ⋆ cell64 (s.regs.get64 .rsp)
    ra.toBitVec) ⋆ R) : Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (st.data.regs.get64
    .rax = 20#64 → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧ (∀ j < g.outs.length,
    g.outs.getD j 0 / 2 ≤ g.M) ∧ g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧ g.outs.length ≤ 128 ∧
    ∀ ρ : Nat → Bool, BitVec.ofNat g.outs.length (outWord g ρ) = BitVec.ofInt g.outs.length (inWord
    false (g.I / 2) ρ 0) * BitVec.ofInt g.outs.length (inWord false (g.I / 2) ρ (g.I / 2)))) ⟨s,
    Labels.label "arisca_check_bytes"⟩ :=
  arisca_check_bytes_unsigned_mul_abi x64BenchAbi ariscaX64Cert ariscaX64_legalSigAll hh k₀ hc hu
    aig_ptr aig_len art_ptr art_len work_ptr work_len aigBytes artBytes haig hart hspec s ra R
    hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem
/-- Certificate-opaque signed-multiplier corollary (`wordAt artBytes 2 = 1`) + `outs_wf`. -/
theorem check_bytes_x64_signed_mul [hh : Host] (k₀ : Nat) (hc : ariscaX64Cert.code.IsInfixAt
    Host.prog k₀) (hu : Host.LabelsUnique) (aig_ptr aig_len art_ptr art_len work_ptr work_len :
    BitVec 64) (aigBytes artBytes : List UInt8) (haig : aig_len.toNat = aigBytes.length) (hart :
    art_len.toNat = artBytes.length) (hspec : wordAt artBytes 2 = 1) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (hrdi : s.regs.get64 .rdi = aig_ptr) (hrsi : s.regs.get64 .rsi = aig_len)
    (hrdx : s.regs.get64 .rdx = art_ptr) (hrcx : s.regs.get64 .rcx = art_len) (hr8 : s.regs.get64
    .r8 = work_ptr) (hr9 : s.regs.get64 .r9 = work_len) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16
    = 0) (hmem : s.dmem =⋆ (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr
    work_len.toNat) ⋆ (region (s.regs.get64 .rsp - BitVec.ofNat 64 (ariscaX64Cert.bound
    "arisca_check_bytes")) (ariscaX64Cert.bound "arisca_check_bytes") ⋆ cell64 (s.regs.get64 .rsp)
    ra.toBitVec) ⋆ R) : Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (st.data.regs.get64
    .rax = 20#64 → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧ (∀ j < g.outs.length,
    g.outs.getD j 0 / 2 ≤ g.M) ∧ g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧ g.outs.length ≤ 128 ∧
    ∀ ρ : Nat → Bool, BitVec.ofNat g.outs.length (outWord g ρ) = BitVec.ofInt g.outs.length (inWord
    true (g.I / 2) ρ 0) * BitVec.ofInt g.outs.length (inWord true (g.I / 2) ρ (g.I / 2)))) ⟨s,
    Labels.label "arisca_check_bytes"⟩ :=
  arisca_check_bytes_signed_mul_abi x64BenchAbi ariscaX64Cert ariscaX64_legalSigAll hh k₀ hc hu
    aig_ptr aig_len art_ptr art_len work_ptr work_len aigBytes artBytes haig hart hspec s ra R
    hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem
/-- Unconditional closed-host rejecting witness (`%rax = 0#64`) on `nvArtBytes = [0,0,0,0]`. -/
theorem x64_nonvacuous :
    letI : Host := ariscaX64Cert.host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 0#64 ∧
        (st.data.dmem =⋆ (bytes ariscaNvAigPtr nvAigBytes ⋆ bytes ariscaNvArtPtr nvArtBytes ⋆
            region ariscaNvWorkPtr ariscaNvWorkCap.toNat) ⋆
          region (0x0ff8#64 - BitVec.ofNat 64 (ariscaX64Cert.bound "arisca_check_bytes"))
            (ariscaX64Cert.bound "arisca_check_bytes" + 8) ⋆ emp))
      ⟨ariscaNvState0, Labels.label "arisca_check_bytes"⟩ :=
  arisca_check_bytes_reject_nv_abi x64BenchAbi ariscaX64Cert ariscaX64_legalSigAll
/-- Concrete initial x86-64 state (`nvMul2Payload` at `0x10000#64` + `704` B SysV stack). -/
@[expose] noncomputable def ariscaMul2State0 : MachineData :=
  { regs := { rdi := 0x10000, rsi := 48, rdx := 0x10030, rcx := 248, r8 := 0x10128, r9 := 16000,
              rsp := 0x0ff8 },
    dmem := (nvMul2Payload.At nvMul2AigPtr).union
      (x64InitMem (ariscaX64Cert.bound "arisca_check_bytes") 0x1234 []) }
/-- Unconditional closed-host accepting witness (`%rax = 20#64`) on a valid `2×2` unsigned
multiplier AIGER + ART v1.5 cert (`nvMul2AigBytes` / `nvMul2ArtBytes`, `spec = 0`). -/
theorem x64_accept_mul2_nonvacuous :
    letI : Host := ariscaX64Cert.host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 20#64 ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = ariscaMul2State0.regs.get64 r) ∧
        st.data.regs.get64 .rsp = 0x1000#64 ∧
        (st.data.dmem =⋆ (bytes nvMul2AigPtr nvMul2AigBytes ⋆ bytes nvMul2ArtPtr nvMul2ArtBytes ⋆
            region nvMul2WorkPtr nvMul2WorkCap.toNat) ⋆
          region (0x0ff8#64 - BitVec.ofNat 64 (ariscaX64Cert.bound "arisca_check_bytes"))
            (ariscaX64Cert.bound "arisca_check_bytes" + 8) ⋆ emp))
      ⟨ariscaMul2State0, Labels.label "arisca_check_bytes"⟩ := by
  have hb : ariscaX64Cert.bound "arisca_check_bytes" = 704 := ariscaX64_entry_bound
  have hStack : (x64BenchAbi.entryFrame ariscaMul2State0 0x1234 704 ⋆ emp)
      (x64InitMem 704 0x1234 []) := by
    have hs := x64InitMem_entry 704 0x1234 [] (by decide) (by decide)
    rw [← eq_nil_At 0x1000#64, emp_sep] at hs; exact hs
  have hDisj : (nvMul2Payload.At nvMul2AigPtr).inter (x64InitMem 704 0x1234 []) = ∅ :=
    disjoint_symm (mem_At_inter_empty
      ((stackZeros 704 ++ Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt) ++ []) nvMul2Payload
      (0x0ff8#64 - BitVec.ofNat 64 704) nvMul2AigPtr
      (by rw [List.length_append, List.length_append, stackZeros_length, Int.toBytes_length,
            List.length_nil]; decide)
      (by rw [nvMul2Payload_length]; decide))
  have hmem : (ariscaMul2State0.dmem =⋆ Eq (nvMul2Payload.At nvMul2AigPtr) ⋆ x64BenchAbi.entryFrame
      ariscaMul2State0 0x1234 (ariscaX64Cert.bound "arisca_check_bytes") ⋆ emp) := by
    rw [sep_assoc, hb, sep_iff]; exact ⟨nvMul2Payload.At nvMul2AigPtr, x64InitMem 704 0x1234 [],
      by dsimp only [ariscaMul2State0]; rw [hb], hDisj, rfl, hStack⟩
  exact arisca_check_bytes_accept_mul2_abi x64BenchAbi ariscaX64Cert ariscaX64_legalSigAll
    ariscaX64Cert.host 0 ariscaX64Cert.code_infix_host ariscaX64Cert.labelsUnique
    ariscaMul2State0 0x1234 emp rfl rfl rfl rfl rfl rfl (by decide) hmem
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
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true) (hft :
    ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩) (hmemTopo : lowerFn wm wf ∈
    topoMod.fns) (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean topoMod
    [] [] 0 maxBG []) (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc) (hbound : guestCert.bound
    "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64) (k_g k_h : Nat) (hc_g :
    guestCert.code.IsInfixAt Host.prog k_g) (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog
    k_h) (hu : Host.LabelsUnique) : (x64Target.Defined hh "arisca_full_solve_and_check_aig" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
      (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧ (x64Target.Defined hh
      "arisca_full_solve_and_check_bytes" ∧ x64Target.FnSpec hh "arisca_full_solve_and_check_bytes"
      ariscaFullSolveAndCheckBytesSpec
      (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  LeanQbe.T.Amd64.AriscaCertWasmFull.ariscaX64WasmFull_linked_certScc_fnSpec hdec haux hsub hwf
    hname hmem hft hmemTopo guestCert hacyc hbound k_g k_h hc_g hc_h hu
/-- Host-only guest-parametric `Eventually` soundness for `"arisca_full_solve_and_check_bytes"`. -/
theorem ariscaX64WasmFull_bytes_eventually [hh : Host] {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0) {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name =
    "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true) (hft : ((wm.types[wf.typeIdx]?).getD
    {}) = ⟨[.i32, .i32, .i32], [.i32]⟩) (guestChunks : List (Chunk x64Target x64LegalTarget [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc) (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈
    qm.fns) (hchkExt : checkSccChunksExt [] guestChunks = true) (hcalls : checkChunksCalls [] []
    guestChunks = true) (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup) {cEntry : Chunk
    x64Target x64LegalTarget [] 0} (hcEntry : cEntry ∈ guestChunks) (hfEntry : lowerFn wm wf ∈
    cEntry.fns) (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64) (k_g k_h :
    Nat) (hc_g : (sccChunksCode guestChunks).IsInfixAt Host.prog k_g) (hc_h :
    ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) (bytesDescPtr vmCtx
    fuel workPtr workLen aigPtr aigLen spec : BitVec 64) (aigBytes : List UInt8) (memBase memLen
    memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64} (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap (arBytesDescMem bytesDescPtr aigPtr
    aigLen spec ⋆ bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m) (s : MachineData)
    (ra : Int64) (Rext : Mem 64 → Prop) (hrdi : s.regs.get64 .rdi = bytesDescPtr)
    (hrsi : s.regs.get64 .rsi = vmCtx) (hrdx : s.regs.get64 .rdx = fuel)
    (hrcx : s.regs.get64 .rcx = workPtr) (hr8 : s.regs.get64 .r8 = workLen)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0) (hmemS : s.dmem =⋆ Eq m ⋆
    (region (s.regs.get64 .rsp - BitVec.ofNat 64 (ariscaX64WasmFullCert.bound
    "arisca_full_solve_and_check_bytes")) (ariscaX64WasmFullCert.bound
    "arisca_full_solve_and_check_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ Rext) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14,
      .r15], st.data.regs.get64 r = s.regs.get64 r) ∧ st.data.regs.get64 .rsp = s.regs.get64 .rsp
      + 8#64 ∧ ∃ m', (st.data.regs.get64 .rax = 20#64 → spec.toNat ≤ 2 ∧ ∃ g, parseAig (toNatBytes
      aigBytes) = some g ∧ ariscaCircuitProp (spec.setWidth 32) g) ∧ (∃ memLen', memLen.toNat ≤
      memLen'.toNat ∧ WasmMemInv true vmCtx memBase memLen' memCap (arBytesDescMem bytesDescPtr
      aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
      (st.data.dmem =⋆ Eq m' ⋆ region (s.regs.get64 .rsp - BitVec.ofNat 64
      (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
      (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes" + 8) ⋆ Rext))
      ⟨s, Labels.label "arisca_full_solve_and_check_bytes"⟩ :=
  LeanQbe.T.Amd64.AriscaCertWasmFull.ariscaX64WasmFull_bytes_eventually hdec haux hwf hname hmem
    hft guestChunks hacyc hsub hchkExt hcalls hnd hcEntry hfEntry hbound k_g k_h hc_g hc_h hu
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R
    haigLen hmemPre s ra Rext hrdi hrsi hrdx hrcx hr8 hsp hmemS
/-- Closed `310`-fn Wasm guest entry stack bound (`6352 B ≤ 30,720 B`) for `guestX64CertScc`. -/
theorem ariscaX64WasmGuest_stack_bound :
    guestX64CertScc.bound "arisca_wasm_solve_aig" = 6352 := guestX64_entry_bound_val
/-- Closed arbitrary-`Host` x86-64 `FnSpec`: `guestX64CertScc` with `ariscaX64WasmFullCert`. -/
theorem ariscaX64WasmGuest_linked_fnSpec [hh : Host] (k_g k_h : Nat) (hc_g :
    guestX64CertScc.code.IsInfixAt Host.prog k_g) (hc_h : ariscaX64WasmFullCert.code.IsInfixAt
    Host.prog k_h) (hu : Host.LabelsUnique) : (x64Target.Defined hh
    "arisca_full_solve_and_check_aig" ∧ x64Target.FnSpec hh "arisca_full_solve_and_check_aig"
    ariscaFullSolveAndCheckAigSpec (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_aig")
    0) ∧ (x64Target.Defined hh "arisca_full_solve_and_check_bytes" ∧ x64Target.FnSpec hh
    "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
    (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  LeanQbe.T.Amd64.AriscaCertWasmGuest.ariscaX64WasmGuest_linked_fnSpec k_g k_h hc_g hc_h hu
/-- Closed arbitrary-`Host` x86-64 `Eventually` soundness for `guestWm` (`guestX64CertScc`). -/
theorem ariscaX64WasmGuest_bytes_eventually [hh : Host] (k_g k_h : Nat) (hc_g :
    guestX64CertScc.code.IsInfixAt Host.prog k_g) (hc_h : ariscaX64WasmFullCert.code.IsInfixAt
    Host.prog k_h) (hu : Host.LabelsUnique) (bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen
    spec : BitVec 64) (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 →
    Prop) {m : Mem 64} (haigLen : aigLen.toNat = aigBytes.length) (hmemPre : WasmMemInv true vmCtx
    memBase memLen memCap (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
    region workPtr workLen.toNat ⋆ R) m) (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = bytesDescPtr) (hrsi : s.regs.get64 .rsi = vmCtx) (hrdx :
    s.regs.get64 .rdx = fuel) (hrcx : s.regs.get64 .rcx = workPtr) (hr8 : s.regs.get64 .r8 =
    workLen) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0) (hmemS : s.dmem =⋆ Eq m ⋆ (region
    (s.regs.get64 .rsp - BitVec.ofNat 64 (ariscaX64WasmFullCert.bound
    "arisca_full_solve_and_check_bytes")) (ariscaX64WasmFullCert.bound
    "arisca_full_solve_and_check_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ Rext) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14,
      .r15], st.data.regs.get64 r = s.regs.get64 r) ∧ st.data.regs.get64 .rsp = s.regs.get64 .rsp
      + 8#64 ∧ ∃ m', (st.data.regs.get64 .rax = 20#64 → spec.toNat ≤ 2 ∧ ∃ g, parseAig (toNatBytes
      aigBytes) = some g ∧ ariscaCircuitProp (spec.setWidth 32) g) ∧ (∃ memLen', memLen.toNat ≤
      memLen'.toNat ∧ WasmMemInv true vmCtx memBase memLen' memCap (arBytesDescMem bytesDescPtr
      aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
      (st.data.dmem =⋆ Eq m' ⋆ region (s.regs.get64 .rsp - BitVec.ofNat 64
      (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
      (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes" + 8) ⋆ Rext))
      ⟨s, Labels.label "arisca_full_solve_and_check_bytes"⟩ :=
  LeanQbe.T.Amd64.AriscaCertWasmGuest.ariscaX64WasmGuest_bytes_eventually k_g k_h hc_g hc_h hu
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R
    haigLen hmemPre s ra Rext hrdi hrsi hrdx hrcx hr8 hsp hmemS
end

/-- info: 'LeanQbe.Claims.X64.Arisca.ariscaX64_entry_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaX64_entry_bound
/-- info: 'LeanQbe.Claims.X64.Arisca.module_fnspec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms module_fnspec
/-- info: 'LeanQbe.Claims.X64.Arisca.check_bytes_x64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_bytes_x64_correct
/-- info: 'LeanQbe.Claims.X64.Arisca.check_bytes_x64_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_bytes_x64_sound
/-- info: 'LeanQbe.Claims.X64.Arisca.check_bytes_x64_unsigned_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_bytes_x64_unsigned_mul
/-- info: 'LeanQbe.Claims.X64.Arisca.check_bytes_x64_signed_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_bytes_x64_signed_mul
/-- info: 'LeanQbe.Claims.X64.Arisca.x64_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms x64_nonvacuous
/-- info: 'LeanQbe.Claims.X64.Arisca.x64_accept_mul2_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms x64_accept_mul2_nonvacuous
/-- info: 'LeanQbe.Claims.X64.Arisca.ariscaX64WasmFull_bounds_len' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaX64WasmFull_bounds_len
/-- info: 'LeanQbe.Claims.X64.Arisca.ariscaX64WasmFull_bytes_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaX64WasmFull_bytes_bound_le
/-- info: 'LeanQbe.Claims.X64.Arisca.ariscaX64WasmFull_linked_certScc_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaX64WasmFull_linked_certScc_fnSpec
/-- info: 'LeanQbe.Claims.X64.Arisca.ariscaX64WasmFull_bytes_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaX64WasmFull_bytes_eventually
/-- info: 'LeanQbe.Claims.X64.Arisca.ariscaX64WasmGuest_stack_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaX64WasmGuest_stack_bound
/-- info: 'LeanQbe.Claims.X64.Arisca.ariscaX64WasmGuest_linked_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaX64WasmGuest_linked_fnSpec
/-- info: 'LeanQbe.Claims.X64.Arisca.ariscaX64WasmGuest_bytes_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaX64WasmGuest_bytes_eventually

end LeanQbe.Claims.X64.Arisca
