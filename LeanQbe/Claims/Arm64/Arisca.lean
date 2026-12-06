module

public import Kraken.Separation
public import LeanQbe.T.Arm64.Arisca
public import LeanQbe.T.Arm64.AriscaCertWasmFull
public import LeanQbe.T.Arm64.AriscaCertWasmGuest
public import LeanQbe.T.Examples.Arisca.Proofs.FullWf
public import LeanQbe.T.Examples.Arisca.Proofs.FullNv
import LeanQbe.T.Logic.Bytes

/-!
# Verified C0 ARiSCA Checker & Wasm Host Wrapper on AAPCS64 (`LeanQbe/Claims/Arm64/Arisca.lean`)

## Plain-English Claim
1. **Standalone `45`-fn pure-C0 checker (`ariscaArm64Cert`, `arisca_check_bytes`, Assembly
   directive-level, layout-polymorphic over any `[hh : Host]`):**
   `ariscaArm64_entry_bound` (`672 B`), `module_fnspec` (`45` fns), `check_bytes_arm64_correct` /
   `_sound` (`X0 = 20#64 → ∃ g, parseAig ... = some g ∧ ariscaCircuitProp ... g`),
   certificate-opaque multiplier corollaries `check_bytes_arm64_unsigned_mul` (`spec = 0`) and
   `check_bytes_arm64_signed_mul` (`spec = 1`, fixing `wordAt artBytes 2`) with `AigRep.outs_wf`
   and non-vacuous dimensions (`g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ≤ 128`), unconditional
   rejecting witness `arm64_nonvacuous` (`X0 = 0#64` on `[0,0,0,0]`), and unconditional accepting
   witness `arm64_accept_mul2_nonvacuous` (`X0 = 20#64` on a valid `2×2` unsigned multiplier).
2. **`47`-fn Wasm-guest-parametric host wrapper (`ariscaArm64WasmFullCert`, parametric):**
   `ariscaArm64WasmFull_bounds_len` (`47`), `_bytes_bound_le` (`≤ 32768 B`),
   `_linked_certScc_fnSpec`, `_bytes_eventually`: links any `.acyc` guest (`≤ 30720 B`).
3. **Closed `310`-fn C++ Wasm guest (`guestArm64CertScc`, landed):**
   `ariscaArm64WasmGuest_stack_bound` (`5440 B ≤ 30720 B`), `_linked_fnSpec`, `_bytes_eventually`
   discharge guest hypotheses on `guestWm` (`build_wasm.py`; `.wasm` correspondence unproved).

## Trusted Definitions (TCB)
* `parseAig`, `ariscaCircuitProp`, `wordAt`, `ariscaEnv`, `decodeNormalizeAndLowerWasm`,
  `WasmMemInv`, `armTarget`, `Host`, `step1`, `Eventually`.

## Explicit Non-Claims / Known Gaps
* **Assembly directive level**: `step1` models Kraken AArch64 assembly directives over a layout-
  polymorphic `Host`, not raw ELF `.text` bytes.
* **Guest-parametric vs closed**: `ariscaArm64WasmFull_*` are parametric; `ariscaArm64WasmGuest_*`
  discharge them for `guestWm`/`guestArm64CertScc` (`build_wasm.py`; `.wasm` not kernel-proved).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.Arisca

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AriscaCert LeanQbe.T.Arm64.Arisca LeanQbe.T.Arm64.AriscaCertWasmFull
open LeanQbe.T.Arm64.AriscaCertWasmGuest LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Spec LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Driver LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Arisca.Proofs.CertBridge LeanQbe.T.Examples.Arisca.Proofs.FullWf
open LeanQbe.T.Examples.Arisca.Proofs.FullNvMem LeanQbe.T.Examples.Arisca.Proofs.FullNv
open LeanQbe.T.Examples.Arisca.WasmFull

public section

section KeyDefinitions
/-- Target circuit property: `spec = 2#32` (`w`-bit miter) vs `0`/`1` (un/signed multiplier). -/
public theorem ariscaCircuitProp_def (spec : BitVec 32) (g : Aig) : ariscaCircuitProp spec g = if
    spec = 2#32 then g.outs.length % 2 = 0 ∧ 2 ≤ g.outs.length ∧ g.outs.length ≤ 256 ∧ ∀ ρ : Nat
    → Bool, BitVec.ofNat (g.outs.length / 2) (outSlice g ρ 0 (g.outs.length / 2)) = BitVec.ofNat
    (g.outs.length / 2) (outSlice g ρ (g.outs.length / 2) (g.outs.length / 2)) else (spec = 0#32
    ∨ spec = 1#32) ∧ ∀ ρ : Nat → Bool, BitVec.ofNat g.outs.length (outWord g ρ) = BitVec.ofInt
    g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ 0) * BitVec.ofInt g.outs.length
    (inWord (decide (spec = 1#32)) (g.I / 2) ρ (g.I / 2)) := rfl
/-- `WasmMemInv`: Wasm guest linear-memory SFI frame separated cleanly from host frame `R`. -/
public theorem wasmMemInv_def (hasMem : Bool) (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) : WasmMemInv hasMem vmCtx memBase memLen memCap R mem =
    if hasMem then memLen.toNat ≤ memCap.toNat ∧ (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64)
      memLen ⋆ cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) mem else R mem :=
  rfl
/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem armTarget_Defined_def (h : _root_.Host) (l : Sym) :
    armTarget.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (armTarget.frame.label l) := Iff.rfl
/-- Unfolding `armTarget.FnSpec` for `module_fnspec` and `linked_certScc_fnSpec`. -/
public theorem armFnSpec_def (h : Host) (sym : Sym) {as bs : List Ty} (spec : Spec as bs)
    (n nX : Nat) : armTarget.FnSpec h sym spec n nX ↔ ∀ (args : Tup Val as) (m : Mem 64)
      (Q : Post bs) (X : XPost), spec args m Q X → ∀ (s : armTarget.mach.MData)
      (ra : armTarget.mach.Addr) (R : Mem 64 → Prop), armTarget.ArgsIn args s →
      armTarget.frameSpec.raReg s ra → armTarget.frameSpec.spEntry (armTarget.mach.getGpr s
      armTarget.frame.sp) → (armTarget.mach.mem s =⋆ Eq m ⋆ armTarget.Entry (armTarget.mach.getGpr s
      armTarget.frame.sp) ra n ⋆ R) → Eventually (armTarget.mach.step h) (fun st =>
        (armTarget.mach.pc st = ra ∧ ∃ rets m', Q rets m' ∧ armTarget.RetsIn rets
          (armTarget.mach.data st) ∧ armTarget.Restored s (armTarget.mach.data st) ∧
          (armTarget.mach.mem (armTarget.mach.data st) =⋆ Eq m' ⋆ armTarget.Exit
          (armTarget.mach.getGpr s armTarget.frame.sp) n ⋆ R)) ∨ (∃ sym' cs xs m', X sym' cs xs m' ∧
          armTarget.Defined h sym' ∧ armTarget.mach.pc st = armTarget.mach.labelAddr h sym' ∧
            armTarget.ArgsIn xs (armTarget.mach.data st) ∧ armTarget.frameSpec.spEntry
            (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ∧ ∃ (ra' :
            armTarget.mach.Addr) (n' : Nat) (F : Mem 64 → Prop), nX ≤ n' ∧ n' +
            armTarget.frame.raBytes ≤ 2 ^ 64 ∧ armTarget.frameSpec.raReg
            (armTarget.mach.data st) ra' ∧ (armTarget.mach.mem (armTarget.mach.data st) =⋆ Eq m' ⋆
            armTarget.Entry (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ra'
            n' ⋆ F ⋆ R))) (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) := Iff.rfl
/-- `ariscaFullSolveAndCheckBytesSpec`: preserves host descriptor/AIG/scratch + `WasmMemInv`. -/
public theorem ariscaFullSolveAndCheckBytesSpec_def (bytesDescPtr vmCtx fuel workPtr workLen :
    BitVec 64) (mem : Mem 64) (Q : Post [i64]) (X : XPost) : ariscaFullSolveAndCheckBytesSpec
    (bytesDescPtr, vmCtx, fuel, workPtr, workLen, ()) mem Q X ↔ ∃ (aigPtr aigLen spec : BitVec 64)
      (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      aigLen.toNat = aigBytes.length ∧
      let Rhost := arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
        region workPtr workLen.toNat ⋆ R
      WasmMemInv true vmCtx memBase memLen memCap Rhost mem ∧ ∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 20#64 → spec.toNat ≤ 2 ∧ ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
          ariscaCircuitProp (spec.setWidth 32) g) → (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap Rhost m') → Q (ret, ()) m' := Iff.rfl
/-- Standalone C0 checker contract (`ariscaCheckBytesSpec`). -/
public theorem ariscaCheckBytesSpec_def : ariscaCheckBytesSpec = fun ⟨aigPtr, aigLen, artPtr,
    artLen, workPtr, workLen, ⟨⟩⟩ m Q _ => ∃ (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
      aigLen.toNat = aigBytes.length ∧ artLen.toNat = artBytes.length ∧ (bytes aigPtr aigBytes ⋆
      bytes artPtr artBytes ⋆ region workPtr workLen.toNat ⋆ R) m ∧ (∀ (ret : BitVec 64) (m' : Mem
      64), (ret = 20#64 → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp
      (BitVec.ofNat 32 (wordAt artBytes 2)) g) → (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
      region workPtr workLen.toNat ⋆ R) m' → Q (ret, ⟨⟩) m') := rfl
end KeyDefinitions

/-- Exact AAPCS64 stack bound (`672` bytes) for `"arisca_check_bytes"`. -/
theorem ariscaArm64_entry_bound : ariscaArm64Cert.bound "arisca_check_bytes" = 672 :=
  AriscaCert.ariscaArm64_entry_bound
/-- Whole-module `FnSpec` for all `45` functions in `ariscaModule` on arbitrary `[hh : Host]`. -/
theorem module_fnspec [hh : Host] (k₀ : Nat) (hc : ariscaArm64Cert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ ariscaModule.fns) : armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (ariscaEnv f.name f.as f.rs) (ariscaArm64Cert.bound f.name) 0 :=
  T.Arm64.Arisca.module_fnspec k₀ hc hu hf
/-- Closed arbitrary-`Host` AAPCS64 soundness + framing for `arisca_check_bytes`. -/
theorem check_bytes_arm64_correct [hh : Host] (k₀ : Nat) (hc : ariscaArm64Cert.code.IsInfixAt
    Host.prog k₀) (hu : Host.LabelsUnique) (aig_ptr aig_len art_ptr art_len work_ptr work_len :
    BitVec 64) (aigBytes artBytes : List UInt8) (haig : aig_len.toNat = aigBytes.length) (hart :
    art_len.toNat = artBytes.length) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (hx0 :
    (s.regs.getXReg .X0).toBitVec = aig_ptr) (hx1 : (s.regs.getXReg .X1).toBitVec = aig_len) (hx2 :
    (s.regs.getXReg .X2).toBitVec = art_ptr) (hx3 : (s.regs.getXReg .X3).toBitVec = art_len) (hx4 :
    (s.regs.getXReg .X4).toBitVec = work_ptr) (hx5 : (s.regs.getXReg .X5).toBitVec = work_len) (hra
    : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0) (hmem : s.dmem =⋆ (bytes aig_ptr
    aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆ region (s.regs.SP.toBitVec
    - BitVec.ofNat 64 (ariscaArm64Cert.bound "arisca_check_bytes")) (ariscaArm64Cert.bound
    "arisca_check_bytes") ⋆ R) : Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
    ((st.data.regs.getXReg .X0).toBitVec = 20#64 → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some
    g ∧ ariscaCircuitProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) ∧ (∀ r ∈ [XReg.X19, .X20, .X21,
    .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29], st.data.regs.getXReg r = s.regs.getXReg r) ∧
    st.data.regs.SP = s.regs.SP ∧ (st.data.dmem =⋆ (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes
    ⋆ region work_ptr work_len.toNat) ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
    (ariscaArm64Cert.bound "arisca_check_bytes")) (ariscaArm64Cert.bound "arisca_check_bytes") ⋆ R))
    ⟨s, Labels.label "arisca_check_bytes"⟩ :=
  T.Arm64.Arisca.check_bytes_arm64_correct k₀ hc hu aig_ptr aig_len art_ptr art_len work_ptr
    work_len aigBytes artBytes haig hart s ra R hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmem
/-- Answer-only arbitrary-`Host` AAPCS64 soundness corollary of `check_bytes_arm64_correct`. -/
theorem check_bytes_arm64_sound [hh : Host] (k₀ : Nat) (hc : ariscaArm64Cert.code.IsInfixAt
    Host.prog k₀) (hu : Host.LabelsUnique) (aig_ptr aig_len art_ptr art_len work_ptr work_len :
    BitVec 64) (aigBytes artBytes : List UInt8) (haig : aig_len.toNat = aigBytes.length) (hart :
    art_len.toNat = artBytes.length) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (hx0 :
    (s.regs.getXReg .X0).toBitVec = aig_ptr) (hx1 : (s.regs.getXReg .X1).toBitVec = aig_len) (hx2 :
    (s.regs.getXReg .X2).toBitVec = art_ptr) (hx3 : (s.regs.getXReg .X3).toBitVec = art_len) (hx4 :
    (s.regs.getXReg .X4).toBitVec = work_ptr) (hx5 : (s.regs.getXReg .X5).toBitVec = work_len) (hra
    : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0) (hmem : s.dmem =⋆ (bytes aig_ptr
    aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆ region (s.regs.SP.toBitVec
    - BitVec.ofNat 64 (ariscaArm64Cert.bound "arisca_check_bytes")) (ariscaArm64Cert.bound
    "arisca_check_bytes") ⋆ R) : Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
    ((st.data.regs.getXReg .X0).toBitVec = 20#64 → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some
    g ∧ ariscaCircuitProp (BitVec.ofNat 32 (wordAt artBytes 2)) g)) ⟨s, Labels.label
    "arisca_check_bytes"⟩ :=
  T.Arm64.Arisca.check_bytes_arm64_sound k₀ hc hu aig_ptr aig_len art_ptr art_len work_ptr
    work_len aigBytes artBytes haig hart s ra R hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmem
/-- Certificate-opaque unsigned-multiplier corollary (`wordAt artBytes 2 = 0`) + `outs_wf`. -/
theorem check_bytes_arm64_unsigned_mul [hh : Host] (k₀ : Nat) (hc : ariscaArm64Cert.code.IsInfixAt
    Host.prog k₀) (hu : Host.LabelsUnique) (aig_ptr aig_len art_ptr art_len work_ptr work_len :
    BitVec 64) (aigBytes artBytes : List UInt8) (haig : aig_len.toNat = aigBytes.length) (hart :
    art_len.toNat = artBytes.length) (hspec : wordAt artBytes 2 = 0) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (hx0 : (s.regs.getXReg .X0).toBitVec = aig_ptr) (hx1 : (s.regs.getXReg
    .X1).toBitVec = aig_len) (hx2 : (s.regs.getXReg .X2).toBitVec = art_ptr) (hx3 : (s.regs.getXReg
    .X3).toBitVec = art_len) (hx4 : (s.regs.getXReg .X4).toBitVec = work_ptr) (hx5 : (s.regs.getXReg
    .X5).toBitVec = work_len) (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr
    work_len.toNat) ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 (ariscaArm64Cert.bound
    "arisca_check_bytes")) (ariscaArm64Cert.bound "arisca_check_bytes") ⋆ R) : Eventually (step1
    Host.exe) (fun st => st.pc = ra ∧ ((st.data.regs.getXReg .X0).toBitVec = 20#64 → ∃ g : Aig,
    parseAig (toNatBytes aigBytes) = some g ∧ (∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M) ∧
    g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧ g.outs.length ≤ 128 ∧ ∀ ρ : Nat → Bool,
    BitVec.ofNat g.outs.length (outWord g ρ) = BitVec.ofInt g.outs.length (inWord false (g.I / 2) ρ
    0) * BitVec.ofInt g.outs.length (inWord false (g.I / 2) ρ (g.I / 2)))) ⟨s, Labels.label
    "arisca_check_bytes"⟩ :=
  arisca_check_bytes_unsigned_mul_abi arm64BenchAbi ariscaArm64Cert ariscaArm64_legalSigAll hh k₀
    hc hu aig_ptr aig_len art_ptr art_len work_ptr work_len aigBytes artBytes haig hart hspec s ra
    R hx0 hx1 hx2 hx3 hx4 hx5 ⟨hra, hsp⟩ hmem
/-- Certificate-opaque signed-multiplier corollary (`wordAt artBytes 2 = 1`) + `outs_wf`. -/
theorem check_bytes_arm64_signed_mul [hh : Host] (k₀ : Nat) (hc : ariscaArm64Cert.code.IsInfixAt
    Host.prog k₀) (hu : Host.LabelsUnique) (aig_ptr aig_len art_ptr art_len work_ptr work_len :
    BitVec 64) (aigBytes artBytes : List UInt8) (haig : aig_len.toNat = aigBytes.length) (hart :
    art_len.toNat = artBytes.length) (hspec : wordAt artBytes 2 = 1) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (hx0 : (s.regs.getXReg .X0).toBitVec = aig_ptr) (hx1 : (s.regs.getXReg
    .X1).toBitVec = aig_len) (hx2 : (s.regs.getXReg .X2).toBitVec = art_ptr) (hx3 : (s.regs.getXReg
    .X3).toBitVec = art_len) (hx4 : (s.regs.getXReg .X4).toBitVec = work_ptr) (hx5 : (s.regs.getXReg
    .X5).toBitVec = work_len) (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr
    work_len.toNat) ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 (ariscaArm64Cert.bound
    "arisca_check_bytes")) (ariscaArm64Cert.bound "arisca_check_bytes") ⋆ R) : Eventually (step1
    Host.exe) (fun st => st.pc = ra ∧ ((st.data.regs.getXReg .X0).toBitVec = 20#64 → ∃ g : Aig,
    parseAig (toNatBytes aigBytes) = some g ∧ (∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M) ∧
    g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧ g.outs.length ≤ 128 ∧ ∀ ρ : Nat → Bool,
    BitVec.ofNat g.outs.length (outWord g ρ) = BitVec.ofInt g.outs.length (inWord true (g.I / 2) ρ
    0) * BitVec.ofInt g.outs.length (inWord true (g.I / 2) ρ (g.I / 2)))) ⟨s, Labels.label
    "arisca_check_bytes"⟩ :=
  arisca_check_bytes_signed_mul_abi arm64BenchAbi ariscaArm64Cert ariscaArm64_legalSigAll hh k₀
    hc hu aig_ptr aig_len art_ptr art_len work_ptr work_len aigBytes artBytes haig hart hspec s ra
    R hx0 hx1 hx2 hx3 hx4 hx5 ⟨hra, hsp⟩ hmem
/-- Unconditional closed-host rejecting witness (`X0 = 0#64`) on `nvArtBytes = [0,0,0,0]`. -/
theorem arm64_nonvacuous : letI : Host := ariscaHost
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec =
      0#64 ∧ (st.data.dmem =⋆ (bytes ariscaNvAigPtr nvAigBytes ⋆ bytes ariscaNvArtPtr nvArtBytes
      ⋆ region ariscaNvWorkPtr ariscaNvWorkCap.toNat) ⋆ region (0x1000#64 - BitVec.ofNat 64
      (ariscaArm64Cert.bound "arisca_check_bytes")) (ariscaArm64Cert.bound "arisca_check_bytes") ⋆
      emp)) ⟨ariscaNvState0, Labels.label "arisca_check_bytes"⟩ :=
  arisca_check_bytes_reject_nv_abi arm64BenchAbi ariscaArm64Cert ariscaArm64_legalSigAll
/-- Concrete initial AArch64 state (`nvMul2Payload` at `0x10000#64` + `672` B AAPCS64 stack). -/
@[expose] noncomputable def ariscaMul2State0 : MachineData :=
  { regs := { X0 := 0x10000, X1 := 48, X2 := 0x10030, X3 := 248, X4 := 0x10128, X5 := 16000,
              SP := 0x1000, X30 := (0x1234 : Int64).toUInt64 },
    dmem := (nvMul2Payload.At nvMul2AigPtr).union
      (armInitMem (ariscaArm64Cert.bound "arisca_check_bytes") []) }
/-- Closed-host accepting witness (`X0 = 20#64`) on valid `2×2` unsigned multiplier cert. -/
theorem arm64_accept_mul2_nonvacuous : letI : Host := ariscaHost
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec =
      20#64 ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
      st.data.regs.getXReg r = ariscaMul2State0.regs.getXReg r) ∧ st.data.regs.SP = 0x1000 ∧
      (st.data.dmem =⋆ (bytes nvMul2AigPtr nvMul2AigBytes ⋆ bytes nvMul2ArtPtr nvMul2ArtBytes ⋆
      region nvMul2WorkPtr nvMul2WorkCap.toNat) ⋆ region (0x1000#64 - BitVec.ofNat 64
      (ariscaArm64Cert.bound "arisca_check_bytes")) (ariscaArm64Cert.bound "arisca_check_bytes") ⋆
      emp)) ⟨ariscaMul2State0, Labels.label "arisca_check_bytes"⟩ := by
  have hb : ariscaArm64Cert.bound "arisca_check_bytes" = 672 := ariscaArm64_entry_bound
  have hStack : (arm64BenchAbi.entryFrame ariscaMul2State0 0x1234 672 ⋆ emp) (armInitMem 672 []) :=
    by have hs := armInitMem_entry 672 [] (by decide) (by decide)
       rw [← eq_nil_At 0x1000#64, emp_sep] at hs; exact sep_mono (fun _ he => by dsimp only
        [Target.Entry, armTarget, armFrameTarget, armFramePreds] at he
        rw [region_zero, sep_emp] at he; exact he) hs
  have hDisj : (nvMul2Payload.At nvMul2AigPtr).inter (armInitMem 672 []) = ∅ :=
    disjoint_symm (mem_At_inter_empty (stackZeros 672 ++ []) nvMul2Payload
      (0x1000#64 - BitVec.ofNat 64 672) nvMul2AigPtr
      (by rw [List.length_append, stackZeros_length, List.length_nil]; decide)
      (by rw [nvMul2Payload_length]; decide))
  have hmem : (ariscaMul2State0.dmem =⋆ Eq (nvMul2Payload.At nvMul2AigPtr) ⋆
      arm64BenchAbi.entryFrame ariscaMul2State0 0x1234
        (ariscaArm64Cert.bound "arisca_check_bytes") ⋆ emp) := by
    rw [sep_assoc, hb, sep_iff]
    exact ⟨nvMul2Payload.At nvMul2AigPtr, armInitMem 672 [],
      by dsimp only [ariscaMul2State0]; rw [hb], hDisj, rfl, hStack⟩
  exact arisca_check_bytes_accept_mul2_abi arm64BenchAbi ariscaArm64Cert ariscaArm64_legalSigAll
    ariscaArm64Cert.host 0 ariscaArm64Cert.code_infix_host ariscaArm64Cert.labelsUnique
    ariscaMul2State0 0x1234 emp rfl rfl rfl rfl rfl rfl ⟨rfl, by decide⟩ hmem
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
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true) (hft :
    ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩) (hmemTopo : lowerFn wm wf ∈
    topoMod.fns) (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean topoMod
    [] [] 0 maxBG []) (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc) (hbound : guestCert.bound
    "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64) (k_g k_h : Nat) (hc_g :
    guestCert.code.IsInfixAt Host.prog k_g) (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt Host.prog
    k_h) (hu : Host.LabelsUnique) : (armTarget.Defined hh "arisca_full_solve_and_check_aig" ∧
      armTarget.FnSpec hh "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
      (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧ (armTarget.Defined hh
      "arisca_full_solve_and_check_bytes" ∧ armTarget.FnSpec hh "arisca_full_solve_and_check_bytes"
      ariscaFullSolveAndCheckBytesSpec
      (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  AriscaCertWasmFull.ariscaArm64WasmFull_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft
    hmemTopo guestCert hacyc hbound k_g k_h hc_g hc_h hu
/-- Closed Kraken `Eventually` theorem for `arisca_full_solve_and_check_bytes` over Wasm. -/
theorem ariscaArm64WasmFull_bytes_eventually [hh : Host] {cfg : WNormConfig} {bs : ByteArray} {wm :
    WModule} {qm : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux :
    wm.auxBytes = 0) {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true) (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32,
    .i32], [.i32]⟩) (guestChunks : List (Chunk armTarget armLegalTarget [] 0)) (hacyc : ∀ c ∈
    guestChunks, ∃ cc, c = .acyc cc) (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns) (hchkExt :
    checkSccChunksExt [] guestChunks = true) (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup) {cEntry : Chunk armTarget armLegalTarget
    [] 0} (hcEntry : cEntry ∈ guestChunks) (hfEntry : lowerFn wm wf ∈ cEntry.fns) (hbound :
    cEntry.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64) (k_g k_h : Nat) (hc_g :
    (sccChunksCode guestChunks).IsInfixAt Host.prog k_g) (hc_h :
    ariscaArm64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique) (bytesDescPtr
    vmCtx fuel workPtr workLen aigPtr aigLen spec : BitVec 64) (aigBytes : List UInt8) (memBase
    memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64} (haigLen : aigLen.toNat =
    aigBytes.length) (hmemPre : WasmMemInv true vmCtx memBase memLen memCap (arBytesDescMem
    bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m)
    (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop) (hx0 : (s.regs.getXReg .X0).toBitVec =
    bytesDescPtr) (hx1 : (s.regs.getXReg .X1).toBitVec = vmCtx) (hx2 : (s.regs.getXReg
    .X2).toBitVec = fuel) (hx3 : (s.regs.getXReg .X3).toBitVec = workPtr) (hx4 : (s.regs.getXReg
    .X4).toBitVec = workLen) (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
    (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
    (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23,
      .X24, .X25, .X26, .X27, .X28, .X29], st.data.regs.getXReg r = s.regs.getXReg r) ∧
      st.data.regs.SP = s.regs.SP ∧ ∃ m', ((st.data.regs.getXReg .X0).toBitVec = 20#64 → spec.toNat
      ≤ 2 ∧ ∃ g, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp (spec.setWidth 32) g)
      ∧ (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧ WasmMemInv true vmCtx memBase memLen' memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆ region workPtr
      workLen.toNat ⋆ R) m') ∧ (st.data.dmem =⋆ Eq m' ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat
      64 (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
      (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext)) ⟨s, Labels.label
      "arisca_full_solve_and_check_bytes"⟩ :=
  AriscaCertWasmFull.ariscaArm64WasmFull_bytes_eventually hdec haux hwf hname hmem hft guestChunks
    hacyc hsub hchkExt hcalls hnd hcEntry hfEntry hbound k_g k_h hc_g hc_h hu bytesDescPtr vmCtx
    fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R haigLen hmemPre s ra
    Rext hx0 hx1 hx2 hx3 hx4 hra hsp hmemS
/-- Closed `310`-fn Wasm guest entry stack bound (`5440 B ≤ 30,720 B`) for `guestArm64CertScc`. -/
theorem ariscaArm64WasmGuest_stack_bound :
    guestArm64CertScc.bound "arisca_wasm_solve_aig" = 5440 := guestArm64_entry_bound_val
/-- Closed arbitrary-`Host` Arm64 `FnSpec`: `guestArm64CertScc` with `ariscaArm64WasmFullCert`. -/
theorem ariscaArm64WasmGuest_linked_fnSpec [hh : Host] (k_g k_h : Nat) (hc_g :
    guestArm64CertScc.code.IsInfixAt Host.prog k_g) (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt
    Host.prog k_h) (hu : Host.LabelsUnique) : (armTarget.Defined hh
    "arisca_full_solve_and_check_aig" ∧ armTarget.FnSpec hh "arisca_full_solve_and_check_aig"
    ariscaFullSolveAndCheckAigSpec (ariscaArm64WasmFullCert.bound
    "arisca_full_solve_and_check_aig") 0) ∧ (armTarget.Defined hh
    "arisca_full_solve_and_check_bytes" ∧ armTarget.FnSpec hh "arisca_full_solve_and_check_bytes"
    ariscaFullSolveAndCheckBytesSpec (ariscaArm64WasmFullCert.bound
    "arisca_full_solve_and_check_bytes") 0) :=
  AriscaCertWasmGuest.ariscaArm64WasmGuest_linked_fnSpec k_g k_h hc_g hc_h hu
/-- Closed arbitrary-`Host` AAPCS64 `Eventually` soundness for `arisca_certgen_cpp.wasm`. -/
theorem ariscaArm64WasmGuest_bytes_eventually [hh : Host] (k_g k_h : Nat) (hc_g :
    guestArm64CertScc.code.IsInfixAt Host.prog k_g) (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt
    Host.prog k_h) (hu : Host.LabelsUnique) (bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen
    spec : BitVec 64) (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 →
    Prop) {m : Mem 64} (haigLen : aigLen.toNat = aigBytes.length) (hmemPre : WasmMemInv true vmCtx
    memBase memLen memCap (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
    region workPtr workLen.toNat ⋆ R) m) (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hx0 : (s.regs.X0).toBitVec = bytesDescPtr) (hx1 : (s.regs.X1).toBitVec = vmCtx) (hx2 :
    (s.regs.X2).toBitVec = fuel) (hx3 : (s.regs.X3).toBitVec = workPtr) (hx4 : (s.regs.X4).toBitVec
    = workLen) (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0) (hmemS : s.dmem =⋆
    Eq m ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 (ariscaArm64WasmFullCert.bound
    "arisca_full_solve_and_check_bytes")) (ariscaArm64WasmFullCert.bound
    "arisca_full_solve_and_check_bytes") ⋆ Rext) : Eventually (step1 Host.exe) (fun st => st.pc = ra
    ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
    st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧ ∃ m',
    ((st.data.regs.getXReg .X0).toBitVec = 20#64 → spec.toNat ≤ 2 ∧ ∃ g, parseAig (toNatBytes
    aigBytes) = some g ∧ ariscaCircuitProp (spec.setWidth 32) g) ∧ (∃ memLen', memLen.toNat ≤
    memLen'.toNat ∧ WasmMemInv true vmCtx memBase memLen' memCap (arBytesDescMem bytesDescPtr
    aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
    (st.data.dmem =⋆ Eq m' ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
    (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
    (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext)) ⟨s, Labels.label
    "arisca_full_solve_and_check_bytes"⟩ :=
  AriscaCertWasmGuest.ariscaArm64WasmGuest_bytes_eventually k_g k_h hc_g hc_h hu bytesDescPtr vmCtx
    fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R haigLen hmemPre s ra
    Rext hx0 hx1 hx2 hx3 hx4 hra hsp hmemS
end

/-- info: 'LeanQbe.Claims.Arm64.Arisca.ariscaArm64_entry_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaArm64_entry_bound
/-- info: 'LeanQbe.Claims.Arm64.Arisca.module_fnspec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms module_fnspec
/-- info: 'LeanQbe.Claims.Arm64.Arisca.check_bytes_arm64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_bytes_arm64_correct
/-- info: 'LeanQbe.Claims.Arm64.Arisca.check_bytes_arm64_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_bytes_arm64_sound
/-- info: 'LeanQbe.Claims.Arm64.Arisca.check_bytes_arm64_unsigned_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_bytes_arm64_unsigned_mul
/-- info: 'LeanQbe.Claims.Arm64.Arisca.check_bytes_arm64_signed_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_bytes_arm64_signed_mul
/-- info: 'LeanQbe.Claims.Arm64.Arisca.arm64_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arm64_nonvacuous
/-- info: 'LeanQbe.Claims.Arm64.Arisca.arm64_accept_mul2_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arm64_accept_mul2_nonvacuous
/-- info: 'LeanQbe.Claims.Arm64.Arisca.ariscaArm64WasmFull_bounds_len' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaArm64WasmFull_bounds_len
/-- info: 'LeanQbe.Claims.Arm64.Arisca.ariscaArm64WasmFull_bytes_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaArm64WasmFull_bytes_bound_le
/-- info: 'LeanQbe.Claims.Arm64.Arisca.ariscaArm64WasmFull_linked_certScc_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaArm64WasmFull_linked_certScc_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.Arisca.ariscaArm64WasmFull_bytes_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaArm64WasmFull_bytes_eventually
/-- info: 'LeanQbe.Claims.Arm64.Arisca.ariscaArm64WasmGuest_stack_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaArm64WasmGuest_stack_bound
/-- info: 'LeanQbe.Claims.Arm64.Arisca.ariscaArm64WasmGuest_linked_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaArm64WasmGuest_linked_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.Arisca.ariscaArm64WasmGuest_bytes_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ariscaArm64WasmGuest_bytes_eventually
end LeanQbe.Claims.Arm64.Arisca
