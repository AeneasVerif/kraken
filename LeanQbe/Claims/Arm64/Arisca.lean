module
public import LeanQbe.T.Arm64.Arisca
public import LeanQbe.T.Arm64.AriscaCertWasmFull
/-!
# ARiSCA ART v1.5 & Track-1B WasmFull on AAPCS64 (`LeanQbe/Claims/Arm64/Arisca.lean`)

## Plain-English Claim
1. **`45`-fn C0 checker (`Arisca`)**: `ariscaArm64Cert` compiles `ariscaModule` (`0` externs, stack
   `672` B); `check_bytes_arm64_correct` proves `X0 = 20#64 → ∃ g, parseAig ... = some g ∧
   ariscaCircuitProp ... g` + `X19..X29`/`SP`/`Mem 64` framing on `[hh : Host]`; `arm64_nonvacuous`
   witnesses concrete termination + framing on `ariscaArm64Cert.host`.
2. **`47`-fn WasmFull host (`AriscaCertWasmFull`)**: Extends checker (`bounds.length = 47`, stack
   `≤ 32768`), proving `FnSpec` + Kraken `Eventually` for any `.acyc` Wasm guest (`stack ≤ 30720`).

## Trusted Definitions (TCB) & Explicit Non-Claims / Known Gaps (at `7b775244`)
* `parseAig`, `ariscaCircuitProp`, `WasmMemInv`, `decodeNormalizeAndLowerWasm`, Kraken (`Mem 64`).
* `arm64_nonvacuous` uses rejecting `nvArtBytes = [0,0,0,0]` (termination + framing only); WasmFull
  quantifies over `.acyc` guests (`arisca_certgen_cpp.wasm` checks are `#eval` IO guards); `std3`.
-/
set_option autoImplicit false
namespace LeanQbe.Claims.Arm64.Arisca
open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AriscaCert LeanQbe.T.Arm64.Arisca LeanQbe.T.Arm64.AriscaCertWasmFull
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Proofs.Full LeanQbe.T.Examples.Arisca.Proofs.CertBridge
open LeanQbe.T.Examples.Arisca.WasmFull
public section
section KeyDefinitions
/-- Target circuit property: `spec = 2#32` (`w`-bit miter) vs `0`/`1` (un/signed multiplier). -/
public theorem ariscaCircuitProp_def (spec : BitVec 32) (g : Aig) : ariscaCircuitProp spec g =
    if spec = 2#32 then g.outs.length % 2 = 0 ∧ 2 ≤ g.outs.length ∧ g.outs.length ≤ 256 ∧
      ∀ ρ : Nat → Bool, BitVec.ofNat (g.outs.length / 2) (outSlice g ρ 0 (g.outs.length / 2)) =
        BitVec.ofNat (g.outs.length / 2) (outSlice g ρ (g.outs.length / 2) (g.outs.length / 2))
    else (spec = 0#32 ∨ spec = 1#32) ∧ ∀ ρ : Nat → Bool, BitVec.ofNat g.outs.length (outWord g ρ)
      = BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ 0) *
        BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ (g.I / 2)) := rfl
/-- `WasmMemInv`: Wasm guest linear-memory SFI frame separated cleanly from host frame `R`. -/
public theorem wasmMemInv_def (hasMem : Bool) (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) : WasmMemInv hasMem vmCtx memBase memLen memCap R mem =
    if hasMem then memLen.toNat ≤ memCap.toNat ∧ (cell64 vmCtx memBase ⋆
      cell64 (vmCtx + 8#64) memLen ⋆ cell64 (vmCtx + 16#64) memCap ⋆
      region memBase memCap.toNat ⋆ R) mem else R mem := rfl
/-- `ariscaFullSolveAndCheckBytesSpec`: preserves host descriptor/AIG/scratch + `WasmMemInv`
(monotone `memLen ≤ memLen'`) and enforces `ret = 20#64 → spec ≤ 2 ∧ ariscaCircuitProp`. -/
public theorem ariscaFullSolveAndCheckBytesSpec_def (bytesDescPtr vmCtx fuel workPtr workLen :
    BitVec 64) (mem : Mem 64) (Q : Post [i64]) (X : XPost) : ariscaFullSolveAndCheckBytesSpec
    (bytesDescPtr, vmCtx, fuel, workPtr, workLen, ()) mem Q X ↔ ∃ (aigPtr aigLen spec : BitVec 64)
      (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      aigLen.toNat = aigBytes.length ∧
      let Rhost := arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R
      WasmMemInv true vmCtx memBase memLen memCap Rhost mem ∧ ∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 20#64 → spec.toNat ≤ 2 ∧ ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
          ariscaCircuitProp (spec.setWidth 32) g) → (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap Rhost m') → Q (ret, ()) m' := Iff.rfl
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
            armTarget.ArgsIn xs (armTarget.mach.data st) ∧
            armTarget.frameSpec.spEntry (armTarget.mach.getGpr (armTarget.mach.data st)
              armTarget.frame.sp) ∧
            ∃ (ra' : armTarget.mach.Addr) (n' : Nat) (F : Mem 64 → Prop), nX ≤ n' ∧
              n' + armTarget.frame.raBytes ≤ 2 ^ 64 ∧ armTarget.frameSpec.raReg
              (armTarget.mach.data st) ra' ∧ (armTarget.mach.mem (armTarget.mach.data st) =⋆
              Eq m' ⋆ armTarget.Entry (armTarget.mach.getGpr (armTarget.mach.data st)
              armTarget.frame.sp) ra' n' ⋆ F ⋆ R)))
        (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) := Iff.rfl
end KeyDefinitions

/-- Exact AAPCS64 stack bound (`672` bytes) for `"arisca_check_bytes"`. -/
theorem ariscaArm64_entry_bound : ariscaArm64Cert.bound "arisca_check_bytes" = 672 :=
  AriscaCert.ariscaArm64_entry_bound
/-- Whole-module `FnSpec` for all `45` functions in `ariscaModule` on arbitrary `[hh : Host]`. -/
theorem module_fnspec [hh : Host] (k₀ : Nat) (hc : ariscaArm64Cert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ ariscaModule.fns) : armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (ariscaEnv f.name f.as f.rs) (ariscaArm64Cert.bound f.name) 0 :=
  T.Arm64.Arisca.module_fnspec k₀ hc hu hf
/-- Closed arbitrary-host AAPCS64 soundness + framing for `arisca_check_bytes`. -/
theorem check_bytes_arm64_correct [hh : Host] (k₀ : Nat) (hc : ariscaArm64Cert.code.IsInfixAt
    Host.prog k₀) (hu : Host.LabelsUnique) (aig_ptr aig_len art_ptr art_len work_ptr work_len :
    BitVec 64) (aigBytes artBytes : List UInt8) (haig : aig_len.toNat = aigBytes.length)
    (hart : art_len.toNat = artBytes.length) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = aig_ptr) (hx1 : (s.regs.getXReg .X1).toBitVec = aig_len)
    (hx2 : (s.regs.getXReg .X2).toBitVec = art_ptr) (hx3 : (s.regs.getXReg .X3).toBitVec = art_len)
    (hx4 : (s.regs.getXReg .X4).toBitVec = work_ptr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = work_len) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0) (hmem : s.dmem =⋆ (bytes aig_ptr aigBytes ⋆ bytes art_ptr
      artBytes ⋆ region work_ptr work_len.toNat) ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
      (ariscaArm64Cert.bound "arisca_check_bytes")) (ariscaArm64Cert.bound "arisca_check_bytes") ⋆
      R) : Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ ((st.data.regs.getXReg .X0).toBitVec
      = 20#64 → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp
        (BitVec.ofNat 32 (wordAt artBytes 2)) g) ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24,
      .X25, .X26, .X27, .X28, .X29], st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP =
      s.regs.SP ∧ (st.data.dmem =⋆ (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆
        region work_ptr work_len.toNat) ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (ariscaArm64Cert.bound "arisca_check_bytes")) (ariscaArm64Cert.bound "arisca_check_bytes")
        ⋆ R)) ⟨s, Labels.label "arisca_check_bytes"⟩ :=
  T.Arm64.Arisca.check_bytes_arm64_correct k₀ hc hu aig_ptr aig_len art_ptr art_len work_ptr
    work_len aigBytes artBytes haig hart s ra R hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmem
/-- Concrete termination + `Mem 64` framing witness (`nvArtBytes = [0,0,0,0]` rejects). -/
theorem arm64_nonvacuous : letI : Host := ariscaHost
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ ((st.data.regs.getXReg .X0).toBitVec
      = 20#64 → ∃ g : Aig, parseAig (toNatBytes nvAigBytes) = some g ∧ ariscaCircuitProp
      (BitVec.ofNat 32 (wordAt nvArtBytes 2)) g) ∧ (st.data.dmem =⋆ (bytes ariscaNvAigPtr nvAigBytes
      ⋆ bytes ariscaNvArtPtr nvArtBytes ⋆ region ariscaNvWorkPtr ariscaNvWorkCap.toNat) ⋆ region
      (0x1000#64 - BitVec.ofNat 64 (ariscaArm64Cert.bound "arisca_check_bytes"))
      (ariscaArm64Cert.bound "arisca_check_bytes") ⋆ emp))
      ⟨ariscaNvState0, Labels.label "arisca_check_bytes"⟩ := T.Arm64.Arisca.arm64_nonvacuous
/-- `47`-function host cert (`45` checker + `2` wrappers) and stack bound `≤ 32768`. -/
theorem ariscaArm64WasmFull_bounds_len : ariscaArm64WasmFullCert.bounds.length = 47 :=
  AriscaCertWasmFull.ariscaArm64WasmFull_bounds_len
/-- Entry stack bound (`≤ 32768`) for `"arisca_full_solve_and_check_bytes"`. -/
theorem ariscaArm64WasmFull_bytes_bound_le :
    ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes" ≤ 32768 :=
  AriscaCertWasmFull.ariscaArm64WasmFull_bytes_bound_le
/-- Parametric `LinkedCertScc` `FnSpec` composition linking any `.acyc` Wasm guest cert. -/
theorem ariscaArm64WasmFull_linked_certScc_fnSpec [hh : Host] {maxBG : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg
    bs = .ok (wm, qm)) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) {wf : WFunc} (hwf : wf ∈ wm.funcs)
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
  AriscaCertWasmFull.ariscaArm64WasmFull_linked_certScc_fnSpec hdec hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound k_g k_h hc_g hc_h hu
/-- Closed Kraken `Eventually` theorem for `arisca_full_solve_and_check_bytes` over Wasm. -/
theorem ariscaArm64WasmFull_bytes_eventually [hh : Host] {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true) (hft : ((wm.types[wf.typeIdx]?).getD {}) =
      ⟨[.i32, .i32, .i32], [.i32]⟩) (guestChunks : List (Chunk armTarget armLegalTarget [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc) (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈
      qm.fns) (hchkExt : checkSccChunksExt [] guestChunks = true) (hcalls : checkChunksCalls [] []
      guestChunks = true) (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup) {cEntry : Chunk
      armTarget armLegalTarget [] 0} (hcEntry : cEntry ∈ guestChunks) (hfEntry : lowerFn wm wf ∈
      cEntry.fns) (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat) (hc_g : (sccChunksCode guestChunks).IsInfixAt Host.prog k_g) (hc_h :
      ariscaArm64WasmFullCert.code.IsInfixAt Host.prog k_h) (hu : Host.LabelsUnique)
    (bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length) (hmemPre : WasmMemInv true vmCtx memBase memLen
      memCap (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr aigBytes ⋆
      region workPtr workLen.toNat ⋆ R) m) (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = bytesDescPtr) (hx1 : (s.regs.getXReg .X1).toBitVec =
      vmCtx) (hx2 : (s.regs.getXReg .X2).toBitVec = fuel) (hx3 : (s.regs.getXReg .X3).toBitVec =
      workPtr) (hx4 : (s.regs.getXReg .X4).toBitVec = workLen) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0) (hmemS : s.dmem =⋆ Eq m ⋆ region (s.regs.SP.toBitVec -
      BitVec.ofNat 64 (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
      (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23,
      .X24, .X25, .X26, .X27, .X28, .X29], st.data.regs.getXReg r = s.regs.getXReg r) ∧
      st.data.regs.SP = s.regs.SP ∧ ∃ m', ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
        spec.toNat ≤ 2 ∧ ∃ g, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp
        (spec.setWidth 32) g) ∧ (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧ WasmMemInv true vmCtx
        memBase memLen' memCap (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆ bytes aigPtr
        aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧ (st.data.dmem =⋆ Eq m' ⋆ region
        (s.regs.SP.toBitVec - BitVec.ofNat 64 (ariscaArm64WasmFullCert.bound
        "arisca_full_solve_and_check_bytes")) (ariscaArm64WasmFullCert.bound
        "arisca_full_solve_and_check_bytes") ⋆ Rext)) ⟨s, Labels.label
        "arisca_full_solve_and_check_bytes"⟩ :=
  AriscaCertWasmFull.ariscaArm64WasmFull_bytes_eventually hdec hwf hname hmem hft guestChunks hacyc
    hsub hchkExt hcalls hnd hcEntry hfEntry hbound k_g k_h hc_g hc_h hu bytesDescPtr vmCtx fuel
    workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R haigLen hmemPre s ra Rext
    hx0 hx1 hx2 hx3 hx4 hra hsp hmemS
end

#print axioms LeanQbe.Claims.Arm64.Arisca.ariscaCircuitProp_def
#print axioms LeanQbe.Claims.Arm64.Arisca.wasmMemInv_def
#print axioms LeanQbe.Claims.Arm64.Arisca.ariscaFullSolveAndCheckBytesSpec_def
#print axioms LeanQbe.Claims.Arm64.Arisca.armFnSpec_def
#print axioms LeanQbe.Claims.Arm64.Arisca.ariscaArm64_entry_bound
#print axioms LeanQbe.Claims.Arm64.Arisca.module_fnspec
#print axioms LeanQbe.Claims.Arm64.Arisca.check_bytes_arm64_correct
#print axioms LeanQbe.Claims.Arm64.Arisca.arm64_nonvacuous
#print axioms LeanQbe.Claims.Arm64.Arisca.ariscaArm64WasmFull_bounds_len
#print axioms LeanQbe.Claims.Arm64.Arisca.ariscaArm64WasmFull_bytes_bound_le
#print axioms LeanQbe.Claims.Arm64.Arisca.ariscaArm64WasmFull_linked_certScc_fnSpec
#print axioms LeanQbe.Claims.Arm64.Arisca.ariscaArm64WasmFull_bytes_eventually
end LeanQbe.Claims.Arm64.Arisca
