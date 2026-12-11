module

public import LeanQbe.T.Arm64.AsmV2.NativeBridge
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Arm64.Examples.NativeLratBytes

/-!
# AArch64 External-ISA Assembler & Native Execution Bridge (`LeanQbe/Claims/Arm64/AsmV2.lean`)

**Assurance Level:** **Assembly** (vendor-ISA-grounded encoder/decoder against `148` official Arm
`ISA_A64_xml` `<regdiagram>` rows via `ArmXmlKrakenDecodeRel` and `CodeBlobRefinesProg`, lifted
onto host-free byte-fetching `stepB` / `ByteSteps` semantics `Arm64.Native.byteSem` and
`LeanQbe.T.Native.{Spec,Portable}`).

## Plain-English Claim
1. `assembleArm64CodeImage_spec` & `arm64V2HostOfBuild_loaded`: Relocation-free assembly of any
   AArch64 `Program` produces a validated `CodeImage` and `Arm64V2CodeLoaded ArmXmlKrakenDecodeRel`
   (FNV-1a digest verified, `< 2^64` mapped at `baseAddr`, `CodeBlobRefinesProg` against `148`
   official Arm `ISA_A64_xml` rows, deduplicated 8B-aligned literal pool, zero ELF parsing, zero
   handwritten `Decode.lean`). The decode relation is taken at the load address with the layout's
   label offsets and the pool offsets of the image, and every pool offset names eight image bytes
   holding its constant (`Arm64PoolSound`), so a literal-pool load is tied to the loaded bytes.
2. `arm64V2_hostSpec_of_fnSpec`, `arm64V2_linkedCert_native_spec`, &
   `arm64V2_linkedCertScc_native_spec`: Zero-reproof composition lifting any closed AArch64
   `LinkedCert` or `LinkedCertScc` directly onto operational `CodeImage.Spec` under
   `arm64V2HostNativeSem ArmXmlKrakenDecodeRel` (`wp_mono`, `wp_sound`, per-input `wp_total`
   against `Arm64Steps`), which lifts to host-free `Arm64.Native.byteSem` via
   `spec_byteSem_of_pinned`.
3. **Closed End-to-End Workload (`LratBytes`, `0` `hbuild`, host-free `byteSem`):**
   `lratArm64_spec`, `lratArm64_returns_accept` (RUP+del `1#64`), `lratArm64_returns_rat_accept`
   (non-RUP RAT `1#64`), `lratArm64_returns_reject` (`0#64`), `lratArm64_consistent`, and
   `lratProc_arm64_returns_rat_accept` deliver a closed `Realization byteSem lratUnit`
   (`lratReal`, zero build hypotheses, no `host` parameter, `abiClean` enforced at realization),
   supporting full Binary LRAT (`RUP + RAT + deletion`).

## Trusted Definitions (TCB)
* `ArmXmlSpec` (`148` official Arm `ISA_A64_xml` rows), `ArmMatchesKraken`,
  `ArmXmlKrakenDecodeRel`, `Arm64PoolSound`, `arm64EvalWord`, `Arm64V2CodeLoaded`,
  `CodeBlobRefinesProg`, `CodeImage`, `NativeAbi`, `NativeDom`, `NativeSem`, `QbeUnit`,
  `QbeCallSpec`, `NativeProc`, `Realization`, `byteSem` (`stepB` / `ByteSteps`), `abiClean`,
  `Arm64ConformingCall`, `Arm64ReturnPost`, `parseDimacs`, `Formula.Unsat`.

## Explicit Non-Claims / Known Gaps
* **Assumption A1 (`CPU = byteSem`):** Physical CPU execution from `img.text` is modeled by
  `Arm64.Native.byteSem` (`stepB`: fetch 4-byte LE word, decode by the `148` official Arm XML
  rows, execute via Kraken `Instr.interp`). `abiClean` statically rules out unmodeled `x18`
  writes and `d8–d15`/raw data directives at realization.
* **External OS / Runtime TCB**: `CodeImage` is relocation-free and non-ELF with an inline
  readable literal pool in `.text` (not XOM); OS `mmap`/`mprotect`, W^X enforcement, icache
  invalidation, C ABI FFI shims, toolchain, and microarchitecture/hardware sit outside the formal
  TCB.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.AsmV2

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open Kraken (Labels)
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Native LeanQbe.T.LinkRec
open LeanQbe.T.Arm64.Native LeanQbe.T.Arm64.Examples.NativeLratBytes
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes

public section

section KeyDefinitions

/-- External-ISA AArch64 instruction decode relation grounded in `148` official Arm
`ISA_A64_xml` `<regdiagram>` rows (`ArmXmlKrakenDecodeRel`), at load address `baseAddr`, with the
layout's image-relative label offsets `labelsNat` and literal-pool offsets `poolAddr`. -/
public theorem ArmXmlKrakenDecodeRel_def (baseAddr : Int64) (labelsNat : String → Option Nat)
    (poolAddr : UInt64 → Option Nat) (bs : List UInt8) (sz : Nat) (ins : _root_.Instr)
    (pc : Int64) (labels : Kraken.Label → Int64) :
    ArmXmlKrakenDecodeRel baseAddr labelsNat poolAddr bs sz ins pc labels ↔
      sz = 4 ∧
      ∃ (w : BitVec 32) (dec : ArmXmlDecoded) (pcOff : Nat),
        armDecodeWordList bs = some w ∧ decodeWord w = some dec ∧
        pc = baseAddr + Int64.ofNat pcOff ∧
        (∀ sym off, labelsNat sym = some off → labels sym = baseAddr + Int64.ofNat off) ∧
        ArmMatchesKraken dec ins pcOff labelsNat poolAddr := Iff.rfl

/-- Host-loading invariant connecting `CodeImage` directly to `CodeBlobRefinesProg`: one label
table and one literal-pool table serve the whole image, and every pool offset names eight image
bytes holding its constant. -/
public theorem Arm64V2CodeLoaded_def (DecodeRel : Arm64V2DecodeRel)
    (img : CodeImage) (baseAddr : Int64) (h : _root_.Host) :
    Arm64V2CodeLoaded DecodeRel img baseAddr h ↔
      img.arch = .aarch64 ∧
      (LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64 img.text).verifyDigest = true ∧
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      h.layout.start = baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      (∃ (labelsNat : String → Option Nat) (poolAddr : UInt64 → Option Nat),
        (∀ v a, poolAddr v = some a → a + 8 ≤ img.text.size ∧ readU64LE img.text a = v) ∧
        CodeBlobRefinesProg (DecodeRel baseAddr labelsNat poolAddr) 4 arm64EvalWord arm64LabelsOf
          h.prog h.layout.toSpec (LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64 img.text)) ∧
      ∀ e ∈ img.entries,
        ∃ k : Nat, h.prog[k]? = some (.label e.1) ∧
          Kraken.Executable.sizeBefore h.exe k = e.2 ∧
          (letI := h; Labels.label! e.1 = baseAddr + Int64.ofNat e.2) :=
  ⟨fun p => ⟨p.1, p.2, p.3, p.4, p.5, p.6, p.7⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Operational AAPCS64 AArch64 `mayReturn` trace semantics of `arm64V2HostNativeSem`: the run
starts in `img` loaded at `baseAddr` as the directives of `hostOf baseAddr`. -/
public theorem arm64V2HostNativeSem_mayReturn_def (DecodeRel : Arm64V2DecodeRel)
    (hostOf : Int64 → _root_.Host) (maxStack : Nat)
    (img : CodeImage) (entry : String) (abi : NativeAbi) (ins : NativeInputs) (obs : NativeObs) :
    (arm64V2HostNativeSem DecodeRel hostOf maxStack).mayReturn img entry abi ins obs ↔
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        Arm64V2CodeLoaded DecodeRel img baseAddr (hostOf baseAddr) ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R ∧
        Arm64Steps (hostOf baseAddr) ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
        st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = obs.rc ∧
        ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs := Iff.rfl

/-- Operational host-free byte-fetching `mayReturn` trace semantics of `Arm64.Native.byteSem`
(fetch 4-byte word from `img.text`, decode by the `148` Arm XML rows, step by Kraken). -/
public theorem byteSem_mayReturn_def (img : CodeImage) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (obs : NativeObs) :
    byteSem.mayReturn img entry abi ins obs ↔
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        img.text.size < 2 ^ 63 ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
        ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
        st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = obs.rc ∧
        ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs := Iff.rfl

/-- LRAT-bytes soundness postcondition: returns `0`/`1`, and `1` certifies CNF unsat. -/
public theorem lratPost_def (ins : NativeInputs) (obs : NativeObs) :
    lratPost ins obs ↔
      (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
      (obs.rc = 1#64 → (h : 0 < ins.size) →
        ∃ cnf, parseDimacs ins[0] = some cnf ∧ cnf.Unsat) :=
  Iff.rfl

end KeyDefinitions

/-- Validated non-ELF `CodeImage` construction from `Arm64/AsmV2` (`148` Arm XML rows). -/
public theorem assembleArm64CodeImage_spec (choices : Arm64.AsmV2.RelaxChoices)
    (globals : List String)
    (dirs : _root_.Program) (img : CodeImage)
    (h : assembleArm64CodeImage choices globals dirs = .ok img) :
    ∃ (ablob : Arm64CodeBlob),
      assembleArm64 dirs choices = .ok ablob ∧
      ablob.bytes = img.text ∧
      img.arch = .aarch64 ∧ 0 < img.text.size ∧ img.text.size < 2 ^ 63 ∧
      (∀ e ∈ img.entries, lookupLabel ablob.labels e.1 = some e.2) ∧
      ∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off < img.text.size :=
  NativeBridge.assembleArm64CodeImage_spec choices globals dirs img h

/-- Every `assembleArm64CodeImage` build satisfies `Arm64V2CodeLoaded ArmXmlKrakenDecodeRel`. -/
public theorem arm64V2HostOfBuild_loaded (choices : Arm64.AsmV2.RelaxChoices)
    (globals : List String)
    (dirs : _root_.Program) (img : CodeImage)
    (hbuild : assembleArm64CodeImage choices globals dirs = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := arm64V2HostOfBuild choices globals dirs img hbuild baseAddr
    let ablob := (assembleArm64CodeImage_spec choices globals dirs img hbuild).choose
    h.prog = arm64AssembledProg choices dirs ablob ∧
    h.layout.toSpec = mkArm64V2Layout baseAddr ∧
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h :=
  NativeBridge.arm64V2HostOfBuild_loaded choices globals dirs img hbuild baseAddr hfit

/-- Generic AAPCS64 `FnSpec` lifting onto domain-gated operational `CodeImage.Spec`. -/
public theorem arm64V2_hostSpec_of_fnSpec
    {DecodeRel : Arm64V2DecodeRel} {hostOf : Int64 → _root_.Host}
    {maxStack : Nat} {img : CodeImage} {domOk : NativeDom} {entry : String} {abi : NativeAbi}
    {as : List Ty} {spec : Spec as [i64]} {bound nX : Nat} {Q : NativePost}
    (hwf : img.WellFormed (arm64V2HostNativeSem DecodeRel hostOf maxStack) entry abi)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hbound : bound ≤ maxStack) (hM : maxStack < 2 ^ 64)
    (hconfEx : Arm64V2HostConfEx img entry abi domOk maxStack)
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      Arm64V2CodeLoaded DecodeRel img baseAddr (hostOf baseAddr) ∧
      armTarget.FnSpec (hostOf baseAddr) entry spec bound nX)
    (hpre : ∀ baseAddr ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
      Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val as, armTarget.ArgsIn args s ∧
          spec args m (fun rets m' => ∃ rc outs, rets = (rc, ()) ∧
            ArenaReadsOuts m' scrBufs abi.outs outs ∧ Q ins ⟨rc, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec (arm64V2HostNativeSem DecodeRel hostOf maxStack) domOk entry abi Q :=
  NativeBridge.arm64V2_hostSpec_of_fnSpec hwf hdomAbi hbound hM hconfEx hloadAll hpre

/-- Zero-reproof composition lifting any closed AArch64 `LinkedCert` onto `CodeImage.Spec`
grounded directly in `ArmXmlKrakenDecodeRel`. -/
public theorem arm64V2_linkedCert_native_spec
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean mod [] [] nX maxBound)
    {globals : List String} {img : CodeImage}
    (hbuild : assembleArm64CodeImage {} globals cert.code = .ok img)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwfFns : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns) (hg : f.name ∈ globals)
    {maxStack : Nat} (hbound : cert.bound f.name ≤ maxStack) (hM : maxStack < 2 ^ 64)
    {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    (hscrWf : abi.scratchWellFormed = true)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hconfEx : Arm64V2HostConfEx img f.name abi domOk maxStack)
    (hleg : armLegalTarget.legalSig f.rs = [i64])
    (hpre : ∀ baseAddr ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
      Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra (cert.bound f.name) R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val (armLegalTarget.legalSig f.as), armTarget.ArgsIn args s ∧
          legalEnv armLegalTarget (Env.ofModule mod Γ) f.name
            (armLegalTarget.legalSig f.as) (armLegalTarget.legalSig f.rs)
            args m (fun rets m' => ∃ (rv : BitVec 64) (outs : NativeOutputs),
              rets = (hleg ▸ (rv, ()) : Tup Val (armLegalTarget.legalSig f.rs)) ∧
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ Q ins ⟨rv, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec (arm64V2HostNativeSem ArmXmlKrakenDecodeRel
        (arm64V2HostOfBuild {} globals cert.code img hbuild) maxStack)
      domOk f.name abi Q :=
  NativeBridge.arm64V2_linkedCert_native_spec cert hbuild Γ hacyc hwfFns hwp hf hg hbound hM
    hscrWf hdomAbi hconfEx hleg hpre

/-- Zero-reproof composition lifting any closed AArch64 `LinkedCertScc` onto `CodeImage.Spec`
grounded directly in `ArmXmlKrakenDecodeRel`. -/
public theorem arm64V2_linkedCertScc_native_spec
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean mod [] [] nX maxBound [])
    {globals : List String} {img : CodeImage}
    (hbuild : assembleArm64CodeImage {} globals cert.code = .ok img)
    (hwfFns : ∀ f ∈ mod.fns, f.Wf)
    {f : Fn} (hf : f ∈ mod.fns) (hg : f.name ∈ globals)
    {maxStack : Nat} (hbound : cert.bound f.name ≤ maxStack) (hM : maxStack < 2 ^ 64)
    {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    (hscrWf : abi.scratchWellFormed = true)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hconfEx : Arm64V2HostConfEx img f.name abi domOk maxStack)
    (hleg : armLegalTarget.legalSig f.rs = [i64])
    (hpre : ∀ baseAddr ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
      Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra (cert.bound f.name) R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val (armLegalTarget.legalSig f.as), armTarget.ArgsIn args s ∧
          legalEnv armLegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False))) f.name
            (armLegalTarget.legalSig f.as) (armLegalTarget.legalSig f.rs)
            args m (fun rets m' => ∃ (rv : BitVec 64) (outs : NativeOutputs),
              rets = (hleg ▸ (rv, ()) : Tup Val (armLegalTarget.legalSig f.rs)) ∧
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ Q ins ⟨rv, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec (arm64V2HostNativeSem ArmXmlKrakenDecodeRel
        (arm64V2HostOfBuild {} globals cert.code img hbuild) maxStack)
      domOk f.name abi Q :=
  NativeBridge.arm64V2_linkedCertScc_native_spec cert hbuild hwfFns hf hg hbound hM
    hscrWf hdomAbi hconfEx hleg hpre

/-- Closed host-free domain-gated `CodeImage.Spec` (`byteSem`) for AArch64 `lrat_check_bytes`
(`0` `hbuild`, `abiClean` checked). -/
public theorem lratArm64_spec (workLen : Nat := 512) :
    lratImg.image.Spec byteSem (lratDom workLen) "lrat_check_bytes"
      (lratAbi workLen) lratPost :=
  LeanQbe.T.Arm64.Examples.NativeLratBytes.lratArm64_spec workLen

/-- Closed host-free operational `ByteSteps` `Returns` witness for accepting RUP+del
(`X0 = 1#64`). -/
public theorem lratArm64_returns_accept :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratAcceptBytes] { rc := 1#64 } :=
  LeanQbe.T.Arm64.Examples.NativeLratBytes.lratArm64_returns_accept

/-- Closed host-free operational `ByteSteps` `Returns` witness for accepting non-RUP RAT
(`X0 = 1#64`). -/
public theorem lratArm64_returns_rat_accept :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  LeanQbe.T.Arm64.Examples.NativeLratBytes.lratArm64_returns_rat_accept

/-- Closed host-free operational `ByteSteps` `Returns` witness for rejecting LRAT (`X0 = 0#64`). -/
public theorem lratArm64_returns_reject :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratRejectBytes] { rc := 0#64 } :=
  LeanQbe.T.Arm64.Examples.NativeLratBytes.lratArm64_returns_reject

/-- Consistency: no contract of `lrat_check_bytes` is vacuous on admitted inputs (`<= std3`). -/
public theorem lratArm64_consistent :
    ¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False) :=
  LeanQbe.T.Arm64.Examples.NativeLratBytes.lratArm64_consistent

/-- Closed arch-free `NativeProc.Returns` witness lifted from the AArch64 realization. -/
public theorem lratProc_arm64_returns_rat_accept :
    (lratProc 1024).Returns #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  LeanQbe.T.Arm64.Examples.NativeLratBytes.lratProc_arm64_returns_rat_accept

end

/-- info: 'LeanQbe.Claims.Arm64.AsmV2.ArmXmlKrakenDecodeRel_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.ArmXmlKrakenDecodeRel_def
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.Arm64V2CodeLoaded_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.Arm64V2CodeLoaded_def
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.arm64V2HostNativeSem_mayReturn_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.arm64V2HostNativeSem_mayReturn_def
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.byteSem_mayReturn_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.byteSem_mayReturn_def
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.lratPost_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.lratPost_def
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.assembleArm64CodeImage_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.assembleArm64CodeImage_spec
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.arm64V2HostOfBuild_loaded'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.arm64V2HostOfBuild_loaded
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.arm64V2_hostSpec_of_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.arm64V2_hostSpec_of_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.arm64V2_linkedCert_native_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.arm64V2_linkedCert_native_spec
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.arm64V2_linkedCertScc_native_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.arm64V2_linkedCertScc_native_spec
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.lratArm64_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.lratArm64_spec
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.lratArm64_returns_accept'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.lratArm64_returns_accept
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.lratArm64_returns_rat_accept'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.lratArm64_returns_rat_accept
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.lratArm64_returns_reject'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.lratArm64_returns_reject
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.lratArm64_consistent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.lratArm64_consistent
/-- info: 'LeanQbe.Claims.Arm64.AsmV2.lratProc_arm64_returns_rat_accept'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmV2.lratProc_arm64_returns_rat_accept

end LeanQbe.Claims.Arm64.AsmV2
