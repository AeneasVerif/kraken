module

public import LeanQbe.T.Amd64.AsmV2.NativeBridge
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Amd64.Examples.NativeLratBytes

/-!
# x86-64 External-ISA Assembler & Native Execution Bridge (`LeanQbe/Claims/X64/AsmV2.lean`)

**Assurance Level:** **Assembly** (vendor-ISA-grounded encoder/decoder against `292` verbatim
Intel XED blocks via `XedKrakenDecodeRel` and `CodeBlobRefinesProg`, lifted onto host-free
byte-fetching `stepB` / `ByteSteps` semantics `Amd64.Native.byteSem` &
`LeanQbe.T.Native.{Spec,Portable}`).

## Plain-English Claim
1. `assembleX64CodeImage_spec` & `x64V2HostOfBuild_loaded`: Relocation-free assembly of any
   x86-64 `Program` produces a validated `CodeImage` and `X64V2CodeLoaded XedKrakenDecodeRel`
   (FNV-1a digest verified, `< 2^64` mapped at `baseAddr`, `CodeBlobRefinesProg` against
   `292` verbatim Intel XED blocks, zero ELF parsing, zero handwritten `Decode.lean`).
2. `x64V2_hostSpec_of_fnSpec`, `x64V2_linkedCert_native_spec`, &
   `x64V2_linkedCertScc_native_spec`: Zero-reproof composition lifting any closed x86-64
   `LinkedCert` or `LinkedCertScc` directly onto operational `CodeImage.Spec` under
   `x64V2HostNativeSem XedKrakenDecodeRel` (`wp_mono`, `wp_sound`, per-input `wp_total` against
   `X64Steps`), which lifts to host-free `Amd64.Native.byteSem` via `spec_byteSem_of_pinned`.
3. **Closed End-to-End Workload (`LratBytes`, `0` `hbuild`, host-free `byteSem`):**
   `lratX64_spec`, `lratX64_returns_accept` (RUP+del `1#64`), `lratX64_returns_rat_accept`
   (non-RUP RAT `1#64`), `lratX64_returns_reject` (`0#64`), `lratX64_consistent`, and
   `lratProc_x64_returns_rat_accept` deliver a closed `Realization byteSem lratUnit`
   (`lratReal`, zero build hypotheses, no `host` parameter, `abiClean` enforced at realization).

## Trusted Definitions (TCB)
* `XedSpec` (`292` verbatim Intel XED blocks), `XedMatchesKraken`, `XedKrakenDecodeRel`,
  `CodeBlobRefinesProg`, `CodeImage`, `NativeAbi`, `NativeDom`, `NativeSem`, `QbeUnit`,
  `QbeCallSpec`, `NativeProc`, `Realization`, `byteSem` (`stepB` / `ByteSteps`), `abiClean`,
  `X64ConformingCall`, `X64ReturnPost`, `parseDimacs`, `Formula.Unsat`.

## Explicit Non-Claims / Known Gaps
* **Assumption A1 (`CPU = byteSem`, `CPUID.LZCNT = 1`, `CPUID.BMI1 = 1`):** Physical CPU execution
  from `img.text` is modeled by `Amd64.Native.byteSem` (`stepB`: fetch up to 15 bytes, decode by
  the `297` verbatim Intel XED blocks assuming `CPUID.LZCNT = 1` and `CPUID.BMI1` / `TZCNT = 1` so
  `F3 0F BD` / `F3 0F BC` execute `LZCNT` / `TZCNT` rather than `BSR` / `BSF`, and execute via
  Kraken `Instr.interp`). `abiClean` statically rules out unmodeled `DF`/`MXCSR`/raw data
  directives at realization.
* **External OS / Runtime TCB**: `CodeImage` is relocation-free and non-ELF; OS memory mapping
  (`mmap`/`mprotect`), W^X enforcement, C ABI FFI shims, toolchain, and microarchitecture/hardware
  execution sit outside the formal TCB.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.AsmV2

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Native LeanQbe.T.LinkRec
open LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.Examples.NativeLratBytes
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes

public section

section KeyDefinitions

/-- External-ISA x86-64 instruction decode relation grounded in `292` verbatim Intel XED
blocks (`XedKrakenDecodeRel`). -/
public theorem XedKrakenDecodeRel_def (bs : List UInt8) (sz : Nat) (inst : Kraken.X64.Instr)
    (pc : Int64) (labels : Kraken.Label → Int64) :
    XedKrakenDecodeRel bs sz inst pc labels ↔
      ∃ x : XedDecodedInst,
        XedDecodes (ByteArray.mk bs.toArray) x ∧ XedMatchesKraken x inst pc sz labels := Iff.rfl

/-- Host-loading invariant connecting `CodeImage` directly to `CodeBlobRefinesProg`. -/
public theorem X64V2CodeLoaded_def (DecodeRel : LeanQbe.T.Asm.DecodeRelType Kraken.X64.Instr)
    (img : CodeImage) (baseAddr : Int64) (h : _root_.Host) :
    X64V2CodeLoaded DecodeRel img baseAddr h ↔
      img.arch = .x86_64 ∧
      (LeanQbe.T.Asm.CodeBlob.mkChecked .x86_64 img.text).verifyDigest = true ∧
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      h.layout.start = baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeBlobRefinesProg DecodeRel 15 evalWordBytesX64 x64LabelsOf
        h.prog h.layout.toSpec (LeanQbe.T.Asm.CodeBlob.mkChecked .x86_64 img.text) ∧
      ∀ e ∈ img.entries,
        ∃ k : Nat, h.prog[k]? = some (.label e.1) ∧
          Kraken.Executable.sizeBefore h.exe k = e.2 ∧
          (letI := h; Labels.label! e.1 = baseAddr + Int64.ofNat e.2) :=
  ⟨fun p => ⟨p.1, p.2, p.3, p.4, p.5, p.6, p.7⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Operational SysV x86-64 `mayReturn` trace semantics of `x64V2HostNativeSem`. -/
public theorem x64V2HostNativeSem_mayReturn_def
    (DecodeRel : LeanQbe.T.Asm.DecodeRelType Kraken.X64.Instr)
    (hostOf : Int64 → _root_.Host) (maxStack : Nat)
    (img : CodeImage) (entry : String) (abi : NativeAbi) (ins : NativeInputs) (obs : NativeObs) :
    (x64V2HostNativeSem DecodeRel hostOf maxStack).mayReturn img entry abi ins obs ↔
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        X64V2CodeLoaded DecodeRel img baseAddr (hostOf baseAddr) ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R ∧
        X64Steps (hostOf baseAddr) ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
        st'.pc = ra ∧ st'.data.regs.get64 .rax = obs.rc ∧
        ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs := Iff.rfl

/-- Operational host-free byte-fetching `mayReturn` trace semantics of `Amd64.Native.byteSem`
(fetch up to 15 bytes from `img.text`, decode by the `292` Intel XED blocks, step by Kraken). -/
public theorem byteSem_mayReturn_def (img : CodeImage) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (obs : NativeObs) :
    byteSem.mayReturn img entry abi ins obs ↔
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        img.text.size < 2 ^ 63 ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
        ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
        st'.pc = ra ∧ st'.data.regs.get64 .rax = obs.rc ∧
        ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs := Iff.rfl

/-- LRAT-bytes soundness postcondition: returns `0`/`1`, and `1` certifies CNF unsat. -/
public theorem lratPost_def (ins : NativeInputs) (obs : NativeObs) :
    lratPost ins obs ↔
      (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
      (obs.rc = 1#64 → (h : 0 < ins.size) →
        ∃ cnf, parseDimacs ins[0] = some cnf ∧ cnf.Unsat) :=
  Iff.rfl

end KeyDefinitions

/-- Validated non-ELF `CodeImage` construction from `Amd64/AsmV2` (`292` XED blocks). -/
public theorem assembleX64CodeImage_spec (rc : RelaxChoices) (globals : List String)
    (prog : Kraken.X64.Program) (img : CodeImage)
    (h : assembleX64CodeImage rc globals prog = .ok img) :
    ∃ (blob : LeanQbe.T.Asm.CodeBlob) (lbls : Std.HashMap String Nat) (totalSz : Nat),
      rc.alignLoopHeaders = false ∧
      assembleX64With rc prog none = .ok blob ∧
      pass1Layout rc prog = .ok (lbls, totalSz) ∧
      blob = LeanQbe.T.Asm.CodeBlob.mkChecked .x86_64 img.text ∧
      img.arch = .x86_64 ∧ 0 < img.text.size ∧ img.text.size < 2 ^ 63 ∧
      (∀ e ∈ img.entries, lbls[e.1]? = some e.2) ∧
      ∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off < img.text.size :=
  NativeBridge.assembleX64CodeImage_spec rc globals prog img h

/-- Every `assembleX64CodeImage` build satisfies `X64V2CodeLoaded XedKrakenDecodeRel`. -/
public theorem x64V2HostOfBuild_loaded (rc : RelaxChoices) (globals : List String)
    (prog : Kraken.X64.Program) (img : CodeImage)
    (hbuild : assembleX64CodeImage rc globals prog = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := x64V2HostOfBuild rc globals prog img hbuild baseAddr
    h.prog = prog ∧ h.layout.toSpec = mkX64V2Layout rc prog baseAddr ∧
    X64V2CodeLoaded XedKrakenDecodeRel img baseAddr h :=
  NativeBridge.x64V2HostOfBuild_loaded rc globals prog img hbuild baseAddr hfit

/-- Generic SysV x86-64 `FnSpec` lifting onto domain-gated operational `CodeImage.Spec`. -/
public theorem x64V2_hostSpec_of_fnSpec
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType Kraken.X64.Instr} {hostOf : Int64 → _root_.Host}
    {maxStack : Nat} {img : CodeImage} {domOk : NativeDom} {entry : String} {abi : NativeAbi}
    {as : List Ty} {spec : Spec as [i64]} {bound nX : Nat} {Q : NativePost}
    (hwf : img.WellFormed (x64V2HostNativeSem DecodeRel hostOf maxStack) entry abi)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hbound : bound ≤ maxStack) (hM : maxStack < 2 ^ 64)
    (hconfEx : X64V2HostConfEx img entry abi domOk maxStack)
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      X64V2CodeLoaded DecodeRel img baseAddr (hostOf baseAddr) ∧
      x64Target.FnSpec (hostOf baseAddr) entry spec bound nX)
    (hpre : ∀ baseAddr ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val as, x64Target.ArgsIn args s ∧
          spec args m (fun rets m' => ∃ rc outs, rets = (rc, ()) ∧
            ArenaReadsOuts m' scrBufs abi.outs outs ∧ Q ins ⟨rc, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec (x64V2HostNativeSem DecodeRel hostOf maxStack) domOk entry abi Q :=
  NativeBridge.x64V2_hostSpec_of_fnSpec hwf hdomAbi hbound hM hconfEx hloadAll hpre

/-- Zero-reproof composition lifting any closed x86-64 `LinkedCert` onto `CodeImage.Spec`
grounded directly in `XedKrakenDecodeRel`. -/
public theorem x64V2_linkedCert_native_spec
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {rc : RelaxChoices} {globals : List String} {img : CodeImage}
    (hbuild : assembleX64CodeImage rc globals cert.code = .ok img)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwfFns : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns) (hg : f.name ∈ globals)
    {maxStack : Nat} (hbound : cert.bound f.name ≤ maxStack) (hM : maxStack < 2 ^ 64)
    {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    (hscrWf : abi.scratchWellFormed = true)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hconfEx : X64V2HostConfEx img f.name abi domOk maxStack)
    (hleg : x64LegalTarget.legalSig f.rs = [i64])
    (hpre : ∀ baseAddr ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra (cert.bound f.name) R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val (x64LegalTarget.legalSig f.as), x64Target.ArgsIn args s ∧
          legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs)
            args m (fun rets m' => ∃ (rv : BitVec 64) (outs : NativeOutputs),
              rets = (hleg ▸ (rv, ()) : Tup Val (x64LegalTarget.legalSig f.rs)) ∧
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ Q ins ⟨rv, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec (x64V2HostNativeSem XedKrakenDecodeRel
        (x64V2HostOfBuild rc globals cert.code img hbuild) maxStack)
      domOk f.name abi Q :=
  NativeBridge.x64V2_linkedCert_native_spec cert hbuild Γ hacyc hwfFns hwp hf hg hbound hM
    hscrWf hdomAbi hconfEx hleg hpre

/-- Zero-reproof composition lifting any closed x86-64 `LinkedCertScc` onto `CodeImage.Spec`
grounded directly in `XedKrakenDecodeRel`. -/
public theorem x64V2_linkedCertScc_native_spec
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {rc : RelaxChoices} {globals : List String} {img : CodeImage}
    (hbuild : assembleX64CodeImage rc globals cert.code = .ok img)
    (hwfFns : ∀ f ∈ mod.fns, f.Wf)
    {f : Fn} (hf : f ∈ mod.fns) (hg : f.name ∈ globals)
    {maxStack : Nat} (hbound : cert.bound f.name ≤ maxStack) (hM : maxStack < 2 ^ 64)
    {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    (hscrWf : abi.scratchWellFormed = true)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hconfEx : X64V2HostConfEx img f.name abi domOk maxStack)
    (hleg : x64LegalTarget.legalSig f.rs = [i64])
    (hpre : ∀ baseAddr ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra (cert.bound f.name) R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val (x64LegalTarget.legalSig f.as), x64Target.ArgsIn args s ∧
          legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False))) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs)
            args m (fun rets m' => ∃ (rv : BitVec 64) (outs : NativeOutputs),
              rets = (hleg ▸ (rv, ()) : Tup Val (x64LegalTarget.legalSig f.rs)) ∧
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ Q ins ⟨rv, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec (x64V2HostNativeSem XedKrakenDecodeRel
        (x64V2HostOfBuild rc globals cert.code img hbuild) maxStack)
      domOk f.name abi Q :=
  NativeBridge.x64V2_linkedCertScc_native_spec cert hbuild hwfFns hf hg hbound hM
    hscrWf hdomAbi hconfEx hleg hpre

/-- Closed host-free domain-gated `CodeImage.Spec` (`byteSem`) for x86-64 `lrat_check_bytes`
(`0` `hbuild`, `abiClean` checked). -/
public theorem lratX64_spec (workLen : Nat := 512) :
    lratImg.Spec byteSem (lratDom workLen) "lrat_check_bytes" (lratAbi workLen) lratPost :=
  LeanQbe.T.Amd64.Examples.NativeLratBytes.lratX64_spec workLen

/-- Closed host-free operational `ByteSteps` `Returns` witness for accepting RUP+del (`1#64`). -/
public theorem lratX64_returns_accept :
    lratImg.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratAcceptBytes] { rc := 1#64 } :=
  LeanQbe.T.Amd64.Examples.NativeLratBytes.lratX64_returns_accept

/-- Closed host-free operational `ByteSteps` `Returns` witness for accepting non-RUP RAT
(`rc = 1#64`). -/
public theorem lratX64_returns_rat_accept :
    lratImg.Returns byteSem "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  LeanQbe.T.Amd64.Examples.NativeLratBytes.lratX64_returns_rat_accept

/-- Closed host-free operational `ByteSteps` `Returns` witness for rejecting LRAT (`rc = 0#64`). -/
public theorem lratX64_returns_reject :
    lratImg.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratRejectBytes] { rc := 0#64 } :=
  LeanQbe.T.Amd64.Examples.NativeLratBytes.lratX64_returns_reject

/-- Consistency: no contract of `lrat_check_bytes` is vacuous on admitted inputs (`<= std3`). -/
public theorem lratX64_consistent :
    ¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False) :=
  LeanQbe.T.Amd64.Examples.NativeLratBytes.lratX64_consistent

/-- Closed arch-free `NativeProc.Returns` witness lifted from the x86-64 realization. -/
public theorem lratProc_x64_returns_rat_accept :
    (lratProc 1024).Returns #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  LeanQbe.T.Amd64.Examples.NativeLratBytes.lratProc_x64_returns_rat_accept

end

/-- info: 'LeanQbe.Claims.X64.AsmV2.XedKrakenDecodeRel_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.XedKrakenDecodeRel_def
/-- info: 'LeanQbe.Claims.X64.AsmV2.X64V2CodeLoaded_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.X64V2CodeLoaded_def
/-- info: 'LeanQbe.Claims.X64.AsmV2.x64V2HostNativeSem_mayReturn_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.x64V2HostNativeSem_mayReturn_def
/-- info: 'LeanQbe.Claims.X64.AsmV2.byteSem_mayReturn_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.byteSem_mayReturn_def
/-- info: 'LeanQbe.Claims.X64.AsmV2.lratPost_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.lratPost_def
/-- info: 'LeanQbe.Claims.X64.AsmV2.assembleX64CodeImage_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.assembleX64CodeImage_spec
/-- info: 'LeanQbe.Claims.X64.AsmV2.x64V2HostOfBuild_loaded'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.x64V2HostOfBuild_loaded
/-- info: 'LeanQbe.Claims.X64.AsmV2.x64V2_hostSpec_of_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.x64V2_hostSpec_of_fnSpec
/-- info: 'LeanQbe.Claims.X64.AsmV2.x64V2_linkedCert_native_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.x64V2_linkedCert_native_spec
/-- info: 'LeanQbe.Claims.X64.AsmV2.x64V2_linkedCertScc_native_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.x64V2_linkedCertScc_native_spec
/-- info: 'LeanQbe.Claims.X64.AsmV2.lratX64_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.lratX64_spec
/-- info: 'LeanQbe.Claims.X64.AsmV2.lratX64_returns_accept'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.lratX64_returns_accept
/-- info: 'LeanQbe.Claims.X64.AsmV2.lratX64_returns_rat_accept'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.lratX64_returns_rat_accept
/-- info: 'LeanQbe.Claims.X64.AsmV2.lratX64_returns_reject'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.lratX64_returns_reject
/-- info: 'LeanQbe.Claims.X64.AsmV2.lratX64_consistent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.lratX64_consistent
/-- info: 'LeanQbe.Claims.X64.AsmV2.lratProc_x64_returns_rat_accept'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmV2.lratProc_x64_returns_rat_accept

end LeanQbe.Claims.X64.AsmV2
