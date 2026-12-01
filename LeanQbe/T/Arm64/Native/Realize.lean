module

public import LeanQbe.T.Native.CertBridge
public import LeanQbe.T.Native.Image
public import LeanQbe.T.Arm64.AsmV2.NativeBridge
import LeanQbe.T.MainCertInlineProof

/-!
# AArch64 Pinned Semantics and Generic Realization (`LeanQbe.T.Arm64.Native.Realize`)

The AArch64 half of the in-process native-execution story (`0` x86-64 imports, `0` `@[extern]`,
`0` custom axioms, `<= std3`):

- `pinnedSem`: THE pinned family of AArch64 machine semantics. The attestation hook accepts a
  realization only at type `Realization Arm64.Native.pinnedSem U`, so this constant (with
  `arm64V2HostNativeSem`, `ArmXmlKrakenDecodeRel`, `Arm64V2CodeLoaded`, `Arm64ConformingCall`,
  `Arm64Steps` and `maxNativeStack`) is the trusted statement of what a run is.
  `pinnedSem_mayReturn_iff` spells it out; `pinnedSem_returns_loaded` extracts the loaded image.
- `realize` / `realizeLinked`: the generic builders of `Realization pinnedSem U` from a compiler
  certificate for `U.mod` (`LinkedCertScc` with acyclic chunks, or the `LinkedCert` that
  `compile_linked_chunks!` emits), an image that exports the entry points (`ImageOk`) and a
  host family that hosts the certificate's code as that image (`HostsImage`). `lift` is
  parametric in the entry, ABI, domain and postcondition: one realization serves every
  `NativeProc` over `U`, with no per-procedure machine-level obligation.

What the builders discharge once, for every all-`i64` entry of arity `<= 6`:

- `Arm64ConformingCall.argsIn_nativeArgs`: the AAPCS64 register agreement of a conforming call
  is `armTarget.ArgsIn` of the QBE-level argument tuple `nativeArgs`.
- `spec_of_nativeFnSpec`: a machine-level `FnSpec` for `U.nativeSpec` on every loaded host, plus
  a `QbeCallSpec`, gives `CodeImage.Spec` under `pinnedSem` (conforming-call existence comes
  from `arm64_conformingCall_of_dom`, the precondition from `QbeCallSpec.nativeSpec`).
- `spec_of_linkedCertScc` / `spec_of_linkedCert`: the `FnSpec` comes from the certificate
  (`fnSpec_native_of_linkedCertScc` / `fnSpec_native_of_linkedCert`).

`ImageOk` holds of a `Nat`-literal image validated in the kernel (`ImageOk.of_checkValidNat`)
and of an `assembleArm64CodeImage` build (`ImageOk.of_build`); `HostsImage` holds of that build's
host family (`hostsImage_of_build`) and is what an image validator proves for a literal image.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Std Std.ExtHashMap
open Kraken
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Native

/-! ## 1. Trusted Definition: the Pinned Semantics -/

/-- **The pinned AArch64 semantics family.** For a family `hostOf` of Kraken AArch64 hosts
indexed by load address: conforming AAPCS64 calls into an image whose bytes refine
`hostOf baseAddr` under the Arm-XML decode relation, run as Kraken traces, with at most
`maxNativeStack` bytes of stack. -/
@[expose] public def pinnedSem : (Int64 → _root_.Host) → NativeSem :=
  fun hostOf => arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack

/-- What a run under `pinnedSem hostOf` is: a conforming call into `img` loaded at some
non-wrapping `baseAddr` as the directives of `hostOf baseAddr`, followed by an `Arm64Steps`
trace of that host from the entry to the return address, returning `rc` in `X0`. -/
public theorem pinnedSem_mayReturn_iff (hostOf : Int64 → _root_.Host) (img : CodeImage)
    (entry : String) (abi : NativeAbi) (ins : NativeInputs) (rc : BitVec 64) :
    (pinnedSem hostOf).mayReturn img entry abi ins rc ↔
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr (hostOf baseAddr) ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
        (letI := hostOf baseAddr
         Arm64Steps (@Host.exe (hostOf baseAddr)) ⟨s, baseAddr + Int64.ofNat off⟩ st') ∧
        st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = rc := Iff.rfl

public theorem pinnedSem_arch (hostOf : Int64 → _root_.Host) :
    (pinnedSem hostOf).arch = .aarch64 := rfl

/-- Every observation under the pinned semantics is about the loaded image bytes. -/
public theorem pinnedSem_returns_loaded {hostOf : Int64 → _root_.Host} {img : CodeImage}
    {entry : String} {abi : NativeAbi} {ins : NativeInputs} {rc : BitVec 64}
    (r : img.Returns (pinnedSem hostOf) entry abi ins rc) :
    ∃ baseAddr : Int64,
      Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr (hostOf baseAddr) := by
  obtain ⟨baseAddr, _, _, _, _, _, _, _, _, hload, _⟩ := r
  exact ⟨baseAddr, hload⟩

/-! ## 2. Image and Host Hypotheses of a Realization -/

/-- Loader-level validity of `img` for the entry points `exports`: the text is smaller than
`2^63` bytes and every export resolves to an in-bounds entry offset. -/
public structure ImageOk (img : CodeImage) (exports : List Sym) : Prop where
  size_lt : img.text.size < 2 ^ 63
  entry_ok : ∀ g ∈ exports, ∃ off, img.entry? g = some off ∧ off < img.text.size

/-- `ImageOk` from the structural validator `CodeImage.checkValid`. -/
public theorem ImageOk.of_checkValid {img : CodeImage} {exports : List Sym}
    (hsz : img.text.size < 2 ^ 63) (h : img.checkValid exports = .ok img) :
    ImageOk img exports :=
  ⟨hsz, (CodeImage.checkValid_spec _ _ _ h).2.2.2.2.2⟩

/-- `ImageOk` of a `Nat`-literal image from the kernel-fast validator `checkValidNat`. -/
public theorem ImageOk.of_checkValidNat {arch : NativeArch} {n len : Nat}
    {entries : List (String × Nat)} {exports : List Sym}
    (h : CodeImage.checkValidNat n len entries exports = true) :
    ImageOk (CodeImage.ofNat arch n entries) exports := by
  obtain ⟨hsz, _, hmax, _⟩ := CodeImage.checkValidNat_spec (arch := arch) h
  refine ⟨?_, fun g hg => ?_⟩
  · rw [hsz]; unfold maxCodeImageBytes at hmax; omega
  · obtain ⟨off, hoff, hlt⟩ := CodeImage.checkValidNat_entry (arch := arch) h hg
    exact ⟨off, hoff, hsz ▸ hlt⟩

/-- `ImageOk` of an image assembled by `assembleArm64CodeImage`. -/
public theorem ImageOk.of_build {choices : Arm64.AsmV2.RelaxChoices} {globals : List String}
    {code : _root_.Program} {img : CodeImage}
    (hbuild : assembleArm64CodeImage choices globals code = .ok img) : ImageOk img globals := by
  obtain ⟨_, _, _, _, _, hsz, _, hcov⟩ :=
    assembleArm64CodeImage_spec choices globals code img hbuild
  exact ⟨hsz, hcov⟩

/-- `hostOf` hosts `code` as the image `img`: at every load address where `img` fits, the
program of the host `hostOf base` starts with the directives `code` (the literal pool follows
them), and the bytes of `img` loaded at `base` decode to that program under the `148` official
Arm `ISA_A64_xml` rows, with a literal-pool table that is sound for the image bytes. -/
@[expose] public def HostsImage (img : CodeImage) (code : _root_.Program)
    (hostOf : Int64 → _root_.Host) : Prop :=
  ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
    code.IsInfixAt (hostOf base).prog 0 ∧
      Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img base (hostOf base)

/-- The host family of an `assembleArm64CodeImage` build hosts the assembled program. -/
public theorem hostsImage_of_build (globals : List String) (code : _root_.Program)
    (img : CodeImage) (hbuild : assembleArm64CodeImage {} globals code = .ok img) :
    HostsImage img code (arm64V2HostOfBuild {} globals code img hbuild) := fun base hfit => by
  obtain ⟨hprog, _, hload⟩ := arm64V2HostOfBuild_loaded {} globals code img hbuild base hfit
  exact ⟨⟨_, by rw [hprog, arm64AssembledProg, expandArm64Nops_default, List.drop_zero]⟩,
    hload⟩

/-! ## 3. Generic `hpre`: AAPCS64 Argument Registers Hold `nativeArgs` (Arity `<= 6`) -/

/-- If the AAPCS64 integer argument registers hold the evaluated native arguments `l`
(`l.length <= 6`), then the QBE argument tuple `nativeArgs inBufs scrBufs l` is passed as the
verified compiler's calling convention expects. -/
public theorem arm64_argsIn_nativeArgs {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {s : MachineData} :
    ∀ (l : List NativeArg), l.length ≤ 6 →
      (∀ (i : Nat) (hi : i < l.length) (h6 : i < 6),
        (s.regs.getXReg (arm64AbiReg ⟨i, h6⟩)).toBitVec = evalNativeArg inBufs scrBufs l[i]) →
      armTarget.ArgsIn (as := nativeSig l) (nativeArgs inBufs scrBufs l) s
  | [], _, _ => ⟨_, rfl, .nil⟩
  | [_], _, h => ⟨_, rfl, .cons ⟨by decide, h 0 (by simp) (by decide)⟩ .nil⟩
  | [_, _], _, h =>
    ⟨_, rfl, .cons ⟨by decide, h 0 (by simp) (by decide)⟩
      (.cons ⟨by decide, h 1 (by simp) (by decide)⟩ .nil)⟩
  | [_, _, _], _, h =>
    ⟨_, rfl, .cons ⟨by decide, h 0 (by simp) (by decide)⟩
      (.cons ⟨by decide, h 1 (by simp) (by decide)⟩
        (.cons ⟨by decide, h 2 (by simp) (by decide)⟩ .nil))⟩
  | [_, _, _, _], _, h =>
    ⟨_, rfl, .cons ⟨by decide, h 0 (by simp) (by decide)⟩
      (.cons ⟨by decide, h 1 (by simp) (by decide)⟩
        (.cons ⟨by decide, h 2 (by simp) (by decide)⟩
          (.cons ⟨by decide, h 3 (by simp) (by decide)⟩ .nil)))⟩
  | [_, _, _, _, _], _, h =>
    ⟨_, rfl, .cons ⟨by decide, h 0 (by simp) (by decide)⟩
      (.cons ⟨by decide, h 1 (by simp) (by decide)⟩
        (.cons ⟨by decide, h 2 (by simp) (by decide)⟩
          (.cons ⟨by decide, h 3 (by simp) (by decide)⟩
            (.cons ⟨by decide, h 4 (by simp) (by decide)⟩ .nil))))⟩
  | [_, _, _, _, _, _], _, h =>
    ⟨_, rfl, .cons ⟨by decide, h 0 (by simp) (by decide)⟩
      (.cons ⟨by decide, h 1 (by simp) (by decide)⟩
        (.cons ⟨by decide, h 2 (by simp) (by decide)⟩
          (.cons ⟨by decide, h 3 (by simp) (by decide)⟩
            (.cons ⟨by decide, h 4 (by simp) (by decide)⟩
              (.cons ⟨by decide, h 5 (by simp) (by decide)⟩ .nil)))))⟩
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, hlen, _ => absurd hlen (by simp)

/-- A conforming call passes `nativeArgs inBufs scrBufs abi.args.toList` in the AAPCS64 argument
registers, for every ABI with at most six arguments. -/
public theorem _root_.LeanQbe.T.Arm64.AsmV2.NativeBridge.Arm64ConformingCall.argsIn_nativeArgs
    {img : CodeImage} {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {s : MachineData} {ra : Int64} {bound : Nat} {R : Mem 64 → Prop}
    (hconf : Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R)
    (hscr : abi.scratchWellFormed = true) :
    armTarget.ArgsIn (as := nativeSig abi.args.toList)
      (nativeArgs inBufs scrBufs abi.args.toList) s := by
  have hlen : abi.args.toList.length ≤ 6 := by
    simp only [NativeAbi.scratchWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hscr
    simpa using hscr.1
  refine arm64_argsIn_nativeArgs abi.args.toList hlen fun i hi h6 => ?_
  have hi' : i < abi.args.size := by simpa using hi
  simpa using hconf.args_in i hi' h6

/-! ## 4. Machine-Level `Spec` of an Export from its `FnSpec` -/

/-- **Core lift.** From a machine-level `FnSpec` of `U.nativeSpec` within `maxNativeStack` bytes
of stack on every loaded host, every `QbeCallSpec` of an exported entry lifts to a
`CodeImage.Spec` under the pinned semantics: for all ABIs, domains and postconditions. Arity
`<= 6` and the all-`i64` signature come from `QbeCallSpec` itself. -/
public theorem spec_of_nativeFnSpec {U : QbeUnit} {img : CodeImage} {exports : List Sym}
    {hostOf : Int64 → _root_.Host} {fn : Sym} {abi : NativeAbi} {dom : NativeDom}
    {post : NativePost} {bound nX : Nat}
    (himg : ImageOk img exports) (hbound : bound ≤ maxNativeStack) (hfn : fn ∈ exports)
    (h : QbeCallSpec U fn abi dom post)
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img base (hostOf base) ∧
      armTarget.FnSpec (hostOf base) fn (U.nativeSpec fn abi.args.toList) bound nX) :
    img.Spec (pinnedSem hostOf) dom fn abi post := by
  have hent := himg.entry_ok fn hfn
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 := by
    have hsz := himg.size_lt
    change 0x400000 + img.text.size < 2 ^ 64; omega
  have hwf : img.WellFormed (pinnedSem hostOf) fn abi :=
    ⟨(hhost _ hfit0).1.arch_eq, hent, h.scratchWellFormed⟩
  refine arm64V2_hostSpec_of_fnSpec (as := nativeSig abi.args.toList)
    (spec := U.nativeSpec fn abi.args.toList) (nX := nX) hwf
    (fun _ hdom => h.abi_wellFormed_of_dom hdom) hbound (by decide)
    (fun _ hdom => arm64_conformingCall_of_dom himg.size_lt hent (Nat.le_refl _)
      (h.arenaDom_of_dom hdom)) hhost ?_
  intro baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
  exact ⟨nativeArgs inBufs scrBufs abi.args.toList,
    hconf.argsIn_nativeArgs h.scratchWellFormed,
    h.nativeSpec hdom hconf.matches_inputs hconf.matches_scratch hconf.no_wrap_in
      hconf.no_wrap_scr hm _⟩

/-- Lift of one export under an all-acyclic `LinkedCertScc`. -/
public theorem spec_of_linkedCertScc (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean U.mod [] [] nX
      maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    {img : CodeImage} {exports : List Sym} (himg : ImageOk img exports)
    {hostOf : Int64 → _root_.Host} (hhost : HostsImage img cert.code hostOf)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (h : QbeCallSpec U fn abi dom post) :
    img.Spec (pinnedSem hostOf) dom fn abi post := by
  obtain ⟨body, hmem, _⟩ := id h
  refine spec_of_nativeFnSpec (nX := nX) himg (Nat.le_trans (cert.bound_le_max fn) hmax) hfn h
    fun base hfit => ?_
  obtain ⟨hc, hload⟩ := hhost base hfit
  exact ⟨hload, fnSpec_native_of_linkedCertScc U cert hacyc rfl (hostOf base) hc
    (fun i j l hi hj => hload.labels_unique i j l hi hj) hmem⟩

/-- Lift of one export under an acyclic `LinkedCert`. -/
public theorem spec_of_linkedCert (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    {img : CodeImage} {exports : List Sym} (himg : ImageOk img exports)
    {hostOf : Int64 → _root_.Host} (hhost : HostsImage img cert.code hostOf)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (h : QbeCallSpec U fn abi dom post) :
    img.Spec (pinnedSem hostOf) dom fn abi post := by
  obtain ⟨body, hmem, _⟩ := id h
  refine spec_of_nativeFnSpec (nX := nX) himg (Nat.le_trans (cert.bound_le_max fn) hmax) hfn h
    fun base hfit => ?_
  obtain ⟨hc, hload⟩ := hhost base hfit
  exact ⟨hload, fnSpec_native_of_linkedCert U cert (moduleOk_parts U.modOk).1 rfl (hostOf base)
    hc (fun i j l hi hj => hload.labels_unique i j l hi hj) hmem⟩

/-! ## 5. `Native.realize` -/

/-- **Generic AArch64 realization** from an all-acyclic `LinkedCertScc`: the image `img`, hosted
by `hostOf` as the certificate's code, realizes every function in `exports` of `U` under the
pinned semantics. -/
@[expose] public def realize (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean U.mod [] [] nX
      maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization pinnedSem U where
  host := hostOf
  image := img
  exports := exports
  lift := fun hfn h => spec_of_linkedCertScc U cert hacyc hmax himg hhost hfn h

/-- **Generic AArch64 realization** from an acyclic `LinkedCert` (the output of
`compile_linked_chunks!`). -/
@[expose] public def realizeLinked (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization pinnedSem U where
  host := hostOf
  image := img
  exports := exports
  lift := fun hfn h => spec_of_linkedCert U cert hmax himg hhost hfn h

end LeanQbe.T.Arm64.Native
