module

public import LeanQbe.T.Arm64.AsmV2.NativeBridge
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.Native.ByteSem
public import LeanQbe.T.Arm64.Native.AbiClean

/-!
# AArch64 Byte-Fetching Realization & ABI Cleanliness (`LeanQbe.T.Arm64.Native.Realize`)

The AArch64 half of the in-process native-execution story (`0` x86-64 imports, `0` `@[extern]`,
`0` custom axioms, `<= std3`): instantiates the shared builders in `LeanQbe.T.Native.Machine` at
`arm64Machine` (`Arm64V2CodeLoaded ArmXmlKrakenDecodeRel`, `arm64LoadedOk ArmXmlKrakenDecodeRel`)
and lifts realizations onto the host-free byte-fetching semantics `Arm64.Native.byteSem` while
enforcing `abiClean cert.code = true` (no `x18` writes, no `d8–d15`/raw data directives).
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

/-- **The pinned AArch64 semantics family.** -/
@[expose] public def pinnedSem : (Int64 → _root_.Host) → NativeSem :=
  fun hostOf => arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack

/-- Operational statement of `pinnedSem hostOf`: conforming AAPCS64 call into `img` decoded under
the Arm-XML decode relation, followed by an `Arm64Steps` trace returning `obs.rc` in `X0` and
`obs.outs` in the requested scratch output prefixes. -/
public theorem pinnedSem_mayReturn_iff (hostOf : Int64 → _root_.Host) (img : CodeImage)
    (entry : String) (abi : NativeAbi) (ins : NativeInputs) (obs : NativeObs) :
    (pinnedSem hostOf).mayReturn img entry abi ins obs ↔
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr (hostOf baseAddr) ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
        Arm64Steps (hostOf baseAddr) ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
        st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = obs.rc ∧
        ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs := Iff.rfl

public theorem pinnedSem_arch (hostOf : Int64 → _root_.Host) :
    (pinnedSem hostOf).arch = .aarch64 := rfl

/-- Every observation under the pinned semantics is about the loaded image bytes. -/
public theorem pinnedSem_returns_loaded {hostOf : Int64 → _root_.Host} {img : CodeImage}
    {entry : String} {abi : NativeAbi} {ins : NativeInputs} {obs : NativeObs}
    (r : img.Returns (pinnedSem hostOf) entry abi ins obs) :
    ∃ baseAddr : Int64,
      Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr (hostOf baseAddr) := by
  obtain ⟨baseAddr, _, _, _, _, _, _, _, _, hload, _⟩ := r
  exact ⟨baseAddr, hload⟩

/-! ## 2. Image and Host Hypotheses of a Realization -/

public section
export LeanQbe.T.Native (ImageOk)
end

/-- `ImageOk` from `CodeImage.checkValid`. -/
public theorem ImageOk.of_checkValid {img : CodeImage} {exports : List Sym}
    (hsz : img.text.size < 2 ^ 63) (h : img.checkValid exports = .ok img) :
    ImageOk img exports :=
  LeanQbe.T.Native.ImageOk.ofCheckValid hsz h

/-- `ImageOk` of a `Nat`-literal image from `CodeImage.checkValidNat`. -/
public theorem ImageOk.of_checkValidNat {arch : NativeArch} {n len : Nat}
    {entries : List (String × Nat)} {exports : List Sym}
    (h : CodeImage.checkValidNat n len entries exports = true) :
    ImageOk (CodeImage.ofNat arch n entries) exports :=
  LeanQbe.T.Native.ImageOk.ofCheckValidNat h

/-- `ImageOk` of an image assembled by `assembleArm64CodeImage`. -/
public theorem ImageOk.of_build {choices : Arm64.AsmV2.RelaxChoices} {globals : List String}
    {code : _root_.Program} {img : CodeImage}
    (hbuild : assembleArm64CodeImage choices globals code = .ok img) : ImageOk img globals := by
  obtain ⟨_, _, _, _, _, hsz, _, hcov⟩ :=
    assembleArm64CodeImage_spec choices globals code img hbuild
  exact ⟨hsz, hcov⟩

/-- `hostOf` hosts `code` as the image `img`. -/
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

/-- `noLitAddrProg` on an `assembleArm64CodeImage` host family reduces to `code`. -/
public theorem noLitAddr_of_build (globals : List String) (code : _root_.Program)
    (img : CodeImage) (hbuild : assembleArm64CodeImage {} globals code = .ok img)
    (hno : noLitAddrProg code = true) :
    ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noLitAddrProg (arm64V2HostOfBuild {} globals code img hbuild base).prog = true :=
  fun base hfit => by
    obtain ⟨hprog, _, _⟩ := arm64V2HostOfBuild_loaded {} globals code img hbuild base hfit
    rw [hprog, arm64AssembledProg, expandArm64Nops_default, noLitAddrProg_append, hno,
      noLitAddrProg_arm64PoolTailDirs]
    rfl

/-- Pool tail directives contain only 4/8-byte `.byteArray` entries, so `noLitAddrProg` holds in
`O(1)`. -/
public theorem noLitAddrProg_poolTail (d : ImageCheck.ImageLit) :
    noLitAddrProg d.poolTail = true := by
  unfold ImageCheck.ImageLit.poolTail noLitAddrProg
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨by cases d.needPad <;> rfl, ?_⟩
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  simp [noLitAddrDir, u64ToLEBytes_size v]

/-- `noLitAddrProg` on an `ImageCheck.imageHostOf` family reduces to `dirs` in `O(1)`. -/
public theorem noLitAddrProg_imageHostOf {dirs : _root_.Program} {d : ImageCheck.ImageLit}
    {globals : List String} (h : ImageCheck.checkImageCore dirs d globals = true)
    (hno : noLitAddrProg dirs = true) (base : Int64) :
    noLitAddrProg (ImageCheck.imageHostOf h base).prog = true := by
  rw [ImageCheck.imageHostOf_prog, noLitAddrProg_append, hno, noLitAddrProg_poolTail]
  rfl

/-! ## 3. Generic `ArgsIn` & Certificate Realizations via `arm64Machine` -/

/-- AAPCS64 integer argument register `i ∈ {0..5}` (`X0..X5`). -/
@[expose] public def arm64AbiReg : Fin 6 → XReg
  | 0 => .X0 | 1 => .X1 | 2 => .X2 | 3 => .X3 | 4 => .X4 | 5 => .X5

public theorem arm64_argsIn_nativeArgs {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {s : MachineData} (l : List NativeArg) (hlen : l.length ≤ 6)
    (h : ∀ (i : Nat) (hi : i < l.length) (h6 : i < 6),
      (s.regs.getXReg (arm64AbiReg ⟨i, h6⟩)).toBitVec = evalNativeArg inBufs scrBufs l[i]) :
    armTarget.ArgsIn (as := nativeSig l) (nativeArgs inBufs scrBufs l) s :=
  arm64Machine.argsIn_nativeArgs l hlen fun i hi h6 => by
    have hi' := h i hi h6
    match i, h6 with
    | 0, _ => exact hi'
    | 1, _ => exact hi'
    | 2, _ => exact hi'
    | 3, _ => exact hi'
    | 4, _ => exact hi'
    | 5, _ => exact hi'

public theorem _root_.LeanQbe.T.Arm64.AsmV2.NativeBridge.Arm64ConformingCall.argsIn_nativeArgs
    {img : CodeImage} {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {s : MachineData} {ra : Int64} {bound : Nat} {R : Mem 64 → Prop}
    (hconf : Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R)
    (hscr : abi.scratchWellFormed = true) :
    armTarget.ArgsIn (as := nativeSig abi.args.toList)
      (nativeArgs inBufs scrBufs abi.args.toList) s :=
  ConformingCall.argsIn_nativeArgs hconf hscr

public theorem spec_of_nativeFnSpec {U : QbeUnit} {img : CodeImage} {exports : List Sym}
    {hostOf : Int64 → _root_.Host} {fn : Sym} {abi : NativeAbi} {dom : NativeDom}
    {post : NativePost} {bound nX : Nat}
    (himg : ImageOk img exports) (hbound : bound ≤ maxNativeStack) (hfn : fn ∈ exports)
    (h : QbeCallSpec U fn abi dom post)
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img base (hostOf base) ∧
      armTarget.FnSpec (hostOf base) fn (U.nativeSpec fn abi.args.toList) bound nX) :
    img.Spec (pinnedSem hostOf) dom fn abi post :=
  arm64Machine.spec_of_nativeFnSpec (hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel)
    himg hbound hfn h hhost

public theorem spec_of_linkedCertScc (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean U.mod [] [] nX
      maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    {img : CodeImage} {exports : List Sym} (himg : ImageOk img exports)
    {hostOf : Int64 → _root_.Host} (hhost : HostsImage img cert.code hostOf)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (h : QbeCallSpec U fn abi dom post) :
    img.Spec (pinnedSem hostOf) dom fn abi post :=
  arm64Machine.spec_of_linkedCertScc (hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel)
    U cert hacyc hmax himg hhost hfn h

public theorem spec_of_linkedCert (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    {img : CodeImage} {exports : List Sym} (himg : ImageOk img exports)
    {hostOf : Int64 → _root_.Host} (hhost : HostsImage img cert.code hostOf)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (h : QbeCallSpec U fn abi dom post) :
    img.Spec (pinnedSem hostOf) dom fn abi post :=
  arm64Machine.spec_of_linkedCert (hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel)
    U cert hmax himg hhost hfn h

/-- Host-pinned `Realization` builder from an all-acyclic `LinkedCertScc`. -/
@[expose] public def realize_pinned (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean U.mod [] [] nX
      maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization (pinnedSem hostOf) U :=
  arm64Machine.realize (hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel)
    U cert hacyc hmax img exports himg hostOf hhost

/-- Host-pinned `Realization` builder from an acyclic `LinkedCert`. -/
@[expose] public def realizeLinked_pinned (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization (pinnedSem hostOf) U :=
  arm64Machine.realizeLinked (hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel)
    U cert hmax img exports himg hostOf hhost

/-- **Host-free AArch64 `Realization` builder** from an all-acyclic `LinkedCertScc`: targets
`Arm64.Native.byteSem` directly (where `stepB` enforces `opClean` and 4B PC alignment at every
fetched instruction, `hnoAddr` enforces `opClean` + 4B data alignment across `(hostOf base).prog`,
and `realize` additionally requires static `abiClean cert.code = true`). -/
@[expose] public def realize (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean U.mod [] [] nX
      maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf)
    (_habi : abiClean cert.code = true)
    (hnoAddr : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noLitAddrProg (hostOf base).prog = true) :
    Realization byteSem U :=
  realize_byteSem (realize_pinned U cert hacyc hmax img exports himg hostOf hhost)
    himg.size_lt hnoAddr

/-- **Host-free AArch64 `Realization` builder** from an acyclic `LinkedCert`: targets
`Arm64.Native.byteSem` directly (where `stepB` enforces `opClean` and 4B PC alignment at every
fetched instruction, `hnoAddr` enforces `opClean` + 4B data alignment across `(hostOf base).prog`,
and `realizeLinked` additionally requires static `abiClean cert.code = true`). -/
@[expose] public def realizeLinked (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf)
    (_habi : abiClean cert.code = true)
    (hnoAddr : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noLitAddrProg (hostOf base).prog = true) :
    Realization byteSem U :=
  realize_byteSem (realizeLinked_pinned U cert hmax img exports himg hostOf hhost)
    himg.size_lt hnoAddr

end LeanQbe.T.Arm64.Native
