module

public import LeanQbe.T.Amd64.AsmV2.NativeBridge
public import LeanQbe.T.Amd64.Native.ByteSem
public import LeanQbe.T.Amd64.Native.AbiClean

/-!
# x86-64 Byte-Fetching Realization & ABI Cleanliness (`LeanQbe.T.Amd64.Native.Realize`)

The x86-64 side of the arch-free native interface of `LeanQbe.T.Native.Portable`
(`<= std3`, `0` `@[extern]`, `0` Arm64, `0` legacy `Amd64/Asm/*`): instantiates the shared
builders in `LeanQbe.T.Native.Machine` at `x64Machine` (`X64V2CodeLoaded XedKrakenDecodeRel`,
`x64LoadedOk XedKrakenDecodeRel`) and lifts realizations onto the host-free byte-fetching semantics
`Amd64.Native.byteSem` while enforcing `abiClean cert.code = true` (no `DF`/`MXCSR`-modifying or
raw data directives).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Native
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge

/-! ## 1. Trusted Definition: the Pinned Semantics -/

/-- **The pinned x86-64 semantics family.** For a host family `hostOf` (one Kraken x86-64 host
per load address): Kraken steps of `hostOf base` from a SysV-conforming call with
`maxNativeStack` free stack bytes, where the image bytes loaded at `base` decode to the
directives of `hostOf base` under the `292` verbatim Intel XED blocks. -/
@[expose] public def pinnedSem : (Int64 → _root_.Host) → NativeSem :=
  fun hostOf => x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack

public theorem pinnedSem_arch (hostOf : Int64 → _root_.Host) :
    (pinnedSem hostOf).arch = .x86_64 := rfl

/-- Operational statement of `pinnedSem hostOf`: `img` decodes as the directives of
`hostOf baseAddr`, the call is SysV-conforming, and Kraken steps from the entry reach the return
address with `obs.rc` in `rax` and `obs.outs` in the requested scratch output prefixes. -/
public theorem pinnedSem_mayReturn_iff (hostOf : Int64 → _root_.Host) (img : CodeImage)
    (entry : String) (abi : NativeAbi) (ins : NativeInputs) (obs : NativeObs) :
    (pinnedSem hostOf).mayReturn img entry abi ins obs ↔
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        X64V2CodeLoaded XedKrakenDecodeRel img baseAddr (hostOf baseAddr) ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
        X64Steps (hostOf baseAddr) ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
        st'.pc = ra ∧ st'.data.regs.get64 .rax = obs.rc ∧
        ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs := Iff.rfl

/-- Every observation under the pinned semantics is about the loaded image bytes. -/
public theorem pinnedSem_returns_loaded {hostOf : Int64 → _root_.Host} {img : CodeImage}
    {entry : String} {abi : NativeAbi} {ins : NativeInputs} {obs : NativeObs}
    (r : img.Returns (pinnedSem hostOf) entry abi ins obs) :
    ∃ baseAddr : Int64, X64V2CodeLoaded XedKrakenDecodeRel img baseAddr (hostOf baseAddr) := by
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

/-- `ImageOk` of an image assembled by `assembleX64CodeImage`. -/
public theorem ImageOk.of_build {rc : RelaxChoices} {globals : List String}
    {prog : _root_.Program} {img : CodeImage}
    (hbuild : assembleX64CodeImage rc globals prog = .ok img) : ImageOk img globals := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hsz, _, hcov⟩ :=
    assembleX64CodeImage_spec rc globals prog img hbuild
  exact ⟨hsz, hcov⟩

/-- `hostOf` hosts `code` as the image `img`. -/
@[expose] public def HostsImage (img : CodeImage) (code : _root_.Program)
    (hostOf : Int64 → _root_.Host) : Prop :=
  ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
    code.IsInfixAt (hostOf base).prog 0 ∧
      X64V2CodeLoaded XedKrakenDecodeRel img base (hostOf base)

/-- The host family of an `assembleX64CodeImage` build hosts the assembled program. -/
public theorem hostsImage_of_build (rc : RelaxChoices) (globals : List String)
    (prog : _root_.Program) (img : CodeImage)
    (hbuild : assembleX64CodeImage rc globals prog = .ok img) :
    HostsImage img prog (x64V2HostOfBuild rc globals prog img hbuild) := fun base hfit => by
  obtain ⟨hprog, _, hload⟩ := x64V2HostOfBuild_loaded rc globals prog img hbuild base hfit
  exact ⟨by rw [hprog]; exact List.prefix_refl _, hload⟩

/-- `noBareRelLabelProg` on an `assembleX64CodeImage` host family reduces to `prog`. -/
public theorem noBareRelLabel_of_build (rc : RelaxChoices) (globals : List String)
    (prog : _root_.Program) (img : CodeImage)
    (hbuild : assembleX64CodeImage rc globals prog = .ok img)
    (hno : noBareRelLabelProg prog = true) :
    ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noBareRelLabelProg (x64V2HostOfBuild rc globals prog img hbuild base).prog = true :=
  fun base hfit => by
    rw [(x64V2HostOfBuild_loaded rc globals prog img hbuild base hfit).1]
    exact hno

/-! ## 3. Generic `ArgsIn` & Certificate Realizations via `x64Machine` -/

/-- SysV x86-64 integer argument register `i ∈ {0..5}` (`rdi, rsi, rdx, rcx, r8, r9`). -/
@[expose] public def x64AbiReg : Fin 6 → Reg64
  | 0 => .rdi | 1 => .rsi | 2 => .rdx | 3 => .rcx | 4 => .r8 | 5 => .r9

public theorem x64_argsIn_nativeArgs {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {s : MachineData} (l : List NativeArg) (hlen : l.length ≤ 6)
    (h : ∀ (i : Nat) (hi : i < l.length) (h6 : i < 6),
      s.regs.get64 (x64AbiReg ⟨i, h6⟩) = evalNativeArg inBufs scrBufs l[i]) :
    x64Target.ArgsIn (as := nativeSig l) (nativeArgs inBufs scrBufs l) s :=
  x64Machine.argsIn_nativeArgs l hlen fun i hi h6 => by
    match i, hi, h6 with
    | 0, hi, h6 | 1, hi, h6 | 2, hi, h6 | 3, hi, h6 | 4, hi, h6 | 5, hi, h6 => exact h _ hi h6

public theorem _root_.LeanQbe.T.Amd64.AsmV2.NativeBridge.X64ConformingCall.argsIn_nativeArgs
    {img : CodeImage} {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {s : MachineData} {ra : Int64} {bound : Nat} {R : Mem 64 → Prop}
    (hconf : X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R)
    (hscr : abi.scratchWellFormed = true) :
    x64Target.ArgsIn (as := nativeSig abi.args.toList)
      (nativeArgs inBufs scrBufs abi.args.toList) s :=
  ConformingCall.argsIn_nativeArgs hconf hscr

public theorem spec_of_nativeFnSpec {U : QbeUnit} {img : CodeImage} {exports : List Sym}
    (himg : ImageOk img exports) {hostOf : Int64 → _root_.Host} {bound nX : Nat}
    (hbound : bound ≤ maxNativeStack)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (h : QbeCallSpec U fn abi dom post)
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      X64V2CodeLoaded XedKrakenDecodeRel img base (hostOf base) ∧
      x64Target.FnSpec (hostOf base) fn (U.nativeSpec fn abi.args.toList) bound nX) :
    img.Spec (pinnedSem hostOf) dom fn abi post :=
  x64Machine.spec_of_nativeFnSpec (hLoaded := x64LoadedOk XedKrakenDecodeRel)
    himg hbound hfn h hhost

public theorem spec_of_linkedCertScc (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean U.mod [] [] nX
      maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    {img : CodeImage} {exports : List Sym} (himg : ImageOk img exports)
    {hostOf : Int64 → _root_.Host} (hhost : HostsImage img cert.code hostOf)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (h : QbeCallSpec U fn abi dom post) :
    img.Spec (pinnedSem hostOf) dom fn abi post :=
  x64Machine.spec_of_linkedCertScc (hLoaded := x64LoadedOk XedKrakenDecodeRel)
    U cert hacyc hmax himg hhost hfn h

public theorem spec_of_linkedCert (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    {img : CodeImage} {exports : List Sym} (himg : ImageOk img exports)
    {hostOf : Int64 → _root_.Host} (hhost : HostsImage img cert.code hostOf)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (h : QbeCallSpec U fn abi dom post) :
    img.Spec (pinnedSem hostOf) dom fn abi post :=
  x64Machine.spec_of_linkedCert (hLoaded := x64LoadedOk XedKrakenDecodeRel)
    U cert hmax himg hhost hfn h

/-- Host-pinned `Realization` builder from an all-acyclic `LinkedCertScc`. -/
@[expose] public def realize_pinned (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean U.mod [] [] nX
      maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization (pinnedSem hostOf) U :=
  x64Machine.realize (hLoaded := x64LoadedOk XedKrakenDecodeRel)
    U cert hacyc hmax img exports himg hostOf hhost

/-- Host-pinned `Realization` builder from an acyclic `LinkedCert`. -/
@[expose] public def realizeLinked_pinned (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization (pinnedSem hostOf) U :=
  x64Machine.realizeLinked (hLoaded := x64LoadedOk XedKrakenDecodeRel)
    U cert hmax img exports himg hostOf hhost

/-- **Host-free x86-64 `Realization` builder** from an all-acyclic `LinkedCertScc`: targets
`Amd64.Native.byteSem` directly (where `stepB` enforces `dirClean` at every fetched instruction
and `realize` additionally requires static `abiClean cert.code = true`). -/
@[expose] public def realize (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean U.mod [] [] nX
      maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf)
    (_habi : abiClean cert.code = true)
    (hnoRel : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noBareRelLabelProg (hostOf base).prog = true) :
    Realization byteSem U :=
  realize_byteSem (realize_pinned U cert hacyc hmax img exports himg hostOf hhost)
    himg.size_lt hnoRel

/-- **Host-free x86-64 `Realization` builder** from an acyclic `LinkedCert`: targets
`Amd64.Native.byteSem` directly (where `stepB` enforces `dirClean` at every fetched instruction
and `realizeLinked` additionally requires static `abiClean cert.code = true`). -/
@[expose] public def realizeLinked (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf)
    (_habi : abiClean cert.code = true)
    (hnoRel : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noBareRelLabelProg (hostOf base).prog = true) :
    Realization byteSem U :=
  realize_byteSem (realizeLinked_pinned U cert hmax img exports himg hostOf hhost)
    himg.size_lt hnoRel

/-- Host-pinned `Realization` builder from a plan-inlined acyclic `LinkedCert`. -/
@[expose] public def realizeLinked_pinned_inlinePlan (U : QbeUnit) (plan : InlPlan)
    {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (U.mod.inlinePlan plan) [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization (pinnedSem hostOf) U :=
  x64Machine.realizeLinked_inlinePlan (hLoaded := x64LoadedOk XedKrakenDecodeRel)
    U plan cert hmax img exports himg hostOf hhost

/-- **Host-free x86-64 `Realization` builder** from a plan-inlined acyclic `LinkedCert`. -/
@[expose] public def realizeLinked_inlinePlan (U : QbeUnit) (plan : InlPlan)
    {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (U.mod.inlinePlan plan) [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf)
    (_habi : abiClean cert.code = true)
    (hnoRel : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noBareRelLabelProg (hostOf base).prog = true) :
    Realization byteSem U :=
  realize_byteSem (realizeLinked_pinned_inlinePlan U plan cert hmax img exports himg hostOf hhost)
    himg.size_lt hnoRel

public theorem x64Avx512_hostNativeSem_eq (hostOf : Int64 → _root_.Host) :
    x64Avx512Machine.hostNativeSem (X64V2CodeLoaded XedKrakenDecodeRel)
      (x64Avx512LoadedOk XedKrakenDecodeRel) hostOf = pinnedSem hostOf := by
  have hcc : ∀ img baseAddr abi ins inBufs scrBufs s ra bound R,
      ConformingCall x64Avx512Machine img baseAddr abi ins inBufs scrBufs s ra bound R =
        ConformingCall x64Machine img baseAddr abi ins inBufs scrBufs s ra bound R := by
    intros; apply propext; constructor <;>
      (rintro ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩; exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩)
  have hce : ∀ img entry abi domOk bound,
      HostConfEx x64Avx512Machine img entry abi domOk bound =
        HostConfEx x64Machine img entry abi domOk bound := by
    intro img entry abi domOk bound
    dsimp only [HostConfEx]; simp only [hcc]
  have hrp : ∀ s ra bound R scrBufs outs Q,
      ReturnPost x64Avx512Machine s ra bound R scrBufs outs Q =
        ReturnPost x64Machine s ra bound R scrBufs outs Q := fun _ _ _ _ _ _ _ => rfl
  dsimp only [pinnedSem, x64V2HostNativeSem, NativeMachine.hostNativeSem]
  congr 1
  · funext img entry abi ins obs; simp only [hcc, NativeMachine.toAddr]
  · funext img entry abi domOk Q; simp only [hcc, hce, hrp, NativeMachine.toAddr]

/-- Host-pinned AVX-512F `Realization` builder from an all-acyclic `LinkedCertScc`. -/
@[expose] public def realizeAvx512_pinned (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64Avx512LegalTarget x64LabelClean U.mod [] [] nX
      maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization (pinnedSem hostOf) U where
  image := img
  exports := exports
  lift hfn hspec :=
    x64Avx512_hostNativeSem_eq hostOf ▸
      (x64Avx512Machine.realize (hLoaded := x64Avx512LoadedOk XedKrakenDecodeRel)
        U cert hacyc hmax img exports himg hostOf hhost).lift hfn hspec

/-- Host-pinned AVX-512F `Realization` builder from an acyclic `LinkedCert`. -/
@[expose] public def realizeLinkedAvx512_pinned (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64Avx512LegalTarget x64LabelClean
      U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization (pinnedSem hostOf) U where
  image := img
  exports := exports
  lift hfn hspec :=
    x64Avx512_hostNativeSem_eq hostOf ▸
      (x64Avx512Machine.realizeLinked (hLoaded := x64Avx512LoadedOk XedKrakenDecodeRel)
        U cert hmax img exports himg hostOf hhost).lift hfn hspec

/-- **Host-free AVX-512F x86-64 `Realization` builder** from an all-acyclic `LinkedCertScc`,
targeting the shared `Amd64.Native.byteSem` semantics. -/
@[expose] public def realizeAvx512 (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64Avx512LegalTarget x64LabelClean U.mod [] [] nX
      maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf)
    (_habi : abiClean cert.code = true)
    (hnoRel : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noBareRelLabelProg (hostOf base).prog = true) :
    Realization byteSem U :=
  realize_byteSem (realizeAvx512_pinned U cert hacyc hmax img exports himg hostOf hhost)
    himg.size_lt hnoRel

/-- **Host-free AVX-512F x86-64 `Realization` builder** from an acyclic `LinkedCert`,
targeting the shared `Amd64.Native.byteSem` semantics. -/
@[expose] public def realizeLinkedAvx512 (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64Avx512LegalTarget x64LabelClean
      U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf)
    (_habi : abiClean cert.code = true)
    (hnoRel : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noBareRelLabelProg (hostOf base).prog = true) :
    Realization byteSem U :=
  realize_byteSem (realizeLinkedAvx512_pinned U cert hmax img exports himg hostOf hhost)
    himg.size_lt hnoRel

end LeanQbe.T.Amd64.Native
