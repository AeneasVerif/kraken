module

public import LeanQbe.T.Native.CertBridge
public import LeanQbe.T.Native.Image
public import LeanQbe.T.Amd64.AsmV2.NativeBridge
import LeanQbe.T.MainCertInlineProof

/-!
# x86-64 Pinned Semantics and Generic Realization (`LeanQbe.T.Amd64.Native.Realize`)

The x86-64 side of the arch-free native interface of `LeanQbe.T.Native.Portable`
(`<= std3`, `0` `@[extern]`, `0` Arm64, `0` legacy `Amd64/Asm/*`):

- `pinnedSem`: THE pinned family of x86-64 machine semantics. `pinnedSem hostOf` is
  `x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack`: Kraken x86-64 steps of the host
  `hostOf base`, whose directives the loaded image bytes decode to under the `292` verbatim Intel
  XED blocks (`X64V2CodeLoaded`, part of `mayReturn`), from a SysV-conforming call with
  `maxNativeStack` free stack bytes. The attestation hook checks the type
  `Realization pinnedSem U` by name.
- `ImageOk img exports`: what the loader needs of an image (size, in-bounds exported entries).
- `HostsImage img code hostOf`: at every load address the image fits, the program of
  `hostOf base` starts with `code` and `img` is loaded as that program.
- `realize` (all-acyclic `LinkedCertScc`) and `realizeLinked` (acyclic `LinkedCert`):
  `Realization pinnedSem U` from a compiler certificate for `U.mod`, a valid image and a host
  family hosting the certificate's code. Parametric in ABI, domain and postcondition for every
  all-`i64` signature of arity `<= 6`: no per-procedure machine-level obligation remains.

## Trusted definitions

`pinnedSem` (hence `x64V2HostNativeSem`, `X64V2CodeLoaded`, `XedKrakenDecodeRel`,
`X64ConformingCall`, `X64Steps`, Kraken x86-64). Everything else here is a kernel-checked
consequence.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Std.ExtHashMap
open Kraken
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

/-- What an observation under the pinned semantics says: the image is loaded at `baseAddr` as
the directives of `hostOf baseAddr`, the call is SysV-conforming, and Kraken steps from the
entry reach the return address with `rc` in `rax`. -/
public theorem pinnedSem_mayReturn_iff (hostOf : Int64 → _root_.Host) (img : CodeImage)
    (entry : String) (abi : NativeAbi) (ins : NativeInputs) (rc : BitVec 64) :
    (pinnedSem hostOf).mayReturn img entry abi ins rc ↔
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        X64V2CodeLoaded XedKrakenDecodeRel img baseAddr (hostOf baseAddr) ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
        (letI := hostOf baseAddr
         X64Steps (@Host.exe (hostOf baseAddr)) ⟨s, baseAddr + Int64.ofNat off⟩ st') ∧
        st'.pc = ra ∧ st'.data.regs.get64 .rax = rc := Iff.rfl

/-- Every observation under the pinned semantics is about the loaded image bytes. -/
public theorem pinnedSem_returns_loaded {hostOf : Int64 → _root_.Host} {img : CodeImage}
    {entry : String} {abi : NativeAbi} {ins : NativeInputs} {rc : BitVec 64}
    (r : img.Returns (pinnedSem hostOf) entry abi ins rc) :
    ∃ baseAddr : Int64, X64V2CodeLoaded XedKrakenDecodeRel img baseAddr (hostOf baseAddr) := by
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

/-- `ImageOk` of an image assembled by `assembleX64CodeImage`. -/
public theorem ImageOk.of_build {rc : RelaxChoices} {globals : List String}
    {prog : _root_.Program} {img : CodeImage}
    (hbuild : assembleX64CodeImage rc globals prog = .ok img) : ImageOk img globals := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hsz, _, hcov⟩ :=
    assembleX64CodeImage_spec rc globals prog img hbuild
  exact ⟨hsz, hcov⟩

/-- `hostOf` hosts `code` as the image `img`: at every load address where `img` fits, the
program of the host `hostOf base` starts with the directives `code`, and the bytes of `img`
loaded at `base` decode to that program under the `292` verbatim Intel XED blocks. -/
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

/-! ## 3. Generic `hpre`: SysV Argument Registers Hold `nativeArgs` (Arity `<= 6`) -/

/-- If the SysV integer argument registers hold the evaluated native arguments `l`
(`l.length <= 6`), then the QBE argument tuple `nativeArgs inBufs scrBufs l` is passed as the
verified compiler's calling convention expects. -/
public theorem x64_argsIn_nativeArgs {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {s : MachineData} :
    ∀ (l : List NativeArg), l.length ≤ 6 →
      (∀ (i : Nat) (hi : i < l.length) (h6 : i < 6),
        s.regs.get64 (x64AbiReg ⟨i, h6⟩) = evalNativeArg inBufs scrBufs l[i]) →
      x64Target.ArgsIn (as := nativeSig l) (nativeArgs inBufs scrBufs l) s
  | [], _, _ => ⟨_, rfl, .nil⟩
  | [_], _, h => x64BenchAbi.argsIn_1 (h 0 (by simp) (by decide))
  | [_, _], _, h => x64BenchAbi.argsIn_2 (h 0 (by simp) (by decide)) (h 1 (by simp) (by decide))
  | [_, _, _], _, h => x64BenchAbi.argsIn_3 (h 0 (by simp) (by decide))
      (h 1 (by simp) (by decide)) (h 2 (by simp) (by decide))
  | [_, _, _, _], _, h =>
    ⟨_, rfl, .cons ⟨by decide, h 0 (by simp) (by decide)⟩
      (.cons ⟨by decide, h 1 (by simp) (by decide)⟩
        (.cons ⟨by decide, h 2 (by simp) (by decide)⟩
          (.cons ⟨by decide, h 3 (by simp) (by decide)⟩ .nil)))⟩
  | [_, _, _, _, _], _, h => x64BenchAbi.argsIn_5 (h 0 (by simp) (by decide))
      (h 1 (by simp) (by decide)) (h 2 (by simp) (by decide)) (h 3 (by simp) (by decide))
      (h 4 (by simp) (by decide))
  | [_, _, _, _, _, _], _, h => x64BenchAbi.argsIn_6 (h 0 (by simp) (by decide))
      (h 1 (by simp) (by decide)) (h 2 (by simp) (by decide)) (h 3 (by simp) (by decide))
      (h 4 (by simp) (by decide)) (h 5 (by simp) (by decide))
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, hlen, _ => absurd hlen (by simp)

/-- A conforming call passes `nativeArgs inBufs scrBufs abi.args.toList` in the SysV argument
registers, for every ABI with at most six arguments. -/
public theorem _root_.LeanQbe.T.Amd64.AsmV2.NativeBridge.X64ConformingCall.argsIn_nativeArgs
    {img : CodeImage} {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {s : MachineData} {ra : Int64} {bound : Nat} {R : Mem 64 → Prop}
    (hconf : X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R)
    (hscr : abi.scratchWellFormed = true) :
    x64Target.ArgsIn (as := nativeSig abi.args.toList)
      (nativeArgs inBufs scrBufs abi.args.toList) s := by
  have hlen : abi.args.toList.length ≤ 6 := by
    simp only [NativeAbi.scratchWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hscr
    simpa using hscr.1
  refine x64_argsIn_nativeArgs abi.args.toList hlen fun i hi h6 => ?_
  have hi' : i < abi.args.size := by simpa using hi
  simpa using hconf.args_in i hi' h6

/-! ## 4. Machine-Level `Spec` of an Export from its `FnSpec` -/

/-- From a machine-level `FnSpec` of `U.nativeSpec` on every loaded host, every `QbeCallSpec`
of an exported entry lifts to a `CodeImage.Spec` under the pinned semantics: for all ABIs,
domains and postconditions. -/
public theorem spec_of_nativeFnSpec {U : QbeUnit} {img : CodeImage} {exports : List Sym}
    (himg : ImageOk img exports) {hostOf : Int64 → _root_.Host} {bound nX : Nat}
    (hbound : bound ≤ maxNativeStack)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (h : QbeCallSpec U fn abi dom post)
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      X64V2CodeLoaded XedKrakenDecodeRel img base (hostOf base) ∧
      x64Target.FnSpec (hostOf base) fn (U.nativeSpec fn abi.args.toList) bound nX) :
    img.Spec (pinnedSem hostOf) dom fn abi post := by
  have hent := himg.entry_ok fn hfn
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 := by
    have hsz := himg.size_lt
    change 0x400000 + img.text.size < 2 ^ 64; omega
  have hwf : img.WellFormed (pinnedSem hostOf) fn abi :=
    ⟨(hhost _ hfit0).1.arch_eq, hent, h.scratchWellFormed⟩
  refine x64V2_hostSpec_of_fnSpec (as := nativeSig abi.args.toList)
    (spec := U.nativeSpec fn abi.args.toList) (nX := nX) hwf
    (fun _ hdom => h.abi_wellFormed_of_dom hdom) hbound (by decide)
    (fun _ hdom => x64_conformingCall_of_dom himg.size_lt hent (Nat.le_refl _)
      (h.arenaDom_of_dom hdom)) hhost ?_
  intro baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
  exact ⟨nativeArgs inBufs scrBufs abi.args.toList,
    hconf.argsIn_nativeArgs h.scratchWellFormed,
    h.nativeSpec hdom hconf.matches_inputs hconf.matches_scratch hconf.no_wrap_in
      hconf.no_wrap_scr hm _⟩

/-- Lift of one export under an all-acyclic `LinkedCertScc`. -/
public theorem spec_of_linkedCertScc (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean U.mod [] [] nX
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
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean U.mod [] [] nX maxBound)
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
  exact ⟨hload, fnSpec_native_of_linkedCert U cert (moduleOk_parts U.modOk).1 rfl (hostOf base) hc
    (fun i j l hi hj => hload.labels_unique i j l hi hj) hmem⟩

/-! ## 5. `Native.realize` -/

/-- **Generic x86-64 realization** from an all-acyclic `LinkedCertScc`: the image `img`, hosted
by `hostOf` as the certificate's code, realizes every function in `exports` of `U` under the
pinned semantics. -/
@[expose] public def realize (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean U.mod [] [] nX
      maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization pinnedSem U where
  host := hostOf
  image := img
  exports := exports
  lift := fun hfn h => spec_of_linkedCertScc U cert hacyc hmax himg hhost hfn h

/-- **Generic x86-64 realization** from an acyclic `LinkedCert` (the output of
`compile_linked_chunks!`). -/
@[expose] public def realizeLinked (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → _root_.Host) (hhost : HostsImage img cert.code hostOf) :
    Realization pinnedSem U where
  host := hostOf
  image := img
  exports := exports
  lift := fun hfn h => spec_of_linkedCert U cert hmax himg hhost hfn h

end LeanQbe.T.Amd64.Native
