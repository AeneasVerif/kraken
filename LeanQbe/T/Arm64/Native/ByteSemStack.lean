/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.StackAbi
public import LeanQbe.T.Arm64.Native.ByteSemRo
import LeanQbe.T.Arm64.FrameLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# AArch64 NX Stack-Argument Byte-Fetching Semantics (`byteSemStack : RoStackNativeSem`)

Strictly AArch64-isolated (`0` Amd64/x86-64 imports, `0` `sorry`, `0` `unsafe`, `<= std3`)
stack-argument extension of `LeanQbe.T.Arm64.Native.ByteSemRo`:

* `armTarget_frameStackOk : FrameStackOk armTarget`: AAPCS64 `armFrameSize ns + 0` is always a
  multiple of 8 (`armFrameSize_add0_dvd8`).
* `Arm64ConformingCallStack` / `Arm64HostConfExStack` / `byteSemStack : RoStackNativeSem`: closed
  host-free NX `.rodata` + stack-argument native semantics (`byteSemStack_arch`).
* `arm64LowStackInitOps` / `arm64LowStackInitOk` / `arm64_conformingCallStack_of_dom`: explicit
  8-register (`X0..X7`) + `SP = 0x20000#64` + `X30 = 0x1234` + `raBytes = 0` stack-argument call
  site builder (`baseAddr = 2^63`).
* `spec_byteSemStack_of_fnSpecRoStack`, `byteSemStack_realize`, `byteSemStack_of_roCodeImage`:
  lifts per-base `armTarget.FnSpecRoStack` + `Arm64V2RoCodeLoaded` directly to
  `RoCodeImage.SpecStack byteSemStack` via `eventually_byteStep1Ro_of_host`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.AsmV2 LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. AAPCS64 Frame Alignment & Stack-Argument `byteSemStack : RoStackNativeSem` -/

/-- AAPCS64 `armFrameSize ns + raBytes` (`raBytes = 0`) is always an 8-byte multiple. -/
public theorem armTarget_frameStackOk : FrameStackOk armTarget :=
  armFrameSize_add0_dvd8

/-- Page-aligned (`baseAddr % 4096 = 0`) AAPCS64 AArch64 stack-argument conforming call with
immutable `.rodata` bytes `Eq (img.roMemAt baseAddr)` separated in `s.dmem` alongside `R`. -/
@[expose] public def Arm64ConformingCallStack (img : RoCodeImage) (baseAddr : Int64)
    (abi : NativeAbiExt) (ins : NativeInputs)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop) : Prop :=
  ConformingCallStack arm64Machine img baseAddr abi ins inBufs scrBufs s ra bound R

public theorem Arm64ConformingCallStack.shrink_bound {img : RoCodeImage} {baseAddr : Int64}
    {abi : NativeAbiExt} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : MachineData} {ra : Int64}
    {maxStack bound : Nat} {R : Mem 64 → Prop}
    (hconf : Arm64ConformingCallStack img baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hble : bound ≤ maxStack) (hM : maxStack < 2 ^ 64) :
    ∃ R', Arm64ConformingCallStack img baseAddr abi ins inBufs scrBufs s ra bound R' :=
  ConformingCallStack.shrink_bound hconf hble hM

/-- Existence of a valid page-aligned NX stack-argument conforming call site for every
`domOk`-valid input on `arm64Machine`. -/
@[expose] public def Arm64HostConfExStack (img : RoCodeImage) (entry : String)
    (abi : NativeAbiExt) (domOk : NativeDom) (maxStack : Nat) : Prop :=
  HostConfExStack arm64Machine img entry abi domOk maxStack

/-- **Host-free AArch64 NX `.rodata` + stack-argument byte-fetching native semantics.** -/
@[expose] public def byteSemStack : RoStackNativeSem :=
  mkByteSemStack arm64Machine byteStep1Ro byteStepRelRo
    byteStepRelRo_sound (fun {_ _ _ _} => byteStepRelRo_exists)
    (fun hcle hra => byteRo_stepRel_stutter_of_ra_outside hcle hra)

public theorem byteSemStack_arch : byteSemStack.arch = .aarch64 := rfl

/-! ## 2. 8-Register + Stack-Argument Conforming Call-Site Builder -/

/-- Low-memory (`< 2^63`) stack-argument AAPCS64 AArch64 initial call-state operations populating
all 8 argument registers `X0..X7`, `SP = 0x20000#64`, `X30 = 0x1234`, and contiguous stack-arg
words + arena payload above `SP` (`raBytes = 0`). -/
@[expose] public def arm64LowStackInitOps : LowStackInitOps arm64Machine.abi where
  arenaBase k := 0x20000#64 + BitVec.ofNat 64 (8 * k)
  loAddr := 0x20000#64 - BitVec.ofNat 64 maxNativeStack
  mkInit stackWords payload regVals :=
    let regs : Reg64s := {
      X0 := UInt64.ofBitVec (regVals ⟨0, by decide⟩)
      X1 := UInt64.ofBitVec (regVals ⟨1, by decide⟩)
      X2 := UInt64.ofBitVec (regVals ⟨2, by decide⟩)
      X3 := UInt64.ofBitVec (regVals ⟨3, by decide⟩)
      X4 := UInt64.ofBitVec (regVals ⟨4, by decide⟩)
      X5 := UInt64.ofBitVec (regVals ⟨5, by decide⟩)
      X6 := UInt64.ofBitVec (regVals ⟨6, by decide⟩)
      X7 := UInt64.ofBitVec (regVals ⟨7, by decide⟩)
      X30 := (0x1234 : Int64).toUInt64
      SP := UInt64.ofBitVec 0x20000#64
    }
    let dmem :=
      ((stackZeros maxNativeStack ++ bytes64 stackWords) ++ payload).At
        (0x20000#64 - BitVec.ofNat 64 maxNativeStack)
    { regs, dmem }
  memBytes stackWords payload := (stackZeros maxNativeStack ++ bytes64 stackWords) ++ payload
  setMem s m := { s with dmem := m }

public theorem arm64LowStackInitOk :
    LowStackInitOk arm64Machine.addrEq arm64LowStackInitOps where
  arenaBase_fit {k} hk := by
    dsimp only [arm64LowStackInitOps]
    have h0 : (0x20000#64 : BitVec 64).toNat = 0x20000 := by decide
    rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat]
    unfold maxNativeArenaBytes at hk ⊢; omega
  mem_eq _ _ _ := rfl
  mem_below_2pow63 {stackWords payload} hstk hpay := by
    have hlo : (0x20000#64 - BitVec.ofNat 64 maxNativeStack).toNat = 0x20000 - maxNativeStack := by
      unfold maxNativeStack; decide
    dsimp only [arm64LowStackInitOps]
    rw [hlo]
    simp only [List.length_append, stackZeros_length, bytes64_length]
    unfold maxNativeArenaBytes at hstk hpay; unfold maxNativeStack; omega
  stack_pre _ _ _ := by
    change (0x1234 : Int64).toUInt64 = (0x1234 : Int64).toUInt64 ∧
      (UInt64.ofBitVec 0x20000#64).toNat % 16 = 0
    exact ⟨rfl, by decide⟩
  args_eq _ _ regVals i := by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩ <;>
      first
      | (change (UInt64.ofBitVec (regVals _)).toBitVec = _; rw [UInt64.toBitVec_ofBitVec])
      | exact absurd (show k + 8 < 8 from hk) (by omega)
  mem_split {stackWords payload} hstk hpay regVals := by
    have hsplit := stackZeros_words_split_bound 0x20000#64 stackWords payload maxNativeStack
      (Nat.le_refl _) hstk hpay
    rw [← List.append_assoc] at hsplit
    have hsp : (UInt64.ofBitVec 0x20000#64).toBitVec = 0x20000#64 := by
      rw [UInt64.toBitVec_ofBitVec]
    have hadd0 : (0x20000#64 : BitVec 64) + BitVec.ofNat 64 0 = 0x20000#64 := by decide
    change _ =⋆ Eq (payload.At (0x20000#64 + BitVec.ofNat 64 (8 * stackWords.length))) ⋆
      (region ((UInt64.ofBitVec 0x20000#64).toBitVec - BitVec.ofNat 64 maxNativeStack)
        maxNativeStack ⋆
        array64 ((UInt64.ofBitVec 0x20000#64).toBitVec + BitVec.ofNat 64 0) stackWords) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
        (0x20000#64 - BitVec.ofNat 64 maxNativeStack))
    rw [hsp, hadd0]
    exact hsplit
  mem_setMem _ _ := rfl
  gpr_setMem _ _ _ := rfl
  stackPre_setMem _ _ _ := rfl
  entryFrame_setMem _ _ _ _ := rfl

/-- Construct an explicit 4 KiB page-aligned (`baseAddr = 2^63`) AAPCS64 AArch64 NX stack-argument
conforming call site for any `nativeArenaDomExt`-valid input on an image with `< 2^63` bytes. -/
public theorem arm64_conformingCallStack_of_dom {img : RoCodeImage} {entry : String}
    {abi : NativeAbiExt} {maxBytes : Nat}
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hmax : maxBytes ≤ maxNativeArenaBytes)
    (hstkFit : 8 * (abi.args.size - 8) ≤ maxNativeArenaBytes) :
    Arm64HostConfExStack img entry abi (nativeArenaDomExt abi maxBytes) maxNativeStack :=
  conformingCallStack_of_dom_core arm64Machine arm64LowStackInitOk hcr hrt hsz63 hent hmax hstkFit

/-! ## 3. Host `FnSpecRoStack` → `RoCodeImage.SpecStack byteSemStack` Lifting Theorems -/

/-- **Closed Host-Free AArch64 NX Stack-Argument Lifting Theorem (`<= std3`):**
lifts any per-base `armTarget.FnSpecRoStack` + `Arm64V2RoCodeLoaded` directly to a completely
closed, host-free `RoCodeImage.SpecStack byteSemStack` specification via
`eventually_byteStep1Ro_of_host`. -/
public theorem spec_byteSemStack_of_fnSpecRoStack
    {img : RoCodeImage} {entry : String} {abi : NativeAbiExt} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {code tail : _root_.Program}
    {hostOf : Int64 → _root_.Host}
    (harch : img.arch = .aarch64)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (_hscr : abi.scratchWellFormed = true)
    (hno : noLitAddrProgRo code = true)
    (hdata : isDataOnlyArmProg tail = true)
    (hconfEx : Arm64HostConfExStack img entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      h.prog = code ++ tail ∧
      h.layout.toSpec = mkArm64V2Layout baseAddr ∧
      Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
      Arm64V2RoCodeLoaded img baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        armTarget.FnSpecRoStack h (img.roStateAt baseAddr) entry spec bound nX ∧
        (∀ ins, domOk ins = true → ∀ inBufs scrBufs,
          ArenaMatchesInputs inBufs ins →
          ArenaMatchesScratch scrBufs abi.scratch →
          ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
            (img.roMemAt baseAddr).inter m = ∅ →
            spec (nativeArgs inBufs scrBufs abi.args.toList) m
              (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧
                Q ins ⟨rets.1, outs⟩)
              (fun _ _ _ _ => False))) :
    img.SpecStack byteSemStack domOk entry abi Q := by
  refine ⟨harch, hcr, hrt, hsz63, bound, hbound, by unfold maxNativeStack; decide, hconfEx, ?_⟩
  intro baseAddr hfit off hent _hoff ins hdom inBufs scrBufs s ra R hconf
  obtain ⟨hprog, hlay, hcodeEnd, hload, spec, hfn, hcallSpec⟩ :=
    hspecFn baseAddr hconf.base_aligned hfit
  obtain ⟨m, harena, hmEq0⟩ := BenchmarkCertKit.sep_extract_eq hconf.mem_sep
  obtain ⟨locs, hargsInStack, hstackOfArr⟩ :=
    assignArgsStack_nativeSig_holds armTarget rfl abi inBufs scrBufs s hconf.args_in
  have hEntry : ∀ f,
      (arm64Machine.abi.entryFrame s ra bound ⋆
        array64 (get s .SP + BitVec.ofNat 64 armTarget.frame.raBytes)
          (stackArgWords abi inBufs scrBufs armTarget.frame.argRegs.length)) f →
      armTarget.EntryStack (get s .SP) ra bound locs
        (nativeArgs inBufs scrBufs abi.args.toList) f :=
    fun _ hf => sep_mono2 (fun _ he => arm64Machine.abi.entry_of_entryFrame he)
      (fun _ ha => hstackOfArr _ _ ha) _ hf
  have hmemEq : (s.dmem =⋆
      Eq m ⋆ armTarget.EntryStack (get s .SP) ra bound locs
        (nativeArgs inBufs scrBufs abi.args.toList) ⋆
        (Eq (img.roMemAt baseAddr) ⋆ R)) :=
    sep_mono_mid hEntry hmEq0
  have hdisjRoM : (img.roMemAt baseAddr).inter m = ∅ := by
    have hrot : ((Eq (img.roMemAt baseAddr) ⋆ Eq m) ⋆
        (armTarget.EntryStack (get s .SP) ra bound locs
          (nativeArgs inBufs scrBufs abi.args.toList) ⋆ R)) s.dmem :=
      sep_cast hmemEq (by ac_rfl)
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hrot
    obtain ⟨_, _, _, hdisj, rfl, rfl⟩ := sep_iff.mp hm1
    exact hdisj
  have ⟨hraReg, hspEntry⟩ := arm64Machine.abi.raReg_spEntry_of_stackPre hconf.stack_pre
  have hspSpec := hcallSpec ins hdom inBufs scrBufs hconf.matches_inputs hconf.matches_scratch m
    harena hdisjRoM
  have hevHost := hfn (nativeArgs inBufs scrBufs abi.args.toList) m _ _ hspSpec locs s ra R
    hargsInStack hraReg hspEntry hmemEq
  have hlbl : armTarget.mach.labelAddr (hostOf baseAddr) entry = baseAddr + Int64.ofNat off :=
    (hload.entry_label_eq hent).1
  have hkEq : armTarget.toIsa.stackArgCount (nativeSig abi.args.toList) =
      abi.args.size - armTarget.frame.argRegs.length := by
    rw [stackArgCount_nativeSig, Array.length_toList]
  have hevHost' : Eventually (step1 (@Host.exe (hostOf baseAddr)))
      (ReturnPostStack arm64Machine s ra bound
        (abi.args.size - armTarget.frame.argRegs.length)
        (Eq (img.roMemAt baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
    rw [← hlbl]
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) hevHost
    rcases hst with ⟨hpc, ⟨rv, ⟨⟩⟩, m', ⟨outs, houts, hq⟩, hretsIn, hrest, hmemOut⟩ |
      ⟨_, _, _, _, hfalse, _⟩
    · have hrc := arm64Machine.abi.retGpr_eq_of_retsIn hretsIn
      have hmemOut' : (st.data.dmem =⋆
          Eq m' ⋆
            armTarget.ExitStack (get s .SP) bound
              (abi.args.size - armTarget.frame.argRegs.length) ⋆
            (Eq (img.roMemAt baseAddr) ⋆ R)) := by
        rwa [← hkEq]
      have houtsBig : ArenaReadsOuts st.data.dmem scrBufs abi.outs outs :=
        houts.mono_sep (sep_cast hmemOut'
          (sep_assoc (Eq m')
            (armTarget.ExitStack (get s .SP) bound
              (abi.args.size - armTarget.frame.argRegs.length))
            (Eq (img.roMemAt baseAddr) ⋆ R)))
      exact ⟨hpc, arm64Machine.abi.calleeSavedOk_of_restored hrest,
        arm64Machine.abi.spRestored_of_restored hrest, ⟨outs, houtsBig, hrc ▸ hq⟩,
        m', hmemOut'⟩
    · exact False.elim hfalse
  exact eventually_byteStep1Ro_of_host hprog hlay hcodeEnd (Nat.le_trans hcr hrt) hsz63
    hconf.base_aligned hload hno hdata hconf.ra_outside (fun _ hr => hr.1) hevHost'

/-- Alias for `spec_byteSemStack_of_fnSpecRoStack`. -/
public theorem byteSemStack_realize
    {img : RoCodeImage} {entry : String} {abi : NativeAbiExt} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {code tail : _root_.Program}
    {hostOf : Int64 → _root_.Host}
    (harch : img.arch = .aarch64)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (hscr : abi.scratchWellFormed = true)
    (hno : noLitAddrProgRo code = true)
    (hdata : isDataOnlyArmProg tail = true)
    (hconfEx : Arm64HostConfExStack img entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      h.prog = code ++ tail ∧
      h.layout.toSpec = mkArm64V2Layout baseAddr ∧
      Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
      Arm64V2RoCodeLoaded img baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        armTarget.FnSpecRoStack h (img.roStateAt baseAddr) entry spec bound nX ∧
        (∀ ins, domOk ins = true → ∀ inBufs scrBufs,
          ArenaMatchesInputs inBufs ins →
          ArenaMatchesScratch scrBufs abi.scratch →
          ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
            (img.roMemAt baseAddr).inter m = ∅ →
            spec (nativeArgs inBufs scrBufs abi.args.toList) m
              (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧
                Q ins ⟨rets.1, outs⟩)
              (fun _ _ _ _ => False))) :
    img.SpecStack byteSemStack domOk entry abi Q :=
  spec_byteSemStack_of_fnSpecRoStack harch hcr hrt hsz63 hbound hscr hno hdata hconfEx hspecFn

/-- Convenience wrapper pairing `assembleArm64RoCodeImage`, `arm64RoHostOfBuild_loaded`, and
`arm64_conformingCallStack_of_dom` to prove `img.SpecStack byteSemStack` directly from
`armTarget.FnSpecRoStack` on `arm64RoHostOfBuild`. -/
public theorem byteSemStack_of_roCodeImage
    {globals : List String} {code : _root_.Program} {ds : List RodataDef}
    {img : RoCodeImage} {ablob : Arm64RoBlob}
    (hbuild : assembleArm64RoCodeImage globals code ds = .ok (img, ablob))
    {entry : String} (hentry : entry ∈ globals)
    {abi : NativeAbiExt} {maxBytes : Nat} {Q : NativePost} {bound nX : Nat}
    (hbound : bound ≤ maxNativeStack)
    (hscr : abi.scratchWellFormed = true)
    (hno : noLitAddrProgRo code = true)
    (hmax : maxBytes ≤ maxNativeArenaBytes)
    (hstkFit : 8 * (abi.args.size - 8) ≤ maxNativeArenaBytes)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := arm64RoHostOfBuild globals code ds img ablob hbuild baseAddr
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        armTarget.FnSpecRoStack h (img.roStateAt baseAddr) entry spec bound nX ∧
        (∀ ins, nativeArenaDomExt abi maxBytes ins = true → ∀ inBufs scrBufs,
          ArenaMatchesInputs inBufs ins →
          ArenaMatchesScratch scrBufs abi.scratch →
          ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
            (img.roMemAt baseAddr).inter m = ∅ →
            spec (nativeArgs inBufs scrBufs abi.args.toList) m
              (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧
                Q ins ⟨rets.1, outs⟩)
              (fun _ _ _ _ => False))) :
    img.SpecStack byteSemStack (nativeArenaDomExt abi maxBytes) entry abi Q := by
  obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
    assembleArm64RoCodeImage_spec globals code ds img ablob hbuild
  have hentOk : ∃ off, img.entry? entry = some off ∧ off < img.codeSize :=
    (RoImageOk.of_nxValid hnx).entry_ok entry hentry
  refine spec_byteSemStack_of_fnSpecRoStack (nX := nX)
    (hostOf := arm64RoHostOfBuild globals code ds img ablob hbuild)
    harch hcr hrt hsz63 hbound hscr hno
    (roTailDirsAuxGen_dataOnly ablob.bytes ablob.codeEnd ablob.roEntries)
    (arm64_conformingCallStack_of_dom hcr hrt hsz63 hentOk hmax hstkFit)
    (fun baseAddr halign hfit => ?_)
  obtain ⟨hprog, hlay, _, hcodeEnd, hload, _⟩ :=
    arm64RoHostOfBuild_loaded globals code ds img ablob hbuild baseAddr halign hfit
  exact ⟨hprog, hlay, hcodeEnd, hload, hspecFn baseAddr halign hfit⟩

end LeanQbe.T.Arm64.Native
