/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.StackAbi
public import LeanQbe.T.Amd64.Native.ByteSemRo
import LeanQbe.T.Amd64.FrameLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# x86-64 NX Stack-Argument Byte-Fetching Semantics (`byteSemStack : RoStackNativeSem`)

Host-free, strictly x86-64 arch-isolated (`0` Arm64/AArch64 imports, `0` `sorry`, `0` `unsafe`,
`<= std3`) NX `.rodata` + stack-argument native execution semantics instantiating
`LeanQbe.T.Native.StackAbi` over `x64Machine` and `stepBRo`:

* `x64Target_frameStackOk : FrameStackOk x64Target`
* `X64ConformingCallStack`, `X64HostConfExStack`, `byteSemStack`, `byteSemStack_arch`
* `x64LowStackInitOps`, `x64LowStackInitOk`, `x64_conformingCallStack_of_dom`
* `spec_byteSemStack_of_fnSpecRoStack`, `byteSemStack_realize`, `byteSemStack_of_roCodeImage`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.AsmV2 LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Frame Stack Alignment & Closed `byteSemStack : RoStackNativeSem` -/

/-- SysV x86-64 frame + 8-byte return address is always a multiple of 8 bytes. -/
public theorem x64Target_frameStackOk : FrameStackOk x64Target :=
  x64FrameSize_add8_dvd8

/-- Page-aligned (`baseAddr % 4096 = 0`) SysV x86-64 stack-argument conforming call over
`RoCodeImage` with immutable `.rodata` bytes separated in `s.dmem`. -/
@[expose] public def X64ConformingCallStack (img : RoCodeImage) (baseAddr : Int64)
    (abi : NativeAbiExt) (ins : NativeInputs)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop) : Prop :=
  ConformingCallStack x64Machine img baseAddr abi ins inBufs scrBufs s ra bound R

public theorem X64ConformingCallStack.shrink_bound {img : RoCodeImage} {baseAddr : Int64}
    {abi : NativeAbiExt} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : MachineData} {ra : Int64}
    {maxStack bound : Nat} {R : Mem 64 → Prop}
    (hconf : X64ConformingCallStack img baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hble : bound ≤ maxStack) (hM : maxStack < 2 ^ 64) :
    ∃ R', X64ConformingCallStack img baseAddr abi ins inBufs scrBufs s ra bound R' :=
  ConformingCallStack.shrink_bound hconf hble hM

/-- Existence of a valid page-aligned NX stack-argument conforming call site for every
`domOk`-valid input. -/
@[expose] public def X64HostConfExStack (img : RoCodeImage) (entry : String)
    (abi : NativeAbiExt) (domOk : NativeDom) (maxStack : Nat) : Prop :=
  HostConfExStack x64Machine img entry abi domOk maxStack

/-- **Host-free x86-64 NX `.rodata` + stack-argument byte-fetching native semantics.** -/
@[expose] public def byteSemStack : RoStackNativeSem :=
  mkByteSemStack x64Machine byteStep1Ro byteStepRelRo
    byteStepRelRo_sound (fun {_ _ _ _} => byteStepRelRo_exists)
    (fun hcle hra => byteRo_stepRel_stutter_of_ra_outside hcle hra)

public theorem byteSemStack_arch : byteSemStack.arch = .x86_64 := rfl

/-! ## 2. Low-Memory Stack-Arg Conforming Call-Site Builder -/

/-- Low-memory (`< 2^63`) SysV x86-64 stack-argument initial call-state operations (`sp0 = 0x20008`,
`ra = 0x1234`, `rdi..r9 := regVals 0..5`, stack arguments at `sp0 + 8`, arena payload after). -/
@[expose] public def x64LowStackInitOps : LowStackInitOps x64Machine.abi where
  arenaBase k := 0x20010#64 + BitVec.ofNat 64 (8 * k)
  loAddr := 0x20008#64 - BitVec.ofNat 64 maxNativeStack
  memBytes stackWords payload :=
    (stackZeros maxNativeStack ++ Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt) ++
      (stackWords.flatMap (fun v => Int.toBytes 8 v.toInt) ++ payload)
  mkInit stackWords payload regVals :=
    { regs :=
        { rsp := UInt64.ofBitVec 0x20008#64
          rdi := UInt64.ofBitVec (regVals ⟨0, by decide⟩)
          rsi := UInt64.ofBitVec (regVals ⟨1, by decide⟩)
          rdx := UInt64.ofBitVec (regVals ⟨2, by decide⟩)
          rcx := UInt64.ofBitVec (regVals ⟨3, by decide⟩)
          r8 := UInt64.ofBitVec (regVals ⟨4, by decide⟩)
          r9 := UInt64.ofBitVec (regVals ⟨5, by decide⟩) }
      zmms := {}
      dmem :=
        ((stackZeros maxNativeStack ++ Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt) ++
          (stackWords.flatMap (fun v => Int.toBytes 8 v.toInt) ++ payload)).At
          (0x20008#64 - BitVec.ofNat 64 maxNativeStack) }
  setMem s m := { s with dmem := m }

public theorem x64LowStackInitOk : LowStackInitOk x64Machine.addrEq x64LowStackInitOps where
  arenaBase_fit {k} hk := by
    dsimp only [x64LowStackInitOps]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold maxNativeArenaBytes at hk ⊢
    omega
  mem_eq _ _ _ := rfl
  mem_below_2pow63 {stackWords payload} hstk hpay := by
    have hspSub : (0x20008#64 - BitVec.ofNat 64 maxNativeStack).toNat =
        0x20008 - maxNativeStack := by unfold maxNativeStack; decide
    have hwsLen : (stackWords.flatMap fun v => Int.toBytes 8 v.toInt).length =
        8 * stackWords.length :=
      bytes64_length stackWords
    dsimp only [x64LowStackInitOps]
    rw [hspSub]
    simp only [List.length_append, stackZeros_length, Int.toBytes_length, hwsLen]
    unfold maxNativeArenaBytes at hstk hpay; unfold maxNativeStack; omega
  stack_pre stackWords payload regVals := by
    have hsp : (x64LowStackInitOps.mkInit stackWords payload regVals).regs.get64 .rsp =
        0x20008#64 := rfl
    show ((x64LowStackInitOps.mkInit stackWords payload regVals).regs.get64 .rsp +
      8#64).toNat % 16 = 0
    rw [hsp]; decide
  args_eq stackWords payload regVals i := by
    have hlen : x64Machine.abi.T.frame.argRegs.length = 6 := rfl
    rcases i with ⟨i, hi⟩
    rcases i with _ | _ | _ | _ | _ | _ | n
    · first | rfl | simp [x64LowStackInitOps, Reg64s.get64]
    · first | rfl | simp [x64LowStackInitOps, Reg64s.get64]
    · first | rfl | simp [x64LowStackInitOps, Reg64s.get64]
    · first | rfl | simp [x64LowStackInitOps, Reg64s.get64]
    · first | rfl | simp [x64LowStackInitOps, Reg64s.get64]
    · first | rfl | simp [x64LowStackInitOps, Reg64s.get64]
    · rw [hlen] at hi; omega
  mem_split {stackWords payload} hstk hpay regVals := by
    let s := x64LowStackInitOps.mkInit stackWords payload regVals
    have hsp : s.regs.get64 .rsp = 0x20008#64 := rfl
    have hbase : (0x20008#64 : BitVec 64) + 8#64 = 0x20010#64 := by decide
    have hsplit := stackZeros_ra_words_split_bound 0x20008#64 0x1234 stackWords payload
      maxNativeStack (Nat.le_refl _) hstk hpay
    show (s.dmem =⋆
        Eq (payload.At (0x20010#64 + BitVec.ofNat 64 (8 * stackWords.length))) ⋆
        ((region (s.regs.get64 .rsp - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
          cell64 (s.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆
          array64 (s.regs.get64 .rsp + 8#64) stackWords) ⋆
        Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
          (0x20008#64 - BitVec.ofNat 64 maxNativeStack)))
    rw [hsp, ← hbase]
    exact hsplit
  mem_setMem _ _ := rfl
  gpr_setMem _ _ _ := rfl
  stackPre_setMem _ _ _ := rfl
  entryFrame_setMem _ _ _ _ := rfl

/-- Construct an explicit 4 KiB page-aligned (`baseAddr = 2^63`) SysV x86-64 NX stack-argument
conforming call site for any `nativeArenaDomExt`-valid input on an image with `< 2^63` bytes. -/
public theorem x64_conformingCallStack_of_dom {img : RoCodeImage} {entry : String}
    {abi : NativeAbiExt} {maxBytes : Nat}
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hmax : maxBytes ≤ maxNativeArenaBytes)
    (hstkFit : 8 * (abi.args.size - 6) ≤ maxNativeArenaBytes) :
    X64HostConfExStack img entry abi (nativeArenaDomExt abi maxBytes) maxNativeStack :=
  conformingCallStack_of_dom_core x64Machine x64LowStackInitOk hcr hrt hsz63 hent hmax hstkFit

/-! ## 3. Host `FnSpecRoStack` → `RoCodeImage.SpecStack byteSemStack` Bridge -/

/-- **Closed Host-Free x86-64 NX Stack-Argument `RoCodeImage.SpecStack` Lifting (`<= std3`):**
lifts any per-base `x64Target.FnSpecRoStack` + `X64V2CodeLoaded XedKrakenDecodeRel` directly to a
completely closed, host-free `img.SpecStack byteSemStack` specification. -/
public theorem spec_byteSemStack_of_fnSpecRoStack
    {img : RoCodeImage} {entry : String} {abi : NativeAbiExt} {domOk : NativeDom}
    {Q : NativePost} {bound nX : Nat} {code roDirs : _root_.Program}
    {hostOf : Int64 → _root_.Host}
    (harch : img.arch = .x86_64)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (_hscr : abi.scratchWellFormed = true)
    (hno : noBareRelLabelProg code = true)
    (hdata : isDataOnlyProg roDirs = true)
    (hconfEx : X64HostConfExStack img entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      h.prog = code ++ roDirs ∧
      Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
      X64V2CodeLoaded XedKrakenDecodeRel img.toCodeImage baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        x64Target.FnSpecRoStack h (img.roStateAt baseAddr) entry spec bound nX ∧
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
  obtain ⟨hprog, hcodeEnd, hload, spec, hfn, hcallSpec⟩ :=
    hspecFn baseAddr hconf.base_aligned hfit
  obtain ⟨m, harena, hmEq0⟩ := BenchmarkCertKit.sep_extract_eq hconf.mem_sep
  have hbw : x64Target.frame.bitWidths.contains 64 = true := by decide
  obtain ⟨locs, hargsInStack, hstackOfArr⟩ :=
    assignArgsStack_nativeSig_holds x64Target hbw abi inBufs scrBufs s hconf.args_in
  have hEntry : ∀ f,
      (x64Machine.abi.entryFrame s (x64Machine.toAddr ra) bound ⋆
        array64 (x64Machine.abi.T.mach.getGpr s x64Machine.abi.T.frame.sp +
            BitVec.ofNat 64 x64Machine.abi.T.frame.raBytes)
          (stackArgWords abi inBufs scrBufs x64Machine.abi.T.frame.argRegs.length)) f →
      x64Target.EntryStack (x64Machine.abi.T.mach.getGpr s x64Machine.abi.T.frame.sp)
        (x64Machine.toAddr ra) bound locs (nativeArgs inBufs scrBufs abi.args.toList) f :=
    fun _ hf => sep_mono2 (fun _ he => x64Machine.abi.entry_of_entryFrame he)
      (fun _ ha => hstackOfArr _ _ ha) _ hf
  have hmemEq : (x64Machine.abi.T.mach.mem s =⋆
      Eq m ⋆ x64Target.EntryStack (x64Machine.abi.T.mach.getGpr s x64Machine.abi.T.frame.sp)
        (x64Machine.toAddr ra) bound locs (nativeArgs inBufs scrBufs abi.args.toList) ⋆
        (Eq (img.roMemAt baseAddr) ⋆ R)) :=
    sep_mono_mid hEntry hmEq0
  have hdisjRoM : (img.roMemAt baseAddr).inter m = ∅ := by
    have hrot : ((Eq (img.roMemAt baseAddr) ⋆ Eq m) ⋆
        (x64Target.EntryStack (x64Machine.abi.T.mach.getGpr s x64Machine.abi.T.frame.sp)
          (x64Machine.toAddr ra) bound locs (nativeArgs inBufs scrBufs abi.args.toList) ⋆ R))
        (x64Machine.abi.T.mach.mem s) :=
      sep_cast hmemEq (by ac_rfl)
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hrot
    obtain ⟨_, _, _, hdisj, rfl, rfl⟩ := sep_iff.mp hm1
    exact hdisj
  have ⟨hraReg, hspEntry⟩ := x64Machine.abi.raReg_spEntry_of_stackPre hconf.stack_pre
  have hspSpec := hcallSpec ins hdom inBufs scrBufs hconf.matches_inputs hconf.matches_scratch m
    harena hdisjRoM
  have hevHost := hfn (nativeArgs inBufs scrBufs abi.args.toList) m _ _ hspSpec locs s
    (x64Machine.toAddr ra) R hargsInStack hraReg hspEntry hmemEq
  have hlbl := (hload.entry_label_eq hent).1
  have hkEq : x64Target.toIsa.stackArgCount (nativeSig abi.args.toList) =
      abi.args.size - x64Target.frame.argRegs.length := by
    rw [stackArgCount_nativeSig, Array.length_toList]
  have hevHost' : Eventually (x64Target.mach.step (hostOf baseAddr))
      (ReturnPostStack x64Machine s ra bound
        (abi.args.size - x64Machine.abi.T.frame.argRegs.length)
        (Eq (img.roMemAt baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
      (x64Target.mach.mkState s (x64Machine.toAddr (baseAddr + Int64.ofNat off))) := by
    rw [← hlbl]
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) hevHost
    rcases hst with ⟨hpc, ⟨rv, ⟨⟩⟩, m', ⟨outs, houts, hq⟩, hretsIn, hrest, hmemOut⟩ |
      ⟨_, _, _, _, hfalse, _⟩
    · have hrc := x64Machine.abi.retGpr_eq_of_retsIn hretsIn
      have hmemOut' : (x64Target.mach.mem (x64Target.mach.data st) =⋆
          Eq m' ⋆
            x64Target.ExitStack (x64Target.mach.getGpr s x64Target.frame.sp)
              bound (abi.args.size - x64Machine.abi.T.frame.argRegs.length) ⋆
            (Eq (img.roMemAt baseAddr) ⋆ R)) := by
        rwa [← hkEq]
      have houtsBig : ArenaReadsOuts (x64Target.mach.mem (x64Target.mach.data st))
          scrBufs abi.outs outs :=
        houts.mono_sep (sep_cast hmemOut'
          (sep_assoc (Eq m')
            (x64Target.ExitStack (x64Target.mach.getGpr s x64Target.frame.sp)
              bound (abi.args.size - x64Machine.abi.T.frame.argRegs.length))
            (Eq (img.roMemAt baseAddr) ⋆ R)))
      exact ⟨hpc, x64Machine.abi.calleeSavedOk_of_restored hrest,
        x64Machine.abi.spRestored_of_restored hrest, ⟨outs, houtsBig, hrc ▸ hq⟩,
        m', hmemOut'⟩
    · exact False.elim hfalse
  exact eventually_byteStep1Ro_of_host hprog hcodeEnd (Nat.le_trans hcr hrt) hload hno hdata
    hconf.ra_outside (fun _ hr => hr.1) hevHost'

/-- Alias for `spec_byteSemStack_of_fnSpecRoStack`. -/
public theorem byteSemStack_realize
    {img : RoCodeImage} {entry : String} {abi : NativeAbiExt} {domOk : NativeDom}
    {Q : NativePost} {bound nX : Nat} {code roDirs : _root_.Program}
    {hostOf : Int64 → _root_.Host}
    (harch : img.arch = .x86_64)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (hscr : abi.scratchWellFormed = true)
    (hno : noBareRelLabelProg code = true)
    (hdata : isDataOnlyProg roDirs = true)
    (hconfEx : X64HostConfExStack img entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      h.prog = code ++ roDirs ∧
      Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
      X64V2CodeLoaded XedKrakenDecodeRel img.toCodeImage baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        x64Target.FnSpecRoStack h (img.roStateAt baseAddr) entry spec bound nX ∧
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

/-- Convenience `RoCodeImage.SpecStack` lifter directly from an `assembleX64RoCodeImage` build
and per-base `x64Target.FnSpecRoStack` over `x64RoHostOfBuild`. -/
public theorem byteSemStack_of_roCodeImage
    {rc : RelaxChoices} {globals : List String} {code : _root_.Program}
    {ds : List RodataDef} {img : RoCodeImage} {entry : String} {abi : NativeAbiExt}
    {domOk : NativeDom} {Q : NativePost} {bound nX : Nat}
    (hbuild : assembleX64RoCodeImage rc globals code ds = .ok img)
    (hbound : bound ≤ maxNativeStack)
    (hscr : abi.scratchWellFormed = true)
    (hno : noBareRelLabelProg code = true)
    (hconfEx : X64HostConfExStack img entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild rc globals code ds img hbuild baseAddr
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        x64Target.FnSpecRoStack h (img.roStateAt baseAddr) entry spec bound nX ∧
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
  let hspec := assembleX64RoCodeImage_spec rc globals code ds img hbuild
  let roDirs := hspec.choose
  obtain ⟨_, hdo, _, _, harch, hcr, hrt, hsz63, _⟩ := hspec.choose_spec
  refine spec_byteSemStack_of_fnSpecRoStack (nX := nX) (roDirs := roDirs)
    (hostOf := x64RoHostOfBuild rc globals code ds img hbuild)
    harch hcr hrt hsz63 hbound hscr hno hdo hconfEx fun baseAddr halign hfit => ?_
  obtain ⟨hprog, _, hcodeEnd, hload, _⟩ :=
    x64RoHostOfBuild_loaded rc globals code ds img hbuild baseAddr hfit
  exact ⟨hprog, hcodeEnd, hload, hspecFn baseAddr halign hfit⟩

end LeanQbe.T.Amd64.Native
