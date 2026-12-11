module

public import LeanQbe.T.Native.Machine
public import LeanQbe.T.Native.EffectsSem
public import LeanQbe.T.AsmV2.NativeBridgeCommon
public import LeanQbe.T.Arm64.AsmV2.CodeImageBridge
public import LeanQbe.T.Arm64.BenchAbi
import LeanQbe.T.Native.ByteSemCommon
import LeanQbe.T.Logic.MemLemmas

/-!
# AAPCS64 AArch64 External-ISA Native Execution Bridge (`Arm64.AsmV2.NativeBridge`)

Pure, arch-isolated (`0` x86-64, `0` legacy `Arm64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`)
bridge instantiating `LeanQbe.T.Native.Machine` and `LeanQbe.T.AsmV2.NativeBridgeCommon` with
Kraken AArch64 (`ArmXmlSpec` `148` official Arm `ISA_A64_xml` rows, `Arm64V2CodeLoaded`,
`arm64BenchAbi`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AsmV2.NativeBridge

open Std Std.ExtHashMap Std.Sat
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.AsmV2
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Native
open LeanQbe.T.LinkRec
open LeanQbe.T.BenchmarkCertKit

/-! ## 1. Kraken AArch64 Operational Step Relation & Stack-Region Init -/

/-- Dual angelic/operational reachability of a single Kraken AArch64 `Effects` tree. -/
public abbrev arm64EffectsReach : MachineState → Effects → Prop := effectsReach

public theorem arm64EffectsReach_sound (eff : Effects) {P : MachineState → Prop}
    {st' : MachineState} (hall : eff.All P) (hr : arm64EffectsReach st' eff) : P st' :=
  effectsReach_sound eff hall hr

public theorem arm64EffectsReach_exists (eff : Effects) {P : MachineState → Prop}
    (hall : eff.All P) : ∃ st', arm64EffectsReach st' eff ∧ P st' :=
  effectsReach_exists eff hall

/-- Operational single-step transition relation dual to `Kraken.AArch64.step1`. -/
@[expose] public def arm64StepRel (e : Executable) (s st' : MachineState) : Prop :=
  krakenStepRel (fun st => Executable.step e st .done) s st'

public theorem arm64StepRel_sound {e : Executable} {s st' : MachineState}
    {P : MachineState → Prop} (hstep : step1 e s P) (hr : arm64StepRel e s st') : P st' :=
  krakenStepRel_sound (fun st => Executable.step e st .done) hstep hr

public theorem arm64StepRel_exists {e : Executable} {s : MachineState}
    {P : MachineState → Prop} (hstep : step1 e s P) :
    ∃ st', arm64StepRel e s st' ∧ P st' :=
  krakenStepRel_exists (fun st => Executable.step e st .done) hstep

/-- When `ra` lies strictly outside `[baseAddr, baseAddr + img.text.size]` of an `Arm64V2CodeLoaded`
image, `arm64StepRel` stutters at `pc = ra`. -/
public theorem arm64_stepRel_stutter_of_ra_outside
    {DecodeRel : Arm64V2DecodeRel}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host} {ra : Int64}
    (hload : Arm64V2CodeLoaded DecodeRel img baseAddr h)
    (hra : RaOutsideImage baseAddr img.text.size ra) :
    letI := h
    ∀ st st', st.pc = ra → (arm64StepRel (@Host.exe h) st st' ↔ st' = st) := by
  letI : _root_.Host := h
  exact kraken_stepRel_stutter_of_ra_outside
    (@_root_.Directives.interp (Kraken.Executable.labels (@Host.exe h)))
    (fun _ _ _ => rfl) (by simp [Host.exe, Kraken.Layout.apply])
    hload.layout_start hload.text_size_eq.symm hload.fits_addr hra

/-- Split `armInitMemAt sp0 maxNativeStack bs` for ANY `b ≤ maxNativeStack` and ANY payload
`bs.length ≤ maxNativeArenaBytes` (`2^40` B). -/
public theorem arm64_initMemAt_split_bound (sp0 : BitVec 64) (bs : List UInt8) (b : Nat)
    (hb : b ≤ maxNativeStack) (hbs : bs.length ≤ maxNativeArenaBytes)
    (_hspLo : maxNativeStack ≤ sp0.toNat)
    (_hspHi : sp0.toNat + maxNativeArenaBytes < 2 ^ 64) :
    armInitMemAt sp0 maxNativeStack bs =⋆
      Eq (bs.At sp0) ⋆ region (sp0 - BitVec.ofNat 64 b) b ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (sp0 - BitVec.ofNat 64 maxNativeStack)) :=
  stackZeros_split_bound sp0 bs b hb (by unfold maxNativeStack maxNativeArenaBytes at *; omega)

/-- Low-memory (`< 2^63`) 6-argument AAPCS64 AArch64 initial call-state operations shared by
`arm64Machine` and `Arm64.Native.ByteSemRo`. -/
@[expose] public def arm64LowInitOps : LowInitStateOps arm64BenchAbi where
  arenaBase := 0x20000#64
  loAddr := 0x20000#64 - BitVec.ofNat 64 maxNativeStack
  mkInit payload a0 a1 a2 a3 a4 a5 :=
    armInitStateAt 0x20000#64 (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack
      payload (a0, a1, a2, a3, a4, a5, ())
  memBytes payload := stackZeros maxNativeStack ++ payload
  setMem s m := { s with dmem := m }

public theorem arm64LowInitOk : LowInitStateOk rfl arm64LowInitOps where
  mem_eq _ _ _ _ _ _ _ := rfl
  mem_below_2pow63 {payload} hpayLen := by
    have hspSub : (0x20000#64 - BitVec.ofNat 64 maxNativeStack).toNat =
        0x20000 - maxNativeStack := by unfold maxNativeStack; decide
    dsimp only [arm64LowInitOps]
    rw [hspSub]; simp only [List.length_append, stackZeros_length]
    unfold maxNativeArenaBytes at hpayLen; unfold maxNativeStack; omega
  stack_pre payload a0 a1 a2 a3 a4 a5 := by
    have hspBv : (arm64LowInitOps.mkInit payload a0 a1 a2 a3 a4 a5).regs.SP.toBitVec = 0x20000#64 :=
      armInitStateAt_get_sp 0x20000#64 (as := [i64, i64, i64, i64, i64, i64])
        maxNativeStack payload (a0, a1, a2, a3, a4, a5, ())
    have hspU64 : (arm64LowInitOps.mkInit payload a0 a1 a2 a3 a4 a5).regs.SP = 0x20000 :=
      UInt64.toBitVec_inj.mp hspBv
    have hraReg : (arm64LowInitOps.mkInit payload a0 a1 a2 a3 a4 a5).regs.X30 =
        (0x1234 : Int64).toUInt64 := UInt64.toBitVec_inj.mp
      (armInitStateAt_raReg 0x20000#64 (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack
        payload (a0, a1, a2, a3, a4, a5, ()))
    refine ⟨hraReg, ?_⟩
    show (arm64LowInitOps.mkInit payload a0 a1 a2 a3 a4 a5).regs.SP.toNat % 16 = 0
    rw [hspU64]; decide
  args_eq payload a0 a1 a2 a3 a4 a5 :=
    unpack_argsIn_6 arm64BenchAbi (.reg .X0) (.reg .X1) (.reg .X2)
      (.reg .X3) (.reg .X4) (.reg .X5) rfl rfl rfl rfl rfl rfl rfl
      (armInitStateAt_argsIn 0x20000#64 (as := [i64, i64, i64, i64, i64, i64])
        maxNativeStack payload (a0, a1, a2, a3, a4, a5, ()) (by decide))
  mem_split {payload} hpayLen a0 a1 a2 a3 a4 a5 := by
    have hspBv : (arm64LowInitOps.mkInit payload a0 a1 a2 a3 a4 a5).regs.SP.toBitVec = 0x20000#64 :=
      armInitStateAt_get_sp 0x20000#64 (as := [i64, i64, i64, i64, i64, i64])
        maxNativeStack payload (a0, a1, a2, a3, a4, a5, ())
    have hsplit := arm64_initMemAt_split_bound 0x20000#64 payload maxNativeStack (Nat.le_refl _)
      hpayLen (by unfold maxNativeStack; decide) (by unfold maxNativeArenaBytes; decide)
    dsimp only [arm64LowInitOps, arm64BenchAbi]
    show (Eq (payload.At 0x20000#64) ⋆
        region ((arm64LowInitOps.mkInit payload a0 a1 a2 a3 a4 a5).regs.SP.toBitVec -
          BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
        Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
          (0x20000#64 - BitVec.ofNat 64 maxNativeStack))) _
    rw [hspBv]; exact hsplit
  mem_setMem _ _ := rfl
  argAt_setMem _ _ _ := rfl
  stackPre_setMem _ _ _ := rfl
  entryFrame_setMem _ _ _ _ := rfl

/-! ## 2. `arm64Machine : NativeMachine` & `arm64LoadedOk` Instantiation -/

/-- AAPCS64 AArch64 `NativeMachine` instance over `arm64BenchAbi`. -/
@[expose, reducible] public def arm64Machine : NativeMachine where
  arch := .aarch64
  abi := arm64BenchAbi
  addrEq := rfl
  stepRel := fun h => arm64StepRel (@Host.exe h)
  stepRel_sound := fun {_ _ _ _} hstep hr => arm64StepRel_sound hstep hr
  stepRel_exists := fun {_ _ _} hstep => arm64StepRel_exists hstep
  argsIn_0 := ⟨_, rfl, .nil⟩
  argsIn_4 := argsIn_4_of_assign4 arm64BenchAbi (.reg .X0) (.reg .X1) (.reg .X2) (.reg .X3)
    rfl rfl rfl rfl rfl
  shrink_entryFrame s _ bound maxStack hble hM _ hm :=
    ⟨region (s.regs.SP.toBitVec - BitVec.ofNat 64 maxStack) (maxStack - bound),
      region_split_bound s.regs.SP.toBitVec hble hM hm⟩
  arenaBase := 0x20000#64
  arenaBase_fit := by unfold maxNativeStack maxNativeArenaBytes; decide
  conforming_init := conformingInit_of_lowInitState arm64LowInitOk

/-- `LoadedOk arm64Machine (Arm64V2CodeLoaded DecodeRel)`. -/
public theorem arm64LoadedOk (DecodeRel : Arm64V2DecodeRel) :
    LoadedOk arm64Machine (Arm64V2CodeLoaded DecodeRel) where
  arch_eq h := h.arch_eq
  labels_unique h i j l hi hj := h.labels_unique i j l hi hj
  entry_label_eq h hent := h.entry_label_eq hent
  stutter_of_ra_outside h hra := arm64_stepRel_stutter_of_ra_outside h hra

/-! ## 3. Backwards-Compatible Aliases & Thin Lifting Wrappers -/

public abbrev Arm64ConformingCall := ConformingCall arm64Machine

public abbrev Arm64ReturnPost (s : MachineData) (ra : Int64) (bound : Nat)
    (R : Mem 64 → Prop) (scrBufs : List (BitVec 64 × List UInt8))
    (outsSpec : Array (Nat × Nat)) (Q : NativeObs → Prop) : MachineState → Prop :=
  ReturnPost arm64Machine s ra bound R scrBufs outsSpec Q

public abbrev Arm64Steps (h : _root_.Host) : MachineState → MachineState → Prop :=
  Steps arm64Machine.stepRel h

public abbrev Arm64V2HostConfEx := HostConfEx arm64Machine

public abbrev Arm64V2NativeConfEx (DecodeRel : Arm64V2DecodeRel) :=
  UniversalConfEx arm64Machine (Arm64V2CodeLoaded DecodeRel)

@[expose] public def arm64V2HostNativeSem
    (DecodeRel : Arm64V2DecodeRel)
    (hostOf : Int64 → _root_.Host) (maxStack : Nat := maxNativeStack) : NativeSem :=
  arm64Machine.hostNativeSem (Arm64V2CodeLoaded DecodeRel) (arm64LoadedOk DecodeRel)
    hostOf maxStack

@[expose] public def arm64V2NativeSem
    (DecodeRel : Arm64V2DecodeRel) (maxStack : Nat := maxNativeStack) : NativeSem :=
  arm64Machine.universalNativeSem (Arm64V2CodeLoaded DecodeRel) (arm64LoadedOk DecodeRel)
    maxStack

public theorem arm64_conformingCall_of_dom
    {img : CodeImage} {entry : String} {abi : NativeAbi} {maxBytes : Nat}
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.text.size)
    (hmax : maxBytes ≤ maxNativeArenaBytes)
    {ins : NativeInputs} (hdom : nativeArenaDom abi maxBytes ins = true) :
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R :=
  conformingCall_of_dom arm64Machine hsz63 hent hmax hdom

public theorem arm64V2HostNativeSem_returns_to_arm64V2NativeSem
    {DecodeRel : Arm64V2DecodeRel} {hostOf : Int64 → _root_.Host}
    {maxStack : Nat} {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {obs : NativeObs}
    (hret : img.Returns (arm64V2HostNativeSem DecodeRel hostOf maxStack) entry abi ins obs) :
    img.Returns (arm64V2NativeSem DecodeRel maxStack) entry abi ins obs :=
  arm64Machine.hostNativeSem_returns_to_universal hret

public theorem arm64V2NativeSem_refines_arm64V2HostNativeSem
    {DecodeRel : Arm64V2DecodeRel} {hostOf : Int64 → _root_.Host}
    {maxStack : Nat} {img : CodeImage} {domOk : NativeDom} {entry : String}
    {abi : NativeAbi} {Q : NativePost}
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      Arm64V2CodeLoaded DecodeRel img baseAddr (hostOf baseAddr))
    (hspec : img.Spec (arm64V2NativeSem DecodeRel maxStack) domOk entry abi Q) :
    img.Spec (arm64V2HostNativeSem DecodeRel hostOf maxStack) domOk entry abi Q :=
  arm64Machine.universalNativeSem_refines_host hloadAll hspec

public theorem arm64V2HostNativeSem_mono_decode
    {DecodeRel₁ DecodeRel₂ : Arm64V2DecodeRel}
    (himpl : ∀ base labelsNat poolAddr bs sz inst pc labels,
      DecodeRel₁ base labelsNat poolAddr bs sz inst pc labels →
      DecodeRel₂ base labelsNat poolAddr bs sz inst pc labels)
    {hostOf : Int64 → _root_.Host} {maxStack : Nat} {img : CodeImage}
    {domOk : NativeDom} {entry : String} {abi : NativeAbi} {Q : NativePost}
    (hspec : img.Spec (arm64V2HostNativeSem DecodeRel₁ hostOf maxStack) domOk entry abi Q) :
    img.Spec (arm64V2HostNativeSem DecodeRel₂ hostOf maxStack) domOk entry abi Q :=
  arm64Machine.hostNativeSem_mono_loaded (fun _ _ _ hload => hload.mono himpl) hspec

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
  arm64Machine.hostSpec_of_fnSpec hwf hdomAbi hbound hM hconfEx hloadAll hpre

public theorem arm64V2_returns_of_eventually
    {DecodeRel : Arm64V2DecodeRel} {hostOf : Int64 → _root_.Host}
    {maxStack : Nat} {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {obs : NativeObs}
    (baseAddr₀ : Int64) (hfit₀ : baseAddr₀.toUInt64.toNat + img.text.size < 2 ^ 64)
    (off : Nat) (hent : img.entry? entry = some off) (hoff : off < img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop)
    (hload : Arm64V2CodeLoaded DecodeRel img baseAddr₀ (hostOf baseAddr₀))
    (hconf : Arm64ConformingCall img baseAddr₀ abi ins inBufs scrBufs s ra maxStack R)
    (hev : letI := hostOf baseAddr₀
      Eventually (step1 (@Host.exe (hostOf baseAddr₀)))
        (fun st => st.pc = ra ∧ (st.data.regs.getXReg .X0).toBitVec = obs.rc ∧
          ArenaReadsOuts st.data.dmem scrBufs abi.outs obs.outs)
        ⟨s, baseAddr₀ + Int64.ofNat off⟩) :
    img.Returns (arm64V2HostNativeSem DecodeRel hostOf maxStack) entry abi ins obs :=
  arm64Machine.returns_of_eventually baseAddr₀ hfit₀ hload off hent hoff inBufs scrBufs s ra R
    hconf hev

private theorem arm64V2_build_loaded_infix {globals : List String}
    {code : _root_.Program} {img : CodeImage}
    (hbuild : assembleArm64CodeImage {} globals code = .ok img) :
    img.arch = .aarch64 ∧
    (∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off < img.text.size) ∧
    (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr
        (arm64V2HostOfBuild {} globals code img hbuild baseAddr) ∧
      code.IsInfixAt
        (arm64Machine.abi.T.mach.prog (arm64V2HostOfBuild {} globals code img hbuild baseAddr))
        0) := by
  obtain ⟨_, _, _, harch, _, _, _, hcov⟩ := assembleArm64CodeImage_spec {} globals code img hbuild
  refine ⟨harch, hcov, fun baseAddr hfit => ?_⟩
  obtain ⟨hprog, _, hload⟩ := arm64V2HostOfBuild_loaded {} globals code img hbuild baseAddr hfit
  exact ⟨hload, ⟨_, by
    dsimp only [arm64Machine, arm64BenchAbi, armTarget]
    rw [hprog, arm64AssembledProg, expandArm64Nops_default, List.drop_zero]⟩⟩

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
      domOk f.name abi Q := by
  obtain ⟨harch, hcov, hloadInfix⟩ := arm64V2_build_loaded_infix hbuild
  exact arm64Machine.linkedCert_native_spec cert hloadInfix Γ hacyc hwfFns hwp hf hbound hM
    ⟨harch, hcov f.name hg, hscrWf⟩ hdomAbi hconfEx hleg hpre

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
      domOk f.name abi Q := by
  obtain ⟨harch, hcov, hloadInfix⟩ := arm64V2_build_loaded_infix hbuild
  exact arm64Machine.linkedCertScc_native_spec cert hloadInfix hwfFns hf hbound hM
    ⟨harch, hcov f.name hg, hscrWf⟩ hdomAbi hconfEx hleg hpre

end LeanQbe.T.Arm64.AsmV2.NativeBridge
