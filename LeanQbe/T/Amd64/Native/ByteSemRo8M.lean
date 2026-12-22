/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.ByteSemRoStack
public import LeanQbe.T.Amd64.Native.ByteSemRo
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# 8 MiB Stack x86-64 NX `.data.rel.ro` Byte Semantics (`LeanQbe.T.Amd64.Native.ByteSemRo8M`)

Strictly x86-64-isolated (`0` Arm64/AArch64/`Vll` imports, `0` new `structure`s, `<= std3`)
`8 MiB` (`8_388_608` B = exact Linux x86-64 default `ulimit -s`) instantiation of
`LeanQbe.T.Native.ByteSemRoStack`, leaving `ByteSemRoCommon.lean` and `ByteSemRo.lean` completely
untouched (zero existing `.olean` cache invalidation):

1. `maxNativeStack8M` (`8388608` B) & `byteSemRoRel8M : RoNativeSem` (`byteSemRoRel8M_arch`).
2. `x64_initMemAt_split_bound_8M` & `x64_conformingCallRoRel8M_of_dom`: explicit 4 KiB
   page-aligned (`baseAddr = 2^63`) relocated NX conforming call site with `sp0 = 0x1000008#64`
   (`16 MiB + 8`), `loAddr = 0x800008#64`, `arenaBase = 0x1000010#64`, and `ra = 0x1234`.
3. `spec_byteSemRoRel8M_of_fnSpecGen` & `x64_spec_byteSemRoRel8M_of_roBuild`: closed host-free
   `FnSpecGen` → `RoCodeImage.Spec byteSemRoRel8M` lifting theorems via
   `eventually_byteStep1Ro_of_host`.
4. `byteSemRoRel8M_returns_implies_32K`, `byteSemRoRel_spec_implies_8M`, and
   `byteSemRoRel_spec_implies_8M_arena`: exact stack-budget monotonicity between `byteSemRoRel`
   (`32 KiB`) and `byteSemRoRel8M` (`8 MiB`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Amd64.Native

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.AsmV2 LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Native

-- Strict Arm64/Vll isolation guard (`checkEnvNoArm`): 0 Arm64 / AArch64 / Vll imports!
private meta def checkEnvNoArm (label : String) : Lean.CoreM Unit := do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    (s.splitOn "Arm64").length > 1 || s.startsWith "Kraken.AArch64" ||
      (s.splitOn "Vll").length > 1
  if !bad.isEmpty then
    throwError "{label} import closure contains forbidden Arm64/Vll modules: {bad.toList}"

#eval checkEnvNoArm "ByteSemRo8M"

/-! ## 1. `8 MiB` Stack Budget & `byteSemRoRel8M : RoNativeSem` -/

/-- Linux x86-64 default `ulimit -s` stack reservation: `8 MiB` (`0x800000` = `8_388_608` B). -/
@[expose] public def maxNativeStack8M : Nat := 8388608

public theorem maxNativeStack_le_8M : maxNativeStack ≤ maxNativeStack8M := by
  unfold maxNativeStack maxNativeStack8M; decide

public theorem maxNativeStack8M_lt_2pow64 : maxNativeStack8M < 2 ^ 64 := by
  unfold maxNativeStack8M; decide

/-- **Host-free x86-64 NX relocated `.data.rel.ro` byte-fetching native semantics with an
`8 MiB` (`maxNativeStack8M`) stack reservation.** -/
@[expose] public def byteSemRoRel8M : RoNativeSem :=
  mkByteSemRoRelS maxNativeStack8M (by unfold maxNativeStack8M; decide) x64Machine
    byteStep1Ro byteStepRelRo byteStepRelRo_sound
    (fun {_ _ _ _} => byteStepRelRo_exists)
    (fun hcle hra => byteRo_stepRel_stutter_of_ra_outside hcle hra)

public theorem byteSemRoRel8M_arch : byteSemRoRel8M.arch = .x86_64 := rfl

/-! ## 2. `8 MiB` Initial Stack Split & Page-Aligned Relocated Conforming Call Builder -/

/-- Split the `8 MiB` (`maxNativeStack8M`) stack reservation of
`x64InitMemAt sp0 maxNativeStack8M ra bs` for any `b ≤ maxNativeStack8M` and any payload
`bs.length ≤ maxNativeArenaBytes` (`2^40` B). -/
public theorem x64_initMemAt_split_bound_8M (sp0 : BitVec 64) (ra : Int64) (bs : List UInt8)
    (b : Nat) (hb : b ≤ maxNativeStack8M) (hbs : bs.length ≤ maxNativeArenaBytes) :
    x64InitMemAt sp0 maxNativeStack8M ra bs =⋆
      Eq (bs.At (sp0 + 8#64)) ⋆
      (region (sp0 - BitVec.ofNat 64 b) b ⋆ cell64 sp0 ra.toBitVec) ⋆
      Eq (((stackZeros maxNativeStack8M).take (maxNativeStack8M - b)).At
        (sp0 - BitVec.ofNat 64 maxNativeStack8M)) :=
  stackZeros_ra_split_bound_at maxNativeStack8M sp0 ra bs b hb hbs
    (by unfold maxNativeStack8M maxNativeArenaBytes; decide)

/-- Construct an explicit 4 KiB page-aligned (`baseAddr = 2^63`) relocated NX conforming call
site at `maxNativeStack8M` (`8 MiB`) using `sp0 = 0x1000008#64` (`16 MiB + 8`),
`loAddr = 0x800008#64`, `arenaBase = 0x1000010#64`, and `ra = 0x1234` (entirely below `2^63` for
all `payload.length ≤ maxNativeArenaBytes = 2^40`). -/
public theorem x64_conformingCallRoRel8M_of_dom {img : RoCodeImage} {extAddr : CodeAddrEnv}
    {entry : String} {abi : NativeAbi} {maxBytes : Nat}
    (_hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hmax : maxBytes ≤ maxNativeArenaBytes) :
    HostConfExRoRel x64Machine img extAddr entry abi
      (nativeArenaDom abi maxBytes) maxNativeStack8M := by
  intro ins hdom
  obtain ⟨off, hoffEq, hoffLt⟩ := hent
  have habiWf : abi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxBytes := by
    have hx := NativeAbi.extra_of_guardDom hdom; simpa using hx
  let sp0 : BitVec 64 := 0x1000008#64
  let loAddr : BitVec 64 := sp0 - BitVec.ofNat 64 maxNativeStack8M
  let arenaBase : BitVec 64 := 0x1000010#64
  let inList : List (List UInt8) := ins.toList
  let scrList : List (List UInt8) := abi.scratch.toList.map fun n => List.replicate n 0
  let inBufs := layoutBufs arenaBase inList
  let scrPtr0 : BitVec 64 := arenaBase + BitVec.ofNat 64 inList.flatten.length
  let scrBufs := layoutBufs scrPtr0 scrList
  let payload : List UInt8 := (inList ++ scrList).flatten
  have hscrFlat : scrList.flatten.length = abi.scratch.toList.sum := by
    rw [list_flatten_length_eq_sum]; simp [scrList, List.map_map, Function.comp_def]
  have hinFlat : inList.flatten.length = (ins.toList.map List.length).sum :=
    list_flatten_length_eq_sum inList
  have hpayLen : payload.length ≤ maxNativeArenaBytes := by
    have hfl : payload.length = inList.flatten.length + scrList.flatten.length := by
      simp [payload, List.flatten_append, List.length_append]
    omega
  let argVal (i : Nat) : BitVec 64 :=
    if h : i < abi.args.size then evalNativeArg inBufs scrBufs abi.args[i] else 0#64
  let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
  have hbaseNat : baseAddr.toUInt64.toNat = 2 ^ 63 := by
    change (Int64.ofNat (2 ^ 63)).toBitVec.toNat = 2 ^ 63
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  have hbaseNonNull : 4096 ≤ baseAddr.toUInt64.toNat := by omega
  have hbaseAlign : baseAddr.toUInt64.toNat % 4096 = 0 := by rw [hbaseNat]
  have hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 := by omega
  let s0 := x64InitStateAt sp0 (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack8M
    payload (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ())
  let roMem := (img.roListAtWith baseAddr extAddr).At
    (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff)
  let s : MachineData := { s0 with dmem := s0.dmem.union roMem }
  have hroLen : (img.roListAtWith baseAddr extAddr).length = img.text.size - img.rodataOff := by
    rw [img.roListAtWith_length]
    change (img.text.extract img.rodataOff img.text.size).size = img.text.size - img.rodataOff
    rw [ByteArray.size_extract]; omega
  have hroAddrNat : (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff).toNat =
      2 ^ 63 + img.rodataOff := by
    have hb : baseAddr.toBitVec.toNat = 2 ^ 63 := hbaseNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb]; omega
  have hloNat : loAddr.toNat = 0x800008 := by
    dsimp only [loAddr, sp0]; unfold maxNativeStack8M; decide
  have hlowLt : loAddr.toNat +
      ((stackZeros maxNativeStack8M ++ Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt) ++
        payload).length < 2 ^ 63 := by
    rw [hloNat]; simp only [List.length_append, stackZeros_length, Int.toBytes_length]
    unfold maxNativeArenaBytes at hpayLen; unfold maxNativeStack8M; omega
  have hdisj : s0.dmem.inter roMem = ∅ :=
    mem_at_disj_low_high hlowLt (by omega) (by omega)
  have hpayMem : (arenaMem inBufs ⋆ arenaMem scrBufs) (payload.At arenaBase) := by
    have h1 := layoutBufs_arenaMem arenaBase (inList ++ scrList)
      (by change payload.length ≤ 2 ^ 64; unfold maxNativeArenaBytes at hpayLen; omega)
    rwa [layoutBufs_append, arenaMem_append] at h1
  let R0 : Mem 64 → Prop :=
    Eq (((stackZeros maxNativeStack8M).take (maxNativeStack8M - maxNativeStack8M)).At loAddr)
  have hsp : s0.regs.get64 .rsp = sp0 :=
    x64InitStateAt_get_sp sp0 (as := [i64, i64, i64, i64, i64, i64])
      maxNativeStack8M payload (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ())
  have hsplit0 : s0.dmem =⋆ Eq (payload.At arenaBase) ⋆
      x64Machine.abi.entryFrame s (x64Machine.toAddr 0x1234) maxNativeStack8M ⋆ R0 := by
    have hsplit := x64_initMemAt_split_bound_8M sp0 0x1234 payload maxNativeStack8M
      (Nat.le_refl _) hpayLen
    show (Eq (payload.At arenaBase) ⋆
      (region (s0.regs.get64 .rsp - BitVec.ofNat 64 maxNativeStack8M) maxNativeStack8M ⋆
        cell64 (s0.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆ R0)
      (x64InitMemAt sp0 maxNativeStack8M 0x1234 payload)
    rw [hsp]; exact hsplit
  have hs0Mem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      x64Machine.abi.entryFrame s (x64Machine.toAddr 0x1234) maxNativeStack8M ⋆ R0) s0.dmem :=
    sep_mono (fun _ hL' => sep_mono (fun _ heq => heq ▸ hpayMem) hL') hsplit0
  have hsMem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      x64Machine.abi.entryFrame s (x64Machine.toAddr 0x1234) maxNativeStack8M ⋆
      (Eq roMem ⋆ R0)) s.dmem := by
    have hcomb : (((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
        x64Machine.abi.entryFrame s (x64Machine.toAddr 0x1234) maxNativeStack8M ⋆ R0) ⋆
        Eq roMem) s.dmem :=
      sep_iff.mpr ⟨s0.dmem, roMem, rfl, hdisj, hs0Mem, rfl⟩
    fperm hcomb
  have harenaBaseNat : arenaBase.toNat = 0x1000010 := by dsimp only [arenaBase]; decide
  have hscrPtr0 : scrPtr0.toNat = arenaBase.toNat + inList.flatten.length := by
    change (arenaBase + BitVec.ofNat 64 inList.flatten.length).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, harenaBaseNat]
    unfold maxNativeArenaBytes at hmax; omega
  have hargs0 :=
    unpack_argsIn_6 x64BenchAbi .rdi .rsi .rdx .rcx .r8 .r9 rfl rfl rfl rfl rfl rfl rfl
      (x64InitStateAt_argsIn sp0 (as := [i64, i64, i64, i64, i64, i64])
        maxNativeStack8M payload (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ())
        (by decide))
  refine ⟨baseAddr, off, inBufs, scrBufs, s, 0x1234, R0, hfit, hoffEq, hoffLt, hbaseNonNull,
    hbaseAlign, {
    matches_inputs := ⟨by simp [inBufs, inList, layoutBufs_length], fun i hi => by
      have h := layoutBufs_getElem_snd arenaBase inList i (by simpa [inList] using hi)
      simpa [inBufs, inList] using h⟩
    matches_scratch := ⟨by simp [scrBufs, scrList, layoutBufs_length], fun j hj => by
      have h := layoutBufs_getElem_snd scrPtr0 scrList j (by simpa [scrList] using hj)
      simpa [scrBufs, scrList] using h⟩
    no_wrap_in := layoutBufs_noWrap arenaBase inList (by
      rw [harenaBaseNat]; unfold maxNativeArenaBytes at hmax; omega)
    no_wrap_scr := layoutBufs_noWrap scrPtr0 scrList (by
      rw [hscrPtr0, harenaBaseNat]; unfold maxNativeArenaBytes at hmax; omega)
    abi_wf := habiWf
    ra_outside := Or.inl (by rw [hbaseNat]; decide)
    args_in := fun i hi h6 => by
      match i, h6 with
      | 0, _ => exact hargs0.1.trans (dite_eq_left hi)
      | 1, _ => exact hargs0.2.1.trans (dite_eq_left hi)
      | 2, _ => exact hargs0.2.2.1.trans (dite_eq_left hi)
      | 3, _ => exact hargs0.2.2.2.1.trans (dite_eq_left hi)
      | 4, _ => exact hargs0.2.2.2.2.1.trans (dite_eq_left hi)
      | 5, _ => exact hargs0.2.2.2.2.2.trans (dite_eq_left hi)
    stack_pre := by
      show (s0.regs.get64 .rsp + 8#64).toNat % 16 = 0
      rw [hsp]; dsimp only [sp0]; decide
    mem_sep := hsMem }⟩

/-! ## 3. Closed Host-Free `FnSpecGen` → `RoCodeImage.Spec byteSemRoRel8M` Lifting -/

/-- **Closed Host-Free `8 MiB` x86-64 NX Relocated `.data.rel.ro` Lifting Theorem (`<= std3`):**
exact `8 MiB` mirror of `Amd64.Native.spec_byteSemRoRel_of_fnSpecGen`, lifting per-base
`x64Target.FnSpecGen` directly to `img.Spec byteSemRoRel8M` via `eventually_byteStep1Ro_of_host`. -/
public theorem spec_byteSemRoRel8M_of_fnSpecGen
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {code roDirs : _root_.Program} {hostOf : Int64 → _root_.Host}
    (harch : img.arch = .x86_64)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63) (hbound : bound ≤ maxNativeStack8M)
    (hscr : abi.scratchWellFormed = true) (hno : noBareRelLabelProg code = true)
    (hdata : isDataOnlyProg roDirs = true)
    (hconfEx : HostConfExRoRel x64Machine img (fun _ => none) entry abi domOk maxNativeStack8M)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      h.prog = code ++ roDirs ∧
      Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
      X64V2CodeLoaded XedKrakenDecodeRel img.toCodeImage baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        x64Target.FnSpecGen h (some ro) (x64Target.mach.labelAddr h entry) spec bound nX ∧
        ArenaSpecLiftNoWrap ro.mem abi domOk Q spec) :
    img.Spec byteSemRoRel8M domOk entry abi Q :=
  spec_byteSemRoRelS_of_fnSpecGen maxNativeStack8M maxNativeStack8M_lt_2pow64
    (M := x64Machine) (step1Ro := byteStep1Ro) (semRel := byteSemRoRel8M)
    rfl (fun _ _ _ _ _ => Iff.rfl) (hostOf := hostOf)
    harch hcr hrt hsz63 hbound hscr hconfEx fun baseAddr halign hfit =>
      let ⟨hprog, hcodeEnd, hload, hrest⟩ := hspecFn baseAddr halign hfit
      ⟨fun hent => (hload.entry_label_eq hent).1,
       fun hra hP hev =>
         eventually_byteStep1Ro_of_host hprog hcodeEnd (Nat.le_trans hcr hrt) hload hno hdata
           hra hP hev,
       hrest⟩

/-- **One-Shot `assembleX64RoCodeImage` → `RoCodeImage.Spec byteSemRoRel8M` Wrapper (`<= std3`):**
discharges `harch`, `hcr`, `hrt`, `hsz63`, `hdata`, `hconfEx`, `hprog`, `hcodeEnd`, and `hload`
automatically from `assembleX64RoCodeImage_spec`, `x64RoHostOfBuild_loaded`, and
`x64_conformingCallRoRel8M_of_dom`. -/
public theorem x64_spec_byteSemRoRel8M_of_roBuild
    {rc : RelaxChoices} {exports : List Sym} {code : _root_.Program} {ds : List RodataDef}
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {maxBytes : Nat} {Q : NativePost}
    {bound nX : Nat}
    (hbuild : assembleX64RoCodeImage rc exports code ds = .ok img)
    (hbound : bound ≤ maxNativeStack8M)
    (hnoRel : noBareRelLabelProg code = true)
    (hmax : maxBytes ≤ maxNativeArenaBytes)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hscr : abi.scratchWellFormed = true)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild rc exports code ds img hbuild baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        x64Target.FnSpecGen h (some ro) (x64Target.mach.labelAddr h entry) spec bound nX ∧
        ArenaSpecLiftNoWrap ro.mem abi (nativeArenaDom abi maxBytes) Q spec) :
    img.Spec byteSemRoRel8M (nativeArenaDom abi maxBytes) entry abi Q := by
  let hsp := assembleX64RoCodeImage_spec rc exports code ds img hbuild
  rcases hsp.choose_spec.choose_spec with ⟨hdo, _, _, harch, hcr, hrt, hsz63, _, _, _, _⟩
  refine spec_byteSemRoRel8M_of_fnSpecGen (nX := nX) (roDirs := hsp.choose)
    (hostOf := x64RoHostOfBuild rc exports code ds img hbuild)
    harch hcr hrt hsz63 hbound hscr hnoRel hdo
    (x64_conformingCallRoRel8M_of_dom hcr hrt hsz63 hent hmax)
    fun baseAddr halign hfit => ?_
  obtain ⟨hprog, _, hcodeEnd, hload, _⟩ :=
    x64RoHostOfBuild_loaded rc exports code ds img hbuild baseAddr hfit
  exact ⟨hprog, hcodeEnd, hload, hspecFn baseAddr halign hfit⟩

/-! ## 4. Monotonicity Between `byteSemRoRel` (`32 KiB`) and `byteSemRoRel8M` (`8 MiB`) -/

/-- Any operational return under `byteSemRoRel8M` (`8 MiB` stack) is also a valid operational
return under `byteSemRoRel` (`32 KiB` stack). -/
public theorem byteSemRoRel8M_returns_implies_32K {img : RoCodeImage} {entry : String}
    {abi : NativeAbi} {ins : NativeInputs} {obs : NativeObs}
    (hret : img.Returns byteSemRoRel8M entry abi ins obs) :
    img.Returns byteSemRoRel entry abi ins obs :=
  ByteSemRoMayReturnAtS.shrink_stack maxNativeStack_le_8M maxNativeStack8M_lt_2pow64 hret

/-- Any `32 KiB` `byteSemRoRel` specification lifts to `byteSemRoRel8M` (`8 MiB`) whenever
conforming `8 MiB` call sites exist for `domOk`. -/
public theorem byteSemRoRel_spec_implies_8M {img : RoCodeImage} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi} {Q : NativePost}
    (hconfEx8M : HostConfExRoRel x64Machine img (fun _ => none) entry abi domOk maxNativeStack8M)
    (hspec : img.Spec byteSemRoRel domOk entry abi Q) :
    img.Spec byteSemRoRel8M domOk entry abi Q :=
  ⟨hspec.1, ByteSemRoWpAtS.mono_stack maxNativeStack_le_8M maxNativeStack8M_lt_2pow64
    hconfEx8M hspec.2⟩

/-- Any `32 KiB` `byteSemRoRel` specification over `nativeArenaDom abi maxBytes`
(`maxBytes ≤ maxNativeArenaBytes`) lifts unconditionally to `byteSemRoRel8M` (`8 MiB`). -/
public theorem byteSemRoRel_spec_implies_8M_arena {img : RoCodeImage} {maxBytes : Nat}
    {entry : String} {abi : NativeAbi} {Q : NativePost}
    (hmax : maxBytes ≤ maxNativeArenaBytes)
    (hspec : img.Spec byteSemRoRel (nativeArenaDom abi maxBytes) entry abi Q) :
    img.Spec byteSemRoRel8M (nativeArenaDom abi maxBytes) entry abi Q := by
  rcases hspec with ⟨harch, hcr, hrt, hsz, bound, hle, _, hconfEx32, hcall⟩
  refine ⟨harch, hcr, hrt, hsz, bound, Nat.le_trans hle maxNativeStack_le_8M,
    maxNativeStack8M_lt_2pow64, ?_, hcall⟩
  intro ins hdom
  obtain ⟨_, off, _, _, _, _, _, _, hent, hoff, _⟩ := hconfEx32 ins hdom
  exact x64_conformingCallRoRel8M_of_dom hcr hrt hsz ⟨off, hent, hoff⟩ hmax ins hdom

/-! ## 5. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 maxNativeStack8M
#assert_std3 maxNativeStack_le_8M
#assert_std3 maxNativeStack8M_lt_2pow64
#assert_std3 byteSemRoRel8M
#assert_std3 byteSemRoRel8M_arch
#assert_std3 x64_initMemAt_split_bound_8M
#assert_std3 x64_conformingCallRoRel8M_of_dom
#assert_std3 spec_byteSemRoRel8M_of_fnSpecGen
#assert_std3 x64_spec_byteSemRoRel8M_of_roBuild
#assert_std3 byteSemRoRel8M_returns_implies_32K
#assert_std3 byteSemRoRel_spec_implies_8M
#assert_std3 byteSemRoRel_spec_implies_8M_arena

end LeanQbe.T.Amd64.Native
