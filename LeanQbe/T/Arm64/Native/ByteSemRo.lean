/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Native.ByteSemRoCommon
public import LeanQbe.T.Arm64.Native.ByteSem
public import LeanQbe.T.Arm64.AsmV2.CodeImageBridge
import LeanQbe.T.Logic.MemLemmas

/-!
# AArch64 NX `.rodata` Byte-Fetching Semantics (`stepBRo` & `byteSemRo : RoNativeSem`)

Host-free, pure AArch64 native execution semantics for contiguous 4 KiB page-aligned NX
`[code | pool | pad | .rodata]` images (`RoCodeImage`, `0` diff on `LeanQbe/Claims/*`, `<= std3`),
instantiating `LeanQbe.T.Native.ByteSemRoCommon` with the `148` official Arm `ISA_A64_xml` rows
(`decodeWord` + `decodeToKraken`) and `assembleArm64RoCodeImage` (`ADRP + ADD :lo12:`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Std Std.ExtHashMap
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.AsmV2 LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. NX Byte-Fetching Single-Step Transition `stepBRo` & Trace Relations -/

/-- Execute one 4-byte AArch64 instruction inside `[baseAddr, baseAddr + img.codeSize)` under
mandatory 4 KiB page alignment (`baseAddr % 4096 = 0`) and 4-byte PC alignment (`EC = 0x22`). -/
@[expose] public def execArm64CodeRo (img : RoCodeImage) (baseAddr : Int64) (st : MachineState)
    (ret : MachineState → Effects) : Effects :=
  let pcNat := st.pc.toUInt64.toNat
  let baseNat := baseAddr.toUInt64.toNat
  if _ : baseNat % 4096 = 0 ∧ pcNat % 4 = 0 ∧ pcNat + 4 ≤ baseNat + img.codeSize then
    let off := pcNat - baseNat
    let word := readU32LE img.text off
    match decodeWord word with
    | none => .unimplemented s!"stepBRo: undecodable word at offset {off}"
    | some dec =>
      match decodeToKraken img.text off dec with
      | none => .unimplemented s!"stepBRo: unsupported op at offset {off}"
      | some ins =>
        if opClean ins.operation then
          letI : Labels := ⟨fun _ => none⟩
          let p : Std.Rco Int64 := ⟨st.pc, st.pc + Int64.ofNat 4⟩
          ins.interp st.data p
            (fun data' => ret ⟨data', st.pc + Int64.ofNat 4⟩)
            (fun tgt data' => ret ⟨data', tgt⟩)
        else
          .unimplemented s!"stepBRo: ABI-unsafe op at offset {off}"
  else
    .unimplemented s!"stepBRo: PC/page alignment fault at offset {pcNat - baseNat}"

/-- Single-step AArch64 NX byte-fetching machine semantics (`stepBRo`). -/
@[expose] public def stepBRo (img : RoCodeImage) (baseAddr : Int64) (st : MachineState)
    (ret : MachineState → Effects) : Effects :=
  stepBRoCore execArm64CodeRo
    (fun off => s!"stepBRo: NX fetch violation in .rodata/pool at offset {off}")
    img baseAddr st ret

/-- Open-world 4-way AArch64 NX byte-fetching transition (`stepBRoOpenCore`); reduces
definitionally to `stepBRo` when `openEnv = OpenCodeEnv.empty`. -/
@[expose] public def stepBRoOpen (openEnv : OpenCodeEnv MachineData 64)
    (img : RoCodeImage) (baseAddr : Int64) (st : MachineState)
    (ret : MachineState → Effects) : Effects :=
  stepBRoOpenCore execArm64CodeRo
    (fun off => s!"stepBRo: NX fetch violation in .rodata/pool at offset {off}")
    openEnv img baseAddr st ret

public theorem stepBRoOpen_empty (img : RoCodeImage) (baseAddr : Int64) (st : MachineState)
    (ret : MachineState → Effects) :
    stepBRoOpen OpenCodeEnv.empty img baseAddr st ret = stepBRo img baseAddr st ret := rfl

public theorem stepBRoOpen_nx_fault {openEnv : OpenCodeEnv MachineData 64}
    {img : RoCodeImage} {baseAddr : Int64} {st : MachineState} {Q : MachineState → Prop}
    (hge : baseAddr.toUInt64.toNat + img.codeSize ≤ st.pc.toUInt64.toNat)
    (hlt : st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) :
    ¬ (stepBRoOpen openEnv img baseAddr st .done).All Q :=
  stepBRoOpenCore_nx_fault hge hlt

/-- Omnisemantic weakest-precondition step dual to `stepBRo`. -/
@[expose] public def byteStep1Ro (img : RoCodeImage) (baseAddr : Int64) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  (stepBRo img baseAddr st .done).All post

/-- Operational single-step relation dual to `byteStep1Ro`. -/
@[expose] public def byteStepRelRo (img : RoCodeImage) (baseAddr : Int64)
    (st st' : MachineState) : Prop :=
  arm64EffectsReach st' (stepBRo img baseAddr st .done)

/-- **Formal NX enforcement:** any fetch from `[baseAddr + img.codeSize, baseAddr + img.text.size)`
faults (`.unimplemented`), so `byteStep1Ro` is provably `False`. -/
public theorem stepBRo_nx_fault {img : RoCodeImage} {baseAddr : Int64} {st : MachineState}
    {Q : MachineState → Prop}
    (hge : baseAddr.toUInt64.toNat + img.codeSize ≤ st.pc.toUInt64.toNat)
    (hlt : st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) :
    ¬ byteStep1Ro img baseAddr st Q :=
  stepBRoCore_nx_fault hge hlt

public theorem byteStepRelRo_sound {img : RoCodeImage} {baseAddr : Int64} {st st' : MachineState}
    {P : MachineState → Prop} (hstep : byteStep1Ro img baseAddr st P)
    (hr : byteStepRelRo img baseAddr st st') : P st' :=
  arm64EffectsReach_sound (stepBRo img baseAddr st .done) hstep hr

public theorem byteStepRelRo_exists {img : RoCodeImage} {baseAddr : Int64} {st : MachineState}
    {P : MachineState → Prop} (hstep : byteStep1Ro img baseAddr st P) :
    ∃ st', byteStepRelRo img baseAddr st st' ∧ P st' :=
  arm64EffectsReach_exists (stepBRo img baseAddr st .done) hstep

/-- Multi-step operational trace relation (`byteStepRelRo*`) under `stepBRo`. -/
public abbrev ByteStepsRo (img : RoCodeImage) (baseAddr : Int64) :
    MachineState → MachineState → Prop :=
  Steps (fun (_ : Unit) => byteStepRelRo img baseAddr) ()

public theorem byteRo_eventually_exists_steps {img : RoCodeImage} {baseAddr : Int64}
    {P : MachineState → Prop} {st₀ : MachineState}
    (hev : Eventually (byteStep1Ro img baseAddr) P st₀) :
    ∃ st', ByteStepsRo img baseAddr st₀ st' ∧ P st' :=
  eventually_exists_steps (e := ()) (step1 := fun _ => byteStep1Ro img baseAddr)
    (stepRel := fun _ => byteStepRelRo img baseAddr) byteStepRelRo_exists hev

public theorem byteRo_stepRel_stutter_of_ra_outside {img : RoCodeImage} {baseAddr ra : Int64}
    (hcle : img.codeSize ≤ img.text.size)
    (hra : RaOutsideImage baseAddr img.text.size ra) :
    ∀ st st', st.pc = ra → (byteStepRelRo img baseAddr st st' ↔ st' = st) :=
  byteRo_stepRel_stutter_of_ra_outside_core hcle hra

public theorem byteRo_eventually_sound_at_ra {img : RoCodeImage} {baseAddr ra : Int64}
    (hcle : img.codeSize ≤ img.text.size)
    (hra : RaOutsideImage baseAddr img.text.size ra) {P : MachineState → Prop}
    {st₀ st' : MachineState}
    (hev : Eventually (byteStep1Ro img baseAddr) (fun st => st.pc = ra ∧ P st) st₀)
    (hsteps : ByteStepsRo img baseAddr st₀ st') (hpc : st'.pc = ra) : P st' :=
  byteRo_eventually_sound_at_ra_core hcle hra hev hsteps hpc

/-! ## 2. Page-Aligned SLRO Conforming Call & Closed `byteSemRo : RoNativeSem` -/

/-- Page-aligned (`baseAddr % 4096 = 0`) AAPCS64 AArch64 conforming call with immutable `.rodata`
bytes `Eq (img.roMemAt baseAddr)` separated in `s.dmem` alongside the caller frame `R`. -/
@[expose] public def Arm64ConformingCallRo (img : RoCodeImage) (baseAddr : Int64)
    (abi : NativeAbi) (ins : NativeInputs)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop) : Prop :=
  ConformingCallRo arm64Machine img baseAddr abi ins inBufs scrBufs s ra bound R

public theorem Arm64ConformingCallRo.shrink_bound {img : RoCodeImage} {baseAddr : Int64}
    {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : MachineData} {ra : Int64}
    {maxStack bound : Nat} {R : Mem 64 → Prop}
    (hconf : Arm64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hble : bound ≤ maxStack) (hM : maxStack < 2 ^ 64) :
    ∃ R', Arm64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra bound R' :=
  ConformingCallRo.shrink_bound hconf hble hM

/-- Existence of a valid page-aligned NX conforming call site for every `domOk`-valid input. -/
@[expose] public def Arm64HostConfExRo (img : RoCodeImage) (entry : String)
    (abi : NativeAbi) (domOk : NativeDom) (maxStack : Nat) : Prop :=
  HostConfExRo arm64Machine img entry abi domOk maxStack

/-- **Host-free AArch64 NX `.rodata` byte-fetching native semantics.** -/
@[expose] public def byteSemRo : RoNativeSem :=
  mkByteSemRo arm64Machine byteStep1Ro byteStepRelRo
    byteStepRelRo_sound (fun {_ _ _ _} => byteStepRelRo_exists)
    (fun hcle hra => byteRo_stepRel_stutter_of_ra_outside hcle hra)

public theorem byteSemRo_arch : byteSemRo.arch = .aarch64 := rfl

/-- **Host-free AArch64 NX relocated `.data.rel.ro` + `fnAddr` + `callInd` byte-fetching native
semantics.** Reduces to `byteSemRo` whenever `img.roRelocs = []`. -/
@[expose] public def byteSemRoRel : RoNativeSem :=
  mkByteSemRoRel arm64Machine byteStep1Ro byteStepRelRo
    byteStepRelRo_sound (fun {_ _ _ _} => byteStepRelRo_exists)
    (fun hcle hra => byteRo_stepRel_stutter_of_ra_outside hcle hra)

public theorem byteSemRoRel_arch : byteSemRoRel.arch = .aarch64 := rfl

public theorem arm64_conformingCallRoRel_of_dom {img : RoCodeImage} {extAddr : CodeAddrEnv}
    {entry : String} {abi : NativeAbi} {maxBytes : Nat}
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hmax : maxBytes ≤ maxNativeArenaBytes) :
    HostConfExRoRel arm64Machine img extAddr entry abi
      (nativeArenaDom abi maxBytes) maxNativeStack :=
  conformingCallRoRel_of_dom_core arm64Machine rfl arm64LowInitOk hcr hrt hsz63 hent hmax

/-- Construct an explicit 4 KiB page-aligned (`baseAddr = 2^63`) AAPCS64 AArch64 NX conforming
call site for any `nativeArenaDom`-valid input on an image with `< 2^63` bytes. -/
public theorem arm64_conformingCallRo_of_dom {img : RoCodeImage} {entry : String} {abi : NativeAbi}
    {maxBytes : Nat}
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hmax : maxBytes ≤ maxNativeArenaBytes) :
    Arm64HostConfExRo img entry abi (nativeArenaDom abi maxBytes) maxNativeStack :=
  conformingCallRo_of_dom_core arm64Machine rfl arm64LowInitOk hcr hrt hsz63 hent hmax

/-! ## 3. Contiguous `[code | pool | pad | .rodata]` Builder & Host-to-`byteSemRo` Bridge -/

public section
export LeanQbe.T.Native (roEntriesOrdered)
end

/-- Build trailing `.byteArray` / `.label` directives slicing `bytes` from `cur` to `bytes.size`
with `.label nm` placed at each entry's exact offset `absOff`. -/
@[expose] public def arm64RoTailDirsAux :
    ByteArray → Nat → List (String × Nat × Nat × Nat) → _root_.Program :=
  roTailDirsAuxGen

/-- Trailing data/label directives matching `ablob.bytes[ablob.codeEnd..ablob.bytes.size]`. -/
@[expose] public def arm64RoTailDirs (ablob : Arm64RoBlob) : _root_.Program :=
  arm64RoTailDirsAux ablob.bytes ablob.codeEnd ablob.roEntries

/-- Every directive in a data-only tail (`arm64RoTailDirs`) is `.label` or `.byteArray`. -/
@[expose] public def isDataOnlyArmProg : _root_.Program → Bool := isDataOnlyProgGen

/-- Check whether a directive is `.label nm`. -/
@[expose] public def isLabelNamed : String → _root_.Directive → Bool := isLabelNamedGen

/-- Assemble AArch64 `code` + `.rodata`/`.data.rel.ro` definitions `ds` into a validated NX
`RoCodeImage` via `Arm64/AsmV2.assembleArm64RoReloc` (`ADRP + ADD :lo12:`). -/
@[expose] public def assembleArm64RoCodeImage (globals : List String)
    (code : _root_.Program) (ds : List RodataDef) : Except String (RoCodeImage × Arm64RoBlob) := do
  let ablob ← assembleArm64RoReloc code ds {}
  if !(ablob.bytes.size < 2 ^ 63) then
    throw "assembleArm64RoCodeImage: code image exceeds 2^63 bytes"
  if (code.map arm64DirSize).sum != ablob.codeEnd then
    throw "assembleArm64RoCodeImage: code size mismatch"
  if !roEntriesOrdered ablob.codeEnd ablob.bytes.size ablob.roEntries then
    throw "assembleArm64RoCodeImage: .rodata entries not ordered within image"
  if !(ablob.allLabels.all fun p => decide (p.2 ≤ ablob.bytes.size)) then
    throw "assembleArm64RoCodeImage: label offset out of image bounds"
  let tail := arm64RoTailDirs ablob
  if !listNodup ((code ++ tail).definedLabels) then
    throw "assembleArm64RoCodeImage: duplicate label in assembled program"
  if !(ablob.codeLabels.all fun p => code.any (isLabelNamed p.1)) then
    throw "assembleArm64RoCodeImage: missing code label in directives"
  if !(ablob.allLabels.all fun p =>
      match lookupLabel ablob.codeLabels p.1 with
      | some off => off == p.2
      | none => (ablob.roEntries.find? (·.1 == p.1)).map (·.2.1) == some p.2) then
    throw "assembleArm64RoCodeImage: allLabels mismatch"
  let entries ← globals.mapM fun g =>
    match lookupLabel ablob.codeLabels g with
    | some off => Except.ok (g, off)
    | none => Except.error s!"assembleArm64RoCodeImage: missing entry symbol '{g}'"
  let roRelocs := match packRodataImage ds with | .ok p => p.relocs | .error _ => []
  let roImg : RoCodeImage := {
    arch := .aarch64
    text := ablob.bytes
    codeSize := ablob.codeEnd
    rodataOff := ablob.roStart
    entries
    roEntries := ablob.roEntries
    roRelocs
  }
  if roImg.nxValid globals then .ok (roImg, ablob)
  else .error "assembleArm64RoCodeImage: NX validity check failed"

/-- Host-loading witness for a contiguous 4 KiB page-aligned NX AArch64 `RoCodeImage` grounded in
the `148` official Arm `ISA_A64_xml` `<regdiagram>` rows (`ArmXmlKrakenPageDecodeRel`). Enforces
`baseAddr % 4096 = 0` so `ADRP + ADD :lo12:` page-relative label resolution matches hardware. -/
public structure Arm64V2RoCodeLoaded (img : RoCodeImage) (baseAddr : Int64) (h : _root_.Host) :
    Prop where
  arch_eq : img.arch = .aarch64
  base_aligned_4096 : baseAddr.toUInt64.toNat % 4096 = 0
  fits_addr : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64
  layout_start : h.layout.start = baseAddr
  labels_unique : @_root_.Host.LabelsUnique h
  refines_prog : ∃ (labelsNat : String → Option Nat) (poolAddr : UInt64 → Option Nat),
    Arm64PoolSound img.text poolAddr ∧
    (∀ sym tgt, labelsNat sym = some tgt → tgt ≤ img.text.size) ∧
    CodeBlobRefinesProg (ArmXmlKrakenPageDecodeRel baseAddr labelsNat poolAddr) 4 arm64EvalWord
      arm64LabelsOf h.prog h.layout.toSpec (CodeBlob.mkChecked .aarch64 img.text)
  entry_addr : ∀ e ∈ img.entries,
    ∃ k : Nat, h.prog[k]? = some (.label e.1) ∧
      Kraken.Executable.sizeBefore h.exe k = e.2 ∧
      (letI := h; Labels.label! e.1 = baseAddr + Int64.ofNat e.2)

public theorem Arm64V2RoCodeLoaded.entry_label_eq {img : RoCodeImage} {baseAddr : Int64}
    {h : _root_.Host} (hload : Arm64V2RoCodeLoaded img baseAddr h)
    {entry : String} {off : Nat} (hent : img.entry? entry = some off) :
    (letI := h; Labels.label! entry = baseAddr + Int64.ofNat off) ∧
    armTarget.Defined h entry := by
  obtain ⟨k, hk, _, hlbl⟩ := hload.entry_addr (entry, off) (roImage_entry?_mem img hent)
  exact ⟨hlbl, k, hk⟩

private theorem sizeBefore_code_mod4 {h : _root_.Host} {code tail : _root_.Program}
    (hprog : h.prog = code ++ tail)
    (hlayout : h.layout.toSpec = mkArm64V2Layout h.layout.toSpec.start)
    (hno : noLitAddrProgRo code = true) :
    ∀ k ≤ code.length, (Kraken.Executable.sizeBefore (@Host.exe h) k) % 4 = 0 := by
  intro k hk
  induction k with
  | zero => simp [Kraken.Executable.sizeBefore]
  | succ k ih =>
    have hlt : k < code.length := by omega
    have hpk : h.prog[k]? = some code[k] := by
      rw [hprog, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    have hget : (Kraken.Executable.program (@Host.exe h))[k]? =
        some ⟨code[k], h.layout.size k⟩ := by
      rw [@Host.exe_getElem? h k, hpk]; rfl
    rw [Kraken.Executable.sizeBefore_succ (@Host.exe h) hget]
    have hih := ih (by omega)
    have hszMod : h.layout.size k % 4 = 0 := by
      unfold Kraken.Layout.size; rw [hpk]
      have hinstr4 : h.layout.instrSize k = 4 :=
        congrFun (congrArg Kraken.LayoutSpec.instrSize hlayout) k
      have hdir := List.all_eq_true.mp hno code[k] (List.getElem_mem hlt)
      cases hd : code[k] with
      | instr _ => simp only [hinstr4]
      | label _ => rfl
      | byteArray _ | word _ _ => simp only [hd, noLitAddrDirRo, beq_iff_eq] at hdir; exact hdir
    dsimp only; omega

private noncomputable abbrev arm64ByteSemRoOps : ByteSemRoOps _root_.Instr ConstExpr Effects where
  mach := arm64Machine
  RoLoaded := Arm64V2RoCodeLoaded
  HostExtra := fun baseAddr h => h.layout.toSpec = mkArm64V2Layout baseAddr
  ImageExtra := fun img => img.text.size < 2 ^ 63
  BaseOk := fun b => b.toUInt64.toNat % 4096 = 0
  CodeClean := fun code => noLitAddrProgRo code = true
  byteSemRo := byteSemRo
  stepBRoDone := fun img baseAddr st => stepBRo img baseAddr st .done
  doneEff := Kraken.Effects.done
  effAll := fun e P => Kraken.Effects.All P e
  progOf := @Host.prog
  layoutOf := @Host.layout
  exeOf := @Host.exe
  interpOf := fun h => @_root_.Directives.interp (Kraken.Executable.labels (@Host.exe h))

private theorem arm64ByteSemRoBridge : ByteSemRoBridge arm64ByteSemRoOps where
  hBaseOf4096 := id
  hImageOfSz63 := id
  hDoneMk := fun _ => rfl
  hStep1 := fun _ _ _ => rfl
  hallDone := fun _ _ h => h
  hExeGetElem := fun h k => @Host.exe_getElem? h k
  hLoadStart := fun hload => hload.layout_start
  hLoadFits := fun hload => hload.fits_addr
  hEntryLabel := fun hload hent => (hload.entry_label_eq hent).1
  hPcIff := fun _ _ => Iff.rfl
  hNil := fun _ _ _ _ => rfl
  hStepInert := fun h k d _ data pc ret hpk hsz => by
    dsimp only [_root_.Directives.interp]
    exact @inert_of_size_zero h.prog h.layout (Kraken.Executable.labels (@Host.exe h)) k d hpk hsz
      data ⟨pc, pc + Int64.ofNat (h.layout.size k)⟩ _ ret
  hPre := fun h _ _ hc hp => @Host.directivesAtAddress_addrOf h _ _ hc hp
  hByteArrayFail := fun _ _ _ _ _ _ hneEmpty => by
    dsimp only [ByteSemRoOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hneEmpty]; exact id
  hWordFail := fun _ _ _ _ _ _ _ => by
    dsimp only [ByteSemRoOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    exact id
  hStepBRoDoneRa := @fun _ _ _ hcle hra _ hpc =>
    stepBRoCore_done_of_ra_outside (execCode := execArm64CodeRo)
      (nxMsg := fun off => s!"stepBRo: NX fetch violation in .rodata/pool at offset {off}")
      hcle hra hpc
  hStepInstrRo := fun {img baseAddr h code tail st k ins} hprog hlayout _ hcle hsz hbase4096 hload
      hno hkCode hpkCode hpk hoffSz hpc => by
    let exe := @Host.exe h
    have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
    have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
    rcases hload.refines_prog with ⟨labelsNat, poolAddr, hpool, hlb, href⟩
    have hrefK := href.2.2 k hklt; simp only [hdk] at hrefK
    have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
      unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
    have hsz4 : h.layout.size k = 4 := hszEq.trans (hrefK.2.2 []).2.1
    let off := Kraken.Executable.sizeBefore exe k
    have hoff4Code : off + 4 ≤ img.codeSize := by dsimp only [off, exe] at hoffSz ⊢; omega
    have hoff4 : off + 4 ≤ img.text.size := Nat.le_trans hoff4Code hcle
    have hpcBase : st.pc = baseAddr + Int64.ofNat off := by
      have hpc' : st.pc = Kraken.Executable.addrOf exe k := hpc
      rw [hpc']; change Kraken.Executable.startAddr exe + Int64.ofNat off = _
      have hs : Kraken.Executable.startAddr exe = baseAddr := hload.layout_start
      rw [hs]
    have hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 := hload.fits_addr
    have hpcNat : st.pc.toUInt64.toNat = baseAddr.toUInt64.toNat + off := by
      rw [hpcBase]; exact pcNat_add_off hfit (by omega)
    have hoffMod : off % 4 = 0 :=
      sizeBefore_code_mod4 hprog (by rw [hlayout]; rfl) hno k (Nat.le_of_lt hkCode)
    have hinRange : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
        st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.codeSize := by omega
    have halignCond : baseAddr.toUInt64.toNat % 4096 = 0 ∧
        st.pc.toUInt64.toNat % 4 = 0 ∧
        st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.codeSize := by omega
    have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by omega
    have hnoIns : noLitAddrInstrRo ins = true := noLitAddrInstrRo_of_getElem? hno hpkCode
    have hopClean : opClean ins.operation = true := opClean_of_noLitAddrProgRo_getElem? hno hpkCode
    have htail := hrefK.2.2 (img.text.extract (off + 4) img.text.size).data.toList
    have haddrEq : (h.layout.toSpec.apply h.prog).addrOf k = baseAddr + Int64.ofNat off := by
      change h.layout.start + Int64.ofNat off = _; rw [hload.layout_start]
    rw [← hszEq, hsz4, haddrEq] at htail; dsimp only [CodeBlob.mkChecked] at htail
    change ArmXmlKrakenPageDecodeRel baseAddr labelsNat poolAddr
      ((img.text.extract off (off + 4)).data.toList ++
        (img.text.extract (off + 4) img.text.size).data.toList)
      4 ins (baseAddr + Int64.ofNat off) (arm64LabelsOf exe) at htail
    obtain ⟨_, dec, ins', hdec, hins', hopCleanEq, hinterp⟩ :=
      instr_interp_eq_of_decodeRel_ro (L := Kraken.Executable.labels exe)
        (dummy := ⟨fun _ => none⟩) hpool hbase4096 hfit hsz hlb hoff4 hnoIns htail st.data
        (fun data' => Kraken.Effects.done ⟨data', st.pc + Int64.ofNat 4⟩)
        (fun tgt data' => Kraken.Effects.done ⟨data', tgt⟩)
    have hopClean' : opClean ins'.operation = true := hopCleanEq.trans hopClean
    have hpEq : (⟨baseAddr + Int64.ofNat off, baseAddr + Int64.ofNat (off + 4)⟩ : Std.Rco Int64) =
        ⟨st.pc, st.pc + Int64.ofNat 4⟩ := by
      rw [hpcBase]; congr 1
      apply int64_eq_of_toBitVec_eq
      simp [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.add_assoc]
    rw [hpEq] at hinterp
    have hright : stepBRo img baseAddr st .done =
        (@_root_.Instr.interp ⟨fun _ => none⟩ ins' st.data
          ⟨st.pc, st.pc + Int64.ofNat 4⟩
          (fun data' => Kraken.Effects.done ⟨data', st.pc + Int64.ofNat 4⟩)
          (fun tgt data' => Kraken.Effects.done ⟨data', tgt⟩)) := by
      unfold stepBRo stepBRoCore execArm64CodeRo; dsimp only
      change decodeWord (readU32LE img.text off) = some dec at hdec
      change decodeToKraken img.text off dec = some ins' at hins'
      rw [dite_eq_left hinRange, dite_eq_left halignCond, hoffDiff, hdec]
      dsimp only; rw [hins']; simp only [hopClean', ↓reduceIte]
    dsimp only [ByteSemRoOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact hinterp.trans hright.symm
  hByteRoWp := fun _ _ _ _ _ => Iff.rfl
  hByteRoArch := rfl

/-- Lift any safe host `Eventually (step1 (@Host.exe h))` proof targeting `ra` (outside the image)
directly to 4 KiB page-aligned NX `Eventually (byteStep1Ro img baseAddr)`. -/
public theorem eventually_byteStep1Ro_of_host
    {img : RoCodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    {code tail : _root_.Program}
    (hprog : h.prog = code ++ tail)
    (hlayout : h.layout.toSpec = mkArm64V2Layout baseAddr)
    (hcodeEnd : Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize)
    (hcle : img.codeSize ≤ img.text.size)
    (hsz : img.text.size < 2 ^ 63)
    (hbase4096 : baseAddr.toUInt64.toNat % 4096 = 0)
    (hload : Arm64V2RoCodeLoaded img baseAddr h)
    (hno : noLitAddrProgRo code = true)
    (hdata : isDataOnlyArmProg tail = true)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} (hP : ∀ st, P st → st.pc = ra)
    {st₀ : MachineState} (hev : Eventually (step1 (@Host.exe h)) P st₀) :
    Eventually (byteStep1Ro img baseAddr) P st₀ :=
  arm64ByteSemRoBridge.eventually_byteStep1Ro_of_host hprog hlayout hcodeEnd hcle hsz
    hbase4096 hload hno hdata hra hP hev

/-- **Closed Host-Free AArch64 NX `RoCodeImage` Lifting Theorem (`<= std3`):**
lifts any per-base `armTarget.FnSpecRo` + `Arm64V2RoCodeLoaded` directly to a
completely closed, host-free `RoCodeImage.Spec byteSemRo` specification. -/
public theorem spec_byteSemRo_of_fnSpecRo
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {code tail : _root_.Program}
    {hostOf : Int64 → _root_.Host}
    (harch : img.arch = .aarch64)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (hscr : abi.scratchWellFormed = true)
    (hno : noLitAddrProgRo code = true)
    (hdata : isDataOnlyArmProg tail = true)
    (hconfEx : Arm64HostConfExRo img entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      h.prog = code ++ tail ∧
      h.layout.toSpec = mkArm64V2Layout baseAddr ∧
      Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
      Arm64V2RoCodeLoaded img baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        armTarget.FnSpecRo h (img.roStateAt baseAddr) entry spec bound nX ∧
        (∀ ins, domOk ins = true → ∀ inBufs scrBufs,
          ArenaMatchesInputs inBufs ins →
          ArenaMatchesScratch scrBufs abi.scratch →
          ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
            (img.roMemAt baseAddr).inter m = ∅ →
            spec (nativeArgs inBufs scrBufs abi.args.toList) m
              (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧
                Q ins ⟨rets.1, outs⟩)
              (fun _ _ _ _ => False))) :
    img.Spec byteSemRo domOk entry abi Q :=
  arm64ByteSemRoBridge.spec_byteSemRo_of_fnSpecRo (code := code) (tail := tail) (hostOf := hostOf)
    harch hcr hrt hsz63 hbound hscr hno hdata hconfEx hspecFn

/-! ## 4. Verified Host-Family Builder from `assembleArm64RoCodeImage` -/

private theorem listNodup_nodup_arm : ∀ (xs : List String), listNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, listNodup_nodup_arm rest h.2⟩
    intro hm
    have hc : rest.contains x = true := List.contains_iff_mem.mpr hm
    rw [h.1] at hc; cases hc

private theorem dirsBytesSound_zero_refines {bytes : ByteArray}
    {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {baseAddr : Int64} {labels : Kraken.Label → Int64}
    (hbase4096 : baseAddr.toUInt64.toNat % 4096 = 0)
    (hlblMap : ∀ sym off, labelsNat sym = some off → labels sym = baseAddr + Int64.ofNat off) :
    ∀ (dirs : _root_.Program) (pc : Nat),
      pc + (dirs.map arm64DirSize).sum ≤ bytes.size →
      DirsBytesSoundPage {} bytes labelsNat poolAddr dirs pc →
      ∀ k (_hk : k < dirs.length),
        let off := pc + ((dirs.take k).map arm64DirSize).sum
        let d := dirs[k]
        match d with
        | .label l => labelsNat l = some off
        | .instr ins =>
          1 ≤ 4 ∧ 4 ≤ 4 ∧
          ∀ tail : List UInt8,
            ArmXmlKrakenPageDecodeRel baseAddr labelsNat poolAddr
              ((bytes.extract off (off + 4)).data.toList ++ tail) 4 ins
              (baseAddr + Int64.ofNat off) labels
        | .byteArray _ => False
        | .word _ _ => False
  | [], _, _, _, _, hk => by simp at hk
  | d :: rest, pc, hsz, hdbs, k, hk => by
    cases d with
    | label l =>
      rcases hdbs with ⟨_, hlk, hrest⟩
      simp only [Nat.mul_zero] at hlk hrest
      cases k with
      | zero => simpa using hlk
      | succ k' =>
        have hk' : k' < rest.length := by simp at hk; omega
        have hsz' : pc + (rest.map arm64DirSize).sum ≤ bytes.size := by
          simpa [arm64DirSize] using hsz
        simpa [arm64DirSize] using
          dirsBytesSound_zero_refines hbase4096 hlblMap rest pc hsz' hrest k' hk'
    | instr ins =>
      rcases hdbs with ⟨⟨dec, hdec, hm⟩, hrest⟩
      cases k with
      | zero =>
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
        refine ⟨by decide, by decide, fun tail => ⟨hbase4096, rfl, ?_⟩⟩
        have hpc4 : pc + 4 ≤ bytes.size := by
          simp only [List.map_cons, List.sum_cons, arm64DirSize] at hsz; omega
        exact ⟨readU32LE bytes pc, dec, pc,
          armDecodeWordList_of_readU32LE_local bytes pc hpc4 tail, hdec, rfl, hlblMap, hm⟩
      | succ k' =>
        have hk' : k' < rest.length := by simp at hk; omega
        have hsz' : (pc + 4) + (rest.map arm64DirSize).sum ≤ bytes.size := by
          simp only [List.map_cons, List.sum_cons, arm64DirSize] at hsz; omega
        have ih := dirsBytesSound_zero_refines hbase4096 hlblMap rest (pc + 4) hsz' hrest k' hk'
        simpa [arm64DirSize, Nat.add_assoc] using ih
    | byteArray _ => exact False.elim hdbs
    | word _ _ => exact False.elim hdbs

private theorem lookupLabel_mem_of_some {xs : List (String × Nat)} {k : String} {v : Nat}
    (h : lookupLabel xs k = some v) : (k, v) ∈ xs := by
  unfold lookupLabel at h
  cases hf : xs.find? (fun p => p.1 == k) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hname : p.1 = k := by simpa using List.find?_some hf
    rcases p with ⟨a, b⟩; dsimp only at hname h; subst hname; subst h; exact hmem

/-- Unpacked build witness of `assembleArm64RoCodeImage`. -/
public theorem assembleArm64RoCodeImage_spec (globals : List String)
    (code : _root_.Program) (ds : List RodataDef) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage globals code ds = .ok (img, ablob)) :
    assembleArm64RoReloc code ds {} = .ok ablob ∧
    img.arch = .aarch64 ∧
    img.text = ablob.bytes ∧
    img.codeSize = ablob.codeEnd ∧
    img.rodataOff = ablob.roStart ∧
    img.roEntries = ablob.roEntries ∧
    img.codeSize ≤ img.rodataOff ∧
    img.rodataOff ≤ img.text.size ∧
    img.text.size < 2 ^ 63 ∧
    (code.map arm64DirSize).sum = ablob.codeEnd ∧
    roEntriesOrdered ablob.codeEnd ablob.bytes.size ablob.roEntries = true ∧
    (∀ sym tgt, lookupLabel ablob.allLabels sym = some tgt → tgt ≤ ablob.bytes.size) ∧
    ((code ++ arm64RoTailDirs ablob).definedLabels).Nodup ∧
    (∀ p ∈ ablob.codeLabels, ∃ k < code.length, code[k]? = some (.label p.1)) ∧
    (∀ p ∈ ablob.allLabels,
      match lookupLabel ablob.codeLabels p.1 with
      | some off => off = p.2
      | none => (ablob.roEntries.find? (·.1 == p.1)).map (·.2.1) = some p.2) ∧
    (∀ e ∈ img.entries, lookupLabel ablob.codeLabels e.1 = some e.2) ∧
    img.nxValid globals = true := by
  unfold assembleArm64RoCodeImage at hbuild
  simp only [bind, Except.bind] at hbuild
  cases ha : assembleArm64RoReloc code ds {} with
  | error _ => simp [ha] at hbuild
  | ok b =>
    simp only [ha] at hbuild
    by_cases hsz63 : b.bytes.size < 2 ^ 63
    · simp only [hsz63, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
      by_cases hcs : (code.map arm64DirSize).sum = b.codeEnd
      · have hcsNe : ((code.map arm64DirSize).sum != b.codeEnd) = false := by simp [hcs]
        simp only [hcsNe, Bool.false_eq_true, ↓reduceIte] at hbuild
        by_cases hord : roEntriesOrdered b.codeEnd b.bytes.size b.roEntries = true
        · simp only [hord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
          by_cases hlbAll : (b.allLabels.all fun p => decide (p.2 ≤ b.bytes.size)) = true
          · simp only [hlbAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
            by_cases hnd :
                listNodup (_root_.Program.definedLabels (code ++ arm64RoTailDirs b)) = true
            · simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
              by_cases hclIn : (b.codeLabels.all fun p => code.any (isLabelNamed p.1)) = true
              · simp only [hclIn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
                by_cases halMatch : (b.allLabels.all fun p =>
                    match lookupLabel b.codeLabels p.1 with
                    | some off => off == p.2
                    | none => (b.roEntries.find? (·.1 == p.1)).map (·.2.1) == some p.2) = true
                · simp only [halMatch, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
                  cases hent : globals.mapM (fun g => match lookupLabel b.codeLabels g with
                      | some off => Except.ok (g, off)
                      | none =>
                        Except.error s!"assembleArm64RoCodeImage: missing entry symbol '{g}'") with
                  | error _ => simp [hent] at hbuild
                  | ok entries =>
                    simp only [hent] at hbuild
                    let roRelocs :=
                      match packRodataImage ds with | .ok p => p.relocs | .error _ => []
                    let roImg : RoCodeImage := {
                      arch := .aarch64
                      text := b.bytes
                      codeSize := b.codeEnd
                      rodataOff := b.roStart
                      entries
                      roEntries := b.roEntries
                      roRelocs
                    }
                    by_cases hnx : roImg.nxValid globals = true
                    · simp only [roImg, roRelocs, hnx, ↓reduceIte, Except.ok.injEq,
                        Prod.mk.injEq] at hbuild
                      rcases hbuild with ⟨rfl, rfl⟩
                      have hok := RoImageOk.of_nxValid hnx
                      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hok.code_le_ro, hok.ro_le_size, hsz63,
                        hcs, hord, ?_, listNodup_nodup_arm _ hnd, ?_, ?_,
                        mapM_lookup_entries_mem globals entries hent, hnx⟩
                      · intro sym tgt hlk
                        exact of_decide_eq_true
                          (List.all_eq_true.mp hlbAll (sym, tgt) (lookupLabel_mem_of_some hlk))
                      · intro p hp
                        have hany := List.all_eq_true.mp hclIn p hp
                        obtain ⟨d, hdMem, hdEq⟩ := List.any_eq_true.mp hany
                        obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hdMem
                        cases hd : d with
                        | label l =>
                          rw [hd] at hdEq; simp only [isLabelNamed, isLabelNamedGen] at hdEq
                          have hle := beq_iff_eq.mp hdEq; subst hle
                          exact ⟨k, hk, by rw [List.getElem?_eq_getElem hk, hdk, hd]⟩
                        | instr _ | byteArray _ | word _ _ =>
                          rw [hd] at hdEq; simp [isLabelNamed, isLabelNamedGen] at hdEq
                      · intro p hp
                        have hm := List.all_eq_true.mp halMatch p hp
                        cases hlk : lookupLabel b.codeLabels p.1 <;> rw [hlk] at hm <;>
                          exact beq_iff_eq.mp hm
                    · simp [roImg, roRelocs, Bool.eq_false_iff.mpr hnx] at hbuild
                · simp [Bool.eq_false_iff.mpr halMatch] at hbuild
              · simp [Bool.eq_false_iff.mpr hclIn] at hbuild
            · simp [Bool.eq_false_iff.mpr hnd] at hbuild
          · simp [Bool.eq_false_iff.mpr hlbAll] at hbuild
        · simp [Bool.eq_false_iff.mpr hord] at hbuild
      · have hcsNe : ((code.map arm64DirSize).sum != b.codeEnd) = true := by simp [hcs]
        simp [hcsNe] at hbuild
    · simp [hsz63] at hbuild

/-- Construct a verified Kraken AArch64 `Host` family from any `assembleArm64RoCodeImage` build. -/
@[expose, instance_reducible] public def arm64RoHostOfBuild (globals : List String)
    (code : _root_.Program) (ds : List RodataDef) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage globals code ds = .ok (img, ablob))
    (baseAddr : Int64) : _root_.Host :=
  let prog := code ++ arm64RoTailDirs ablob
  have hsmall : ((mkArm64V2Layout baseAddr).apply prog).sizeBefore prog.length < 2 ^ 64 := by
    have hsp := assembleArm64RoCodeImage_spec globals code ds img ablob hbuild
    rw [arm64V2Layout_sizeBefore_eq_sum]
    simp only [prog, arm64RoTailDirs, arm64RoTailDirsAux,
      List.take_of_length_le (Nat.le_refl _), List.map_append, List.sum_append]
    rw [hsp.2.2.2.2.2.2.2.2.2.1,
      roTailDirsAuxGen_size_sum arm64DirSize (fun _ => rfl) (fun _ => rfl) ablob.bytes
        ablob.codeEnd ablob.roEntries hsp.2.2.2.2.2.2.2.2.2.2.1]
    have hle := hsp.2.2.2.2.2.2.1
    have hle2 := hsp.2.2.2.2.2.2.2.1
    have h63 := hsp.2.2.2.2.2.2.2.2.1
    rw [hsp.2.2.2.1, hsp.2.2.2.2.1] at hle
    rw [hsp.2.2.1, hsp.2.2.2.2.1] at hle2
    rw [hsp.2.2.1] at h63
    omega
  mkArm64V2Host prog (mkArm64V2Layout baseAddr) hsmall

/-- Every `assembleArm64RoCodeImage` build yields `Arm64V2RoCodeLoaded` (148 official Arm
`ISA_A64_xml` rows + `ADRP + ADD :lo12:` page-aligned resolution via `ArmXmlKrakenPageDecodeRel`) +
`armTarget.RoAddrOk` + exact `codeSize` boundary at every 4 KiB-aligned non-wrapping `baseAddr`. -/
public theorem arm64RoHostOfBuild_loaded (globals : List String)
    (code : _root_.Program) (ds : List RodataDef) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage globals code ds = .ok (img, ablob))
    (baseAddr : Int64) (hbase4096 : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := arm64RoHostOfBuild globals code ds img ablob hbuild baseAddr
    h.prog = code ++ arm64RoTailDirs ablob ∧
    h.layout.toSpec = mkArm64V2Layout baseAddr ∧
    isDataOnlyArmProg (arm64RoTailDirs ablob) = true ∧
    Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
    Arm64V2RoCodeLoaded img baseAddr h ∧
    armTarget.RoAddrOk h (img.roStateAt baseAddr) := by
  obtain ⟨ha, harch, htxt, hcsEq, hroOffEq, hroEntEq, hcr, hrt, hsz63, hcodeSum, hord, hlbBnd,
    hndDef, hclIn, halMatch, hentMem, _⟩ :=
    assembleArm64RoCodeImage_spec globals code ds img ablob hbuild
  obtain ⟨_, _, _, _, _, _, hdbs, hpoolRead⟩ :=
    assembleArm64RoReloc_sound code ds {} ablob ha
  let h := arm64RoHostOfBuild globals code ds img ablob hbuild baseAddr
  have hprog : h.prog = code ++ arm64RoTailDirs ablob := rfl
  have hlay : h.layout.toSpec = mkArm64V2Layout baseAddr := rfl
  have hdo : isDataOnlyArmProg (arm64RoTailDirs ablob) = true :=
    roTailDirsAuxGen_dataOnly ablob.bytes ablob.codeEnd ablob.roEntries
  have hu : @_root_.Host.LabelsUnique h :=
    @_root_.Host.labelsUnique_of_nodup h (hprog.symm ▸ hndDef)
  have hcodeLeBytes : ablob.codeEnd ≤ ablob.bytes.size := by
    rw [hcsEq, hroOffEq] at hcr; rw [htxt, hroOffEq] at hrt; omega
  have hcodeEnd : Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize := by
    change ((mkArm64V2Layout baseAddr).apply (code ++ arm64RoTailDirs ablob)).sizeBefore
      code.length = img.codeSize
    rw [arm64V2Layout_sizeBefore_eq_sum, List.take_append_of_le_length (Nat.le_refl _),
      List.take_of_length_le (Nat.le_refl _), hcodeSum, hcsEq]
  have htotSz : Kraken.Executable.sizeBefore (@Host.exe h) h.prog.length = img.text.size := by
    change ((mkArm64V2Layout baseAddr).apply (code ++ arm64RoTailDirs ablob)).sizeBefore
      (code ++ arm64RoTailDirs ablob).length = img.text.size
    rw [arm64V2Layout_sizeBefore_eq_sum, List.take_of_length_le (Nat.le_refl _),
      List.map_append, List.sum_append, hcodeSum]
    dsimp only [arm64RoTailDirs, arm64RoTailDirsAux]
    rw [roTailDirsAuxGen_size_sum arm64DirSize (fun _ => rfl) (fun _ => rfl)
      ablob.bytes ablob.codeEnd ablob.roEntries hord, htxt]
    omega
  have hcodeLblOff : ∀ k (hk : k < code.length) l, code[k]? = some (.label l) →
      lookupLabel ablob.allLabels l = some ((code.take k).map arm64DirSize).sum := by
    intro k hk l hck
    have hd := dirsBytesSound_zero_refines
      (baseAddr := baseAddr)
      (labels := fun sym => match lookupLabel ablob.allLabels sym with
        | some o => baseAddr + Int64.ofNat o | none => 0)
      hbase4096 (fun _ _ h => by simp [h])
      code 0 (by rw [Nat.zero_add, hcodeSum]; exact hcodeLeBytes) hdbs k hk
    have hdk : code[k] = .label l := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hck)
    simpa only [hdk, Nat.zero_add] using hd
  have hroEntryLabel : ∀ e ∈ ablob.roEntries,
      ∃ j < (arm64RoTailDirs ablob).length,
        h.prog[code.length + j]? = some (.label e.1) ∧
        Kraken.Executable.sizeBefore (@Host.exe h) (code.length + j) = e.2.1 ∧
        (letI := h; Labels.label! e.1 = baseAddr + Int64.ofNat e.2.1) := by
    intro e hmemE
    obtain ⟨j, hj, hgj, hoffJ⟩ :=
      roTailDirsAuxGen_has_label (Instr := _root_.Instr) (Const := ConstExpr)
        arm64DirSize (fun _ => rfl) (fun _ => rfl)
        ablob.bytes ablob.codeEnd ablob.roEntries hord e hmemE
    have hpk : h.prog[code.length + j]? = some (.label e.1) := by
      change (code ++ arm64RoTailDirs ablob)[code.length + j]? = _
      rw [List.getElem?_append_right (Nat.le_add_right _ _),
        show code.length + j - code.length = j by omega]
      exact hgj
    have hsb : Kraken.Executable.sizeBefore (@Host.exe h) (code.length + j) = e.2.1 := by
      change ((mkArm64V2Layout baseAddr).apply (code ++ arm64RoTailDirs ablob)).sizeBefore
        (code.length + j) = _
      rw [arm64V2Layout_sizeBefore_eq_sum, List.take_append,
        List.take_of_length_le (Nat.le_add_right _ _),
        show code.length + j - code.length = j by omega,
        List.map_append, List.sum_append, hcodeSum]
      exact hoffJ
    have hlab : (letI := h; Labels.label! e.1 = baseAddr + Int64.ofNat e.2.1) := by
      letI : _root_.Host := h
      exact (_root_.Host.label!_eq_addrOf_of_unique hu hpk).trans (by
        change baseAddr +
          Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) (code.length + j)) = _
        rw [hsb])
    exact ⟨j, hj, hpk, hsb, hlab⟩
  have hlblAddrOf : ∀ sym off, lookupLabel ablob.allLabels sym = some off →
      ∃ k < h.prog.length, h.prog[k]? = some (.label sym) ∧
        Kraken.Executable.sizeBefore (@Host.exe h) k = off ∧
        (letI := h; Labels.label! sym = baseAddr + Int64.ofNat off) := by
    intro sym off hlk
    have hm := halMatch (sym, off) (lookupLabel_mem_of_some hlk)
    cases hcl : lookupLabel ablob.codeLabels sym with
    | some offC =>
      rw [hcl] at hm; dsimp only at hm; subst hm
      obtain ⟨k, hk, hck⟩ := hclIn (sym, offC) (lookupLabel_mem_of_some hcl)
      have hoffEq : ((code.take k).map arm64DirSize).sum = offC :=
        Option.some.inj ((hcodeLblOff k hk sym hck).symm.trans hlk)
      have hpk : h.prog[k]? = some (.label sym) := by
        change (code ++ arm64RoTailDirs ablob)[k]? = _; rw [List.getElem?_append_left hk]; exact hck
      have hsb : Kraken.Executable.sizeBefore (@Host.exe h) k = offC := by
        change ((mkArm64V2Layout baseAddr).apply (code ++ arm64RoTailDirs ablob)).sizeBefore k = _
        rw [arm64V2Layout_sizeBefore_eq_sum, List.take_append_of_le_length (Nat.le_of_lt hk)]
        exact hoffEq
      have hlab : (letI := h; Labels.label! sym = baseAddr + Int64.ofNat offC) := by
        letI : _root_.Host := h
        exact (_root_.Host.label!_eq_addrOf_of_unique hu hpk).trans (by
          change baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) = _
          rw [hsb])
      exact ⟨k,
        by change k < (code ++ arm64RoTailDirs ablob).length; rw [List.length_append]; omega,
        hpk, hsb, hlab⟩
    | none =>
      rw [hcl] at hm; dsimp only at hm
      cases hf : ablob.roEntries.find? (·.1 == sym) with
      | none => rw [hf] at hm; cases hm
      | some e =>
        rw [hf] at hm; simp only [Option.map_some, Option.some.injEq] at hm
        have hnameE : e.1 = sym := by simpa using List.find?_some hf
        obtain ⟨j, hj, hpk, hsb, hlab⟩ := hroEntryLabel e (List.mem_of_find?_eq_some hf)
        rw [hnameE] at hpk hlab; rw [hm] at hsb hlab
        exact ⟨code.length + j,
          by change code.length + j < (code ++ arm64RoTailDirs ablob).length
             rw [List.length_append]; omega,
          hpk, hsb, hlab⟩
  have hlblMap : ∀ sym off, lookupLabel ablob.allLabels sym = some off →
      arm64LabelsOf (@Host.exe h) sym = baseAddr + Int64.ofNat off := fun sym off hlk =>
    (hlblAddrOf sym off hlk).choose_spec.2.2.2
  have hpoolSound : Arm64PoolSound img.text (lookupPoolAddrRo ablob) := by
    intro v a hpa
    unfold lookupPoolAddrRo at hpa
    cases hidx : ablob.poolEntries.idxOf? v with
    | none => rw [hidx] at hpa; cases hpa
    | some s =>
      rw [hidx] at hpa; simp only [Option.map_some, Option.some.injEq] at hpa; subst hpa
      have hidxSpec : ∀ (xs : List UInt64) (s : Nat), xs.idxOf? v = some s →
          ∃ hs : s < xs.length, xs[s]'hs = v := by
        intro xs
        induction xs with
        | nil => intro s hs; simp [List.idxOf?, List.findIdx?, List.findIdx?.go] at hs
        | cons x rest ih =>
          intro s hs; simp only [List.idxOf?, List.findIdx?_cons] at hs
          cases hxv : (x == v) with
          | true =>
            simp only [hxv, ↓reduceIte, Option.some.injEq] at hs
            subst hs; exact ⟨by simp, beq_iff_eq.mp hxv⟩
          | false =>
            simp only [hxv, Bool.false_eq_true, ↓reduceIte] at hs
            cases hr : List.findIdx? (· == v) rest with
            | none => rw [hr] at hs; cases hs
            | some s' =>
              rw [hr] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
              obtain ⟨hs', hv'⟩ := ih s' hr
              exact ⟨Nat.succ_lt_succ hs', hv'⟩
      obtain ⟨hslt, hval⟩ := hidxSpec ablob.poolEntries s hidx
      rw [htxt]; exact ⟨by omega, (hpoolRead s hslt).trans hval⟩
  have href : CodeBlobRefinesProg
      (ArmXmlKrakenPageDecodeRel baseAddr (lookupLabel ablob.allLabels) (lookupPoolAddrRo ablob))
      4 arm64EvalWord arm64LabelsOf h.prog h.layout.toSpec
      (CodeBlob.mkChecked .aarch64 img.text) := by
    refine ⟨htotSz.symm, by
      change Kraken.Executable.sizeBefore (@Host.exe h) h.prog.length < 2 ^ 64
      rw [htotSz]; exact Nat.lt_trans hsz63 (by decide), fun i hi => ?_⟩
    dsimp only [CodeBlob.mkChecked]
    by_cases hiC : i < code.length
    · have hget : h.prog[i] = code[i] := List.getElem_append_left hiC
      have hoff : Kraken.Executable.sizeBefore (@Host.exe h) i =
          ((code.take i).map arm64DirSize).sum := by
        change ((mkArm64V2Layout baseAddr).apply (code ++ arm64RoTailDirs ablob)).sizeBefore i = _
        rw [arm64V2Layout_sizeBefore_eq_sum, List.take_append_of_le_length (Nat.le_of_lt hiC)]
      have hpcEq : Kraken.Executable.addrOf (@Host.exe h) i =
          baseAddr + Int64.ofNat ((code.take i).map arm64DirSize).sum := by
        change baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) i) = _
        rw [hoff]
      have hd := dirsBytesSound_zero_refines hbase4096 hlblMap code 0
        (by rw [Nat.zero_add, hcodeSum]; exact hcodeLeBytes) hdbs i hiC
      simp only [Nat.zero_add] at hd; rw [hget]
      cases hc : code[i] with
      | label _ => rfl
      | instr ins =>
        rw [hc] at hd
        change 1 ≤ 4 ∧ 4 ≤ 4 ∧ ∀ tail,
          ArmXmlKrakenPageDecodeRel baseAddr (lookupLabel ablob.allLabels) (lookupPoolAddrRo ablob)
            ((img.text.extract (Kraken.Executable.sizeBefore (@Host.exe h) i)
              (Kraken.Executable.sizeBefore (@Host.exe h) i + 4)).data.toList ++ tail)
            4 ins (Kraken.Executable.addrOf (@Host.exe h) i) (arm64LabelsOf (@Host.exe h))
        rw [hoff, hpcEq, htxt]; exact hd
      | byteArray _ | word _ _ => rw [hc] at hd; exact False.elim hd
    · have hge : code.length ≤ i := Nat.le_of_not_lt hiC
      have hj : i - code.length < (arm64RoTailDirs ablob).length := by
        change i < (code ++ arm64RoTailDirs ablob).length at hi
        rw [List.length_append] at hi; omega
      have hget : h.prog[i] = (arm64RoTailDirs ablob)[i - code.length] :=
        List.getElem_append_right hge
      have hoff : Kraken.Executable.sizeBefore (@Host.exe h) i =
          ablob.codeEnd +
            (((arm64RoTailDirs ablob).take (i - code.length)).map arm64DirSize).sum := by
        change ((mkArm64V2Layout baseAddr).apply (code ++ arm64RoTailDirs ablob)).sizeBefore i = _
        rw [arm64V2Layout_sizeBefore_eq_sum, List.take_append, List.take_of_length_le hge,
          List.map_append, List.sum_append, hcodeSum]
      have hsl := roTailDirsAuxGen_slice_ok (Instr := _root_.Instr) (Const := ConstExpr)
        arm64DirSize (fun _ => rfl) (fun _ => rfl) ablob.bytes ablob.codeEnd ablob.roEntries hord
        (i - code.length) (arm64RoTailDirs ablob)[i - code.length] (List.getElem?_eq_getElem hj)
      rw [hget]
      cases hd : (arm64RoTailDirs ablob)[i - code.length] with
      | label _ => rfl
      | byteArray bs =>
        rw [hd] at hsl
        change (img.text.extract (Kraken.Executable.sizeBefore (@Host.exe h) i)
          (Kraken.Executable.sizeBefore (@Host.exe h) i + bs.size)).data.toList = bs.data.toList
        rw [hoff, htxt]; exact hsl
      | instr _ | word _ _ => rw [hd] at hsl; exact False.elim hsl
  have hload : Arm64V2RoCodeLoaded img baseAddr h := {
    arch_eq := harch
    base_aligned_4096 := hbase4096
    fits_addr := hfit
    layout_start := rfl
    labels_unique := hu
    refines_prog := ⟨lookupLabel ablob.allLabels, lookupPoolAddrRo ablob, hpoolSound,
      fun sym tgt hlk => by rw [htxt]; exact hlbBnd sym tgt hlk, href⟩
    entry_addr := fun e he => by
      have hcl := hentMem e he
      obtain ⟨k, hk, hck⟩ := hclIn e (lookupLabel_mem_of_some hcl)
      have hm := halMatch (e.1, ((code.take k).map arm64DirSize).sum)
        (lookupLabel_mem_of_some (hcodeLblOff k hk e.1 hck))
      rw [hcl] at hm; dsimp only at hm
      obtain ⟨w, _, hpk, hsb, hlab⟩ :=
        hlblAddrOf e.1 ((code.take k).map arm64DirSize).sum (hcodeLblOff k hk e.1 hck)
      have hkeq : w = k := by
        refine hu w k e.1 hpk ?_
        change (code ++ arm64RoTailDirs ablob)[k]? = _; rw [List.getElem?_append_left hk]; exact hck
      subst hkeq; rw [← hm] at hsb hlab
      exact ⟨w, hpk, hsb, hlab⟩
  }
  have hroOk : armTarget.RoAddrOk h (img.roStateAt baseAddr) :=
    roAddrOk_of_roEntries armTarget img baseAddr h fun e hmemE => by
      obtain ⟨_, _, _, _, hlab⟩ := hroEntryLabel e (hroEntEq ▸ hmemE)
      exact congrArg Int64.toBitVec hlab
  exact ⟨hprog, hlay, hdo, hcodeEnd, hload, hroOk⟩

/-- Closed host-free AArch64 relocated `.data.rel.ro` + `fnAddr` + `callInd` `RoCodeImage.Spec`
lifting theorem (`<= std3`). -/
public theorem spec_byteSemRoRel_of_fnSpecGen
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {code tail : _root_.Program}
    {hostOf : Int64 → _root_.Host}
    (harch : img.arch = .aarch64)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (hscr : abi.scratchWellFormed = true)
    (hno : noLitAddrProgRo code = true)
    (hdata : isDataOnlyArmProg tail = true)
    (hconfEx : HostConfExRoRel arm64Machine img (fun _ => none) entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      h.prog = code ++ tail ∧
      h.layout.toSpec = mkArm64V2Layout baseAddr ∧
      Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
      Arm64V2RoCodeLoaded img baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        armTarget.FnSpecGen h (some ro) (armTarget.mach.labelAddr h entry) spec bound nX ∧
        (∀ ins, domOk ins = true → ∀ inBufs scrBufs,
          ArenaMatchesInputs inBufs ins →
          ArenaMatchesScratch scrBufs abi.scratch →
          ArenaNoWrap inBufs →
          ArenaNoWrap scrBufs →
          ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
            ro.mem.inter m = ∅ →
            spec (nativeArgs inBufs scrBufs abi.args.toList) m
              (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧
                Q ins ⟨rets.1, outs⟩)
              (fun _ _ _ _ => False))) :
    img.Spec byteSemRoRel domOk entry abi Q :=
  arm64ByteSemRoBridge.spec_byteSemRoRel_of_fnSpecGen (semRel := byteSemRoRel) rfl
    (fun _ _ _ _ _ => Iff.rfl) (code := code) (tail := tail) (hostOf := hostOf)
    harch hcr hrt hsz63 hbound hscr hno hdata hconfEx hspecFn

/-- Harvard code-address agreement (`armTarget.CodeAddrOk`) for `arm64RoHostOfBuild`. -/
public theorem arm64RoHostOfBuild_codeAddrOk (globals : List String)
    (code : _root_.Program) (ds : List RodataDef) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage globals code ds = .ok (img, ablob))
    (baseAddr : Int64) (hbase4096 : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    armTarget.CodeAddrOk (arm64RoHostOfBuild globals code ds img ablob hbuild baseAddr)
      (img.roStateAtWith baseAddr (fun _ => none)) := by
  obtain ⟨_, _, _, _, hload, _⟩ :=
    arm64RoHostOfBuild_loaded globals code ds img ablob hbuild baseAddr hbase4096 hfit
  exact codeAddrOk_of_entries armTarget img baseAddr _ fun e he => by
    obtain ⟨_, _, _, hlbl⟩ := hload.entry_addr e he
    exact congrArg Int64.toBitVec hlbl

end LeanQbe.T.Arm64.Native
