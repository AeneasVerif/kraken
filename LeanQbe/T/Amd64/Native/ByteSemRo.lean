/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Native.ByteSemRoCommon
public import LeanQbe.T.Amd64.Native.ByteSem
import LeanQbe.T.Logic.MemLemmas

/-!
# x86-64 NX `.rodata` Byte-Fetching Semantics (`stepBRo` & `byteSemRo : RoNativeSem`)

Host-free, pure x86-64 native execution semantics for contiguous NX `[code | pad | .rodata]`
images (`RoCodeImage`, `0` diff on `LeanQbe/Claims/*`, `<= std3`), instantiating
`LeanQbe.T.Native.ByteSemRoCommon` with the `292` verbatim Intel XED blocks (`decodeXed?` +
`decodeToKraken`) and `assembleX64RoCodeImage`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Std.ExtHashMap
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.AsmV2 LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. NX Byte-Fetching Single-Step Transition `stepBRo` & Trace Relations -/

/-- Execute one x86-64 instruction inside `[baseAddr, baseAddr + img.codeSize)`. -/
@[expose] public def execX64CodeRo (img : RoCodeImage) (baseAddr : Int64) (st : MachineState)
    (ret : MachineState → Effects) : Effects :=
  let off := st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat
  let slice := img.text.extract off (min (off + 15) img.codeSize)
  match decodeXed? slice with
  | none => .unimplemented s!"stepBRo: undecodable bytes at offset {off}"
  | some x =>
    match decodeToKraken x with
    | none => .unimplemented s!"stepBRo: unsupported op at offset {off}"
    | some dec =>
      if _ : 1 ≤ dec.len ∧ dec.len ≤ slice.size then
        if dirClean (.instr dec.instr) then
          letI : Labels := decLabels dec st.pc
          let p : Std.Rco Int64 := ⟨st.pc, st.pc + Int64.ofNat dec.len⟩
          dec.instr.interp st.data p
            (fun data' => ret ⟨data', st.pc + Int64.ofNat dec.len⟩)
            (fun tgt data' => ret ⟨data', tgt⟩)
        else
          .unimplemented s!"stepBRo: ABI-unsafe op at offset {off}"
      else
        .unimplemented s!"stepBRo: invalid instruction length {dec.len} at offset {off}"

/-- Single-step x86-64 NX byte-fetching machine semantics (`stepBRo`). -/
@[expose] public def stepBRo (img : RoCodeImage) (baseAddr : Int64) (st : MachineState)
    (ret : MachineState → Effects) : Effects :=
  stepBRoCore execX64CodeRo
    (fun off => s!"stepBRo: NX fetch violation in .rodata at offset {off}")
    img baseAddr st ret

/-- Open-world 4-way x86-64 NX byte-fetching transition (`stepBRoOpenCore`); reduces definitionally
to `stepBRo` when `openEnv = OpenCodeEnv.empty`. -/
@[expose] public def stepBRoOpen (openEnv : OpenCodeEnv MachineData 64)
    (img : RoCodeImage) (baseAddr : Int64) (st : MachineState)
    (ret : MachineState → Effects) : Effects :=
  stepBRoOpenCore execX64CodeRo
    (fun off => s!"stepBRo: NX fetch violation in .rodata at offset {off}")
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
  x64EffectsReach st' (stepBRo img baseAddr st .done)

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
  x64EffectsReach_sound (stepBRo img baseAddr st .done) hstep hr

public theorem byteStepRelRo_exists {img : RoCodeImage} {baseAddr : Int64} {st : MachineState}
    {P : MachineState → Prop} (hstep : byteStep1Ro img baseAddr st P) :
    ∃ st', byteStepRelRo img baseAddr st st' ∧ P st' :=
  x64EffectsReach_exists (stepBRo img baseAddr st .done) hstep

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

/-- Page-aligned (`baseAddr % 4096 = 0`) SysV x86-64 conforming call with immutable `.rodata`
bytes `Eq (img.roMemAt baseAddr)` separated in `s.dmem` alongside the caller frame `R`. -/
@[expose] public def X64ConformingCallRo (img : RoCodeImage) (baseAddr : Int64)
    (abi : NativeAbi) (ins : NativeInputs)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop) : Prop :=
  ConformingCallRo x64Machine img baseAddr abi ins inBufs scrBufs s ra bound R

public theorem X64ConformingCallRo.shrink_bound {img : RoCodeImage} {baseAddr : Int64}
    {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : MachineData} {ra : Int64}
    {maxStack bound : Nat} {R : Mem 64 → Prop}
    (hconf : X64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hble : bound ≤ maxStack) (hM : maxStack < 2 ^ 64) :
    ∃ R', X64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra bound R' :=
  ConformingCallRo.shrink_bound hconf hble hM

/-- Existence of a valid page-aligned NX conforming call site for every `domOk`-valid input. -/
@[expose] public def X64HostConfExRo (img : RoCodeImage) (entry : String)
    (abi : NativeAbi) (domOk : NativeDom) (maxStack : Nat) : Prop :=
  HostConfExRo x64Machine img entry abi domOk maxStack

/-- **Host-free x86-64 NX `.rodata` byte-fetching native semantics.** -/
@[expose] public def byteSemRo : RoNativeSem :=
  mkByteSemRo x64Machine byteStep1Ro byteStepRelRo
    byteStepRelRo_sound (fun {_ _ _ _} => byteStepRelRo_exists)
    (fun hcle hra => byteRo_stepRel_stutter_of_ra_outside hcle hra)

public theorem byteSemRo_arch : byteSemRo.arch = .x86_64 := rfl

/-- **Host-free x86-64 NX relocated `.data.rel.ro` + `fnAddr` + `callInd` byte-fetching native
semantics.** Reduces to `byteSemRo` whenever `img.roRelocs = []`. -/
@[expose] public def byteSemRoRel : RoNativeSem :=
  mkByteSemRoRel x64Machine byteStep1Ro byteStepRelRo
    byteStepRelRo_sound (fun {_ _ _ _} => byteStepRelRo_exists)
    (fun hcle hra => byteRo_stepRel_stutter_of_ra_outside hcle hra)

public theorem byteSemRoRel_arch : byteSemRoRel.arch = .x86_64 := rfl

public theorem x64_conformingCallRoRel_of_dom {img : RoCodeImage} {extAddr : CodeAddrEnv}
    {entry : String} {abi : NativeAbi} {maxBytes : Nat}
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hmax : maxBytes ≤ maxNativeArenaBytes) :
    HostConfExRoRel x64Machine img extAddr entry abi (nativeArenaDom abi maxBytes) maxNativeStack :=
  conformingCallRoRel_of_dom_core x64Machine rfl x64LowInitOk hcr hrt hsz63 hent hmax

/-- Construct an explicit 4 KiB page-aligned (`baseAddr = 2^63`) SysV x86-64 NX conforming call
site for any `nativeArenaDom`-valid input on an image with `< 2^63` bytes. -/
public theorem x64_conformingCallRo_of_dom {img : RoCodeImage} {entry : String} {abi : NativeAbi}
    {maxBytes : Nat}
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hmax : maxBytes ≤ maxNativeArenaBytes) :
    X64HostConfExRo img entry abi (nativeArenaDom abi maxBytes) maxNativeStack :=
  conformingCallRo_of_dom_core x64Machine rfl x64LowInitOk hcr hrt hsz63 hent hmax

/-! ## 3. Contiguous `[code | pad | .rodata]` Builder & Host-to-`byteSemRo` Bridge -/

/-- Pack `ds` into trailing `.byteArray` / `.label` Kraken x86-64 directives starting at
`roStart = alignUp codeSize (max 8 maxAlign)`. -/
@[expose] public def packRodataDirsX64 (codeSize : Nat) (ds : List RodataDef) :
    Except String (Nat × List Directive × List (String × Nat × Nat × Nat)) := do
  let packed ← packRodataImage ds
  let roStart := alignUp codeSize (max 8 packed.maxAlign)
  let leadPad := roStart - codeSize
  let leadDir : List Directive :=
    if leadPad == 0 then [] else [.byteArray (ByteArray.mk (Array.replicate leadPad 0))]
  let rec build (cur : Nat) : List RodataDef → List Directive
    | [] => []
    | d :: rest =>
      let aligned := alignUp cur d.align
      let pad := aligned - cur
      let bs := d.evalByteArray
      let padDir : List Directive :=
        if pad == 0 then [] else [.byteArray (ByteArray.mk (Array.replicate pad 0))]
      let dataDir : List Directive := if bs.size == 0 then [] else [.byteArray bs]
      padDir ++ (.label d.name :: dataDir) ++ build (aligned + bs.size) rest
  let roEntries := packed.entries.map fun e => (e.name, roStart + e.offset, e.size, e.align)
  .ok (roStart, leadDir ++ build 0 ds, roEntries)

/-- Every directive in `roDirs` produced by `packRodataDirsX64` is `.label` or `.byteArray`. -/
@[expose] public def isDataOnlyProg : _root_.Program → Bool := isDataOnlyProgGen

/-- Total byte size of a data-only directive list (`.label` = 0, `.byteArray bs` = `bs.size`). -/
@[expose] public def dataOnlySize : _root_.Program → Nat := dataOnlySizeGen

/-- Assemble x86-64 `code` + `.rodata` definitions `ds` into a validated, relocation-free NX
`RoCodeImage` via `Amd64/AsmV2` (`assembleX64CodeImage`). -/
@[expose] public def assembleX64RoCodeImage (rc : RelaxChoices) (globals : List String)
    (code : _root_.Program) (ds : List RodataDef) : Except String RoCodeImage := do
  let (_, codeSize) ← pass1Layout rc code
  let (roStart, roDirs, roEntries) ← packRodataDirsX64 codeSize ds
  if !isDataOnlyProg roDirs then
    throw "assembleX64RoCodeImage: non-data directive in .rodata tail"
  let imgFull ← assembleX64CodeImage rc (globals ++ roEntries.map (·.1)) (code ++ roDirs)
  if imgFull.text.size != codeSize + dataOnlySize roDirs then
    throw "assembleX64RoCodeImage: .text/.rodata size mismatch"
  if !(roEntries.all fun e => imgFull.entry? e.1 == some e.2.1) then
    throw "assembleX64RoCodeImage: .rodata symbol offset mismatch"
  let fnEntries ← globals.mapM fun g =>
    match imgFull.entry? g with
    | some off => Except.ok (g, off)
    | none => Except.error s!"assembleX64RoCodeImage: missing entry '{g}'"
  let roRelocs := match packRodataImage ds with | .ok p => p.relocs | .error _ => []
  let roImg : RoCodeImage := {
    arch := .x86_64
    text := imgFull.text
    codeSize
    rodataOff := roStart
    entries := fnEntries
    roEntries
    roRelocs
  }
  if roImg.nxValid globals then .ok roImg
  else .error "assembleX64RoCodeImage: NX validity check failed"

private noncomputable abbrev x64ByteSemRoOps : ByteSemRoOps _root_.Instr ConstExpr Effects where
  mach := x64Machine
  RoLoaded := fun img baseAddr h => X64V2CodeLoaded XedKrakenDecodeRel img.toCodeImage baseAddr h
  CodeClean := fun code => noBareRelLabelProg code = true
  byteSemRo := byteSemRo
  stepBRoDone := fun img baseAddr st => stepBRo img baseAddr st .done
  doneEff := Kraken.Effects.done
  effAll := fun e P => Kraken.Effects.All P e
  progOf := @Host.prog
  layoutOf := @Host.layout
  exeOf := @Host.exe
  interpOf := fun h => @_root_.Directives.interp (Kraken.Executable.labels (@Host.exe h))

private theorem x64ByteSemRoBridge : ByteSemRoBridge x64ByteSemRoOps where
  hBaseOf4096 := fun _ => trivial
  hImageOfSz63 := fun _ => trivial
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
    stepBRoCore_done_of_ra_outside (execCode := execX64CodeRo)
      (nxMsg := fun off => s!"stepBRo: NX fetch violation in .rodata at offset {off}")
      hcle hra hpc
  hStepInstrRo := fun {img baseAddr h code tail st k ins} _ _ _ hcle _ _ hload hno _ hpkCode
      hpk hoffSz hpc => by
    let exe := @Host.exe h
    have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
    have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
    rcases hload.refines_prog with ⟨htotText, _, href⟩
    have hprogLen : (Kraken.Executable.program exe).length = h.prog.length := by
      simp [exe, Host.exe, Kraken.Layout.apply]
    have htotSize : Kraken.Executable.sizeBefore exe (Kraken.Executable.program exe).length =
        img.toCodeImage.text.size := by rw [hprogLen]; exact htotText.symm
    have hrefK := href k hklt; simp only [hdk] at hrefK
    have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
      unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
    rw [← hszEq] at hrefK
    rcases hrefK with ⟨hsz1, hsz15, htailFn⟩
    let sz := h.layout.size k
    have hcProg : (Kraken.Executable.program exe)[k]? =
        some { directive := .instr ins, size := sz } := by
      have hhk := @Host.exe_getElem? h k; rwa [hpk] at hhk
    let off := Kraken.Executable.sizeBefore exe k
    have hpc' : st.pc = Kraken.Executable.addrOf exe k := hpc
    have hoffSz' : off + sz ≤ img.codeSize := hoffSz
    obtain ⟨_, hpcBase, hpcNat, _, _⟩ := instr_pc_bounds_of_size
      hload.layout_start hload.fits_addr htotSize hcProg (by omega) hpc'
    have hinRange : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
        st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.codeSize := by
      omega
    have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by omega
    have hnoIns : noBareRelLabelInstr ins = true := noBareRelLabelInstr_of_getElem? hno hpkCode
    let stop := min (off + 15) img.codeSize
    have hstop : off + sz ≤ stop := Nat.le_min.mpr ⟨by omega, hoffSz⟩
    have hstopLe : stop ≤ img.text.size := Nat.le_trans (Nat.min_le_right _ _) hcle
    have hsliceEq := byteArray_extract_append img.text (Nat.le_add_right off sz) hstop hstopLe
    have htail := htailFn (img.text.extract (off + sz) stop).data.toList
    have haddrEq : (h.layout.toSpec.apply h.prog).addrOf k = baseAddr + Int64.ofNat off := by
      change h.layout.start + Int64.ofNat off = _; rw [hload.layout_start]
    rw [haddrEq] at htail; dsimp only [CodeBlob.mkChecked, RoCodeImage.toCodeImage] at htail
    change XedKrakenDecodeRel
      ((img.text.extract off (off + sz)).data.toList ++
        (img.text.extract (off + sz) stop).data.toList)
      sz ins (baseAddr + Int64.ofNat off) (x64LabelsOf exe) at htail
    obtain ⟨x, dec, hdecX, hdecK, hlenDec, hinterp⟩ :=
      decodeToKraken_of_decodeRel (Kraken.Executable.labels exe) hnoIns htail
    rw [hsliceEq] at hdecX
    have hsliceLen : 1 ≤ dec.len ∧ dec.len ≤ (img.text.extract off stop).size := by
      rw [ByteArray.size_extract]; omega
    have hinterp' := hinterp st.data
      (fun data' => Kraken.Effects.done ⟨data', st.pc + Int64.ofNat sz⟩)
      (fun tgt data' => Kraken.Effects.done ⟨data', tgt⟩)
    rw [← hpcBase] at hinterp'
    have hright : stepBRo img baseAddr st .done =
        (@_root_.Instr.interp (decLabels dec st.pc) dec.instr st.data
          ⟨st.pc, st.pc + Int64.ofNat sz⟩
          (fun data' => Kraken.Effects.done ⟨data', st.pc + Int64.ofNat sz⟩)
          (fun tgt data' => Kraken.Effects.done ⟨data', tgt⟩)) := by
      unfold stepBRo stepBRoCore execX64CodeRo; dsimp only
      rw [dite_eq_left hinRange, hoffDiff]
      change (match decodeXed? (img.text.extract off stop) with
        | none => _ | some x => match decodeToKraken x with | none => _ | some dec => _) = _
      rw [hdecX]; dsimp only; rw [hdecK]; dsimp only
      rw [dite_eq_left hsliceLen]
      simp only [dirClean_of_decodeToKraken hdecK, ↓reduceIte, hlenDec]
    dsimp only [ByteSemRoOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    exact hinterp'.symm.trans hright.symm
  hByteRoWp := fun _ _ _ _ _ => Iff.rfl
  hByteRoArch := rfl

/-- Lift any safe host `Eventually (step1 (@Host.exe h))` proof targeting `ra` (outside the image)
directly to NX `Eventually (byteStep1Ro img baseAddr)`. -/
public theorem eventually_byteStep1Ro_of_host
    {img : RoCodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    {code roDirs : _root_.Program}
    (hprog : h.prog = code ++ roDirs)
    (hcodeEnd : (Kraken.Executable.sizeBefore (@Host.exe h) code.length) = img.codeSize)
    (hcle : img.codeSize ≤ img.text.size)
    (hload : X64V2CodeLoaded XedKrakenDecodeRel img.toCodeImage baseAddr h)
    (hno : noBareRelLabelProg code = true)
    (hdata : isDataOnlyProg roDirs = true)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} (hP : ∀ st, P st → st.pc = ra)
    {st₀ : MachineState} (hev : Eventually (step1 (@Host.exe h)) P st₀) :
    Eventually (byteStep1Ro img baseAddr) P st₀ :=
  x64ByteSemRoBridge.eventually_byteStep1Ro_of_host hprog trivial hcodeEnd hcle trivial trivial
    hload hno hdata hra hP hev

/-- **Closed Host-Free x86-64 NX `RoCodeImage` Lifting Theorem (`<= std3`):**
lifts any per-base `x64Target.FnSpecRo` + `X64V2CodeLoaded XedKrakenDecodeRel` directly to a
completely closed, host-free `RoCodeImage.Spec byteSemRo` specification. -/
public theorem spec_byteSemRo_of_fnSpecRo
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {code roDirs : _root_.Program}
    {hostOf : Int64 → _root_.Host}
    (harch : img.arch = .x86_64)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (hscr : abi.scratchWellFormed = true)
    (hno : noBareRelLabelProg code = true)
    (hdata : isDataOnlyProg roDirs = true)
    (hconfEx : X64HostConfExRo img entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      h.prog = code ++ roDirs ∧
      Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
      X64V2CodeLoaded XedKrakenDecodeRel img.toCodeImage baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        x64Target.FnSpecRo h (img.roStateAt baseAddr) entry spec bound nX ∧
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
  x64ByteSemRoBridge.spec_byteSemRo_of_fnSpecRo (code := code) (tail := roDirs) (hostOf := hostOf)
    harch hcr hrt hsz63 hbound hscr hno hdata hconfEx fun baseAddr halign hfit =>
      let ⟨hp, hc, hl, hs⟩ := hspecFn baseAddr halign hfit
      ⟨hp, trivial, hc, hl, hs⟩

/-! ## 4. Verified Host-Family Builder from `assembleX64RoCodeImage` -/

/-- Unpacked build witness of `assembleX64RoCodeImage`. -/
public theorem assembleX64RoCodeImage_spec (rc : RelaxChoices) (globals : List String)
    (code : _root_.Program) (ds : List RodataDef) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage rc globals code ds = .ok img) :
    ∃ (roDirs : _root_.Program) (imgFull : CodeImage),
      isDataOnlyProg roDirs = true ∧
      assembleX64CodeImage rc (globals ++ img.roEntries.map (·.1)) (code ++ roDirs) = .ok imgFull ∧
      imgFull.text = img.text ∧
      img.arch = .x86_64 ∧
      img.codeSize ≤ img.rodataOff ∧
      img.rodataOff ≤ img.text.size ∧
      img.text.size < 2 ^ 63 ∧
      img.text.size = img.codeSize + dataOnlySize roDirs ∧
      (∀ e ∈ img.entries, imgFull.entry? e.1 = some e.2) ∧
      (∀ e ∈ img.roEntries, imgFull.entry? e.1 = some e.2.1) ∧
      img.nxValid globals = true := by
  unfold assembleX64RoCodeImage at hbuild
  simp only [bind, Except.bind] at hbuild
  cases hp1 : pass1Layout rc code with
  | error _ => simp [hp1] at hbuild
  | ok p1 =>
    rcases p1 with ⟨_, codeSize⟩; simp only [hp1] at hbuild
    cases hpk : packRodataDirsX64 codeSize ds with
    | error _ => simp [hpk] at hbuild
    | ok pr =>
      rcases pr with ⟨roStart, roDirs, roEntries⟩; simp only [hpk] at hbuild
      by_cases hdo : isDataOnlyProg roDirs = true
      · simp only [hdo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
        cases ha : assembleX64CodeImage rc (globals ++ roEntries.map (·.1)) (code ++ roDirs) with
        | error _ => simp [ha] at hbuild
        | ok imgFull =>
          simp only [ha] at hbuild
          by_cases hsz : imgFull.text.size = codeSize + dataOnlySize roDirs
          · have hszNe : (imgFull.text.size != codeSize + dataOnlySize roDirs) = false := by
              simp [hsz]
            simp only [hszNe, Bool.false_eq_true, ↓reduceIte] at hbuild
            by_cases hroAll : (roEntries.all fun e => imgFull.entry? e.1 == some e.2.1) = true
            · simp only [hroAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
              cases hfn : globals.mapM (fun g => match imgFull.entry? g with
                  | some off => Except.ok (g, off)
                  | none => Except.error s!"assembleX64RoCodeImage: missing entry '{g}'") with
              | error _ => simp [hfn] at hbuild
              | ok fnEntries =>
                simp only [hfn] at hbuild
                let roRelocs := match packRodataImage ds with | .ok p => p.relocs | .error _ => []
                let roImg : RoCodeImage := {
                  arch := .x86_64
                  text := imgFull.text
                  codeSize
                  rodataOff := roStart
                  entries := fnEntries
                  roEntries
                  roRelocs
                }
                by_cases hnx : roImg.nxValid globals = true
                · simp only [roImg, roRelocs, hnx, ↓reduceIte, Except.ok.injEq] at hbuild
                  subst hbuild
                  have hok := RoImageOk.of_nxValid hnx
                  refine ⟨roDirs, imgFull, hdo, ha, rfl, rfl, hok.code_le_ro,
                    hok.ro_le_size, hok.size_lt, hsz,
                    mapM_lookup_entries_mem globals fnEntries hfn,
                    fun e he => beq_iff_eq.mp (List.all_eq_true.mp hroAll e he),
                    hnx⟩
                · simp [roImg, roRelocs, Bool.eq_false_iff.mpr hnx] at hbuild
            · simp [Bool.eq_false_iff.mpr hroAll] at hbuild
          · have hszNe : (imgFull.text.size != codeSize + dataOnlySize roDirs) = true := by
              simp [hsz]
            simp [hszNe] at hbuild
      · simp [Bool.eq_false_iff.mpr hdo] at hbuild

/-- Verified Kraken x86-64 `Host` family constructed from any `assembleX64RoCodeImage` build. -/
@[expose, instance_reducible] public noncomputable def x64RoHostOfBuild (rc : RelaxChoices)
    (globals : List String) (code : _root_.Program) (ds : List RodataDef)
    (img : RoCodeImage) (hbuild : assembleX64RoCodeImage rc globals code ds = .ok img)
    (baseAddr : Int64) : _root_.Host :=
  let roDirs := (assembleX64RoCodeImage_spec rc globals code ds img hbuild).choose
  let h1 := (assembleX64RoCodeImage_spec rc globals code ds img hbuild).choose_spec
  let imgFull := h1.choose
  let h2 := h1.choose_spec
  x64V2HostOfBuild rc (globals ++ img.roEntries.map (·.1)) (code ++ roDirs) imgFull h2.2.1 baseAddr

/-- Every `assembleX64RoCodeImage` build yields `X64V2CodeLoaded XedKrakenDecodeRel` +
`x64Target.RoAddrOk` + exact `codeSize` boundary at every non-wrapping `baseAddr`. -/
public theorem x64RoHostOfBuild_loaded (rc : RelaxChoices) (globals : List String)
    (code : _root_.Program) (ds : List RodataDef) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage rc globals code ds = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let roDirs := (assembleX64RoCodeImage_spec rc globals code ds img hbuild).choose
    let h := x64RoHostOfBuild rc globals code ds img hbuild baseAddr
    h.prog = code ++ roDirs ∧
    isDataOnlyProg roDirs = true ∧
    Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
    X64V2CodeLoaded XedKrakenDecodeRel img.toCodeImage baseAddr h ∧
    x64Target.RoAddrOk h (img.roStateAt baseAddr) := by
  let roDirs := (assembleX64RoCodeImage_spec rc globals code ds img hbuild).choose
  have h1 := (assembleX64RoCodeImage_spec rc globals code ds img hbuild).choose_spec
  let imgFull := h1.choose
  have h2 := h1.choose_spec
  rcases h2 with ⟨hdo, ha, htxtEq, harch, _, _, _, hszSum, hfnMem, hroMem, _⟩
  have hfitFull : baseAddr.toUInt64.toNat + imgFull.text.size < 2 ^ 64 := htxtEq ▸ hfit
  obtain ⟨hprog, _, hloadFull⟩ :=
    x64V2HostOfBuild_loaded rc (globals ++ img.roEntries.map (·.1)) (code ++ roDirs) imgFull ha
      baseAddr hfitFull
  let h := x64V2HostOfBuild rc (globals ++ img.roEntries.map (·.1)) (code ++ roDirs) imgFull ha
    baseAddr
  have hcodeEnd : Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize := by
    have hmapDir : (Kraken.Executable.program (@Host.exe h)).map Kraken.Sized.directive =
        code ++ roDirs := by
      have h1 : (Kraken.Executable.program (@Host.exe h)).map Kraken.Sized.directive = h.prog := by
        apply List.ext_getElem?; intro k
        rw [List.getElem?_map, @Host.exe_getElem? h k]
        cases h.prog[k]? <;> rfl
      rw [h1, hprog]
    have hszOf : ∀ k (hk : k < (Kraken.Executable.program (@Host.exe h)).length) d,
        (Kraken.Executable.program (@Host.exe h))[k].directive = d →
        (Kraken.Executable.program (@Host.exe h))[k].size = h.layout.size k ∧
          h.prog[k]? = some d := by
      intro k hk d hd
      have hget : (Kraken.Executable.program (@Host.exe h))[k]? =
          Option.map (fun d => Kraken.Sized.mk d (h.layout.size k)) h.prog[k]? :=
        @Host.exe_getElem? h k
      rw [List.getElem?_eq_getElem hk] at hget
      cases hpk : h.prog[k]? with
      | none => rw [hpk] at hget; cases hget
      | some d' =>
        rw [hpk] at hget; simp only [Option.map_some, Option.some.injEq] at hget
        have hdd : d' = d := by rw [hget] at hd; exact hd
        subst hdd; rw [hget]; exact ⟨rfl, rfl⟩
    have hsplit := sizeBefore_append_dataOnly_gen (@Host.exe h) code roDirs hmapDir
      (fun k hk lbl hd => by
        obtain ⟨hs, hpk⟩ := hszOf k hk (.label lbl) hd
        rw [hs]; unfold Kraken.Layout.size; rw [hpk])
      (fun k hk bs hd => by
        obtain ⟨hs, hpk⟩ := hszOf k hk (.byteArray bs) hd
        rw [hs]; unfold Kraken.Layout.size; rw [hpk])
      hdo
    have htot : imgFull.text.size =
        Kraken.Executable.sizeBefore (@Host.exe h) (code.length + roDirs.length) := by
      have hlen : h.prog.length = code.length + roDirs.length := by rw [hprog, List.length_append]
      have hrefSz := hloadFull.refines_prog.1
      change imgFull.text.size = Kraken.Executable.sizeBefore (@Host.exe h) h.prog.length at hrefSz
      rwa [hlen] at hrefSz
    change img.text.size = img.codeSize + dataOnlySizeGen roDirs at hszSum
    rw [htxtEq] at htot; omega
  have hloadImg : X64V2CodeLoaded XedKrakenDecodeRel img.toCodeImage baseAddr h := {
    arch_eq := harch
    blob_digest_ok := by
      show (CodeBlob.mkChecked .x86_64 img.text).verifyDigest = true
      rw [← htxtEq]; exact hloadFull.blob_digest_ok
    fits_addr := hfit
    layout_start := hloadFull.layout_start
    labels_unique := hloadFull.labels_unique
    refines_prog := by
      show CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        h.prog h.layout.toSpec (CodeBlob.mkChecked .x86_64 img.text)
      rw [← htxtEq]; exact hloadFull.refines_prog
    entry_addr := fun e he =>
      hloadFull.entry_addr e (CodeImage.entry?_mem imgFull e.1 e.2 (hfnMem e he))
  }
  have hroOk : x64Target.RoAddrOk h (img.roStateAt baseAddr) :=
    roAddrOk_of_roEntries x64Target img baseAddr h fun e hmemE => by
      obtain ⟨_, _, _, hlbl⟩ := hloadFull.entry_addr (e.1, e.2.1)
        (CodeImage.entry?_mem imgFull e.1 e.2.1 (hroMem e hmemE))
      exact congrArg Int64.toBitVec hlbl
  exact ⟨hprog, hdo, hcodeEnd, hloadImg, hroOk⟩

/-- Closed host-free x86-64 relocated `.data.rel.ro` + `fnAddr` + `callInd` `RoCodeImage.Spec`
lifting theorem (`<= std3`). -/
public theorem spec_byteSemRoRel_of_fnSpecGen
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {code roDirs : _root_.Program}
    {hostOf : Int64 → _root_.Host}
    (harch : img.arch = .x86_64)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (hscr : abi.scratchWellFormed = true)
    (hno : noBareRelLabelProg code = true)
    (hdata : isDataOnlyProg roDirs = true)
    (hconfEx : HostConfExRoRel x64Machine img (fun _ => none) entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      h.prog = code ++ roDirs ∧
      Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
      X64V2CodeLoaded XedKrakenDecodeRel img.toCodeImage baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        x64Target.FnSpecGen h (some ro) (x64Target.mach.labelAddr h entry) spec bound nX ∧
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
  x64ByteSemRoBridge.spec_byteSemRoRel_of_fnSpecGen (semRel := byteSemRoRel) rfl
    (fun _ _ _ _ _ => Iff.rfl) (code := code) (tail := roDirs) (hostOf := hostOf)
    harch hcr hrt hsz63 hbound hscr hno hdata hconfEx fun baseAddr halign hfit =>
      let ⟨hp, hc, hl, hs⟩ := hspecFn baseAddr halign hfit
      ⟨hp, trivial, hc, hl, hs⟩

/-- Harvard code-address agreement (`x64Target.CodeAddrOk`) for `x64RoHostOfBuild`. -/
public theorem x64RoHostOfBuild_codeAddrOk (rc : RelaxChoices) (globals : List String)
    (code : _root_.Program) (ds : List RodataDef) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage rc globals code ds = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    x64Target.CodeAddrOk (x64RoHostOfBuild rc globals code ds img hbuild baseAddr)
      (img.roStateAtWith baseAddr (fun _ => none)) := by
  obtain ⟨_, _, _, hload, _⟩ := x64RoHostOfBuild_loaded rc globals code ds img hbuild baseAddr hfit
  exact codeAddrOk_of_entries x64Target img baseAddr _ fun e he => by
    obtain ⟨_, _, _, hlbl⟩ := hload.entry_addr e he
    exact congrArg Int64.toBitVec hlbl

end LeanQbe.T.Amd64.Native
