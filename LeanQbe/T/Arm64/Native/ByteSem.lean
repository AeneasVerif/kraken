module

public import LeanQbe.T.Native.ByteSemCommon
public import LeanQbe.T.Arm64.Native.ByteSemDecode
public import LeanQbe.T.Arm64.Native.ByteSemInterp
public import LeanQbe.T.Arm64.AsmV2.NativeBridge

/-!
# AArch64 Byte-Fetching Semantics (`stepB` & `byteSem : NativeSem`)

Host-free, pure AArch64 native execution semantics where executable code lives in `[base, base +
img.text.size)` and each step:
1. Fetches the 4-byte little-endian word at `pc` from `img.text` (`readU32LE`).
2. Decodes via the official Arm `ISA_A64_xml` specification (`ArmXmlSpec.decodeWord`) and
   `decodeToKraken`.
3. Executes the decoded instruction under Kraken AArch64 semantics (`Instr.interp`).

Proves decode/execution equivalence against `Arm64V2CodeLoaded` hosts and exports:
- `spec_byteSem_of_pinned`: lifts `img.Spec (arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf _)`
  to `img.Spec byteSem`.
- `realize_byteSem`: lifts `Realization (arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf _) U`
  to `Realization byteSem U`.
- `returns_pinned_of_byteSem`: reflects `img.Returns byteSem` traces back into
  `img.Returns (arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf _)`.
- `returns_byteSem_of_pinned`: lifts
  `img.Returns (arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf _)` traces into
  `img.Returns byteSem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Std
open Kraken (Labels)
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Byte-Fetching Single-Step Transition `stepB` & Trace Relations -/

/-- Single-step AArch64 byte-fetching machine semantics (`stepB`).
When `st.pc` lies in `[baseAddr, baseAddr + img.text.size)`, checks mandatory AArch64 4-byte PC
and image-base alignment (`EC = 0x22`, non-disableable per Arm ARM §D1.10.2) and that all 4 bytes
lie within `img.text`, fetches the 4-byte little-endian word, decodes via `decodeWord` and
`decodeToKraken`, checks `opClean` (failing closed on `x18`/`d8–d15` writes), and executes the
resulting `Kraken.AArch64.Instr`. Alignment, decode, or ABI failures raise `.unimplemented`;
out-of-range PCs stutter. -/
@[expose] public def stepB (img : CodeImage) (baseAddr : Int64) (st : MachineState)
    (ret : MachineState → Effects) : Effects :=
  let pcNat := st.pc.toUInt64.toNat
  let baseNat := baseAddr.toUInt64.toNat
  if _ : baseNat ≤ pcNat ∧ pcNat < baseNat + img.text.size then
    if _ : baseNat % 4 = 0 ∧ pcNat % 4 = 0 ∧ pcNat + 4 ≤ baseNat + img.text.size then
      let off := pcNat - baseNat
      let word := readU32LE img.text off
      match decodeWord word with
      | none => .unimplemented s!"stepB: undecodable word {word.toNat} at offset {off}"
      | some dec =>
        match decodeToKraken img.text off dec with
        | none => .unimplemented s!"stepB: unsupported op at offset {off}"
        | some ins =>
          if opClean ins.operation then
            letI : Labels := ⟨fun _ => none⟩
            let p : Std.Rco Int64 := ⟨st.pc, st.pc + Int64.ofNat 4⟩
            ins.interp st.data p
              (fun data' => ret ⟨data', st.pc + Int64.ofNat 4⟩)
              (fun tgt data' => ret ⟨data', tgt⟩)
          else
            .unimplemented s!"stepB: ABI-unsafe op at offset {off}"
    else
      .unimplemented s!"stepB: PC alignment fault at {st.pc}"
  else
    ret st

/-- Omnisemantic weakest-precondition step dual to `stepB`. -/
@[expose] public def byteStep1 (img : CodeImage) (baseAddr : Int64) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  (stepB img baseAddr st .done).All post

/-- Operational single-step relation dual to `byteStep1`. -/
@[expose] public def byteStepRel (img : CodeImage) (baseAddr : Int64)
    (st st' : MachineState) : Prop :=
  arm64EffectsReach st' (stepB img baseAddr st .done)

public theorem byteStepRel_sound {img : CodeImage} {baseAddr : Int64} {st st' : MachineState}
    {P : MachineState → Prop} (hstep : byteStep1 img baseAddr st P)
    (hr : byteStepRel img baseAddr st st') : P st' :=
  arm64EffectsReach_sound (stepB img baseAddr st .done) hstep hr

public theorem byteStepRel_exists {img : CodeImage} {baseAddr : Int64} {st : MachineState}
    {P : MachineState → Prop} (hstep : byteStep1 img baseAddr st P) :
    ∃ st', byteStepRel img baseAddr st st' ∧ P st' :=
  arm64EffectsReach_exists (stepB img baseAddr st .done) hstep

/-- Multi-step operational trace relation (`byteStepRel*`) under `stepB`. -/
public abbrev ByteSteps (img : CodeImage) (baseAddr : Int64) :
    MachineState → MachineState → Prop :=
  Steps (fun (_ : Unit) => byteStepRel img baseAddr) ()

public theorem byte_eventually_exists_steps {img : CodeImage} {baseAddr : Int64}
    {P : MachineState → Prop} {st₀ : MachineState}
    (hev : Eventually (byteStep1 img baseAddr) P st₀) :
    ∃ st', ByteSteps img baseAddr st₀ st' ∧ P st' :=
  eventually_exists_steps (e := ()) (step1 := fun _ => byteStep1 img baseAddr)
    (stepRel := fun _ => byteStepRel img baseAddr) byteStepRel_exists hev

private theorem stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]
    rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

public theorem byte_stepRel_stutter_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) :
    ∀ st st', st.pc = ra → (byteStepRel img baseAddr st st' ↔ st' = st) := by
  intro st st' hpc
  unfold byteStepRel
  rw [stepB_done_of_ra_outside hra hpc]
  rfl

public theorem byte_eventually_sound_at_ra {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {P : MachineState → Prop}
    {st₀ st' : MachineState}
    (hev : Eventually (byteStep1 img baseAddr) (fun st => st.pc = ra ∧ P st) st₀)
    (hsteps : ByteSteps img baseAddr st₀ st') (hpc : st'.pc = ra) : P st' :=
  eventually_sound_at_ra (e := ()) (step1 := fun _ => byteStep1 img baseAddr)
    (stepRel := fun _ => byteStepRel img baseAddr) (pc := Kraken.MachineState.pc)
    byteStepRel_sound (byte_stepRel_stutter_of_ra_outside hra) hev hsteps hpc

/-! ## 2. Closed Host-Free Byte-Fetching Semantics `byteSem : NativeSem` -/

private theorem baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64} {off : Nat}
    {s : MachineData} {st' : MachineState}
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hoff : off < img.text.size) (hra : RaOutsideImage baseAddr img.text.size ra)
    (hsteps : ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) : baseAddr.toUInt64.toNat % 4 = 0 := by
  have hpcNat := pcNat_add_off hfit hoff
  cases hsteps with
  | refl =>
    dsimp only at hpc
    have : ra.toUInt64.toNat = baseAddr.toUInt64.toNat + off := by rw [← hpc]; exact hpcNat
    rcases hra with hlt | hgt <;> omega
  | step hfirst _ =>
    unfold byteStepRel stepB at hfirst
    dsimp only at hfirst
    have hin : baseAddr.toUInt64.toNat ≤ (baseAddr + Int64.ofNat off).toUInt64.toNat ∧
        (baseAddr + Int64.ofNat off).toUInt64.toNat <
          baseAddr.toUInt64.toNat + img.text.size := by omega
    rw [dite_eq_left hin] at hfirst
    by_cases hal : baseAddr.toUInt64.toNat % 4 = 0 ∧
        (baseAddr + Int64.ofNat off).toUInt64.toNat % 4 = 0 ∧
        (baseAddr + Int64.ofNat off).toUInt64.toNat + 4 ≤
          baseAddr.toUInt64.toNat + img.text.size
    · exact hal.1
    · rw [dite_eq_right hal] at hfirst
      exact False.elim hfirst

/-- **Host-free AArch64 byte-fetching native semantics.**
Models execution directly on `img.text` via `stepB` (mandatory 4-byte PC/base alignment check,
`readU32LE` + official Arm XML `decodeWord` + `decodeToKraken` + `opClean` ABI gate + Kraken
`Instr.interp`), with no `Host` or `Arm64V2CodeLoaded` pin. -/
@[expose] public def byteSem : NativeSem where
  arch := .aarch64
  mayReturn := ByteSemMayReturnCore arm64Machine byteStepRel
  wp := ByteSemWpCoreBase arm64Machine (fun b => b.toUInt64.toNat % 4 = 0) byteStep1
  wp_mono := by
    intro img entry abi domOk P Q himpl hwp
    exact byteSem_wp_mono_core_base (M := arm64Machine)
      (BaseOk := fun b => b.toUInt64.toNat % 4 = 0) (step1 := byteStep1) himpl hwp
  wp_sound := by
    intro img entry abi domOk Q ins obs hwp hdom hmay
    exact byteSem_wp_sound_core_base (M := arm64Machine)
      (BaseOk := fun b => b.toUInt64.toNat % 4 = 0)
      (step1 := byteStep1) (stepRel := byteStepRel) byteStepRel_sound
      byte_stepRel_stutter_of_ra_outside baseAlign_of_byteSteps hwp hdom hmay
  wp_total := by
    intro img entry abi domOk Q ins hwp hdom
    exact byteSem_wp_total_core_base (M := arm64Machine)
      (BaseOk := fun b => b.toUInt64.toNat % 4 = 0)
      (step1 := byteStep1) (stepRel := byteStepRel)
      (fun {_ _ _ _} => byteStepRel_exists) exists_aligned_baseAddr_4 hwp hdom

public theorem byteSem_arch : byteSem.arch = .aarch64 := rfl

public theorem byteSem_mayReturn_iff (img : CodeImage) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (obs : NativeObs) :
    byteSem.mayReturn img entry abi ins obs ↔
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        img.text.size < 2 ^ 63 ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
        ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
        st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = obs.rc ∧
        ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs := Iff.rfl

public theorem byteSem_wp_mono {img : CodeImage} {entry : String} {abi : NativeAbi}
    {domOk : NativeDom} {P Q : NativePost}
    (himpl : ∀ ins obs, domOk ins = true → P ins obs → Q ins obs) :
    byteSem.wp img entry abi domOk P → byteSem.wp img entry abi domOk Q :=
  byteSem.wp_mono himpl

public theorem byteSem_wp_sound {img : CodeImage} {entry : String} {abi : NativeAbi}
    {domOk : NativeDom} {Q : NativePost} {ins : NativeInputs} {obs : NativeObs}
    (hwp : byteSem.wp img entry abi domOk Q) (hdom : domOk ins = true)
    (hmay : byteSem.mayReturn img entry abi ins obs) : Q ins obs :=
  byteSem.wp_sound hwp hdom hmay

public theorem byteSem_wp_total {img : CodeImage} {entry : String} {abi : NativeAbi}
    {domOk : NativeDom} {Q : NativePost} {ins : NativeInputs}
    (hwp : byteSem.wp img entry abi domOk Q) (hdom : domOk ins = true) :
    ∃ obs, byteSem.mayReturn img entry abi ins obs :=
  byteSem.wp_total hwp hdom

/-! ## 3. Host `Executable.step` = `stepB` Equivalence Along Safe Traces -/

public theorem instr_size_eq_4_of_loaded {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    {k : Nat} {ins : Instr} (hpk : h.prog[k]? = some (.instr ins)) :
    h.layout.size k = 4 := by
  have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
  have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
  rcases hload.refines_prog with ⟨_, _, _, href⟩
  have hrefK := href.2.2 k hklt; simp only [hdk] at hrefK
  have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
    unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
  exact hszEq.trans (hrefK.2.2 []).1

public theorem sizeBefore_mod4_of_noLitAddr {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hno : noLitAddrProg h.prog = true) :
    ∀ k, k ≤ h.prog.length → Kraken.Executable.sizeBefore (@Host.exe h) k % 4 = 0 := by
  intro k hkLe
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkLt : k < h.prog.length := by omega
    have hprogLen : (Kraken.Executable.program (@Host.exe h)).length = h.prog.length := by
      simp [Host.exe, Kraken.Layout.apply]
    cases hc : (Kraken.Executable.program (@Host.exe h))[k]? with
    | none => rw [List.getElem?_eq_getElem (by omega)] at hc; cases hc
    | some c =>
      rw [Kraken.Executable.sizeBefore_succ (@Host.exe h) hc]
      have hhk := @Host.exe_getElem? h k; rw [hc] at hhk
      cases hpk : h.prog[k]? with
      | none => rw [hpk] at hhk; cases hhk
      | some d =>
        rw [hpk] at hhk; simp only [Option.map_some, Option.some.injEq] at hhk; subst hhk
        have hdm := dirSize_mod4_of_noLitAddrProg hno (List.mem_of_getElem? hpk)
        have hcMod : h.layout.size k % 4 = 0 := by
          cases d with
          | label _ => rw [show h.layout.size k = 0 by unfold Kraken.Layout.size; rw [hpk]]
          | byteArray bs =>
            rw [show h.layout.size k = bs.size by unfold Kraken.Layout.size; rw [hpk]]; exact hdm
          | word n _ =>
            rw [show h.layout.size k = n by unfold Kraken.Layout.size; rw [hpk]]; exact hdm
          | instr ins => rw [instr_size_eq_4_of_loaded hload hpk]
          | align _ _ | nop _ | nops _ =>
            have hnoP := let ⟨_, _, _, hr⟩ := hload.refines_prog; hr.noPseudo k
            first | exact absurd hpk (hnoP.1 _ _) | exact absurd hpk (hnoP.2.1 _)
                  | exact absurd hpk (hnoP.2.2 _)
        have hih := ih (by omega); dsimp only; omega

/-- Shared instruction-size and PC-bounds helper for loaded AArch64 instructions (reused by both
`ByteSem` and `CtSem`). -/
public theorem instr_pc_bounds_of_loaded
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    {k : Nat} {ins : Instr}
    (hpk : h.prog[k]? = some (.instr ins))
    {st : MachineState} (hpc : st.pc = @Host.addrOf h k) :
    h.layout.size k = 4 ∧
      Kraken.Executable.sizeBefore (@Host.exe h) k + 4 ≤ img.text.size ∧
      st.pc = baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) ∧
      st.pc.toUInt64.toNat =
        baseAddr.toUInt64.toNat + Kraken.Executable.sizeBefore (@Host.exe h) k ∧
      baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.text.size := by
  let exe := @Host.exe h
  have hprogLen : (Kraken.Executable.program exe).length = h.prog.length := by
    simp [exe, Host.exe, Kraken.Layout.apply]
  have htotSize : Kraken.Executable.sizeBefore exe (Kraken.Executable.program exe).length =
      img.text.size := by rw [hprogLen]; exact hload.text_size_eq.symm
  have hsz4 := instr_size_eq_4_of_loaded hload hpk
  have hcProg : (Kraken.Executable.program exe)[k]? =
      some { directive := .instr ins, size := 4 } := by
    have hhk := @Host.exe_getElem? h k; rw [hpk] at hhk; simpa [hsz4] using hhk
  exact ⟨hsz4, instr_pc_bounds_of_size hload.layout_start hload.fits_addr htotSize
    hcProg (by decide) hpc⟩

/-- Direct `stepB` = Kraken `Instr.interp` bridge at any loaded AArch64 instruction index `k`
(reused by both `ByteSem` and `CtSem`). -/
public theorem stepB_eq_instr_interp_of_loaded_core
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hno : noLitAddrProg h.prog = true)
    {k : Nat} {ins : Instr}
    (hpk : h.prog[k]? = some (.instr ins))
    {st : MachineState} (hpc : st.pc = @Host.addrOf h k) :
    stepB img baseAddr st .done =
      @Instr.interp (Kraken.Executable.labels (@Host.exe h)) ins st.data
        ⟨st.pc, st.pc + Int64.ofNat 4⟩
        (fun data' => .done ⟨data', st.pc + Int64.ofNat 4⟩)
        (fun tgt data' => .done ⟨data', tgt⟩) := by
  let exe := @Host.exe h
  have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
  have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
  rcases hload.refines_prog with ⟨labelsNat, poolAddr, hpool, href⟩
  have hrefK := href.2.2 k hklt; simp only [hdk] at hrefK
  have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
    unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
  let off := Kraken.Executable.sizeBefore exe k
  obtain ⟨hsz4, hoff4, hpcBase, hpcNat, hlo, hhi⟩ := instr_pc_bounds_of_loaded hload hpk hpc
  have hoffMod : off % 4 = 0 := sizeBefore_mod4_of_noLitAddr hload hno k (by omega)
  have hinRange : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := by omega
  have hpcNat' : st.pc.toUInt64.toNat = baseAddr.toUInt64.toNat + off := hpcNat
  have halignCond : baseAddr.toUInt64.toNat % 4 = 0 ∧
      st.pc.toUInt64.toNat % 4 = 0 ∧
      st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.text.size := by rw [hpcNat']; omega
  have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by rw [hpcNat']; omega
  have hnoIns : noLitAddrInstr ins = true := noLitAddrInstr_of_getElem? hno hpk
  have hopClean : opClean ins.operation = true := opClean_of_noLitAddrProg_getElem? hno hpk
  have htail := hrefK.2.2 (img.text.extract (off + 4) img.text.size).data.toList
  have haddrEq' : (h.layout.toSpec.apply h.prog).addrOf k = baseAddr + Int64.ofNat off := by
    change h.layout.start + Int64.ofNat off = _; rw [hload.layout_start]
  rw [← hszEq, hsz4, haddrEq'] at htail; dsimp only [CodeBlob.mkChecked] at htail
  change ArmXmlKrakenDecodeRel baseAddr labelsNat poolAddr
    ((img.text.extract off (off + 4)).data.toList ++
      (img.text.extract (off + 4) img.text.size).data.toList)
    4 ins (baseAddr + Int64.ofNat off) (arm64LabelsOf exe) at htail
  obtain ⟨_, dec0, hdec0, hnormEq, _, _⟩ :=
    decodeToKraken_of_decodeRel hpool hsz hoff4 hnoIns htail
  obtain ⟨_, dec, ins', hdec, hins', hinterp⟩ :=
    instr_interp_eq_of_decodeRel (L := Kraken.Executable.labels exe) (dummy := ⟨fun _ => none⟩)
      hpool hsz hoff4 hnoIns htail st.data
      (fun data' => Kraken.Effects.done ⟨data', st.pc + Int64.ofNat 4⟩)
      (fun tgt data' => Kraken.Effects.done ⟨data', tgt⟩)
  have hdecEq : dec0 = dec := Option.some.inj (hdec0.symm.trans hdec)
  subst hdecEq
  have hopClean' : opClean ins'.operation = true := by
    rw [opClean_of_normInstr (hnormEq.trans hins'), hopClean]
  dsimp only at hinterp
  have hpc4 : baseAddr + Int64.ofNat (off + 4) = st.pc + Int64.ofNat 4 := by
    rw [hpcBase]; apply int64_eq_of_toBitVec_eq
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat']
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hfit := hload.fits_addr; omega
  rw [← hpcBase, hpc4] at hinterp
  have hright :
      stepB img baseAddr st .done =
        (@Instr.interp ⟨fun _ => none⟩ ins' st.data
          ⟨st.pc, st.pc + Int64.ofNat 4⟩
          (fun data' => Kraken.Effects.done ⟨data', st.pc + Int64.ofNat 4⟩)
          (fun tgt data' => Kraken.Effects.done ⟨data', tgt⟩)) := by
    unfold stepB; dsimp only
    rw [dite_eq_left hinRange, dite_eq_left halignCond, hoffDiff, hdec]
    dsimp only; rw [hins']; dsimp only; simp only [hopClean', ↓reduceIte]
  exact hright.trans hinterp.symm

/-! ## 4. Simulation & PR-13 Bridge Theorems -/

private noncomputable abbrev arm64ByteSemOps : ByteSemOps Instr ConstExpr Effects where
  mach := arm64Machine
  CodeLoaded := Arm64V2CodeLoaded ArmXmlKrakenDecodeRel
  BaseOk := fun b => b.toUInt64.toNat % 4 = 0
  ProgClean := fun p => noLitAddrProg p = true
  byteSem := byteSem
  stepBDone := fun img baseAddr st => stepB img baseAddr st .done
  doneEff := Kraken.Effects.done
  effAll := fun e P => Kraken.Effects.All P e
  effReach := arm64EffectsReach
  progOf := @Host.prog
  layoutOf := @Host.layout
  exeOf := @Host.exe
  interpOf := fun h => @Directives.interp (Kraken.Executable.labels (@Host.exe h))

private theorem arm64ByteSemBridge : ByteSemBridge arm64ByteSemOps where
  hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel
  hDoneMk := fun _ => rfl
  hStep1 := fun _ _ _ => rfl
  hStepRel := fun _ _ _ => rfl
  hallDone := fun _ _ h => h
  hExeGetElem := fun h k => @Host.exe_getElem? h k
  hLoadTextSize := fun hload => by
    have hlen : (Kraken.Executable.program (@Host.exe _)).length = (Host.prog).length := by
      simp [Host.exe, Kraken.Layout.apply]
    rw [hlen]; exact hload.text_size_eq.symm
  hLoadStart := fun hload => hload.layout_start
  hLoadFits := fun hload => hload.fits_addr
  hPcIff := fun _ _ => Iff.rfl
  hByteStepRelStutter := fun hra => byte_stepRel_stutter_of_ra_outside hra
  hBaseOfByteSteps := baseAlign_of_byteSteps
  hNil := fun _ _ _ _ => rfl
  hStepInert := fun h k d _ data pc ret hpk hsz => by
    dsimp only [Directives.interp]
    exact @inert_of_size_zero h.prog h.layout (Kraken.Executable.labels (@Host.exe h)) k d hpk hsz
      data ⟨pc, pc + Int64.ofNat (h.layout.size k)⟩ (by rw [hsz]; simp) _ ret
  hPre := fun h _ _ hc hp => @Host.directivesAtAddress_addrOf h _ _ hc hp
  hLabelSize := fun _ _ _ hpk => by unfold Kraken.Layout.size; rw [hpk]
  hByteArrayFail := fun h _ _ k bs hpk hpos => by
    have hszB : h.layout.size k = bs.size := by unfold Kraken.Layout.size; rw [hpk]
    have hneEmpty : bs.isEmpty = false := by
      cases hbs : bs.size with | zero => omega | succ _ => simp [ByteArray.isEmpty, hbs]
    dsimp only [ByteSemOps.stepOne, Directives.interp, Directive.interp]
    rw [hneEmpty]; exact id
  hWordFail := fun h _ _ k bytes _ hpk hpos => by
    have hszW : h.layout.size k = bytes := by unfold Kraken.Layout.size; rw [hpk]
    cases bytes with
    | zero => omega
    | succ _ =>
      dsimp only [ByteSemOps.stepOne, Directives.interp, Directive.interp]; exact id
  hNoPseudo := fun hload => let ⟨_, _, _, hr⟩ := hload.refines_prog; hr.noPseudo _
  hStepBDoneRa := @fun _ _ _ hra _ hpc => stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, Directives.interp, Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

/-- **PR-13 / PR-17 Specification Bridge (`<= std3`):** any `CodeImage.Spec` under
`arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack` on an image with `< 2^63` text
bytes whose host programs satisfy `noLitAddrProg` (no `.lit (.addr _)`, `opClean`, 4B-aligned data)
lifts unconditionally to the host-free byte-fetching semantics `byteSem`. -/
public theorem spec_byteSem_of_pinned {hostOf : Int64 → _root_.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    (hsz : img.text.size < 2 ^ 63)
    (hnoAddr : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noLitAddrProg (hostOf baseAddr).prog = true)
    (hspec : img.Spec (arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack)
      dom fn abi post) :
    img.Spec byteSem dom fn abi post :=
  arm64ByteSemBridge.spec_byteSem_of_pinned (hostOf := hostOf) hsz hnoAddr hspec

/-- **Realization Wrapper (`<= std3`):** lifts any host-pinned `Realization` to a host-free
`Realization byteSem U`. -/
@[expose] public def realize_byteSem {U : QbeUnit} {hostOf : Int64 → _root_.Host}
    (R : Realization (arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack) U)
    (hsz : R.image.text.size < 2 ^ 63)
    (hnoAddr : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + R.image.text.size < 2 ^ 64 →
      noLitAddrProg (hostOf baseAddr).prog = true) :
    Realization byteSem U where
  image := R.image
  exports := R.exports
  lift := fun hfn hcall => spec_byteSem_of_pinned hsz hnoAddr (R.lift hfn hcall)

/-- **PR-13 / PR-17 Operational Reflection (`<= std3`):** any operational `byteSem` run on a
domain-valid input (`dom ins = true`) of a pinned specification whose host programs satisfy
`noLitAddrProg` reflects back into a pinned `Arm64Steps` run under
`arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack`. -/
public theorem returns_pinned_of_byteSem {hostOf : Int64 → _root_.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.Spec (arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack)
      dom fn abi post)
    (hdom : dom ins = true)
    (hnoAddr : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noLitAddrProg (hostOf baseAddr).prog = true)
    (hret : img.Returns byteSem fn abi ins obs) :
    img.Returns (arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack)
      fn abi ins obs :=
  arm64ByteSemBridge.returns_pinned_of_byteSem (hostOf := hostOf) hspec hdom hnoAddr hret

/-- **Operational Lifting (`<= std3`):** any operational 4-byte-aligned
`arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack` run on a domain-valid input
lifts to a host-free `byteSem` run. -/
public theorem returns_byteSem_of_pinned {hostOf : Int64 → _root_.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.Spec (arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack)
      dom fn abi post)
    (hsz : img.text.size < 2 ^ 63)
    (hdom : dom ins = true)
    (hnoAddr : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noLitAddrProg (hostOf baseAddr).prog = true)
    (hret : ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
      baseAddr.toUInt64.toNat % 4 = 0 ∧
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr (hostOf baseAddr) ∧
      img.entry? fn = some off ∧ off < img.text.size ∧
      Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
      Arm64Steps (hostOf baseAddr) ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = obs.rc ∧
      ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs) :
    img.Returns byteSem fn abi ins obs :=
  arm64ByteSemBridge.returns_byteSem_of_pinned_base (hostOf := hostOf) hspec hsz hdom hnoAddr hret

/-- Convenience helper lifting an explicit 4-byte-aligned `Eventually` trace on `hostOf baseAddr`
directly into `img.Returns byteSem`. -/
public theorem returns_byteSem_of_eventually {hostOf : Int64 → _root_.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.Spec (arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack)
      dom fn abi post)
    (hsz : img.text.size < 2 ^ 63) (hdom : dom ins = true)
    (hnoAddr : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noLitAddrProg (hostOf baseAddr).prog = true)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (off : Nat) (hent : img.entry? fn = some off) (hoff : off < img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr (hostOf baseAddr))
    (hconf : Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R)
    (hev : Eventually (step1 (@Host.exe (hostOf baseAddr)))
      (fun st => st.pc = ra ∧ (st.data.regs.getXReg .X0).toBitVec = obs.rc ∧
        ArenaReadsOuts st.data.dmem scrBufs abi.outs obs.outs)
      ⟨s, baseAddr + Int64.ofNat off⟩) :
    img.Returns byteSem fn abi ins obs := by
  obtain ⟨st', hsteps, hpc, hrc, houts⟩ :=
    eventually_exists_steps (step1 := fun h => step1 (@Host.exe h))
      (stepRel := fun h => arm64StepRel (@Host.exe h)) arm64StepRel_exists hev
  exact returns_byteSem_of_pinned hspec hsz hdom hnoAddr
    ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      halign, hfit, hload, hent, hoff, hconf, hsteps, hpc, hrc, houts⟩

public theorem u64ToLEBytes_size (v : UInt64) : (u64ToLEBytes v).size = 8 := by
  simp [u64ToLEBytes, pushU64LE, pushU32LE, ByteArray.size_push]

public theorem noLitAddrProg_arm64PoolTailDirs (ablob : Arm64CodeBlob) :
    noLitAddrProg (arm64PoolTailDirs ablob) = true := by
  unfold arm64PoolTailDirs noLitAddrProg
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨by cases ablob.needPadWord <;> rfl, ?_⟩
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hd
  dsimp only [noLitAddrDir]; rw [u64ToLEBytes_size v]; decide

end LeanQbe.T.Arm64.Native
