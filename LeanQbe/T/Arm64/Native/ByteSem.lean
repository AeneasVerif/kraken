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

open Std Kraken
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Byte-Fetching Single-Step Transition `stepB` & Trace Relations -/

/-- Single-step AArch64 byte-fetching machine semantics (`stepB`).
When `st.pc` lies in `[baseAddr, baseAddr + img.text.size - 4]`, fetches 4 bytes from `img.text`
at `st.pc - baseAddr`, decodes via `decodeWord` and `decodeToKraken`, and executes the resulting
`Kraken.AArch64.Instr`. Decoded failures raise `.unimplemented`; out-of-range PCs stutter. -/
@[expose] public def stepB (img : CodeImage) (baseAddr : Int64) (st : MachineState)
    (ret : MachineState → Effects) : Effects :=
  let pcNat := st.pc.toUInt64.toNat
  let baseNat := baseAddr.toUInt64.toNat
  if _ : baseNat ≤ pcNat ∧ pcNat + 4 ≤ baseNat + img.text.size then
    let off := pcNat - baseNat
    let word := readU32LE img.text off
    match decodeWord word with
    | none => .unimplemented s!"stepB: undecodable word {word} at offset {off}"
    | some dec =>
      match decodeToKraken img.text off dec with
      | none => .unimplemented s!"stepB: unsupported op at offset {off}"
      | some ins =>
        letI : Labels := ⟨fun _ => none⟩
        let p : Std.Rco Int64 := ⟨st.pc, st.pc + Int64.ofNat 4⟩
        ins.interp st.data p
          (fun data' => ret ⟨data', st.pc + Int64.ofNat 4⟩)
          (fun tgt data' => ret ⟨data', tgt⟩)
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
      st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]
    rcases hra with hlt | hgt <;> omega
  simp [stepB, hnot]

public theorem byte_stepRel_stutter_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) :
    ∀ st st', st.pc = ra → (byteStepRel img baseAddr st st' ↔ st' = st) := by
  intro st st' hpc
  unfold byteStepRel
  rw [stepB_done_of_ra_outside hra hpc]
  simp [arm64EffectsReach]

public theorem byte_eventually_sound_at_ra {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {P : MachineState → Prop}
    {st₀ st' : MachineState}
    (hev : Eventually (byteStep1 img baseAddr) (fun st => st.pc = ra ∧ P st) st₀)
    (hsteps : ByteSteps img baseAddr st₀ st') (hpc : st'.pc = ra) : P st' :=
  eventually_sound_at_ra (e := ()) (step1 := fun _ => byteStep1 img baseAddr)
    (stepRel := fun _ => byteStepRel img baseAddr) (pc := MachineState.pc)
    byteStepRel_sound (byte_stepRel_stutter_of_ra_outside hra) hev hsteps hpc

/-! ## 2. Closed Host-Free Byte-Fetching Semantics `byteSem : NativeSem` -/

/-- **Host-free AArch64 byte-fetching native semantics.**
Models execution directly on `img.text` via `stepB` (`readU32LE` + official Arm XML `decodeWord`
+ `decodeToKraken` + Kraken `Instr.interp`), with no `Host` or `Arm64V2CodeLoaded` pin. -/
@[expose] public def byteSem : NativeSem where
  arch := .aarch64
  mayReturn := fun img entry abi ins obs =>
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.text.size < 2 ^ 63 ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
      ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = obs.rc ∧
      ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs
  wp := fun img entry abi domOk Q =>
    img.text.size < 2 ^ 63 ∧
    ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
      Arm64V2HostConfEx img entry abi domOk maxNativeStack ∧
      (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
        ∀ off, img.entry? entry = some off → off < img.text.size →
          ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
            Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R →
            Eventually (byteStep1 img baseAddr)
              (Arm64ReturnPost s ra bound R scrBufs abi.outs (Q ins))
              ⟨s, baseAddr + Int64.ofNat off⟩)
  wp_mono := fun himpl hwp =>
    byteSem_wp_mono_core (M := arm64Machine) (step1 := byteStep1) himpl hwp
  wp_sound := fun hwp hdom hmay =>
    byteSem_wp_sound_core (M := arm64Machine) (step1 := byteStep1) (stepRel := byteStepRel)
      byteStepRel_sound byte_stepRel_stutter_of_ra_outside hwp hdom hmay
  wp_total := fun hwp hdom =>
    byteSem_wp_total_core (M := arm64Machine) (step1 := byteStep1) (stepRel := byteStepRel)
      (fun {_ _ _ _} => byteStepRel_exists) hwp hdom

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

private theorem directivesInterp_append_inert_of_size_zero (h : _root_.Host) :
    ∀ (l₁ l₂ : List (Kraken.Sized _root_.Directive)) (data : MachineData) (pc : Int64)
      (ret : Int64 → MachineData → Effects),
      (∀ c ∈ l₁, c ∈ Kraken.Executable.program (@Host.exe h) ∧ c.size = 0) →
      (@_root_.Directives.interp (_root_.Executable.labels (@Host.exe h)) (l₁ ++ l₂) data pc ret) =
        (@_root_.Directives.interp (_root_.Executable.labels (@Host.exe h)) l₂ data pc ret) :=
  LeanQbe.T.Native.directivesInterp_append_inert_of_size_zero h.prog h.layout (@Host.exe h)
    (@Host.exe_getElem? h)
    (@_root_.Directives.interp (_root_.Executable.labels (@Host.exe h)))
    (fun k d _ds data pc ret hpk hsz =>
      @inert_of_size_zero h.prog h.layout (_root_.Executable.labels (@Host.exe h)) k d hpk hsz data
        ⟨pc, pc + Int64.ofNat (h.layout.size k)⟩ _ ret)

private theorem directivesInterp_inert_of_size_zero (h : _root_.Host)
    (ds : List (Kraken.Sized _root_.Directive)) (data : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects)
    (hall : ∀ c ∈ ds, c ∈ Kraken.Executable.program (@Host.exe h) ∧ c.size = 0) :
    (@_root_.Directives.interp (_root_.Executable.labels (@Host.exe h)) ds data pc ret) =
      ret pc data :=
  LeanQbe.T.Native.directivesInterp_inert_of_size_zero h.prog h.layout (@Host.exe h)
    (@Host.exe_getElem? h)
    (@_root_.Directives.interp (_root_.Executable.labels (@Host.exe h)))
    (fun _ _ _ => rfl)
    (fun k d _ds data pc ret hpk hsz =>
      @inert_of_size_zero h.prog h.layout (_root_.Executable.labels (@Host.exe h)) k d hpk hsz data
        ⟨pc, pc + Int64.ofNat (h.layout.size k)⟩ _ ret)
    ds data pc ret hall

private theorem host_addrOf_eq_base_add {DecodeRel : Arm64V2DecodeRel} {img : CodeImage}
    {baseAddr : Int64} {h : _root_.Host} (hload : Arm64V2CodeLoaded DecodeRel img baseAddr h)
    (k : Nat) :
    @Host.addrOf h k = baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) := by
  change Kraken.Executable.startAddr (@Host.exe h) +
    Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) = _
  have hs : Kraken.Executable.startAddr (@Host.exe h) = baseAddr := hload.layout_start
  rw [hs]

private theorem stepB_eq_host_step_of_pos_dir
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : noLitAddrProg h.prog = true)
    {st : MachineState} {Q : MachineState → Prop}
    (hstep : step1 (@Host.exe h) st Q)
    {k : Nat} {c : Kraken.Sized _root_.Directive}
    (hcProg : (Kraken.Executable.program (@Host.exe h))[k]? = some c)
    (hcPos : 0 < c.size)
    (hpc : st.pc = @Host.addrOf h k) :
    _root_.Executable.step (@Host.exe h) st .done = stepB img baseAddr st .done := by
  let exe := @Host.exe h
  have hpre := @Host.directivesAtAddress_addrOf h k c hcProg hcPos
  rcases hpre with ⟨pre, hds, hpre0⟩
  have hpreMem : ∀ x ∈ pre, x ∈ Kraken.Executable.program exe ∧ x.size = 0 := by
    intro x hx
    have hxDs : x ∈ Kraken.Executable.directivesAtAddress exe (@Host.addrOf h k) := by
      rw [hds]; simp [hx]
    exact ⟨mem_program_of_mem_directivesAtAddress hxDs, hpre0 x hx⟩
  have hhk := @Host.exe_getElem? h k
  rw [hcProg] at hhk
  cases hpk : h.prog[k]? with
  | none => rw [hpk] at hhk; cases hhk
  | some d =>
    rw [hpk] at hhk
    simp only [Option.map_some, Option.some.injEq] at hhk
    subst hhk
    have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
    have hstepEq :
        _root_.Executable.step exe st .done =
          @_root_.Directives.interp (_root_.Executable.labels exe)
            [{ directive := d, size := h.layout.size k }] st.data st.pc
            (fun pc' s' => .done ⟨s', pc'⟩) := by
      unfold _root_.Executable.step
      rw [hpc, hds]
      exact directivesInterp_append_inert_of_size_zero h pre
        [{ directive := d, size := h.layout.size k }]
        st.data (@Host.addrOf h k) _ hpreMem
    rw [hstepEq]
    rcases hload.refines_prog with ⟨labelsNat, poolAddr, hpool, href⟩
    have hprogLen : (Kraken.Executable.program exe).length = h.prog.length := by
      simp [exe, Host.exe, Kraken.Layout.apply]
    have htotSize : Kraken.Executable.sizeBefore exe h.prog.length = img.text.size :=
      href.1.symm
    have hrefK := href.2.2 k hklt
    have hdk : h.prog[k] = d := (List.getElem?_eq_some_iff.mp hpk).2
    cases d with
    | label lbl =>
      have hz : h.layout.size k = 0 := by unfold Kraken.Layout.size; rw [hpk]
      change 0 < h.layout.size k at hcPos
      omega
    | byteArray bs =>
      have hbsPos : 0 < bs.size := by
        have hszB : h.layout.size k = bs.size := by unfold Kraken.Layout.size; rw [hpk]
        change 0 < h.layout.size k at hcPos
        omega
      have hneEmpty : bs.isEmpty = false := by
        cases hbs : bs.size with
        | zero => omega
        | succ _ => simp [ByteArray.isEmpty, hbs]
      have hunimpl : (@_root_.Directives.interp (_root_.Executable.labels exe)
          [{ directive := .byteArray bs, size := h.layout.size k }]
          st.data st.pc (fun pc' s' => .done ⟨s', pc'⟩)) =
          .unimplemented s!"Unimplemented: execution reached data block at {st.pc}" := by
        simp [_root_.Directives.interp, _root_.Directive.interp, hneEmpty]
      have hfail : step1 exe st Q = False := by
        change (_root_.Executable.step exe st .done).All Q = False
        rw [hstepEq, hunimpl]; rfl
      exact False.elim (hfail ▸ hstep)
    | word bytes e =>
      have hne0 : bytes ≠ 0 := by
        have hszW : h.layout.size k = bytes := by unfold Kraken.Layout.size; rw [hpk]
        change 0 < h.layout.size k at hcPos
        omega
      have hunimpl : (@_root_.Directives.interp (_root_.Executable.labels exe)
          [{ directive := .word bytes e, size := h.layout.size k }]
          st.data st.pc (fun pc' s' => .done ⟨s', pc'⟩)) =
          .unimplemented s!"Unimplemented: execution reached data word at {st.pc}" := by
        cases bytes with
        | zero => exact absurd rfl hne0
        | succ _ => rfl
      have hfail : step1 exe st Q = False := by
        change (_root_.Executable.step exe st .done).All Q = False
        rw [hstepEq, hunimpl]; rfl
      exact False.elim (hfail ▸ hstep)
    | instr ins =>
      simp only [hdk] at hrefK
      have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
        unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
      have hrelEmpty := hrefK.2.2 []
      have hsz4 : h.layout.size k = 4 := hszEq.trans hrelEmpty.1
      have hnoff : Kraken.Executable.sizeBefore exe (k + 1) =
          Kraken.Executable.sizeBefore exe k + 4 := by
        have hsu := Kraken.Executable.sizeBefore_succ exe hcProg
        dsimp only at hsu
        rw [hsz4] at hsu; exact hsu
      have hleTot : Kraken.Executable.sizeBefore exe (k + 1) ≤ img.text.size := by
        rw [← htotSize, ← hprogLen]; exact Kraken.Executable.sizeBefore_le_total exe (k + 1)
      let off := Kraken.Executable.sizeBefore exe k
      have hoff4 : off + 4 ≤ img.text.size := by omega
      have hpcBase : st.pc = baseAddr + Int64.ofNat off :=
        hpc.trans (host_addrOf_eq_base_add hload k)
      have hfit := hload.fits_addr
      have hpcNat : st.pc.toUInt64.toNat = baseAddr.toUInt64.toNat + off := by
        rw [hpcBase]
        have h1 : (baseAddr + Int64.ofNat off).toBitVec.toNat =
            (baseAddr.toBitVec.toNat + (Int64.ofNat off).toBitVec.toNat) % 2 ^ 64 := by
          simp [Int64.toBitVec_add, BitVec.toNat_add]
        have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
        change (baseAddr + Int64.ofNat off).toBitVec.toNat = baseAddr.toBitVec.toNat + off
        rw [h1, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
        omega
      have hinRange : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
          st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.text.size := by omega
      have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by omega
      have hnoIns : noLitAddrInstr ins = true := noLitAddrInstr_of_getElem? hno hpk
      have htail := hrefK.2.2 (img.text.extract (off + 4) img.text.size).data.toList
      have haddrEq : (h.layout.toSpec.apply h.prog).addrOf k =
          baseAddr + Int64.ofNat off := host_addrOf_eq_base_add hload k
      rw [← hszEq, hsz4, haddrEq] at htail
      dsimp only [CodeBlob.mkChecked] at htail
      change ArmXmlKrakenDecodeRel baseAddr labelsNat poolAddr
        ((img.text.extract off (off + 4)).data.toList ++
          (img.text.extract (off + 4) img.text.size).data.toList)
        4 ins (baseAddr + Int64.ofNat off) (arm64LabelsOf exe) at htail
      obtain ⟨_, dec, ins', hdec, hins', hinterp⟩ :=
        instr_interp_eq_of_decodeRel (L := _root_.Executable.labels exe) (dummy := ⟨fun _ => none⟩)
          hpool hsz hoff4 hnoIns htail st.data
          (fun data' => Effects.done ⟨data', st.pc + Int64.ofNat 4⟩)
          (fun tgt data' => Effects.done ⟨data', tgt⟩)
      dsimp only at hinterp
      have hpc4 : baseAddr + Int64.ofNat (off + 4) = st.pc + Int64.ofNat 4 := by
        rw [hpcBase]
        apply int64_eq_of_toBitVec_eq
        simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat']
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [← hpcBase, hpc4] at hinterp
      have hleft :
          (@_root_.Directives.interp (_root_.Executable.labels exe)
            [{ directive := .instr ins, size := h.layout.size k }]
            st.data st.pc (fun pc' s' => Effects.done ⟨s', pc'⟩)) =
            (@_root_.Instr.interp (_root_.Executable.labels exe) ins st.data
              ⟨st.pc, st.pc + Int64.ofNat 4⟩
              (fun data' => Effects.done ⟨data', st.pc + Int64.ofNat 4⟩)
              (fun tgt data' => Effects.done ⟨data', tgt⟩)) := by
        simp only [_root_.Directives.interp, hsz4, _root_.Directive.interp]
      have hright :
          stepB img baseAddr st .done =
            (@_root_.Instr.interp ⟨fun _ => none⟩ ins' st.data
              ⟨st.pc, st.pc + Int64.ofNat 4⟩
              (fun data' => Effects.done ⟨data', st.pc + Int64.ofNat 4⟩)
              (fun tgt data' => Effects.done ⟨data', tgt⟩)) := by
        unfold stepB
        dsimp only
        split
        · rw [hoffDiff, hdec]
          dsimp only
          rw [hins']
        · rename_i hr
          exact absurd hinRange hr
      exact hleft.trans (hinterp.trans hright.symm)

/-! ## 4. Simulation & PR-13 Bridge Theorems -/

private noncomputable def arm64ByteSemBridge :
    ByteSemBridge _root_.Instr ConstExpr Effects where
  mach := arm64Machine
  CodeLoaded := Arm64V2CodeLoaded ArmXmlKrakenDecodeRel
  hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel
  ProgClean := fun p => noLitAddrProg p = true
  byteSem := byteSem
  stepDone := fun h st => _root_.Executable.step (@Host.exe h) st .done
  stepBDone := fun img baseAddr st => stepB img baseAddr st .done
  doneEff := Effects.done
  effAll := fun e P => Effects.All P e
  effReach := arm64EffectsReach
  progOf := @Host.prog
  layoutOf := @Host.layout
  exeOf := @Host.exe
  addrOf := @Host.addrOf
  hStep1 := fun _ _ _ => rfl
  hStepRel := fun _ _ _ => rfl
  hallDone := fun _ _ h => h
  hReachSound := fun eff _ _ hr hall => arm64EffectsReach_sound eff hall hr
  hExeProgLen := fun h => by simp [Host.exe, Kraken.Layout.apply]
  hExeGetElem := fun h k => @Host.exe_getElem? h k
  hLoadTextSize := fun hload hlen => by rw [hlen]; exact hload.text_size_eq.symm
  hLoadFits := fun hload => hload.fits_addr
  hAddrOfEq := fun hload k => host_addrOf_eq_base_add hload k
  hPcIff := fun _ _ => Iff.rfl
  hWithAddrsEq := fun h k => Kraken.Executable.getElem?_withAddresses_eq (@Host.exe h) k
  hByteStepRelStutter := fun hra => byte_stepRel_stutter_of_ra_outside hra
  hStepInertDone := fun h st ds hmem hds => by
    subst hds
    unfold _root_.Executable.step
    exact directivesInterp_inert_of_size_zero h _ st.data st.pc _ hmem
  hStepBDoneRa := @fun _ _ _ hra _ hpc => stepB_done_of_ra_outside hra hpc
  hStepPos := fun hload hsz hno hs hpk hcPos haddr =>
    stepB_eq_host_step_of_pos_dir hload hsz hno hs hpk hcPos haddr
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

/-- **PR-13 / PR-17 Specification Bridge (`<= std3`):** any `CodeImage.Spec` under
`arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack` on an image with `< 2^63` text
bytes whose host programs contain no `.lit (.addr _)` directives lifts unconditionally to the
host-free byte-fetching semantics `byteSem`. -/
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
domain-valid input (`dom ins = true`) of a pinned specification whose host programs have no
`.lit (.addr _)` reflects back into a pinned `Arm64Steps` run under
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

/-- **Operational Lifting (`<= std3`):** any operational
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
    (hret : img.Returns (arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack)
      fn abi ins obs) :
    img.Returns byteSem fn abi ins obs :=
  arm64ByteSemBridge.returns_byteSem_of_pinned (hostOf := hostOf) hspec hsz hdom hnoAddr hret

public theorem noLitAddrProg_arm64PoolTailDirs (ablob : Arm64CodeBlob) :
    noLitAddrProg (arm64PoolTailDirs ablob) = true := by
  unfold arm64PoolTailDirs noLitAddrProg
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨by cases ablob.needPadWord <;> rfl, ?_⟩
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
  rfl

end LeanQbe.T.Arm64.Native
