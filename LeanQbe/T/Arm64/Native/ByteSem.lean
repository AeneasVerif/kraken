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

private theorem pcNat_add_off {baseAddr : Int64} {off sz : Nat}
    (hfit : baseAddr.toUInt64.toNat + sz < 2 ^ 64) (hoff : off < sz) :
    (baseAddr + Int64.ofNat off).toUInt64.toNat = baseAddr.toUInt64.toNat + off := by
  have h1 : (baseAddr + Int64.ofNat off).toBitVec.toNat =
      (baseAddr.toBitVec.toNat + (Int64.ofNat off).toBitVec.toNat) % 2 ^ 64 := by
    simp [Int64.toBitVec_add, BitVec.toNat_add]
  have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
  change (baseAddr + Int64.ofNat off).toBitVec.toNat = baseAddr.toBitVec.toNat + off
  rw [h1, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  omega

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

private theorem exists_aligned_baseAddr {img : CodeImage} {ra : Int64}
    (hsz : img.text.size < 2 ^ 63) :
    ∃ baseAddr : Int64,
      baseAddr.toUInt64.toNat % 4 = 0 ∧
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      RaOutsideImage baseAddr img.text.size ra := by
  by_cases hlt : ra.toUInt64.toNat < 2 ^ 63
  · refine ⟨Int64.ofNat (2 ^ 63), ?_, ?_, Or.inl ?_⟩
    · change ((Int64.ofNat (2 ^ 63)).toBitVec.toNat) % 4 = 0
      rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    · change ((Int64.ofNat (2 ^ 63)).toBitVec.toNat) + img.text.size < 2 ^ 64
      rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
    · change ra.toUInt64.toNat < (Int64.ofNat (2 ^ 63)).toBitVec.toNat
      rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
  · refine ⟨0, by decide, ?_, Or.inr ?_⟩
    · change 0 + img.text.size < 2 ^ 64; omega
    · change 0 + img.text.size < ra.toUInt64.toNat; omega

/-- **Host-free AArch64 byte-fetching native semantics.**
Models execution directly on `img.text` via `stepB` (mandatory 4-byte PC/base alignment check,
`readU32LE` + official Arm XML `decodeWord` + `decodeToKraken` + `opClean` ABI gate + Kraken
`Instr.interp`), with no `Host` or `Arm64V2CodeLoaded` pin. -/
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
      (∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4 = 0 →
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
        ∀ off, img.entry? entry = some off → off < img.text.size →
          ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
            Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R →
            Eventually (byteStep1 img baseAddr)
              (Arm64ReturnPost s ra bound R scrBufs abi.outs (Q ins))
              ⟨s, baseAddr + Int64.ofNat off⟩)
  wp_mono := by
    intro img entry abi domOk P Q himpl ⟨hsz, bound, hle, hM, hconfEx, hcall⟩
    refine ⟨hsz, bound, hle, hM, hconfEx,
      fun baseAddr halign hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
    exact eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hp⟩, hmem⟩ =>
        ⟨hpc, hcal, hsp, ⟨outs, houts, himpl ins _ hdom hp⟩, hmem⟩)
      (hcall baseAddr halign hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf)
  wp_sound := by
    intro img entry abi domOk Q ins obs ⟨_, bound, hle, hM, _, hcall⟩ hdom hmay
    rcases hmay with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hfit, _, hent, hoff, hconfMax, hsteps, hpc, hrc, houtsObs⟩
    have halign := baseAlign_of_byteSteps hfit hoff hconfMax.ra_outside hsteps hpc
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    have hev : Eventually (byteStep1 img baseAddr)
        (fun st => st.pc = ra ∧
          ∃ outs : NativeOutputs,
            ArenaReadsOuts st.data.dmem scrBufs abi.outs outs ∧
            Q ins ⟨(st.data.regs.getXReg .X0).toBitVec, outs⟩)
        ⟨s, baseAddr + Int64.ofNat off⟩ :=
      eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
        (hcall baseAddr halign hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨outs', houts', hq⟩ :=
      byte_eventually_sound_at_ra hconfMax.ra_outside hev hsteps hpc
    have houtsEq : outs' = obs.outs := houts'.unique houtsObs
    rcases obs with ⟨rc, outs⟩
    dsimp only at hrc houtsEq
    rw [hrc, houtsEq] at hq
    exact hq
  wp_total := by
    intro img entry abi domOk Q ins ⟨hsz, bound, hle, hM, hconfEx, hcall⟩ hdom
    obtain ⟨_, off, inBufs, scrBufs, s, ra, R, _, hent, hoff, hconfMax⟩ := hconfEx ins hdom
    obtain ⟨baseAddr', halign', hfit', houtside'⟩ := exists_aligned_baseAddr (ra := ra) hsz
    let hconfMax' : Arm64ConformingCall img baseAddr' abi ins inBufs scrBufs s ra
        maxNativeStack R := { hconfMax with ra_outside := houtside' }
    obtain ⟨R', hconf⟩ := hconfMax'.shrink_bound hle hM
    obtain ⟨st', hsteps, hpost⟩ := byte_eventually_exists_steps
      (hcall baseAddr' halign' hfit' off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨hpc, _, _, ⟨outs, houts, _⟩, _⟩ := hpost
    exact ⟨⟨(st'.data.regs.getXReg .X0).toBitVec, outs⟩,
      baseAddr', off, inBufs, scrBufs, s, ra, R, st',
      hfit', hsz, hent, hoff, hconfMax', hsteps, hpc, rfl, houts⟩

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

private theorem sizeBefore_mod4_of_noLitAddr {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hno : noLitAddrProg h.prog = true) :
    ∀ k, k ≤ h.prog.length → Kraken.Executable.sizeBefore (@Host.exe h) k % 4 = 0 := by
  rcases hload.refines_prog with ⟨labelsNat, poolAddr, _, href⟩
  intro k hkLe
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkLt : k < h.prog.length := by omega
    have hprogLen : (Kraken.Executable.program (@Host.exe h)).length = h.prog.length := by
      simp [Host.exe, Kraken.Layout.apply]
    cases hc : (Kraken.Executable.program (@Host.exe h))[k]? with
    | none =>
      have hlt' : k < (Kraken.Executable.program (@Host.exe h)).length := by omega
      rw [List.getElem?_eq_getElem hlt'] at hc; cases hc
    | some c =>
      rw [Kraken.Executable.sizeBefore_succ (@Host.exe h) hc]
      have hhk := @Host.exe_getElem? h k
      rw [hc] at hhk
      cases hpk : h.prog[k]? with
      | none => rw [hpk] at hhk; cases hhk
      | some d =>
        rw [hpk] at hhk
        simp only [Option.map_some, Option.some.injEq] at hhk
        subst hhk
        have hdm := dirSize_mod4_of_noLitAddrProg hno (List.mem_of_getElem? hpk)
        have hcMod : h.layout.size k % 4 = 0 := by
          cases d with
          | label _ =>
            have hz : h.layout.size k = 0 := by unfold Kraken.Layout.size; rw [hpk]
            rw [hz]
          | byteArray bs =>
            have hs : h.layout.size k = bs.size := by unfold Kraken.Layout.size; rw [hpk]
            rw [hs]; exact hdm
          | word n _ =>
            have hs : h.layout.size k = n := by unfold Kraken.Layout.size; rw [hpk]
            rw [hs]; exact hdm
          | instr ins =>
            have hrefK := href.2.2 k hkLt
            have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
            simp only [hdk] at hrefK
            have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
              unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
            have hsz4 : h.layout.size k = 4 := hszEq.trans (hrefK.2.2 []).1
            rw [hsz4]
        have hih := ih (by omega)
        dsimp only
        omega

private theorem stepB_eq_host_step_of_pos_dir
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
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
      have hoffMod : off % 4 = 0 := sizeBefore_mod4_of_noLitAddr hload hno k (by omega)
      have hinRange : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
          st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := by omega
      have halignCond : baseAddr.toUInt64.toNat % 4 = 0 ∧
          st.pc.toUInt64.toNat % 4 = 0 ∧
          st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.text.size := by omega
      have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by omega
      have hnoIns : noLitAddrInstr ins = true := noLitAddrInstr_of_getElem? hno hpk
      have hopClean : opClean ins.operation = true := opClean_of_noLitAddrProg_getElem? hno hpk
      have htail := hrefK.2.2 (img.text.extract (off + 4) img.text.size).data.toList
      have haddrEq : (h.layout.toSpec.apply h.prog).addrOf k =
          baseAddr + Int64.ofNat off := host_addrOf_eq_base_add hload k
      rw [← hszEq, hsz4, haddrEq] at htail
      dsimp only [CodeBlob.mkChecked] at htail
      change ArmXmlKrakenDecodeRel baseAddr labelsNat poolAddr
        ((img.text.extract off (off + 4)).data.toList ++
          (img.text.extract (off + 4) img.text.size).data.toList)
        4 ins (baseAddr + Int64.ofNat off) (arm64LabelsOf exe) at htail
      obtain ⟨_, dec0, hdec0, hnormEq, _, _⟩ :=
        decodeToKraken_of_decodeRel hpool hsz hoff4 hnoIns htail
      obtain ⟨_, dec, ins', hdec, hins', hinterp⟩ :=
        instr_interp_eq_of_decodeRel (L := _root_.Executable.labels exe) (dummy := ⟨fun _ => none⟩)
          hpool hsz hoff4 hnoIns htail st.data
          (fun data' => Effects.done ⟨data', st.pc + Int64.ofNat 4⟩)
          (fun tgt data' => Effects.done ⟨data', tgt⟩)
      have hdecEq : dec0 = dec := Option.some.inj (hdec0.symm.trans hdec)
      subst hdecEq
      have hopClean' : opClean ins'.operation = true := by
        rw [opClean_of_normInstr (hnormEq.trans hins'), hopClean]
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
        rw [dite_eq_left hinRange, dite_eq_left halignCond, hoffDiff, hdec]
        dsimp only
        rw [hins']
        dsimp only
        simp only [hopClean', ↓reduceIte]
      exact hleft.trans (hinterp.trans hright.symm)

/-! ## 4. Simulation & PR-13 Bridge Theorems -/

private theorem arm64_stepB_eq_host_step_of_eventually
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63) (hno : noLitAddrProg h.prog = true)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} (hP : ∀ st, P st → st.pc = ra)
    {st : MachineState} (hev : Eventually (step1 (@Host.exe h)) P st) :
    _root_.Executable.step (@Host.exe h) st .done = stepB img baseAddr st .done := by
  classical
  let exe := @Host.exe h
  let ds := Kraken.Executable.directivesAtAddress exe st.pc
  by_cases hall0 : ∀ c ∈ ds, c.size = 0
  · have hmem : ∀ c ∈ ds, c ∈ Kraken.Executable.program exe ∧ c.size = 0 :=
      fun c hc => ⟨mem_program_of_mem_directivesAtAddress hc, hall0 c hc⟩
    have hdone : _root_.Executable.step exe st .done = Effects.done st := by
      unfold _root_.Executable.step
      exact directivesInterp_inert_of_size_zero h _ st.data st.pc _ hmem
    have hpcRa : st.pc = ra :=
      eventually_host_pc_eq_of_step_done (step1 := step1 exe)
        (stepDone := fun s => _root_.Executable.step exe s .done)
        (doneEff := Effects.done) (effAll := fun e Q => Effects.All Q e)
        (pc := MachineState.pc) (fun _ _ => rfl) (fun _ _ h => h) hP hev hdone
    rw [hdone, stepB_done_of_ra_outside hra hpcRa]
  · have hex : ∃ c ∈ ds, 0 < c.size := by
      by_cases hne : ∃ c ∈ ds, 0 < c.size
      · exact hne
      · exact False.elim (hall0 fun c hc => Nat.eq_zero_of_not_pos fun hpos => hne ⟨c, hc, hpos⟩)
    obtain ⟨c, hcDs, hcPos⟩ := hex
    obtain ⟨x, hxTake, hxc⟩ := List.mem_map.mp hcDs
    obtain ⟨hxPred, hxDrop⟩ := mem_takeWhile_pred _ hxTake
    have hxAddr : x.addr = st.pc := by simp only [decide_eq_true_eq] at hxPred; exact hxPred
    have hxIn : x ∈ Kraken.Executable.withAddresses exe := mem_dropWhile_mem _ hxDrop
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hxIn
    have hget := Kraken.Executable.getElem?_withAddresses_eq exe k
    rw [List.getElem?_eq_getElem hk, hxk] at hget
    cases hpk : (Kraken.Executable.program exe)[k]? with
    | none => rw [hpk] at hget; cases hget
    | some c' =>
      rw [hpk] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      have hcc' : c' = c := (congrArg (·.toSized) hget).symm.trans hxc
      subst hcc'
      have hpcVal : st.pc = @Host.addrOf h k := hxAddr.symm.trans (congrArg (·.addr) hget)
      cases hev with
      | done _ hp =>
        have hprogLen : (Kraken.Executable.program exe).length = h.prog.length := by
          simp [exe, Host.exe, Kraken.Layout.apply]
        have htot : Kraken.Executable.sizeBefore exe (Kraken.Executable.program exe).length =
            img.text.size := by rw [hprogLen]; exact hload.text_size_eq.symm
        have hsu : Kraken.Executable.sizeBefore exe (k + 1) =
            Kraken.Executable.sizeBefore exe k + c'.size :=
          Kraken.Executable.sizeBefore_succ exe hpk
        have hle1 : Kraken.Executable.sizeBefore exe (k + 1) ≤ img.text.size := by
          rw [← htot]; exact Kraken.Executable.sizeBefore_le_total exe (k + 1)
        have hlt : Kraken.Executable.sizeBefore exe k < img.text.size := by omega
        have hRawEq : ra = baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k) :=
          (hP _ hp).symm.trans (hpcVal.trans (host_addrOf_eq_base_add hload k))
        have hnat := pcNat_add_off hload.fits_addr hlt
        rw [← hRawEq] at hnat
        rcases hra with hltRa | hgtRa <;> omega
      | step _ _ hs _ =>
        exact stepB_eq_host_step_of_pos_dir halign hload hsz hno hs hpk hcPos hpcVal

private theorem arm64_eventually_byte_of_eventually_host
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63) (hno : noLitAddrProg h.prog = true)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} (hP : ∀ st, P st → st.pc = ra)
    {st₀ : MachineState} (hev : Eventually (step1 (@Host.exe h)) P st₀) :
    Eventually (byteStep1 img baseAddr) P st₀ := by
  induction hev with
  | done s hp => exact .done s hp
  | step s Q hs hcont ih =>
    have heq := arm64_stepB_eq_host_step_of_eventually halign hload hsz hno hra hP
      (.step s Q hs hcont)
    have hs' : byteStep1 img baseAddr s Q := by unfold byteStep1; rw [← heq]; exact hs
    exact .step s Q hs' (fun st₁ hq => ih st₁ hq)

private theorem arm64_hostSteps_of_byteSteps
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63) (hno : noLitAddrProg h.prog = true)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} (hP : ∀ st, P st → st.pc = ra)
    {st₀ st' : MachineState} (hbsteps : ByteSteps img baseAddr st₀ st')
    (hev : Eventually (step1 (@Host.exe h)) P st₀) :
    Arm64Steps h st₀ st' := by
  induction hbsteps with
  | refl s => exact .refl s
  | @step s st₁ st₂ hb hrest ih =>
    have heq := arm64_stepB_eq_host_step_of_eventually halign hload hsz hno hra hP hev
    have hrel : arm64StepRel (@Host.exe h) s st₁ := by
      unfold arm64StepRel; rw [heq]; exact hb
    have hev₁ : Eventually (step1 (@Host.exe h)) P st₁ := by
      cases hev with
      | done _ hp =>
        have hstut := (byte_stepRel_stutter_of_ra_outside hra _ _ (hP _ hp)).mp hb
        subst hstut; exact .done _ hp
      | step _ Q hs hcont => exact hcont st₁ (arm64StepRel_sound hs hrel)
    exact .step hrel (ih hev₁)

private theorem arm64_byteSteps_of_hostSteps
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63) (hno : noLitAddrProg h.prog = true)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} (hP : ∀ st, P st → st.pc = ra)
    {st₀ st' : MachineState} (hsteps : Arm64Steps h st₀ st')
    (hev : Eventually (step1 (@Host.exe h)) P st₀) :
    ByteSteps img baseAddr st₀ st' := by
  induction hsteps with
  | refl s => exact .refl s
  | @step s st₁ st₂ hrel hrest ih =>
    have heq := arm64_stepB_eq_host_step_of_eventually halign hload hsz hno hra hP hev
    have hb : byteStepRel img baseAddr s st₁ := by
      unfold byteStepRel; rw [← heq]; exact hrel
    have hev₁ : Eventually (step1 (@Host.exe h)) P st₁ := by
      cases hev with
      | done _ hp =>
        have hstut := (arm64_stepRel_stutter_of_ra_outside hload hra _ _ (hP _ hp)).mp hrel
        subst hstut; exact .done _ hp
      | step _ Q hs hcont => exact hcont st₁ (arm64StepRel_sound hs hrel)
    exact .step hb (ih hev₁)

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
    img.Spec byteSem dom fn abi post := by
  refine CodeImage.Spec.mono_sem
    (sem₁ := arm64V2HostNativeSem ArmXmlKrakenDecodeRel hostOf maxNativeStack)
    (sem₂ := byteSem) rfl ?_ hspec
  intro Q ⟨bound, hle, hM, hconfEx, hwp⟩
  refine ⟨hsz, bound, hle, hM, hconfEx,
    fun baseAddr halign hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
  obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
  have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R hconf
  exact arm64_eventually_byte_of_eventually_host halign hload hsz (hnoAddr baseAddr hfit)
    hconf.ra_outside (fun st hpost => hpost.1) hev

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
      fn abi ins obs := by
  rcases hret with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hsz, hent, hoff, hconfMax, hbsteps, hpc, hrc, houts⟩
  have halign := baseAlign_of_byteSteps hfit hoff hconfMax.ra_outside hbsteps hpc
  rcases hspec.2.2 with ⟨bound, hle, hM, _, hwp⟩
  obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
  obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
  have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf
  have hsteps := arm64_hostSteps_of_byteSteps halign hload hsz (hnoAddr baseAddr hfit)
    hconfMax.ra_outside (fun st hpost => hpost.1) hbsteps hev
  exact ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrc, houts⟩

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
    img.Returns byteSem fn abi ins obs := by
  rcases hret with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    halign, hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrc, houts⟩
  rcases hspec.2.2 with ⟨bound, hle, hM, _, hwp⟩
  obtain ⟨_, hcall⟩ := hwp baseAddr hfit
  obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
  have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf
  have hbsteps := arm64_byteSteps_of_hostSteps halign hload hsz (hnoAddr baseAddr hfit)
    hconfMax.ra_outside (fun st hpost => hpost.1) hsteps hev
  exact ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hsz, hent, hoff, hconfMax, hbsteps, hpc, hrc, houts⟩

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
  simp [noLitAddrDir, u64ToLEBytes_size v]

end LeanQbe.T.Arm64.Native
