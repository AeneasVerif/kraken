/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Arm64.Native.ByteSem
public import LeanQbe.T.Arm64.AsmV2.CodeImageBridge
import LeanQbe.T.Logic.MemLemmas

/-!
# AArch64 NX `.rodata` Byte-Fetching Semantics (`stepBRo` & `byteSemRo : RoNativeSem`)

Host-free, pure AArch64 native execution semantics for contiguous 4 KiB page-aligned NX
`[code | pool | pad | .rodata]` images (`RoCodeImage`, `0` diff on `LeanQbe/Claims/*`, `<= std3`):

1. `stepBRo`: checks 4 KiB page alignment (`baseAddr % 4096 = 0`) and mandatory 4-byte PC
   alignment (`EC = 0x22`), fetches 32-bit words inside `[baseAddr, baseAddr + img.codeSize)`,
   decodes via the `148` official Arm `ISA_A64_xml` rows (`decodeWord` + `decodeToKraken`),
   enforces ABI cleanliness (`opClean`), and **fails closed** (`.unimplemented` NX fault) on any
   fetch inside `[baseAddr + img.codeSize, baseAddr + img.text.size)`.
2. `stepBRo_nx_fault`: formal non-executability theorem proving `¬ byteStep1Ro` on any PC in
   `[baseAddr + img.codeSize, baseAddr + img.text.size)`.
3. `Arm64ConformingCallRo` & `byteSemRo : RoNativeSem`: page-aligned (`baseAddr % 4096 = 0`)
   AAPCS64 calling convention with immutable `Eq (img.roMemAt baseAddr)` separated in `s.dmem`.
4. `assembleArm64RoCodeImage`, `arm64RoHostOfBuild`, `arm64RoHostOfBuild_loaded`, and
   `spec_byteSemRo_of_fnSpecRo`: closed host-free lift from `armTarget.FnSpecRo` +
   `assembleArm64Ro` (`ADRP + ADD :lo12:`) to `img.Spec byteSemRo`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Std Std.ExtHashMap
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. NX Byte-Fetching Single-Step Transition `stepBRo` & Trace Relations -/

/-- Single-step AArch64 NX byte-fetching machine semantics (`stepBRo`).
- `pc ∈ [baseAddr, baseAddr + img.codeSize)`: enforces `baseAddr % 4096 = 0` (page-aligned base for
  `ADRP + ADD :lo12:` and `.rodata` alignment), `pc % 4 = 0`, `pc + 4 ≤ baseAddr + img.codeSize`,
  fetches via `readU32LE`, decodes via official Arm XML `decodeWord` + `decodeToKraken`, checks
  `opClean`, and executes `ins.interp`.
- `pc ∈ [baseAddr + img.codeSize, baseAddr + img.text.size)`: **NX fault** (`.unimplemented`).
- Outside `[baseAddr, baseAddr + img.text.size)`: stutters (`ret st`). -/
@[expose] public def stepBRo (img : RoCodeImage) (baseAddr : Int64) (st : MachineState)
    (ret : MachineState → Effects) : Effects :=
  let pcNat := st.pc.toUInt64.toNat
  let baseNat := baseAddr.toUInt64.toNat
  if _ : baseNat ≤ pcNat ∧ pcNat < baseNat + img.codeSize then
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
  else if _ : baseNat + img.codeSize ≤ pcNat ∧ pcNat < baseNat + img.text.size then
    .unimplemented s!"stepBRo: NX fetch violation in .rodata/pool at offset {pcNat - baseNat}"
  else
    ret st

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
    ¬ byteStep1Ro img baseAddr st Q := by
  unfold byteStep1Ro stepBRo
  have hnot : ¬ (baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.codeSize) := by omega
  have hnx : baseAddr.toUInt64.toNat + img.codeSize ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := ⟨hge, hlt⟩
  simp [hnot, hnx, Kraken.Effects.All]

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

private theorem stepBRo_done_of_ra_outside {img : RoCodeImage} {baseAddr ra : Int64}
    (hcle : img.codeSize ≤ img.text.size)
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : MachineState} (hpc : st.pc = ra) :
    stepBRo img baseAddr st .done = .done st := by
  have hnot1 : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.codeSize) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  have hnot2 : ¬(baseAddr.toUInt64.toNat + img.codeSize ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  simp [stepBRo, hnot1, hnot2]

public theorem byteRo_stepRel_stutter_of_ra_outside {img : RoCodeImage} {baseAddr ra : Int64}
    (hcle : img.codeSize ≤ img.text.size)
    (hra : RaOutsideImage baseAddr img.text.size ra) :
    ∀ st st', st.pc = ra → (byteStepRelRo img baseAddr st st' ↔ st' = st) := by
  intro st st' hpc
  unfold byteStepRelRo
  rw [stepBRo_done_of_ra_outside hcle hra hpc]
  rfl

public theorem byteRo_eventually_sound_at_ra {img : RoCodeImage} {baseAddr ra : Int64}
    (hcle : img.codeSize ≤ img.text.size)
    (hra : RaOutsideImage baseAddr img.text.size ra) {P : MachineState → Prop}
    {st₀ st' : MachineState}
    (hev : Eventually (byteStep1Ro img baseAddr) (fun st => st.pc = ra ∧ P st) st₀)
    (hsteps : ByteStepsRo img baseAddr st₀ st') (hpc : st'.pc = ra) : P st' :=
  eventually_sound_at_ra (e := ()) (step1 := fun _ => byteStep1Ro img baseAddr)
    (stepRel := fun _ => byteStepRelRo img baseAddr) (pc := Kraken.MachineState.pc)
    byteStepRelRo_sound (byteRo_stepRel_stutter_of_ra_outside hcle hra) hev hsteps hpc

/-! ## 2. Page-Aligned SLRO Conforming Call & Closed `byteSemRo : RoNativeSem` -/

/-- Page-aligned (`baseAddr % 4096 = 0`) AAPCS64 AArch64 conforming call with immutable `.rodata`
bytes `Eq (img.roMemAt baseAddr)` separated in `s.dmem` alongside the caller frame `R`. -/
@[expose] public def Arm64ConformingCallRo (img : RoCodeImage) (baseAddr : Int64)
    (abi : NativeAbi) (ins : NativeInputs)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop) : Prop :=
  baseAddr.toUInt64.toNat % 4096 = 0 ∧
  Arm64ConformingCall img.toCodeImage baseAddr abi ins inBufs scrBufs s ra bound
    (Eq (img.roMemAt baseAddr) ⋆ R)

/-- Shrink reserved stack region from `maxStack` down to `bound ≤ maxStack` while preserving
`Eq (img.roMemAt baseAddr)` in the frame. -/
public theorem Arm64ConformingCallRo.shrink_bound {img : RoCodeImage} {baseAddr : Int64}
    {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : MachineData} {ra : Int64}
    {maxStack bound : Nat} {R : Mem 64 → Prop}
    (hconf : Arm64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hble : bound ≤ maxStack) (hM : maxStack < 2 ^ 64) :
    ∃ R', Arm64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra bound R' := by
  rcases hconf with ⟨halign, hbase⟩
  let P_arena := arenaMem inBufs ⋆ arenaMem scrBufs
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hbase.mem_sep
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  obtain ⟨P_lo, hsplit⟩ := arm64Machine.shrink_entryFrame s ra bound maxStack hble hM ms hms
  obtain ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩ := sep_iff.mp hsplit
  have h1 : (P_arena ⋆ (P_lo ⋆ arm64Machine.abi.entryFrame s ra bound)) mf :=
    sep_iff.mpr ⟨ma, ms, hu2, hd2, hma, sep_iff.mpr ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩⟩
  have h2 : ((P_arena ⋆ (P_lo ⋆ arm64Machine.abi.entryFrame s ra bound)) ⋆
      (Eq (img.roMemAt baseAddr) ⋆ R)) s.dmem :=
    sep_iff.mpr ⟨mf, mR, hu1, hd1, h1, hmR⟩
  have h3 : (P_arena ⋆ arm64Machine.abi.entryFrame s ra bound ⋆
      (Eq (img.roMemAt baseAddr) ⋆ (P_lo ⋆ R))) s.dmem :=
    sep_cast h2 (by ac_rfl)
  exact ⟨P_lo ⋆ R, halign, { hbase with mem_sep := h3 }⟩

/-- Existence of a valid page-aligned NX conforming call site for every `domOk`-valid input. -/
@[expose] public def Arm64HostConfExRo (img : RoCodeImage) (entry : String)
    (abi : NativeAbi) (domOk : NativeDom) (maxStack : Nat) : Prop :=
  ∀ ins, domOk ins = true →
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.codeSize ∧
      Arm64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra maxStack R

/-- **Host-free AArch64 NX `.rodata` byte-fetching native semantics.** -/
@[expose] public def byteSemRo : RoNativeSem where
  arch := .aarch64
  mayReturn := fun img entry abi ins obs =>
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
      img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63 ∧
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.codeSize ∧
      Arm64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
      ByteStepsRo img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = obs.rc ∧
      ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs
  wp := fun img entry abi domOk Q =>
    img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63 ∧
    ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
      Arm64HostConfExRo img entry abi domOk maxNativeStack ∧
      (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
        ∀ off, img.entry? entry = some off → off < img.codeSize →
          ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
            Arm64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra bound R →
            Eventually (byteStep1Ro img baseAddr)
              (Arm64ReturnPost s ra bound (Eq (img.roMemAt baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
              ⟨s, baseAddr + Int64.ofNat off⟩)
  wp_mono := by
    intro img entry abi domOk P Q himpl ⟨hcr, hrt, hsz, bound, hle, hM, hconfEx, hcall⟩
    refine ⟨hcr, hrt, hsz, bound, hle, hM, hconfEx,
      fun baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
    exact eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hp⟩, hmem⟩ =>
        ⟨hpc, hcal, hsp, ⟨outs, houts, himpl ins _ hdom hp⟩, hmem⟩)
      (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf)
  wp_sound := by
    intro img entry abi domOk Q ins obs ⟨hcr, hrt, _, bound, hle, hM, _, hcall⟩ hdom hmay
    rcases hmay with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      _, _, _, hfit, hent, hoff, hconfMax, hsteps, hpc, hrc, houtsObs⟩
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    have hev : Eventually (byteStep1Ro img baseAddr)
        (fun st => st.pc = ra ∧
          ∃ outs : NativeOutputs,
            ArenaReadsOuts st.data.dmem scrBufs abi.outs outs ∧
            Q ins ⟨(st.data.regs.getXReg .X0).toBitVec, outs⟩)
        ⟨s, baseAddr + Int64.ofNat off⟩ :=
      eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
        (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨outs', houts', hq⟩ :=
      byteRo_eventually_sound_at_ra (Nat.le_trans hcr hrt) hconfMax.2.ra_outside hev hsteps hpc
    have houtsEq : outs' = obs.outs := houts'.unique houtsObs
    rcases obs with ⟨rc, outs⟩
    dsimp only at hrc houtsEq
    rw [hrc, houtsEq] at hq
    exact hq
  wp_total := by
    intro img entry abi domOk Q ins ⟨hcr, hrt, hsz, bound, hle, hM, hconfEx, hcall⟩ hdom
    obtain ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hent, hoff, hconfMax⟩ :=
      hconfEx ins hdom
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    obtain ⟨st', hsteps, hpost⟩ := byteRo_eventually_exists_steps
      (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨hpc, _, _, ⟨outs, houts, _⟩, _⟩ := hpost
    exact ⟨⟨(st'.data.regs.getXReg .X0).toBitVec, outs⟩,
      baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hcr, hrt, hsz, hfit, hent, hoff, hconfMax, hsteps, hpc, rfl, houts⟩

public theorem byteSemRo_arch : byteSemRo.arch = .aarch64 := rfl

/-! ## 3. Conforming Call-Site Construction for Any `nativeArenaDom` -/

private theorem mem_at_disj_low_high_arm {bs1 bs2 : List UInt8} {a1 a2 : BitVec 64}
    (h1 : a1.toNat + bs1.length < 2 ^ 63)
    (h2lo : 2 ^ 63 ≤ a2.toNat) (h2hi : a2.toNat + bs2.length < 2 ^ 64) :
    (bs1.At a1).inter (bs2.At a2) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro p hp
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hp
  have h1' := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.1
  have h2' := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.2
  rw [get?_At bs1 a1 p (by omega)] at h1'
  rw [get?_At bs2 a2 p (by omega)] at h2'
  have hlt1 : (p - a1).toNat < bs1.length :=
    match Nat.lt_or_ge (p - a1).toNat bs1.length with
    | Or.inl h => h
    | Or.inr h => by rw [List.getElem?_eq_none h] at h1'; cases h1'
  have hlt2 : (p - a2).toNat < bs2.length :=
    match Nat.lt_or_ge (p - a2).toNat bs2.length with
    | Or.inl h => h
    | Or.inr h => by rw [List.getElem?_eq_none h] at h2'; cases h2'
  simp only [BitVec.toNat_sub] at hlt1 hlt2
  have := p.isLt; have := a1.isLt; have := a2.isLt
  omega

/-- Construct an explicit 4 KiB page-aligned (`baseAddr = 2^63`) AAPCS64 AArch64 NX conforming
call site for any `nativeArenaDom`-valid input on an image with `< 2^63` bytes. -/
public theorem arm64_conformingCallRo_of_dom {img : RoCodeImage} {entry : String} {abi : NativeAbi}
    {maxBytes : Nat}
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hmax : maxBytes ≤ maxNativeArenaBytes) :
    Arm64HostConfExRo img entry abi (nativeArenaDom abi maxBytes) maxNativeStack := by
  intro ins hdom
  obtain ⟨off, hoffEq, hoffLt⟩ := hent
  have habiWf : abi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxBytes := by
    have hx := NativeAbi.extra_of_guardDom hdom; simpa using hx
  let inList : List (List UInt8) := ins.toList
  let scrList : List (List UInt8) := abi.scratch.toList.map fun n => List.replicate n 0
  let inBufs := layoutBufs arm64Machine.arenaBase inList
  let scrPtr0 : BitVec 64 := arm64Machine.arenaBase + BitVec.ofNat 64 inList.flatten.length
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
  have hbaseAlign : baseAddr.toUInt64.toNat % 4096 = 0 := by rw [hbaseNat]
  have hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 := by omega
  let s0 := armInitStateAt 0x20000#64 (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack
    payload (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ())
  let roMem := img.roMemAt baseAddr
  let s : MachineData := { s0 with dmem := s0.dmem.union roMem }
  have hroLen : img.rodataList.length = img.text.size - img.rodataOff := by
    simp only [RoCodeImage.rodataList, RoCodeImage.rodataBytes, Array.length_toList]
    change (img.text.extract img.rodataOff img.text.size).size = img.text.size - img.rodataOff
    rw [ByteArray.size_extract]; omega
  have hroAddrNat : (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff).toNat =
      2 ^ 63 + img.rodataOff := by
    have hb : baseAddr.toBitVec.toNat = 2 ^ 63 := hbaseNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    omega
  have hdisj : s0.dmem.inter roMem = ∅ := by
    change ((stackZeros maxNativeStack ++ payload).At
        (0x20000#64 - BitVec.ofNat 64 maxNativeStack)).inter
      (img.rodataList.At (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff)) = ∅
    refine mem_at_disj_low_high_arm ?_ (by omega) (by omega)
    have hlen1 : (stackZeros maxNativeStack ++ payload).length =
        maxNativeStack + payload.length := by
      simp only [List.length_append, stackZeros_length]
    rw [hlen1]
    have hspSub : (0x20000#64 - BitVec.ofNat 64 maxNativeStack).toNat =
        0x20000 - maxNativeStack := by
      unfold maxNativeStack; decide
    rw [hspSub]
    unfold maxNativeArenaBytes at hpayLen
    unfold maxNativeStack
    omega
  have hspBv : s.regs.SP.toBitVec = 0x20000#64 :=
    armInitStateAt_get_sp 0x20000#64 (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack
      payload (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ())
  have hspU64 : s.regs.SP = 0x20000 := UInt64.toBitVec_inj.mp hspBv
  have hraReg : s.regs.X30 = (0x1234 : Int64).toUInt64 := UInt64.toBitVec_inj.mp
    (armInitStateAt_raReg 0x20000#64 (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack
      payload (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ()))
  have hsplit := arm64_initMemAt_split_bound 0x20000#64 payload maxNativeStack (Nat.le_refl _)
    hpayLen (by unfold maxNativeStack; decide) (by unfold maxNativeArenaBytes; decide)
  have hargsIn := armInitStateAt_argsIn 0x20000#64 (as := [i64, i64, i64, i64, i64, i64])
    maxNativeStack payload (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ())
    (by decide)
  rcases hargsIn with ⟨locs, hlocs, htrel⟩
  have hassign : armTarget.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr (.reg .X0), .gpr (.reg .X1), .gpr (.reg .X2),
            .gpr (.reg .X3), .gpr (.reg .X4), .gpr (.reg .X5), ()) := rfl
  rw [hassign] at hlocs
  have hlocsEq := Option.some.inj hlocs.symm; subst hlocsEq
  rcases htrel with _ | ⟨hx0, _ | ⟨hx1, _ | ⟨hx2, _ | ⟨hx3, _ | ⟨hx4, _ | ⟨hx5, _⟩⟩⟩⟩⟩⟩
  have hpayMem : (arenaMem inBufs ⋆ arenaMem scrBufs) (payload.At arm64Machine.arenaBase) := by
    have h1 := layoutBufs_arenaMem arm64Machine.arenaBase (inList ++ scrList)
      (by change payload.length ≤ 2 ^ 64; unfold maxNativeArenaBytes at hpayLen; omega)
    rwa [layoutBufs_append, arenaMem_append] at h1
  let R0 : Mem 64 → Prop :=
    Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
      (0x20000#64 - BitVec.ofNat 64 maxNativeStack))
  have hs0Mem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      arm64Machine.abi.entryFrame s (0x1234 : Int64) maxNativeStack ⋆ R0) s0.dmem := by
    have h1 : (Eq (payload.At arm64Machine.arenaBase) ⋆
        region (s.regs.SP.toBitVec - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆ R0)
        s0.dmem := by
      rw [hspBv]; exact hsplit
    exact sep_mono (fun _ hL => sep_mono (fun _ heq => heq ▸ hpayMem) hL) h1
  have hsMem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      arm64Machine.abi.entryFrame s (0x1234 : Int64) maxNativeStack ⋆
      (Eq (img.roMemAt baseAddr) ⋆ R0)) s.dmem := by
    have hcomb : (((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
        arm64Machine.abi.entryFrame s (0x1234 : Int64) maxNativeStack ⋆ R0) ⋆
        Eq roMem) s.dmem :=
      sep_iff.mpr ⟨s0.dmem, roMem, rfl, hdisj, hs0Mem, rfl⟩
    exact sep_cast hcomb (by ac_rfl)
  have hscrPtr0 : scrPtr0.toNat = arm64Machine.arenaBase.toNat + inList.flatten.length := by
    change (arm64Machine.arenaBase + BitVec.ofNat 64 inList.flatten.length).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hfitA := arm64Machine.arenaBase_fit.2
    unfold maxNativeArenaBytes at hmax hfitA; omega
  refine ⟨baseAddr, off, inBufs, scrBufs, s, 0x1234, R0, hfit, hoffEq, hoffLt, hbaseAlign, {
    matches_inputs := ⟨by simp [inBufs, inList, layoutBufs_length], fun i hi => by
      have h := layoutBufs_getElem_snd arm64Machine.arenaBase inList i (by simpa [inList] using hi)
      simpa [inBufs, inList] using h⟩
    matches_scratch := ⟨by simp [scrBufs, scrList, layoutBufs_length], fun j hj => by
      have h := layoutBufs_getElem_snd scrPtr0 scrList j (by simpa [scrList] using hj)
      simpa [scrBufs, scrList] using h⟩
    no_wrap_in := layoutBufs_noWrap arm64Machine.arenaBase inList (by
      have hfitA := arm64Machine.arenaBase_fit.2
      unfold maxNativeArenaBytes at hmax hfitA; omega)
    no_wrap_scr := layoutBufs_noWrap scrPtr0 scrList (by
      rw [hscrPtr0]
      have hfitA := arm64Machine.arenaBase_fit.2
      unfold maxNativeArenaBytes at hmax hfitA; omega)
    abi_wf := habiWf
    ra_outside := Or.inl (by rw [hbaseNat]; decide)
    args_in := fun i hi h6 => by
      match i, h6 with
      | 0, _ => exact hx0.2.trans (dite_eq_left hi)
      | 1, _ => exact hx1.2.trans (dite_eq_left hi)
      | 2, _ => exact hx2.2.trans (dite_eq_left hi)
      | 3, _ => exact hx3.2.trans (dite_eq_left hi)
      | 4, _ => exact hx4.2.trans (dite_eq_left hi)
      | 5, _ => exact hx5.2.trans (dite_eq_left hi)
    stack_pre := ⟨hraReg, by rw [hspU64]; decide⟩
    mem_sep := hsMem }⟩

/-! ## 4. Contiguous `[code | pool | pad | .rodata]` Builder & Host-to-`byteSemRo` Bridge -/

/-- Decidable monotonicity/bounds check on `.rodata` entry offsets `[cur, total)`. -/
@[expose] public def roEntriesOrdered (cur total : Nat) :
    List (String × Nat × Nat × Nat) → Bool
  | [] => decide (cur ≤ total)
  | (_, absOff, sz, _) :: rest =>
    decide (cur ≤ absOff ∧ absOff + sz ≤ total) && roEntriesOrdered (absOff + sz) total rest

/-- Build trailing `.byteArray` / `.label` directives slicing `bytes` from `cur` to `bytes.size`
with `.label nm` placed at each entry's exact offset `absOff`. -/
@[expose] public def arm64RoTailDirsAux (bytes : ByteArray) (cur : Nat) :
    List (String × Nat × Nat × Nat) → _root_.Program
  | [] =>
    if cur < bytes.size then [.byteArray (bytes.extract cur bytes.size)] else []
  | (nm, absOff, sz, _) :: rest =>
    let preDir : _root_.Program :=
      if cur < absOff then [.byteArray (bytes.extract cur absOff)] else []
    let dataDir : _root_.Program :=
      if 0 < sz then [.byteArray (bytes.extract absOff (absOff + sz))] else []
    preDir ++ (.label nm :: dataDir) ++ arm64RoTailDirsAux bytes (absOff + sz) rest

/-- Trailing data/label directives matching `ablob.bytes[ablob.codeEnd..ablob.bytes.size]`. -/
@[expose] public def arm64RoTailDirs (ablob : Arm64RoBlob) : _root_.Program :=
  arm64RoTailDirsAux ablob.bytes ablob.codeEnd ablob.roEntries

/-- Every directive in a data-only tail (`arm64RoTailDirs`) is `.label` or `.byteArray`. -/
@[expose] public def isDataOnlyArmProg (ds : _root_.Program) : Bool :=
  ds.all fun
    | .label _ => true
    | .byteArray _ => true
    | _ => false

/-- Check whether a directive is `.label nm`. -/
@[expose] public def isLabelNamed (nm : String) : _root_.Directive → Bool
  | .label l => l == nm
  | _ => false

/-- Assemble AArch64 `code` + `.rodata` definitions `ds` into a validated, relocation-free NX
`RoCodeImage` via `Arm64/AsmV2.assembleArm64Ro` (`ADRP + ADD :lo12:`). -/
@[expose] public def assembleArm64RoCodeImage (globals : List String)
    (code : _root_.Program) (ds : List RodataDef) : Except String (RoCodeImage × Arm64RoBlob) := do
  let ablob ← assembleArm64Ro code ds {}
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
  let roImg : RoCodeImage := {
    arch := .aarch64
    text := ablob.bytes
    codeSize := ablob.codeEnd
    rodataOff := ablob.roStart
    entries
    roEntries := ablob.roEntries
  }
  if roImg.nxValid globals then .ok (roImg, ablob)
  else .error "assembleArm64RoCodeImage: NX validity check failed"

/-- Host-loading witness for a contiguous 4 KiB page-aligned NX AArch64 `RoCodeImage` grounded in
the `148` official Arm `ISA_A64_xml` `<regdiagram>` rows (`ArmXmlKrakenDecodeRel`). -/
public structure Arm64V2RoCodeLoaded (img : RoCodeImage) (baseAddr : Int64) (h : _root_.Host) :
    Prop where
  arch_eq : img.arch = .aarch64
  fits_addr : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64
  layout_start : h.layout.start = baseAddr
  labels_unique : @_root_.Host.LabelsUnique h
  refines_prog : ∃ (labelsNat : String → Option Nat) (poolAddr : UInt64 → Option Nat),
    Arm64PoolSound img.text poolAddr ∧
    (∀ sym tgt, labelsNat sym = some tgt → tgt ≤ img.text.size) ∧
    CodeBlobRefinesProg (ArmXmlKrakenDecodeRel baseAddr labelsNat poolAddr) 4 arm64EvalWord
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
  have hmem : (entry, off) ∈ img.entries := by
    unfold RoCodeImage.entry? at hent
    cases hf : img.entries.find? (·.1 == entry) with
    | none => rw [hf] at hent; cases hent
    | some p =>
      rw [hf] at hent; simp only [Option.map_some, Option.some.injEq] at hent
      have h1 := List.mem_of_find?_eq_some hf
      have h2 : p.1 = entry := by simpa using List.find?_some hf
      rcases p with ⟨a, b⟩; dsimp only at h2 hent; subst h2; subst hent; exact h1
  obtain ⟨k, hk, _, hlbl⟩ := hload.entry_addr (entry, off) hmem
  exact ⟨hlbl, k, hk⟩

private theorem directivesInterp_append_inert_armRo (h : _root_.Host) :
    ∀ (l₁ l₂ : List (Kraken.Sized _root_.Directive)) (data : MachineData) (pc : Int64)
      (ret : Int64 → MachineData → Effects),
      (∀ c ∈ l₁, c ∈ Kraken.Executable.program (@Host.exe h) ∧ c.size = 0) →
      (@_root_.Directives.interp (Kraken.Executable.labels (@Host.exe h)) (l₁ ++ l₂) data pc ret) =
        (@_root_.Directives.interp (Kraken.Executable.labels (@Host.exe h)) l₂ data pc ret) :=
  LeanQbe.T.Native.directivesInterp_append_inert_of_size_zero h.prog h.layout (@Host.exe h)
    (@Host.exe_getElem? h)
    (@_root_.Directives.interp (Kraken.Executable.labels (@Host.exe h)))
    (fun k d _ds data pc ret hpk hsz =>
      @inert_of_size_zero h.prog h.layout (Kraken.Executable.labels (@Host.exe h)) k d hpk hsz data
        ⟨pc, pc + Int64.ofNat (h.layout.size k)⟩ _ ret)

private theorem directivesInterp_inert_armRo (h : _root_.Host)
    (ds : List (Kraken.Sized _root_.Directive)) (data : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects)
    (hall : ∀ c ∈ ds, c ∈ Kraken.Executable.program (@Host.exe h) ∧ c.size = 0) :
    (@_root_.Directives.interp (Kraken.Executable.labels (@Host.exe h)) ds data pc ret) =
      ret pc data :=
  LeanQbe.T.Native.directivesInterp_inert_of_size_zero h.prog h.layout (@Host.exe h)
    (@Host.exe_getElem? h)
    (@_root_.Directives.interp (Kraken.Executable.labels (@Host.exe h)))
    (fun k d _ds data pc ret hpk hsz =>
      @inert_of_size_zero h.prog h.layout (Kraken.Executable.labels (@Host.exe h)) k d hpk hsz data
        ⟨pc, pc + Int64.ofNat (h.layout.size k)⟩ _ ret)
    (fun _ _ _ => rfl)
    ds data pc ret hall

private theorem sizeBefore_mono_armRo {Instr Const : Type}
    (exe : Kraken.Executable Instr Const) :
    ∀ {i j : Nat}, i ≤ j → exe.sizeBefore i ≤ exe.sizeBefore j := by
  intro i j hij
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact Nat.le_refl _
  | succ j ih =>
    by_cases hle : i ≤ j
    · refine Nat.le_trans (ih hle) ?_
      cases hpk : exe.program[j]? with
      | none =>
        have hge : exe.program.length ≤ j := List.getElem?_eq_none_iff.mp hpk
        have h1 : exe.program.take (j + 1) = exe.program.take j := by
          rw [List.take_of_length_le hge, List.take_of_length_le (by omega)]
        simp [Kraken.Executable.sizeBefore, h1]
      | some c =>
        rw [Kraken.Executable.sizeBefore_succ exe hpk]
        omega
    · have hi : i = j + 1 := by omega
      subst hi; exact Nat.le_refl _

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
      unfold Kraken.Layout.size
      rw [hpk]
      have hinstr4 : h.layout.instrSize k = 4 :=
        congrFun (congrArg Kraken.LayoutSpec.instrSize hlayout) k
      have hdir := List.all_eq_true.mp hno code[k] (List.getElem_mem hlt)
      cases hd : code[k] with
      | instr _ => simp only [hinstr4]
      | label _ => rfl
      | byteArray bs =>
        simp only [hd, noLitAddrDirRo, beq_iff_eq] at hdir
        exact hdir
      | word n _ =>
        simp only [hd, noLitAddrDirRo, beq_iff_eq] at hdir
        exact hdir
    dsimp only
    omega

private theorem host_addrOf_eq_base_add_armRo
    {img : RoCodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2RoCodeLoaded img baseAddr h) (k : Nat) :
    @Host.addrOf h k = baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) := by
  change Kraken.Executable.startAddr (@Host.exe h) +
    Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) = _
  have hs : Kraken.Executable.startAddr (@Host.exe h) = baseAddr := hload.layout_start
  rw [hs]

/-- Single-step equivalence between a pinned `Arm64V2RoCodeLoaded` host (`h.prog = code ++ tail`)
and 4 KiB page-aligned NX `stepBRo` on every positive-size directive along a safe trace. -/
private theorem stepBRo_eq_host_step_of_pos_dir
    {img : RoCodeImage} {baseAddr : Int64} {h : _root_.Host}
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
    {st : MachineState} {Q : MachineState → Prop}
    (hstep : step1 (@Host.exe h) st Q)
    {k : Nat} {c : Kraken.Sized _root_.Directive}
    (hcProg : (Kraken.Executable.program (@Host.exe h))[k]? = some c)
    (hcPos : 0 < c.size)
    (hpc : st.pc = @Host.addrOf h k) :
    _root_.Executable.step (@Host.exe h) st .done = stepBRo img baseAddr st .done := by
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
          @_root_.Directives.interp (Kraken.Executable.labels exe)
            [{ directive := d, size := h.layout.size k }] st.data st.pc
            (fun pc' s' => .done ⟨s', pc'⟩) := by
      unfold _root_.Executable.step
      rw [hpc, hds]
      exact directivesInterp_append_inert_armRo h pre
        [{ directive := d, size := h.layout.size k }]
        st.data (@Host.addrOf h k) _ hpreMem
    rw [hstepEq]
    rcases hload.refines_prog with ⟨labelsNat, poolAddr, hpool, hlb, href⟩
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
      have hunimpl : (@_root_.Directives.interp (Kraken.Executable.labels exe)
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
      have hunimpl : (@_root_.Directives.interp (Kraken.Executable.labels exe)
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
      have hkCode : k < code.length := by
        rcases Nat.lt_or_ge k code.length with hlt | hge'
        · exact hlt
        · have hpk' : (code ++ tail)[k]? = some (.instr ins) := hprog ▸ hpk
          rw [List.getElem?_append_right hge'] at hpk'
          have hmem : (.instr ins : _root_.Directive) ∈ tail := List.mem_of_getElem? hpk'
          have hdo := List.all_eq_true.mp hdata (.instr ins) hmem
          simp at hdo
      have hpkCode : code[k]? = some (.instr ins) := by
        have hpk' : (code ++ tail)[k]? = some (.instr ins) := hprog ▸ hpk
        rwa [List.getElem?_append_left hkCode] at hpk'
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
      have hleCode : Kraken.Executable.sizeBefore exe (k + 1) ≤ img.codeSize := by
        rw [← hcodeEnd]
        exact sizeBefore_mono_armRo exe (Nat.succ_le_of_lt hkCode)
      let off := Kraken.Executable.sizeBefore exe k
      have hoff4Code : off + 4 ≤ img.codeSize := by omega
      have hoff4 : off + 4 ≤ img.text.size := Nat.le_trans hoff4Code hcle
      have hpcBase : st.pc = baseAddr + Int64.ofNat off :=
        hpc.trans (host_addrOf_eq_base_add_armRo hload k)
      have hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 := hload.fits_addr
      have hpcNat : st.pc.toUInt64.toNat = baseAddr.toUInt64.toNat + off := by
        rw [hpcBase]
        have h1 : (baseAddr + Int64.ofNat off).toBitVec.toNat =
            (baseAddr.toBitVec.toNat + (Int64.ofNat off).toBitVec.toNat) % 2 ^ 64 := by
          simp [Int64.toBitVec_add, BitVec.toNat_add]
        have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
        change (baseAddr + Int64.ofNat off).toBitVec.toNat = baseAddr.toBitVec.toNat + off
        rw [h1, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
        omega
      have hoffMod : off % 4 = 0 :=
        sizeBefore_code_mod4 hprog (by rw [hlayout]; rfl) hno k (Nat.le_of_lt hkCode)
      have hinRange : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
          st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.codeSize := by omega
      have halignCond : baseAddr.toUInt64.toNat % 4096 = 0 ∧
          st.pc.toUInt64.toNat % 4 = 0 ∧
          st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.codeSize := by omega
      have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by omega
      have hnoIns : noLitAddrInstrRo ins = true := noLitAddrInstrRo_of_getElem? hno hpkCode
      have hopClean : opClean ins.operation = true :=
        opClean_of_noLitAddrProgRo_getElem? hno hpkCode
      have htail := hrefK.2.2 (img.text.extract (off + 4) img.text.size).data.toList
      have haddrEq : (h.layout.toSpec.apply h.prog).addrOf k =
          baseAddr + Int64.ofNat off := host_addrOf_eq_base_add_armRo hload k
      rw [← hszEq, hsz4, haddrEq] at htail
      dsimp only [CodeBlob.mkChecked] at htail
      change ArmXmlKrakenDecodeRel baseAddr labelsNat poolAddr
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
        rw [hpcBase]
        congr 1
        apply int64_eq_of_toBitVec_eq
        simp [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.add_assoc]
      rw [hpEq] at hinterp
      have hleft :
          (@_root_.Directives.interp (Kraken.Executable.labels exe)
            [{ directive := .instr ins, size := h.layout.size k }]
            st.data st.pc (fun pc' s' => Kraken.Effects.done ⟨s', pc'⟩)) =
            (@_root_.Instr.interp (Kraken.Executable.labels exe) ins st.data
              ⟨st.pc, st.pc + Int64.ofNat 4⟩
              (fun data' => Kraken.Effects.done ⟨data', st.pc + Int64.ofNat 4⟩)
              (fun tgt data' => Kraken.Effects.done ⟨data', tgt⟩)) := by
        rw [hsz4]; simp only [_root_.Directives.interp, _root_.Directive.interp]
      have hright :
          stepBRo img baseAddr st .done =
            (@_root_.Instr.interp ⟨fun _ => none⟩ ins' st.data
              ⟨st.pc, st.pc + Int64.ofNat 4⟩
              (fun data' => Kraken.Effects.done ⟨data', st.pc + Int64.ofNat 4⟩)
              (fun tgt data' => Kraken.Effects.done ⟨data', tgt⟩)) := by
        unfold stepBRo
        dsimp only
        change decodeWord (readU32LE img.text off) = some dec at hdec
        change decodeToKraken img.text off dec = some ins' at hins'
        rw [dite_eq_left hinRange, dite_eq_left halignCond, hoffDiff, hdec]
        dsimp only
        rw [hins']
        simp only [hopClean', ↓reduceIte]
      exact hleft.trans (hinterp.trans hright.symm)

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
    Eventually (byteStep1Ro img baseAddr) P st₀ := by
  induction hev with
  | done st hp => exact .done st hp
  | step st Q hs hcont ih =>
    have heq : _root_.Executable.step (@Host.exe h) st .done = stepBRo img baseAddr st .done := by
      let ds := Kraken.Executable.directivesAtAddress (@Host.exe h) st.pc
      by_cases hex : ∃ c ∈ ds, 0 < c.size
      · obtain ⟨c, hcDs, hcPos⟩ := hex
        obtain ⟨x, hxTake, rfl⟩ := List.mem_map.mp hcDs
        obtain ⟨hxAddr, hxDrop⟩ := mem_takeWhile_pred _ hxTake
        have hxIn := mem_dropWhile_mem _ hxDrop
        obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hxIn
        have hget := Kraken.Executable.getElem?_withAddresses_eq (@Host.exe h) k
        rw [List.getElem?_eq_getElem hk, hxk] at hget
        cases hpk : (Kraken.Executable.program (@Host.exe h))[k]? with
        | none => rw [hpk] at hget; cases hget
        | some c' =>
          rw [hpk] at hget; simp only [Option.map_some, Option.some.injEq] at hget
          have hcsz : x.toSized = c' := congrArg (·.toSized) hget
          have hxAddrEq : x.addr = @Host.addrOf h k := congrArg (·.addr) hget
          have hpc : st.pc = @Host.addrOf h k := by
            have h1 : x.addr = st.pc := by simpa using hxAddr
            exact h1.symm.trans hxAddrEq
          rw [hcsz] at hcPos
          exact stepBRo_eq_host_step_of_pos_dir hprog hlayout hcodeEnd hcle hsz hbase4096 hload
            hno hdata hs hpk hcPos hpc
      · have hall0 : ∀ c ∈ ds, c ∈ Kraken.Executable.program (@Host.exe h) ∧ c.size = 0 := by
          intro c hc
          refine ⟨mem_program_of_mem_directivesAtAddress hc, ?_⟩
          match hcz : c.size with
          | 0 => rfl
          | _ + 1 => exact False.elim (hex ⟨c, hc, by omega⟩)
        have hdone : _root_.Executable.step (@Host.exe h) st .done = .done st := by
          unfold _root_.Executable.step
          exact directivesInterp_inert_armRo h ds st.data st.pc _ hall0
        have hpc : st.pc = ra :=
          eventually_host_pc_eq_of_step_done
            (stepDone := fun st => _root_.Executable.step (@Host.exe h) st .done)
            (doneEff := Kraken.Effects.done)
            (effAll := fun e P => Kraken.Effects.All P e)
            (pc := Kraken.MachineState.pc)
            (fun _ _ => rfl) (fun _ _ h => h) hP
            (.step st Q hs hcont) hdone
        rw [hdone, stepBRo_done_of_ra_outside hcle hra hpc]
    refine .step st Q ?_ ih
    change (stepBRo img baseAddr st .done).All Q
    rw [← heq]
    exact hs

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
    img.Spec byteSemRo domOk entry abi Q := by
  refine ⟨harch, hcr, hrt, hsz63, bound, hbound, by unfold maxNativeStack; decide, hconfEx, ?_⟩
  intro baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R ⟨halign, hconf⟩
  obtain ⟨hprog, hlayout, hcodeEnd, hload, spec, hfn, hcallSpec⟩ :=
    hspecFn baseAddr halign hfit
  have hmemSep := hconf.mem_sep
  obtain ⟨m, harena, hmemEq⟩ : ∃ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m ∧
      (s.dmem =⋆ Eq m ⋆ armTarget.Entry s.regs.SP.toBitVec ra bound ⋆
        (Eq (img.roMemAt baseAddr) ⋆ R)) := by
    obtain ⟨m1, m2, hu1, hd1, hm1, hm2⟩ := sep_iff.mp hmemSep
    obtain ⟨ma, me, hu2, hd2, hma, hme⟩ := sep_iff.mp hm1
    have hme' : armTarget.Entry s.regs.SP.toBitVec ra bound me :=
      arm64Machine.abi.entry_of_entryFrame hme
    exact ⟨ma, hma, sep_iff.mpr ⟨m1, m2, hu1, hd1, sep_iff.mpr ⟨ma, me, hu2, hd2, rfl, hme'⟩, hm2⟩⟩
  have hspEntry : armTarget.frameSpec.spEntry s.regs.SP.toBitVec := by
    have h1 := hconf.stack_pre.2
    show s.regs.SP.toBitVec.toNat % 16 = 0
    exact h1
  have hraReg : armTarget.frameSpec.raReg s ra := by
    have h1 := hconf.stack_pre.1
    show (s.regs.getXReg .X30).toBitVec = ra.toBitVec
    change s.regs.X30.toBitVec = ra.toBitVec
    rw [h1]; rfl
  have hdisjRoM : (img.roMemAt baseAddr).inter m = ∅ := by
    have hrot : ((Eq (img.roMemAt baseAddr) ⋆ Eq m) ⋆
        (armTarget.Entry s.regs.SP.toBitVec ra bound ⋆ R)) s.dmem :=
      sep_cast hmemEq (by ac_rfl)
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hrot
    obtain ⟨_, _, _, hdisj, rfl, rfl⟩ := sep_iff.mp hm1
    exact hdisj
  have hspSpec := hcallSpec ins hdom inBufs scrBufs hconf.matches_inputs hconf.matches_scratch m
    harena hdisjRoM
  have hargsIn := hconf.argsIn_nativeArgs hscr
  have hevHost := hfn (nativeArgs inBufs scrBufs abi.args.toList) m _ _ hspSpec s ra R
    hargsIn hraReg hspEntry hmemEq
  have hlbl := (hload.entry_label_eq hent).1
  have hevHost' : Eventually (step1 (@Host.exe (hostOf baseAddr)))
      (Arm64ReturnPost s ra bound (Eq (img.roMemAt baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
    rw [← hlbl]
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) hevHost
    rcases hst with ⟨hpc, rets, m', ⟨outs, houts, hq⟩, hretsIn, hrest, hmemOut⟩ |
      ⟨_, _, _, _, hfalse, _⟩
    · rcases hretsIn with ⟨locs, hlocs, htrel⟩
      have hassign : armTarget.toIsa.assignRets [i64] = some (.gpr (.reg .X0), ()) := rfl
      rw [hassign] at hlocs
      have hlocsEq := Option.some.inj hlocs.symm; subst hlocsEq
      cases htrel with
      | cons hx0 _ =>
        have hx0Eq : arm64Machine.abi.retGpr (arm64Machine.abi.T.mach.data st) = _ := hx0.2
        refine ⟨hpc, arm64Machine.abi.calleeSavedOk_of_restored hrest,
          arm64Machine.abi.spRestored_of_restored hrest,
          ⟨outs, ?_, by rw [hx0Eq]; exact hq⟩, m', ?_⟩
        · exact ArenaReadsOuts.mono_sep (m := m') (mBig := st.data.dmem)
            (F := armTarget.Exit s.regs.SP.toBitVec bound ⋆ (Eq (img.roMemAt baseAddr) ⋆ R))
            (sep_cast hmemOut (by ac_rfl)) houts
        · obtain ⟨m1, m2, hu1, hd1, hm1, hm2⟩ := sep_iff.mp hmemOut
          obtain ⟨ma, me, hu2, hd2, hma, hme⟩ := sep_iff.mp hm1
          exact sep_iff.mpr ⟨m1, m2, hu1, hd1,
            sep_iff.mpr ⟨ma, me, hu2, hd2, hma, arm64Machine.abi.exitFrame_of_exit hme⟩, hm2⟩
    · exact False.elim hfalse
  exact eventually_byteStep1Ro_of_host hprog hlayout hcodeEnd (Nat.le_trans hcr hrt) hsz63
    halign hload hno hdata hconf.ra_outside (fun _ hr => hr.1) hevHost'

/-! ## 5. Verified Host-Family Builder from `assembleArm64RoCodeImage` -/

private theorem listNodup_nodup_arm : ∀ (xs : List String), listNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, listNodup_nodup_arm rest h.2⟩
    intro hm
    have hc : rest.contains x = true := List.contains_iff_mem.mpr hm
    rw [h.1] at hc; cases hc

private theorem labelsUnique_of_definedLabels_nodup {p : _root_.Program}
    (hnd : (_root_.Program.definedLabels p).Nodup) :
    ∀ (i j : Nat) (l : Kraken.Label), p[i]? = some (Kraken.Directive.label l) →
      p[j]? = some (Kraken.Directive.label l) → i = j := by
  induction p with
  | nil => intro i _ _ hi; simp at hi
  | cons d rest ih =>
    intro i j l hi hj
    cases d with
    | label l₀ =>
      simp only [_root_.Program.definedLabels, List.filterMap_cons, List.nodup_cons] at hnd
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq,
          Kraken.Directive.label.injEq] at hi
        subst hi
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hj
          have hmem : l₀ ∈ _root_.Program.definedLabels rest := by
            unfold _root_.Program.definedLabels
            exact List.mem_filterMap.mpr ⟨.label l₀, List.mem_of_getElem? hj, rfl⟩
          exact absurd hmem hnd.1
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hi
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq,
            Kraken.Directive.label.injEq] at hj
          subst hj
          have hmem : l₀ ∈ _root_.Program.definedLabels rest := by
            unfold _root_.Program.definedLabels
            exact List.mem_filterMap.mpr ⟨.label l₀, List.mem_of_getElem? hi, rfl⟩
          exact absurd hmem hnd.1
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hj
          exact congrArg Nat.succ (ih hnd.2 i' j' l hi hj)
    | instr _ | byteArray _ | word _ _ =>
      have hnd' : (_root_.Program.definedLabels rest).Nodup := by
        simpa [_root_.Program.definedLabels] using hnd
      cases i with
      | zero => simp at hi
      | succ i' =>
        cases j with
        | zero => simp at hj
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hi hj
          exact congrArg Nat.succ (ih hnd' i' j' l hi hj)

private theorem arm64RoTailDirsAux_dataOnly (bytes : ByteArray) :
    ∀ (cur : Nat) (es : List (String × Nat × Nat × Nat)),
      isDataOnlyArmProg (arm64RoTailDirsAux bytes cur es) = true
  | cur, [] => by
    unfold arm64RoTailDirsAux isDataOnlyArmProg
    split <;> rfl
  | cur, (nm, absOff, sz, _) :: rest => by
    unfold arm64RoTailDirsAux isDataOnlyArmProg
    simp only [List.all_append, List.all_cons, Bool.and_eq_true]
    refine ⟨⟨?_, trivial, ?_⟩, arm64RoTailDirsAux_dataOnly bytes (absOff + sz) rest⟩
    · split <;> rfl
    · split <;> rfl

private theorem arm64RoTailDirsAux_size_sum (bytes : ByteArray) :
    ∀ (cur : Nat) (es : List (String × Nat × Nat × Nat)),
      roEntriesOrdered cur bytes.size es = true →
      ((arm64RoTailDirsAux bytes cur es).map arm64DirSize).sum = bytes.size - cur
  | cur, [], hord => by
    simp only [roEntriesOrdered, decide_eq_true_eq] at hord
    unfold arm64RoTailDirsAux
    split
    · rename_i hlt
      simp only [List.map_singleton, List.sum_singleton, arm64DirSize, ByteArray.size_extract]
      omega
    · simp only [List.map_nil, List.sum_nil]; omega
  | cur, (nm, absOff, sz, _) :: rest, hord => by
    simp only [roEntriesOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord
    rcases hord with ⟨⟨hca, hsz⟩, hrest⟩
    have ih := arm64RoTailDirsAux_size_sum bytes (absOff + sz) rest hrest
    unfold arm64RoTailDirsAux
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, arm64DirSize]
    rw [ih]
    have hpre : ((if cur < absOff then [Kraken.Directive.byteArray (bytes.extract cur absOff)]
        else []).map arm64DirSize).sum = absOff - cur := by
      split
      · simp only [List.map_singleton, List.sum_singleton, arm64DirSize, ByteArray.size_extract]
        omega
      · simp only [List.map_nil, List.sum_nil]; omega
    have hdat : ((if 0 < sz then [Kraken.Directive.byteArray (bytes.extract absOff (absOff + sz))]
        else []).map arm64DirSize).sum = sz := by
      split
      · simp only [List.map_singleton, List.sum_singleton, arm64DirSize, ByteArray.size_extract]
        omega
      · simp only [List.map_nil, List.sum_nil]; omega
    rw [hpre, hdat]; omega

private theorem arm64RoTailDirsAux_has_label (bytes : ByteArray) :
    ∀ (cur : Nat) (es : List (String × Nat × Nat × Nat)),
      roEntriesOrdered cur bytes.size es = true →
      ∀ e ∈ es, ∃ j < (arm64RoTailDirsAux bytes cur es).length,
        (arm64RoTailDirsAux bytes cur es)[j]? = some (.label e.1) ∧
        cur + (((arm64RoTailDirsAux bytes cur es).take j).map arm64DirSize).sum = e.2.1
  | cur, [], _, _, hm => nomatch hm
  | cur, (nm, absOff, sz, al) :: rest, hord, e, hm => by
    simp only [roEntriesOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord
    rcases hord with ⟨⟨hca, hsz⟩, hrest⟩
    let preDir : _root_.Program :=
      if cur < absOff then [.byteArray (bytes.extract cur absOff)] else []
    let dataDir : _root_.Program :=
      if 0 < sz then [.byteArray (bytes.extract absOff (absOff + sz))] else []
    have hpreSum : (preDir.map arm64DirSize).sum = absOff - cur := by
      dsimp only [preDir]; split
      · simp only [List.map_singleton, List.sum_singleton, arm64DirSize, ByteArray.size_extract]
        omega
      · simp only [List.map_nil, List.sum_nil]; omega
    have hdatSum : (dataDir.map arm64DirSize).sum = sz := by
      dsimp only [dataDir]; split
      · simp only [List.map_singleton, List.sum_singleton, arm64DirSize, ByteArray.size_extract]
        omega
      · simp only [List.map_nil, List.sum_nil]; omega
    rcases List.mem_cons.mp hm with rfl | hm'
    · refine ⟨preDir.length, ?_, ?_, ?_⟩
      · change preDir.length < (preDir ++ (.label nm :: dataDir) ++
          arm64RoTailDirsAux bytes (absOff + sz) rest).length
        simp only [List.length_append, List.length_cons]; omega
      · change (preDir ++ (.label nm :: dataDir) ++
          arm64RoTailDirsAux bytes (absOff + sz) rest)[preDir.length]? = some (.label nm)
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · change cur + (((preDir ++ (.label nm :: dataDir) ++
          arm64RoTailDirsAux bytes (absOff + sz) rest).take preDir.length).map arm64DirSize).sum =
          absOff
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_refl _),
          List.take_of_length_le (Nat.le_refl _), hpreSum]
        omega
    · obtain ⟨j', hj', hget', hoff'⟩ :=
        arm64RoTailDirsAux_has_label bytes (absOff + sz) rest hrest e hm'
      let pfx := preDir ++ (.label nm :: dataDir)
      refine ⟨pfx.length + j', ?_, ?_, ?_⟩
      · dsimp only [arm64RoTailDirsAux, pfx, preDir, dataDir]
        simp only [List.length_append]
        omega
      · change (pfx ++ arm64RoTailDirsAux bytes (absOff + sz) rest)[pfx.length + j']? = _
        rw [List.getElem?_append_right (Nat.le_add_right _ _),
          show pfx.length + j' - pfx.length = j' by omega]
        exact hget'
      · change cur + (((pfx ++ arm64RoTailDirsAux bytes (absOff + sz) rest).take
          (pfx.length + j')).map arm64DirSize).sum = e.2.1
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
          show pfx.length + j' - pfx.length = j' by omega,
          List.map_append, List.sum_append]
        have hpfxSum : (pfx.map arm64DirSize).sum = (absOff - cur) + sz := by
          simp only [pfx, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            arm64DirSize, hpreSum, hdatSum]; omega
        rw [hpfxSum]; omega

private theorem arm64RoTailDirsAux_slice_ok (bytes : ByteArray) :
    ∀ (cur : Nat) (es : List (String × Nat × Nat × Nat)),
      roEntriesOrdered cur bytes.size es = true →
      ∀ (j : Nat) (d : _root_.Directive),
        (arm64RoTailDirsAux bytes cur es)[j]? = some d →
        let off := cur + (((arm64RoTailDirsAux bytes cur es).take j).map arm64DirSize).sum
        match d with
        | .label _ => True
        | .byteArray bs => (bytes.extract off (off + bs.size)).data.toList = bs.data.toList
        | .instr _ => False
        | .word _ _ => False
  | cur, [], hord, j, d, hgd => by
    simp only [roEntriesOrdered, decide_eq_true_eq] at hord
    unfold arm64RoTailDirsAux at hgd ⊢
    split at hgd
    · rename_i hlt
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hgd
        subst hgd
        simp only [hlt, ↓reduceIte, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
          ByteArray.size_extract]
        have heq : cur + (min bytes.size bytes.size - cur) = bytes.size := by omega
        rw [heq]
      | succ _ => simp at hgd
    · simp at hgd
  | cur, (nm, absOff, sz, al) :: rest, hord, j, d, hgd => by
    simp only [roEntriesOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord
    rcases hord with ⟨⟨hca, hsz⟩, hrest⟩
    let preDir : _root_.Program :=
      if cur < absOff then [.byteArray (bytes.extract cur absOff)] else []
    let dataDir : _root_.Program :=
      if 0 < sz then [.byteArray (bytes.extract absOff (absOff + sz))] else []
    have hpreSum : (preDir.map arm64DirSize).sum = absOff - cur := by
      dsimp only [preDir]; split
      · simp only [List.map_singleton, List.sum_singleton, arm64DirSize, ByteArray.size_extract]
        omega
      · simp only [List.map_nil, List.sum_nil]; omega
    have hdatSum : (dataDir.map arm64DirSize).sum = sz := by
      dsimp only [dataDir]; split
      · simp only [List.map_singleton, List.sum_singleton, arm64DirSize, ByteArray.size_extract]
        omega
      · simp only [List.map_nil, List.sum_nil]; omega
    let pfx := preDir ++ (.label nm :: dataDir)
    let tail := arm64RoTailDirsAux bytes (absOff + sz) rest
    have hsplitEq : arm64RoTailDirsAux bytes cur ((nm, absOff, sz, al) :: rest) = pfx ++ tail := rfl
    rw [hsplitEq] at hgd ⊢
    by_cases hjp : j < pfx.length
    · rw [List.getElem?_append_left hjp] at hgd
      rw [List.take_append_of_le_length (Nat.le_of_lt hjp)]
      by_cases hj0 : j < preDir.length
      · rw [List.getElem?_append_left hj0] at hgd
        have hlt : cur < absOff := by
          dsimp only [preDir] at hj0; split at hj0 <;> simp_all
        have hjz : j = 0 := by dsimp only [preDir] at hj0; simp [hlt] at hj0; omega
        subst hjz
        simp only [preDir, hlt, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hgd
        subst hgd
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, ByteArray.size_extract]
        have heq : cur + (min absOff bytes.size - cur) = absOff := by omega
        rw [heq]
      · have hge0 : preDir.length ≤ j := Nat.le_of_not_lt hj0
        rw [List.getElem?_append_right hge0] at hgd
        cases hsub : j - preDir.length with
        | zero =>
          rw [hsub] at hgd
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hgd
          subst hgd; trivial
        | succ n =>
          rw [hsub] at hgd
          simp only [List.getElem?_cons_succ] at hgd
          have hszPos : 0 < sz := by
            dsimp only [dataDir] at hgd; split at hgd
            · assumption
            · simp at hgd
          cases n with
          | zero =>
            simp only [dataDir, hszPos, ↓reduceIte, List.getElem?_cons_zero,
              Option.some.injEq] at hgd
            subst hgd
            have htakeSum : ((pfx.take j).map arm64DirSize).sum = absOff - cur := by
              simp only [pfx]
              rw [List.take_append, List.take_of_length_le hge0, hsub, List.map_append,
                List.sum_append, hpreSum]
              simp [arm64DirSize]
            rw [htakeSum]
            simp only [ByteArray.size_extract]
            have heq1 : cur + (absOff - cur) = absOff := by omega
            have heq2 : absOff + (min (absOff + sz) bytes.size - absOff) = absOff + sz := by omega
            rw [heq1, heq2]
          | succ _ =>
            simp only [dataDir, hszPos, ↓reduceIte, List.getElem?_cons_succ,
              List.getElem?_nil] at hgd
            cases hgd
    · have hge : pfx.length ≤ j := Nat.le_of_not_lt hjp
      rw [List.getElem?_append_right hge] at hgd
      have htake : (pfx ++ tail).take j = pfx ++ tail.take (j - pfx.length) := by
        rw [List.take_append, List.take_of_length_le hge]
      rw [htake, List.map_append, List.sum_append]
      have hpfxSum : (pfx.map arm64DirSize).sum = (absOff - cur) + sz := by
        simp only [pfx, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          arm64DirSize, hpreSum, hdatSum]; omega
      rw [hpfxSum]
      have hcurEq :
          cur + (absOff - cur + sz + ((tail.take (j - pfx.length)).map arm64DirSize).sum) =
          (absOff + sz) + ((tail.take (j - pfx.length)).map arm64DirSize).sum := by omega
      have ih := arm64RoTailDirsAux_slice_ok bytes (absOff + sz) rest hrest (j - pfx.length) d hgd
      cases d with
      | label _ => trivial
      | byteArray bs => dsimp only [tail] at hcurEq ⊢; rw [hcurEq]; exact ih
      | instr _ => exact ih
      | word _ _ => exact ih

private theorem dirsBytesSound_zero_refines {bytes : ByteArray}
    {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {baseAddr : Int64} {labels : Kraken.Label → Int64}
    (hlblMap : ∀ sym off, labelsNat sym = some off → labels sym = baseAddr + Int64.ofNat off) :
    ∀ (dirs : _root_.Program) (pc : Nat),
      pc + (dirs.map arm64DirSize).sum ≤ bytes.size →
      DirsBytesSound {} bytes labelsNat poolAddr dirs pc →
      ∀ k (hk : k < dirs.length),
        let off := pc + ((dirs.take k).map arm64DirSize).sum
        let d := dirs[k]
        match d with
        | .label l => labelsNat l = some off
        | .instr ins =>
          1 ≤ 4 ∧ 4 ≤ 4 ∧
          ∀ tail : List UInt8,
            ArmXmlKrakenDecodeRel baseAddr labelsNat poolAddr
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
          dirsBytesSound_zero_refines hlblMap rest pc hsz' hrest k' hk'
    | instr ins =>
      rcases hdbs with ⟨⟨dec, hdec, hm⟩, hrest⟩
      cases k with
      | zero =>
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
        refine ⟨by decide, by decide, fun tail => ⟨rfl, ?_⟩⟩
        have hpc4 : pc + 4 ≤ bytes.size := by
          simp only [List.map_cons, List.sum_cons, arm64DirSize] at hsz; omega
        exact ⟨readU32LE bytes pc, dec, pc,
          armDecodeWordList_of_readU32LE_local bytes pc hpc4 tail, hdec, rfl, hlblMap, hm⟩
      | succ k' =>
        have hk' : k' < rest.length := by simp at hk; omega
        have hsz' : (pc + 4) + (rest.map arm64DirSize).sum ≤ bytes.size := by
          simp only [List.map_cons, List.sum_cons, arm64DirSize] at hsz; omega
        have ih := dirsBytesSound_zero_refines hlblMap rest (pc + 4) hsz' hrest k' hk'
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

private theorem mapM_arm_entries_mem {lbls : List (String × Nat)} :
    ∀ (gs : List String) (es : List (String × Nat)),
      gs.mapM (fun g => match lookupLabel lbls g with
        | some off => Except.ok (g, off)
        | none => Except.error s!"assembleArm64RoCodeImage: missing entry symbol '{g}'") = .ok es →
      ∀ e ∈ es, lookupLabel lbls e.1 = some e.2
  | [], es, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; intro _ hm; cases hm
  | g :: gs, es, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hget : lookupLabel lbls g with
    | none => rw [hget] at h; cases h
    | some off =>
      rw [hget] at h; dsimp only at h
      cases htl : List.mapM (m := Except String) (fun g => match lookupLabel lbls g with
          | some off => Except.ok (g, off)
          | none => Except.error s!"assembleArm64RoCodeImage: missing entry symbol '{g}'") gs with
      | error _ => rw [htl] at h; cases h
      | ok tl =>
        rw [htl] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        intro e hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hget
        · exact mapM_arm_entries_mem gs tl htl e hm'

/-- Unpacked build witness of `assembleArm64RoCodeImage`. -/
public theorem assembleArm64RoCodeImage_spec (globals : List String)
    (code : _root_.Program) (ds : List RodataDef) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage globals code ds = .ok (img, ablob)) :
    assembleArm64Ro code ds {} = .ok ablob ∧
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
  cases ha : assembleArm64Ro code ds {} with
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
                    split at hbuild
                    · rename_i hnx
                      simp only [Except.ok.injEq, Prod.mk.injEq] at hbuild
                      rcases hbuild with ⟨rfl, rfl⟩
                      have hok := RoImageOk.of_nxValid hnx
                      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hok.code_le_ro, hok.ro_le_size, hsz63,
                        hcs, hord, ?_, listNodup_nodup_arm _ hnd, ?_, ?_,
                        mapM_arm_entries_mem globals entries hent, hnx⟩
                      · intro sym tgt hlk
                        have hmem := lookupLabel_mem_of_some hlk
                        exact of_decide_eq_true (List.all_eq_true.mp hlbAll (sym, tgt) hmem)
                      · intro p hp
                        have hany := List.all_eq_true.mp hclIn p hp
                        obtain ⟨d, hdMem, hdEq⟩ := List.any_eq_true.mp hany
                        obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hdMem
                        cases hd : d with
                        | label l =>
                          rw [hd] at hdEq; simp only [isLabelNamed] at hdEq
                          have hle := beq_iff_eq.mp hdEq
                          subst hle
                          exact ⟨k, hk, by rw [List.getElem?_eq_getElem hk, hdk, hd]⟩
                        | instr _ | byteArray _ | word _ _ =>
                          rw [hd] at hdEq; simp [isLabelNamed] at hdEq
                      · intro p hp
                        have hm := List.all_eq_true.mp halMatch p hp
                        cases hlk : lookupLabel b.codeLabels p.1 with
                        | none => rw [hlk] at hm; exact beq_iff_eq.mp hm
                        | some off => rw [hlk] at hm; exact beq_iff_eq.mp hm
                    · cases hbuild
                · have hF := Bool.eq_false_iff.mpr halMatch; simp [hF] at hbuild
              · have hF := Bool.eq_false_iff.mpr hclIn; simp [hF] at hbuild
            · have hF := Bool.eq_false_iff.mpr hnd; simp [hF] at hbuild
          · have hF := Bool.eq_false_iff.mpr hlbAll; simp [hF] at hbuild
        · have hF := Bool.eq_false_iff.mpr hord; simp [hF] at hbuild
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
    simp only [prog, arm64RoTailDirs, List.take_of_length_le (Nat.le_refl _), List.map_append,
      List.sum_append]
    rw [hsp.2.2.2.2.2.2.2.2.2.1,
      arm64RoTailDirsAux_size_sum ablob.bytes ablob.codeEnd ablob.roEntries
        hsp.2.2.2.2.2.2.2.2.2.2.1]
    have hle := hsp.2.2.2.2.2.2.1
    have hle2 := hsp.2.2.2.2.2.2.2.1
    have h63 := hsp.2.2.2.2.2.2.2.2.1
    rw [hsp.2.2.2.1, hsp.2.2.2.2.1] at hle
    rw [hsp.2.2.1, hsp.2.2.2.2.1] at hle2
    rw [hsp.2.2.1] at h63
    omega
  mkArm64V2Host prog (mkArm64V2Layout baseAddr) hsmall

/-- Every `assembleArm64RoCodeImage` build yields `Arm64V2RoCodeLoaded` (148 official Arm
`ISA_A64_xml` rows + `ADRP + ADD :lo12:` page-aligned resolution) + `armTarget.RoAddrOk` + exact
`codeSize` boundary at every non-wrapping `baseAddr`. -/
public theorem arm64RoHostOfBuild_loaded (globals : List String)
    (code : _root_.Program) (ds : List RodataDef) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage globals code ds = .ok (img, ablob))
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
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
  obtain ⟨hcePool, hpoolRo, hbytesSz, _, _, _, hdbs, hpoolRead⟩ :=
    assembleArm64Ro_sound code ds {} ablob ha
  let h := arm64RoHostOfBuild globals code ds img ablob hbuild baseAddr
  have hprog : h.prog = code ++ arm64RoTailDirs ablob := rfl
  have hlay : h.layout.toSpec = mkArm64V2Layout baseAddr := rfl
  have hdo : isDataOnlyArmProg (arm64RoTailDirs ablob) = true :=
    arm64RoTailDirsAux_dataOnly ablob.bytes ablob.codeEnd ablob.roEntries
  have hu : @_root_.Host.LabelsUnique h :=
    labelsUnique_of_definedLabels_nodup hndDef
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
    dsimp only [arm64RoTailDirs]
    rw [arm64RoTailDirsAux_size_sum ablob.bytes ablob.codeEnd ablob.roEntries hord, htxt]
    omega
  have hcodeLblOff : ∀ k (hk : k < code.length) l, code[k]? = some (.label l) →
      lookupLabel ablob.allLabels l = some ((code.take k).map arm64DirSize).sum := by
    intro k hk l hck
    have hd := dirsBytesSound_zero_refines
      (baseAddr := baseAddr)
      (labels := fun sym => match lookupLabel ablob.allLabels sym with
        | some o => baseAddr + Int64.ofNat o | none => 0)
      (fun _ _ h => by simp [h])
      code 0 (by rw [Nat.zero_add, hcodeSum]; exact hcodeLeBytes) hdbs k hk
    have hdk : code[k] = .label l := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hck)
    simpa only [hdk, Nat.zero_add] using hd
  have hlblAddrOf : ∀ sym off, lookupLabel ablob.allLabels sym = some off →
      ∃ k < h.prog.length, h.prog[k]? = some (.label sym) ∧
        Kraken.Executable.sizeBefore (@Host.exe h) k = off ∧
        (letI := h; Labels.label! sym = baseAddr + Int64.ofNat off) := by
    intro sym off hlk
    have hmem := lookupLabel_mem_of_some hlk
    have hm := halMatch (sym, off) hmem
    cases hcl : lookupLabel ablob.codeLabels sym with
    | some offC =>
      rw [hcl] at hm; dsimp only at hm; subst hm
      have hmemC := lookupLabel_mem_of_some hcl
      obtain ⟨k, hk, hck⟩ := hclIn (sym, offC) hmemC
      have hlkK := hcodeLblOff k hk sym hck
      have hoffEq : ((code.take k).map arm64DirSize).sum = offC :=
        Option.some.inj (hlkK.symm.trans hlk)
      have hpk : h.prog[k]? = some (.label sym) := by
        change (code ++ arm64RoTailDirs ablob)[k]? = _; rw [List.getElem?_append_left hk]; exact hck
      have hsb : Kraken.Executable.sizeBefore (@Host.exe h) k = offC := by
        change ((mkArm64V2Layout baseAddr).apply (code ++ arm64RoTailDirs ablob)).sizeBefore k = _
        rw [arm64V2Layout_sizeBefore_eq_sum, List.take_append_of_le_length (Nat.le_of_lt hk)]
        exact hoffEq
      have hlab : (letI := h; Labels.label! sym = baseAddr + Int64.ofNat offC) := by
        letI : _root_.Host := h
        have hl := _root_.Host.label!_eq_addrOf_of_unique hu hpk
        exact hl.trans (by
          change baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) = _
          rw [hsb])
      exact ⟨k, by
        change k < (code ++ arm64RoTailDirs ablob).length; rw [List.length_append]; omega,
        hpk, hsb, hlab⟩
    | none =>
      rw [hcl] at hm; dsimp only at hm
      cases hf : ablob.roEntries.find? (·.1 == sym) with
      | none => rw [hf] at hm; cases hm
      | some e =>
        rw [hf] at hm; simp only [Option.map_some, Option.some.injEq] at hm
        have hmemE := List.mem_of_find?_eq_some hf
        have hnameE : e.1 = sym := by simpa using List.find?_some hf
        obtain ⟨j, hj, hgj, hoffJ⟩ :=
          arm64RoTailDirsAux_has_label ablob.bytes ablob.codeEnd ablob.roEntries hord e hmemE
        rw [hnameE] at hgj
        rw [hm] at hoffJ
        have hpk : h.prog[code.length + j]? = some (.label sym) := by
          change (code ++ arm64RoTailDirs ablob)[code.length + j]? = _
          rw [List.getElem?_append_right (Nat.le_add_right _ _),
            show code.length + j - code.length = j by omega]
          exact hgj
        have hsb : Kraken.Executable.sizeBefore (@Host.exe h) (code.length + j) = off := by
          change ((mkArm64V2Layout baseAddr).apply (code ++ arm64RoTailDirs ablob)).sizeBefore
            (code.length + j) = _
          rw [arm64V2Layout_sizeBefore_eq_sum, List.take_append,
            List.take_of_length_le (Nat.le_add_right _ _),
            show code.length + j - code.length = j by omega,
            List.map_append, List.sum_append, hcodeSum]
          exact hoffJ
        have hlab : (letI := h; Labels.label! sym = baseAddr + Int64.ofNat off) := by
          letI : _root_.Host := h
          have hl := _root_.Host.label!_eq_addrOf_of_unique hu hpk
          exact hl.trans (by
          change baseAddr +
            Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) (code.length + j)) = _
          rw [hsb])
        exact ⟨code.length + j,
          by change code.length + j < (code ++ arm64RoTailDirs ablob).length
             rw [List.length_append]; dsimp only [arm64RoTailDirs]; omega,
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
      rw [hidx] at hpa; simp only [Option.map_some, Option.some.injEq] at hpa
      subst hpa
      have hidxSpec : ∀ (xs : List UInt64) (s : Nat), xs.idxOf? v = some s →
          ∃ hs : s < xs.length, xs[s]'hs = v := by
        intro xs
        induction xs with
        | nil => intro s hs; simp [List.idxOf?, List.findIdx?, List.findIdx?.go] at hs
        | cons x rest ih =>
          intro s hs
          simp only [List.idxOf?, List.findIdx?_cons] at hs
          cases hxv : (x == v) with
          | true =>
            simp only [hxv, ↓reduceIte, Option.some.injEq] at hs
            subst hs; exact ⟨by simp, beq_iff_eq.mp hxv⟩
          | false =>
            simp only [hxv, Bool.false_eq_true, ↓reduceIte] at hs
            cases hr : List.findIdx? (· == v) rest with
            | none => rw [hr] at hs; cases hs
            | some s' =>
              rw [hr] at hs; simp only [Option.map_some, Option.some.injEq] at hs
              subst hs
              obtain ⟨hs', hv'⟩ := ih s' hr
              exact ⟨Nat.succ_lt_succ hs', hv'⟩
      obtain ⟨hslt, hval⟩ := hidxSpec ablob.poolEntries s hidx
      rw [htxt]
      refine ⟨by omega, ?_⟩
      exact (hpoolRead s hslt).trans hval
  have href : CodeBlobRefinesProg
      (ArmXmlKrakenDecodeRel baseAddr (lookupLabel ablob.allLabels) (lookupPoolAddrRo ablob))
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
      have hd := dirsBytesSound_zero_refines hlblMap code 0
        (by rw [Nat.zero_add, hcodeSum]; exact hcodeLeBytes) hdbs i hiC
      simp only [Nat.zero_add] at hd
      rw [hget]
      cases hc : code[i] with
      | label l => rfl
      | instr ins =>
        rw [hc] at hd
        change 1 ≤ (mkArm64V2Layout baseAddr).size (.instr ins) i ∧
          (mkArm64V2Layout baseAddr).size (.instr ins) i ≤ 4 ∧ _
        change 1 ≤ 4 ∧ 4 ≤ 4 ∧ ∀ tail,
          ArmXmlKrakenDecodeRel baseAddr (lookupLabel ablob.allLabels) (lookupPoolAddrRo ablob)
            ((img.text.extract (Kraken.Executable.sizeBefore (@Host.exe h) i)
              (Kraken.Executable.sizeBefore (@Host.exe h) i + 4)).data.toList ++ tail)
            4 ins (Kraken.Executable.addrOf (@Host.exe h) i) (arm64LabelsOf (@Host.exe h))
        rw [hoff, hpcEq, htxt]
        exact hd
      | byteArray _ => rw [hc] at hd; exact False.elim hd
      | word _ _ => rw [hc] at hd; exact False.elim hd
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
      have hsl := arm64RoTailDirsAux_slice_ok ablob.bytes ablob.codeEnd ablob.roEntries hord
        (i - code.length) (arm64RoTailDirs ablob)[i - code.length]
        (List.getElem?_eq_getElem hj)
      rw [hget]
      cases hd : (arm64RoTailDirs ablob)[i - code.length] with
      | label _ => rfl
      | byteArray bs =>
        rw [hd] at hsl
        change (img.text.extract (Kraken.Executable.sizeBefore (@Host.exe h) i)
          (Kraken.Executable.sizeBefore (@Host.exe h) i + bs.size)).data.toList = bs.data.toList
        rw [hoff, htxt]
        exact hsl
      | instr _ => rw [hd] at hsl; exact False.elim hsl
      | word _ _ => rw [hd] at hsl; exact False.elim hsl
  have hload : Arm64V2RoCodeLoaded img baseAddr h := {
    arch_eq := harch
    fits_addr := hfit
    layout_start := rfl
    labels_unique := hu
    refines_prog := ⟨lookupLabel ablob.allLabels, lookupPoolAddrRo ablob, hpoolSound,
      fun sym tgt hlk => by rw [htxt]; exact hlbBnd sym tgt hlk, href⟩
    entry_addr := fun e he => by
      have hcl := hentMem e he
      have hmemC := lookupLabel_mem_of_some hcl
      obtain ⟨k, hk, hck⟩ := hclIn e hmemC
      have hlkAll := hcodeLblOff k hk e.1 hck
      have hm := halMatch (e.1, ((code.take k).map arm64DirSize).sum)
        (lookupLabel_mem_of_some hlkAll)
      rw [hcl] at hm; dsimp only at hm
      have hoffEq : ((code.take k).map arm64DirSize).sum = e.2 := hm.symm
      have hpk : h.prog[k]? = some (.label e.1) := by
        change (code ++ arm64RoTailDirs ablob)[k]? = _
        rw [List.getElem?_append_left hk]; exact hck
      have hsb : Kraken.Executable.sizeBefore (@Host.exe h) k = e.2 := by
        change ((mkArm64V2Layout baseAddr).apply (code ++ arm64RoTailDirs ablob)).sizeBefore k = _
        rw [arm64V2Layout_sizeBefore_eq_sum, List.take_append_of_le_length (Nat.le_of_lt hk)]
        exact hoffEq
      have hlab : (letI := h; Labels.label! e.1 = baseAddr + Int64.ofNat e.2) := by
        letI : _root_.Host := h
        have hl := _root_.Host.label!_eq_addrOf_of_unique hu hpk
        exact hl.trans (by
          change baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) = _
          rw [hsb])
      exact ⟨k, hpk, hsb, hlab⟩
  }
  have hroOk : armTarget.RoAddrOk h (img.roStateAt baseAddr) := by
    intro sym a haddr
    unfold RoCodeImage.roStateAt RoCodeImage.roEntry? at haddr
    dsimp only at haddr
    cases hfind : img.roEntries.find? (fun e => e.1 == sym) with
    | none => rw [hfind] at haddr; cases haddr
    | some e =>
      rw [hfind] at haddr; simp only [Option.map_some, Option.some.injEq] at haddr
      have hmemE : e ∈ ablob.roEntries := hroEntEq ▸ List.mem_of_find?_eq_some hfind
      have hnameE : e.1 = sym := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      obtain ⟨j, _, hgj, hoffJ⟩ :=
        arm64RoTailDirsAux_has_label ablob.bytes ablob.codeEnd ablob.roEntries hord e hmemE
      rw [hnameE] at hgj
      have hpk : h.prog[code.length + j]? = some (.label sym) := by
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
      have hlab : (letI := h; Labels.label! sym = baseAddr + Int64.ofNat e.2.1) := by
        letI : _root_.Host := h
        have hl := _root_.Host.label!_eq_addrOf_of_unique hu hpk
        exact hl.trans (by
          change baseAddr +
            Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) (code.length + j)) = _
          rw [hsb])
      change (letI := h; Labels.label! sym).toBitVec = a
      rw [hlab, ← haddr]
      simp [Int64.toBitVec_add, Int64.toBitVec_ofNat']
  exact ⟨hprog, hlay, hdo, hcodeEnd, hload, hroOk⟩

end LeanQbe.T.Arm64.Native
