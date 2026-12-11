/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Amd64.Native.ByteSem
import LeanQbe.T.Logic.MemLemmas

/-!
# x86-64 NX `.rodata` Byte-Fetching Semantics (`stepBRo` & `byteSemRo : RoNativeSem`)

Host-free, pure x86-64 native execution semantics for contiguous NX `[code | pad | .rodata]`
images (`RoCodeImage`, `0` diff on `LeanQbe/Claims/*`, `<= std3`):

1. `stepBRo`: fetches instructions strictly inside `[baseAddr, baseAddr + img.codeSize)` via
   the `292` verbatim Intel XED blocks (`decodeXed?` + `decodeToKraken`), enforces ABI cleanliness
   (`dirClean`), and **fails closed** (`.unimplemented` NX fault) on any fetch inside `.rodata`
   `[baseAddr + img.codeSize, baseAddr + img.text.size)`.
2. `stepBRo_nx_fault`: formal non-executability theorem proving `¬ byteStep1Ro` on any PC in
   `[baseAddr + img.codeSize, baseAddr + img.text.size)`.
3. `X64ConformingCallRo` & `byteSemRo : RoNativeSem`: page-aligned (`baseAddr % 4096 = 0`) SysV
   calling convention with immutable `Eq (img.roMemAt baseAddr)` separated in `s.dmem`.
4. `packRodataDirsX64`, `assembleX64RoCodeImage`, `x64RoHostOfBuild`, and
   `spec_byteSemRo_of_fnSpecRo`: closed host-free lift from `x64Target.FnSpecRo` +
   `X64V2CodeLoaded XedKrakenDecodeRel` to `img.Spec byteSemRo`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Std.ExtHashMap
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. NX Byte-Fetching Single-Step Transition `stepBRo` & Trace Relations -/

/-- Single-step x86-64 NX byte-fetching machine semantics (`stepBRo`).
- `pc ∈ [baseAddr, baseAddr + img.codeSize)`: extracts up to 15 bytes within `img.codeSize`,
  decodes via the `292` verbatim Intel XED blocks (`decodeXed?` + `decodeToKraken`), checks
  `dirClean`, and executes `dec.instr.interp`.
- `pc ∈ [baseAddr + img.codeSize, baseAddr + img.text.size)`: **NX fault** (`.unimplemented`).
- Outside `[baseAddr, baseAddr + img.text.size)`: stutters (`ret st`). -/
@[expose] public def stepBRo (img : RoCodeImage) (baseAddr : Int64) (st : MachineState)
    (ret : MachineState → Effects) : Effects :=
  let pcNat := st.pc.toUInt64.toNat
  let baseNat := baseAddr.toUInt64.toNat
  if _ : baseNat ≤ pcNat ∧ pcNat < baseNat + img.codeSize then
    let off := pcNat - baseNat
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
  else if _ : baseNat + img.codeSize ≤ pcNat ∧ pcNat < baseNat + img.text.size then
    .unimplemented s!"stepBRo: NX fetch violation in .rodata at offset {pcNat - baseNat}"
  else
    ret st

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

/-- Page-aligned (`baseAddr % 4096 = 0`) SysV x86-64 conforming call with immutable `.rodata`
bytes `Eq (img.roMemAt baseAddr)` separated in `s.dmem` alongside the caller frame `R`. -/
@[expose] public def X64ConformingCallRo (img : RoCodeImage) (baseAddr : Int64)
    (abi : NativeAbi) (ins : NativeInputs)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop) : Prop :=
  baseAddr.toUInt64.toNat % 4096 = 0 ∧
  X64ConformingCall img.toCodeImage baseAddr abi ins inBufs scrBufs s ra bound
    (Eq (img.roMemAt baseAddr) ⋆ R)

/-- Shrink reserved stack region from `maxStack` down to `bound ≤ maxStack` while preserving
`Eq (img.roMemAt baseAddr)` in the frame. -/
public theorem X64ConformingCallRo.shrink_bound {img : RoCodeImage} {baseAddr : Int64}
    {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : MachineData} {ra : Int64}
    {maxStack bound : Nat} {R : Mem 64 → Prop}
    (hconf : X64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hble : bound ≤ maxStack) (hM : maxStack < 2 ^ 64) :
    ∃ R', X64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra bound R' := by
  rcases hconf with ⟨halign, hbase⟩
  let P_arena := arenaMem inBufs ⋆ arenaMem scrBufs
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hbase.mem_sep
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  obtain ⟨P_lo, hsplit⟩ := x64Machine.shrink_entryFrame s ra bound maxStack hble hM ms hms
  obtain ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩ := sep_iff.mp hsplit
  have h1 : (P_arena ⋆ (P_lo ⋆ x64Machine.abi.entryFrame s ra bound)) mf :=
    sep_iff.mpr ⟨ma, ms, hu2, hd2, hma, sep_iff.mpr ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩⟩
  have h2 : ((P_arena ⋆ (P_lo ⋆ x64Machine.abi.entryFrame s ra bound)) ⋆
      (Eq (img.roMemAt baseAddr) ⋆ R)) s.dmem :=
    sep_iff.mpr ⟨mf, mR, hu1, hd1, h1, hmR⟩
  have h3 : (P_arena ⋆ x64Machine.abi.entryFrame s ra bound ⋆
      (Eq (img.roMemAt baseAddr) ⋆ (P_lo ⋆ R))) s.dmem :=
    sep_cast h2 (by ac_rfl)
  exact ⟨P_lo ⋆ R, halign, { hbase with mem_sep := h3 }⟩

/-- Existence of a valid page-aligned NX conforming call site for every `domOk`-valid input. -/
@[expose] public def X64HostConfExRo (img : RoCodeImage) (entry : String)
    (abi : NativeAbi) (domOk : NativeDom) (maxStack : Nat) : Prop :=
  ∀ ins, domOk ins = true →
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.codeSize ∧
      X64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra maxStack R

/-- **Host-free x86-64 NX `.rodata` byte-fetching native semantics.** -/
@[expose] public def byteSemRo : RoNativeSem where
  arch := .x86_64
  mayReturn := fun img entry abi ins obs =>
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
      img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63 ∧
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.codeSize ∧
      X64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
      ByteStepsRo img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = obs.rc ∧
      ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs
  wp := fun img entry abi domOk Q =>
    img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63 ∧
    ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
      X64HostConfExRo img entry abi domOk maxNativeStack ∧
      (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
        ∀ off, img.entry? entry = some off → off < img.codeSize →
          ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
            X64ConformingCallRo img baseAddr abi ins inBufs scrBufs s ra bound R →
            Eventually (byteStep1Ro img baseAddr)
              (X64ReturnPost s ra bound (Eq (img.roMemAt baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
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
            Q ins ⟨st.data.regs.get64 .rax, outs⟩)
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
    exact ⟨⟨st'.data.regs.get64 .rax, outs⟩,
      baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hcr, hrt, hsz, hfit, hent, hoff, hconfMax, hsteps, hpc, rfl, houts⟩

public theorem byteSemRo_arch : byteSemRo.arch = .x86_64 := rfl

/-! ## 3. Conforming Call-Site Construction for Any `nativeArenaDom` -/

private theorem mem_at_disj_low_high {bs1 bs2 : List UInt8} {a1 a2 : BitVec 64}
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

/-- Construct an explicit 4 KiB page-aligned (`baseAddr = 2^63`) SysV x86-64 NX conforming call
site for any `nativeArenaDom`-valid input on an image with `< 2^63` bytes. -/
public theorem x64_conformingCallRo_of_dom {img : RoCodeImage} {entry : String} {abi : NativeAbi}
    {maxBytes : Nat}
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hmax : maxBytes ≤ maxNativeArenaBytes) :
    X64HostConfExRo img entry abi (nativeArenaDom abi maxBytes) maxNativeStack := by
  intro ins hdom
  obtain ⟨off, hoffEq, hoffLt⟩ := hent
  have habiWf : abi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxBytes := by
    have hx := NativeAbi.extra_of_guardDom hdom; simpa using hx
  let inList : List (List UInt8) := ins.toList
  let scrList : List (List UInt8) := abi.scratch.toList.map fun n => List.replicate n 0
  let inBufs := layoutBufs x64Machine.arenaBase inList
  let scrPtr0 : BitVec 64 := x64Machine.arenaBase + BitVec.ofNat 64 inList.flatten.length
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
  let s0 := x64InitStateAt 0x20008#64 (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack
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
    change ((stackZeros maxNativeStack ++
      Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt ++ payload).At
        (0x20008#64 - BitVec.ofNat 64 maxNativeStack)).inter
      (img.rodataList.At (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff)) = ∅
    refine mem_at_disj_low_high ?_ (by omega) (by omega)
    have hlen1 : (stackZeros maxNativeStack ++
        Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt ++ payload).length =
        maxNativeStack + 8 + payload.length := by
      simp only [List.length_append, stackZeros_length, Int.toBytes_length]
    rw [hlen1]
    have hspSub : (0x20008#64 - BitVec.ofNat 64 maxNativeStack).toNat =
        0x20008 - maxNativeStack := by
      unfold maxNativeStack; decide
    rw [hspSub]
    unfold maxNativeArenaBytes at hpayLen
    unfold maxNativeStack
    omega
  have hspEq : s.regs.get64 .rsp = 0x20008#64 :=
    x64InitStateAt_get_sp 0x20008#64 (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack
      payload (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ())
  have hsplit := x64_initMemAt_split_bound 0x20008#64 0x1234 payload maxNativeStack
    (Nat.le_refl _) hpayLen (by unfold maxNativeStack; decide)
    (by unfold maxNativeArenaBytes; decide)
  have hargsIn := x64InitStateAt_argsIn 0x20008#64 (as := [i64, i64, i64, i64, i64, i64])
    maxNativeStack payload (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ())
    (by decide)
  rcases hargsIn with ⟨locs, hlocs, htrel⟩
  have hassign : x64Target.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9, ()) := rfl
  rw [hassign] at hlocs
  have hlocsEq := Option.some.inj hlocs.symm; subst hlocsEq
  rcases htrel with _ | ⟨hrdi, _ | ⟨hrsi, _ | ⟨hrdx, _ | ⟨hrcx, _ | ⟨hr8, _ | ⟨hr9, _⟩⟩⟩⟩⟩⟩
  have hpayMem : (arenaMem inBufs ⋆ arenaMem scrBufs) (payload.At x64Machine.arenaBase) := by
    have h1 := layoutBufs_arenaMem x64Machine.arenaBase (inList ++ scrList)
      (by change payload.length ≤ 2 ^ 64; unfold maxNativeArenaBytes at hpayLen; omega)
    rwa [layoutBufs_append, arenaMem_append] at h1
  let R0 : Mem 64 → Prop :=
    Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
      (0x20008#64 - BitVec.ofNat 64 maxNativeStack))
  have hs0Mem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      x64Machine.abi.entryFrame s (0x1234 : Int64) maxNativeStack ⋆ R0) s0.dmem := by
    have h1 : (Eq (payload.At x64Machine.arenaBase) ⋆
        (region (s.regs.get64 .rsp - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
          cell64 (s.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆ R0) s0.dmem := by
      rw [hspEq]; exact hsplit
    exact sep_mono (fun _ hL => sep_mono (fun _ heq => heq ▸ hpayMem) hL) h1
  have hsMem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      x64Machine.abi.entryFrame s (0x1234 : Int64) maxNativeStack ⋆
      (Eq (img.roMemAt baseAddr) ⋆ R0)) s.dmem := by
    have hcomb : (((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
        x64Machine.abi.entryFrame s (0x1234 : Int64) maxNativeStack ⋆ R0) ⋆
        Eq roMem) s.dmem :=
      sep_iff.mpr ⟨s0.dmem, roMem, rfl, hdisj, hs0Mem, rfl⟩
    exact sep_cast hcomb (by ac_rfl)
  have hscrPtr0 : scrPtr0.toNat = x64Machine.arenaBase.toNat + inList.flatten.length := by
    change (x64Machine.arenaBase + BitVec.ofNat 64 inList.flatten.length).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hfitA := x64Machine.arenaBase_fit.2
    unfold maxNativeArenaBytes at hmax hfitA; omega
  refine ⟨baseAddr, off, inBufs, scrBufs, s, 0x1234, R0, hfit, hoffEq, hoffLt, hbaseAlign, {
    matches_inputs := ⟨by simp [inBufs, inList, layoutBufs_length], fun i hi => by
      have h := layoutBufs_getElem_snd x64Machine.arenaBase inList i (by simpa [inList] using hi)
      simpa [inBufs, inList] using h⟩
    matches_scratch := ⟨by simp [scrBufs, scrList, layoutBufs_length], fun j hj => by
      have h := layoutBufs_getElem_snd scrPtr0 scrList j (by simpa [scrList] using hj)
      simpa [scrBufs, scrList] using h⟩
    no_wrap_in := layoutBufs_noWrap x64Machine.arenaBase inList (by
      have hfitA := x64Machine.arenaBase_fit.2
      unfold maxNativeArenaBytes at hmax hfitA; omega)
    no_wrap_scr := layoutBufs_noWrap scrPtr0 scrList (by
      rw [hscrPtr0]
      have hfitA := x64Machine.arenaBase_fit.2
      unfold maxNativeArenaBytes at hmax hfitA; omega)
    abi_wf := habiWf
    ra_outside := Or.inl (by rw [hbaseNat]; decide)
    args_in := fun i hi h6 => by
      match i, h6 with
      | 0, _ => exact hrdi.2.trans (dite_eq_left hi)
      | 1, _ => exact hrsi.2.trans (dite_eq_left hi)
      | 2, _ => exact hrdx.2.trans (dite_eq_left hi)
      | 3, _ => exact hrcx.2.trans (dite_eq_left hi)
      | 4, _ => exact hr8.2.trans (dite_eq_left hi)
      | 5, _ => exact hr9.2.trans (dite_eq_left hi)
    stack_pre := by show (s.regs.get64 .rsp + 8#64).toNat % 16 = 0; rw [hspEq]; decide
    mem_sep := hsMem }⟩

/-! ## 4. Contiguous `[code | pad | .rodata]` Builder & Host-to-`byteSemRo` Bridge -/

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

/-- Every directive in `roDirs` produced by `packRodataDirsX64` is a `.label` or `.byteArray`. -/
@[expose] public def isDataOnlyProg (ds : _root_.Program) : Bool :=
  ds.all fun
    | .label _ => true
    | .byteArray _ => true
    | _ => false

/-- Total byte size of a data-only directive list (`.label` = 0, `.byteArray bs` = `bs.size`). -/
@[expose] public def dataOnlySize (ds : _root_.Program) : Nat :=
  (ds.map fun
    | .byteArray bs => bs.size
    | _ => 0).sum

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
  let roImg : RoCodeImage := {
    arch := .x86_64
    text := imgFull.text
    codeSize
    rodataOff := roStart
    entries := fnEntries
    roEntries
  }
  if roImg.nxValid globals then .ok roImg
  else .error "assembleX64RoCodeImage: NX validity check failed"

private theorem byteArray_extract_append_ro (b : ByteArray) {a m c : Nat}
    (ham : a ≤ m) (hmc : m ≤ c) (hc : c ≤ b.size) :
    ByteArray.mk (((b.extract a m).data.toList ++ (b.extract m c).data.toList).toArray) =
      b.extract a c := by
  have hs1 : (b.extract a m).size = m - a := by rw [ByteArray.size_extract]; omega
  have hs2 : (b.extract m c).size = c - m := by rw [ByteArray.size_extract]; omega
  have hs3 : (b.extract a c).size = c - a := by rw [ByteArray.size_extract]; omega
  apply ByteArray.ext
  apply Array.ext
  · change ((b.extract a m).data.toList ++ (b.extract m c).data.toList).length =
      (b.extract a c).size
    rw [List.length_append]
    change (b.extract a m).size + (b.extract m c).size = _
    omega
  · intro i hiL hiR
    have hiR' : i < (b.extract a c).size := hiR
    rw [List.getElem_toArray, List.getElem_append]
    have h2 : (b.extract a c).data[i] = b[a + i]'(by omega) := by
      change (b.extract a c)[i] = b[a + i]'(by omega)
      exact ByteArray.getElem_extract hiR'
    rw [h2]
    split
    · next hlt =>
      have hlt' : i < (b.extract a m).size := by
        change i < (b.extract a m).data.toList.length at hlt
        rwa [Array.length_toList] at hlt
      change (b.extract a m).data.toList[i] = b[a + i]'(by omega)
      rw [Array.getElem_toList]
      exact ByteArray.getElem_extract hlt'
    · next hge =>
      have hge' : (b.extract a m).size ≤ i := by
        change ¬(i < (b.extract a m).data.toList.length) at hge
        rw [Array.length_toList] at hge
        exact Nat.le_of_not_lt hge
      have hl1 : (b.extract a m).data.toList.length = m - a := by
        rw [Array.length_toList]; exact hs1
      have hsub : i - (b.extract a m).data.toList.length < (b.extract m c).size := by omega
      change (b.extract m c).data.toList[i - (b.extract a m).data.toList.length] =
        b[a + i]'(by omega)
      rw [Array.getElem_toList]
      have h1 : (b.extract m c)[i - (b.extract a m).data.toList.length] =
          b[m + (i - (b.extract a m).data.toList.length)]'(by omega) :=
        ByteArray.getElem_extract hsub
      change (b.extract m c)[i - (b.extract a m).data.toList.length] = b[a + i]'(by omega)
      rw [h1]
      have hidx : m + (i - (b.extract a m).data.toList.length) = a + i := by omega
      simp only [hidx]

private theorem directivesInterp_append_inert_ro (h : _root_.Host) :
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

private theorem directivesInterp_inert_ro (h : _root_.Host)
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

private theorem sizeBefore_mono_ro {Instr Const : Type}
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

private theorem host_addrOf_eq_base_add_ro
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr} {img : CodeImage}
    {baseAddr : Int64} {h : _root_.Host} (hload : X64V2CodeLoaded DecodeRel img baseAddr h)
    (k : Nat) :
    @Host.addrOf h k = baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) := by
  change Kraken.Executable.startAddr (@Host.exe h) +
    Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) = _
  have hs : Kraken.Executable.startAddr (@Host.exe h) = baseAddr := hload.layout_start
  rw [hs]

/-- Single-step equivalence between a pinned `X64V2CodeLoaded` host (`h.prog = code ++ roDirs`)
and NX `stepBRo` on every positive-size directive along a safe trace. -/
private theorem stepBRo_eq_host_step_of_pos_dir
    {img : RoCodeImage} {baseAddr : Int64} {h : _root_.Host}
    {code roDirs : _root_.Program}
    (hprog : h.prog = code ++ roDirs)
    (hcodeEnd : (Kraken.Executable.sizeBefore (@Host.exe h) code.length) = img.codeSize)
    (hcle : img.codeSize ≤ img.text.size)
    (hload : X64V2CodeLoaded XedKrakenDecodeRel img.toCodeImage baseAddr h)
    (hno : noBareRelLabelProg code = true)
    (hdata : isDataOnlyProg roDirs = true)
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
      exact directivesInterp_append_inert_ro h pre
        [{ directive := d, size := h.layout.size k }]
        st.data (@Host.addrOf h k) _ hpreMem
    rw [hstepEq]
    rcases hload.refines_prog with ⟨htotText, _, href⟩
    have hrefK := href k hklt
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
      -- Every `.instr` must live in `code` (`k < code.length`) because `roDirs` is data-only.
      have hkCode : k < code.length := by
        rcases Nat.lt_or_ge k code.length with hlt | hge'
        · exact hlt
        · have hpk' : (code ++ roDirs)[k]? = some (.instr ins) := hprog ▸ hpk
          rw [List.getElem?_append_right hge'] at hpk'
          have hmem : (.instr ins : _root_.Directive) ∈ roDirs := List.mem_of_getElem? hpk'
          have hdo := List.all_eq_true.mp hdata (.instr ins) hmem
          simp at hdo
      have hpkCode : code[k]? = some (.instr ins) := by
        have hpk' : (code ++ roDirs)[k]? = some (.instr ins) := hprog ▸ hpk
        rwa [List.getElem?_append_left hkCode] at hpk'
      simp only [hdk] at hrefK
      have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
        unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
      rw [← hszEq] at hrefK
      rcases hrefK with ⟨hsz1, hsz15, htailFn⟩
      let sz := h.layout.size k
      have hnoff : Kraken.Executable.sizeBefore exe (k + 1) =
          Kraken.Executable.sizeBefore exe k + sz :=
        Kraken.Executable.sizeBefore_succ exe hcProg
      have hleCode : Kraken.Executable.sizeBefore exe (k + 1) ≤ img.codeSize := by
        rw [← hcodeEnd]
        exact sizeBefore_mono_ro exe (Nat.succ_le_of_lt hkCode)
      let off := Kraken.Executable.sizeBefore exe k
      have hoffSz : off + sz ≤ img.codeSize := by omega
      have hoffLt : off < img.codeSize := by omega
      have hpcBase : st.pc = baseAddr + Int64.ofNat off :=
        hpc.trans (host_addrOf_eq_base_add_ro hload k)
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
      have hinRange : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
          st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.codeSize := by omega
      have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by omega
      have hnoIns : noBareRelLabelInstr ins = true := noBareRelLabelInstr_of_getElem? hno hpkCode
      let stop := min (off + 15) img.codeSize
      have hstop : off + sz ≤ stop := Nat.le_min.mpr ⟨by omega, hoffSz⟩
      have hstopLe : stop ≤ img.text.size := Nat.le_trans (Nat.min_le_right _ _) hcle
      have hsliceEq :
          ByteArray.mk (((img.text.extract off (off + sz)).data.toList ++
            (img.text.extract (off + sz) stop).data.toList).toArray) =
            img.text.extract off stop :=
        byteArray_extract_append_ro img.text (Nat.le_add_right off sz) hstop hstopLe
      have htail := htailFn (img.text.extract (off + sz) stop).data.toList
      have haddrEq : (h.layout.toSpec.apply h.prog).addrOf k =
          baseAddr + Int64.ofNat off := host_addrOf_eq_base_add_ro hload k
      rw [haddrEq] at htail
      dsimp only [CodeBlob.mkChecked] at htail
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
      have hleft :
          (@_root_.Directives.interp (Kraken.Executable.labels exe)
            [{ directive := .instr ins, size := sz }]
            st.data st.pc (fun pc' s' => Kraken.Effects.done ⟨s', pc'⟩)) =
            (@_root_.Instr.interp (Kraken.Executable.labels exe) ins st.data
              ⟨st.pc, st.pc + Int64.ofNat sz⟩
              (fun data' => Kraken.Effects.done ⟨data', st.pc + Int64.ofNat sz⟩)
              (fun tgt data' => Kraken.Effects.done ⟨data', tgt⟩)) := by
        simp only [_root_.Directives.interp, _root_.Directive.interp]
      have hright :
          stepBRo img baseAddr st .done =
            (@_root_.Instr.interp (decLabels dec st.pc) dec.instr st.data
              ⟨st.pc, st.pc + Int64.ofNat sz⟩
              (fun data' => Kraken.Effects.done ⟨data', st.pc + Int64.ofNat sz⟩)
              (fun tgt data' => Kraken.Effects.done ⟨data', tgt⟩)) := by
        unfold stepBRo
        dsimp only
        split
        · rw [hoffDiff]
          change (match decodeXed? (img.text.extract off stop) with
            | none => _
            | some x => match decodeToKraken x with
              | none => _
              | some dec => _) = _
          rw [hdecX]
          dsimp only
          rw [hdecK]
          dsimp only
          split
          · simp only [dirClean_of_decodeToKraken hdecK, ↓reduceIte, hlenDec]
          · rename_i hr; exact absurd hsliceLen hr
        · rename_i hr; exact absurd hinRange hr
      exact hleft.trans (hinterp'.symm.trans hright.symm)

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
          exact stepBRo_eq_host_step_of_pos_dir hprog hcodeEnd hcle hload hno hdata hs hpk hcPos
            hpc
      · have hall0 : ∀ c ∈ ds, c ∈ Kraken.Executable.program (@Host.exe h) ∧ c.size = 0 := by
          intro c hc
          refine ⟨mem_program_of_mem_directivesAtAddress hc, ?_⟩
          match hcz : c.size with
          | 0 => rfl
          | _ + 1 => exact False.elim (hex ⟨c, hc, by omega⟩)
        have hdone : _root_.Executable.step (@Host.exe h) st .done = .done st := by
          unfold _root_.Executable.step
          exact directivesInterp_inert_ro h ds st.data st.pc _ hall0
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
    img.Spec byteSemRo domOk entry abi Q := by
  refine ⟨harch, hcr, hrt, hsz63, bound, hbound, by unfold maxNativeStack; decide, hconfEx, ?_⟩
  intro baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R ⟨halign, hconf⟩
  obtain ⟨hprog, hcodeEnd, hload, spec, hfn, hcallSpec⟩ := hspecFn baseAddr halign hfit
  have hmemSep := hconf.mem_sep
  obtain ⟨m, harena, hmemEq⟩ : ∃ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m ∧
      (s.dmem =⋆ Eq m ⋆ x64Target.Entry (s.regs.get64 .rsp) ra bound ⋆
        (Eq (img.roMemAt baseAddr) ⋆ R)) := by
    obtain ⟨m1, m2, hu1, hd1, hm1, hm2⟩ := sep_iff.mp hmemSep
    obtain ⟨ma, me, hu2, hd2, hma, hme⟩ := sep_iff.mp hm1
    exact ⟨ma, hma, sep_iff.mpr ⟨m1, m2, hu1, hd1, sep_iff.mpr ⟨ma, me, hu2, hd2, rfl, hme⟩, hm2⟩⟩
  have hdisjRoM : (img.roMemAt baseAddr).inter m = ∅ := by
    have hrot : ((Eq (img.roMemAt baseAddr) ⋆ Eq m) ⋆
        (x64Target.Entry (s.regs.get64 .rsp) ra bound ⋆ R)) s.dmem :=
      sep_cast hmemEq (by ac_rfl)
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hrot
    obtain ⟨_, _, _, hdisj, rfl, rfl⟩ := sep_iff.mp hm1
    exact hdisj
  have hspSpec := hcallSpec ins hdom inBufs scrBufs hconf.matches_inputs hconf.matches_scratch m
    harena hdisjRoM
  have hargsIn := hconf.argsIn_nativeArgs hscr
  have hevHost := hfn (nativeArgs inBufs scrBufs abi.args.toList) m _ _ hspSpec s ra R
    hargsIn trivial hconf.stack_pre hmemEq
  have hlbl := (hload.entry_label_eq hent).1
  have hevHost' : Eventually (step1 (@Host.exe (hostOf baseAddr)))
      (X64ReturnPost s ra bound (Eq (img.roMemAt baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
    rw [← hlbl]
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) hevHost
    rcases hst with ⟨hpc, rets, m', ⟨outs, houts, hq⟩, hretsIn, hrest, hmemOut⟩ |
      ⟨_, _, _, _, hfalse, _⟩
    · rcases hretsIn with ⟨locs, hlocs, htrel⟩
      have hassign : x64Target.toIsa.assignRets [i64] = some (.gpr .rax, ()) := rfl
      rw [hassign] at hlocs
      have hlocsEq := Option.some.inj hlocs.symm; subst hlocsEq
      cases htrel with
      | cons hrax _ =>
        have hraxEq : x64Machine.abi.retGpr (x64Machine.abi.T.mach.data st) = _ := hrax.2
        refine ⟨hpc, hrest.1, hrest.2, ⟨outs, ?_, by rw [hraxEq]; exact hq⟩, m', hmemOut⟩
        exact ArenaReadsOuts.mono_sep (m := m') (mBig := st.data.dmem)
          (F := x64Target.Exit (s.regs.get64 .rsp) bound ⋆ (Eq (img.roMemAt baseAddr) ⋆ R))
          (sep_cast hmemOut (by ac_rfl)) houts
    · exact False.elim hfalse
  exact eventually_byteStep1Ro_of_host hprog hcodeEnd (Nat.le_trans hcr hrt) hload hno hdata
    hconf.ra_outside (fun _ hr => hr.1) hevHost'

/-! ## 5. Verified Host-Family Builder from `assembleX64RoCodeImage` -/

private theorem sizeBefore_append_dataOnly_x64
    (exe : _root_.Executable) (code roDirs : _root_.Program)
    (hprog : (Kraken.Executable.program exe).map Kraken.Sized.directive = code ++ roDirs)
    (hsize : ∀ k (hk : k < (Kraken.Executable.program exe).length),
      match (Kraken.Executable.program exe)[k].directive with
      | .label _ => (Kraken.Executable.program exe)[k].size = 0
      | .byteArray bs => (Kraken.Executable.program exe)[k].size = bs.size
      | _ => True)
    (hdata : isDataOnlyProg roDirs = true) :
    Kraken.Executable.sizeBefore exe (code.length + roDirs.length) =
      Kraken.Executable.sizeBefore exe code.length + dataOnlySize roDirs := by
  have hlen : (Kraken.Executable.program exe).length = code.length + roDirs.length := by
    have := congrArg List.length hprog
    simp only [List.length_map, List.length_append] at this
    exact this
  have haux : ∀ n ≤ roDirs.length,
      Kraken.Executable.sizeBefore exe (code.length + n) =
        Kraken.Executable.sizeBefore exe code.length + dataOnlySize (roDirs.take n) := by
    intro n hn
    induction n with
    | zero => simp [dataOnlySize]
    | succ n ih =>
      have hn' : n < roDirs.length := by omega
      have hk : code.length + n < (Kraken.Executable.program exe).length := by omega
      have hget : (Kraken.Executable.program exe)[code.length + n]? =
          some ((Kraken.Executable.program exe)[code.length + n]'hk) :=
        List.getElem?_eq_getElem hk
      rw [show code.length + (n + 1) = (code.length + n) + 1 by omega,
        Kraken.Executable.sizeBefore_succ exe hget, ih (by omega)]
      have hdEq :
          ((Kraken.Executable.program exe)[code.length + n]'hk).directive = roDirs[n]'hn' := by
        have h1 : ((Kraken.Executable.program exe).map Kraken.Sized.directive)[code.length + n]? =
            (code ++ roDirs)[code.length + n]? := congrArg (·[code.length + n]?) hprog
        rw [List.getElem?_map, hget, Option.map_some,
          List.getElem?_append_right (Nat.le_add_right _ _),
          show code.length + n - code.length = n by omega,
          List.getElem?_eq_getElem hn'] at h1
        exact Option.some.inj h1
      have hszK := hsize (code.length + n) hk
      rw [hdEq] at hszK
      have hdo := List.all_eq_true.mp hdata (roDirs[n]'hn') (List.getElem_mem hn')
      have htake : roDirs.take (n + 1) = roDirs.take n ++ [roDirs[n]'hn'] :=
        List.take_succ_eq_append_getElem hn'
      rw [htake]
      dsimp only [dataOnlySize]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      cases hd : roDirs[n]'hn' with
      | label _ =>
        rw [hd] at hszK; simp [hszK]
      | byteArray bs =>
        rw [hd] at hszK; simp [hszK]; omega
      | instr _ => rw [hd] at hdo; cases hdo
      | word _ _ => rw [hd] at hdo; cases hdo
  have hfin := haux roDirs.length (Nat.le_refl _)
  rwa [List.take_of_length_le (Nat.le_refl _)] at hfin

private theorem mapM_fnEntries_mem (imgFull : CodeImage) :
    ∀ (gs : List String) (es : List (String × Nat)),
      gs.mapM (fun g => match imgFull.entry? g with
        | some off => Except.ok (g, off)
        | none => Except.error s!"assembleX64RoCodeImage: missing entry '{g}'") = .ok es →
      ∀ e ∈ es, imgFull.entry? e.1 = some e.2
  | [], es, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; intro _ hm; cases hm
  | g :: gs, es, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hg : imgFull.entry? g with
    | none => rw [hg] at h; cases h
    | some off =>
      rw [hg] at h; dsimp only at h
      cases htl : List.mapM (m := Except String) (fun g => match imgFull.entry? g with
          | some off => Except.ok (g, off)
          | none => Except.error s!"assembleX64RoCodeImage: missing entry '{g}'") gs with
      | error _ => rw [htl] at h; cases h
      | ok tl =>
        rw [htl] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        intro e hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hg
        · exact mapM_fnEntries_mem imgFull gs tl htl e hm'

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
                split at hbuild
                · rename_i hnx
                  simp only [Except.ok.injEq] at hbuild
                  subst hbuild
                  have hok := RoImageOk.of_nxValid hnx
                  refine ⟨roDirs, imgFull, hdo, ha, rfl, rfl, hok.code_le_ro,
                    hok.ro_le_size, hok.size_lt, hsz,
                    mapM_fnEntries_mem imgFull globals fnEntries hfn,
                    fun e he => beq_iff_eq.mp (List.all_eq_true.mp hroAll e he),
                    hnx⟩
                · cases hbuild
            · have hroF : (roEntries.all fun e => imgFull.entry? e.1 == some e.2.1) = false :=
                Bool.eq_false_iff.mpr hroAll
              simp [hroF] at hbuild
          · have hszNe : (imgFull.text.size != codeSize + dataOnlySize roDirs) = true := by
              simp [hsz]
            simp [hszNe] at hbuild
      · have hdoF : isDataOnlyProg roDirs = false := Bool.eq_false_iff.mpr hdo
        simp [hdoF] at hbuild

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
  have hfitFull : baseAddr.toUInt64.toNat + imgFull.text.size < 2 ^ 64 := by
    rw [htxtEq]; exact hfit
  obtain ⟨hprog, hlay, hloadFull⟩ :=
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
    have hszDir : ∀ k (hk : k < (Kraken.Executable.program (@Host.exe h)).length),
        match (Kraken.Executable.program (@Host.exe h))[k].directive with
        | .label _ => (Kraken.Executable.program (@Host.exe h))[k].size = 0
        | .byteArray bs => (Kraken.Executable.program (@Host.exe h))[k].size = bs.size
        | _ => True := by
      intro k hk
      have hget := @Host.exe_getElem? h k
      rw [List.getElem?_eq_getElem hk] at hget
      cases hpk : h.prog[k]? with
      | none => rw [hpk] at hget; cases hget
      | some d =>
        rw [hpk] at hget; simp only [Option.map_some, Option.some.injEq] at hget
        rw [hget]; dsimp only
        cases d with
        | label _ => unfold Kraken.Layout.size; rw [hpk]
        | byteArray bs => unfold Kraken.Layout.size; rw [hpk]
        | instr _ => trivial
        | word _ _ => trivial
    have hsplit := sizeBefore_append_dataOnly_x64 (@Host.exe h) code roDirs hmapDir hszDir hdo
    have htot : imgFull.text.size =
        Kraken.Executable.sizeBefore (@Host.exe h) (code.length + roDirs.length) := by
      have hlen : h.prog.length = code.length + roDirs.length := by rw [hprog, List.length_append]
      have hrefSz := hloadFull.refines_prog.1
      change imgFull.text.size = Kraken.Executable.sizeBefore (@Host.exe h) h.prog.length at hrefSz
      rwa [hlen] at hrefSz
    change img.text.size = img.codeSize + dataOnlySize roDirs at hszSum
    rw [htxtEq] at htot
    omega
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
    entry_addr := fun e he => by
      have hmem := CodeImage.entry?_mem imgFull e.1 e.2 (hfnMem e he)
      exact hloadFull.entry_addr e hmem
  }
  have hroOk : x64Target.RoAddrOk h (img.roStateAt baseAddr) := by
    intro sym a haddr
    unfold RoCodeImage.roStateAt RoCodeImage.roEntry? at haddr
    dsimp only at haddr
    cases hfind : img.roEntries.find? (fun e => e.1 == sym) with
    | none => rw [hfind] at haddr; cases haddr
    | some e =>
      rw [hfind] at haddr; simp only [Option.map_some, Option.some.injEq] at haddr
      have hmemE : e ∈ img.roEntries := List.mem_of_find?_eq_some hfind
      have hnameEq : e.1 = sym := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      have hfullE := CodeImage.entry?_mem imgFull e.1 e.2.1 (hroMem e hmemE)
      obtain ⟨k, _, _, hlbl⟩ := hloadFull.entry_addr (e.1, e.2.1) hfullE
      rw [hnameEq] at hlbl
      change (letI := h; Labels.label! sym).toBitVec = a
      rw [hlbl, ← haddr]
      simp [Int64.toBitVec_add, Int64.toBitVec_ofNat']
  exact ⟨hprog, hdo, hcodeEnd, hloadImg, hroOk⟩

end LeanQbe.T.Amd64.Native
