module

public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Native.ByteSemInterp
public import LeanQbe.T.Amd64.AsmV2.NativeBridge

/-!
# x86-64 Byte-Fetching Semantics (`stepB` & `byteSem : NativeSem`)

Host-free, pure x86-64 native execution semantics where executable code lives in `[base, base +
img.text.size)` and each step:
1. Extracts up to `15` bytes starting at `pc - base` from `img.text`.
2. Decodes via the `292` verbatim Intel XED blocks (`decodeXed?`) and `decodeToKraken`.
3. Executes the decoded instruction under Kraken x86-64 semantics (`Instr.interp`).

Proves decode/execution equivalence against `X64V2CodeLoaded XedKrakenDecodeRel` hosts and exports:
- `spec_byteSem_of_pinned`: lifts `img.Spec (x64V2HostNativeSem XedKrakenDecodeRel hostOf _)` to
  `img.Spec byteSem`.
- `realize_byteSem`: lifts `Realization (x64V2HostNativeSem XedKrakenDecodeRel hostOf _) U` to
  `Realization byteSem U`.
- `returns_pinned_of_byteSem`: reflects `img.Returns byteSem` traces back into
  `img.Returns (x64V2HostNativeSem XedKrakenDecodeRel hostOf _)`.
- `returns_byteSem_of_pinned`: lifts `img.Returns (x64V2HostNativeSem XedKrakenDecodeRel hostOf _)`
  traces into `img.Returns byteSem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Kraken
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Byte-Fetching Single-Step Transition `stepB` & Trace Relations -/

/-- Single-step x86-64 byte-fetching machine semantics (`stepB`).
When `st.pc` lies in `[baseAddr, baseAddr + img.text.size)`, extracts up to 15 bytes from
`img.text` at `st.pc - baseAddr`, decodes via `decodeXed?` and `decodeToKraken`, checks that the
decoded instruction lies wholly within `img.text`, and executes the resulting `Kraken.X64.Instr`.
Decode/length failures raise `.unimplemented`; out-of-range PCs stutter. -/
@[expose] public def stepB (img : CodeImage) (baseAddr : Int64) (st : MachineState)
    (ret : MachineState → Effects) : Effects :=
  let pcNat := st.pc.toUInt64.toNat
  let baseNat := baseAddr.toUInt64.toNat
  if _ : baseNat ≤ pcNat ∧ pcNat < baseNat + img.text.size then
    let off := pcNat - baseNat
    let slice := img.text.extract off (min (off + 15) img.text.size)
    match decodeXed? slice with
    | none => .unimplemented s!"stepB: undecodable bytes at offset {off}"
    | some x =>
      match decodeToKraken x with
      | none => .unimplemented s!"stepB: unsupported op at offset {off}"
      | some dec =>
        if _ : 1 ≤ dec.len ∧ dec.len ≤ slice.size then
          letI : Labels := decLabels dec st.pc
          let p : Std.Rco Int64 := ⟨st.pc, st.pc + Int64.ofNat dec.len⟩
          dec.instr.interp st.data p
            (fun data' => ret ⟨data', st.pc + Int64.ofNat dec.len⟩)
            (fun tgt data' => ret ⟨data', tgt⟩)
        else
          .unimplemented s!"stepB: invalid instruction length {dec.len} at offset {off}"
  else
    ret st

/-- Omnisemantic weakest-precondition step dual to `stepB`. -/
@[expose] public def byteStep1 (img : CodeImage) (baseAddr : Int64) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  (stepB img baseAddr st .done).All post

/-- Operational single-step relation dual to `byteStep1`. -/
@[expose] public def byteStepRel (img : CodeImage) (baseAddr : Int64)
    (st st' : MachineState) : Prop :=
  x64EffectsReach st' (stepB img baseAddr st .done)

public theorem byteStepRel_sound {img : CodeImage} {baseAddr : Int64} {st st' : MachineState}
    {P : MachineState → Prop} (hstep : byteStep1 img baseAddr st P)
    (hr : byteStepRel img baseAddr st st') : P st' :=
  x64EffectsReach_sound (stepB img baseAddr st .done) hstep hr

public theorem byteStepRel_exists {img : CodeImage} {baseAddr : Int64} {st : MachineState}
    {P : MachineState → Prop} (hstep : byteStep1 img baseAddr st P) :
    ∃ st', byteStepRel img baseAddr st st' ∧ P st' :=
  x64EffectsReach_exists (stepB img baseAddr st .done) hstep

/-- Multi-step operational trace relation (`byteStepRel*`) under `stepB`. -/
public inductive ByteSteps (img : CodeImage) (baseAddr : Int64) :
    MachineState → MachineState → Prop where
  | refl (st : MachineState) : ByteSteps img baseAddr st st
  | step {st st₁ st₂ : MachineState} :
      byteStepRel img baseAddr st st₁ → ByteSteps img baseAddr st₁ st₂ →
      ByteSteps img baseAddr st st₂

public theorem byte_eventually_exists_steps {img : CodeImage} {baseAddr : Int64}
    {P : MachineState → Prop} {st₀ : MachineState}
    (hev : Eventually (byteStep1 img baseAddr) P st₀) :
    ∃ st', ByteSteps img baseAddr st₀ st' ∧ P st' := by
  induction hev with
  | done s hp => exact ⟨s, .refl s, hp⟩
  | step s _ hs _ ih =>
    obtain ⟨m, hr, hmid⟩ := byteStepRel_exists hs
    obtain ⟨st', hsteps, hp⟩ := ih m hmid
    exact ⟨st', .step hr hsteps, hp⟩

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
  simp [x64EffectsReach]

private theorem byteSteps_stutter_of_pc_eq {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st st' : MachineState}
    (hsteps : ByteSteps img baseAddr st st') (hpc : st.pc = ra) : st' = st := by
  induction hsteps with
  | refl _ => rfl
  | step hs _ ih =>
    have heq := (byte_stepRel_stutter_of_ra_outside hra _ _ hpc).mp hs
    subst heq; exact ih hpc

public theorem byte_eventually_sound_at_ra {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {P : MachineState → Prop}
    {st₀ st' : MachineState}
    (hev : Eventually (byteStep1 img baseAddr) (fun st => st.pc = ra ∧ P st) st₀)
    (hsteps : ByteSteps img baseAddr st₀ st') (hpc : st'.pc = ra) : P st' := by
  induction hev with
  | done s hp =>
    have heq := byteSteps_stutter_of_pc_eq hra hsteps hp.1
    rw [heq]; exact hp.2
  | step _ _ hs _ ih =>
    cases hsteps with
    | refl =>
      have hstut := (byte_stepRel_stutter_of_ra_outside hra st' st' hpc).mpr rfl
      exact ih st' (byteStepRel_sound hs hstut) (.refl st')
    | step hsr hrest => exact ih _ (byteStepRel_sound hs hsr) hrest

/-! ## 2. Closed Host-Free Byte-Fetching Semantics `byteSem : NativeSem` -/

/-- **Host-free x86-64 byte-fetching native semantics.**
Models execution directly on `img.text` via `stepB` (extracting up to 15 bytes + `292` verbatim
Intel XED blocks `decodeXed?` + `decodeToKraken` + Kraken `Instr.interp`), with no `Host` or
`X64V2CodeLoaded` pin. -/
@[expose] public def byteSem : NativeSem where
  arch := .x86_64
  mayReturn := fun img entry abi ins obs =>
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.text.size < 2 ^ 63 ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
      ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = obs.rc ∧
      ArenaReadsOuts st'.data.dmem scrBufs abi.outs obs.outs
  wp := fun img entry abi domOk Q =>
    img.text.size < 2 ^ 63 ∧
    ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
      X64V2HostConfEx img entry abi domOk maxNativeStack ∧
      (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
        ∀ off, img.entry? entry = some off → off < img.text.size →
          ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
            X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R →
            Eventually (byteStep1 img baseAddr)
              (X64ReturnPost s ra bound R scrBufs abi.outs (Q ins))
              ⟨s, baseAddr + Int64.ofNat off⟩)
  wp_mono := by
    intro img entry abi domOk P Q himpl ⟨hsz, bound, hle, hM, hconfEx, hwp⟩
    refine ⟨hsz, bound, hle, hM, hconfEx,
      fun baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
    exact eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hp⟩, hmem⟩ =>
        ⟨hpc, hcal, hsp, ⟨outs, houts, himpl ins _ hdom hp⟩, hmem⟩)
      (hwp baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf)
  wp_sound := by
    intro img entry abi domOk Q ins obs ⟨_, bound, hle, hM, _, hwp⟩ hdom hmay
    rcases hmay with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hfit, _, hent, hoff, hconfMax, hsteps, hpc, hrc, houtsObs⟩
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    have hev : Eventually (byteStep1 img baseAddr)
        (fun st => st.pc = ra ∧
          ∃ outs : NativeOutputs,
            ArenaReadsOuts st.data.dmem scrBufs abi.outs outs ∧
            Q ins ⟨st.data.regs.get64 .rax, outs⟩)
        ⟨s, baseAddr + Int64.ofNat off⟩ :=
      eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
        (hwp baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨outs', houts', hq⟩ := byte_eventually_sound_at_ra hconfMax.ra_outside hev hsteps hpc
    have houtsEq : outs' = obs.outs := houts'.unique houtsObs
    rcases obs with ⟨rc, outs⟩
    dsimp only at hrc houtsEq
    rw [hrc, houtsEq] at hq
    exact hq
  wp_total := by
    intro img entry abi domOk Q ins ⟨hsz, bound, hle, hM, hconfEx, hwp⟩ hdom
    obtain ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hent, hoff, hconfMax⟩ :=
      hconfEx ins hdom
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    obtain ⟨st', hsteps, hpost⟩ := byte_eventually_exists_steps
      (hwp baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨hpc, _, _, ⟨outs, houts, _⟩, _⟩ := hpost
    exact ⟨⟨st'.data.regs.get64 .rax, outs⟩,
      baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hsz, hent, hoff, hconfMax, hsteps, hpc, rfl, houts⟩

public theorem byteSem_arch : byteSem.arch = .x86_64 := rfl

public theorem byteSem_mayReturn_iff (img : CodeImage) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (obs : NativeObs) :
    byteSem.mayReturn img entry abi ins obs ↔
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        img.text.size < 2 ^ 63 ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
        ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
        st'.pc = ra ∧ st'.data.regs.get64 .rax = obs.rc ∧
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

private theorem int64_add_ofNat_zero (x : Int64) : x + Int64.ofNat 0 = x := by
  exact congrArg Int64.ofBitVec (by simp : (x + Int64.ofNat 0).toBitVec = x.toBitVec)

private theorem byteArray_extract_append (b : ByteArray) {a m c : Nat}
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

private theorem directivesInterp_append_inert_of_size_zero (h : _root_.Host) :
    ∀ (l₁ l₂ : List (Kraken.Sized _root_.Directive)) (data : MachineData) (pc : Int64)
      (ret : Int64 → MachineData → Effects),
      (∀ c ∈ l₁, c ∈ Kraken.Executable.program (@Host.exe h) ∧ c.size = 0) →
      (@_root_.Directives.interp (_root_.Executable.labels (@Host.exe h)) (l₁ ++ l₂) data pc ret) =
        (@_root_.Directives.interp (_root_.Executable.labels (@Host.exe h)) l₂ data pc ret)
  | [], _, _, _, _, _ => rfl
  | c :: ds, l₂, data, pc, ret, hall => by
    have ⟨hcMem, hcSz⟩ := hall c List.mem_cons_self
    obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hcMem
    have hk' := @Host.exe_getElem? h k
    rw [List.getElem?_eq_getElem hk, hkc] at hk'
    cases hpk : h.prog[k]? with
    | none => rw [hpk] at hk'; cases hk'
    | some d =>
      rw [hpk] at hk'
      simp only [Option.map_some, Option.some.injEq] at hk'
      have hcd : c.directive = d := by rw [hk']
      have hlsz : h.layout.size k = 0 := by rw [hk'] at hcSz; exact hcSz
      have hinert := @inert_of_size_zero h.prog h.layout
        (_root_.Executable.labels (@Host.exe h)) k d
        hpk hlsz data ⟨pc, pc + Int64.ofNat c.size⟩
        (fun s' => @_root_.Directives.interp (_root_.Executable.labels (@Host.exe h)) (ds ++ l₂) s'
          (pc + Int64.ofNat c.size) ret) ret
      dsimp only [List.cons_append, _root_.Directives.interp]
      rw [hcd, hinert, hcSz, int64_add_ofNat_zero]
      exact directivesInterp_append_inert_of_size_zero h ds l₂ data pc ret
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem directivesInterp_inert_of_size_zero (h : _root_.Host)
    (ds : List (Kraken.Sized _root_.Directive)) (data : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects)
    (hall : ∀ c ∈ ds, c ∈ Kraken.Executable.program (@Host.exe h) ∧ c.size = 0) :
    (@_root_.Directives.interp (_root_.Executable.labels (@Host.exe h)) ds data pc ret) =
      ret pc data := by
  have h1 := directivesInterp_append_inert_of_size_zero h ds [] data pc ret hall
  simpa only [List.append_nil, _root_.Directives.interp] using h1

private theorem eventually_host_pc_eq_of_step_done {e : _root_.Executable}
    {ra : Int64} {P : MachineState → Prop} (hP : ∀ st, P st → st.pc = ra) :
    ∀ {st : MachineState}, Eventually (step1 e) P st →
      _root_.Executable.step e st .done = .done st → st.pc = ra
  | _, .done _ hp, _ => hP _ hp
  | st, .step _ Q hs hcont, hdone => by
    have hq : Q st := by
      change (_root_.Executable.step e st .done).All Q at hs
      rw [hdone] at hs
      exact hs
    exact eventually_host_pc_eq_of_step_done hP (hcont st hq) hdone

private theorem host_addrOf_eq_base_add
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr} {img : CodeImage}
    {baseAddr : Int64} {h : _root_.Host} (hload : X64V2CodeLoaded DecodeRel img baseAddr h)
    (k : Nat) :
    @Host.addrOf h k = baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) := by
  change Kraken.Executable.startAddr (@Host.exe h) +
    Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) = _
  have hs : Kraken.Executable.startAddr (@Host.exe h) = baseAddr := hload.layout_start
  rw [hs]

private theorem mem_takeWhile_pred {α : Type _} (p : α → Bool) {xs : List α} {x : α}
    (hx : x ∈ xs.takeWhile p) : p x = true ∧ x ∈ xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.takeWhile_cons] at hx
    cases hp : p y <;> rw [hp] at hx
    · simp at hx
    · simp only [↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨hp, List.mem_cons_self⟩
      · obtain ⟨hpx, hmem⟩ := ih hx
        exact ⟨hpx, List.mem_cons_of_mem _ hmem⟩

private theorem mem_dropWhile_mem {α : Type _} (p : α → Bool) {xs : List α} {x : α}
    (hx : x ∈ xs.dropWhile p) : x ∈ xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.dropWhile_cons] at hx
    cases hp : p y <;> rw [hp] at hx
    · exact hx
    · exact List.mem_cons_of_mem _ (ih hx)

private theorem mem_program_of_mem_directivesAtAddress
    {exe : Kraken.Executable _root_.Instr ConstExpr} {pc : Int64}
    {c : Kraken.Sized _root_.Directive}
    (hc : c ∈ Kraken.Executable.directivesAtAddress exe pc) :
    c ∈ Kraken.Executable.program exe := by
  obtain ⟨x, hxTake, rfl⟩ := List.mem_map.mp hc
  obtain ⟨_, hxDrop⟩ := mem_takeWhile_pred _ hxTake
  have hxIn := mem_dropWhile_mem _ hxDrop
  obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hxIn
  have hget := Kraken.Executable.getElem?_withAddresses_eq exe k
  rw [List.getElem?_eq_getElem hk, hxk] at hget
  cases hpk : (Kraken.Executable.program exe)[k]? with
  | none => rw [hpk] at hget; cases hget
  | some c' =>
    rw [hpk] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    have hsz : x.toSized = c' := congrArg (·.toSized) hget
    rw [hsz]
    exact List.mem_of_getElem? hpk

private theorem stepB_eq_host_step_of_pos_dir
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : X64V2CodeLoaded XedKrakenDecodeRel img baseAddr h)
    (hno : noBareRelLabelProg h.prog = true)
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
    rcases hload.refines_prog with ⟨htotText, _, href⟩
    have hprogLen : (Kraken.Executable.program exe).length = h.prog.length := by
      simp [exe, Host.exe, Kraken.Layout.apply]
    have htotSize : Kraken.Executable.sizeBefore exe h.prog.length = img.text.size :=
      htotText.symm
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
      rw [← hszEq] at hrefK
      rcases hrefK with ⟨hsz1, hsz15, htailFn⟩
      let sz := h.layout.size k
      have hnoff : Kraken.Executable.sizeBefore exe (k + 1) =
          Kraken.Executable.sizeBefore exe k + sz := by
        have hsu := Kraken.Executable.sizeBefore_succ exe hcProg
        exact hsu
      have hleTot : Kraken.Executable.sizeBefore exe (k + 1) ≤ img.text.size := by
        rw [← htotSize, ← hprogLen]; exact Kraken.Executable.sizeBefore_le_total exe (k + 1)
      let off := Kraken.Executable.sizeBefore exe k
      have hoffSz : off + sz ≤ img.text.size := by omega
      have hoffLt : off < img.text.size := by omega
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
          st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := by omega
      have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by omega
      have hnoIns : noBareRelLabelInstr ins = true := noBareRelLabelInstr_of_getElem? hno hpk
      let stop := min (off + 15) img.text.size
      have hstop : off + sz ≤ stop := Nat.le_min.mpr ⟨by omega, hoffSz⟩
      have hstopLe : stop ≤ img.text.size := Nat.min_le_right _ _
      have hsliceEq :
          ByteArray.mk (((img.text.extract off (off + sz)).data.toList ++
            (img.text.extract (off + sz) stop).data.toList).toArray) =
            img.text.extract off stop :=
        byteArray_extract_append img.text (Nat.le_add_right off sz) hstop hstopLe
      have htail := htailFn (img.text.extract (off + sz) stop).data.toList
      have haddrEq : (h.layout.toSpec.apply h.prog).addrOf k =
          baseAddr + Int64.ofNat off := host_addrOf_eq_base_add hload k
      rw [haddrEq] at htail
      dsimp only [CodeBlob.mkChecked] at htail
      change XedKrakenDecodeRel
        ((img.text.extract off (off + sz)).data.toList ++
          (img.text.extract (off + sz) stop).data.toList)
        sz ins (baseAddr + Int64.ofNat off) (x64LabelsOf exe) at htail
      obtain ⟨x, dec, hdecX, hdecK, hlenDec, hinterp⟩ :=
        decodeToKraken_of_decodeRel (_root_.Executable.labels exe) hnoIns htail
      rw [hsliceEq] at hdecX
      have hsliceLen : 1 ≤ dec.len ∧ dec.len ≤ (img.text.extract off stop).size := by
        rw [ByteArray.size_extract]; omega
      have hinterp' := hinterp st.data
        (fun data' => Effects.done ⟨data', st.pc + Int64.ofNat sz⟩)
        (fun tgt data' => Effects.done ⟨data', tgt⟩)
      rw [← hpcBase] at hinterp'
      have hleft :
          (@_root_.Directives.interp (_root_.Executable.labels exe)
            [{ directive := .instr ins, size := sz }]
            st.data st.pc (fun pc' s' => Effects.done ⟨s', pc'⟩)) =
            (@_root_.Instr.interp (_root_.Executable.labels exe) ins st.data
              ⟨st.pc, st.pc + Int64.ofNat sz⟩
              (fun data' => Effects.done ⟨data', st.pc + Int64.ofNat sz⟩)
              (fun tgt data' => Effects.done ⟨data', tgt⟩)) := by
        simp only [_root_.Directives.interp, _root_.Directive.interp]
      have hright :
          stepB img baseAddr st .done =
            (@_root_.Instr.interp (decLabels dec st.pc) dec.instr st.data
              ⟨st.pc, st.pc + Int64.ofNat sz⟩
              (fun data' => Effects.done ⟨data', st.pc + Int64.ofNat sz⟩)
              (fun tgt data' => Effects.done ⟨data', tgt⟩)) := by
        unfold stepB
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
          · rw [hlenDec]
          · rename_i hr; exact absurd hsliceLen hr
        · rename_i hr; exact absurd hinRange hr
      exact hleft.trans (hinterp'.symm.trans hright.symm)

private theorem stepB_eq_host_step_of_eventually
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    (hload : X64V2CodeLoaded XedKrakenDecodeRel img baseAddr h)
    (hno : noBareRelLabelProg h.prog = true)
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
    have hdone : _root_.Executable.step exe st .done = .done st := by
      unfold _root_.Executable.step
      exact directivesInterp_inert_of_size_zero h ds st.data st.pc _ hmem
    have hpcRa : st.pc = ra := eventually_host_pc_eq_of_step_done hP hev hdone
    rw [hdone, stepB_done_of_ra_outside hra hpcRa]
  · have hex : ∃ c ∈ ds, 0 < c.size := by
      by_cases hne : ∃ c ∈ ds, 0 < c.size
      · exact hne
      · exact False.elim (hall0 fun c hc => Nat.eq_zero_of_not_pos fun hpos => hne ⟨c, hc, hpos⟩)
    obtain ⟨c, hcDs, hcPos⟩ := hex
    obtain ⟨x, hxTake, hxc⟩ := List.mem_map.mp hcDs
    obtain ⟨hxPred, hxDrop⟩ := mem_takeWhile_pred
      (fun (a : Kraken.Addressable _root_.Directive) => decide (a.addr = st.pc)) hxTake
    have hxAddr : x.addr = st.pc := of_decide_eq_true hxPred
    have hxIn : x ∈ Kraken.Executable.withAddresses exe := mem_dropWhile_mem _ hxDrop
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hxIn
    have hget := Kraken.Executable.getElem?_withAddresses_eq exe k
    rw [List.getElem?_eq_getElem hk, hxk] at hget
    cases hpk : (Kraken.Executable.program exe)[k]? with
    | none => rw [hpk] at hget; cases hget
    | some c' =>
      rw [hpk] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      have hcc' : c' = c := by
        have hxsized : x.toSized = c' := congrArg (·.toSized) hget
        exact hxsized.symm.trans hxc
      subst hcc'
      have haddr : st.pc = @Host.addrOf h k := by
        have hxaddr : x.addr = @Host.addrOf h k := congrArg (·.addr) hget
        exact hxAddr.symm.trans hxaddr
      cases hev with
      | done _ hp =>
        have hprogLen : (Kraken.Executable.program exe).length = h.prog.length := by
          simp [exe, Host.exe, Kraken.Layout.apply]
        have htot : Kraken.Executable.sizeBefore exe (Kraken.Executable.program exe).length =
            img.text.size := by
          rw [hprogLen]; exact hload.refines_prog.1.symm
        have hsu : Kraken.Executable.sizeBefore exe (k + 1) =
            Kraken.Executable.sizeBefore exe k + c'.size :=
          Kraken.Executable.sizeBefore_succ exe hpk
        have hle1 : Kraken.Executable.sizeBefore exe (k + 1) ≤ img.text.size := by
          rw [← htot]; exact Kraken.Executable.sizeBefore_le_total exe (k + 1)
        have hlt : Kraken.Executable.sizeBefore exe k < img.text.size := by omega
        have hfit := hload.fits_addr
        have hnat : st.pc.toUInt64.toNat =
            baseAddr.toUInt64.toNat + Kraken.Executable.sizeBefore exe k := by
          rw [haddr, host_addrOf_eq_base_add hload k]
          have h1 : (baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k)).toBitVec.toNat =
              (baseAddr.toBitVec.toNat +
                (Int64.ofNat (Kraken.Executable.sizeBefore exe k)).toBitVec.toNat) % 2 ^ 64 := by
            simp [Int64.toBitVec_add, BitVec.toNat_add]
          change (baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k)).toBitVec.toNat = _
          rw [h1, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
          have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
          omega
        have hpRa : st.pc = ra := hP _ hp
        rw [hpRa] at hnat
        rcases hra with hltRa | hgtRa <;> omega
      | step _ _ hs _ =>
        exact stepB_eq_host_step_of_pos_dir hload hno hs hpk hcPos haddr

/-! ## 4. Simulation & PR-12 / PR-17 Bridge Theorems -/

private theorem eventually_byte_of_eventually_host
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    (hload : X64V2CodeLoaded XedKrakenDecodeRel img baseAddr h)
    (hno : noBareRelLabelProg h.prog = true)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} (hP : ∀ st, P st → st.pc = ra)
    {st₀ : MachineState} (hev : Eventually (step1 (@Host.exe h)) P st₀) :
    Eventually (byteStep1 img baseAddr) P st₀ := by
  induction hev with
  | done s hp => exact .done s hp
  | step s Q hs hcont ih =>
    have heq := stepB_eq_host_step_of_eventually hload hno hra hP (.step s Q hs hcont)
    have hs' : byteStep1 img baseAddr s Q := by
      unfold byteStep1
      rw [← heq]
      exact hs
    exact .step s Q hs' (fun st₁ hq => ih st₁ hq)

private theorem x64Steps_of_byteSteps
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    (hload : X64V2CodeLoaded XedKrakenDecodeRel img baseAddr h)
    (hno : noBareRelLabelProg h.prog = true)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} (hP : ∀ st, P st → st.pc = ra)
    {st₀ st' : MachineState}
    (hbsteps : ByteSteps img baseAddr st₀ st')
    (hev : Eventually (step1 (@Host.exe h)) P st₀) :
    X64Steps h st₀ st' := by
  induction hbsteps with
  | refl s => exact .refl s
  | @step s st₁ st₂ hb hrest ih =>
    have heq := stepB_eq_host_step_of_eventually hload hno hra hP hev
    have hrel : x64StepRel (@Host.exe h) s st₁ := by
      unfold x64StepRel
      rw [heq]
      exact hb
    have hev₁ : Eventually (step1 (@Host.exe h)) P st₁ := by
      cases hev with
      | done _ hp =>
        have hstut := (byte_stepRel_stutter_of_ra_outside hra _ _ (hP _ hp)).mp hb
        subst hstut
        exact .done _ hp
      | step _ Q hs hcont =>
        exact hcont st₁ (x64StepRel_sound hs hrel)
    exact .step hrel (ih hev₁)

private theorem byteSteps_of_x64Steps
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    (hload : X64V2CodeLoaded XedKrakenDecodeRel img baseAddr h)
    (hno : noBareRelLabelProg h.prog = true)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} (hP : ∀ st, P st → st.pc = ra)
    {st₀ st' : MachineState}
    (hsteps : X64Steps h st₀ st')
    (hev : Eventually (step1 (@Host.exe h)) P st₀) :
    ByteSteps img baseAddr st₀ st' := by
  induction hsteps with
  | refl s => exact .refl s
  | @step s st₁ st₂ hrel hrest ih =>
    have heq := stepB_eq_host_step_of_eventually hload hno hra hP hev
    have hb : byteStepRel img baseAddr s st₁ := by
      unfold byteStepRel
      rw [← heq]
      exact hrel
    have hev₁ : Eventually (step1 (@Host.exe h)) P st₁ := by
      cases hev with
      | done _ hp =>
        have hstut := (x64_stepRel_stutter_of_ra_outside hload hra _ _ (hP _ hp)).mp hrel
        subst hstut
        exact .done _ hp
      | step _ Q hs hcont =>
        exact hcont st₁ (x64StepRel_sound hs hrel)
    exact .step hb (ih hev₁)

/-- **PR-12 / PR-17 Specification Bridge (`<= std3`):** any `CodeImage.Spec` under
`x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack` on an image with `< 2^63` text bytes
whose host programs satisfy `noBareRelLabelProg` lifts unconditionally to the host-free
byte-fetching semantics `byteSem`. -/
public theorem spec_byteSem_of_pinned {hostOf : Int64 → _root_.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    (hsz : img.text.size < 2 ^ 63)
    (hnoRel : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noBareRelLabelProg (hostOf baseAddr).prog = true)
    (hspec : img.Spec (x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack)
      dom fn abi post) :
    img.Spec byteSem dom fn abi post := by
  refine CodeImage.Spec.mono_sem
    (sem₁ := x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack) (sem₂ := byteSem)
    rfl ?_ hspec
  intro Q ⟨bound, hle, hM, hconfEx, hwp⟩
  refine ⟨hsz, bound, hle, hM, hconfEx,
    fun baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
  obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
  have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R hconf
  exact eventually_byte_of_eventually_host hload (hnoRel baseAddr hfit) hconf.ra_outside
    (fun st hpost => hpost.1) hev

/-- **Realization Wrapper (`<= std3`):** lifts any host-pinned `Realization` to a host-free
`Realization byteSem U`. -/
@[expose] public def realize_byteSem {U : QbeUnit} {hostOf : Int64 → _root_.Host}
    (R : Realization (x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack) U)
    (hsz : R.image.text.size < 2 ^ 63)
    (hnoRel : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + R.image.text.size < 2 ^ 64 →
      noBareRelLabelProg (hostOf baseAddr).prog = true) :
    Realization byteSem U where
  image := R.image
  exports := R.exports
  lift := fun hfn hcall => spec_byteSem_of_pinned hsz hnoRel (R.lift hfn hcall)

/-- **PR-17 Operational Reflection (`<= std3`):** any operational `byteSem` run on a domain-valid
input (`dom ins = true`) of a pinned specification whose host programs satisfy `noBareRelLabelProg`
reflects back into a pinned `X64Steps` run under
`x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack`. -/
public theorem returns_pinned_of_byteSem {hostOf : Int64 → _root_.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.Spec (x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack)
      dom fn abi post)
    (hdom : dom ins = true)
    (hnoRel : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noBareRelLabelProg (hostOf baseAddr).prog = true)
    (hret : img.Returns byteSem fn abi ins obs) :
    img.Returns (x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack) fn abi ins obs := by
  rcases hret with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, _, hent, hoff, hconfMax, hbsteps, hpc, hrax, houts⟩
  rcases hspec.2.2 with ⟨bound, hle, hM, _, hwp⟩
  obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
  obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
  have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf
  have hsteps := x64Steps_of_byteSteps hload (hnoRel baseAddr hfit) hconfMax.ra_outside
    (fun st hpost => hpost.1) hbsteps hev
  exact ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrax, houts⟩

/-- **PR-17 Operational Lifting (`<= std3`):** any operational
`x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack` run on a domain-valid input lifts to
a host-free `byteSem` run. -/
public theorem returns_byteSem_of_pinned {hostOf : Int64 → _root_.Host} {img : CodeImage}
    {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {post : NativePost}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.Spec (x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack)
      dom fn abi post)
    (hsz : img.text.size < 2 ^ 63)
    (hdom : dom ins = true)
    (hnoRel : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noBareRelLabelProg (hostOf baseAddr).prog = true)
    (hret : img.Returns (x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack)
      fn abi ins obs) :
    img.Returns byteSem fn abi ins obs := by
  rcases hret with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrax, houts⟩
  rcases hspec.2.2 with ⟨bound, hle, hM, _, hwp⟩
  obtain ⟨_, hcall⟩ := hwp baseAddr hfit
  obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
  have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf
  have hbsteps := byteSteps_of_x64Steps hload (hnoRel baseAddr hfit) hconfMax.ra_outside
    (fun st hpost => hpost.1) hsteps hev
  exact ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hsz, hent, hoff, hconfMax, hbsteps, hpc, hrax, houts⟩

end LeanQbe.T.Amd64.Native
