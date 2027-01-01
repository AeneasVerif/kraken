module

public import LeanQbe.T.Native.ByteSemCommon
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

open Std
open Kraken (Labels)
open Kraken.X64
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Byte-Fetching Single-Step Transition `stepB` & Trace Relations -/

/-- Single-step x86-64 byte-fetching machine semantics (`stepB`).
When `st.pc` lies in `[baseAddr, baseAddr + img.text.size)`, extracts up to 15 bytes from
`img.text` at `st.pc - baseAddr`, decodes via `decodeXed?` and `decodeToKraken`, checks that the
decoded instruction lies wholly within `img.text` and satisfies `dirClean` (failing closed on any
`DF`/`MXCSR`/string op), and executes the resulting `Kraken.X64.Instr`. Decode/length/ABI failures
raise `.unimplemented`; out-of-range PCs stutter. -/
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
          if dirClean (.instr dec.instr) then
            letI : Labels := decLabels dec st.pc
            let p : Std.Rco Int64 := ⟨st.pc, st.pc + Int64.ofNat dec.len⟩
            dec.instr.interp st.data p
              (fun data' => ret ⟨data', st.pc + Int64.ofNat dec.len⟩)
              (fun tgt data' => ret ⟨data', tgt⟩)
          else
            .unimplemented s!"stepB: ABI-unsafe op at offset {off}"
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

/-- **Host-free x86-64 byte-fetching native semantics.**
Models execution directly on `img.text` via `stepB` (extracting up to 15 bytes + `292` verbatim
Intel XED blocks `decodeXed?` + `decodeToKraken` + Kraken `Instr.interp`), with no `Host` or
`X64V2CodeLoaded` pin. -/
@[expose] public def byteSem : NativeSem where
  arch := .x86_64
  mayReturn := ByteSemMayReturnCore x64Machine byteStepRel
  wp := ByteSemWpCore x64Machine byteStep1
  wp_mono := fun himpl hwp =>
    byteSem_wp_mono_core (M := x64Machine) (step1 := byteStep1) himpl hwp
  wp_sound := fun hwp hdom hmay =>
    byteSem_wp_sound_core (M := x64Machine) (step1 := byteStep1) (stepRel := byteStepRel)
      byteStepRel_sound byte_stepRel_stutter_of_ra_outside hwp hdom hmay
  wp_total := fun hwp hdom =>
    byteSem_wp_total_core (M := x64Machine) (step1 := byteStep1) (stepRel := byteStepRel)
      (fun {_ _ _ _} => byteStepRel_exists) hwp hdom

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

/-- Direct `stepB` = Kraken `Instr.interp` bridge at any loaded instruction index `k` (reused by
both `ByteSem` and `CtSem`). -/
public theorem stepB_eq_instr_interp_of_loaded_core
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : X64V2CodeLoaded XedKrakenDecodeRel img baseAddr h)
    (hno : noBareRelLabelProg h.prog = true)
    {k : Nat} {ins : Instr}
    (hpk : h.prog[k]? = some (.instr ins))
    {st : MachineState} (hpc : st.pc = @Host.addrOf h k) :
    let sz := h.layout.size k
    stepB img baseAddr st .done =
      @Instr.interp (Kraken.Executable.labels (@Host.exe h)) ins st.data
        ⟨st.pc, st.pc + Int64.ofNat sz⟩
        (fun data' => .done ⟨data', st.pc + Int64.ofNat sz⟩)
        (fun tgt data' => .done ⟨data', tgt⟩) := by
  let exe := @Host.exe h
  have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
  have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
  rcases hload.refines_prog with ⟨htotText, _, href⟩
  have hprogLen : (Kraken.Executable.program exe).length = h.prog.length := by
    simp [exe, Host.exe, Kraken.Layout.apply]
  have htotSize : Kraken.Executable.sizeBefore exe (Kraken.Executable.program exe).length =
      img.text.size := by rw [hprogLen]; exact htotText.symm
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
  obtain ⟨hoffSz, hpcBase, hpcNat, hlo, hhi⟩ := instr_pc_bounds_of_size
    hload.layout_start hload.fits_addr htotSize hcProg (by omega) hpc
  have hinRange : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := by omega
  have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by omega
  have hnoIns : noBareRelLabelInstr ins = true := noBareRelLabelInstr_of_getElem? hno hpk
  let stop := min (off + 15) img.text.size
  have hstop : off + sz ≤ stop := Nat.le_min.mpr ⟨by omega, hoffSz⟩
  have hsliceEq :=
    byteArray_extract_append img.text (Nat.le_add_right off sz) hstop (Nat.min_le_right _ _)
  have htail := htailFn (img.text.extract (off + sz) stop).data.toList
  have haddrEq : (h.layout.toSpec.apply h.prog).addrOf k = baseAddr + Int64.ofNat off := by
    change h.layout.start + Int64.ofNat off = _; rw [hload.layout_start]
  rw [haddrEq] at htail; dsimp only [CodeBlob.mkChecked] at htail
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
  have hright :
      stepB img baseAddr st .done =
        (@Instr.interp (decLabels dec st.pc) dec.instr st.data
          ⟨st.pc, st.pc + Int64.ofNat sz⟩
          (fun data' => Kraken.Effects.done ⟨data', st.pc + Int64.ofNat sz⟩)
          (fun tgt data' => Kraken.Effects.done ⟨data', tgt⟩)) := by
    unfold stepB; dsimp only
    split
    · rw [hoffDiff]
      change (match decodeXed? (img.text.extract off stop) with
        | none => _ | some x => match decodeToKraken x with | none => _ | some dec => _) = _
      rw [hdecX]; dsimp only; rw [hdecK]; dsimp only
      split
      · simp only [dirClean_of_decodeToKraken hdecK, ↓reduceIte, hlenDec]
      · rename_i hr; exact absurd hsliceLen hr
    · rename_i hr; exact absurd hinRange hr
  exact hright.trans hinterp'

/-! ## 4. Simulation & PR-12 / PR-17 Bridge Theorems -/

private noncomputable abbrev x64ByteSemOps : ByteSemOps Instr ConstExpr Effects where
  mach := x64Machine
  CodeLoaded := X64V2CodeLoaded XedKrakenDecodeRel
  ProgClean := fun p => noBareRelLabelProg p = true
  byteSem := byteSem
  stepBDone := fun img baseAddr st => stepB img baseAddr st .done
  doneEff := Kraken.Effects.done
  effAll := fun e P => Kraken.Effects.All P e
  effReach := x64EffectsReach
  progOf := @Host.prog
  layoutOf := @Host.layout
  exeOf := @Host.exe
  interpOf := fun h => @Directives.interp (Kraken.Executable.labels (@Host.exe h))

private theorem x64ByteSemBridge : ByteSemBridge x64ByteSemOps where
  hLoaded := x64LoadedOk XedKrakenDecodeRel
  hDoneMk := fun _ => rfl
  hStep1 := fun _ _ _ => rfl
  hStepRel := fun _ _ _ => rfl
  hallDone := fun _ _ h => h
  hExeGetElem := fun h k => @Host.exe_getElem? h k
  hLoadTextSize := fun hload => by
    have hlen : (Kraken.Executable.program (@Host.exe _)).length = (Host.prog).length := by
      simp [Host.exe, Kraken.Layout.apply]
    rw [hlen]; exact hload.refines_prog.1.symm
  hLoadStart := fun hload => hload.layout_start
  hLoadFits := fun hload => hload.fits_addr
  hPcIff := fun _ _ => Iff.rfl
  hByteStepRelStutter := fun hra => byte_stepRel_stutter_of_ra_outside hra
  hBaseOfByteSteps := fun _ _ _ _ _ => trivial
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
  hNoPseudo := fun hload => hload.refines_prog.noPseudo _
  hStepBDoneRa := @fun _ _ _ hra _ hpc => stepB_done_of_ra_outside hra hpc
  hStepInstr := fun _ hload _ hno hpk hpc => by
    dsimp only [ByteSemOps.stepOne, Directives.interp, Directive.interp]
    exact (stepB_eq_instr_interp_of_loaded_core hload hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ =>
    ⟨fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base _ => hw base⟩,
     fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base => hw base trivial⟩⟩
  hByteArch := rfl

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
    img.Spec byteSem dom fn abi post :=
  x64ByteSemBridge.spec_byteSem_of_pinned (hostOf := hostOf) hsz hnoRel hspec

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
    img.Returns (x64V2HostNativeSem XedKrakenDecodeRel hostOf maxNativeStack) fn abi ins obs :=
  x64ByteSemBridge.returns_pinned_of_byteSem (hostOf := hostOf) hspec hdom hnoRel hret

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
    img.Returns byteSem fn abi ins obs :=
  x64ByteSemBridge.returns_byteSem_of_pinned (fun _ => trivial) (hostOf := hostOf)
    hspec hsz hdom hnoRel hret

end LeanQbe.T.Amd64.Native
