module

public import LeanQbe.T.Native.CtTrace
public import LeanQbe.T.Native.CtMem
public import LeanQbe.T.Arm64.Native.ByteSem
public import LeanQbe.T.Arm64.Native.AbiClean
meta import LeanQbe.T.Native.Std3Guard

/-!
# AArch64 Constant-Time Leakage Semantics on `byteSem` (`Arm64.Native.CtSem`)

Instruments Kraken AArch64 `Effects` (`require_exec_access`, `require_read_access`,
`require_write_access`, `done`) directly into an exact hardware leakage trace `LeakTrace`
with zero modifications to `Kraken.AArch64.Semantics` or `Arm64.Native.ByteSem`:

- `LeakEvent` / `LeakTrace`: exact PC fetch interval (`exec`), memory read `(addrLo, byteLen)`,
  memory write `(addrLo, byteLen)`, and terminal step PC (`next`).
- `arm64EffectsTrace`: operational step relation recording the exact `LeakTrace` emitted by an
  `Effects` tree, proved sound against `Effects.All` and compatible with `arm64EffectsReach`.
- `byteStepCT` / `ByteStepsCT`: single-step and stopping-at-`ra` multi-step leakage-instrumented
  execution over `stepB`, compatible with `ByteSteps`, `Eventually (byteStep1 ...)`, and `byteSem`.
- `stepB_eq_instr_interp_of_loaded`: equates `stepB` at any loaded instruction index `k` with
  Kraken `Instr.interp` (reusing `instr_interp_eq_of_decodeRel`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Std Kraken
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Hardware Leakage Trace Semantics over `Effects` -/

/-- Leakage-instrumented single-step operational semantics of a Kraken AArch64 `Effects` tree.
Rejects fault/unimplemented/MMIO branches (`False`), existentially quantifies `Effects.undefined`
nondeterminism, and records every `require_exec_access`, `require_read_access`,
`require_write_access`, and terminal `done` PC in exact execution order. -/
@[expose] public def arm64EffectsTrace (tr : LeakTrace) (st' : MachineState) : Effects → Prop
  | .done a => tr = [.next a.pc] ∧ st' = a
  | .unimplemented _ | .unaligned_sp _ | .nonmem_load .. | .nonmem_store .. => False
  | @Effects.undefined α _ cont => ∃ v : α, arm64EffectsTrace tr st' (cont v)
  | .require_exec_access p cont =>
      ∃ tr', tr = .exec p.lower p.upper :: tr' ∧ arm64EffectsTrace tr' st' (cont ())
  | .require_read_access addr w cont =>
      ∃ tr', tr = .read addr.toNat w.bytes :: tr' ∧ arm64EffectsTrace tr' st' (cont ())
  | .require_write_access addr w cont =>
      ∃ tr', tr = .write addr.toNat w.bytes :: tr' ∧ arm64EffectsTrace tr' st' (cont ())

/-- Forgetful projection from `arm64EffectsTrace` to `arm64EffectsReach`. -/
public theorem arm64EffectsTrace_to_reach (eff : Effects) {tr : LeakTrace} {st' : MachineState}
    (htr : arm64EffectsTrace tr st' eff) : arm64EffectsReach st' eff := by
  induction eff generalizing tr with
  | done _ => exact htr.2
  | unimplemented _ | unaligned_sp _ | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ =>
    exact htr.elim
  | undefined _ ih => rcases htr with ⟨v, hv⟩; exact ⟨v, ih v hv⟩
  | require_exec_access _ _ ih | require_read_access _ _ _ ih
  | require_write_access _ _ _ ih =>
    rcases htr with ⟨tr', _, hrest⟩
    exact ih () hrest
#assert_std3 arm64EffectsTrace_to_reach

/-- Soundness of `arm64EffectsTrace` against omnisemantic `Effects.All`. -/
public theorem arm64EffectsTrace_sound (eff : Effects) {P : MachineState → Prop}
    {tr : LeakTrace} {st' : MachineState}
    (hall : eff.All P) (htr : arm64EffectsTrace tr st' eff) : P st' :=
  arm64EffectsReach_sound eff hall (arm64EffectsTrace_to_reach eff htr)
#assert_std3 arm64EffectsTrace_sound

/-- Every `Effects.All`-safe `Effects` tree admits at least one concrete leakage trace. -/
public theorem arm64EffectsTrace_exists (eff : Effects) {P : MachineState → Prop}
    (hall : eff.All P) : ∃ tr st', arm64EffectsTrace tr st' eff ∧ P st' := by
  induction eff with
  | done a => exact ⟨[.next a.pc], a, ⟨rfl, rfl⟩, hall⟩
  | unimplemented _ | unaligned_sp _ | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ =>
    exact hall.elim
  | @undefined α inst _ ih =>
    let v : α := inst.from_hash 0
    obtain ⟨tr, st', htr, hp⟩ := ih v (hall v)
    exact ⟨tr, st', ⟨v, htr⟩, hp⟩
  | require_exec_access p _ ih =>
    obtain ⟨tr', st', htr, hp⟩ := ih () hall
    exact ⟨.exec p.lower p.upper :: tr', st', ⟨tr', rfl, htr⟩, hp⟩
  | require_read_access addr w _ ih =>
    obtain ⟨tr', st', htr, hp⟩ := ih () hall
    exact ⟨.read addr.toNat w.bytes :: tr', st', ⟨tr', rfl, htr⟩, hp⟩
  | require_write_access addr w _ ih =>
    obtain ⟨tr', st', htr, hp⟩ := ih () hall
    exact ⟨.write addr.toNat w.bytes :: tr', st', ⟨tr', rfl, htr⟩, hp⟩
#assert_std3 arm64EffectsTrace_exists

/-! ## 2. Leakage-Instrumented `byteSem` Step Relations (`byteStepCT` & `ByteStepsCT`) -/

/-- Single-step leakage-instrumented transition under host-free AArch64 `stepB`. -/
@[expose] public def byteStepCT (img : CodeImage) (baseAddr : Int64) (st : MachineState)
    (tr : LeakTrace) (st' : MachineState) : Prop :=
  arm64EffectsTrace tr st' (stepB img baseAddr st .done)

/-- Multi-step leakage-instrumented execution under `stepB`, stopping at the first arrival at
return address `ra` (`st.pc ≠ ra` on every taken step, eliminating post-return stutter). -/
public inductive ByteStepsCT (img : CodeImage) (baseAddr ra : Int64) :
    MachineState → LeakTrace → MachineState → Prop where
  | refl {st : MachineState} (hpc : st.pc = ra) :
      ByteStepsCT img baseAddr ra st [] st
  | step {st st₁ st₂ : MachineState} {tr₁ tr₂ : LeakTrace}
      (hne : st.pc ≠ ra)
      (hstep : byteStepCT img baseAddr st tr₁ st₁)
      (hrest : ByteStepsCT img baseAddr ra st₁ tr₂ st₂) :
      ByteStepsCT img baseAddr ra st (tr₁ ++ tr₂) st₂

public theorem byteStepCT_to_byteStepRel {img : CodeImage} {baseAddr : Int64}
    {st st' : MachineState} {tr : LeakTrace}
    (h : byteStepCT img baseAddr st tr st') : byteStepRel img baseAddr st st' :=
  arm64EffectsTrace_to_reach (stepB img baseAddr st .done) h
#assert_std3 byteStepCT_to_byteStepRel

public theorem byteStepCT_sound {img : CodeImage} {baseAddr : Int64}
    {st st' : MachineState} {tr : LeakTrace} {P : MachineState → Prop}
    (hstep : byteStep1 img baseAddr st P)
    (hct : byteStepCT img baseAddr st tr st') : P st' :=
  byteStepRel_sound hstep (byteStepCT_to_byteStepRel hct)
#assert_std3 byteStepCT_sound

public theorem byteStepCT_exists {img : CodeImage} {baseAddr : Int64}
    {st : MachineState} {P : MachineState → Prop}
    (hstep : byteStep1 img baseAddr st P) :
    ∃ tr st', byteStepCT img baseAddr st tr st' ∧ P st' :=
  arm64EffectsTrace_exists (stepB img baseAddr st .done) hstep
#assert_std3 byteStepCT_exists

public theorem ByteStepsCT.pc_eq_ra {img : CodeImage} {baseAddr ra : Int64}
    {st st' : MachineState} {tr : LeakTrace}
    (h : ByteStepsCT img baseAddr ra st tr st') : st'.pc = ra := by
  induction h with
  | refl hpc => exact hpc
  | step _ _ _ ih => exact ih
#assert_std3 ByteStepsCT.pc_eq_ra

/-- Forgetful projection from `ByteStepsCT` to standard `byteSem` `ByteSteps`. -/
public theorem ByteStepsCT.toByteSteps {img : CodeImage} {baseAddr ra : Int64}
    {st st' : MachineState} {tr : LeakTrace}
    (h : ByteStepsCT img baseAddr ra st tr st') : ByteSteps img baseAddr st st' := by
  induction h with
  | refl _ => exact .refl _
  | step _ hstep _ ih => exact .step (byteStepCT_to_byteStepRel hstep) ih
#assert_std3 ByteStepsCT.toByteSteps

/-- Compatibility with `Eventually (byteStep1 ...)`: every terminating `byteSem` derivation
ending at `ra` (outside the image) admits a concrete `ByteStepsCT` trace satisfying `P`. -/
public theorem byteStepsCT_exists_of_eventually {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} {st₀ : MachineState}
    (hev : Eventually (byteStep1 img baseAddr) (fun st => st.pc = ra ∧ P st) st₀) :
    ∃ tr st', ByteStepsCT img baseAddr ra st₀ tr st' ∧ P st' := by
  induction hev with
  | done st hp => exact ⟨[], st, .refl hp.1, hp.2⟩
  | step st Q hs hcont ih =>
    by_cases hpc : st.pc = ra
    · exact ⟨[], st, .refl hpc,
        byte_eventually_sound_at_ra hra (.step st Q hs hcont) (.refl st) hpc⟩
    · obtain ⟨tr₁, st₁, hct₁, hq⟩ := byteStepCT_exists hs
      obtain ⟨tr₂, st', hct₂, hp⟩ := ih st₁ hq
      exact ⟨tr₁ ++ tr₂, st', .step hpc hct₁ hct₂, hp⟩
#assert_std3 byteStepsCT_exists_of_eventually

/-- Non-vacuity / totality bridge from any `img.Spec byteSem` to `ByteStepsCT`: every
domain-valid conforming call at a 4-byte-aligned `baseAddr` has a concrete `ByteStepsCT` trace
returning to `ra`. -/
public theorem byteStepsCT_exists_of_spec {img : CodeImage} {dom : NativeDom}
    {entry : String} {abi : NativeAbi} {post : NativePost}
    (hspec : img.Spec byteSem dom entry abi post)
    {baseAddr : Int64} (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {off : Nat} (hent : img.entry? entry = some off) (hoff : off < img.text.size)
    {ins : NativeInputs} (hdom : dom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {s : MachineData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R) :
    ∃ tr st', ByteStepsCT img baseAddr ra ⟨s, baseAddr + Int64.ofNat off⟩ tr st' ∧
      ∃ outs : NativeOutputs,
        ArenaReadsOuts st'.data.dmem scrBufs abi.outs outs ∧
        post ins ⟨(st'.data.regs.getXReg .X0).toBitVec, outs⟩ := by
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hwp⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev : Eventually (byteStep1 img baseAddr)
      (fun st => st.pc = ra ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs abi.outs outs ∧
          post ins ⟨(st.data.regs.getXReg .X0).toBitVec, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
    eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
      (hwp baseAddr halign hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB)
  exact byteStepsCT_exists_of_eventually hconf.ra_outside hev
#assert_std3 byteStepsCT_exists_of_spec

/-! ## 3. Direct `stepB` = `Instr.interp` Bridge at Loaded Instruction Indices -/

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

private theorem instr_pc_bounds_of_loaded
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    {k : Nat} {ins : _root_.Instr}
    (hpk : h.prog[k]? = some (.instr ins))
    {st : MachineState} (hpc : st.pc = @Host.addrOf h k) :
    Kraken.Executable.sizeBefore (@Host.exe h) k + 4 ≤ img.text.size ∧
      st.pc = baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) ∧
      st.pc.toUInt64.toNat =
        baseAddr.toUInt64.toNat + Kraken.Executable.sizeBefore (@Host.exe h) k ∧
      baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.text.size := by
  let exe := @Host.exe h
  have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
  have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
  rcases hload.refines_prog with ⟨_, _, _, href⟩
  have hprogLen : (Kraken.Executable.program exe).length = h.prog.length := by
    simp [exe, Host.exe, Kraken.Layout.apply]
  have htotSize : Kraken.Executable.sizeBefore exe h.prog.length = img.text.size :=
    href.1.symm
  have hrefK := href.2.2 k hklt
  simp only [hdk] at hrefK
  have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
    unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
  have hsz4 : h.layout.size k = 4 := hszEq.trans (hrefK.2.2 []).1
  have hcProg : (Kraken.Executable.program exe)[k]? =
      some { directive := .instr ins, size := 4 } := by
    have hhk := @Host.exe_getElem? h k
    rw [hpk] at hhk
    simpa [hsz4] using hhk
  have hnoff : Kraken.Executable.sizeBefore exe (k + 1) =
      Kraken.Executable.sizeBefore exe k + 4 :=
    Kraken.Executable.sizeBefore_succ exe hcProg
  have hleTot : Kraken.Executable.sizeBefore exe (k + 1) ≤ img.text.size := by
    rw [← htotSize, ← hprogLen]; exact Kraken.Executable.sizeBefore_le_total exe (k + 1)
  let off := Kraken.Executable.sizeBefore exe k
  have hoff4 : off + 4 ≤ img.text.size := by omega
  have haddrEq : @Host.addrOf h k = baseAddr + Int64.ofNat off := by
    change Kraken.Executable.startAddr exe + Int64.ofNat off = _
    have hs : Kraken.Executable.startAddr exe = baseAddr := hload.layout_start
    rw [hs]
  have hpcBase : st.pc = baseAddr + Int64.ofNat off := hpc.trans haddrEq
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
  exact ⟨hoff4, hpcBase, hpcNat, by omega, by omega⟩

/-- Taking any `byteStepCT` transition at a loaded instruction index `k` implies 4-byte
alignment of `baseAddr`. -/
public theorem baseAlign_of_byteStepCT_at_instr
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    {k : Nat} {ins : _root_.Instr}
    (hpk : h.prog[k]? = some (.instr ins))
    {st st' : MachineState} {tr : LeakTrace}
    (hpc : st.pc = @Host.addrOf h k)
    (hstep : byteStepCT img baseAddr st tr st') :
    baseAddr.toUInt64.toNat % 4 = 0 := by
  obtain ⟨_, _, _, hlo, hhi⟩ := instr_pc_bounds_of_loaded hload hpk hpc
  have hinRange : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := by omega
  unfold byteStepCT stepB at hstep
  dsimp only at hstep
  rw [dite_eq_left hinRange] at hstep
  by_cases hal : baseAddr.toUInt64.toNat % 4 = 0 ∧
      st.pc.toUInt64.toNat % 4 = 0 ∧
      st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.text.size
  · exact hal.1
  · rw [dite_eq_right hal] at hstep
    exact False.elim hstep
#assert_std3 baseAlign_of_byteStepCT_at_instr

/-- At any instruction index `k` of a loaded `Arm64V2CodeLoaded` host (`h.prog[k]? = some (.instr
ins)`) at a 4-byte-aligned `baseAddr`, host-free `stepB img baseAddr st .done` equals Kraken
`Instr.interp` on `ins` directly — requiring no `Eventually` derivation. -/
public theorem stepB_eq_instr_interp_of_loaded
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hno : noLitAddrProg h.prog = true)
    {k : Nat} {ins : _root_.Instr}
    (hpk : h.prog[k]? = some (.instr ins))
    {st : MachineState} (hpc : st.pc = @Host.addrOf h k) :
    stepB img baseAddr st .done =
      @_root_.Instr.interp (_root_.Executable.labels (@Host.exe h)) ins st.data
        ⟨st.pc, st.pc + Int64.ofNat 4⟩
        (fun data' => .done ⟨data', st.pc + Int64.ofNat 4⟩)
        (fun tgt data' => .done ⟨data', tgt⟩) := by
  let exe := @Host.exe h
  have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
  have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
  rcases hload.refines_prog with ⟨labelsNat, poolAddr, hpool, href⟩
  have hrefK := href.2.2 k hklt
  simp only [hdk] at hrefK
  have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
    unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
  have hsz4 : h.layout.size k = 4 := hszEq.trans (hrefK.2.2 []).1
  let off := Kraken.Executable.sizeBefore exe k
  obtain ⟨hoff4, hpcBase, hpcNat, hlo, hhi⟩ := instr_pc_bounds_of_loaded hload hpk hpc
  have hoffMod : off % 4 = 0 := sizeBefore_mod4_of_noLitAddr hload hno k (by omega)
  have hinRange : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := by omega
  have hpcNat' : st.pc.toUInt64.toNat = baseAddr.toUInt64.toNat + off := hpcNat
  have halignCond : baseAddr.toUInt64.toNat % 4 = 0 ∧
      st.pc.toUInt64.toNat % 4 = 0 ∧
      st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.text.size := by
    rw [hpcNat']; omega
  have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by
    rw [hpcNat']; omega
  have hnoIns : noLitAddrInstr ins = true := noLitAddrInstr_of_getElem? hno hpk
  have hopClean : opClean ins.operation = true := opClean_of_noLitAddrProg_getElem? hno hpk
  have htail := hrefK.2.2 (img.text.extract (off + 4) img.text.size).data.toList
  have haddrEq' : (h.layout.toSpec.apply h.prog).addrOf k =
      baseAddr + Int64.ofNat off := by
    change Kraken.Executable.startAddr exe + Int64.ofNat off = _
    have hs : Kraken.Executable.startAddr exe = baseAddr := hload.layout_start
    rw [hs]
  rw [← hszEq, hsz4, haddrEq'] at htail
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
    have hfit := hload.fits_addr
    omega
  rw [← hpcBase, hpc4] at hinterp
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
  exact hright.trans hinterp.symm
#assert_std3 stepB_eq_instr_interp_of_loaded

/-! ## 4. Memory Access Lockstep, Register & Branch-Label Helpers -/

/-- Every byte in every scratch buffer is disjoint from `[spTop - maxNativeStack, spTop)`. -/
public abbrev StackScrDisjoint := LeanQbe.T.Native.StackScrDisjoint 0

/-- Preservation of all caller stack bytes at `[depthOff, 0)` relative to `spTop`. -/
public abbrev CallerStackPres := LeanQbe.T.Native.CallerStackPres 0

public theorem CallerStackPres.refl (spTop : BitVec 64) (depthOff : Int) (m₁ m₂ : DataMem) :
    CallerStackPres spTop depthOff m₁ m₂ m₁ m₂ :=
  LeanQbe.T.Native.CallerStackPres.refl 0 spTop depthOff m₁ m₂

public theorem callerStackPres_of_inFrame_store {spTop sp₀ : BitVec 64} {depthOff : Int}
    {frameBound byteLen : Nat} {off : Int64} (m₁ m₂ : DataMem) (v₁ v₂ : Int)
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (byteLen : Int) ≤ 0) :
    CallerStackPres spTop depthOff m₁ m₂
      (Mem.storeInt m₁ (sp₀ + off.toBitVec) byteLen v₁)
      (Mem.storeInt m₂ (sp₀ + off.toBitVec) byteLen v₂) :=
  LeanQbe.T.Native.callerStackPres_of_inFrame_store ⟨by decide, by decide⟩
    m₁ m₂ v₁ v₂ hspEq hdepth hoff

public theorem load_trace_lockstep {d₁ d₂ : MachineData}
    {addr : BitVec 64} {w : MemWidth}
    {ret₁ ret₂ : w.type → MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : arm64EffectsTrace tr₁ st₁' (d₁.load addr w ret₁))
    (htr₂ : arm64EffectsTrace tr₂ st₂' (d₂.load addr w ret₂)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = .read addr.toNat w.bytes :: tr₁' ∧
      tr₂ = .read addr.toNat w.bytes :: tr₂' ∧
      Mem.loadInt d₁.dmem addr w.bytes = some i₁ ∧
      Mem.loadInt d₂.dmem addr w.bytes = some i₂ ∧
      arm64EffectsTrace tr₁' st₁' (ret₁ (.ofInt _ i₁) d₁) ∧
      arm64EffectsTrace tr₂' st₂' (ret₂ (.ofInt _ i₂) d₂) := by
  dsimp only [MachineData.load, arm64EffectsTrace] at htr₁ htr₂
  rcases htr₁ with ⟨tr₁', rfl, hk₁⟩
  rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
  cases hl₁ : Mem.loadInt d₁.dmem addr w.bytes with
  | none => rw [hl₁] at hk₁; exact hk₁.elim
  | some i₁ =>
    rw [hl₁] at hk₁
    cases hl₂ : Mem.loadInt d₂.dmem addr w.bytes with
    | none => rw [hl₂] at hk₂; exact hk₂.elim
    | some i₂ =>
      rw [hl₂] at hk₂
      exact ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, rfl, rfl, hk₁, hk₂⟩

public theorem store_trace_lockstep {d₁ d₂ : MachineData}
    {addr : BitVec 64} {w : MemWidth} {v₁ v₂ : w.type}
    {ret₁ ret₂ : MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : arm64EffectsTrace tr₁ st₁' (d₁.store addr (w := w) v₁ ret₁))
    (htr₂ : arm64EffectsTrace tr₂ st₂' (d₂.store addr (w := w) v₂ ret₂)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = .write addr.toNat w.bytes :: tr₁' ∧
      tr₂ = .write addr.toNat w.bytes :: tr₂' ∧
      Mem.loadInt d₁.dmem addr w.bytes = some i₁ ∧
      Mem.loadInt d₂.dmem addr w.bytes = some i₂ ∧
      arm64EffectsTrace tr₁' st₁'
        (ret₁ { d₁ with dmem := Mem.storeInt d₁.dmem addr w.bytes v₁.toInt }) ∧
      arm64EffectsTrace tr₂' st₂'
        (ret₂ { d₂ with dmem := Mem.storeInt d₂.dmem addr w.bytes v₂.toInt }) := by
  dsimp only [MachineData.store, arm64EffectsTrace] at htr₁ htr₂
  rcases htr₁ with ⟨tr₁', rfl, hk₁⟩
  rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
  cases hl₁ : Mem.loadInt d₁.dmem addr w.bytes with
  | none => rw [hl₁] at hk₁; exact hk₁.elim
  | some i₁ =>
    rw [hl₁] at hk₁
    cases hl₂ : Mem.loadInt d₂.dmem addr w.bytes with
    | none => rw [hl₂] at hk₂; exact hk₂.elim
    | some i₂ =>
      rw [hl₂] at hk₂
      exact ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, rfl, rfl, hk₁, hk₂⟩

public theorem addrExpr_checkSPAlignment_trace {mem : AddrExpr} {d : MachineData}
    {ok : Unit → Effects} {tr : LeakTrace} {st' : MachineState}
    (htr : arm64EffectsTrace tr st' (mem.checkSPAlignment d ok)) :
    arm64EffectsTrace tr st' (ok ()) := by
  unfold AddrExpr.checkSPAlignment at htr
  split at htr
  · split at htr <;> first | exact htr.elim | exact htr
  · exact htr

public theorem unscaledAddrExpr_checkSPAlignment_trace {mem : UnscaledAddrExpr} {d : MachineData}
    {ok : Unit → Effects} {tr : LeakTrace} {st' : MachineState}
    (htr : arm64EffectsTrace tr st' (mem.checkSPAlignment d ok)) :
    arm64EffectsTrace tr st' (ok ()) := by
  unfold UnscaledAddrExpr.checkSPAlignment at htr
  split at htr
  · split at htr <;> first | exact htr.elim | exact htr
  · exact htr

public theorem xreg_beq_self (r : XReg) : (r == r) = true := by cases r <;> rfl

public theorem xreg_beq_false {r1 r2 : XReg} (h : r1 ≠ r2) : (r1 == r2) = false := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl h | rfl

public theorem reg64s_getXReg_setXReg (regs : Reg64s) (r r' : XReg) (v : BitVec 64) :
    ((regs.setXReg r v).getXReg r').toBitVec =
      if r' == r then v else (regs.getXReg r').toBitVec := by
  by_cases h : r' = r
  · subst h; simp only [xreg_beq_self, ↓reduceIte]
    cases r' <;> simp [Reg64s.setXReg, Reg64s.getXReg]
  · simp only [xreg_beq_false h, Bool.false_eq_true, ↓reduceIte]
    cases r <;> cases r' <;> first | exact absurd rfl h | rfl

public theorem reg64s_SP_setXReg (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    (regs.setXReg r v).SP = regs.SP := by
  cases r <;> rfl

public theorem reg64s_getXReg_setSP (regs : Reg64s) (r : XReg) (v : UInt64) :
    ({ regs with SP := v } : Reg64s).getXReg r = regs.getXReg r := by
  cases r <;> rfl

/-- Enumeration of all 31 AArch64 general-purpose registers `X0..X30`. -/
@[expose] public def allXRegs : List XReg :=
  [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7,
   .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15,
   .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23,
   .X24, .X25, .X26, .X27, .X28, .X29, .X30]

public theorem mem_allXRegs (r : XReg) : r ∈ allXRegs := by cases r <;> simp [allXRegs]

/-- Extract the direct target label from `.label l`. -/
@[expose] public def branchTargetLabel : ConstExpr → Option Kraken.Label
  | .label l => some l
  | _ => none

public theorem branchTargetLabel_eval [Labels] {c : ConstExpr} {l : Kraken.Label}
    {p : Std.Rco Int64} (h : branchTargetLabel c = some l) :
    c.evalBranchTarget p = Labels.label l := by
  cases c <;> simp [branchTargetLabel] at h
  subst h; rfl

end LeanQbe.T.Arm64.Native
