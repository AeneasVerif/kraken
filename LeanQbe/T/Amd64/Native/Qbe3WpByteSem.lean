/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Qbe3WpByteSemCommon
public import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 `evalQbe3Wp` ↔ `Amd64.Native.byteSem` Soundness & CIC Conservativity (`Qbe3WpByteSem`)

Instantiates `LeanQbe.T.Native.Qbe3WpByteSemCommon` for SysV x86-64 (`x64Target`, `x64Machine`,
292 verbatim Intel XED blocks `Amd64.Native.byteSem`, verified assembler `assembleX64CodeImage`):
- `evalQbe3Wp_eq_byteSem_x64`: EVERY terminating host-free `ByteSteps` execution at
  `qbe3BaseAddr = 0x1000000000` (`MAP_FIXED_NOREPLACE`) returns exact 4-tuple
  `(rc, b0', b1', b2') = evalQbe3Wp mod fn b0 b1 b2 hwp`.
- `evalQbe3Wp_exists_byteSem_x64`: operational totality — a terminating `ByteSteps` execution
  exists and returns `evalQbe3Wp mod fn b0 b1 b2 hwp`.
- `evalQbe3Wp_conservative_x64`: CIC logical conservativity (`evalQbe3Wp mod fn b0 b1 b2 hwp = obs`
  is already provable in pure CIC `<= std3` from any conforming x86-64 `byteSem` run).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Std.ExtHashMap
open Kraken (Labels)
open Kraken.X64
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge

private theorem qbe3_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]
    rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private noncomputable abbrev qbe3X64Ops : ByteSemOps Instr ConstExpr Effects where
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

private theorem qbe3X64Bridge : ByteSemBridge qbe3X64Ops where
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => qbe3_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun _ hload _ hno hpk hpc => by
    dsimp only [ByteSemOps.stepOne, Directives.interp, Directive.interp]
    exact (stepB_eq_instr_interp_of_loaded_core hload hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ =>
    ⟨fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base _ => hw base⟩,
     fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base => hw base trivial⟩⟩
  hByteArch := rfl

/-- **x86-64 Tier-1 Operational Soundness (`evalQbe3Wp_eq_byteSem_x64`):**
Whenever LeanQbe's verified x86-64 compiler (`LinkedCert`) and verified assembler
(`assembleX64CodeImage`) produce `img` for `mod`, EVERY conforming `Amd64.Native.byteSem`
(`ByteSteps`, 292 XED blocks) execution at `qbe3BaseAddr = 0x1000000000` returns the exact 4-tuple
`(rc, b0', b1', b2') = evalQbe3Wp mod fn b0 b1 b2 hwp`! -/
public theorem evalQbe3Wp_eq_byteSem_x64
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {rc : RelaxChoices} {globals : List String} {img : CodeImage}
    (hbuild : assembleX64CodeImage rc globals cert.code = .ok img)
    (hnoRel : noBareRelLabelProg cert.code = true)
    {baseAddr : Int64} (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {fn : Sym} {off : Nat} (hent : img.entry? fn = some off)
    {b0 b1 b2 : ByteArray} (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    {s : MachineData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : Qbe3ConformingCall x64Machine img baseAddr b0 b1 b2 s ra (cert.bound fn) R)
    {st' : MachineState}
    (hsteps : ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    Qbe3StateMatchesOut x64Machine b0 b1 b2 st' (evalQbe3Wp mod fn b0 b1 b2 hwp) := by
  obtain ⟨hinfix, hload⟩ := hostsImage_of_build rc globals cert.code img hbuild baseAddr hfit
  have himg := ImageOk.of_build hbuild
  have hno := noBareRelLabel_of_build rc globals cert.code img hbuild hnoRel baseAddr hfit
  exact qbe3_sound_byteSem_of_linkedCert qbe3X64Bridge
    (fun hs hr => byteStepRel_sound hs hr) cert trivial hload hinfix himg.size_lt hno
    hent hwp hconf hsteps hpc

/-- **x86-64 Tier-1 Operational Totality (`evalQbe3Wp_exists_byteSem_x64`):**
There exists a terminating `Amd64.Native.byteSem` (`ByteSteps`) execution at
`qbe3BaseAddr = 0x1000000000` producing the exact 4-tuple `evalQbe3Wp mod fn b0 b1 b2 hwp`. -/
public theorem evalQbe3Wp_exists_byteSem_x64
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {rc : RelaxChoices} {globals : List String} {img : CodeImage}
    (hbuild : assembleX64CodeImage rc globals cert.code = .ok img)
    (hnoRel : noBareRelLabelProg cert.code = true)
    {baseAddr : Int64} (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {fn : Sym} {off : Nat} (hent : img.entry? fn = some off)
    {b0 b1 b2 : ByteArray} (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    {s : MachineData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : Qbe3ConformingCall x64Machine img baseAddr b0 b1 b2 s ra (cert.bound fn) R) :
    ∃ st' : MachineState,
      ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧
      Qbe3StateMatchesOut x64Machine b0 b1 b2 st' (evalQbe3Wp mod fn b0 b1 b2 hwp) := by
  obtain ⟨hinfix, hload⟩ := hostsImage_of_build rc globals cert.code img hbuild baseAddr hfit
  have himg := ImageOk.of_build hbuild
  have hno := noBareRelLabel_of_build rc globals cert.code img hbuild hnoRel baseAddr hfit
  exact qbe3_exists_byteSem_of_linkedCert qbe3X64Bridge
    (fun hs => byteStepRel_exists hs) cert trivial hload hinfix himg.size_lt hno
    hent hwp hconf

/-- **x86-64 CIC Conservativity (`evalQbe3Wp_conservative_x64`):**
Any 4-tuple `obs : Qbe3Out` observed from a conforming x86-64 `byteSem` run at
`qbe3BaseAddr = 0x1000000000` satisfies `evalQbe3Wp mod fn b0 b1 b2 hwp = obs` in pure CIC
(`<= std3`). -/
public theorem evalQbe3Wp_conservative_x64
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {rc : RelaxChoices} {globals : List String} {img : CodeImage}
    (hbuild : assembleX64CodeImage rc globals cert.code = .ok img)
    (hnoRel : noBareRelLabelProg cert.code = true)
    {baseAddr : Int64} (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {fn : Sym} {off : Nat} (hent : img.entry? fn = some off)
    {b0 b1 b2 : ByteArray} (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    {s : MachineData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : Qbe3ConformingCall x64Machine img baseAddr b0 b1 b2 s ra (cert.bound fn) R)
    {st' : MachineState}
    (hsteps : ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) {obs : Qbe3Out}
    (hobs : Qbe3StateMatchesOut x64Machine b0 b1 b2 st' obs) :
    evalQbe3Wp mod fn b0 b1 b2 hwp = obs := by
  obtain ⟨hinfix, hload⟩ := hostsImage_of_build rc globals cert.code img hbuild baseAddr hfit
  have himg := ImageOk.of_build hbuild
  have hno := noBareRelLabel_of_build rc globals cert.code img hbuild hnoRel baseAddr hfit
  exact evalQbe3Wp_cic_conservative qbe3X64Bridge
    (fun hs hr => byteStepRel_sound hs hr) cert trivial hload hinfix himg.size_lt hno
    hent hwp hconf hsteps hpc hobs

#assert_std3 evalQbe3Wp_eq_byteSem_x64
#assert_std3 evalQbe3Wp_exists_byteSem_x64
#assert_std3 evalQbe3Wp_conservative_x64

end LeanQbe.T.Amd64.Native
