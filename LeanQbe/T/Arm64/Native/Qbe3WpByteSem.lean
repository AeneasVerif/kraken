/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Qbe3WpByteSemCommon
public import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# AArch64 `evalQbe3Wp` ↔ `Arm64.Native.byteSem` Soundness & CIC Conservativity (`Qbe3WpByteSem`)

Instantiates `LeanQbe.T.Native.Qbe3WpByteSemCommon` for AAPCS64 AArch64 (`arm64Target`,
`arm64Machine`, Arm-XML `Arm64.Native.byteSem`, verified assembler `assembleArm64CodeImage`):
- `evalQbe3Wp_eq_byteSem_arm64`: EVERY terminating host-free `ByteSteps` execution at
  `qbe3BaseAddr = 0x1000000000` (`MAP_FIXED_NOREPLACE`) returns exact 4-tuple
  `(rc, b0', b1', b2') = evalQbe3Wp mod fn b0 b1 b2 hwp`.
- `evalQbe3Wp_exists_byteSem_arm64`: operational totality — a terminating `ByteSteps` execution
  exists and returns `evalQbe3Wp mod fn b0 b1 b2 hwp`.
- `evalQbe3Wp_conservative_arm64`: CIC logical conservativity (`evalQbe3Wp mod fn b0 b1 b2 hwp =`
  `obs` is already provable in pure CIC `<= std3` from any conforming AArch64 `byteSem` run).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Std Std.ExtHashMap
open Kraken (Labels)
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge

private theorem qbe3_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]
    rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private noncomputable abbrev qbe3Arm64Ops : ByteSemOps Instr ConstExpr Effects where
  mach := arm64Machine
  CodeLoaded := Arm64V2CodeLoaded ArmXmlKrakenDecodeRel
  ProgClean := fun p => noLitAddrProg p = true
  BaseOk := fun b => b.toUInt64.toNat % 4 = 0
  byteSem := byteSem
  stepBDone := fun img baseAddr st => stepB img baseAddr st .done
  doneEff := Kraken.Effects.done
  effAll := fun e P => Kraken.Effects.All P e
  effReach := arm64EffectsReach
  progOf := @Host.prog
  layoutOf := @Host.layout
  exeOf := @Host.exe
  interpOf := fun h => @Directives.interp (Kraken.Executable.labels (@Host.exe h))

private theorem qbe3_baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64} {off : Nat}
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

private theorem qbe3Arm64Bridge : ByteSemBridge qbe3Arm64Ops where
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
  hBaseOfByteSteps := fun hfit hoff hra hsteps hpc =>
    qbe3_baseAlign_of_byteSteps hfit hoff hra hsteps hpc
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => qbe3_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun hBase hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, Directives.interp, Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz hBase hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

/-- **AArch64 Tier-1 Operational Soundness (`evalQbe3Wp_eq_byteSem_arm64`):**
Whenever LeanQbe's verified AArch64 compiler (`LinkedCert`) and verified assembler
(`assembleArm64CodeImage`) produce `img` for `mod`, EVERY conforming `Arm64.Native.byteSem`
(`ByteSteps`, Arm XML) execution at `qbe3BaseAddr = 0x1000000000` returns the exact 4-tuple
`(rc, b0', b1', b2') = evalQbe3Wp mod fn b0 b1 b2 hwp`! -/
public theorem evalQbe3Wp_eq_byteSem_arm64
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean mod [] [] nX maxBound)
    {globals : List String} {img : CodeImage}
    (hbuild : assembleArm64CodeImage {} globals cert.code = .ok img)
    (hnoLit : noLitAddrProg cert.code = true)
    {baseAddr : Int64} (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {fn : Sym} {off : Nat} (hent : img.entry? fn = some off)
    {b0 b1 b2 : ByteArray} (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    {s : MachineData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : Qbe3ConformingCall arm64Machine img baseAddr b0 b1 b2 s ra (cert.bound fn) R)
    {st' : MachineState}
    (hsteps : ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    Qbe3StateMatchesOut arm64Machine b0 b1 b2 st' (evalQbe3Wp mod fn b0 b1 b2 hwp) := by
  obtain ⟨hinfix, hload⟩ := hostsImage_of_build globals cert.code img hbuild baseAddr hfit
  have himg := ImageOk.of_build hbuild
  have hno := noLitAddr_of_build globals cert.code img hbuild hnoLit baseAddr hfit
  exact qbe3_sound_byteSem_of_linkedCert qbe3Arm64Bridge
    (fun hs hr => byteStepRel_sound hs hr) cert halign hload hinfix himg.size_lt hno
    hent hwp hconf hsteps hpc

/-- **AArch64 Tier-1 Operational Totality (`evalQbe3Wp_exists_byteSem_arm64`):**
There exists a terminating `Arm64.Native.byteSem` (`ByteSteps`) execution at
`qbe3BaseAddr = 0x1000000000` producing the exact 4-tuple `evalQbe3Wp mod fn b0 b1 b2 hwp`. -/
public theorem evalQbe3Wp_exists_byteSem_arm64
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean mod [] [] nX maxBound)
    {globals : List String} {img : CodeImage}
    (hbuild : assembleArm64CodeImage {} globals cert.code = .ok img)
    (hnoLit : noLitAddrProg cert.code = true)
    {baseAddr : Int64} (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {fn : Sym} {off : Nat} (hent : img.entry? fn = some off)
    {b0 b1 b2 : ByteArray} (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    {s : MachineData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : Qbe3ConformingCall arm64Machine img baseAddr b0 b1 b2 s ra (cert.bound fn) R) :
    ∃ st' : MachineState,
      ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧
      Qbe3StateMatchesOut arm64Machine b0 b1 b2 st' (evalQbe3Wp mod fn b0 b1 b2 hwp) := by
  obtain ⟨hinfix, hload⟩ := hostsImage_of_build globals cert.code img hbuild baseAddr hfit
  have himg := ImageOk.of_build hbuild
  have hno := noLitAddr_of_build globals cert.code img hbuild hnoLit baseAddr hfit
  exact qbe3_exists_byteSem_of_linkedCert qbe3Arm64Bridge
    (fun hs => byteStepRel_exists hs) cert halign hload hinfix himg.size_lt hno
    hent hwp hconf

/-- **AArch64 CIC Conservativity (`evalQbe3Wp_conservative_arm64`):**
Any 4-tuple `obs : Qbe3Out` observed from a conforming AArch64 `byteSem` run at
`qbe3BaseAddr = 0x1000000000` satisfies `evalQbe3Wp mod fn b0 b1 b2 hwp = obs` in pure CIC
(`<= std3`). -/
public theorem evalQbe3Wp_conservative_arm64
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean mod [] [] nX maxBound)
    {globals : List String} {img : CodeImage}
    (hbuild : assembleArm64CodeImage {} globals cert.code = .ok img)
    (hnoLit : noLitAddrProg cert.code = true)
    {baseAddr : Int64} (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {fn : Sym} {off : Nat} (hent : img.entry? fn = some off)
    {b0 b1 b2 : ByteArray} (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    {s : MachineData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : Qbe3ConformingCall arm64Machine img baseAddr b0 b1 b2 s ra (cert.bound fn) R)
    {st' : MachineState}
    (hsteps : ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) {obs : Qbe3Out}
    (hobs : Qbe3StateMatchesOut arm64Machine b0 b1 b2 st' obs) :
    evalQbe3Wp mod fn b0 b1 b2 hwp = obs := by
  obtain ⟨hinfix, hload⟩ := hostsImage_of_build globals cert.code img hbuild baseAddr hfit
  have himg := ImageOk.of_build hbuild
  have hno := noLitAddr_of_build globals cert.code img hbuild hnoLit baseAddr hfit
  exact evalQbe3Wp_cic_conservative qbe3Arm64Bridge
    (fun hs hr => byteStepRel_sound hs hr) cert halign hload hinfix himg.size_lt hno
    hent hwp hconf hsteps hpc hobs

#assert_std3 evalQbe3Wp_eq_byteSem_arm64
#assert_std3 evalQbe3Wp_exists_byteSem_arm64
#assert_std3 evalQbe3Wp_conservative_arm64

end LeanQbe.T.Arm64.Native
