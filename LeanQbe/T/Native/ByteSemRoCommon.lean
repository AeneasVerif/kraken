module

public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Native.ByteSemCommon
public import LeanQbe.T.Native.EffectsSem
public import LeanQbe.T.AsmV2.NativeBridgeCommon
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free NX `.rodata` Byte-Fetching Semantics & Host Bridge (`LeanQbe.T.Native.ByteSemRoCommon`)

Shared architecture-independent (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.X64`/`Kraken.AArch64`
imports, `<= std3`) NX `.rodata` step gating, `RoNativeSem` weakest-precondition laws,
4 KiB page-aligned conforming call-site construction, `.rodata` tail-directive layout lemmas,
and `ByteSemRoBridge` (`eventually_byteStep1Ro_of_host`, `spec_byteSemRo_of_fnSpecRo`)
instantiated by `LeanQbe.T.Amd64.Native.ByteSemRo` and `LeanQbe.T.Arm64.Native.ByteSemRo`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.AsmV2

/-! ## 1. Arch-Free NX Byte-Fetching Step Gate (`stepBRoCore`) & Trace Relations -/

/-- Generic NX-gated single-step transition over `RoCodeImage`:
- `[baseAddr, baseAddr + img.codeSize)`: delegates to architecture fetch/decode/interp `execCode`.
- `[baseAddr + img.codeSize, baseAddr + img.text.size)`: fails closed (`.unimplemented` NX fault).
- Outside `[baseAddr, baseAddr + img.text.size)`: stutters (`ret st`). -/
@[expose] public def stepBRoCore {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW)
    (nxMsg : Nat → String)
    (img : RoCodeImage) (baseAddr : Int64) (st : Kraken.MachineState Data)
    (ret : Kraken.MachineState Data → Kraken.Effects Data addrW) : Kraken.Effects Data addrW :=
  let pcNat := st.pc.toUInt64.toNat
  let baseNat := baseAddr.toUInt64.toNat
  if _ : baseNat ≤ pcNat ∧ pcNat < baseNat + img.codeSize then
    execCode img baseAddr st ret
  else if _ : baseNat + img.codeSize ≤ pcNat ∧ pcNat < baseNat + img.text.size then
    .unimplemented (nxMsg (pcNat - baseNat))
  else
    ret st

/-- Formal NX enforcement: any fetch from `[baseAddr + img.codeSize, baseAddr + img.text.size)`
faults (`.unimplemented`), so `Effects.All` is provably `False`. -/
public theorem stepBRoCore_nx_fault {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {img : RoCodeImage} {baseAddr : Int64}
    {st : Kraken.MachineState Data} {Q : Kraken.MachineState Data → Prop}
    (hge : baseAddr.toUInt64.toNat + img.codeSize ≤ st.pc.toUInt64.toNat)
    (hlt : st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) :
    ¬ (stepBRoCore execCode nxMsg img baseAddr st .done).All Q := by
  unfold stepBRoCore
  have hnot : ¬ (baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.codeSize) := by omega
  have hnx : baseAddr.toUInt64.toNat + img.codeSize ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := ⟨hge, hlt⟩
  simp [hnot, hnx, Kraken.Effects.All]

public theorem stepBRoCore_done_of_ra_outside {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {img : RoCodeImage} {baseAddr ra : Int64}
    (hcle : img.codeSize ≤ img.text.size)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {st : Kraken.MachineState Data} (hpc : st.pc = ra) :
    stepBRoCore execCode nxMsg img baseAddr st .done = .done st := by
  have hnot1 : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.codeSize) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  have hnot2 : ¬(baseAddr.toUInt64.toNat + img.codeSize ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  simp [stepBRoCore, hnot1, hnot2]

public theorem byteRo_stepRel_stutter_of_ra_outside_core {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {img : RoCodeImage} {baseAddr ra : Int64}
    (hcle : img.codeSize ≤ img.text.size)
    (hra : RaOutsideImage baseAddr img.text.size ra) :
    ∀ (st st' : Kraken.MachineState Data), st.pc = ra →
      (effectsReach st' (stepBRoCore execCode nxMsg img baseAddr st .done) ↔ st' = st) := by
  intro st st' hpc
  rw [stepBRoCore_done_of_ra_outside hcle hra hpc]
  rfl

public theorem byteRo_eventually_sound_at_ra_core {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {img : RoCodeImage} {baseAddr ra : Int64}
    (hcle : img.codeSize ≤ img.text.size)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : Kraken.MachineState Data → Prop} {st₀ st' : Kraken.MachineState Data}
    (hev : Eventually (fun st post => (stepBRoCore execCode nxMsg img baseAddr st .done).All post)
      (fun st => st.pc = ra ∧ P st) st₀)
    (hsteps : Steps
      (fun (_ : Unit) st s' => effectsReach s' (stepBRoCore execCode nxMsg img baseAddr st .done))
      () st₀ st')
    (hpc : st'.pc = ra) : P st' :=
  eventually_sound_at_ra (e := ())
    (step1 := fun _ st post => (stepBRoCore execCode nxMsg img baseAddr st .done).All post)
    (stepRel := fun _ st s' => effectsReach s' (stepBRoCore execCode nxMsg img baseAddr st .done))
    (pc := Kraken.MachineState.pc)
    (fun hs hr => effectsReach_sound _ hs hr)
    (byteRo_stepRel_stutter_of_ra_outside_core hcle hra) hev hsteps hpc

/-- Open-world external native transition invoked when PC lands at an external code address
outside `[baseAddr, baseAddr + img.text.size)`. -/
public abbrev OpenNativeStep (Data : Type) (addrW : Nat) :=
  Kraken.MachineState Data →
  (Kraken.MachineState Data → Kraken.Effects Data addrW) →
  Kraken.Effects Data addrW

/-- Open-world code environment pairing external code symbol addresses `extAddr` with external
step handlers `extStep` (empty by default). -/
public structure OpenCodeEnv (Data : Type) (addrW : Nat) where
  extAddr : Sym → Option (BitVec 64) := fun _ => none
  extStep : BitVec 64 → Option (OpenNativeStep Data addrW) := fun _ => none

/-- Empty (closed-world) `OpenCodeEnv`. -/
@[expose] public def OpenCodeEnv.empty {Data : Type} {addrW : Nat} : OpenCodeEnv Data addrW := {}

/-- Open-world 4-way PC dispatch generalizing `stepBRoCore`:
1. `[baseAddr, baseAddr + img.codeSize)` → `execCode` (internal code & internal `callInd`).
2. `[baseAddr + img.codeSize, baseAddr + img.text.size)` → `.unimplemented` (strict NX fault).
3. `openEnv.extStep st.pc.toBitVec = some fn` → invoke external `OpenNativeStep`.
4. Otherwise (`pc = ra`) → stutter (`ret st`).
Reduces definitionally to `stepBRoCore` when `openEnv = OpenCodeEnv.empty`. -/
@[expose] public def stepBRoOpenCore {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW)
    (nxMsg : Nat → String)
    (openEnv : OpenCodeEnv Data addrW)
    (img : RoCodeImage) (baseAddr : Int64) (st : Kraken.MachineState Data)
    (ret : Kraken.MachineState Data → Kraken.Effects Data addrW) : Kraken.Effects Data addrW :=
  let pcNat := st.pc.toUInt64.toNat
  let baseNat := baseAddr.toUInt64.toNat
  if _ : baseNat ≤ pcNat ∧ pcNat < baseNat + img.codeSize then
    execCode img baseAddr st ret
  else if _ : baseNat + img.codeSize ≤ pcNat ∧ pcNat < baseNat + img.text.size then
    .unimplemented (nxMsg (pcNat - baseNat))
  else
    match openEnv.extStep st.pc.toBitVec with
    | some fn => fn st ret
    | none => ret st

public theorem stepBRoOpenCore_empty {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW)
    (nxMsg : Nat → String) (img : RoCodeImage) (baseAddr : Int64)
    (st : Kraken.MachineState Data)
    (ret : Kraken.MachineState Data → Kraken.Effects Data addrW) :
    stepBRoOpenCore execCode nxMsg OpenCodeEnv.empty img baseAddr st ret =
      stepBRoCore execCode nxMsg img baseAddr st ret := rfl

public theorem stepBRoOpenCore_nx_fault {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {openEnv : OpenCodeEnv Data addrW}
    {img : RoCodeImage} {baseAddr : Int64} {st : Kraken.MachineState Data}
    {Q : Kraken.MachineState Data → Prop}
    (hge : baseAddr.toUInt64.toNat + img.codeSize ≤ st.pc.toUInt64.toNat)
    (hlt : st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) :
    ¬ (stepBRoOpenCore execCode nxMsg openEnv img baseAddr st .done).All Q := by
  unfold stepBRoOpenCore
  have hnot : ¬ (baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.codeSize) := by omega
  have hnx : baseAddr.toUInt64.toNat + img.codeSize ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := ⟨hge, hlt⟩
  simp [hnot, hnx, Kraken.Effects.All]

public theorem stepBRoOpenCore_done_of_ra_outside {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {openEnv : OpenCodeEnv Data addrW}
    {img : RoCodeImage} {baseAddr ra : Int64}
    (hcle : img.codeSize ≤ img.text.size)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    (hnoExt : openEnv.extStep ra.toBitVec = none)
    {st : Kraken.MachineState Data} (hpc : st.pc = ra) :
    stepBRoOpenCore execCode nxMsg openEnv img baseAddr st .done = .done st := by
  have hnot1 : ¬(baseAddr.toUInt64.toNat ≤ ra.toUInt64.toNat ∧
      ra.toUInt64.toNat < baseAddr.toUInt64.toNat + img.codeSize) := by
    rcases hra with hlt | hgt <;> omega
  have hnot2 : ¬(baseAddr.toUInt64.toNat + img.codeSize ≤ ra.toUInt64.toNat ∧
      ra.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rcases hra with hlt | hgt <;> omega
  dsimp only [stepBRoOpenCore]
  rw [hpc]
  simp only [hnot1, hnot2, ↓reduceDIte, hnoExt]

/-! ## 2. Generic Page-Aligned SLRO `ConformingCallRo`, `HostConfExRo`, & `mkByteSemRo` -/

/-- Page-aligned (`baseAddr % 4096 = 0`) conforming call over `M : NativeMachine` with immutable
`.rodata` bytes `Eq (img.roMemAt baseAddr)` separated in memory alongside caller frame `R`. -/
@[expose] public def ConformingCallRo (M : NativeMachine) (img : RoCodeImage) (baseAddr : Int64)
    (abi : NativeAbi) (ins : NativeInputs)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : M.abi.T.mach.MData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop) : Prop :=
  baseAddr.toUInt64.toNat % 4096 = 0 ∧
  ConformingCall M img.toCodeImage baseAddr abi ins inBufs scrBufs s ra bound
    (Eq (img.roMemAt baseAddr) ⋆ R)

/-- Shrink reserved stack region from `maxStack` down to `bound ≤ maxStack` while preserving
`Eq (img.roMemAt baseAddr)` in the frame. -/
public theorem ConformingCallRo.shrink_bound {M : NativeMachine} {img : RoCodeImage}
    {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : M.abi.T.mach.MData} {ra : Int64}
    {maxStack bound : Nat} {R : Mem 64 → Prop}
    (hconf : ConformingCallRo M img baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hble : bound ≤ maxStack) (hM : maxStack < 2 ^ 64) :
    ∃ R', ConformingCallRo M img baseAddr abi ins inBufs scrBufs s ra bound R' := by
  rcases hconf with ⟨halign, hbase⟩
  let P_arena := arenaMem inBufs ⋆ arenaMem scrBufs
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hbase.mem_sep
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  obtain ⟨P_lo, hsplit⟩ := M.shrink_entryFrame s (M.toAddr ra) bound maxStack hble hM ms hms
  obtain ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩ := sep_iff.mp hsplit
  have h1 : (P_arena ⋆ (P_lo ⋆ M.abi.entryFrame s (M.toAddr ra) bound)) mf :=
    sep_iff.mpr ⟨ma, ms, hu2, hd2, hma, sep_iff.mpr ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩⟩
  have h2 : ((P_arena ⋆ (P_lo ⋆ M.abi.entryFrame s (M.toAddr ra) bound)) ⋆
      (Eq (img.roMemAt baseAddr) ⋆ R)) (M.abi.T.mach.mem s) :=
    sep_iff.mpr ⟨mf, mR, hu1, hd1, h1, hmR⟩
  have h3 : (P_arena ⋆ M.abi.entryFrame s (M.toAddr ra) bound ⋆
      (Eq (img.roMemAt baseAddr) ⋆ (P_lo ⋆ R))) (M.abi.T.mach.mem s) :=
    sep_cast h2 (by ac_rfl)
  exact ⟨P_lo ⋆ R, halign, { hbase with mem_sep := h3 }⟩

/-- Existence of a valid page-aligned NX conforming call site for every `domOk`-valid input. -/
@[expose] public def HostConfExRo (M : NativeMachine) (img : RoCodeImage) (entry : String)
    (abi : NativeAbi) (domOk : NativeDom) (maxStack : Nat) : Prop :=
  ∀ ins, domOk ins = true →
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.codeSize ∧
      ConformingCallRo M img baseAddr abi ins inBufs scrBufs s ra maxStack R

/-- Shared operational `mayReturn` proposition for any host-free NX `.rodata` byte semantics. -/
public abbrev ByteSemRoMayReturnCore (M : NativeMachine)
    (stepRelRo : RoCodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop)
    (img : RoCodeImage) (entry : String) (abi : NativeAbi) (ins : NativeInputs)
    (obs : NativeObs) : Prop :=
  ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop) (st' : M.abi.T.mach.State),
    img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63 ∧
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
    img.entry? entry = some off ∧ off < img.codeSize ∧
    ConformingCallRo M img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R ∧
    Steps (fun (_ : Unit) => stepRelRo img baseAddr) ()
      (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) st' ∧
    M.abi.T.mach.pc st' = M.toAddr ra ∧
    M.abi.retGpr (M.abi.T.mach.data st') = obs.rc ∧
    ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st')) scrBufs abi.outs obs.outs

/-- Shared omnisemantic `wp` proposition for any host-free NX `.rodata` byte semantics. -/
public abbrev ByteSemRoWpCore (M : NativeMachine)
    (step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop)
    (img : RoCodeImage) (entry : String) (abi : NativeAbi) (domOk : NativeDom)
    (Q : NativePost) : Prop :=
  img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63 ∧
  ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
    HostConfExRo M img entry abi domOk maxNativeStack ∧
    (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      ∀ off, img.entry? entry = some off → off < img.codeSize →
        ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
          ConformingCallRo M img baseAddr abi ins inBufs scrBufs s ra bound R →
          Eventually (step1Ro img baseAddr)
            (ReturnPost M s ra bound (Eq (img.roMemAt baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
            (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))))

/-- Construct an architecture's closed `RoNativeSem` (`wp_mono`, `wp_sound`, `wp_total`) from its
NX single-step relations `step1Ro` and `stepRelRo`. -/
@[expose] public def mkByteSemRo (M : NativeMachine)
    (step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop)
    (stepRelRo : RoCodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop)
    (hsound : ∀ {img baseAddr s st' P},
      step1Ro img baseAddr s P → stepRelRo img baseAddr s st' → P st')
    (hexists : ∀ {img baseAddr s P},
      step1Ro img baseAddr s P → ∃ st', stepRelRo img baseAddr s st' ∧ P st')
    (hstutter : ∀ {img : RoCodeImage} {baseAddr ra},
      img.codeSize ≤ img.text.size → RaOutsideImage baseAddr img.text.size ra →
      ∀ st st', M.abi.T.mach.pc st = M.toAddr ra → (stepRelRo img baseAddr st st' ↔ st' = st)) :
    RoNativeSem where
  arch := M.arch
  mayReturn := ByteSemRoMayReturnCore M stepRelRo
  wp := ByteSemRoWpCore M step1Ro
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
    have hev : Eventually (step1Ro img baseAddr)
        (fun st => M.abi.T.mach.pc st = M.toAddr ra ∧
          ∃ outs : NativeOutputs,
            ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st)) scrBufs abi.outs outs ∧
            Q ins ⟨M.abi.retGpr (M.abi.T.mach.data st), outs⟩)
        (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) :=
      eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
        (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨outs', houts', hq⟩ := eventually_sound_at_ra (e := ())
      (step1 := fun _ => step1Ro img baseAddr) (stepRel := fun _ => stepRelRo img baseAddr)
      (pc := M.abi.T.mach.pc) hsound (hstutter (Nat.le_trans hcr hrt) hconfMax.2.ra_outside)
      hev hsteps hpc
    have houtsEq : outs' = obs.outs := houts'.unique houtsObs
    rcases obs with ⟨rc, outs⟩
    dsimp only at hrc houtsEq; rw [hrc, houtsEq] at hq; exact hq
  wp_total := by
    intro img entry abi domOk Q ins ⟨hcr, hrt, hsz, bound, hle, hM, hconfEx, hcall⟩ hdom
    obtain ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hent, hoff, hconfMax⟩ :=
      hconfEx ins hdom
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    obtain ⟨st', hsteps, hpost⟩ := eventually_exists_steps (e := ())
      (step1 := fun _ => step1Ro img baseAddr) (stepRel := fun _ => stepRelRo img baseAddr)
      hexists (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨hpc, _, _, ⟨outs, houts, _⟩, _⟩ := hpost
    exact ⟨⟨M.abi.retGpr (M.abi.T.mach.data st'), outs⟩,
      baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hcr, hrt, hsz, hfit, hent, hoff, hconfMax, hsteps, hpc, rfl, houts⟩

/-! ## 3. Low/High Memory Disjointness & Page-Aligned Conforming Call-Site Builder -/

/-- Any byte range strictly below `2^63` is disjoint from any non-wrapping range at `≥ 2^63`. -/
public theorem mem_at_disj_low_high {bs1 bs2 : List UInt8} {a1 a2 : BitVec 64}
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

/-- Construct an explicit 4 KiB page-aligned (`baseAddr = 2^63`) NX conforming call site for any
`nativeArenaDom`-valid input on any `NativeMachine` equipped with `LowInitStateOk`. -/
public theorem conformingCallRo_of_dom_core (M : NativeMachine)
    {L : LowInitStateOps M.abi} (hBaseEq : L.arenaBase = M.arenaBase)
    (hL : LowInitStateOk M.addrEq L)
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {maxBytes : Nat}
    (_hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hmax : maxBytes ≤ maxNativeArenaBytes) :
    HostConfExRo M img entry abi (nativeArenaDom abi maxBytes) maxNativeStack := by
  intro ins hdom
  obtain ⟨off, hoffEq, hoffLt⟩ := hent
  have habiWf : abi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxBytes := by
    have hx := NativeAbi.extra_of_guardDom hdom; simpa using hx
  let inList : List (List UInt8) := ins.toList
  let scrList : List (List UInt8) := abi.scratch.toList.map fun n => List.replicate n 0
  let inBufs := layoutBufs M.arenaBase inList
  let scrPtr0 : BitVec 64 := M.arenaBase + BitVec.ofNat 64 inList.flatten.length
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
  let s0 := L.mkInit payload (argVal 0) (argVal 1) (argVal 2) (argVal 3) (argVal 4) (argVal 5)
  let roMem := img.roMemAt baseAddr
  let s := L.setMem s0 ((M.abi.T.mach.mem s0).union roMem)
  have hroLen : img.rodataList.length = img.text.size - img.rodataOff := by
    simp only [RoCodeImage.rodataList, RoCodeImage.rodataBytes, Array.length_toList]
    change (img.text.extract img.rodataOff img.text.size).size = img.text.size - img.rodataOff
    rw [ByteArray.size_extract]; omega
  have hroAddrNat : (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff).toNat =
      2 ^ 63 + img.rodataOff := by
    have hb : baseAddr.toBitVec.toNat = 2 ^ 63 := hbaseNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb]; omega
  have hdisj : (M.abi.T.mach.mem s0).inter roMem = ∅ := by
    rw [hL.mem_eq]
    exact mem_at_disj_low_high (hL.mem_below_2pow63 hpayLen) (by omega) (by omega)
  have hpayMem : (arenaMem inBufs ⋆ arenaMem scrBufs) (payload.At M.arenaBase) := by
    have h1 := layoutBufs_arenaMem M.arenaBase (inList ++ scrList)
      (by change payload.length ≤ 2 ^ 64; unfold maxNativeArenaBytes at hpayLen; omega)
    rwa [layoutBufs_append, arenaMem_append] at h1
  let R0 : Mem 64 → Prop :=
    Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At L.loAddr)
  have hsplit0 := hL.mem_split hpayLen (argVal 0) (argVal 1) (argVal 2)
    (argVal 3) (argVal 4) (argVal 5)
  rw [hBaseEq] at hsplit0
  have hs0Mem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      M.abi.entryFrame s (M.toAddr 0x1234) maxNativeStack ⋆ R0) (M.abi.T.mach.mem s0) := by
    rw [hL.entryFrame_setMem]
    exact sep_mono (fun _ hL' => sep_mono (fun _ heq => heq ▸ hpayMem) hL') hsplit0
  have hsMem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      M.abi.entryFrame s (M.toAddr 0x1234) maxNativeStack ⋆
      (Eq (img.roMemAt baseAddr) ⋆ R0)) (M.abi.T.mach.mem s) := by
    have hcomb : (((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
        M.abi.entryFrame s (M.toAddr 0x1234) maxNativeStack ⋆ R0) ⋆
        Eq roMem) (M.abi.T.mach.mem s) :=
      sep_iff.mpr ⟨M.abi.T.mach.mem s0, roMem, (hL.mem_setMem _ _).symm, hdisj, hs0Mem, rfl⟩
    exact sep_cast hcomb (by ac_rfl)
  have hscrPtr0 : scrPtr0.toNat = M.arenaBase.toNat + inList.flatten.length := by
    change (M.arenaBase + BitVec.ofNat 64 inList.flatten.length).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hfitA := M.arenaBase_fit.2
    unfold maxNativeArenaBytes at hmax hfitA; omega
  have hargs0 := hL.args_eq payload (argVal 0) (argVal 1) (argVal 2)
    (argVal 3) (argVal 4) (argVal 5)
  refine ⟨baseAddr, off, inBufs, scrBufs, s, 0x1234, R0, hfit, hoffEq, hoffLt, hbaseAlign, {
    matches_inputs := ⟨by simp [inBufs, inList, layoutBufs_length], fun i hi => by
      have h := layoutBufs_getElem_snd M.arenaBase inList i (by simpa [inList] using hi)
      simpa [inBufs, inList] using h⟩
    matches_scratch := ⟨by simp [scrBufs, scrList, layoutBufs_length], fun j hj => by
      have h := layoutBufs_getElem_snd scrPtr0 scrList j (by simpa [scrList] using hj)
      simpa [scrBufs, scrList] using h⟩
    no_wrap_in := layoutBufs_noWrap M.arenaBase inList (by
      have hfitA := M.arenaBase_fit.2
      unfold maxNativeArenaBytes at hmax hfitA; omega)
    no_wrap_scr := layoutBufs_noWrap scrPtr0 scrList (by
      rw [hscrPtr0]
      have hfitA := M.arenaBase_fit.2
      unfold maxNativeArenaBytes at hmax hfitA; omega)
    abi_wf := habiWf
    ra_outside := Or.inl (by rw [hbaseNat]; decide)
    args_in := fun i hi h6 => by
      rw [hL.argAt_setMem]
      match i, h6 with
      | 0, _ => exact hargs0.1.trans (dite_eq_left hi)
      | 1, _ => exact hargs0.2.1.trans (dite_eq_left hi)
      | 2, _ => exact hargs0.2.2.1.trans (dite_eq_left hi)
      | 3, _ => exact hargs0.2.2.2.1.trans (dite_eq_left hi)
      | 4, _ => exact hargs0.2.2.2.2.1.trans (dite_eq_left hi)
      | 5, _ => exact hargs0.2.2.2.2.2.trans (dite_eq_left hi)
    stack_pre := by rw [hL.stackPre_setMem]; exact hL.stack_pre _ _ _ _ _ _ _
    mem_sep := hsMem }⟩

/-! ## 4. Generic Data-Only Tail Directives, `roTailDirsAuxGen`, & Layout Helpers -/

/-- Every directive in `ds` is `.label` or `.byteArray` (contains zero instructions or words). -/
@[expose] public def isDataOnlyProgGen {Instr Const : Type}
    (ds : Kraken.Program Instr Const) : Bool :=
  ds.all fun
    | .label _ => true
    | .byteArray _ => true
    | _ => false

/-- Total byte size of a data-only directive list (`.label` = 0, `.byteArray bs` = `bs.size`). -/
@[expose] public def dataOnlySizeGen {Instr Const : Type}
    (ds : Kraken.Program Instr Const) : Nat :=
  (ds.map fun
    | .byteArray bs => bs.size
    | _ => 0).sum

/-- Check whether a directive is `.label nm`. -/
@[expose] public def isLabelNamedGen {Instr Const : Type} (nm : String) :
    Kraken.Directive Instr Const → Bool
  | .label l => l == nm
  | _ => false

/-- Decidable monotonicity/bounds check on `.rodata` entry offsets `[cur, total)`. -/
@[expose] public def roEntriesOrdered (cur total : Nat) :
    List (String × Nat × Nat × Nat) → Bool
  | [] => decide (cur ≤ total)
  | (_, absOff, sz, _) :: rest =>
    decide (cur ≤ absOff ∧ absOff + sz ≤ total) && roEntriesOrdered (absOff + sz) total rest

/-- Build trailing `.byteArray` / `.label` directives slicing `bytes` from `cur` to `bytes.size`
with `.label nm` placed at each entry's exact offset `absOff`. -/
@[expose] public def roTailDirsAuxGen {Instr Const : Type} (bytes : ByteArray) (cur : Nat) :
    List (String × Nat × Nat × Nat) → Kraken.Program Instr Const
  | [] =>
    if cur < bytes.size then [.byteArray (bytes.extract cur bytes.size)] else []
  | (nm, absOff, sz, _) :: rest =>
    let preDir : Kraken.Program Instr Const :=
      if cur < absOff then [.byteArray (bytes.extract cur absOff)] else []
    let dataDir : Kraken.Program Instr Const :=
      if 0 < sz then [.byteArray (bytes.extract absOff (absOff + sz))] else []
    preDir ++ (.label nm :: dataDir) ++ roTailDirsAuxGen bytes (absOff + sz) rest

public theorem roTailDirsAuxGen_dataOnly {Instr Const : Type} (bytes : ByteArray) :
    ∀ (cur : Nat) (es : List (String × Nat × Nat × Nat)),
      isDataOnlyProgGen (Instr := Instr) (Const := Const) (roTailDirsAuxGen bytes cur es) = true
  | cur, [] => by unfold roTailDirsAuxGen isDataOnlyProgGen; split <;> rfl
  | cur, (_, absOff, sz, _) :: rest => by
    unfold roTailDirsAuxGen isDataOnlyProgGen
    simp only [List.all_append, List.all_cons, Bool.and_eq_true]
    refine ⟨⟨by split <;> rfl, trivial, by split <;> rfl⟩,
      roTailDirsAuxGen_dataOnly bytes (absOff + sz) rest⟩

public theorem roTailDirsAuxGen_size_sum {Instr Const : Type}
    (dirSize : Kraken.Directive Instr Const → Nat)
    (hLbl : ∀ l, dirSize (.label l) = 0)
    (hBytes : ∀ bs, dirSize (.byteArray bs) = bs.size)
    (bytes : ByteArray) :
    ∀ (cur : Nat) (es : List (String × Nat × Nat × Nat)),
      roEntriesOrdered cur bytes.size es = true →
      ((roTailDirsAuxGen (Instr := Instr) (Const := Const) bytes cur es).map dirSize).sum =
        bytes.size - cur
  | cur, [], hord => by
    simp only [roEntriesOrdered, decide_eq_true_eq] at hord
    unfold roTailDirsAuxGen
    split
    · simp only [List.map_singleton, List.sum_singleton, hBytes, ByteArray.size_extract]; omega
    · simp only [List.map_nil, List.sum_nil]; omega
  | cur, (_, absOff, sz, _) :: rest, hord => by
    simp only [roEntriesOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord
    rcases hord with ⟨⟨_, _⟩, hrest⟩
    have ih := roTailDirsAuxGen_size_sum dirSize hLbl hBytes bytes (absOff + sz) rest hrest
    unfold roTailDirsAuxGen
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hLbl]
    rw [ih]
    have hpre : ((if cur < absOff
        then [Kraken.Directive.byteArray (Instr := Instr) (Const := Const)
          (bytes.extract cur absOff)]
        else []).map dirSize).sum = absOff - cur := by
      split
      · simp only [List.map_singleton, List.sum_singleton, hBytes, ByteArray.size_extract]; omega
      · simp only [List.map_nil, List.sum_nil]; omega
    have hdat : ((if 0 < sz
        then [Kraken.Directive.byteArray (Instr := Instr) (Const := Const)
          (bytes.extract absOff (absOff + sz))]
        else []).map dirSize).sum = sz := by
      split
      · simp only [List.map_singleton, List.sum_singleton, hBytes, ByteArray.size_extract]; omega
      · simp only [List.map_nil, List.sum_nil]; omega
    rw [hpre, hdat]; omega

public theorem roTailDirsAuxGen_has_label {Instr Const : Type}
    (dirSize : Kraken.Directive Instr Const → Nat)
    (hLbl : ∀ l, dirSize (.label l) = 0)
    (hBytes : ∀ bs, dirSize (.byteArray bs) = bs.size)
    (bytes : ByteArray) :
    ∀ (cur : Nat) (es : List (String × Nat × Nat × Nat)),
      roEntriesOrdered cur bytes.size es = true →
      ∀ e ∈ es, ∃ j < (roTailDirsAuxGen (Instr := Instr) (Const := Const) bytes cur es).length,
        (roTailDirsAuxGen (Instr := Instr) (Const := Const) bytes cur es)[j]? =
          some (.label e.1) ∧
        cur + (((roTailDirsAuxGen (Instr := Instr) (Const := Const) bytes cur es).take j).map
          dirSize).sum = e.2.1
  | _, [], _, _, hm => nomatch hm
  | cur, (nm, absOff, sz, al) :: rest, hord, e, hm => by
    simp only [roEntriesOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord
    rcases hord with ⟨⟨_, _⟩, hrest⟩
    let preDir : Kraken.Program Instr Const :=
      if cur < absOff then [.byteArray (bytes.extract cur absOff)] else []
    let dataDir : Kraken.Program Instr Const :=
      if 0 < sz then [.byteArray (bytes.extract absOff (absOff + sz))] else []
    have hpreSum : (preDir.map dirSize).sum = absOff - cur := by
      dsimp only [preDir]; split
      · simp only [List.map_singleton, List.sum_singleton, hBytes, ByteArray.size_extract]; omega
      · simp only [List.map_nil, List.sum_nil]; omega
    have hdatSum : (dataDir.map dirSize).sum = sz := by
      dsimp only [dataDir]; split
      · simp only [List.map_singleton, List.sum_singleton, hBytes, ByteArray.size_extract]; omega
      · simp only [List.map_nil, List.sum_nil]; omega
    rcases List.mem_cons.mp hm with rfl | hm'
    · refine ⟨preDir.length, ?_, ?_, ?_⟩
      · change preDir.length < (preDir ++ (Kraken.Directive.label nm :: dataDir) ++
          roTailDirsAuxGen (Instr := Instr) (Const := Const) bytes (absOff + sz) rest).length
        simp only [List.length_append, List.length_cons]; omega
      · change (preDir ++ (Kraken.Directive.label nm :: dataDir) ++
          roTailDirsAuxGen (Instr := Instr) (Const := Const) bytes (absOff + sz)
            rest)[preDir.length]? = some (Kraken.Directive.label nm)
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      · change cur + (((preDir ++ (Kraken.Directive.label nm :: dataDir) ++
          roTailDirsAuxGen (Instr := Instr) (Const := Const) bytes (absOff + sz) rest).take
            preDir.length).map dirSize).sum = absOff
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_refl _),
          List.take_of_length_le (Nat.le_refl _), hpreSum]; omega
    · obtain ⟨j', hj', hget', hoff'⟩ :=
        roTailDirsAuxGen_has_label dirSize hLbl hBytes bytes (absOff + sz) rest hrest e hm'
      let pfx := preDir ++ (.label nm :: dataDir)
      refine ⟨pfx.length + j', ?_, ?_, ?_⟩
      · dsimp only [roTailDirsAuxGen, pfx, preDir, dataDir]
        simp only [List.length_append]; omega
      · change (pfx ++ roTailDirsAuxGen bytes (absOff + sz) rest)[pfx.length + j']? = _
        rw [List.getElem?_append_right (Nat.le_add_right _ _),
          show pfx.length + j' - pfx.length = j' by omega]
        exact hget'
      · change cur + (((pfx ++ roTailDirsAuxGen bytes (absOff + sz) rest).take
          (pfx.length + j')).map dirSize).sum = e.2.1
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
          show pfx.length + j' - pfx.length = j' by omega, List.map_append, List.sum_append]
        have hpfxSum : (pfx.map dirSize).sum = (absOff - cur) + sz := by
          simp only [pfx, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            hLbl, hpreSum, hdatSum]; omega
        rw [hpfxSum]; omega

public theorem roTailDirsAuxGen_slice_ok {Instr Const : Type}
    (dirSize : Kraken.Directive Instr Const → Nat)
    (hLbl : ∀ l, dirSize (.label l) = 0)
    (hBytes : ∀ bs, dirSize (.byteArray bs) = bs.size)
    (bytes : ByteArray) :
    ∀ (cur : Nat) (es : List (String × Nat × Nat × Nat)),
      roEntriesOrdered cur bytes.size es = true →
      ∀ (j : Nat) (d : Kraken.Directive Instr Const),
        (roTailDirsAuxGen bytes cur es)[j]? = some d →
        let off := cur + (((roTailDirsAuxGen bytes cur es).take j).map dirSize).sum
        match d with
        | .label _ => True
        | .byteArray bs => (bytes.extract off (off + bs.size)).data.toList = bs.data.toList
        | .instr _ => False
        | .word _ _ => False
  | cur, [], hord, j, d, hgd => by
    simp only [roEntriesOrdered, decide_eq_true_eq] at hord
    unfold roTailDirsAuxGen at hgd ⊢
    split at hgd
    · rename_i hlt
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hgd; subst hgd
        simp only [hlt, ↓reduceIte, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
          ByteArray.size_extract]
        have heq : cur + (min bytes.size bytes.size - cur) = bytes.size := by omega
        rw [heq]
      | succ _ => simp at hgd
    · simp at hgd
  | cur, (nm, absOff, sz, al) :: rest, hord, j, d, hgd => by
    simp only [roEntriesOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord
    rcases hord with ⟨⟨_, _⟩, hrest⟩
    let preDir : Kraken.Program Instr Const :=
      if cur < absOff then [.byteArray (bytes.extract cur absOff)] else []
    let dataDir : Kraken.Program Instr Const :=
      if 0 < sz then [.byteArray (bytes.extract absOff (absOff + sz))] else []
    have hpreSum : (preDir.map dirSize).sum = absOff - cur := by
      dsimp only [preDir]; split
      · simp only [List.map_singleton, List.sum_singleton, hBytes, ByteArray.size_extract]; omega
      · simp only [List.map_nil, List.sum_nil]; omega
    have hdatSum : (dataDir.map dirSize).sum = sz := by
      dsimp only [dataDir]; split
      · simp only [List.map_singleton, List.sum_singleton, hBytes, ByteArray.size_extract]; omega
      · simp only [List.map_nil, List.sum_nil]; omega
    let pfx := preDir ++ (.label nm :: dataDir)
    let tail := roTailDirsAuxGen (Instr := Instr) (Const := Const) bytes (absOff + sz) rest
    have hsplitEq : roTailDirsAuxGen bytes cur ((nm, absOff, sz, al) :: rest) = pfx ++ tail := rfl
    rw [hsplitEq] at hgd ⊢
    by_cases hjp : j < pfx.length
    · rw [List.getElem?_append_left hjp] at hgd
      rw [List.take_append_of_le_length (Nat.le_of_lt hjp)]
      by_cases hj0 : j < preDir.length
      · rw [List.getElem?_append_left hj0] at hgd
        have hlt : cur < absOff := by dsimp only [preDir] at hj0; split at hj0 <;> simp_all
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
          rw [hsub] at hgd; simp only [List.getElem?_cons_zero, Option.some.injEq] at hgd
          subst hgd; trivial
        | succ n =>
          rw [hsub] at hgd; simp only [List.getElem?_cons_succ] at hgd
          have hszPos : 0 < sz := by
            dsimp only [dataDir] at hgd; split at hgd
            · assumption
            · simp at hgd
          cases n with
          | zero =>
            simp only [dataDir, hszPos, ↓reduceIte, List.getElem?_cons_zero,
              Option.some.injEq] at hgd
            subst hgd
            have htakeSum : ((pfx.take j).map dirSize).sum = absOff - cur := by
              simp only [pfx]
              rw [List.take_append, List.take_of_length_le hge0, hsub, List.map_append,
                List.sum_append, hpreSum]
              simp [hLbl]
            rw [htakeSum]; simp only [ByteArray.size_extract]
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
      have hpfxSum : (pfx.map dirSize).sum = (absOff - cur) + sz := by
        simp only [pfx, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          hLbl, hpreSum, hdatSum]; omega
      rw [hpfxSum]
      have hcurEq :
          cur + (absOff - cur + sz + ((tail.take (j - pfx.length)).map dirSize).sum) =
          (absOff + sz) + ((tail.take (j - pfx.length)).map dirSize).sum := by omega
      have ih := roTailDirsAuxGen_slice_ok dirSize hLbl hBytes bytes (absOff + sz) rest hrest
        (j - pfx.length) d hgd
      cases d with
      | label _ => trivial
      | byteArray bs => dsimp only [tail] at hcurEq ⊢; rw [hcurEq]; exact ih
      | instr _ => exact ih
      | word _ _ => exact ih

/-- Decomposition of `sizeBefore` across `code ++ roDirs` when `roDirs` is data-only. -/
public theorem sizeBefore_append_dataOnly_gen {Instr Const : Type}
    (exe : Kraken.Executable Instr Const) (code roDirs : Kraken.Program Instr Const)
    (hprog : (Kraken.Executable.program exe).map Kraken.Sized.directive = code ++ roDirs)
    (hsizeLbl : ∀ k (hk : k < (Kraken.Executable.program exe).length) lbl,
      (Kraken.Executable.program exe)[k].directive = .label lbl →
      (Kraken.Executable.program exe)[k].size = 0)
    (hsizeBytes : ∀ k (hk : k < (Kraken.Executable.program exe).length) bs,
      (Kraken.Executable.program exe)[k].directive = .byteArray bs →
      (Kraken.Executable.program exe)[k].size = bs.size)
    (hdata : isDataOnlyProgGen roDirs = true) :
    Kraken.Executable.sizeBefore exe (code.length + roDirs.length) =
      Kraken.Executable.sizeBefore exe code.length + dataOnlySizeGen roDirs := by
  have hlen : (Kraken.Executable.program exe).length = code.length + roDirs.length := by
    have := congrArg List.length hprog
    simp only [List.length_map, List.length_append] at this; exact this
  have haux : ∀ n ≤ roDirs.length,
      Kraken.Executable.sizeBefore exe (code.length + n) =
        Kraken.Executable.sizeBefore exe code.length + dataOnlySizeGen (roDirs.take n) := by
    intro n hn
    induction n with
    | zero => simp [dataOnlySizeGen]
    | succ n ih =>
      have hn' : n < roDirs.length := by omega
      have hk : code.length + n < (Kraken.Executable.program exe).length := by omega
      have hget : (Kraken.Executable.program exe)[code.length + n]? =
          some ((Kraken.Executable.program exe)[code.length + n]'hk) := List.getElem?_eq_getElem hk
      rw [show code.length + (n + 1) = (code.length + n) + 1 by omega,
        Kraken.Executable.sizeBefore_succ exe hget, ih (by omega)]
      have hdEq :
          ((Kraken.Executable.program exe)[code.length + n]'hk).directive = roDirs[n]'hn' := by
        have h1 : ((Kraken.Executable.program exe).map Kraken.Sized.directive)[code.length + n]? =
            (code ++ roDirs)[code.length + n]? := congrArg (·[code.length + n]?) hprog
        rw [List.getElem?_map, hget, Option.map_some,
          List.getElem?_append_right (Nat.le_add_right _ _),
          show code.length + n - code.length = n by omega, List.getElem?_eq_getElem hn'] at h1
        exact Option.some.inj h1
      have hdo := List.all_eq_true.mp hdata (roDirs[n]'hn') (List.getElem_mem hn')
      rw [List.take_succ_eq_append_getElem hn']
      dsimp only [dataOnlySizeGen]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      cases hd : roDirs[n]'hn' with
      | label lbl => simp [hsizeLbl (code.length + n) hk lbl (hdEq.trans hd)]
      | byteArray bs => simp [hsizeBytes (code.length + n) hk bs (hdEq.trans hd)]; omega
      | instr _ | word _ _ => rw [hd] at hdo; cases hdo
  have hfin := haux roDirs.length (Nat.le_refl _)
  rwa [List.take_of_length_le (Nat.le_refl _)] at hfin

/-- Generic `List.mapM` membership unpacker for symbol-offset entry tables. -/
public theorem mapM_lookup_entries_mem {lookup : String → Option Nat} {errMsg : String → String} :
    ∀ (gs : List String) (es : List (String × Nat)),
      gs.mapM (fun g => match lookup g with
        | some off => Except.ok (g, off)
        | none => Except.error (errMsg g)) = .ok es →
      ∀ e ∈ es, lookup e.1 = some e.2
  | [], es, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; intro _ hm; cases hm
  | g :: gs, es, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hg : lookup g with
    | none => rw [hg] at h; cases h
    | some off =>
      rw [hg] at h; dsimp only at h
      cases htl : List.mapM (m := Except String) (fun g => match lookup g with
          | some off => Except.ok (g, off)
          | none => Except.error (errMsg g)) gs with
      | error _ => rw [htl] at h; cases h
      | ok tl =>
        rw [htl] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        intro e hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hg
        · exact mapM_lookup_entries_mem gs tl htl e hm'

/-- Unpack `RoCodeImage.entry?` into membership in `img.entries`. -/
public theorem roImage_entry?_mem (img : RoCodeImage) {entry : String} {off : Nat}
    (hent : img.entry? entry = some off) : (entry, off) ∈ img.entries := by
  unfold RoCodeImage.entry? at hent
  cases hf : img.entries.find? (·.1 == entry) with
  | none => rw [hf] at hent; cases hent
  | some p =>
    rw [hf] at hent; simp only [Option.map_some, Option.some.injEq] at hent
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : p.1 = entry := by simpa using List.find?_some hf
    rcases p with ⟨a, b⟩; dsimp only at h2 hent; subst h2; subst hent; exact h1

/-- Shared `Target.RoAddrOk` proof for `img.roStateAt baseAddr` whenever every `e ∈ img.roEntries`
resolves in `h` to `baseAddr + Int64.ofNat e.2.1`. -/
public theorem roAddrOk_of_roEntries (T : Target) (img : RoCodeImage) (baseAddr : Int64)
    (h : T.mach.Host)
    (hlbl : ∀ e ∈ img.roEntries,
      T.mach.addrBits (T.mach.labelAddr h e.1) = (baseAddr + Int64.ofNat e.2.1).toBitVec) :
    T.RoAddrOk h (img.roStateAt baseAddr) := by
  intro sym a haddr
  unfold RoCodeImage.roStateAt RoCodeImage.roEntry? at haddr
  dsimp only at haddr
  cases hfind : img.roEntries.find? (fun e => e.1 == sym) with
  | none => rw [hfind] at haddr; cases haddr
  | some e =>
    rw [hfind] at haddr; simp only [Option.map_some, Option.some.injEq] at haddr
    have hmemE : e ∈ img.roEntries := List.mem_of_find?_eq_some hfind
    have hnameEq : e.1 = sym := beq_iff_eq.mp (by simpa using List.find?_some hfind)
    have hbits := hlbl e hmemE
    rw [hnameEq] at hbits
    rw [hbits, ← haddr]
    simp [Int64.toBitVec_add, Int64.toBitVec_ofNat']

/-! ## 5. Generic Host-vs-NX-Byte Trace Equivalence & `spec_byteSemRo_of_fnSpecRo` Bridge -/

/-- Data/predicate fields of an architecture's pinned-host vs. NX `stepBRo` interface. Kept
separate from `ByteSemRoBridge : Prop` so proof axioms add zero constructor/recursor bloat. -/
public structure ByteSemRoOps (Instr Const : Type) (Eff : Type _) where
  mach : NativeMachine
  RoLoaded : RoCodeImage → Int64 → mach.abi.T.mach.Host → Prop
  HostExtra : Int64 → mach.abi.T.mach.Host → Prop := fun _ _ => True
  ImageExtra : RoCodeImage → Prop := fun _ => True
  BaseOk : Int64 → Prop := fun _ => True
  CodeClean : Kraken.Program Instr Const → Prop
  byteSemRo : RoNativeSem
  stepBRoDone : RoCodeImage → Int64 → mach.abi.T.mach.State → Eff
  doneEff : mach.abi.T.mach.State → Eff
  effAll : Eff → (mach.abi.T.mach.State → Prop) → Prop
  progOf : mach.abi.T.mach.Host → Kraken.Program Instr Const
  layoutOf : (h : mach.abi.T.mach.Host) → Kraken.Layout (progOf h)
  exeOf : mach.abi.T.mach.Host → Kraken.Executable Instr Const
  interpOf : mach.abi.T.mach.Host →
    List (Kraken.Sized (Kraken.Directive Instr Const)) →
    mach.abi.T.mach.MData → Int64 → (Int64 → mach.abi.T.mach.MData → Eff) → Eff

/-- Single-step pinned-host `Effects` expression derived from `O.interpOf`. -/
@[expose] public def ByteSemRoOps.stepDone {Instr Const : Type} {Eff : Type _}
    (O : ByteSemRoOps Instr Const Eff) (h : O.mach.abi.T.mach.Host)
    (st : O.mach.abi.T.mach.State) : Eff :=
  O.interpOf h
    (Kraken.Executable.directivesAtAddress (O.exeOf h) (O.mach.addrEq ▸ O.mach.abi.T.mach.pc st))
    (O.mach.abi.T.mach.data st) (O.mach.addrEq ▸ O.mach.abi.T.mach.pc st)
    (fun pc' s' => O.doneEff (O.mach.abi.T.mach.mkState s' (O.mach.toAddr pc')))

/-- Single-directive pinned-host `Effects` step at directive `d` of index `k`. -/
@[expose] public def ByteSemRoOps.stepOne {Instr Const : Type} {Eff : Type _}
    (O : ByteSemRoOps Instr Const Eff) (h : O.mach.abi.T.mach.Host)
    (st : O.mach.abi.T.mach.State) (d : Kraken.Directive Instr Const) (k : Nat) : Eff :=
  O.interpOf h [{ directive := d, size := (O.layoutOf h).size k }]
    (O.mach.abi.T.mach.data st) (O.mach.addrEq ▸ O.mach.abi.T.mach.pc st)
    (fun pc' s' => O.doneEff (O.mach.abi.T.mach.mkState s' (O.mach.toAddr pc')))

@[expose] public def ByteSemRoOps.StepInertLaw {Instr Const : Type} {Eff : Type _}
    (O : ByteSemRoOps Instr Const Eff) : Prop :=
  ∀ h k d ds data pc ret,
    (O.progOf h)[k]? = some d → (O.layoutOf h).size k = 0 →
    O.interpOf h (Kraken.Sized.mk d ((O.layoutOf h).size k) :: ds) data pc ret =
      O.interpOf h ds data (pc + Int64.ofNat ((O.layoutOf h).size k)) ret

@[expose] public def ByteSemRoOps.PreDirLaw {Instr Const : Type} {Eff : Type _}
    (O : ByteSemRoOps Instr Const Eff) : Prop :=
  ∀ h {k c}, (Kraken.Executable.program (O.exeOf h))[k]? = some c → 0 < c.size →
    ∃ pre, Kraken.Executable.directivesAtAddress (O.exeOf h)
      (Kraken.Executable.addrOf (O.exeOf h) k) = pre ++ [c] ∧ ∀ x ∈ pre, x.size = 0

@[expose] public def ByteSemRoOps.StepInstrRoLaw {Instr Const : Type} {Eff : Type _}
    (O : ByteSemRoOps Instr Const Eff) : Prop :=
  ∀ {img : RoCodeImage} {baseAddr : Int64} {h : O.mach.abi.T.mach.Host}
    {code tail : Kraken.Program Instr Const} {st : O.mach.abi.T.mach.State} {k : Nat} {ins : Instr},
    O.progOf h = code ++ tail →
    O.HostExtra baseAddr h →
    Kraken.Executable.sizeBefore (O.exeOf h) code.length = img.codeSize →
    img.codeSize ≤ img.text.size →
    O.ImageExtra img →
    O.BaseOk baseAddr →
    O.RoLoaded img baseAddr h →
    O.CodeClean code →
    k < code.length →
    code[k]? = some (.instr ins) →
    (O.progOf h)[k]? = some (.instr ins) →
    Kraken.Executable.sizeBefore (O.exeOf h) k + (O.layoutOf h).size k ≤ img.codeSize →
    O.mach.abi.T.mach.pc st = O.mach.toAddr (Kraken.Executable.addrOf (O.exeOf h) k) →
    O.stepOne h st (.instr ins) k = O.stepBRoDone img baseAddr st

@[expose] public def ByteSemRoOps.WpRoLaw {Instr Const : Type} {Eff : Type _}
    (O : ByteSemRoOps Instr Const Eff) : Prop :=
  ∀ img entry abi domOk Q,
    O.byteSemRo.wp img entry abi domOk Q ↔
      ByteSemRoWpCore O.mach (fun img baseAddr s P => O.effAll (O.stepBRoDone img baseAddr s) P)
        img entry abi domOk Q

/-- Proof axioms (`Prop`) pairing a `ByteSemRoOps` instance with its pinned-host vs. NX `stepBRo`
simulation laws, factoring the entire NX trace induction and `FnSpecRo` lifting once. -/
public structure ByteSemRoBridge {Instr Const : Type} {Eff : Type _}
    (O : ByteSemRoOps Instr Const Eff) : Prop where
  hBaseOf4096 : ∀ {baseAddr : Int64}, baseAddr.toUInt64.toNat % 4096 = 0 → O.BaseOk baseAddr
  hImageOfSz63 : ∀ {img : RoCodeImage}, img.text.size < 2 ^ 63 → O.ImageExtra img
  hDoneMk : ∀ st,
    O.doneEff (O.mach.abi.T.mach.mkState (O.mach.abi.T.mach.data st)
      (O.mach.toAddr (O.mach.addrEq ▸ O.mach.abi.T.mach.pc st))) = O.doneEff st
  hStep1 : ∀ h st Q, O.mach.abi.T.mach.step h st Q = O.effAll (O.stepDone h st) Q
  hallDone : ∀ st Q, O.effAll (O.doneEff st) Q → Q st
  hExeGetElem : ∀ h k, (Kraken.Executable.program (O.exeOf h))[k]? =
    Option.map (fun d => Kraken.Sized.mk d ((O.layoutOf h).size k)) (O.progOf h)[k]?
  hLoadStart : ∀ {img baseAddr h},
    O.RoLoaded img baseAddr h → Kraken.Executable.startAddr (O.exeOf h) = baseAddr
  hLoadFits : ∀ {img baseAddr h},
    O.RoLoaded img baseAddr h → baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64
  hEntryLabel : ∀ {img baseAddr h entry off},
    O.RoLoaded img baseAddr h → img.entry? entry = some off →
    O.mach.abi.T.mach.labelAddr h entry = O.mach.toAddr (baseAddr + Int64.ofNat off)
  hPcIff : ∀ st a,
    O.mach.abi.T.mach.pc st = O.mach.toAddr a ↔ (O.mach.addrEq ▸ O.mach.abi.T.mach.pc st) = a
  hNil : ∀ h data pc ret, O.interpOf h [] data pc ret = ret pc data
  hStepInert : O.StepInertLaw
  hPre : O.PreDirLaw
  hByteArrayFail : ∀ h st Q k bs, (O.progOf h)[k]? = some (.byteArray bs) →
    bs.isEmpty = false → ¬ O.effAll (O.stepOne h st (.byteArray bs) k) Q
  hWordFail : ∀ h st Q k n e, (O.progOf h)[k]? = some (.word (n + 1) e) →
    ¬ O.effAll (O.stepOne h st (.word (n + 1) e) k) Q
  hStepBRoDoneRa : ∀ {img : RoCodeImage} {baseAddr ra},
    img.codeSize ≤ img.text.size → RaOutsideImage baseAddr img.text.size ra →
    ∀ {st}, O.mach.abi.T.mach.pc st = O.mach.toAddr ra →
      O.stepBRoDone img baseAddr st = O.doneEff st
  hStepInstrRo : O.StepInstrRoLaw
  hByteRoWp : O.WpRoLaw
  hByteRoArch : O.byteSemRo.arch = O.mach.arch

namespace ByteSemRoBridge

/-- Single-step equivalence between a pinned `RoLoaded` host (`O.progOf h = code ++ tail` with
data-only `tail`) and NX `O.stepBRoDone` at every positive-size directive along a safe trace. -/
public theorem stepBRo_eq_host_step_of_pos_dir {Instr Const : Type} {Eff : Type _}
    {O : ByteSemRoOps Instr Const Eff} (B : ByteSemRoBridge O)
    {img : RoCodeImage} {baseAddr : Int64} {h : O.mach.abi.T.mach.Host}
    {code tail : Kraken.Program Instr Const}
    (hprog : O.progOf h = code ++ tail)
    (hextra : O.HostExtra baseAddr h)
    (hcodeEnd : Kraken.Executable.sizeBefore (O.exeOf h) code.length = img.codeSize)
    (hcle : img.codeSize ≤ img.text.size)
    (himgEx : O.ImageExtra img)
    (hbase : O.BaseOk baseAddr)
    (hload : O.RoLoaded img baseAddr h)
    (hno : O.CodeClean code)
    (hdata : isDataOnlyProgGen tail = true)
    {st : O.mach.abi.T.mach.State} {Q : O.mach.abi.T.mach.State → Prop}
    (hstep : O.mach.abi.T.mach.step h st Q)
    {k : Nat} {c : Kraken.Sized (Kraken.Directive Instr Const)}
    (hcProg : (Kraken.Executable.program (O.exeOf h))[k]? = some c)
    (hcPos : 0 < c.size)
    (hpc : (O.mach.addrEq ▸ O.mach.abi.T.mach.pc st) = Kraken.Executable.addrOf (O.exeOf h) k) :
    O.stepDone h st = O.stepBRoDone img baseAddr st := by
  let exe := O.exeOf h
  let pcI : Int64 := O.mach.addrEq ▸ O.mach.abi.T.mach.pc st
  obtain ⟨pre, hds, hpre0⟩ := B.hPre h hcProg hcPos
  have hpreMem : ∀ y ∈ pre, y ∈ Kraken.Executable.program exe ∧ y.size = 0 := fun y hy =>
    ⟨mem_program_of_mem_directivesAtAddress (by rw [hds]; simp [hy]), hpre0 y hy⟩
  have hhk := B.hExeGetElem h k; rw [hcProg] at hhk
  cases hpk : (O.progOf h)[k]? with
  | none => rw [hpk] at hhk; cases hhk
  | some d =>
    rw [hpk] at hhk; simp only [Option.map_some, Option.some.injEq] at hhk; subst hhk
    have hpcVal : pcI = exe.addrOf k := hpc
    have hstepEq : O.stepDone h st = O.stepOne h st d k := by
      unfold ByteSemRoOps.stepDone ByteSemRoOps.stepOne
      change O.interpOf h (Kraken.Executable.directivesAtAddress exe pcI)
        (O.mach.abi.T.mach.data st) pcI _ = O.interpOf h _ (O.mach.abi.T.mach.data st) pcI _
      rw [hpcVal, hds]
      exact directivesInterp_append_inert_of_size_zero (O.progOf h) (O.layoutOf h) exe
        (B.hExeGetElem h) (O.interpOf h) (B.hStepInert h) pre _ _ _ _ hpreMem
    have hs : O.effAll (O.stepOne h st d k) Q := by rw [← hstepEq, ← B.hStep1]; exact hstep
    rw [hstepEq]
    cases d with
    | label _ =>
      have hz : (O.layoutOf h).size k = 0 := by unfold Kraken.Layout.size; rw [hpk]
      change 0 < (O.layoutOf h).size k at hcPos; omega
    | byteArray bs =>
      have hszB : (O.layoutOf h).size k = bs.size := by unfold Kraken.Layout.size; rw [hpk]
      change 0 < (O.layoutOf h).size k at hcPos
      have hneEmpty : bs.isEmpty = false := by
        cases hbs : bs.size with | zero => omega | succ _ => simp [ByteArray.isEmpty, hbs]
      exact False.elim (B.hByteArrayFail h st Q k bs hpk hneEmpty hs)
    | word bytes e =>
      have hszW : (O.layoutOf h).size k = bytes := by unfold Kraken.Layout.size; rw [hpk]
      change 0 < (O.layoutOf h).size k at hcPos
      cases bytes with
      | zero => omega
      | succ n => exact False.elim (B.hWordFail h st Q k n e hpk hs)
    | instr ins =>
      have hkCode : k < code.length := by
        rcases Nat.lt_or_ge k code.length with hlt | hge'
        · exact hlt
        · have hpk' : (code ++ tail)[k]? = some (.instr ins) := hprog ▸ hpk
          rw [List.getElem?_append_right hge'] at hpk'
          have hdo := List.all_eq_true.mp hdata (.instr ins) (List.mem_of_getElem? hpk')
          cases hdo
      have hpkCode : code[k]? = some (.instr ins) := by
        have hpk' : (code ++ tail)[k]? = some (.instr ins) := hprog ▸ hpk
        rwa [List.getElem?_append_left hkCode] at hpk'
      have hnoff := Kraken.Executable.sizeBefore_succ exe hcProg
      have hleCode : Kraken.Executable.sizeBefore exe (k + 1) ≤ img.codeSize := by
        rw [← hcodeEnd]; exact exe.sizeBefore_mono (Nat.succ_le_of_lt hkCode)
      dsimp only [exe] at hnoff hleCode
      exact B.hStepInstrRo hprog hextra hcodeEnd hcle himgEx hbase hload hno hkCode hpkCode hpk
        (by omega) ((B.hPcIff st _).mpr hpc)

/-- Lift any safe host `Eventually (step h)` derivation targeting `ra` (outside the image)
directly to NX `Eventually (step1Ro img baseAddr)`. -/
public theorem eventually_byteStep1Ro_of_host {Instr Const : Type} {Eff : Type _}
    {O : ByteSemRoOps Instr Const Eff} (B : ByteSemRoBridge O)
    {img : RoCodeImage} {baseAddr ra : Int64} {h : O.mach.abi.T.mach.Host}
    {code tail : Kraken.Program Instr Const}
    (hprog : O.progOf h = code ++ tail)
    (hextra : O.HostExtra baseAddr h)
    (hcodeEnd : Kraken.Executable.sizeBefore (O.exeOf h) code.length = img.codeSize)
    (hcle : img.codeSize ≤ img.text.size)
    (himgEx : O.ImageExtra img)
    (hbase : O.BaseOk baseAddr)
    (hload : O.RoLoaded img baseAddr h)
    (hno : O.CodeClean code)
    (hdata : isDataOnlyProgGen tail = true)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : O.mach.abi.T.mach.State → Prop}
    (hP : ∀ st, P st → O.mach.abi.T.mach.pc st = O.mach.toAddr ra)
    {st₀ : O.mach.abi.T.mach.State} (hev : Eventually (O.mach.abi.T.mach.step h) P st₀) :
    Eventually (fun s Q => O.effAll (O.stepBRoDone img baseAddr s) Q) P st₀ := by
  classical
  induction hev with
  | done st hp => exact .done st hp
  | step st Q hs hcont ih =>
    let exe := O.exeOf h
    let pcI : Int64 := O.mach.addrEq ▸ O.mach.abi.T.mach.pc st
    let ds := Kraken.Executable.directivesAtAddress exe pcI
    have heq : O.stepDone h st = O.stepBRoDone img baseAddr st := by
      by_cases hex : ∃ c ∈ ds, 0 < c.size
      · obtain ⟨c, hcDs, hcPos⟩ := hex
        obtain ⟨x, hxTake, rfl⟩ := List.mem_map.mp hcDs
        obtain ⟨hxPred, hxDrop⟩ := mem_takeWhile_pred _ hxTake
        have hxAddr : x.addr = pcI := by simp only [decide_eq_true_eq] at hxPred; exact hxPred
        have hxIn : x ∈ Kraken.Executable.withAddresses exe := mem_dropWhile_mem _ hxDrop
        obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hxIn
        have hget := Kraken.Executable.getElem?_withAddresses_eq exe k
        rw [List.getElem?_eq_getElem hk, hxk] at hget
        cases hpk : (Kraken.Executable.program exe)[k]? with
        | none => rw [hpk] at hget; cases hget
        | some c' =>
          rw [hpk] at hget; simp only [Option.map_some, Option.some.injEq] at hget
          have hcsz : x.toSized = c' := congrArg (·.toSized) hget
          have hpcVal : pcI = Kraken.Executable.addrOf exe k :=
            hxAddr.symm.trans (congrArg (·.addr) hget)
          rw [hcsz] at hcPos
          exact B.stepBRo_eq_host_step_of_pos_dir hprog hextra hcodeEnd hcle himgEx hbase hload
            hno hdata hs hpk hcPos hpcVal
      · have hall0 : ∀ c ∈ ds, c ∈ Kraken.Executable.program exe ∧ c.size = 0 := fun c hc =>
          ⟨mem_program_of_mem_directivesAtAddress hc,
            Nat.eq_zero_of_not_pos fun hp => hex ⟨c, hc, hp⟩⟩
        have hdone : O.stepDone h st = O.doneEff st := by
          unfold ByteSemRoOps.stepDone
          rw [directivesInterp_inert_of_size_zero (O.progOf h) (O.layoutOf h) exe
            (B.hExeGetElem h) (O.interpOf h) (B.hStepInert h) (B.hNil h) ds _ _ _ hall0,
            B.hDoneMk]
        have hpcRa : O.mach.abi.T.mach.pc st = O.mach.toAddr ra :=
          eventually_host_pc_eq_of_step_done (B.hStep1 h) B.hallDone hP (.step st Q hs hcont) hdone
        rw [hdone, B.hStepBRoDoneRa hcle hra hpcRa]
    have hs' : O.effAll (O.stepBRoDone img baseAddr st) Q := by
      rw [← heq, ← B.hStep1]; exact hs
    exact .step st Q hs' ih

/-- Closed host-free NX `RoCodeImage.Spec` lifting theorem (`<= std3`): lifts any per-base
`Target.FnSpecRo` + `RoLoaded` witness directly to `img.Spec O.byteSemRo`. -/
public theorem spec_byteSemRo_of_fnSpecRo {Instr Const : Type} {Eff : Type _}
    {O : ByteSemRoOps Instr Const Eff} (B : ByteSemRoBridge O)
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {code tail : Kraken.Program Instr Const}
    {hostOf : Int64 → O.mach.abi.T.mach.Host}
    (harch : img.arch = O.mach.arch)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (hscr : abi.scratchWellFormed = true)
    (hno : O.CodeClean code)
    (hdata : isDataOnlyProgGen tail = true)
    (hconfEx : HostConfExRo O.mach img entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      O.progOf h = code ++ tail ∧
      O.HostExtra baseAddr h ∧
      Kraken.Executable.sizeBefore (O.exeOf h) code.length = img.codeSize ∧
      O.RoLoaded img baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        O.mach.abi.T.FnSpecRo h (img.roStateAt baseAddr) entry spec bound nX ∧
        (∀ ins, domOk ins = true → ∀ inBufs scrBufs,
          ArenaMatchesInputs inBufs ins →
          ArenaMatchesScratch scrBufs abi.scratch →
          ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
            (img.roMemAt baseAddr).inter m = ∅ →
            spec (nativeArgs inBufs scrBufs abi.args.toList) m
              (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧
                Q ins ⟨rets.1, outs⟩)
              (fun _ _ _ _ => False))) :
    img.Spec O.byteSemRo domOk entry abi Q := by
  refine ⟨harch.trans B.hByteRoArch.symm, (B.hByteRoWp img entry abi domOk Q).mpr
    ⟨hcr, hrt, hsz63, bound, hbound, by unfold maxNativeStack; decide, hconfEx, ?_⟩⟩
  intro baseAddr hfit off hent _hoff ins hdom inBufs scrBufs s ra R ⟨halign, hconf⟩
  obtain ⟨hprog, hextra, hcodeEnd, hload, spec, hfn, hcallSpec⟩ := hspecFn baseAddr halign hfit
  obtain ⟨m, harena, hmEq0⟩ := BenchmarkCertKit.sep_extract_eq hconf.mem_sep
  have hmemEq : (O.mach.abi.T.mach.mem s =⋆
      Eq m ⋆ O.mach.abi.T.Entry (O.mach.abi.T.mach.getGpr s O.mach.abi.T.frame.sp)
        (O.mach.toAddr ra) bound ⋆ (Eq (img.roMemAt baseAddr) ⋆ R)) :=
    sep_mono_mid (fun _ he => O.mach.abi.entry_of_entryFrame he) hmEq0
  have hdisjRoM : (img.roMemAt baseAddr).inter m = ∅ := by
    have hrot : ((Eq (img.roMemAt baseAddr) ⋆ Eq m) ⋆
        (O.mach.abi.T.Entry (O.mach.abi.T.mach.getGpr s O.mach.abi.T.frame.sp)
          (O.mach.toAddr ra) bound ⋆ R)) (O.mach.abi.T.mach.mem s) :=
      sep_cast hmemEq (by ac_rfl)
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hrot
    obtain ⟨_, _, _, hdisj, rfl, rfl⟩ := sep_iff.mp hm1
    exact hdisj
  have ⟨hraReg, hspEntry⟩ := O.mach.abi.raReg_spEntry_of_stackPre hconf.stack_pre
  have hspSpec := hcallSpec ins hdom inBufs scrBufs hconf.matches_inputs hconf.matches_scratch m
    harena hdisjRoM
  have hevHost := hfn (nativeArgs inBufs scrBufs abi.args.toList) m _ _ hspSpec s
    (O.mach.toAddr ra) R (hconf.argsIn_nativeArgs hscr) hraReg hspEntry hmemEq
  have hlbl := B.hEntryLabel hload hent
  have hevHost' : Eventually (O.mach.abi.T.mach.step (hostOf baseAddr))
      (ReturnPost O.mach s ra bound (Eq (img.roMemAt baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
      (O.mach.abi.T.mach.mkState s (O.mach.toAddr (baseAddr + Int64.ofNat off))) := by
    rw [← hlbl]
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) hevHost
    rcases hst with ⟨hpc, ⟨rv, ⟨⟩⟩, m', ⟨outs, houts, hq⟩, hretsIn, hrest, hmemOut⟩ |
      ⟨_, _, _, _, hfalse, _⟩
    · have hrc := O.mach.abi.retGpr_eq_of_retsIn hretsIn
      have houtsBig : ArenaReadsOuts (O.mach.abi.T.mach.mem (O.mach.abi.T.mach.data st))
          scrBufs abi.outs outs :=
        houts.mono_sep (sep_cast hmemOut
          (sep_assoc (Eq m')
            (O.mach.abi.T.Exit (O.mach.abi.T.mach.getGpr s O.mach.abi.T.frame.sp) bound)
            (Eq (img.roStateAt baseAddr).mem ⋆ R)))
      exact ⟨hpc, O.mach.abi.calleeSavedOk_of_restored hrest,
        O.mach.abi.spRestored_of_restored hrest, ⟨outs, houtsBig, hrc ▸ hq⟩,
        m', sep_mono_mid (fun _ hex => O.mach.abi.exitFrame_of_exit hex) hmemOut⟩
    · exact False.elim hfalse
  exact B.eventually_byteStep1Ro_of_host hprog hextra hcodeEnd (Nat.le_trans hcr hrt)
    (B.hImageOfSz63 hsz63) (B.hBaseOf4096 halign) hload hno hdata hconf.ra_outside
    (fun _ hr => hr.1) hevHost'

end ByteSemRoBridge

/-! ## 6. Relocated `.data.rel.ro` (`roMemAtWith`) Conforming Call & `mkByteSemRoRel` -/

/-- Page-aligned conforming call with relocated `.rodata`/`.data.rel.ro` memory
`Eq (img.roMemAtWith baseAddr extAddr)` separated alongside caller frame `R`.
Reduces to `ConformingCallRo` whenever `img.roRelocs = []`. -/
@[expose] public def ConformingCallRoRel (M : NativeMachine) (img : RoCodeImage)
    (extAddr : CodeAddrEnv) (baseAddr : Int64)
    (abi : NativeAbi) (ins : NativeInputs)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : M.abi.T.mach.MData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop) : Prop :=
  baseAddr.toUInt64.toNat % 4096 = 0 ∧
  ConformingCall M img.toCodeImage baseAddr abi ins inBufs scrBufs s ra bound
    (Eq (img.roMemAtWith baseAddr extAddr) ⋆ R)

public theorem ConformingCallRoRel.shrink_bound {M : NativeMachine} {img : RoCodeImage}
    {extAddr : CodeAddrEnv} {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : M.abi.T.mach.MData} {ra : Int64}
    {maxStack bound : Nat} {R : Mem 64 → Prop}
    (hconf : ConformingCallRoRel M img extAddr baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hble : bound ≤ maxStack) (hM : maxStack < 2 ^ 64) :
    ∃ R', ConformingCallRoRel M img extAddr baseAddr abi ins inBufs scrBufs s ra bound R' := by
  rcases hconf with ⟨halign, hbase⟩
  let P_arena := arenaMem inBufs ⋆ arenaMem scrBufs
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hbase.mem_sep
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  obtain ⟨P_lo, hsplit⟩ := M.shrink_entryFrame s (M.toAddr ra) bound maxStack hble hM ms hms
  obtain ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩ := sep_iff.mp hsplit
  have h1 : (P_arena ⋆ (P_lo ⋆ M.abi.entryFrame s (M.toAddr ra) bound)) mf :=
    sep_iff.mpr ⟨ma, ms, hu2, hd2, hma, sep_iff.mpr ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩⟩
  have h2 : ((P_arena ⋆ (P_lo ⋆ M.abi.entryFrame s (M.toAddr ra) bound)) ⋆
      (Eq (img.roMemAtWith baseAddr extAddr) ⋆ R)) (M.abi.T.mach.mem s) :=
    sep_iff.mpr ⟨mf, mR, hu1, hd1, h1, hmR⟩
  have h3 : (P_arena ⋆ M.abi.entryFrame s (M.toAddr ra) bound ⋆
      (Eq (img.roMemAtWith baseAddr extAddr) ⋆ (P_lo ⋆ R))) (M.abi.T.mach.mem s) :=
    sep_cast h2 (by ac_rfl)
  exact ⟨P_lo ⋆ R, halign, { hbase with mem_sep := h3 }⟩

/-- Existence of a valid page-aligned relocated NX conforming call site for every `domOk` input. -/
@[expose] public def HostConfExRoRel (M : NativeMachine) (img : RoCodeImage)
    (extAddr : CodeAddrEnv) (entry : String) (abi : NativeAbi) (domOk : NativeDom)
    (maxStack : Nat) : Prop :=
  ∀ ins, domOk ins = true →
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.codeSize ∧
      ConformingCallRoRel M img extAddr baseAddr abi ins inBufs scrBufs s ra maxStack R

/-- Operational `mayReturn` for closed relocated `.data.rel.ro` NX byte semantics. -/
public abbrev ByteSemRoRelMayReturnCore (M : NativeMachine)
    (stepRelRo : RoCodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop)
    (img : RoCodeImage) (entry : String) (abi : NativeAbi) (ins : NativeInputs)
    (obs : NativeObs) : Prop :=
  ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop) (st' : M.abi.T.mach.State),
    img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63 ∧
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
    img.entry? entry = some off ∧ off < img.codeSize ∧
    ConformingCallRoRel M img (fun _ => none) baseAddr abi ins inBufs scrBufs s ra
      maxNativeStack R ∧
    Steps (fun (_ : Unit) => stepRelRo img baseAddr) ()
      (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) st' ∧
    M.abi.T.mach.pc st' = M.toAddr ra ∧
    M.abi.retGpr (M.abi.T.mach.data st') = obs.rc ∧
    ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st')) scrBufs abi.outs obs.outs

/-- Omnisemantic `wp` for closed relocated `.data.rel.ro` NX byte semantics. -/
public abbrev ByteSemRoRelWpCore (M : NativeMachine)
    (step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop)
    (img : RoCodeImage) (entry : String) (abi : NativeAbi) (domOk : NativeDom)
    (Q : NativePost) : Prop :=
  img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63 ∧
  ∃ bound, bound ≤ maxNativeStack ∧ maxNativeStack < 2 ^ 64 ∧
    HostConfExRoRel M img (fun _ => none) entry abi domOk maxNativeStack ∧
    (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      ∀ off, img.entry? entry = some off → off < img.codeSize →
        ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
          ConformingCallRoRel M img (fun _ => none) baseAddr abi ins inBufs scrBufs s ra bound R →
          Eventually (step1Ro img baseAddr)
            (ReturnPost M s ra bound (Eq (img.roMemAtWith baseAddr (fun _ => none)) ⋆ R)
              scrBufs abi.outs (Q ins))
            (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))))

/-- Construct a closed relocated `.data.rel.ro` `RoNativeSem` matching `mkByteSemRo` whenever
`img.roRelocs = []`. -/
@[expose] public def mkByteSemRoRel (M : NativeMachine)
    (step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop)
    (stepRelRo : RoCodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop)
    (hsound : ∀ {img baseAddr s st' P},
      step1Ro img baseAddr s P → stepRelRo img baseAddr s st' → P st')
    (hexists : ∀ {img baseAddr s P},
      step1Ro img baseAddr s P → ∃ st', stepRelRo img baseAddr s st' ∧ P st')
    (hstutter : ∀ {img : RoCodeImage} {baseAddr ra},
      img.codeSize ≤ img.text.size → RaOutsideImage baseAddr img.text.size ra →
      ∀ st st', M.abi.T.mach.pc st = M.toAddr ra → (stepRelRo img baseAddr st st' ↔ st' = st)) :
    RoNativeSem where
  arch := M.arch
  mayReturn := ByteSemRoRelMayReturnCore M stepRelRo
  wp := ByteSemRoRelWpCore M step1Ro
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
    have hev : Eventually (step1Ro img baseAddr)
        (fun st => M.abi.T.mach.pc st = M.toAddr ra ∧
          ∃ outs : NativeOutputs,
            ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st)) scrBufs abi.outs outs ∧
            Q ins ⟨M.abi.retGpr (M.abi.T.mach.data st), outs⟩)
        (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) :=
      eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
        (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨outs', houts', hq⟩ := eventually_sound_at_ra (e := ())
      (step1 := fun _ => step1Ro img baseAddr) (stepRel := fun _ => stepRelRo img baseAddr)
      (pc := M.abi.T.mach.pc) hsound (hstutter (Nat.le_trans hcr hrt) hconfMax.2.ra_outside)
      hev hsteps hpc
    have houtsEq : outs' = obs.outs := houts'.unique houtsObs
    rcases obs with ⟨rc, outs⟩
    dsimp only at hrc houtsEq; rw [hrc, houtsEq] at hq; exact hq
  wp_total := by
    intro img entry abi domOk Q ins ⟨hcr, hrt, hsz, bound, hle, hM, hconfEx, hcall⟩ hdom
    obtain ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hent, hoff, hconfMax⟩ :=
      hconfEx ins hdom
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    obtain ⟨st', hsteps, hpost⟩ := eventually_exists_steps (e := ())
      (step1 := fun _ => step1Ro img baseAddr) (stepRel := fun _ => stepRelRo img baseAddr)
      hexists (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨hpc, _, _, ⟨outs, houts, _⟩, _⟩ := hpost
    exact ⟨⟨M.abi.retGpr (M.abi.T.mach.data st'), outs⟩,
      baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hcr, hrt, hsz, hfit, hent, hoff, hconfMax, hsteps, hpc, rfl, houts⟩

/-- Construct an explicit 4 KiB page-aligned (`baseAddr = 2^63`) relocated NX conforming call
site for any `nativeArenaDom`-valid input on any `NativeMachine` with `LowInitStateOk`. -/
public theorem conformingCallRoRel_of_dom_core (M : NativeMachine)
    {L : LowInitStateOps M.abi} (hBaseEq : L.arenaBase = M.arenaBase)
    (hL : LowInitStateOk M.addrEq L)
    {img : RoCodeImage} {extAddr : CodeAddrEnv} {entry : String} {abi : NativeAbi} {maxBytes : Nat}
    (_hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hmax : maxBytes ≤ maxNativeArenaBytes) :
    HostConfExRoRel M img extAddr entry abi (nativeArenaDom abi maxBytes) maxNativeStack := by
  intro ins hdom
  obtain ⟨off, hoffEq, hoffLt⟩ := hent
  have habiWf : abi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxBytes := by
    have hx := NativeAbi.extra_of_guardDom hdom; simpa using hx
  let inList : List (List UInt8) := ins.toList
  let scrList : List (List UInt8) := abi.scratch.toList.map fun n => List.replicate n 0
  let inBufs := layoutBufs M.arenaBase inList
  let scrPtr0 : BitVec 64 := M.arenaBase + BitVec.ofNat 64 inList.flatten.length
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
  let s0 := L.mkInit payload (argVal 0) (argVal 1) (argVal 2) (argVal 3) (argVal 4) (argVal 5)
  let roMem := img.roMemAtWith baseAddr extAddr
  let s := L.setMem s0 ((M.abi.T.mach.mem s0).union roMem)
  have hroLen : (img.roListAtWith baseAddr extAddr).length = img.text.size - img.rodataOff := by
    rw [img.roListAtWith_length]
    simp only [RoCodeImage.rodataList, RoCodeImage.rodataBytes, Array.length_toList]
    change (img.text.extract img.rodataOff img.text.size).size = img.text.size - img.rodataOff
    rw [ByteArray.size_extract]; omega
  have hroAddrNat : (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff).toNat =
      2 ^ 63 + img.rodataOff := by
    have hb : baseAddr.toBitVec.toNat = 2 ^ 63 := hbaseNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb]; omega
  have hdisj : (M.abi.T.mach.mem s0).inter roMem = ∅ := by
    rw [hL.mem_eq]
    exact mem_at_disj_low_high (hL.mem_below_2pow63 hpayLen) (by omega) (by omega)
  have hpayMem : (arenaMem inBufs ⋆ arenaMem scrBufs) (payload.At M.arenaBase) := by
    have h1 := layoutBufs_arenaMem M.arenaBase (inList ++ scrList)
      (by change payload.length ≤ 2 ^ 64; unfold maxNativeArenaBytes at hpayLen; omega)
    rwa [layoutBufs_append, arenaMem_append] at h1
  let R0 : Mem 64 → Prop :=
    Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At L.loAddr)
  have hsplit0 := hL.mem_split hpayLen (argVal 0) (argVal 1) (argVal 2)
    (argVal 3) (argVal 4) (argVal 5)
  rw [hBaseEq] at hsplit0
  have hs0Mem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      M.abi.entryFrame s (M.toAddr 0x1234) maxNativeStack ⋆ R0) (M.abi.T.mach.mem s0) := by
    rw [hL.entryFrame_setMem]
    exact sep_mono (fun _ hL' => sep_mono (fun _ heq => heq ▸ hpayMem) hL') hsplit0
  have hsMem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      M.abi.entryFrame s (M.toAddr 0x1234) maxNativeStack ⋆
      (Eq (img.roMemAtWith baseAddr extAddr) ⋆ R0)) (M.abi.T.mach.mem s) := by
    have hcomb : (((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
        M.abi.entryFrame s (M.toAddr 0x1234) maxNativeStack ⋆ R0) ⋆
        Eq roMem) (M.abi.T.mach.mem s) :=
      sep_iff.mpr ⟨M.abi.T.mach.mem s0, roMem, (hL.mem_setMem _ _).symm, hdisj, hs0Mem, rfl⟩
    exact sep_cast hcomb (by ac_rfl)
  have hscrPtr0 : scrPtr0.toNat = M.arenaBase.toNat + inList.flatten.length := by
    change (M.arenaBase + BitVec.ofNat 64 inList.flatten.length).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hfitA := M.arenaBase_fit.2
    unfold maxNativeArenaBytes at hmax hfitA; omega
  have hargs0 := hL.args_eq payload (argVal 0) (argVal 1) (argVal 2)
    (argVal 3) (argVal 4) (argVal 5)
  refine ⟨baseAddr, off, inBufs, scrBufs, s, 0x1234, R0, hfit, hoffEq, hoffLt, hbaseAlign, {
    matches_inputs := ⟨by simp [inBufs, inList, layoutBufs_length], fun i hi => by
      have h := layoutBufs_getElem_snd M.arenaBase inList i (by simpa [inList] using hi)
      simpa [inBufs, inList] using h⟩
    matches_scratch := ⟨by simp [scrBufs, scrList, layoutBufs_length], fun j hj => by
      have h := layoutBufs_getElem_snd scrPtr0 scrList j (by simpa [scrList] using hj)
      simpa [scrBufs, scrList] using h⟩
    no_wrap_in := layoutBufs_noWrap M.arenaBase inList (by
      have hfitA := M.arenaBase_fit.2
      unfold maxNativeArenaBytes at hmax hfitA; omega)
    no_wrap_scr := layoutBufs_noWrap scrPtr0 scrList (by
      rw [hscrPtr0]
      have hfitA := M.arenaBase_fit.2
      unfold maxNativeArenaBytes at hmax hfitA; omega)
    abi_wf := habiWf
    ra_outside := Or.inl (by rw [hbaseNat]; decide)
    args_in := fun i hi h6 => by
      rw [hL.argAt_setMem]
      match i, h6 with
      | 0, _ => exact hargs0.1.trans (dite_eq_left hi)
      | 1, _ => exact hargs0.2.1.trans (dite_eq_left hi)
      | 2, _ => exact hargs0.2.2.1.trans (dite_eq_left hi)
      | 3, _ => exact hargs0.2.2.2.1.trans (dite_eq_left hi)
      | 4, _ => exact hargs0.2.2.2.2.1.trans (dite_eq_left hi)
      | 5, _ => exact hargs0.2.2.2.2.2.trans (dite_eq_left hi)
    stack_pre := by rw [hL.stackPre_setMem]; exact hL.stack_pre _ _ _ _ _ _ _
    mem_sep := hsMem }⟩

/-- Shared `Target.RoAddrOk` proof for `img.roStateAtWith baseAddr extAddr`. -/
public theorem roAddrOk_of_roEntries_with (T : Target) (img : RoCodeImage) (baseAddr : Int64)
    (extAddr : CodeAddrEnv) (h : T.mach.Host)
    (hlbl : ∀ e ∈ img.roEntries,
      T.mach.addrBits (T.mach.labelAddr h e.1) = (baseAddr + Int64.ofNat e.2.1).toBitVec) :
    T.RoAddrOk h (img.roStateAtWith baseAddr extAddr) :=
  roAddrOk_of_roEntries T img baseAddr h hlbl

/-- Shared `Target.CodeAddrOk` proof for `img.roStateAtWith baseAddr (fun _ => none)` whenever
every `e ∈ img.entries` resolves in `h` to `baseAddr + Int64.ofNat e.2`. -/
public theorem codeAddrOk_of_entries (T : Target) (img : RoCodeImage) (baseAddr : Int64)
    (h : T.mach.Host)
    (hlbl : ∀ e ∈ img.entries,
      T.mach.addrBits (T.mach.labelAddr h e.1) = (baseAddr + Int64.ofNat e.2).toBitVec) :
    T.CodeAddrOk h (img.roStateAtWith baseAddr (fun _ => none)) := by
  intro sym a haddr
  unfold RoCodeImage.roStateAtWith RoCodeImage.codeAddrAt at haddr
  dsimp only at haddr
  cases hent : img.entry? sym with
  | none => rw [hent] at haddr; cases haddr
  | some off =>
    rw [hent] at haddr; simp only [Option.some.injEq] at haddr
    have hbits := hlbl (sym, off) (roImage_entry?_mem img hent)
    rw [hbits, ← haddr]
    simp [Int64.toBitVec_add, Int64.toBitVec_ofNat']

/-- Closed host-free relocated `.data.rel.ro` `RoCodeImage.Spec` lifting theorem (`<= std3`):
lifts any per-base `Target.FnSpecGen` (with `some (img.roStateAtWith baseAddr (fun _ => none))`
and `ArenaNoWrap`) directly to `img.Spec semRel`. -/
public theorem ByteSemRoBridge.spec_byteSemRoRel_of_fnSpecGen {Instr Const : Type} {Eff : Type _}
    {O : ByteSemRoOps Instr Const Eff} (B : ByteSemRoBridge O)
    {semRel : RoNativeSem}
    (hSemArch : semRel.arch = O.mach.arch)
    (hSemWp : ∀ img entry abi domOk Q,
      semRel.wp img entry abi domOk Q ↔
        ByteSemRoRelWpCore O.mach
          (fun img baseAddr s P => O.effAll (O.stepBRoDone img baseAddr s) P)
          img entry abi domOk Q)
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {code tail : Kraken.Program Instr Const}
    {hostOf : Int64 → O.mach.abi.T.mach.Host}
    (harch : img.arch = O.mach.arch)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (hscr : abi.scratchWellFormed = true)
    (hno : O.CodeClean code)
    (hdata : isDataOnlyProgGen tail = true)
    (hconfEx : HostConfExRoRel O.mach img (fun _ => none) entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      O.progOf h = code ++ tail ∧
      O.HostExtra baseAddr h ∧
      Kraken.Executable.sizeBefore (O.exeOf h) code.length = img.codeSize ∧
      O.RoLoaded img baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        O.mach.abi.T.FnSpecGen h (some ro) (O.mach.abi.T.mach.labelAddr h entry) spec bound nX ∧
        (∀ ins, domOk ins = true → ∀ inBufs scrBufs,
          ArenaMatchesInputs inBufs ins →
          ArenaMatchesScratch scrBufs abi.scratch →
          ArenaNoWrap inBufs →
          ArenaNoWrap scrBufs →
          ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
            ro.mem.inter m = ∅ →
            spec (nativeArgs inBufs scrBufs abi.args.toList) m
              (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧
                Q ins ⟨rets.1, outs⟩)
              (fun _ _ _ _ => False))) :
    img.Spec semRel domOk entry abi Q := by
  refine ⟨harch.trans hSemArch.symm, (hSemWp img entry abi domOk Q).mpr
    ⟨hcr, hrt, hsz63, bound, hbound, by unfold maxNativeStack; decide, hconfEx, ?_⟩⟩
  intro baseAddr hfit off hent _hoff ins hdom inBufs scrBufs s ra R ⟨halign, hconf⟩
  obtain ⟨hprog, hextra, hcodeEnd, hload, spec, hfn, hcallSpec⟩ := hspecFn baseAddr halign hfit
  obtain ⟨m, harena, hmEq0⟩ := BenchmarkCertKit.sep_extract_eq hconf.mem_sep
  have hmemEq : (O.mach.abi.T.mach.mem s =⋆
      Eq m ⋆ O.mach.abi.T.Entry (O.mach.abi.T.mach.getGpr s O.mach.abi.T.frame.sp)
        (O.mach.toAddr ra) bound ⋆ (Eq (img.roMemAtWith baseAddr (fun _ => none)) ⋆ R)) :=
    sep_mono_mid (fun _ he => O.mach.abi.entry_of_entryFrame he) hmEq0
  have hdisjRoM : (img.roMemAtWith baseAddr (fun _ => none)).inter m = ∅ := by
    have hrot : ((Eq (img.roMemAtWith baseAddr (fun _ => none)) ⋆ Eq m) ⋆
        (O.mach.abi.T.Entry (O.mach.abi.T.mach.getGpr s O.mach.abi.T.frame.sp)
          (O.mach.toAddr ra) bound ⋆ R)) (O.mach.abi.T.mach.mem s) :=
      sep_cast hmemEq (by ac_rfl)
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hrot
    obtain ⟨_, _, _, hdisj, rfl, rfl⟩ := sep_iff.mp hm1
    exact hdisj
  have ⟨hraReg, hspEntry⟩ := O.mach.abi.raReg_spEntry_of_stackPre hconf.stack_pre
  have hspSpec := hcallSpec ins hdom inBufs scrBufs hconf.matches_inputs hconf.matches_scratch
    hconf.no_wrap_in hconf.no_wrap_scr m harena hdisjRoM
  have hevHost := hfn (nativeArgs inBufs scrBufs abi.args.toList) m _ _ hspSpec s
    (O.mach.toAddr ra) R (hconf.argsIn_nativeArgs hscr) hraReg hspEntry hmemEq
  have hlbl := B.hEntryLabel hload hent
  have hevHost' : Eventually (O.mach.abi.T.mach.step (hostOf baseAddr))
      (ReturnPost O.mach s ra bound (Eq (img.roMemAtWith baseAddr (fun _ => none)) ⋆ R)
        scrBufs abi.outs (Q ins))
      (O.mach.abi.T.mach.mkState s (O.mach.toAddr (baseAddr + Int64.ofNat off))) := by
    rw [← hlbl]
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) hevHost
    rcases hst with ⟨hpc, ⟨rv, ⟨⟩⟩, m', ⟨outs, houts, hq⟩, hretsIn, hrest, hmemOut⟩ |
      ⟨_, _, _, _, hfalse, _⟩
    · have hrc := O.mach.abi.retGpr_eq_of_retsIn hretsIn
      have houtsBig : ArenaReadsOuts (O.mach.abi.T.mach.mem (O.mach.abi.T.mach.data st))
          scrBufs abi.outs outs :=
        houts.mono_sep (sep_cast hmemOut
          (sep_assoc (Eq m')
            (O.mach.abi.T.Exit (O.mach.abi.T.mach.getGpr s O.mach.abi.T.frame.sp) bound)
            (Eq (img.roStateAtWith baseAddr (fun _ => none)).mem ⋆ R)))
      exact ⟨hpc, O.mach.abi.calleeSavedOk_of_restored hrest,
        O.mach.abi.spRestored_of_restored hrest, ⟨outs, houtsBig, hrc ▸ hq⟩,
        m', sep_mono_mid (fun _ hex => O.mach.abi.exitFrame_of_exit hex) hmemOut⟩
    · exact False.elim hfalse
  exact B.eventually_byteStep1Ro_of_host hprog hextra hcodeEnd (Nat.le_trans hcr hrt)
    (B.hImageOfSz63 hsz63) (B.hBaseOf4096 halign) hload hno hdata hconf.ra_outside
    (fun _ hr => hr.1) hevHost'

end LeanQbe.T.Native
