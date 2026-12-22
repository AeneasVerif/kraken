/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.ByteSemRoCommon
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parametric-Stack Arch-Free NX `.rodata` Byte Semantics (`LeanQbe.T.Native.ByteSemRoStack`)

100% architecture-free (`0` Amd64/Arm64/`Kraken.X64`/`Kraken.AArch64` imports, `0` new
`structure`s, `<= std3`) `maxStack`-parametric generalization of the `RoNativeSem` constructors
and stack-split lemmas in `LeanQbe.T.Native.ByteSemRoCommon`:

1. `ByteSemRoMayReturnAtS` / `ByteSemRoWpAtS` / `mkByteSemRoAtS` / `mkByteSemRoRelS`: exact
   `maxStack`-parametric versions of `ByteSemRoMayReturnAt`, `ByteSemRoWpAt`, `mkByteSemRoAt`,
   and `mkByteSemRoRel` (definitionally equal to the originals at `maxStack = maxNativeStack`).
2. `ByteSemRoMayReturnAtS.shrink_stack` and `ByteSemRoWpAtS.mono_stack`: stack-budget
   monotonicity relating smaller and larger `maxStack` budgets (`32 KiB` vs. `8 MiB`).
3. `stackZeros_split_bound_at` and `stackZeros_ra_split_bound_at`: `maxStack`-parametric stack
   reservation + return-address + arena payload separation splits.
4. `spec_byteSemRoAtS_of_fnSpecGen` and `spec_byteSemRoRelS_of_fnSpecGen`: bridge-free,
   arch-free `maxStack`-parametric `FnSpecGen` → `RoCodeImage.Spec` lifting theorems.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.AsmV2

-- Strict architecture-isolation guard: 0 ISA / 0 Examples / 0 Vll imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples" || (s.splitOn "Vll").length > 1
  if !bad.isEmpty then
    throwError "ByteSemRoStack leaked forbidden imports: {bad.toList}"

/-! ## 1. `maxStack`-Parametric `ByteSemRoMayReturnAtS`, `ByteSemRoWpAtS`, & `mkByteSemRo*S` -/

/-- `maxStack`-parametric operational `mayReturn` for NX `.rodata` byte semantics. -/
public abbrev ByteSemRoMayReturnAtS (maxStack : Nat) (M : NativeMachine)
    (roMemAt : RoCodeImage → Int64 → Mem 64)
    (stepRelRo : RoCodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop)
    (img : RoCodeImage) (entry : String) (abi : NativeAbi) (ins : NativeInputs)
    (obs : NativeObs) : Prop :=
  ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop) (st' : M.abi.T.mach.State),
    img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63 ∧
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
    img.entry? entry = some off ∧ off < img.codeSize ∧
    ConformingCallRoAt M roMemAt img baseAddr abi ins inBufs scrBufs s ra maxStack R ∧
    Steps (fun (_ : Unit) => stepRelRo img baseAddr) ()
      (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) st' ∧
    M.abi.T.mach.pc st' = M.toAddr ra ∧
    M.abi.retGpr (M.abi.T.mach.data st') = obs.rc ∧
    ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st')) scrBufs abi.outs obs.outs

/-- At `maxNativeStack`, `ByteSemRoMayReturnAtS` is definitionally `ByteSemRoMayReturnAt`. -/
public theorem ByteSemRoMayReturnAtS_maxNativeStack (M : NativeMachine)
    (roMemAt : RoCodeImage → Int64 → Mem 64)
    (stepRelRo : RoCodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop)
    (img : RoCodeImage) (entry : String) (abi : NativeAbi) (ins : NativeInputs)
    (obs : NativeObs) :
    ByteSemRoMayReturnAtS maxNativeStack M roMemAt stepRelRo img entry abi ins obs =
      ByteSemRoMayReturnAt M roMemAt stepRelRo img entry abi ins obs := rfl

/-- Any return observation under a larger stack reservation `maxStack₂` is also a valid return
observation under any smaller stack reservation `maxStack₁ ≤ maxStack₂`. -/
public theorem ByteSemRoMayReturnAtS.shrink_stack {maxStack₁ maxStack₂ : Nat}
    {M : NativeMachine} {roMemAt : RoCodeImage → Int64 → Mem 64}
    {stepRelRo : RoCodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop}
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {ins : NativeInputs}
    {obs : NativeObs}
    (hle : maxStack₁ ≤ maxStack₂) (hM₂ : maxStack₂ < 2 ^ 64)
    (hmay : ByteSemRoMayReturnAtS maxStack₂ M roMemAt stepRelRo img entry abi ins obs) :
    ByteSemRoMayReturnAtS maxStack₁ M roMemAt stepRelRo img entry abi ins obs := by
  rcases hmay with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hcr, hrt, hsz, hfit, hent, hoff, hconf, hsteps, hpc, hrc, houts⟩
  obtain ⟨R', hconf'⟩ := hconf.shrink_bound hle hM₂
  exact ⟨baseAddr, off, inBufs, scrBufs, s, ra, R', st',
    hcr, hrt, hsz, hfit, hent, hoff, hconf', hsteps, hpc, hrc, houts⟩

/-- `maxStack`-parametric omnisemantic `wp` for NX `.rodata` byte semantics. -/
public abbrev ByteSemRoWpAtS (maxStack : Nat) (M : NativeMachine)
    (roMemAt : RoCodeImage → Int64 → Mem 64)
    (step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop)
    (img : RoCodeImage) (entry : String) (abi : NativeAbi) (domOk : NativeDom)
    (Q : NativePost) : Prop :=
  img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63 ∧
  ∃ bound, bound ≤ maxStack ∧ maxStack < 2 ^ 64 ∧
    HostConfExRoAt M roMemAt img entry abi domOk maxStack ∧
    (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      ∀ off, img.entry? entry = some off → off < img.codeSize →
        ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
          ConformingCallRoAt M roMemAt img baseAddr abi ins inBufs scrBufs s ra bound R →
          Eventually (step1Ro img baseAddr)
            (ReturnPost M s ra bound (Eq (roMemAt img baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
            (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))))

/-- At `maxNativeStack`, `ByteSemRoWpAtS` is definitionally `ByteSemRoWpAt`. -/
public theorem ByteSemRoWpAtS_maxNativeStack (M : NativeMachine)
    (roMemAt : RoCodeImage → Int64 → Mem 64)
    (step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop)
    (img : RoCodeImage) (entry : String) (abi : NativeAbi) (domOk : NativeDom)
    (Q : NativePost) :
    ByteSemRoWpAtS maxNativeStack M roMemAt step1Ro img entry abi domOk Q =
      ByteSemRoWpAt M roMemAt step1Ro img entry abi domOk Q := rfl

/-- Lift a `ByteSemRoWpAtS` specification from `maxStack₁` to any larger `maxStack₂ < 2^64`
provided conforming call sites exist at `maxStack₂`. -/
public theorem ByteSemRoWpAtS.mono_stack {maxStack₁ maxStack₂ : Nat}
    {M : NativeMachine} {roMemAt : RoCodeImage → Int64 → Mem 64}
    {step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom}
    {Q : NativePost}
    (hle : maxStack₁ ≤ maxStack₂) (hM₂ : maxStack₂ < 2 ^ 64)
    (hconfEx₂ : HostConfExRoAt M roMemAt img entry abi domOk maxStack₂)
    (hwp : ByteSemRoWpAtS maxStack₁ M roMemAt step1Ro img entry abi domOk Q) :
    ByteSemRoWpAtS maxStack₂ M roMemAt step1Ro img entry abi domOk Q := by
  rcases hwp with ⟨hcr, hrt, hsz, bound, hble, _, _, hcall⟩
  exact ⟨hcr, hrt, hsz, bound, Nat.le_trans hble hle, hM₂, hconfEx₂, hcall⟩

section MkByteSemRoAtS
variable {maxStack : Nat} {M : NativeMachine} {roMemAt : RoCodeImage → Int64 → Mem 64}
  {step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
  {stepRelRo : RoCodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop}

public theorem mkByteSemRoAtS_wp_mono {img : RoCodeImage} {entry : String} {abi : NativeAbi}
    {domOk : NativeDom} {P Q : NativePost}
    (himpl : ∀ ins obs, domOk ins = true → P ins obs → Q ins obs)
    (hwp : ByteSemRoWpAtS maxStack M roMemAt step1Ro img entry abi domOk P) :
    ByteSemRoWpAtS maxStack M roMemAt step1Ro img entry abi domOk Q := by
  rcases hwp with ⟨hcr, hrt, hsz, bound, hle, hM, hconfEx, hcall⟩
  refine ⟨hcr, hrt, hsz, bound, hle, hM, hconfEx,
    fun baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hp⟩, hmem⟩ =>
      ⟨hpc, hcal, hsp, ⟨outs, houts, himpl ins _ hdom hp⟩, hmem⟩)
    (hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R hconf)

public theorem mkByteSemRoAtS_wp_sound
    (hM : maxStack < 2 ^ 64)
    (hsound : ∀ {img baseAddr s st' P},
      step1Ro img baseAddr s P → stepRelRo img baseAddr s st' → P st')
    (hstutter : ∀ {img : RoCodeImage} {baseAddr ra},
      img.codeSize ≤ img.text.size → RaOutsideImage baseAddr img.text.size ra →
      ∀ st st', M.abi.T.mach.pc st = M.toAddr ra → (stepRelRo img baseAddr st st' ↔ st' = st))
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom}
    {Q : NativePost} {ins : NativeInputs} {obs : NativeObs}
    (hwp : ByteSemRoWpAtS maxStack M roMemAt step1Ro img entry abi domOk Q)
    (hdom : domOk ins = true)
    (hmay : ByteSemRoMayReturnAtS maxStack M roMemAt stepRelRo img entry abi ins obs) :
    Q ins obs := by
  rcases hwp with ⟨hcr, hrt, _, bound, hle, _, _, hcall⟩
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
    (pc := M.abi.T.mach.pc) hsound (hstutter (Nat.le_trans hcr hrt) hconfMax.2.2.ra_outside)
    hev hsteps hpc
  have houtsEq : outs' = obs.outs := houts'.unique houtsObs
  rcases obs with ⟨rc, outs⟩
  dsimp only at hrc houtsEq; rw [hrc, houtsEq] at hq; exact hq

public theorem mkByteSemRoAtS_wp_total
    (hM : maxStack < 2 ^ 64)
    (hexists : ∀ {img baseAddr s P},
      step1Ro img baseAddr s P → ∃ st', stepRelRo img baseAddr s st' ∧ P st')
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom}
    {Q : NativePost} {ins : NativeInputs}
    (hwp : ByteSemRoWpAtS maxStack M roMemAt step1Ro img entry abi domOk Q)
    (hdom : domOk ins = true) :
    ∃ obs, ByteSemRoMayReturnAtS maxStack M roMemAt stepRelRo img entry abi ins obs := by
  rcases hwp with ⟨hcr, hrt, hsz, bound, hle, _, hconfEx, hcall⟩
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

end MkByteSemRoAtS

/-- Construct a `maxStack`-parametric `RoNativeSem` mirroring `mkByteSemRoAt`. -/
@[expose] public def mkByteSemRoAtS (maxStack : Nat) (hM : maxStack < 2 ^ 64)
    (M : NativeMachine) (roMemAt : RoCodeImage → Int64 → Mem 64)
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
  mayReturn := ByteSemRoMayReturnAtS maxStack M roMemAt stepRelRo
  wp := ByteSemRoWpAtS maxStack M roMemAt step1Ro
  wp_mono := @mkByteSemRoAtS_wp_mono maxStack M roMemAt step1Ro
  wp_sound := @mkByteSemRoAtS_wp_sound maxStack M roMemAt step1Ro stepRelRo hM hsound hstutter
  wp_total := @mkByteSemRoAtS_wp_total maxStack M roMemAt step1Ro stepRelRo hM hexists

/-- `maxStack`-parametric operational `mayReturn` for closed relocated `.data.rel.ro` NX
byte semantics. -/
public abbrev ByteSemRoRelMayReturnCoreS (maxStack : Nat) (M : NativeMachine)
    (stepRelRo : RoCodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop)
    (img : RoCodeImage) (entry : String) (abi : NativeAbi) (ins : NativeInputs)
    (obs : NativeObs) : Prop :=
  ByteSemRoMayReturnAtS maxStack M (fun i b => i.roMemAtWith b (fun _ => none))
    stepRelRo img entry abi ins obs

/-- `maxStack`-parametric omnisemantic `wp` for closed relocated `.data.rel.ro` NX byte
semantics. -/
public abbrev ByteSemRoRelWpCoreS (maxStack : Nat) (M : NativeMachine)
    (step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop)
    (img : RoCodeImage) (entry : String) (abi : NativeAbi) (domOk : NativeDom)
    (Q : NativePost) : Prop :=
  ByteSemRoWpAtS maxStack M (fun i b => i.roMemAtWith b (fun _ => none))
    step1Ro img entry abi domOk Q

/-- Construct a `maxStack`-parametric closed relocated `.data.rel.ro` `RoNativeSem` mirroring
`mkByteSemRoRel`. -/
@[expose] public def mkByteSemRoRelS (maxStack : Nat) (hM : maxStack < 2 ^ 64)
    (M : NativeMachine)
    (step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop)
    (stepRelRo : RoCodeImage → Int64 → M.abi.T.mach.State → M.abi.T.mach.State → Prop)
    (hsound : ∀ {img baseAddr s st' P},
      step1Ro img baseAddr s P → stepRelRo img baseAddr s st' → P st')
    (hexists : ∀ {img baseAddr s P},
      step1Ro img baseAddr s P → ∃ st', stepRelRo img baseAddr s st' ∧ P st')
    (hstutter : ∀ {img : RoCodeImage} {baseAddr ra},
      img.codeSize ≤ img.text.size → RaOutsideImage baseAddr img.text.size ra →
      ∀ st st', M.abi.T.mach.pc st = M.toAddr ra → (stepRelRo img baseAddr st st' ↔ st' = st)) :
    RoNativeSem :=
  mkByteSemRoAtS maxStack hM M (fun i b => i.roMemAtWith b (fun _ => none))
    step1Ro stepRelRo hsound hexists hstutter

/-! ## 2. `maxStack`-Parametric Stack-Zero & Return-Address Split Lemmas -/

/-- Split `(stackZeros maxStack ++ tail).At (sp0 - maxStack)` into
`Eq (tail.At sp0) ⋆ region (sp0 - b) b ⋆ Eq (stkRem.At (sp0 - maxStack))` for any `b ≤ maxStack`
with `maxStack + tail.length ≤ 2 ^ 64`. -/
public theorem stackZeros_split_bound_at (maxStack : Nat) (sp0 : BitVec 64) (tail : List UInt8)
    (b : Nat) (hb : b ≤ maxStack) (hlen : maxStack + tail.length ≤ 2 ^ 64) :
    ((stackZeros maxStack ++ tail).At (sp0 - BitVec.ofNat 64 maxStack)) =⋆
      Eq (tail.At sp0) ⋆ region (sp0 - BitVec.ofNat 64 b) b ⋆
      Eq (((stackZeros maxStack).take (maxStack - b)).At (sp0 - BitVec.ofNat 64 maxStack)) := by
  let stkRem := (stackZeros maxStack).take (maxStack - b)
  let stkTop := (stackZeros maxStack).drop (maxStack - b)
  have hzs : (stackZeros maxStack).length = maxStack := stackZeros_length _
  have hremLen : stkRem.length = maxStack - b := by simp [stkRem, hzs]
  have htopLen : stkTop.length = b := by simp [stkTop, hzs]; omega
  have hsplit : Eq ((stackZeros maxStack).At (sp0 - BitVec.ofNat 64 maxStack)) =
      (Eq (stkRem.At (sp0 - BitVec.ofNat 64 maxStack)) ⋆
       Eq (stkTop.At (sp0 - BitVec.ofNat 64 b))) := by
    rw [← List.take_append_drop (maxStack - b) (stackZeros maxStack)]
    have e := Mem.At_append_sep stkRem stkTop (sp0 - BitVec.ofNat 64 maxStack)
      (by rw [hremLen, htopLen]; omega)
    rwa [hremLen, bv64_sub_add_sub sp0 hb] at e
  have h1 : Eq ((stackZeros maxStack ++ tail).At (sp0 - BitVec.ofNat 64 maxStack)) =
      (Eq ((stackZeros maxStack).At (sp0 - BitVec.ofNat 64 maxStack)) ⋆
       Eq (tail.At sp0)) := by
    have e := Mem.At_append_sep (stackZeros maxStack) tail
      (sp0 - BitVec.ofNat 64 maxStack) (by rw [hzs]; exact hlen)
    rwa [hzs, BitVec.sub_add_cancel] at e
  have htop : ∀ f, Eq (stkTop.At (sp0 - BitVec.ofNat 64 b)) f →
      region (sp0 - BitVec.ofNat 64 b) b f := fun _ hm => ⟨stkTop, htopLen, hm.symm⟩
  have h0 : ((Eq (stkRem.At (sp0 - BitVec.ofNat 64 maxStack)) ⋆
      Eq (stkTop.At (sp0 - BitVec.ofNat 64 b))) ⋆ Eq (tail.At sp0))
      ((stackZeros maxStack ++ tail).At (sp0 - BitVec.ofNat 64 maxStack)) := by
    rw [← hsplit, ← h1]
  sep_frame h0 using [htop]

/-- `maxStack`-parametric SysV-style stack split separating stack reservation, 8-byte return
address cell at `sp0`, and arena payload at `sp0 + 8#64`. -/
public theorem stackZeros_ra_split_bound_at (maxStack : Nat) (sp0 : BitVec 64) (ra : Int64)
    (bs : List UInt8) (b : Nat) (hb : b ≤ maxStack) (hbs : bs.length ≤ maxNativeArenaBytes)
    (hfit : maxStack + 8 + maxNativeArenaBytes < 2 ^ 64) :
    (((stackZeros maxStack ++ Int.toBytes 8 ra.toBitVec.toInt) ++ bs).At
      (sp0 - BitVec.ofNat 64 maxStack)) =⋆
      Eq (bs.At (sp0 + 8#64)) ⋆
      (region (sp0 - BitVec.ofNat 64 b) b ⋆ cell64 sp0 ra.toBitVec) ⋆
      Eq (((stackZeros maxStack).take (maxStack - b)).At (sp0 - BitVec.ofNat 64 maxStack)) := by
  let raBytes := Int.toBytes 8 ra.toBitVec.toInt
  have hraLen : raBytes.length = 8 := Int.toBytes_length 8 _
  have hbase := stackZeros_split_bound_at maxStack sp0 (raBytes ++ bs) b hb
    (by rw [List.length_append, hraLen]; omega)
  rw [← List.append_assoc] at hbase
  have h2 : Eq ((raBytes ++ bs).At sp0) = (cell64 sp0 ra.toBitVec ⋆ Eq (bs.At (sp0 + 8#64))) := by
    have e := Mem.At_append_sep raBytes bs sp0 (by rw [hraLen]; omega)
    rwa [hraLen] at e
  rw [h2] at hbase; fperm hbase

/-! ## 3. Arch-Free `maxStack`-Parametric `FnSpecGen` → `RoCodeImage.Spec` Lifting -/

/-- Arch-free, bridge-free `maxStack`-parametric lifting theorem: lifts any per-base
`Target.FnSpecGen` (with `ArenaSpecLiftNoWrap`) directly to `img.Spec semTarget` given a
host-to-`step1Ro` trace lift and entry-label resolution. -/
public theorem spec_byteSemRoAtS_of_fnSpecGen (maxStack : Nat) (hM : maxStack < 2 ^ 64)
    {M : NativeMachine} (roStateOf : RoCodeImage → Int64 → RoState)
    {step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {semTarget : RoNativeSem} (hSemArch : semTarget.arch = M.arch)
    (hSemWp : ∀ img entry abi domOk Q,
      semTarget.wp img entry abi domOk Q ↔
        ByteSemRoWpAtS maxStack M (fun i b => (roStateOf i b).mem) step1Ro img entry abi domOk Q)
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {hostOf : Int64 → M.abi.T.mach.Host}
    (harch : img.arch = M.arch)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63) (hbound : bound ≤ maxStack)
    (hscr : abi.scratchWellFormed = true)
    (hconfEx : HostConfExRoAt M (fun i b => (roStateOf i b).mem) img entry abi domOk maxStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      let ro := roStateOf img baseAddr
      (∀ {off}, img.entry? entry = some off →
        M.abi.T.mach.labelAddr h entry = M.toAddr (baseAddr + Int64.ofNat off)) ∧
      (∀ {ra : Int64} {P : M.abi.T.mach.State → Prop} {st₀ : M.abi.T.mach.State},
        RaOutsideImage baseAddr img.text.size ra →
        (∀ st, P st → M.abi.T.mach.pc st = M.toAddr ra) →
        Eventually (M.abi.T.mach.step h) P st₀ →
        Eventually (step1Ro img baseAddr) P st₀) ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        M.abi.T.FnSpecGen h (some ro) (M.abi.T.mach.labelAddr h entry) spec bound nX ∧
        ArenaSpecLiftNoWrap ro.mem abi domOk Q spec) :
    img.Spec semTarget domOk entry abi Q := by
  refine ⟨harch.trans hSemArch.symm, (hSemWp img entry abi domOk Q).mpr
    ⟨hcr, hrt, hsz63, bound, hbound, hM, hconfEx, ?_⟩⟩
  intro baseAddr hfit off hent _hoff ins hdom inBufs scrBufs s ra R ⟨_hnonNull, halign, hconf⟩
  obtain ⟨hEntryLabel, hLift, spec, hfn, hcallSpec⟩ := hspecFn baseAddr halign hfit
  let ro := roStateOf img baseAddr
  obtain ⟨m, harena, hmEq0⟩ := BenchmarkCertKit.sep_extract_eq hconf.mem_sep
  have hmemEq : (M.abi.T.mach.mem s =⋆
      Eq m ⋆ M.abi.T.Entry (M.abi.T.mach.getGpr s M.abi.T.frame.sp)
        (M.toAddr ra) bound ⋆ (Eq ro.mem ⋆ R)) :=
    sep_mono_mid (fun _ he => M.abi.entry_of_entryFrame he) hmEq0
  have hdisjRoM : ro.mem.inter m = ∅ := by
    have hrot : ((Eq ro.mem ⋆ Eq m) ⋆
        (M.abi.T.Entry (M.abi.T.mach.getGpr s M.abi.T.frame.sp)
          (M.toAddr ra) bound ⋆ R)) (M.abi.T.mach.mem s) := by
      fperm hmemEq
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hrot
    obtain ⟨_, _, _, hdisj, rfl, rfl⟩ := sep_iff.mp hm1
    exact hdisj
  have ⟨hraReg, hspEntry⟩ := M.abi.raReg_spEntry_of_stackPre hconf.stack_pre
  have hevHost := hfn (nativeArgs inBufs scrBufs abi.args.toList) m _ _
    (hcallSpec ins hdom inBufs scrBufs hconf.matches_inputs hconf.matches_scratch
      hconf.no_wrap_in hconf.no_wrap_scr m harena hdisjRoM)
    s (M.toAddr ra) R (hconf.argsIn_nativeArgs hscr) hraReg hspEntry hmemEq
  have hevHost' : Eventually (M.abi.T.mach.step (hostOf baseAddr))
      (ReturnPost M s ra bound (Eq ro.mem ⋆ R) scrBufs abi.outs (Q ins))
      (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) := by
    rw [← hEntryLabel hent]
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) hevHost
    rcases hst with ⟨hpc, ⟨rv, ⟨⟩⟩, m', ⟨outs, houts, hq⟩, hretsIn, hrest, hmemOut⟩ |
      ⟨_, _, _, _, hfalse, _⟩
    · have hrc := M.abi.retGpr_eq_of_retsIn hretsIn
      have houtsBig : ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st))
          scrBufs abi.outs outs :=
        houts.mono_sep (sep_cast hmemOut
          (sep_assoc (Eq m')
            (M.abi.T.Exit (M.abi.T.mach.getGpr s M.abi.T.frame.sp) bound)
            (Eq ro.mem ⋆ R)))
      exact ⟨hpc, M.abi.calleeSavedOk_of_restored hrest,
        M.abi.spRestored_of_restored hrest, ⟨outs, houtsBig, hrc ▸ hq⟩,
        m', sep_mono_mid (fun _ hex => M.abi.exitFrame_of_exit hex) hmemOut⟩
    · exact False.elim hfalse
  exact hLift hconf.ra_outside (fun _ hr => hr.1) hevHost'

/-- Closed host-free `maxStack`-parametric relocated `.data.rel.ro` `RoCodeImage.Spec` lifting
theorem (`<= std3`). -/
public theorem spec_byteSemRoRelS_of_fnSpecGen (maxStack : Nat) (hM : maxStack < 2 ^ 64)
    {M : NativeMachine}
    {step1Ro : RoCodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {semRel : RoNativeSem} (hSemArch : semRel.arch = M.arch)
    (hSemWp : ∀ img entry abi domOk Q,
      semRel.wp img entry abi domOk Q ↔
        ByteSemRoRelWpCoreS maxStack M step1Ro img entry abi domOk Q)
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {hostOf : Int64 → M.abi.T.mach.Host}
    (harch : img.arch = M.arch)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63) (hbound : bound ≤ maxStack)
    (hscr : abi.scratchWellFormed = true)
    (hconfEx : HostConfExRoRel M img (fun _ => none) entry abi domOk maxStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      (∀ {off}, img.entry? entry = some off →
        M.abi.T.mach.labelAddr h entry = M.toAddr (baseAddr + Int64.ofNat off)) ∧
      (∀ {ra : Int64} {P : M.abi.T.mach.State → Prop} {st₀ : M.abi.T.mach.State},
        RaOutsideImage baseAddr img.text.size ra →
        (∀ st, P st → M.abi.T.mach.pc st = M.toAddr ra) →
        Eventually (M.abi.T.mach.step h) P st₀ →
        Eventually (step1Ro img baseAddr) P st₀) ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        M.abi.T.FnSpecGen h (some ro) (M.abi.T.mach.labelAddr h entry) spec bound nX ∧
        ArenaSpecLiftNoWrap ro.mem abi domOk Q spec) :
    img.Spec semRel domOk entry abi Q :=
  spec_byteSemRoAtS_of_fnSpecGen maxStack hM (fun i b => i.roStateAtWith b (fun _ => none))
    hSemArch hSemWp harch hcr hrt hsz63 hbound hscr hconfEx hspecFn

/-! ## 4. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 ByteSemRoMayReturnAtS
#assert_std3 ByteSemRoMayReturnAtS_maxNativeStack
#assert_std3 ByteSemRoMayReturnAtS.shrink_stack
#assert_std3 ByteSemRoWpAtS
#assert_std3 ByteSemRoWpAtS_maxNativeStack
#assert_std3 ByteSemRoWpAtS.mono_stack
#assert_std3 mkByteSemRoAtS_wp_mono
#assert_std3 mkByteSemRoAtS_wp_sound
#assert_std3 mkByteSemRoAtS_wp_total
#assert_std3 mkByteSemRoAtS
#assert_std3 ByteSemRoRelMayReturnCoreS
#assert_std3 ByteSemRoRelWpCoreS
#assert_std3 mkByteSemRoRelS
#assert_std3 stackZeros_split_bound_at
#assert_std3 stackZeros_ra_split_bound_at
#assert_std3 spec_byteSemRoAtS_of_fnSpecGen
#assert_std3 spec_byteSemRoRelS_of_fnSpecGen

end LeanQbe.T.Native
