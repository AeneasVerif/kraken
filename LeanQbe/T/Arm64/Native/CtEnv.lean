module

public import LeanQbe.T.Arm64.Native.CtSem
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# AArch64 Constant-Time Abstract Environment & Combinators (`Arm64.Native.CtEnv`)

Abstract state, relational low-equivalence, address/memory soundness (including `.Pre`/`.Post`
writeback for `STP`/`LDP` frames), and generic AArch64 opcode-class proof combinators (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Std Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Abstract Environment (`CtEnv`) & Function Spec (`CtFnSpec`) -/

/-- Abstract constant-time state for AArch64: per-`XReg` taint (`X0..X30`), stack-pointer (`SP`)
taint, `NZCV` status-flag taint, and public 8-byte stack slots indexed by signed offset from
`sp₀` (strictly below `sp₀`: `[-frameBound, 0)`). -/
public structure CtEnv where
  gpr   : XReg → Taint
  sp    : Taint
  flags : Taint
  slots : List (Int64 × Taint)

namespace CtEnv

@[expose] public def setXReg (env : CtEnv) (r : XReg) (t : Taint) : CtEnv :=
  { env with gpr := fun r' => if r' == r then t else env.gpr r' }

@[expose] public def readSp64 (env : CtEnv) : XRegOrSp → Taint
  | .reg r => env.gpr r
  | .SP => env.sp

@[expose] public def readZr64 (env : CtEnv) : XRegOrXzr → Taint
  | .reg r => env.gpr r
  | .XZR => .pub

@[expose] public def readRegOrSp (env : CtEnv) {w : RegWidth} : RegOrSp w → Taint
  | .low r .W64 => env.readSp64 r
  | .low r .W32 => (env.readSp64 r).toPubOrSec

@[expose] public def readRegOrZr (env : CtEnv) {w : RegWidth} : RegOrZr w → Taint
  | .low r .W64 => env.readZr64 r
  | .low r .W32 => (env.readZr64 r).toPubOrSec

@[expose] public def writeSp64 (env : CtEnv) (r : XRegOrSp) (t : Taint) : CtEnv :=
  match r with
  | .reg x => env.setXReg x t
  | .SP => { env with sp := t }

@[expose] public def writeZr64 (env : CtEnv) (r : XRegOrXzr) (t : Taint) : CtEnv :=
  match r with
  | .reg x => env.setXReg x t
  | .XZR => env

@[expose] public def writeRegOrSp (env : CtEnv) {w : RegWidth} (r : RegOrSp w)
    (t : Taint) : CtEnv :=
  match r with
  | .low x .W64 => env.writeSp64 x t
  | .low x .W32 => env.writeSp64 x t.toPubOrSec

@[expose] public def writeRegOrZr (env : CtEnv) {w : RegWidth} (r : RegOrZr w)
    (t : Taint) : CtEnv :=
  match r with
  | .low x .W64 => env.writeZr64 x t
  | .low x .W32 => env.writeZr64 x t.toPubOrSec

@[expose] public def lookupSlot (env : CtEnv) (off : Int64) : Taint :=
  match env.slots.find? (fun p => p.1 == off) with | some p => p.2 | none => .sec

@[expose] public def slotInFrame (frameBound : Nat) (off : Int64) : Bool :=
  decide (-(frameBound : Int) ≤ off.toInt ∧ off.toInt + 8 ≤ 0)

@[expose] public def writeStackSlot (frameBound : Nat) (env : CtEnv) (off : Int64)
    (w : MemWidth) (valT : Taint) : CtEnv :=
  let kept := env.slots.filter (fun p => !rangesOverlap p.1 8 off w.bytes)
  let slots' :=
    if w == .W64 && slotInFrame frameBound off && valT.isPub then (off, valT) :: kept
    else kept
  { env with slots := slots' }

@[expose] public def leRegsOnly (e₁ e₂ : CtEnv) : Bool :=
  allXRegs.all (fun r => Taint.le (e₁.gpr r) (e₂.gpr r)) &&
  Taint.le e₁.flags e₂.flags

@[expose] public def le (e₁ e₂ : CtEnv) : Bool :=
  allXRegs.all (fun r => Taint.le (e₁.gpr r) (e₂.gpr r)) &&
  Taint.le e₁.sp e₂.sp &&
  Taint.le e₁.flags e₂.flags &&
  e₂.slots.all (fun p => Taint.le (e₁.lookupSlot p.1) p.2)

/-- Canonical AAPCS64 entry `CtEnv` from a `NativeAbi` (`X0..X5` args, `X19..X29` callee-saved
`.pub`, `X30` link register `.retAddr`, `SP = .spRel 0`). -/
@[expose] public def ofNativeAbi (abi : NativeAbi) : CtEnv :=
  let gprFn : XReg → Taint
    | .X0 => nativeArgTaint abi 0 | .X1 => nativeArgTaint abi 1
    | .X2 => nativeArgTaint abi 2 | .X3 => nativeArgTaint abi 3
    | .X4 => nativeArgTaint abi 4 | .X5 => nativeArgTaint abi 5
    | .X19 | .X20 | .X21 | .X22 | .X23 | .X24 | .X25 | .X26 | .X27 | .X28 | .X29 => .pub
    | .X30 => .retAddr
    | _ => .sec
  { gpr := gprFn, sp := .spRel 0, flags := .sec, slots := [] }

/-- Canonical AAPCS64 callee-saved postcondition `CtEnv`. -/
@[expose] public def aapcsPostEnv (retPub : Bool := false) : CtEnv :=
  let gprFn : XReg → Taint
    | .X0 => if retPub then .pub else .sec
    | .X19 | .X20 | .X21 | .X22 | .X23 | .X24 | .X25 | .X26 | .X27 | .X28 | .X29 => .pub
    | _ => .sec
  { gpr := gprFn, sp := .spRel 0, flags := .sec, slots := [] }

/-- AAPCS64 entry `CtEnv` for a 3-argument bignum kernel `(out, pa, pb)`. -/
@[expose] public def bignum3EntryEnv : CtEnv :=
  let gprFn : XReg → Taint
    | .X0 => .scrPtr 0 0 | .X1 | .X2 => .pub
    | .X19 | .X20 | .X21 | .X22 | .X23 | .X24 | .X25 | .X26 | .X27 | .X28 | .X29 => .pub
    | .X30 => .retAddr
    | _ => .sec
  { gpr := gprFn, sp := .spRel 0, flags := .sec, slots := [] }

end CtEnv

/-- Constant-time checking specification for a single AArch64 function in `prog`. -/
public structure CtFnSpec where
  name : Kraken.Label
  entryEnv : CtEnv
  postEnv : CtEnv
  frameBound : Nat
  inv : List (Kraken.Label × CtEnv)

@[expose] public def CtFnSpec.lookupInv (fn : CtFnSpec) (lbl : Kraken.Label) : Option CtEnv :=
  (fn.inv.find? (fun p => p.1 == lbl)).map Prod.snd

/-- Control-flow outcome of checking one AArch64 instruction. -/
public inductive InstrStepResult where
  | fall (env' : CtEnv)
  | jump (tgt : Kraken.Label) (env' : CtEnv)
  | branch (tgt : Kraken.Label) (envTaken envFall : CtEnv)
  | call (callee : Kraken.Label) (spOff : Int64) (envBefore : CtEnv)
  | ret (envAtRet : CtEnv)

/-! ## 2. Relational Low-Equivalence (`CtLowEq`, `TaintValW`) -/

/-- Relational low-equivalence between two AArch64 `MachineData` states at `env`. -/
@[expose] public def CtLowEq (sp₀ : BitVec 64) (scrBases : List (BitVec 64)) (curRa : Int64)
    (env : CtEnv) (d₁ d₂ : MachineData) : Prop :=
  (∀ r : XReg,
    TaintVal sp₀ scrBases curRa (env.gpr r)
      (d₁.regs.getXReg r).toBitVec (d₂.regs.getXReg r).toBitVec) ∧
  TaintVal sp₀ scrBases curRa env.sp d₁.regs.SP.toBitVec d₂.regs.SP.toBitVec ∧
  (env.flags.isPub = true → d₁.status = d₂.status) ∧
  MemDomEq d₁.dmem d₂.dmem ∧
  (∀ off : Int64, SlotEq sp₀ scrBases curRa d₁.dmem d₂.dmem off (env.lookupSlot off))

/-- Width-indexed relational value interpretation under `Taint`. -/
@[expose] public def TaintValW (sp₀ : BitVec 64) (scrBases : List (BitVec 64)) (curRa : Int64)
    (t : Taint) : {w : RegWidth} → w.type → w.type → Prop
  | .W64, v₁, v₂ => TaintVal sp₀ scrBases curRa t v₁ v₂
  | .W32, v₁, v₂ => t.isPub = true → v₁ = v₂

public theorem TaintValW.eq_of_isPub {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {t : Taint} {w : RegWidth} {v₁ v₂ : w.type}
    (hp : t.isPub = true) (hv : TaintValW sp₀ scrBases curRa t v₁ v₂) : v₁ = v₂ := by
  cases w with
  | W64 => exact TaintVal.eq_of_isPub hp hv
  | W32 => exact hv hp
attribute [scoped grind →] TaintValW.eq_of_isPub

public theorem TaintValW.of_eq {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {t : Taint} {w : RegWidth} {v₁ v₂ : w.type}
    (ht : t = .pub ∨ t = .sec) (heq : t.isPub = true → v₁ = v₂) :
    TaintValW sp₀ scrBases curRa t v₁ v₂ := by
  rcases ht with rfl | rfl
  · cases w <;> simp [TaintValW, TaintVal, heq rfl]
  · cases w <;> simp [TaintValW, TaintVal, Taint.isPub]

@[simp] public theorem TaintValW.sec_trivial {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {w : RegWidth} (v₁ v₂ : w.type) :
    TaintValW sp₀ scrBases curRa .sec v₁ v₂ := by
  cases w <;> simp [TaintValW, TaintVal]
attribute [scoped grind .] TaintValW.sec_trivial

/-! ## 2b. `CtEnv` Read-Over-Write `[scoped grind =]` Rules -/

@[simp] public theorem CtEnv.setXReg_gpr (env : CtEnv) (r r' : XReg) (t : Taint) :
    (env.setXReg r t).gpr r' = if r' == r then t else env.gpr r' := rfl

@[simp] public theorem CtEnv.setXReg_sp (env : CtEnv) (r : XReg) (t : Taint) :
    (env.setXReg r t).sp = env.sp := rfl

@[simp] public theorem CtEnv.setXReg_flags (env : CtEnv) (r : XReg) (t : Taint) :
    (env.setXReg r t).flags = env.flags := rfl

@[simp] public theorem CtEnv.setXReg_slots (env : CtEnv) (r : XReg) (t : Taint) :
    (env.setXReg r t).slots = env.slots := rfl

attribute [scoped grind =]
  CtEnv.setXReg_gpr CtEnv.setXReg_sp CtEnv.setXReg_flags CtEnv.setXReg_slots

/-! ## 3. Register, Flag & Stack-Slot Lemmas -/

section EnvLemmas
variable {spTop sp₀ : BitVec 64} {depthOff : Int} {scrBases : List (BitVec 64)}
  {scrBufs : List (BitVec 64 × List UInt8)} {curRa : Int64} {frameBound : Nat}
  {env env' e₁ e₂ : CtEnv} {d₁ d₂ : MachineData}

private theorem take64_eq (v : BitVec 64) : v.take 64 = v :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.take])

public theorem ctLowEq_readSp64
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) (r : XRegOrSp) :
    TaintVal sp₀ scrBases curRa (env.readSp64 r)
      (d₁.regs.getRegOrSp64 r) (d₂.regs.getRegOrSp64 r) := by
  cases r with
  | reg x => exact hlow.1 x
  | SP => exact hlow.2.1

public theorem ctLowEq_readZr64
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) (r : XRegOrXzr) :
    TaintVal sp₀ scrBases curRa (env.readZr64 r)
      (d₁.regs.getRegOrZr64 r) (d₂.regs.getRegOrZr64 r) := by
  cases r with
  | reg x => exact hlow.1 x
  | XZR => rfl

public theorem ctLowEq_readRegOrSp
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : RegWidth} (r : RegOrSp w) :
    TaintValW sp₀ scrBases curRa (env.readRegOrSp r)
      (d₁.regs.getRegOrSp r) (d₂.regs.getRegOrSp r) := by
  cases r with
  | low x w =>
    have h64 := ctLowEq_readSp64 hlow x
    cases w with
    | W64 =>
      simpa [TaintValW, CtEnv.readRegOrSp, Reg64s.getRegOrSp, RegOrSp.base, take64_eq] using h64
    | W32 =>
      intro hp
      simp [Reg64s.getRegOrSp, RegOrSp.base, h64.eq_of_isPub (toPubOrSec_pub_iff.mp hp)]

public theorem readRegOrZr_isPub_base {w : RegWidth} {rr : RegOrZr w}
    (hp : (env.readRegOrZr rr).isPub = true) : (env.readZr64 rr.base).isPub = true := by
  cases rr with
  | low _ _ => cases w <;> simpa [CtEnv.readRegOrZr, RegOrZr.base, toPubOrSec_pub_iff] using hp

public theorem ctLowEq_readRegOrZr
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : RegWidth} (r : RegOrZr w) :
    TaintValW sp₀ scrBases curRa (env.readRegOrZr r)
      (d₁.regs.getRegOrZr r) (d₂.regs.getRegOrZr r) := by
  cases r with
  | low x w =>
    have h64 := ctLowEq_readZr64 hlow x
    cases w with
    | W64 =>
      simpa [TaintValW, CtEnv.readRegOrZr, Reg64s.getRegOrZr, RegOrZr.base, take64_eq] using h64
    | W32 =>
      intro hp
      simp [Reg64s.getRegOrZr, RegOrZr.base,
        h64.eq_of_isPub (by simpa [CtEnv.readRegOrZr] using hp)]

@[scoped grind →] public theorem ctLowEq_readRegOrSp_eq
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : RegWidth} {r : RegOrSp w}
    (hp : (env.readRegOrSp r).isPub = true) :
    d₁.regs.getRegOrSp r = d₂.regs.getRegOrSp r :=
  (ctLowEq_readRegOrSp hlow r).eq_of_isPub hp

@[scoped grind →] public theorem ctLowEq_readRegOrZr_eq
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : RegWidth} {r : RegOrZr w}
    (hp : (env.readRegOrZr r).isPub = true) :
    d₁.regs.getRegOrZr r = d₂.regs.getRegOrZr r :=
  (ctLowEq_readRegOrZr hlow r).eq_of_isPub hp

@[scoped grind →] public theorem ctLowEq_status_eq
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) (hp : env.flags.isPub = true) :
    d₁.status = d₂.status :=
  hlow.2.2.1 hp

public theorem ctLowEq_setXReg
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) (r : XReg) (t : Taint)
    {v₁ v₂ : BitVec 64} (hv : TaintVal sp₀ scrBases curRa t v₁ v₂) :
    CtLowEq sp₀ scrBases curRa (env.setXReg r t)
      { d₁ with regs := d₁.regs.setXReg r v₁ } { d₂ with regs := d₂.regs.setXReg r v₂ } := by
  refine ⟨fun r' => ?_, ?_, hlow.2.2.1, hlow.2.2.2.1, hlow.2.2.2.2⟩
  · simp only [CtEnv.setXReg, reg64s_getXReg_setXReg]
    split
    · exact hv
    · exact hlow.1 r'
  · simpa [CtEnv.setXReg, reg64s_SP_setXReg] using hlow.2.1

public theorem ctLowEq_writeRegOrSp
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : RegWidth} (r : RegOrSp w)
    {t : Taint} {v₁ v₂ : w.type} (hv : TaintValW sp₀ scrBases curRa t v₁ v₂) :
    CtLowEq sp₀ scrBases curRa (env.writeRegOrSp r t)
      { d₁ with regs := d₁.regs.setRegOrSp r v₁ }
      { d₂ with regs := d₂.regs.setRegOrSp r v₂ } := by
  cases r with
  | low x w =>
    cases w with
    | W64 =>
      cases x with
      | reg xr => exact ctLowEq_setXReg hlow xr t hv
      | SP =>
        refine ⟨fun r' => ?_, ?_, hlow.2.2.1, hlow.2.2.2.1, hlow.2.2.2.2⟩
        · simpa [CtEnv.writeRegOrSp, CtEnv.writeSp64, Reg64s.setRegOrSp,
            Reg64s.setRegOrSp64, reg64s_getXReg_setSP] using hlow.1 r'
        · simpa [TaintValW, CtEnv.writeRegOrSp, CtEnv.writeSp64, Reg64s.setRegOrSp,
            Reg64s.setRegOrSp64] using hv
    | W32 =>
      have hv64 : TaintVal sp₀ scrBases curRa t.toPubOrSec
          (v₁.zeroExtend 64) (v₂.zeroExtend 64) := by
        cases t with
        | sec => trivial
        | _ => exact congrArg (BitVec.zeroExtend 64) (hv rfl)
      cases x with
      | reg xr => exact ctLowEq_setXReg hlow xr t.toPubOrSec hv64
      | SP =>
        refine ⟨fun r' => ?_, ?_, hlow.2.2.1, hlow.2.2.2.1, hlow.2.2.2.2⟩
        · simpa [CtEnv.writeRegOrSp, CtEnv.writeSp64, Reg64s.setRegOrSp,
            Reg64s.setRegOrSp64, reg64s_getXReg_setSP] using hlow.1 r'
        · simpa [CtEnv.writeRegOrSp, CtEnv.writeSp64, Reg64s.setRegOrSp,
            Reg64s.setRegOrSp64] using hv64

public theorem ctLowEq_writeRegOrZr
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : RegWidth} (r : RegOrZr w)
    {t : Taint} {v₁ v₂ : w.type} (hv : TaintValW sp₀ scrBases curRa t v₁ v₂) :
    CtLowEq sp₀ scrBases curRa (env.writeRegOrZr r t)
      { d₁ with regs := d₁.regs.setRegOrZr r v₁ }
      { d₂ with regs := d₂.regs.setRegOrZr r v₂ } := by
  cases r with
  | low x w =>
    cases x with
    | XZR => cases w <;> exact hlow
    | reg xr =>
      cases w with
      | W64 => exact ctLowEq_setXReg hlow xr t hv
      | W32 =>
        refine ctLowEq_setXReg hlow xr t.toPubOrSec ?_
        cases t with
        | sec => trivial
        | _ => exact congrArg (BitVec.zeroExtend 64) (hv rfl)

@[simp, scoped grind =] public theorem slots_writeRegOrSp (env : CtEnv) {w : RegWidth}
    (r : RegOrSp w) (t : Taint) : (env.writeRegOrSp r t).slots = env.slots := by
  cases r with | low x w => cases x <;> cases w <;> rfl

@[simp, scoped grind =] public theorem slots_writeRegOrZr (env : CtEnv) {w : RegWidth}
    (r : RegOrZr w) (t : Taint) : (env.writeRegOrZr r t).slots = env.slots := by
  cases r with | low x w => cases x <;> cases w <;> rfl

public theorem ctLowEq_setFlags
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) (fT : Taint) {f₁ f₂ : StatusFlags}
    (hf : fT.isPub = true → f₁ = f₂) :
    CtLowEq sp₀ scrBases curRa { env with flags := fT }
      { d₁ with status := f₁ } { d₂ with status := f₂ } :=
  ⟨hlow.1, hlow.2.1, hf, hlow.2.2.2.1, hlow.2.2.2.2⟩

public theorem ctLowEq_mono
    (hle : e₁.le e₂ = true) (hlow : CtLowEq sp₀ scrBases curRa e₁ d₁ d₂) :
    CtLowEq sp₀ scrBases curRa e₂ d₁ d₂ := by
  unfold CtEnv.le at hle; simp only [Bool.and_eq_true, List.all_eq_true] at hle
  obtain ⟨⟨⟨hgpr, hsp⟩, hfl⟩, hslots⟩ := hle
  refine ⟨fun r => (hlow.1 r).mono (hgpr r (mem_allXRegs r)), hlow.2.1.mono hsp,
    fun hp => hlow.2.2.1 (Taint.isPub_of_le hfl hp), hlow.2.2.2.1, fun off hp => ?_⟩
  unfold CtEnv.lookupSlot at hp ⊢
  cases hf : e₂.slots.find? (fun p => p.1 == off) with
  | none => rw [hf] at hp; cases hp
  | some p =>
    rw [hf] at hp; dsimp only at hp ⊢
    have hpeq : p.1 = off :=
      beq_iff_eq.mp (List.find?_some (p := fun q : Int64 × Taint => q.1 == off) hf)
    have hleP : Taint.le (e₁.lookupSlot off) p.2 = true :=
      hpeq ▸ hslots p (List.mem_of_find?_eq_some hf)
    obtain ⟨i₁, i₂, hl1, hl2, hv⟩ := hlow.2.2.2.2 off (Taint.isPub_of_le hleP hp)
    exact ⟨i₁, i₂, hl1, hl2, hv.mono hleP⟩

private theorem slotEq_kept_of_filter_store {byteLen : Nat} {off sOff : Int64} {v₁ v₂ : Int}
    (hboundMax : frameBound ≤ maxNativeStack)
    (hslotsIn : ∀ p ∈ env.slots, CtEnv.slotInFrame frameBound p.1 = true)
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂)
    (hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (byteLen : Int) ≤ 0)
    (hp : (match (env.slots.filter (fun p : Int64 × Taint =>
        !rangesOverlap p.1 8 off byteLen)).find?
        (fun p : Int64 × Taint => p.1 == sOff) with | some p => p.2 | none => .sec).isPub =
      true) :
    ∃ i₁ i₂ : Int,
      Mem.loadInt (Mem.storeInt d₁.dmem (sp₀ + off.toBitVec) byteLen v₁)
        (sp₀ + sOff.toBitVec) 8 = some i₁ ∧
      Mem.loadInt (Mem.storeInt d₂.dmem (sp₀ + off.toBitVec) byteLen v₂)
        (sp₀ + sOff.toBitVec) 8 = some i₂ ∧
      TaintVal sp₀ scrBases curRa
        (match (env.slots.filter (fun p : Int64 × Taint =>
            !rangesOverlap p.1 8 off byteLen)).find?
            (fun p : Int64 × Taint => p.1 == sOff) with | some p => p.2 | none => .sec)
        (BitVec.ofInt 64 i₁) (BitVec.ofInt 64 i₂) := by
  have hmaxLt : maxNativeStack + 8 < 2 ^ 64 := by decide
  cases hf : (env.slots.filter (fun p => !rangesOverlap p.1 8 off byteLen)).find?
      (fun p => p.1 == sOff) with
  | none => rw [hf] at hp; cases hp
  | some p =>
    rw [hf] at hp; dsimp only at hp ⊢
    have ⟨hmemE, hnoov⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hf)
    have hpeq : p.1 = sOff :=
      beq_iff_eq.mp (List.find?_some (p := fun q : Int64 × Taint => q.1 == sOff) hf)
    have hsin := hslotsIn p hmemE; rw [hpeq] at hsin hnoov
    have hfindE :=
      find?_filter_key_eq env.slots sOff (fun a => !rangesOverlap a 8 off byteLen) p hf
    have hslotOld : SlotEq sp₀ scrBases curRa d₁.dmem d₂.dmem sOff p.2 := by
      have := hlow.2.2.2.2 sOff; unfold CtEnv.lookupSlot at this; rw [hfindE] at this; exact this
    obtain ⟨i₁, i₂, hm1, hm2, htv⟩ := hslotOld hp
    simp only [CtEnv.slotInFrame, decide_eq_true_eq] at hsin
    have hnoovF : rangesOverlap sOff 8 off byteLen = false := by
      cases h : rangesOverlap sOff 8 off byteLen <;> simp [h] at hnoov ⊢
    have hdisj : ∀ i < 8, ∀ j < byteLen,
        sp₀ + sOff.toBitVec + BitVec.ofNat 64 i ≠ sp₀ + off.toBitVec + BitVec.ofNat 64 j :=
      fun i hi j hj => bv64_stack_offset_ne (bound := frameBound) (by omega)
        hsin.1 (by omega) hoff.1 (by omega) hi hj hnoovF
    rw [loadInt_storeInt_disj d₁.dmem _ _ 8 byteLen v₁ hdisj,
        loadInt_storeInt_disj d₂.dmem _ _ 8 byteLen v₂ hdisj]
    exact ⟨i₁, i₂, hm1, hm2, htv⟩

public theorem ctLowEq_writeStackSlot
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hslotsIn : ∀ p ∈ env.slots, CtEnv.slotInFrame frameBound p.1 = true)
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂)
    {off : Int64} {w : MemWidth} {valT : Taint} {v₁ v₂ : w.type}
    (hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (w.bytes : Int) ≤ 0)
    (hv64 : w = .W64 → TaintVal sp₀ scrBases curRa valT (v₁.setWidth 64) (v₂.setWidth 64))
    (hl1 : (Mem.loadInt d₁.dmem (sp₀ + off.toBitVec) w.bytes).isSome = true)
    (hl2 : (Mem.loadInt d₂.dmem (sp₀ + off.toBitVec) w.bytes).isSome = true) :
    let d₁' := { d₁ with dmem := Mem.storeInt d₁.dmem (sp₀ + off.toBitVec) w.bytes v₁.toInt }
    let d₂' := { d₂ with dmem := Mem.storeInt d₂.dmem (sp₀ + off.toBitVec) w.bytes v₂.toInt }
    CtLowEq sp₀ scrBases curRa (env.writeStackSlot frameBound off w valT) d₁' d₂' ∧
    (∀ p ∈ (env.writeStackSlot frameBound off w valT).slots,
      CtEnv.slotInFrame frameBound p.1 = true) ∧
    CallerStackPres spTop depthOff d₁.dmem d₂.dmem d₁'.dmem d₂'.dmem := by
  have hboundMax : frameBound ≤ maxNativeStack := by omega
  have hdom' := storeInt_domEq hlow.2.2.2.1 v₁.toInt v₂.toInt hl1 hl2
  refine ⟨⟨hlow.1, hlow.2.1, hlow.2.2.1, hdom', fun sOff hp => ?_⟩, ?_,
    callerStackPres_of_inFrame_store d₁.dmem d₂.dmem v₁.toInt v₂.toInt hspEq hdepth hoff⟩
  · unfold CtEnv.lookupSlot CtEnv.writeStackSlot at hp ⊢; dsimp only at hp ⊢
    by_cases hcond : (w == .W64 && CtEnv.slotInFrame frameBound off && valT.isPub) = true
    · simp only [hcond, ↓reduceIte] at hp ⊢
      simp only [Bool.and_eq_true] at hcond
      have hwEq : w = .W64 := by cases w <;> first | rfl | cases hcond.1.1
      subst hwEq
      simp only [List.find?_cons] at hp ⊢
      by_cases hsame : off == sOff
      · simp only [hsame] at hp ⊢
        have heqOff := beq_iff_eq.mp hsame; subst heqOff
        refine ⟨Int.ofBytes (Int.toBytes 8 v₁.toInt), Int.ofBytes (Int.toBytes 8 v₂.toInt),
          loadInt_storeInt_same d₁.dmem (sp₀ + off.toBitVec) v₁,
          loadInt_storeInt_same d₂.dmem (sp₀ + off.toBitVec) v₂, ?_⟩
        rw [ofInt_ofBytes_toBytes64 v₁, ofInt_ofBytes_toBytes64 v₂]
        simpa using hv64 rfl
      · simp only [hsame] at hp ⊢
        exact slotEq_kept_of_filter_store hboundMax hslotsIn hlow hoff hp
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      exact slotEq_kept_of_filter_store hboundMax hslotsIn hlow hoff hp
  · intro p hp
    unfold CtEnv.writeStackSlot at hp; dsimp only at hp
    split at hp
    · next hcond =>
      simp only [Bool.and_eq_true] at hcond
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hcond.1.2
      · exact hslotsIn p (List.mem_filter.mp hmem).1
    · exact hslotsIn p (List.mem_filter.mp hp).1

public theorem store_scrPtr_preserves
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ p ∈ env.slots, CtEnv.slotInFrame frameBound p.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    {idx : Nat} {off : Int64} {w : Nat} {v₁ v₂ : Int}
    {sz : Nat} (hsz : (scrBufs.map (fun b => b.2.length))[idx]? = some sz)
    (hoff : 0 ≤ off.toInt ∧ off.toInt + (w : Int) ≤ (sz : Int))
    {addr : BitVec 64}
    (haddr : TaintVal sp₀ (scrBufs.map Prod.fst) curRa (.scrPtr idx off) addr addr)
    (hl1 : (Mem.loadInt d₁.dmem addr w).isSome = true)
    (hl2 : (Mem.loadInt d₂.dmem addr w).isSome = true) :
    let d₁' := { d₁ with dmem := Mem.storeInt d₁.dmem addr w v₁ }
    let d₂' := { d₂ with dmem := Mem.storeInt d₂.dmem addr w v₂ }
    CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁' d₂' ∧
    CallerStackPres spTop depthOff d₁.dmem d₂.dmem d₁'.dmem d₂'.dmem := by
  have hltIdx : idx < scrBufs.length := by
    have := (List.getElem?_eq_some_iff.mp hsz).1; simpa using this
  have hszEq : scrBufs[idx].2.length = sz := by
    have := (List.getElem?_eq_some_iff.mp hsz).2; simpa using this
  have hbase : (scrBufs.map Prod.fst)[idx]? = some scrBufs[idx].1 := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hltIdx]; rfl
  simp only [TaintVal, hbase, and_self] at haddr
  have hbyteDisj : ∀ (j : Nat) (hj : j < w) (a : Int), -(maxNativeStack : Int) ≤ a → a < 0 →
      addr + BitVec.ofNat 64 j ≠ spTop + BitVec.ofInt 64 a := fun j hj a ha1 ha2 => by
    have hpLt : (off.toInt + (j : Int)).toNat < scrBufs[idx].2.length := by omega
    have hadd : addr + BitVec.ofNat 64 j =
        scrBufs[idx].1 + BitVec.ofNat 64 (off.toInt + (j : Int)).toNat := by
      rw [haddr, BitVec.add_assoc]; congr 1
      rw [int64_toBitVec_eq_ofInt, ← BitVec.ofInt_natCast 64 j, ← BitVec.ofInt_add,
        ← BitVec.ofInt_natCast 64]; congr 1; omega
    rw [hadd]; exact hdisjScr idx hltIdx _ hpLt a ha1 ha2
  refine ⟨⟨hlow.1, hlow.2.1, hlow.2.2.1, storeInt_domEq hlow.2.2.2.1 v₁ v₂ hl1 hl2,
    fun sOff hp => ?_⟩, fun k a ha1 ha2 hk => ?_⟩
  · have hsin : CtEnv.slotInFrame frameBound sOff = true := by
      unfold CtEnv.lookupSlot at hp
      cases hf : env.slots.find? (fun p => p.1 == sOff) with
      | none => rw [hf] at hp; cases hp
      | some p =>
        have hpeq : p.1 = sOff :=
          beq_iff_eq.mp (List.find?_some (p := fun q : Int64 × Taint => q.1 == sOff) hf)
        rw [← hpeq]; exact hslotsIn p (List.mem_of_find?_eq_some hf)
    simp only [CtEnv.slotInFrame, decide_eq_true_eq] at hsin
    obtain ⟨i₁, i₂, hm1, hm2, htv⟩ := hlow.2.2.2.2 sOff hp
    have hdisj : ∀ i < 8, ∀ j < w,
        sp₀ + sOff.toBitVec + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
      intro i hi j hj heq
      have hs : sp₀ + sOff.toBitVec + BitVec.ofNat 64 i =
          spTop + BitVec.ofInt 64 (depthOff + sOff.toInt + (i : Int)) := by
        rw [hspEq, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [int64_toBitVec_eq_ofInt, ← BitVec.ofInt_natCast 64 i, ← BitVec.ofInt_add,
          ← BitVec.ofInt_add, Int.add_assoc]
      exact hbyteDisj j hj (depthOff + sOff.toInt + (i : Int)) (by omega) (by omega)
        (heq.symm.trans hs)
    rw [loadInt_storeInt_disj d₁.dmem _ _ 8 w v₁ hdisj,
        loadInt_storeInt_disj d₂.dmem _ _ 8 w v₂ hdisj]
    exact ⟨i₁, i₂, hm1, hm2, htv⟩
  · subst hk
    have hnotAt : ∀ v : Int, spTop + BitVec.ofInt 64 a ∉ (Int.toBytes w v).At addr := by
      intro v hmem; rw [mem_At_iff, Int.toBytes_length] at hmem
      rcases hmem with ⟨j, hj, heq⟩; exact hbyteDisj j hj a (by omega) ha2 heq.symm
    have hunion : ∀ (m : DataMem) (v : Int),
        (Mem.storeInt m addr w v).get? (spTop + BitVec.ofInt 64 a) =
        m.get? (spTop + BitVec.ofInt 64 a) := fun m v => by
      rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.get?_eq_getElem?,
        ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none (hnotAt v), Option.none_or]
    exact ⟨hunion d₁.dmem v₁, hunion d₂.dmem v₂⟩

/-! ## 4. Address & Memory Operand Checkers (`AddrExpr`, `UnscaledAddrExpr`) -/

@[expose] public def offsetTaint (baseT : Taint) (d : Int64) : Taint :=
  match baseT with
  | .spRel off => .spRel (off + d)
  | .scrPtr idx off => .scrPtr idx (off + d)
  | _ => .pub

public theorem offsetTaint_sound
    {baseT : Taint} {b₁ b₂ : BitVec 64} (d : Int64)
    (hb : TaintVal sp₀ scrBases curRa baseT b₁ b₂) (hpub : baseT.isPub = true) :
    TaintVal sp₀ scrBases curRa (offsetTaint baseT d)
      (BitVec.ofInt 64 (b₁.signed + d.toInt)) (BitVec.ofInt 64 (b₂.signed + d.toInt)) ∧
    BitVec.ofInt 64 (b₁.signed + d.toInt) = BitVec.ofInt 64 (b₂.signed + d.toInt) := by
  have hbEq : b₁ = b₂ := hb.eq_of_isPub hpub
  have haddEq : ∀ b : BitVec 64, BitVec.ofInt 64 (b.signed + d.toInt) = b + d.toBitVec :=
    fun b => by
      simp only [BitVec.signed, BitVec.ofInt_add, BitVec.ofInt_toInt, ← int64_toBitVec_eq_ofInt]
  refine ⟨?_, by rw [hbEq]⟩
  rw [haddEq b₁, haddEq b₂]
  cases baseT with
  | spRel off =>
    simp only [offsetTaint, TaintVal, hb.1, hb.2, bv64_int64_add, BitVec.add_assoc, and_self]
  | scrPtr idx off =>
    simp only [offsetTaint, TaintVal] at hb ⊢
    cases hsb : scrBases[idx]? with
    | none => rw [hsb] at hb; exact hb.elim
    | some base =>
      rw [hsb] at hb; dsimp only at hb ⊢
      simp only [hb.1, hb.2, bv64_int64_add, BitVec.add_assoc, and_self]
  | pub | retAddr => simp [offsetTaint, TaintVal, hbEq]
  | sec => cases hpub

/-- Check an `UnscaledAddrExpr`: requires public base register; tracks `spRel`/`scrPtr` offsets. -/
@[expose] public def checkUnscaledAddr (env : CtEnv) (a : UnscaledAddrExpr) : Option Taint :=
  let baseT := env.readRegOrSp a.base
  if !baseT.isPub then none
  else match a.imm with
    | .int64 d => some (offsetTaint baseT d)
    | _ => some .pub

/-- Check an `AddrExpr` (including `.Pre`/`.Post` writeback!), returning `(addrT, envAfterWb)`. -/
@[expose] public def checkAddr (env : CtEnv) (a : AddrExpr) : Option (Taint × CtEnv) :=
  let baseT := env.readRegOrSp a.base
  if !baseT.isPub then none
  else match a.off with
    | .reg r =>
      if (env.readRegOrZr r.reg.reg).isPub then some (.pub, env) else none
    | .imm i =>
      let sumT := match i.imm with | .int64 d => offsetTaint baseT d | _ => .pub
      match i.index with
      | none => some (sumT, env)
      | some .Pre => some (sumT, env.writeRegOrSp a.base sumT)
      | some .Post => some (baseT, env.writeRegOrSp a.base sumT)

public theorem checkUnscaledAddr_sound [Labels]
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {a : UnscaledAddrExpr} {addrT : Taint}
    (hchk : checkUnscaledAddr env a = some addrT) (p : Std.Rco Int64) :
    TaintVal sp₀ scrBases curRa addrT (a.eval d₁ p) (a.eval d₂ p) ∧
    a.eval d₁ p = a.eval d₂ p := by
  unfold checkUnscaledAddr at hchk
  have hbt : TaintVal sp₀ scrBases curRa (env.readRegOrSp a.base)
      (d₁.regs.getRegOrSp a.base) (d₂.regs.getRegOrSp a.base) := ctLowEq_readRegOrSp hlow a.base
  by_cases hpub : (env.readRegOrSp a.base).isPub = true
  · simp only [hpub, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    cases himm : a.imm with
    | int64 d =>
      rw [himm] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
      simpa [UnscaledAddrExpr.eval, himm, ConstExpr.interp!] using offsetTaint_sound d hbt hpub
    | _ =>
      rw [himm] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
      have heq : d₁.regs.getRegOrSp a.base = d₂.regs.getRegOrSp a.base :=
        hbt.eq_of_isPub hpub
      simp [UnscaledAddrExpr.eval, TaintVal, heq]
  · simp [show (env.readRegOrSp a.base).isPub = false by
      cases h : (env.readRegOrSp a.base).isPub <;> simp_all] at hchk

public theorem checkAddr_sound [Labels]
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    {a : AddrExpr} {addrT : Taint}
    (hchk : checkAddr env a = some (addrT, env')) (p : Std.Rco Int64) :
    TaintVal sp₀ scrBases curRa addrT (a.eval d₁ p).1 (a.eval d₂ p).1 ∧
    (a.eval d₁ p).1 = (a.eval d₂ p).1 ∧
    CtLowEq sp₀ scrBases curRa env' (a.eval d₁ p).2 (a.eval d₂ p).2 ∧
    (∀ q ∈ env'.slots, CtEnv.slotInFrame frameBound q.1 = true) ∧
    (a.eval d₁ p).2.dmem = d₁.dmem ∧ (a.eval d₂ p).2.dmem = d₂.dmem := by
  unfold checkAddr at hchk
  have hbt : TaintVal sp₀ scrBases curRa (env.readRegOrSp a.base)
      (d₁.regs.getRegOrSp a.base) (d₂.regs.getRegOrSp a.base) := ctLowEq_readRegOrSp hlow a.base
  by_cases hpub : (env.readRegOrSp a.base).isPub = true
  · simp only [hpub, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hbEq : d₁.regs.getRegOrSp a.base = d₂.regs.getRegOrSp a.base :=
      hbt.eq_of_isPub hpub
    cases hoff : a.off with
    | reg r =>
      rw [hoff] at hchk
      by_cases hrp : (env.readRegOrZr r.reg.reg).isPub = true
      · simp only [hrp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hchk
        obtain ⟨rfl, rfl⟩ := hchk
        have hr64 : (env.readZr64 r.reg.reg.base).isPub = true := readRegOrZr_isPub_base hrp
        have hrEq := (ctLowEq_readZr64 hlow r.reg.reg.base).eq_of_isPub hr64
        have haEq : (a.eval d₁ p).1 = (a.eval d₂ p).1 := by
          simp [AddrExpr.eval, hoff, MemExtRegExpr.interp, hbEq, hrEq]
        have hs1 : (a.eval d₁ p).2 = d₁ := by simp [AddrExpr.eval, hoff]
        have hs2 : (a.eval d₂ p).2 = d₂ := by simp [AddrExpr.eval, hoff]
        rw [hs1, hs2]
        exact ⟨haEq, haEq, hlow, hslotsIn, rfl, rfl⟩
      · simp [show (env.readRegOrZr r.reg.reg).isPub = false by
          cases h : (env.readRegOrZr r.reg.reg).isPub <;> simp_all] at hchk
    | imm i =>
      rw [hoff] at hchk; dsimp only at hchk
      let sumT := match i.imm with | .int64 d => offsetTaint (env.readRegOrSp a.base) d | _ => .pub
      let sumV (d : MachineData) : BitVec 64 :=
        BitVec.ofInt 64 ((d.regs.getRegOrSp a.base).signed + (i.imm.interp! p).toInt)
      have hsum : TaintVal sp₀ scrBases curRa sumT (sumV d₁) (sumV d₂) ∧ sumV d₁ = sumV d₂ := by
        cases himm : i.imm with
        | int64 d =>
          simpa [sumT, sumV, himm, ConstExpr.interp!] using offsetTaint_sound d hbt hpub
        | _ =>
          have heq : sumV d₁ = sumV d₂ := by dsimp only [sumV]; rw [hbEq]
          simpa [sumT, himm, TaintVal] using heq
      have hbaseOfInt : ∀ b : BitVec 64, BitVec.ofInt 64 b.signed = b :=
        fun _ => BitVec.ofInt_toInt
      cases hidx : i.index with
      | none =>
        rw [hidx] at hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hchk
        obtain ⟨rfl, rfl⟩ := hchk
        have hev1 : a.eval d₁ p = (sumV d₁, d₁) := by simp [AddrExpr.eval, hoff, hidx, sumV]
        have hev2 : a.eval d₂ p = (sumV d₂, d₂) := by simp [AddrExpr.eval, hoff, hidx, sumV]
        rw [hev1, hev2]
        exact ⟨hsum.1, hsum.2, hlow, hslotsIn, rfl, rfl⟩
      | some idx =>
        cases idx with
        | Pre =>
          rw [hidx] at hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hchk
          obtain ⟨rfl, rfl⟩ := hchk
          have hev1 : a.eval d₁ p =
              (sumV d₁, { d₁ with regs := d₁.regs.setRegOrSp a.base (sumV d₁) }) := by
            simp [AddrExpr.eval, hoff, hidx, sumV]
          have hev2 : a.eval d₂ p =
              (sumV d₂, { d₂ with regs := d₂.regs.setRegOrSp a.base (sumV d₂) }) := by
            simp [AddrExpr.eval, hoff, hidx, sumV]
          rw [hev1, hev2]
          exact ⟨hsum.1, hsum.2, ctLowEq_writeRegOrSp hlow a.base (t := sumT) hsum.1,
            by rw [slots_writeRegOrSp]; exact hslotsIn, rfl, rfl⟩
        | Post =>
          rw [hidx] at hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hchk
          obtain ⟨rfl, rfl⟩ := hchk
          have hev1 : a.eval d₁ p =
              (d₁.regs.getRegOrSp a.base,
                { d₁ with regs := d₁.regs.setRegOrSp a.base (sumV d₁) }) := by
            simp [AddrExpr.eval, hoff, hidx, sumV, hbaseOfInt]
          have hev2 : a.eval d₂ p =
              (d₂.regs.getRegOrSp a.base,
                { d₂ with regs := d₂.regs.setRegOrSp a.base (sumV d₂) }) := by
            simp [AddrExpr.eval, hoff, hidx, sumV, hbaseOfInt]
          rw [hev1, hev2]
          exact ⟨hbt, hbEq, ctLowEq_writeRegOrSp hlow a.base (t := sumT) hsum.1,
            by rw [slots_writeRegOrSp]; exact hslotsIn, rfl, rfl⟩
  · simp [show (env.readRegOrSp a.base).isPub = false by
      cases h : (env.readRegOrSp a.base).isPub <;> simp_all] at hchk

/-- Check storing a value of width `w` and taint `valT` at an address of taint `addrT`. -/
@[expose] public def checkStoreAt (scrSizes : List Nat) (frameBound : Nat) (env : CtEnv)
    (w : MemWidth) (addrT valT : Taint) : Option CtEnv :=
  match addrT with
  | .spRel off =>
    if decide (-(frameBound : Int) ≤ off.toInt ∧ off.toInt + (w.bytes : Int) ≤ 0) then
      some (env.writeStackSlot frameBound off w valT)
    else none
  | .scrPtr idx off =>
    match scrSizes[idx]? with
    | some sz =>
      if decide (0 ≤ off.toInt ∧ off.toInt + (w.bytes : Int) ≤ (sz : Int)) then some env
      else none
    | none => none
  | .pub | .retAddr | .sec => none

public theorem checkStoreAt_sound
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    {w : MemWidth} {addrT valT : Taint} {addr : BitVec 64} {v₁ v₂ : w.type}
    (haddr : TaintVal sp₀ (scrBufs.map Prod.fst) curRa addrT addr addr)
    (hv64 : w = .W64 →
      TaintVal sp₀ (scrBufs.map Prod.fst) curRa valT (v₁.setWidth 64) (v₂.setWidth 64))
    (hchk : checkStoreAt (scrBufs.map (fun b => b.2.length)) frameBound env w addrT valT =
      some env')
    {ret₁ ret₂ : MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : arm64EffectsTrace tr₁ st₁' (d₁.store addr (w := w) v₁ ret₁))
    (htr₂ : arm64EffectsTrace tr₂ st₂' (d₂.store addr (w := w) v₂ ret₂)) :
    ∃ (tr₁' tr₂' : LeakTrace) (d₁' d₂' : MachineData),
      tr₁ = .write addr.toNat w.bytes :: tr₁' ∧
      tr₂ = .write addr.toNat w.bytes :: tr₂' ∧
      CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env' d₁' d₂' ∧
      (∀ q ∈ env'.slots, CtEnv.slotInFrame frameBound q.1 = true) ∧
      CallerStackPres spTop depthOff d₁.dmem d₂.dmem d₁'.dmem d₂'.dmem ∧
      arm64EffectsTrace tr₁' st₁' (ret₁ d₁') ∧
      arm64EffectsTrace tr₂' st₂' (ret₂ d₂') := by
  obtain ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, hl1, hl2, hk1, hk2⟩ := store_trace_lockstep htr₁ htr₂
  have hl1s : (Mem.loadInt d₁.dmem addr w.bytes).isSome = true := by rw [hl1]; rfl
  have hl2s : (Mem.loadInt d₂.dmem addr w.bytes).isSome = true := by rw [hl2]; rfl
  cases addrT with
  | spRel off =>
    unfold checkStoreAt at hchk; dsimp only at hchk
    by_cases hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (w.bytes : Int) ≤ 0
    · simp only [hoff.1, hoff.2, and_self, decide_true, ↓reduceIte, Option.some.injEq] at hchk
      subst hchk; rw [haddr.1] at hl1s hl2s hk1 hk2
      obtain ⟨hlow', hsin', hpres⟩ :=
        ctLowEq_writeStackSlot hspEq hdepth hslotsIn hlow hoff hv64 hl1s hl2s
      exact ⟨tr₁', tr₂', _, _, rfl, rfl, hlow', hsin', hpres, hk1, hk2⟩
    · rw [decide_eq_false hoff] at hchk; cases hchk
  | scrPtr idx off =>
    unfold checkStoreAt at hchk; dsimp only at hchk
    cases hsz : (scrBufs.map (fun b => b.2.length))[idx]? with
    | none => rw [hsz] at hchk; cases hchk
    | some sz =>
      rw [hsz] at hchk; dsimp only at hchk
      by_cases hoff : 0 ≤ off.toInt ∧ off.toInt + (w.bytes : Int) ≤ (sz : Int)
      · simp only [hoff.1, hoff.2, and_self, decide_true, ↓reduceIte, Option.some.injEq] at hchk
        subst hchk
        obtain ⟨hlow', hpres⟩ :=
          store_scrPtr_preserves hspEq hdepth hdisjScr hslotsIn hlow hsz hoff haddr hl1s hl2s
        exact ⟨tr₁', tr₂', _, _, rfl, rfl, hlow', hslotsIn, hpres, hk1, hk2⟩
      · rw [decide_eq_false hoff] at hchk; cases hchk
  | pub | retAddr | sec => cases hchk

/-! ## 5. Single-Step Postcondition & Generic Combinators -/

/-- Shared non-`SP` GPR/flag/domain low-equivalence at `BL`/`RET` boundaries. -/
@[expose] public def NonSpLowEq (sp₀ : BitVec 64) (scrBases : List (BitVec 64)) (curRa : Int64)
    (env : CtEnv) (d₁ d₂ : MachineData) : Prop :=
  MemDomEq d₁.dmem d₂.dmem ∧
  (∀ r : XReg,
    TaintVal sp₀ scrBases curRa (env.gpr r)
      (d₁.regs.getXReg r).toBitVec (d₂.regs.getXReg r).toBitVec) ∧
  (env.flags.isPub = true → d₁.status = d₂.status)

/-- Postcondition for single-instruction lockstep soundness on AArch64. -/
@[expose] public def StepPost [Labels] (spTop sp₀ : BitVec 64) (depthOff : Int)
    (scrBufs : List (BitVec 64 × List UInt8)) (curRa : Int64) (frameBound : Nat)
    (env : CtEnv) (d₁ d₂ : MachineData) (p : Std.Rco Int64)
    (st₁' st₂' : MachineState) : InstrStepResult → Prop
  | .fall env' =>
      st₁'.pc = p.upper ∧ st₂'.pc = p.upper ∧
      CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env' st₁'.data st₂'.data ∧
      (∀ q ∈ env'.slots, CtEnv.slotInFrame frameBound q.1 = true) ∧
      CallerStackPres spTop depthOff d₁.dmem d₂.dmem st₁'.data.dmem st₂'.data.dmem
  | .jump tgt env' =>
      st₁'.pc = Labels.label tgt ∧ st₂'.pc = Labels.label tgt ∧
      CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env' st₁'.data st₂'.data ∧
      (∀ q ∈ env'.slots, CtEnv.slotInFrame frameBound q.1 = true) ∧
      CallerStackPres spTop depthOff d₁.dmem d₂.dmem st₁'.data.dmem st₂'.data.dmem
  | .branch tgt envT envF =>
      ((st₁'.pc = Labels.label tgt ∧ st₂'.pc = Labels.label tgt ∧
        CtLowEq sp₀ (scrBufs.map Prod.fst) curRa envT st₁'.data st₂'.data ∧
        (∀ q ∈ envT.slots, CtEnv.slotInFrame frameBound q.1 = true)) ∨
       (st₁'.pc = p.upper ∧ st₂'.pc = p.upper ∧
        CtLowEq sp₀ (scrBufs.map Prod.fst) curRa envF st₁'.data st₂'.data ∧
        (∀ q ∈ envF.slots, CtEnv.slotInFrame frameBound q.1 = true))) ∧
      CallerStackPres spTop depthOff d₁.dmem d₂.dmem st₁'.data.dmem st₂'.data.dmem
  | .call callee spOff envBefore =>
      envBefore = env ∧ st₁'.pc = Labels.label callee ∧ st₂'.pc = Labels.label callee ∧
      st₁'.data.regs.SP.toBitVec = sp₀ + spOff.toBitVec ∧
      st₂'.data.regs.SP.toBitVec = sp₀ + spOff.toBitVec ∧
      (st₁'.data.regs.getXReg .X30).toBitVec = p.upper.toBitVec ∧
      (st₂'.data.regs.getXReg .X30).toBitVec = p.upper.toBitVec ∧
      (∀ r : XReg, r ≠ .X30 →
        TaintVal sp₀ (scrBufs.map Prod.fst) curRa (env.gpr r)
          (st₁'.data.regs.getXReg r).toBitVec (st₂'.data.regs.getXReg r).toBitVec) ∧
      (env.flags.isPub = true → st₁'.data.status = st₂'.data.status) ∧
      st₁'.data.dmem = d₁.dmem ∧ st₂'.data.dmem = d₂.dmem
  | .ret envAtRet =>
      envAtRet = env ∧ st₁'.pc = curRa ∧ st₂'.pc = curRa ∧
      st₁'.data.regs.SP.toBitVec = sp₀ ∧ st₂'.data.regs.SP.toBitVec = sp₀ ∧
      NonSpLowEq sp₀ (scrBufs.map Prod.fst) curRa env st₁'.data st₂'.data ∧
      st₁'.data.dmem = d₁.dmem ∧ st₂'.data.dmem = d₂.dmem

public theorem step_done_fall [Labels] {d₁' d₂' : MachineData} {p : Std.Rco Int64}
    {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow' : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env' d₁' d₂')
    (hsin' : ∀ q ∈ env'.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hpres : CallerStackPres spTop depthOff d₁.dmem d₂.dmem d₁'.dmem d₂'.dmem)
    (htr₁ : arm64EffectsTrace tr₁ st₁' (.done ⟨d₁', p.upper⟩))
    (htr₂ : arm64EffectsTrace tr₂ st₂' (.done ⟨d₂', p.upper⟩)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p
      st₁' st₂' (.fall env') := by
  rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, hlow', hsin', hpres⟩

/-- Combinator 1: pure `RegOrZr` destination ALU operation (optional status-flag update). -/
public theorem arm64_alu_zr_sound [Labels] {w : RegWidth} {dst : RegOrZr w}
    {valT : Taint} {fT : Option Taint}
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    {v₁ v₂ : w.type} {s₁ s₂ : StatusFlags}
    (hv : TaintValW sp₀ (scrBufs.map Prod.fst) curRa valT v₁ v₂)
    (hf : match fT with
      | none => s₁ = d₁.status ∧ s₂ = d₂.status
      | some ft => ft.isPub = true → s₁ = s₂)
    (p : Std.Rco Int64) {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : arm64EffectsTrace tr₁ st₁'
      ({ d₁ with status := s₁ }.setRegOrZr dst v₁ (fun d => .done ⟨d, p.upper⟩)))
    (htr₂ : arm64EffectsTrace tr₂ st₂'
      ({ d₂ with status := s₂ }.setRegOrZr dst v₂ (fun d => .done ⟨d, p.upper⟩))) :
    let envF := match fT with | none => env | some ft => { env with flags := ft }
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p
      st₁' st₂' (.fall (envF.writeRegOrZr dst valT)) := by
  cases fT with
  | none =>
    rcases hf with ⟨rfl, rfl⟩
    exact step_done_fall (ctLowEq_writeRegOrZr hlow dst hv)
      (by rw [slots_writeRegOrZr]; exact hslotsIn) (CallerStackPres.refl _ _ _ _) htr₁ htr₂
  | some ft =>
    exact step_done_fall (ctLowEq_writeRegOrZr (ctLowEq_setFlags hlow ft hf) dst hv)
      (by rw [slots_writeRegOrZr]; exact hslotsIn) (CallerStackPres.refl _ _ _ _) htr₁ htr₂

end EnvLemmas

end LeanQbe.T.Arm64.Native
