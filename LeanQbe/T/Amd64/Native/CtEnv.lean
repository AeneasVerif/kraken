module

public import LeanQbe.T.Amd64.Native.CtSem
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 Constant-Time Abstract Environment & Combinators (`Amd64.Native.CtEnv`)

Abstract state, relational low-equivalence, operand/memory soundness, and generic opcode-class
proof combinators for `Amd64.Native.CtCheck` (`<= std3`):

- `CtEnv`, `CtFnSpec`, `InstrStepResult`: abstract GPR/ZMM/flag/stack-slot taint environment.
- `FlagsLowEq`, `StackScrDisjoint`, `SlotEq`, `CtLowEq`, `TaintValW`, `CallerStackPres`,
  `StepPost`: relational invariants across two executions.
- `checkAddr`, `checkReadRm`, `checkReadOpd`, `checkWriteDst`, `checkReadAvxRm`,
  `checkWriteAvxDst`, `checkShiftCount` and their soundness theorems.
- Generic opcode-class combinators (`sound_unary_rm_dst`, `sound_binop_rm_opd`,
  `sound_binop_opd_rm`, `sound_shift_op`) eliminating per-opcode boilerplate in `CtCheck.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Abstract Environment (`CtEnv`) & Function Spec (`CtFnSpec`) -/

/-- Abstract constant-time state for x86-64: per-GPR taint, per-ZMM taint, status-flag taint
(excluding unread `af`), and public 8-byte stack slots indexed by signed offset from `sp₀`. -/
public structure CtEnv where
  gpr   : Reg64 → Taint
  zmm   : RegMm → Taint
  flags : Taint
  slots : List (Int64 × Taint)

namespace CtEnv

@[expose] public def setGpr (env : CtEnv) (r : Reg64) (t : Taint) : CtEnv :=
  { env with gpr := fun r' => if r' == r then t else env.gpr r' }

@[expose] public def setZmm (env : CtEnv) (m : RegMm) (t : Taint) : CtEnv :=
  { env with zmm := fun m' => if m' == m then t else env.zmm m' }

@[expose] public def readReg (env : CtEnv) {w : Width} : Reg w → Taint
  | .low r .W64 => env.gpr r
  | r => (env.gpr r.base).toPubOrSec

@[expose] public def writeReg (env : CtEnv) {w : Width} (r : Reg w) (t : Taint) : CtEnv :=
  match r with
  | .low r64 .W64 => env.setGpr r64 t
  | .low r64 .W32 => env.setGpr r64 t.toPubOrSec
  | .low r64 _ => env.setGpr r64 (Taint.joinVal (env.gpr r64) t)
  | .ah | .bh | .ch | .dh => env.setGpr r.base (Taint.joinVal (env.gpr r.base) t)

@[expose] public def lookupSlot (env : CtEnv) (off : Int64) : Taint :=
  match env.slots.find? (fun p => p.1 == off) with | some p => p.2 | none => .sec

@[expose] public def slotInFrame (frameBound : Nat) (off : Int64) : Bool :=
  decide (-(frameBound : Int) ≤ off.toInt ∧ off.toInt ≤ 0)

public abbrev rangesOverlap := LeanQbe.T.Native.rangesOverlap

@[expose] public def writeStackSlot (frameBound : Nat) (env : CtEnv) (off : Int64)
    (w : Width) (valT : Taint) : CtEnv :=
  let kept := env.slots.filter (fun p => !rangesOverlap p.1 8 off w.bytes)
  let slots' := if w == .W64 && slotInFrame frameBound off && valT.isPub then (off, valT) :: kept
    else kept
  { env with slots := slots' }

@[expose] public def killStackRange (env : CtEnv) (off : Int64) (byteLen : Nat) : CtEnv :=
  { env with slots := env.slots.filter (fun p => !rangesOverlap p.1 8 off byteLen) }

@[expose] public def leRegsOnly (e₁ e₂ : CtEnv) : Bool :=
  allReg64s.all (fun r => if r == .rsp then true else Taint.le (e₁.gpr r) (e₂.gpr r)) &&
  allRegMms.all (fun m => Taint.le (e₁.zmm m) (e₂.zmm m)) && Taint.le e₁.flags e₂.flags

@[expose] public def le (e₁ e₂ : CtEnv) : Bool :=
  allReg64s.all (fun r => Taint.le (e₁.gpr r) (e₂.gpr r)) &&
  allRegMms.all (fun m => Taint.le (e₁.zmm m) (e₂.zmm m)) &&
  Taint.le e₁.flags e₂.flags && e₂.slots.all (fun p => Taint.le (e₁.lookupSlot p.1) p.2)

/-- Canonical SysV entry `CtEnv` from a `NativeAbi`. -/
@[expose] public def ofNativeAbi (abi : NativeAbi) : CtEnv :=
  let gprFn : Reg64 → Taint
    | .rdi => nativeArgTaint abi 0 | .rsi => nativeArgTaint abi 1
    | .rdx => nativeArgTaint abi 2 | .rcx => nativeArgTaint abi 3
    | .r8  => nativeArgTaint abi 4 | .r9  => nativeArgTaint abi 5
    | .rsp => .spRel 0 | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => .pub | _ => .sec
  { gpr := gprFn, zmm := fun _ => .sec, flags := .sec, slots := [(0, .retAddr)] }

/-- Canonical SysV callee-saved postcondition `CtEnv`. -/
@[expose] public def sysvPostEnv (retPub : Bool := false) : CtEnv :=
  let gprFn : Reg64 → Taint
    | .rax => if retPub then .pub else .sec
    | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => .pub | _ => .sec
  { gpr := gprFn, zmm := fun _ => .sec, flags := .sec, slots := [] }

/-- SysV entry `CtEnv` for a 3-argument bignum kernel `(out, pa, pb)`. -/
@[expose] public def bignum3EntryEnv : CtEnv :=
  let gprFn : Reg64 → Taint
    | .rdi => .scrPtr 0 0 | .rsi | .rdx => .pub | .rsp => .spRel 0
    | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => .pub | _ => .sec
  { gpr := gprFn, zmm := fun _ => .sec, flags := .sec, slots := [(0, .retAddr)] }

end CtEnv

/-- Constant-time checking specification for a single function in `prog`. -/
public structure CtFnSpec where
  name : Kraken.Label
  entryEnv : CtEnv
  postEnv : CtEnv
  frameBound : Nat
  inv : List (Kraken.Label × CtEnv)

/-- Look up an internal label invariant in `fn.inv`. -/
@[expose] public def CtFnSpec.lookupInv (fn : CtFnSpec) (lbl : Kraken.Label) : Option CtEnv :=
  (fn.inv.find? (fun p => p.1 == lbl)).map Prod.snd

/-- Control-flow outcome of checking one x86-64 instruction. -/
public inductive InstrStepResult where
  | fall (env' : CtEnv) | jump (tgt : Kraken.Label) (env' : CtEnv)
  | branch (tgt : Kraken.Label) (envTaken envFall : CtEnv)
  | call (callee : Kraken.Label) (spOffAfterPush : Int64) (envBefore : CtEnv)
  | ret (envAtRet : CtEnv)

/-! ## 2. Relational Semantics (`CtLowEq`, `TaintValW`) -/

/-- Relational low-equivalence between two x86-64 `MachineData` states at `env`. -/
@[expose] public def CtLowEq (sp₀ : BitVec 64) (scrBases : List (BitVec 64)) (curRa : Int64)
    (env : CtEnv) (d₁ d₂ : MachineData) : Prop :=
  (∀ r : Reg64, TaintVal sp₀ scrBases curRa (env.gpr r) (d₁.regs.get64 r) (d₂.regs.get64 r)) ∧
  (∀ m : RegMm, (env.zmm m).isPub = true → d₁.zmms.get512 m = d₂.zmms.get512 m) ∧
  (env.flags.isPub = true → FlagsLowEq d₁.status d₂.status) ∧
  MemDomEq d₁.dmem d₂.dmem ∧
  (∀ off : Int64, SlotEq sp₀ scrBases curRa d₁.dmem d₂.dmem off (env.lookupSlot off))

/-- Width-indexed relational value interpretation under `Taint`. -/
@[expose] public def TaintValW (sp₀ : BitVec 64) (scrBases : List (BitVec 64)) (curRa : Int64)
    (t : Taint) : {w : Width} → w.type → w.type → Prop
  | .W64, v₁, v₂ => TaintVal sp₀ scrBases curRa t v₁ v₂
  | .W32, v₁, v₂ => t.isPub = true → v₁ = v₂
  | .W16, v₁, v₂ => t.isPub = true → v₁ = v₂
  | .W8,  v₁, v₂ => t.isPub = true → v₁ = v₂

public theorem TaintValW.eq_of_isPub {sp₀ : BitVec 64}
    {scrBases : List (BitVec 64)} {curRa : Int64} {t : Taint} {w : Width} {v₁ v₂ : w.type}
    (hp : t.isPub = true) (hv : TaintValW sp₀ scrBases curRa t v₁ v₂) : v₁ = v₂ := by
  cases w with
  | W64 => exact TaintVal.eq_of_isPub hp hv
  | W32 | W16 | W8 => exact hv hp
attribute [scoped grind →] TaintValW.eq_of_isPub

public theorem TaintValW.of_eq {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {t : Taint} {w : Width} {v₁ v₂ : w.type}
    (ht : t = .pub ∨ t = .sec) (heq : t.isPub = true → v₁ = v₂) :
    TaintValW sp₀ scrBases curRa t v₁ v₂ := by
  rcases ht with rfl | rfl
  · cases w <;> simp [TaintValW, TaintVal, heq rfl]
  · cases w <;> simp [TaintValW, TaintVal]

@[simp] public theorem TaintValW.sec_trivial {sp₀ : BitVec 64}
    {scrBases : List (BitVec 64)} {curRa : Int64} {w : Width} (v₁ v₂ : w.type) :
    TaintValW sp₀ scrBases curRa .sec v₁ v₂ := by
  cases w <;> simp [TaintValW, TaintVal]
attribute [scoped grind .] TaintValW.sec_trivial

/-! ## 2b. `CtEnv` & `FlagsLowEq` `[scoped grind]` Rules -/

@[simp] public theorem CtEnv.setGpr_gpr (env : CtEnv) (r r' : Reg64) (t : Taint) :
    (env.setGpr r t).gpr r' = if r' == r then t else env.gpr r' := rfl

@[simp] public theorem CtEnv.setGpr_zmm (env : CtEnv) (r : Reg64) (t : Taint) :
    (env.setGpr r t).zmm = env.zmm := rfl

@[simp] public theorem CtEnv.setGpr_flags (env : CtEnv) (r : Reg64) (t : Taint) :
    (env.setGpr r t).flags = env.flags := rfl

@[simp] public theorem CtEnv.setGpr_slots (env : CtEnv) (r : Reg64) (t : Taint) :
    (env.setGpr r t).slots = env.slots := rfl

@[simp] public theorem CtEnv.setZmm_zmm (env : CtEnv) (m m' : RegMm) (t : Taint) :
    (env.setZmm m t).zmm m' = if m' == m then t else env.zmm m' := rfl

@[simp] public theorem CtEnv.setZmm_gpr (env : CtEnv) (m : RegMm) (t : Taint) :
    (env.setZmm m t).gpr = env.gpr := rfl

@[simp] public theorem CtEnv.setZmm_flags (env : CtEnv) (m : RegMm) (t : Taint) :
    (env.setZmm m t).flags = env.flags := rfl

@[simp] public theorem CtEnv.setZmm_slots (env : CtEnv) (m : RegMm) (t : Taint) :
    (env.setZmm m t).slots = env.slots := rfl

attribute [scoped grind =]
  CtEnv.setGpr_gpr CtEnv.setGpr_zmm CtEnv.setGpr_flags CtEnv.setGpr_slots
  CtEnv.setZmm_zmm CtEnv.setZmm_gpr CtEnv.setZmm_flags CtEnv.setZmm_slots

@[scoped grind →] public theorem flagsLowEq_cf {s₁ s₂ : StatusFlags}
    (h : FlagsLowEq s₁ s₂) : s₁.cf = s₂.cf := h.1

@[scoped grind →] public theorem flagsLowEq_pf {s₁ s₂ : StatusFlags}
    (h : FlagsLowEq s₁ s₂) : s₁.pf = s₂.pf := h.2.1

@[scoped grind →] public theorem flagsLowEq_zf {s₁ s₂ : StatusFlags}
    (h : FlagsLowEq s₁ s₂) : s₁.zf = s₂.zf := h.2.2.1

@[scoped grind →] public theorem flagsLowEq_sf {s₁ s₂ : StatusFlags}
    (h : FlagsLowEq s₁ s₂) : s₁.sf = s₂.sf := h.2.2.2.1

@[scoped grind →] public theorem flagsLowEq_of {s₁ s₂ : StatusFlags}
    (h : FlagsLowEq s₁ s₂) : s₁.of = s₂.of := h.2.2.2.2

/-! ## 3. Register, Flag & Stack-Memory Lemmas -/

section EnvLemmas
variable {spTop sp₀ : BitVec 64} {depthOff : Int} {scrBases : List (BitVec 64)}
  {scrBufs : List (BitVec 64 × List UInt8)} {curRa : Int64} {frameBound : Nat}
  {env env' e₁ e₂ : CtEnv} {d₁ d₂ : MachineData}

@[scoped grind →] public theorem ctLowEq_gpr_eq
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {r : Reg64}
    (hp : (env.gpr r).isPub = true) :
    d₁.regs.get64 r = d₂.regs.get64 r :=
  (hlow.1 r).eq_of_isPub hp

@[scoped grind →] public theorem ctLowEq_zmm_eq
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {m : RegMm}
    (hp : (env.zmm m).isPub = true) :
    d₁.zmms.get512 m = d₂.zmms.get512 m :=
  hlow.2.1 m hp

@[scoped grind →] public theorem ctLowEq_flagsLowEq
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) (hp : env.flags.isPub = true) :
    FlagsLowEq d₁.status d₂.status :=
  hlow.2.2.1 hp

public theorem reg64s_get_eq_of_taint
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : Width} (r : Reg w)
    (hp : (env.readReg r).isPub = true) :
    d₁.regs.get r = d₂.regs.get r := by
  have hbase : (env.gpr r.base).isPub = true := by
    cases r with
    | low _ w => cases w <;> simpa [CtEnv.readReg, Reg.base] using hp
    | ah | bh | ch | dh => simpa [CtEnv.readReg, Reg.base] using hp
  simp [Reg64s.get, (hlow.1 r.base).eq_of_isPub hbase]

@[scoped grind →] public theorem ctLowEq_readReg_eq
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : Width} {r : Reg w}
    (hp : (env.readReg r).isPub = true) :
    d₁.regs.get r = d₂.regs.get r :=
  reg64s_get_eq_of_taint hlow r hp

public theorem ctLowEq_readReg_taintValW
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : Width} (r : Reg w) :
    TaintValW sp₀ scrBases curRa (env.readReg r) (d₁.regs.get r) (d₂.regs.get r) := by
  cases r with
  | low r64 w =>
    cases w with
    | W64 => simpa [TaintValW, CtEnv.readReg, reg64s_get_low64] using hlow.1 r64
    | W32 | W16 | W8 => exact fun hp => reg64s_get_eq_of_taint hlow _ hp
  | ah | bh | ch | dh => exact fun hp => reg64s_get_eq_of_taint hlow _ hp

private theorem ctLowEq_setGpr
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) (r : Reg64) (t : Taint)
    {v₁ v₂ : BitVec 64} (hv : TaintVal sp₀ scrBases curRa t v₁ v₂) :
    CtLowEq sp₀ scrBases curRa (env.setGpr r t)
      { d₁ with regs := d₁.regs.set64 r v₁ } { d₂ with regs := d₂.regs.set64 r v₂ } := by
  refine ⟨fun r' => ?_, hlow.2.1, hlow.2.2.1, hlow.2.2.2.1, hlow.2.2.2.2⟩
  simp only [CtEnv.setGpr, reg64s_get64_set64]
  split; · exact hv
  · exact hlow.1 r'

public theorem ctLowEq_writeReg
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : Width} (r : Reg w)
    {t : Taint} {v₁ v₂ : w.type} (hv : TaintValW sp₀ scrBases curRa t v₁ v₂) :
    CtLowEq sp₀ scrBases curRa (env.writeReg r t) (d₁.setReg r v₁) (d₂.setReg r v₂) := by
  cases r with
  | low r64 w =>
    cases w with
    | W64 => exact ctLowEq_setGpr hlow r64 t hv
    | W32 =>
      exact ctLowEq_setGpr hlow r64 t.toPubOrSec
        (by cases t <;> first | trivial | exact congrArg (BitVec.zeroExtend 64) (hv rfl))
    | W16 | W8 =>
      exact ctLowEq_setGpr hlow r64 (Taint.joinVal (env.gpr r64) t)
        (TaintValW.of_eq (w := .W64) (joinVal_eq_pub_or_sec _ _) fun hp => by grind)
  | ah | bh | ch | dh =>
    exact ctLowEq_setGpr hlow _ (Taint.joinVal (env.gpr _) t)
      (TaintValW.of_eq (w := .W64) (joinVal_eq_pub_or_sec _ _) fun hp => by
        simp only [Reg64s.get, Reg.base] at hp ⊢; grind)

public theorem ctLowEq_setZmm
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) (m : RegMm) (t : Taint)
    {v₁ v₂ : BitVec 512} (hv : t.isPub = true → v₁ = v₂) :
    CtLowEq sp₀ scrBases curRa (env.setZmm m t)
      { d₁ with zmms := d₁.zmms.set512 m v₁ } { d₂ with zmms := d₂.zmms.set512 m v₂ } := by
  refine ⟨hlow.1, fun m' hp => ?_, hlow.2.2.1, hlow.2.2.2.1, hlow.2.2.2.2⟩
  simp only [CtEnv.setZmm, regZmms_get512_set512] at hp ⊢
  split at hp
  · next heq => simp only [heq, ↓reduceIte]; exact hv hp
  · next hne => simp only [hne]; exact hlow.2.1 m' hp

public theorem ctLowEq_mono
    (hle : e₁.le e₂ = true) (hlow : CtLowEq sp₀ scrBases curRa e₁ d₁ d₂) :
    CtLowEq sp₀ scrBases curRa e₂ d₁ d₂ := by
  unfold CtEnv.le at hle; simp only [Bool.and_eq_true, List.all_eq_true] at hle
  obtain ⟨⟨⟨hgpr, hzmm⟩, hfl⟩, hslots⟩ := hle
  refine ⟨fun r => (hlow.1 r).mono (hgpr r (mem_allReg64s r)),
    fun m hp => hlow.2.1 m (Taint.isPub_of_le (hzmm m (mem_allRegMms m)) hp),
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

public theorem ctLowEq_setFlags
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) (fT : Taint) {f₁ f₂ : StatusFlags}
    (hf : fT.isPub = true → FlagsLowEq f₁ f₂) :
    CtLowEq sp₀ scrBases curRa { env with flags := fT } { d₁ with status := f₁ }
      { d₂ with status := f₂ } :=
  ⟨hlow.1, hlow.2.1, hf, hlow.2.2.2.1, hlow.2.2.2.2⟩

@[simp, scoped grind =] public theorem slots_writeReg (env : CtEnv) {w : Width} (r : Reg w)
    (t : Taint) : (env.writeReg r t).slots = env.slots := by
  cases r with | low _ w => cases w <;> rfl | ah | bh | ch | dh => rfl

@[simp, scoped grind =] public theorem flags_writeReg (env : CtEnv) {w : Width} (r : Reg w)
    (t : Taint) : (env.writeReg r t).flags = env.flags := by
  cases r with | low _ w => cases w <;> rfl | ah | bh | ch | dh => rfl

@[simp, scoped grind =] public theorem zmm_writeReg (env : CtEnv) {w : Width} (r : Reg w)
    (t : Taint) : (env.writeReg r t).zmm = env.zmm := by
  cases r with | low _ w => cases w <;> rfl | ah | bh | ch | dh => rfl

private theorem slotEq_kept_of_filter_store {byteLen : Nat} {off sOff : Int64} {v₁ v₂ : Int}
    (hboundMax : frameBound ≤ maxNativeStack)
    (hslotsIn : ∀ p ∈ env.slots, CtEnv.slotInFrame frameBound p.1 = true)
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂)
    (hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (byteLen : Int) ≤ 0)
    (hp : (match (env.slots.filter (fun p : Int64 × Taint =>
        !CtEnv.rangesOverlap p.1 8 off byteLen)).find?
        (fun p : Int64 × Taint => p.1 == sOff) with | some p => p.2 | none => .sec).isPub =
      true) :
    ∃ i₁ i₂ : Int,
      Mem.loadInt (Mem.storeInt d₁.dmem (sp₀ + off.toBitVec) byteLen v₁)
        (sp₀ + sOff.toBitVec) 8 = some i₁ ∧
      Mem.loadInt (Mem.storeInt d₂.dmem (sp₀ + off.toBitVec) byteLen v₂)
        (sp₀ + sOff.toBitVec) 8 = some i₂ ∧
      TaintVal sp₀ scrBases curRa
        (match (env.slots.filter (fun p : Int64 × Taint =>
            !CtEnv.rangesOverlap p.1 8 off byteLen)).find?
            (fun p : Int64 × Taint => p.1 == sOff) with | some p => p.2 | none => .sec)
        (BitVec.ofInt 64 i₁) (BitVec.ofInt 64 i₂) := by
  have hmaxLt : maxNativeStack + 8 < 2 ^ 64 := by decide
  cases hf : (env.slots.filter (fun p => !CtEnv.rangesOverlap p.1 8 off byteLen)).find?
      (fun p => p.1 == sOff) with
  | none => rw [hf] at hp; cases hp
  | some p =>
    rw [hf] at hp; dsimp only at hp ⊢
    have ⟨hmemE, hnoov⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hf)
    have hpeq : p.1 = sOff :=
      beq_iff_eq.mp (List.find?_some (p := fun q : Int64 × Taint => q.1 == sOff) hf)
    have hsin := hslotsIn p hmemE
    rw [hpeq] at hsin hnoov
    have hfindE :=
      find?_filter_key_eq env.slots sOff (fun a => !CtEnv.rangesOverlap a 8 off byteLen) p hf
    have hslotOld : SlotEq sp₀ scrBases curRa d₁.dmem d₂.dmem sOff p.2 := by
      have := hlow.2.2.2.2 sOff; unfold CtEnv.lookupSlot at this; rw [hfindE] at this; exact this
    obtain ⟨i₁, i₂, hm1, hm2, htv⟩ := hslotOld hp
    simp only [CtEnv.slotInFrame, decide_eq_true_eq] at hsin
    have hnoovF : CtEnv.rangesOverlap sOff 8 off byteLen = false := by
      cases h : CtEnv.rangesOverlap sOff 8 off byteLen <;> simp [h] at hnoov ⊢
    have hdisj : ∀ i < 8, ∀ j < byteLen,
        sp₀ + sOff.toBitVec + BitVec.ofNat 64 i ≠ sp₀ + off.toBitVec + BitVec.ofNat 64 j :=
      fun i hi j hj => bv64_stack_offset_ne (bound := frameBound) (by omega)
        hsin.1 (by omega) hoff.1 (by omega) hi hj hnoovF
    rw [loadInt_storeInt_disj d₁.dmem _ _ 8 byteLen v₁ hdisj,
        loadInt_storeInt_disj d₂.dmem _ _ 8 byteLen v₂ hdisj]
    exact ⟨i₁, i₂, hm1, hm2, htv⟩

/-- Soundness of `writeStackSlot` after `Mem.storeInt` at `sp₀ + off`. -/
public theorem ctLowEq_writeStackSlot
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hslotsIn : ∀ p ∈ env.slots, CtEnv.slotInFrame frameBound p.1 = true)
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂)
    {off : Int64} {w : Width} {valT : Taint} {v₁ v₂ : w.type}
    (hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (w.bytes : Int) ≤ 0)
    (hv : TaintValW sp₀ scrBases curRa valT v₁ v₂)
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
        rw [ofInt_ofBytes_toBytes64 v₁, ofInt_ofBytes_toBytes64 v₂]; exact hv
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

/-- Soundness of `killStackRange` after storing `byteLen` bytes at `sp₀ + off`. -/
public theorem ctLowEq_killStackRange
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hslotsIn : ∀ p ∈ env.slots, CtEnv.slotInFrame frameBound p.1 = true)
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂)
    {off : Int64} {byteLen : Nat} {v₁ v₂ : Int}
    (hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (byteLen : Int) ≤ 0)
    (hl1 : (Mem.loadInt d₁.dmem (sp₀ + off.toBitVec) byteLen).isSome = true)
    (hl2 : (Mem.loadInt d₂.dmem (sp₀ + off.toBitVec) byteLen).isSome = true) :
    let d₁' := { d₁ with dmem := Mem.storeInt d₁.dmem (sp₀ + off.toBitVec) byteLen v₁ }
    let d₂' := { d₂ with dmem := Mem.storeInt d₂.dmem (sp₀ + off.toBitVec) byteLen v₂ }
    CtLowEq sp₀ scrBases curRa (env.killStackRange off byteLen) d₁' d₂' ∧
    (∀ p ∈ (env.killStackRange off byteLen).slots, CtEnv.slotInFrame frameBound p.1 = true) ∧
    CallerStackPres spTop depthOff d₁.dmem d₂.dmem d₁'.dmem d₂'.dmem :=
  ⟨⟨hlow.1, hlow.2.1, hlow.2.2.1, storeInt_domEq hlow.2.2.2.1 v₁ v₂ hl1 hl2,
    fun _ hp => slotEq_kept_of_filter_store (by omega) hslotsIn hlow hoff hp⟩,
   fun p hp => hslotsIn p (List.mem_filter.mp hp).1,
   callerStackPres_of_inFrame_store d₁.dmem d₂.dmem v₁ v₂ hspEq hdepth hoff⟩

/-- Soundness of writing to a scratch-buffer address: preserves all stack slots & caller bytes. -/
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
    (haddr : match (scrBufs.map Prod.fst)[idx]? with
      | some base => addr = base + off.toBitVec | none => False)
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
  rw [hbase] at haddr
  have hbyteDisj : ∀ (j : Nat) (hj : j < w) (a : Int), -(maxNativeStack : Int) ≤ a → a < 8 →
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

/-! ## 4. Operand Checkers & Soundness -/

/-- Check that an `AddrExpr` depends only on public base/index registers. -/
@[expose] public def checkAddr (env : CtEnv) (a : AddrExpr) : Option Taint :=
  let baseOk : Bool := match a.base with
    | some (.reg r) => (env.gpr r).isPub
    | some .rip | none => true
  let idxOk : Bool := match a.idx with
    | some idx => (env.gpr idx.reg).isPub
    | none => true
  if !baseOk || !idxOk then none
  else
    match a.base, a.idx, a.disp with
    | some (.reg r), none, .int64 d =>
      match env.gpr r with
      | .spRel off => some (.spRel (off + d))
      | .scrPtr idx off => some (.scrPtr idx (off + d))
      | _ => some .pub
    | _, _, _ => some .pub

/-- Check reading a `RegOrMem w`, rejecting secret-tainted memory addresses. -/
@[expose] public def checkReadRm (env : CtEnv) (w : Width) : RegOrMem w → Option Taint
  | .reg r => some (env.readReg r)
  | .mem a => do
    let addrT ← checkAddr env a
    match w, addrT with
    | .W64, .spRel off => some (env.lookupSlot off)
    | _, _ => some .sec

/-- Check reading an `Operand w`, rejecting secret-tainted memory addresses. -/
@[expose] public def checkReadOpd (env : CtEnv) (w : Width) : Operand w → Option Taint
  | .regOrMem rm => checkReadRm env w rm
  | .imm _ => some .pub

/-- Check writing a value of taint `valT` to a `Dst w`. -/
@[expose] public def checkWriteDst (scrSizes : List Nat) (frameBound : Nat) (env : CtEnv)
    (w : Width) (dst : Dst w) (valT : Taint) : Option CtEnv :=
  match dst with
  | .reg r => some (env.writeReg r valT)
  | .mem a => do
    match ← checkAddr env a with
    | .spRel off =>
      if decide (-(frameBound : Int) ≤ off.toInt ∧ off.toInt + (w.bytes : Int) ≤ 0)
      then some (env.writeStackSlot frameBound off w valT) else none
    | .scrPtr idx off =>
      match scrSizes[idx]? with
      | some sz => if decide (0 ≤ off.toInt ∧ off.toInt + (w.bytes : Int) ≤ (sz : Int))
        then some env else none
      | none => none
    | .pub | .retAddr | .sec => none

/-- Check a shift count expression: immediates are always public; `.cl` requires `rcx` public. -/
@[expose] public def checkShiftCount (env : CtEnv) : ShiftCountExpr → Bool
  | .imm8 _ => true
  | .cl => (env.gpr .rcx).isPub

public theorem checkAddr_sound [Labels]
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {a : AddrExpr} {addrT : Taint}
    (hchk : checkAddr env a = some addrT) (p : Std.Rco Int64) :
    letI : AddressSize := .mk .W64
    TaintVal sp₀ scrBases curRa addrT (a.interp d₁.regs p) (a.interp d₂.regs p) ∧
    a.interp d₁.regs p = a.interp d₂.regs p := by
  letI : AddressSize := .mk .W64
  unfold checkAddr at hchk; dsimp only at hchk
  by_cases hbad :
      !(match a.base with | some (.reg r) => (env.gpr r).isPub | some .rip | none => true) ||
      !(match a.idx with | some idx => (env.gpr idx.reg).isPub | none => true)
  · simp only [hbad, ↓reduceIte] at hchk; cases hchk
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad
    obtain ⟨hbaseOk, hidxOk⟩ := hbad
    have hbaseEq :
        (match a.base with
          | some (.reg r) => (d₁.regs.get64 r).toAddressSize.signed
          | some .rip => p.upper.toInt | none => 0) =
        (match a.base with
          | some (.reg r) => (d₂.regs.get64 r).toAddressSize.signed
          | some .rip => p.upper.toInt | none => 0) := by
      cases hb : a.base with
      | none => rfl
      | some br =>
        cases br with
        | rip => rfl
        | reg r => rw [hb] at hbaseOk; simp [(hlow.1 r).eq_of_isPub hbaseOk]
    have hidxEq :
        (match a.idx with
          | some ⟨r, c⟩ => (d₁.regs.get64 r).toAddressSize.signed * c.bytes | none => 0) =
        (match a.idx with
          | some ⟨r, c⟩ => (d₂.regs.get64 r).toAddressSize.signed * c.bytes | none => 0) := by
      cases hi : a.idx with
      | none => rfl
      | some ix => rw [hi] at hidxOk; simp [(hlow.1 ix.reg).eq_of_isPub hidxOk]
    have haddrEq : a.interp d₁.regs p = a.interp d₂.regs p := by
      dsimp only [AddrExpr.interp]
      exact congrArg (fun x => BitVec.ofInt _ (x + (a.disp.interp! p).toInt))
        ((congrArg (· + _) hbaseEq).trans (congrArg (_ + ·) hidxEq))
    have hbaseAdd : ∀ (r : Reg64) (d : Int64),
        a.base = some (.reg r) → a.idx = none → a.disp = .int64 d →
        a.interp d₁.regs p = d₁.regs.get64 r + d.toBitVec ∧
        a.interp d₂.regs p = d₂.regs.get64 r + d.toBitVec := fun r d hb hi hd => by
      have aux : ∀ regs : Reg64s, a.interp regs p = regs.get64 r + d.toBitVec := fun regs => by
        simp only [AddrExpr.interp, hb, hi, hd, ConstExpr.interp!, BitVec.toAddressSize,
          BitVec.take, BitVec.signed, Width.bits, Int.add_zero]
        have hdrop : (regs.get64 r).extractLsb' 0 64 = regs.get64 r :=
          BitVec.eq_of_toNat_eq (by simp)
        change BitVec.ofInt 64 (((regs.get64 r).extractLsb' 0 64).toInt + d.toInt) = _
        rw [hdrop, BitVec.ofInt_add, BitVec.ofInt_toInt, ← int64_toBitVec_eq_ofInt]
      exact ⟨aux d₁.regs, aux d₂.regs⟩
    refine ⟨?_, haddrEq⟩
    cases hb : a.base with
    | none => rw [hb] at hchk; cases hchk; exact haddrEq
    | some br =>
      cases br with
      | rip => rw [hb] at hchk; cases hchk; exact haddrEq
      | reg r =>
        cases hi : a.idx with
        | some _ => rw [hb, hi] at hchk; cases hchk; exact haddrEq
        | none =>
          cases hd : a.disp with
          | int64 d =>
            rw [hb, hi, hd] at hchk; dsimp only at hchk
            obtain ⟨ha1, ha2⟩ := hbaseAdd r d hb hi hd
            cases hg : env.gpr r with
            | spRel off =>
              rw [hg] at hchk; cases hchk
              have hv := hlow.1 r; rw [hg] at hv
              simp only [TaintVal, ha1, ha2, hv.1, hv.2, bv64_int64_add, BitVec.add_assoc,
                and_self]
            | scrPtr idx off =>
              rw [hg] at hchk; cases hchk
              have hv := hlow.1 r; rw [hg] at hv; simp only [TaintVal] at hv ⊢
              cases hsb : scrBases[idx]? with
              | none => rw [hsb] at hv; exact hv.elim
              | some base =>
                rw [hsb] at hv; dsimp only at hv ⊢
                simp only [ha1, ha2, hv.1, hv.2, bv64_int64_add, BitVec.add_assoc, and_self]
            | pub | retAddr | sec => rw [hg] at hchk; cases hchk; exact haddrEq
          | _ => rw [hb, hi, hd] at hchk; cases hchk; exact haddrEq

public theorem checkReadRm_sound [Labels]
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : Width} {rm : RegOrMem w} {t : Taint}
    (hchk : checkReadRm env w rm = some t) (p : Std.Rco Int64)
    {ret₁ ret₂ : w.type → MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : @RegOrMem.interp w _ (.mk .W64) rm d₁ p ret₁ |> x64EffectsTrace tr₁ st₁')
    (htr₂ : @RegOrMem.interp w _ (.mk .W64) rm d₂ p ret₂ |> x64EffectsTrace tr₂ st₂') :
    ∃ (pref tr₁' tr₂' : LeakTrace) (v₁ v₂ : w.type),
      tr₁ = pref ++ tr₁' ∧ tr₂ = pref ++ tr₂' ∧
      TaintValW sp₀ scrBases curRa t v₁ v₂ ∧
      x64EffectsTrace tr₁' st₁' (ret₁ v₁ d₁) ∧
      x64EffectsTrace tr₂' st₂' (ret₂ v₂ d₂) := by
  letI : AddressSize := .mk .W64
  cases rm with
  | reg r =>
    simp only [checkReadRm, Option.some.injEq] at hchk; subst hchk
    exact ⟨[], tr₁, tr₂, d₁.regs.get r, d₂.regs.get r, rfl, rfl,
      ctLowEq_readReg_taintValW hlow r, htr₁, htr₂⟩
  | mem a =>
    simp only [checkReadRm, bind, Option.bind] at hchk
    cases ha : checkAddr env a with
    | none => rw [ha] at hchk; cases hchk
    | some addrT =>
      rw [ha] at hchk
      obtain ⟨haddrTv, haddrEq⟩ := checkAddr_sound hlow ha p
      simp only [RegOrMem.interp, BitVec.zeroExtend] at htr₁ htr₂
      change x64EffectsTrace tr₁ st₁' (d₁.load (a.interp d₁.regs p) w ret₁) at htr₁
      change x64EffectsTrace tr₂ st₂' (d₂.load (a.interp d₂.regs p) w ret₂) at htr₂
      rw [← haddrEq] at htr₂
      obtain ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, hl1, hl2, hk1, hk2⟩ :=
        load_trace_lockstep htr₁ htr₂
      refine ⟨accessEvents false (a.interp d₁.regs p) (UInt64.ofNat w.bytes),
        tr₁', tr₂', .ofInt _ i₁, .ofInt _ i₂, rfl, rfl, ?_, hk1, hk2⟩
      cases w with
      | W64 =>
        cases addrT with
        | spRel off =>
          simp only [Option.some.injEq] at hchk; subst hchk
          cases hp : env.lookupSlot off with
          | sec => trivial
          | _ =>
            rcases hlow.2.2.2.2 off (by simp [hp, Taint.isPub]) with ⟨j₁, j₂, hj1, hj2, htv⟩
            rw [haddrTv.1] at hl1 hl2; rw [hl1] at hj1; cases hj1; rw [hl2] at hj2; cases hj2
            simpa [TaintValW, hp] using htv
        | _ => simp only [Option.some.injEq] at hchk; subst hchk; trivial
      | W32 | W16 | W8 =>
        simp only [Option.some.injEq] at hchk; subst hchk; intro hp; cases hp

public theorem checkReadOpd_sound [Labels]
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {w : Width} {opd : Operand w} {t : Taint}
    (hchk : checkReadOpd env w opd = some t) (p : Std.Rco Int64)
    {ret₁ ret₂ : w.type → MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : @Operand.interp w _ (.mk .W64) opd d₁ p ret₁ |> x64EffectsTrace tr₁ st₁')
    (htr₂ : @Operand.interp w _ (.mk .W64) opd d₂ p ret₂ |> x64EffectsTrace tr₂ st₂') :
    ∃ (pref tr₁' tr₂' : LeakTrace) (v₁ v₂ : w.type),
      tr₁ = pref ++ tr₁' ∧ tr₂ = pref ++ tr₂' ∧
      TaintValW sp₀ scrBases curRa t v₁ v₂ ∧
      x64EffectsTrace tr₁' st₁' (ret₁ v₁ d₁) ∧
      x64EffectsTrace tr₂' st₂' (ret₂ v₂ d₂) := by
  cases opd with
  | regOrMem rm => exact checkReadRm_sound hlow hchk p htr₁ htr₂
  | imm c =>
    simp only [checkReadOpd, Option.some.injEq] at hchk; subst hchk
    refine ⟨[], tr₁, tr₂, (c.interp! p).toBitVec.truncate _, (c.interp! p).toBitVec.truncate _,
      rfl, rfl, ?_, htr₁, htr₂⟩
    cases w <;> simp [TaintValW, TaintVal]

/-- Helper for `.scrPtr` branch shared by `checkWriteDst_sound` and `checkWriteAvxDst_sound`. -/
public theorem checkWriteMem_scrPtr {bytes : Nat} {idx : Nat} {off : Int64}
    {addr : BitVec 64} {v₁ v₂ : Int}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ p ∈ env.slots, CtEnv.slotInFrame frameBound p.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (haddrTv : TaintVal sp₀ (scrBufs.map Prod.fst) curRa (.scrPtr idx off) addr addr)
    (hl1s : (Mem.loadInt d₁.dmem addr bytes).isSome = true)
    (hl2s : (Mem.loadInt d₂.dmem addr bytes).isSome = true)
    (hchk : (match (scrBufs.map (fun b => b.2.length))[idx]? with
      | some sz => if decide (0 ≤ off.toInt ∧ off.toInt + (bytes : Int) ≤ (sz : Int))
        then some env else none
      | none => none) = some env') :
    env' = env ∧
    CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env
      { d₁ with dmem := Mem.storeInt d₁.dmem addr bytes v₁ }
      { d₂ with dmem := Mem.storeInt d₂.dmem addr bytes v₂ } ∧
    CallerStackPres spTop depthOff d₁.dmem d₂.dmem
      (Mem.storeInt d₁.dmem addr bytes v₁) (Mem.storeInt d₂.dmem addr bytes v₂) := by
  cases hsz : (scrBufs.map (fun b => b.2.length))[idx]? with
  | none => rw [hsz] at hchk; cases hchk
  | some sz =>
    rw [hsz] at hchk
    by_cases hoff : 0 ≤ off.toInt ∧ off.toInt + (bytes : Int) ≤ (sz : Int)
    · simp only [hoff.1, hoff.2, and_self, decide_true, ↓reduceIte, Option.some.injEq] at hchk
      subst hchk
      have haddrScr : match (scrBufs.map Prod.fst)[idx]? with
          | some base => addr = base + off.toBitVec | none => False := by
        cases hsb : (scrBufs.map Prod.fst)[idx]? with
        | none => simp [TaintVal, hsb] at haddrTv
        | some base => simp [TaintVal, hsb] at haddrTv; exact haddrTv
      obtain ⟨hlow', hpres⟩ := store_scrPtr_preserves hspEq hdepth hdisjScr hslotsIn hlow
        hsz hoff haddrScr hl1s hl2s
      exact ⟨rfl, hlow', hpres⟩
    · dsimp only at hchk; rw [decide_eq_false hoff] at hchk; cases hchk

public theorem checkWriteDst_sound [Labels]
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ p ∈ env.slots, CtEnv.slotInFrame frameBound p.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    {w : Width} {dst : Dst w} {valT : Taint} {v₁ v₂ : w.type}
    (hchk : checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound env w dst valT =
      some env')
    (hv : TaintValW sp₀ (scrBufs.map Prod.fst) curRa valT v₁ v₂)
    (p : Std.Rco Int64)
    {ret₁ ret₂ : MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : @MachineData.set w _ (.mk .W64) d₁ dst v₁ p ret₁ |> x64EffectsTrace tr₁ st₁')
    (htr₂ : @MachineData.set w _ (.mk .W64) d₂ dst v₂ p ret₂ |> x64EffectsTrace tr₂ st₂') :
    ∃ (pref tr₁' tr₂' : LeakTrace) (d₁' d₂' : MachineData),
      tr₁ = pref ++ tr₁' ∧ tr₂ = pref ++ tr₂' ∧
      CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env' d₁' d₂' ∧
      (∀ q ∈ env'.slots, CtEnv.slotInFrame frameBound q.1 = true) ∧
      CallerStackPres spTop depthOff d₁.dmem d₂.dmem d₁'.dmem d₂'.dmem ∧
      x64EffectsTrace tr₁' st₁' (ret₁ d₁') ∧
      x64EffectsTrace tr₂' st₂' (ret₂ d₂') := by
  letI : AddressSize := .mk .W64
  cases dst with
  | reg r =>
    simp only [checkWriteDst, Option.some.injEq] at hchk; subst hchk
    exact ⟨[], tr₁, tr₂, d₁.setReg r v₁, d₂.setReg r v₂, rfl, rfl,
      ctLowEq_writeReg hlow r hv, by rw [slots_writeReg]; exact hslotsIn,
      CallerStackPres.refl _ _ _ _, htr₁, htr₂⟩
  | mem a =>
    simp only [checkWriteDst, bind, Option.bind] at hchk
    cases ha : checkAddr env a with
    | none => rw [ha] at hchk; cases hchk
    | some addrT =>
      rw [ha] at hchk
      obtain ⟨haddrTv, haddrEq⟩ := checkAddr_sound hlow ha p
      simp only [MachineData.set, BitVec.zeroExtend] at htr₁ htr₂
      change x64EffectsTrace tr₁ st₁' (d₁.store (a.interp d₁.regs p) v₁ ret₁) at htr₁
      change x64EffectsTrace tr₂ st₂' (d₂.store (a.interp d₂.regs p) v₂ ret₂) at htr₂
      rw [← haddrEq] at htr₂
      obtain ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, hl1, hl2, hk1, hk2⟩ := store_trace_lockstep htr₁ htr₂
      have hl1s : (Mem.loadInt d₁.dmem (a.interp d₁.regs p) w.bytes).isSome = true := by
        rw [hl1]; rfl
      have hl2s : (Mem.loadInt d₂.dmem (a.interp d₁.regs p) w.bytes).isSome = true := by
        rw [hl2]; rfl
      cases addrT with
      | spRel off =>
        dsimp only at hchk
        by_cases hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (w.bytes : Int) ≤ 0
        · simp only [hoff.1, hoff.2, and_self, decide_true, ↓reduceIte, Option.some.injEq] at hchk
          subst hchk; rw [haddrTv.1] at hl1s hl2s hk1 hk2
          obtain ⟨hlow', hsin', hpres⟩ :=
            ctLowEq_writeStackSlot hspEq hdepth hslotsIn hlow hoff hv hl1s hl2s
          exact ⟨accessEvents true (a.interp d₁.regs p) (UInt64.ofNat w.bytes), tr₁', tr₂',
            _, _, rfl, rfl, hlow', hsin', hpres, hk1, hk2⟩
        · rw [decide_eq_false hoff] at hchk; cases hchk
      | scrPtr idx off =>
        obtain ⟨henv, hlow', hpres⟩ := checkWriteMem_scrPtr (v₁ := v₁.toInt) (v₂ := v₂.toInt)
          hspEq hdepth hdisjScr hslotsIn hlow (haddrEq ▸ haddrTv) hl1s hl2s hchk
        subst henv
        exact ⟨accessEvents true (a.interp d₁.regs p) (UInt64.ofNat w.bytes), tr₁', tr₂',
          _, _, rfl, rfl, hlow', hslotsIn, hpres, hk1, hk2⟩
      | pub | retAddr | sec => cases hchk

public theorem shiftCount_interp_eq [Labels]
    (hlow : CtLowEq sp₀ scrBases curRa env d₁ d₂) {cnt : ShiftCountExpr}
    (hchk : checkShiftCount env cnt = true) (p : Std.Rco Int64) (w : Width) :
    cnt.interpMasked d₁ p w = cnt.interpMasked d₂ p w := by
  cases cnt with
  | imm8 _ => rfl
  | cl =>
    simp only [checkShiftCount] at hchk
    have hrcxU : d₁.regs.rcx = d₂.regs.rcx :=
      UInt64.toBitVec_inj.mp ((hlow.1 .rcx).eq_of_isPub hchk)
    simp [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, hrcxU]

/-! ## 5. Single-Step Postcondition & Generic Opcode-Class Combinators -/

/-- Shared register/flag/domain low-equivalence on non-`rsp` GPRs at `call`/`ret` boundaries. -/
@[expose] public def NonRspLowEq (sp₀ : BitVec 64) (scrBases : List (BitVec 64)) (curRa : Int64)
    (env : CtEnv) (d₁ d₂ : MachineData) : Prop :=
  MemDomEq d₁.dmem d₂.dmem ∧
  (∀ r : Reg64, r ≠ .rsp →
    TaintVal sp₀ scrBases curRa (env.gpr r) (d₁.regs.get64 r) (d₂.regs.get64 r)) ∧
  (∀ m : RegMm, (env.zmm m).isPub = true → d₁.zmms.get512 m = d₂.zmms.get512 m) ∧
  (env.flags.isPub = true → FlagsLowEq d₁.status d₂.status)

/-- Postcondition for single-instruction lockstep soundness. -/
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
  | .call callee spOffAfter envBefore =>
      envBefore = env ∧ st₁'.pc = Labels.label callee ∧ st₂'.pc = Labels.label callee ∧
      st₁'.data.regs.get64 .rsp = sp₀ + spOffAfter.toBitVec ∧
      st₂'.data.regs.get64 .rsp = sp₀ + spOffAfter.toBitVec ∧
      Mem.loadInt st₁'.data.dmem (sp₀ + spOffAfter.toBitVec) 8 =
        some (Int.ofBytes (Int.toBytes 8 p.upper.toBitVec.toInt)) ∧
      Mem.loadInt st₂'.data.dmem (sp₀ + spOffAfter.toBitVec) 8 =
        some (Int.ofBytes (Int.toBytes 8 p.upper.toBitVec.toInt)) ∧
      NonRspLowEq sp₀ (scrBufs.map Prod.fst) curRa env st₁'.data st₂'.data ∧
      CallerStackPres spTop depthOff d₁.dmem d₂.dmem st₁'.data.dmem st₂'.data.dmem ∧
      (∀ (sOff : Int64), spOffAfter.toInt + 8 ≤ sOff.toInt →
        SlotEq sp₀ (scrBufs.map Prod.fst) curRa st₁'.data.dmem st₂'.data.dmem
          sOff (env.lookupSlot sOff))
  | .ret envAtRet =>
      envAtRet = env ∧ st₁'.pc = curRa ∧ st₂'.pc = curRa ∧
      st₁'.data.regs.get64 .rsp = sp₀ + 8#64 ∧ st₂'.data.regs.get64 .rsp = sp₀ + 8#64 ∧
      NonRspLowEq sp₀ (scrBufs.map Prod.fst) curRa env st₁'.data st₂'.data ∧
      st₁'.data.dmem = d₁.dmem ∧ st₂'.data.dmem = d₂.dmem

public theorem step_done_fall [Labels] {d₁' d₂' : MachineData} {p : Std.Rco Int64}
    {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow' : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env' d₁' d₂')
    (hsin' : ∀ q ∈ env'.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hpres : CallerStackPres spTop depthOff d₁.dmem d₂.dmem d₁'.dmem d₂'.dmem)
    (htr₁ : x64EffectsTrace tr₁ st₁' (.done ⟨d₁', p.upper⟩))
    (htr₂ : x64EffectsTrace tr₂ st₂' (.done ⟨d₂', p.upper⟩)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p
      st₁' st₂' (.fall env') := by
  rcases htr₁ with ⟨rfl, rfl⟩; rcases htr₂ with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, hlow', hsin', hpres⟩

/-- Generic combinator 1: read `RegOrMem wSrc`, transform `(a, status) ↦ (val, status')`,
write `Dst wDst`, fall through. Handles `movsx`, `movzx`, `not`, `inc`, `dec`, `neg`, etc. -/
public theorem sound_unary_rm_dst [Labels] {wSrc wDst : Width}
    {src : RegOrMem wSrc} {dst : Dst wDst} {ta valT fT : Taint}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    (hs : checkReadRm env wSrc src = some ta)
    (hw : checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
      { env with flags := fT } wDst dst valT = some env')
    (f : wSrc.type → StatusFlags → wDst.type × StatusFlags)
    (hf : ∀ a₁ a₂ s₁ s₂,
      TaintValW sp₀ (scrBufs.map Prod.fst) curRa ta a₁ a₂ →
      (env.flags.isPub = true → FlagsLowEq s₁ s₂) →
      TaintValW sp₀ (scrBufs.map Prod.fst) curRa valT (f a₁ s₁).1 (f a₂ s₂).1 ∧
      (fT.isPub = true → FlagsLowEq (f a₁ s₁).2 (f a₂ s₂).2))
    (p : Std.Rco Int64) {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp wSrc _ (.mk .W64) src d₁ p fun a d =>
      let r := f a d.status
      @MachineData.set wDst _ (.mk .W64) { d with status := r.2 } dst r.1 p
        (fun d' => .done ⟨d', p.upper⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp wSrc _ (.mk .W64) src d₂ p fun a d =>
      let r := f a d.status
      @MachineData.set wDst _ (.mk .W64) { d with status := r.2 } dst r.1 p
        (fun d' => .done ⟨d', p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p
      st₁' st₂' (.fall env') := by
  obtain ⟨p1, _, _, a1, a2, rfl, rfl, ha, hk1, hk2⟩ := checkReadRm_sound hlow hs p htr₁ htr₂
  obtain ⟨hv, hfl⟩ := hf a1 a2 d₁.status d₂.status ha hlow.2.2.1
  obtain ⟨pw, _, _, d1', d2', rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
    checkWriteDst_sound (env := { env with flags := fT })
      (d₁ := { d₁ with status := (f a1 d₁.status).2 })
      (d₂ := { d₂ with status := (f a2 d₂.status).2 })
      hspEq hdepth hdisjScr hslotsIn (ctLowEq_setFlags hlow fT hfl) hw hv p hk1 hk2
  obtain ⟨heq, hpost⟩ := step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂) hlow' hsin' hpres hd1 hd2
  exact ⟨by rw [heq], hpost⟩

/-- Generic combinator 2a: read `Operand w` (`src`), read `RegOrMem w` (`dst`), compute
`(val, status')`, write `dst`, fall through. Handles `add`, `sub`, `adc`, `sbb`. -/
public theorem sound_binop_opd_rm [Labels] {w : Width} {dst : Dst w} {src : Operand w}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    {ta tb fT : Taint}
    (hs : checkReadOpd env w src = some ta) (hd : checkReadRm env w dst = some tb)
    (hfT : fT = .pub ∨ fT = .sec)
    (hw : checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
      { env with flags := fT } w dst fT = some env')
    (f : w.type → w.type → StatusFlags → w.type × StatusFlags)
    (hfEq : ∀ a₁ a₂ b₁ b₂ s₁ s₂,
      TaintValW sp₀ (scrBufs.map Prod.fst) curRa ta a₁ a₂ →
      TaintValW sp₀ (scrBufs.map Prod.fst) curRa tb b₁ b₂ →
      (env.flags.isPub = true → FlagsLowEq s₁ s₂) →
      fT.isPub = true →
      (f a₁ b₁ s₁).1 = (f a₂ b₂ s₂).1 ∧ FlagsLowEq (f a₁ b₁ s₁).2 (f a₂ b₂ s₂).2)
    (p : Std.Rco Int64) {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : x64EffectsTrace tr₁ st₁' (@Operand.interp w _ (.mk .W64) src d₁ p fun a d =>
      @RegOrMem.interp w _ (.mk .W64) dst d p fun b d =>
        let r := f a b d.status
        @MachineData.set w _ (.mk .W64) { d with status := r.2 } dst r.1 p
          (fun d' => .done ⟨d', p.upper⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@Operand.interp w _ (.mk .W64) src d₂ p fun a d =>
      @RegOrMem.interp w _ (.mk .W64) dst d p fun b d =>
        let r := f a b d.status
        @MachineData.set w _ (.mk .W64) { d with status := r.2 } dst r.1 p
          (fun d' => .done ⟨d', p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂'
      (.fall env') := by
  obtain ⟨p1, _, _, a1, a2, rfl, rfl, ha, hk1, hk2⟩ := checkReadOpd_sound hlow hs p htr₁ htr₂
  obtain ⟨p2, _, _, b1, b2, rfl, rfl, hb, hk1', hk2'⟩ := checkReadRm_sound hlow hd p hk1 hk2
  obtain ⟨pw, _, _, d1', d2', rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
    checkWriteDst_sound (env := { env with flags := fT })
      (d₁ := { d₁ with status := (f a1 b1 d₁.status).2 })
      (d₂ := { d₂ with status := (f a2 b2 d₂.status).2 })
      hspEq hdepth hdisjScr hslotsIn
      (ctLowEq_setFlags hlow fT fun hp =>
        (hfEq a1 a2 b1 b2 d₁.status d₂.status ha hb hlow.2.2.1 hp).2)
      hw (TaintValW.of_eq hfT fun hp =>
        (hfEq a1 a2 b1 b2 d₁.status d₂.status ha hb hlow.2.2.1 hp).1)
      p hk1' hk2'
  obtain ⟨heq, hpost⟩ := step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂) hlow' hsin' hpres hd1 hd2
  exact ⟨by rw [heq], hpost⟩

/-- Generic combinator 2b: read `RegOrMem w` (`src1`), read `Operand w` (`src2`), strip optional
undefined `af`, write `dst` with updated flags, fall through. Handles `and`, `or`, `xor`. -/
public theorem sound_binop_rm_opd [Labels] {w : Width} {src1 : RegOrMem w}
    {src2 : Operand w} {dst : Dst w}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    {ta tb : Taint}
    (h1 : checkReadRm env w src1 = some ta) (h2 : checkReadOpd env w src2 = some tb)
    (hw : checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
      { env with flags := Taint.joinVal ta tb } w dst (Taint.joinVal ta tb) = some env')
    (op : w.type → w.type → w.type) (p : Std.Rco Int64) {tr₁ tr₂ : LeakTrace}
    {st₁' st₂' : MachineState}
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) src1 d₁ p fun a d =>
      @Operand.interp w _ (.mk .W64) src2 d p fun b d =>
        Effects.undefined fun af =>
          let v := op a b
          @MachineData.set w _ (.mk .W64)
            { d with status := StatusFlags.from_result v { cf := false, af := af, of := false } }
            dst v p (fun d' => .done ⟨d', p.upper⟩)))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) src1 d₂ p fun a d =>
      @Operand.interp w _ (.mk .W64) src2 d p fun b d =>
        Effects.undefined fun af =>
          let v := op a b
          @MachineData.set w _ (.mk .W64)
            { d with status := StatusFlags.from_result v { cf := false, af := af, of := false } }
            dst v p (fun d' => .done ⟨d', p.upper⟩))) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂'
      (.fall env') := by
  obtain ⟨p1, _, _, a1, a2, rfl, rfl, ha, hk1, hk2⟩ := checkReadRm_sound hlow h1 p htr₁ htr₂
  obtain ⟨p2, _, _, b1, b2, rfl, rfl, hb, hk1', hk2'⟩ := checkReadOpd_sound hlow h2 p hk1 hk2
  rcases hk1' with ⟨af1, hk1''⟩; rcases hk2' with ⟨af2, hk2''⟩
  let f₁ := StatusFlags.from_result (op a1 b1) { cf := false, af := af1, of := false }
  let f₂ := StatusFlags.from_result (op a2 b2) { cf := false, af := af2, of := false }
  obtain ⟨pw, _, _, d1', d2', rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
    checkWriteDst_sound (env := { env with flags := Taint.joinVal ta tb })
      (d₁ := { d₁ with status := f₁ }) (d₂ := { d₂ with status := f₂ })
      hspEq hdepth hdisjScr hslotsIn (ctLowEq_setFlags hlow (Taint.joinVal ta tb) fun hp => by
        dsimp only [f₁, f₂]
        have : a1 = a2 ∧ b1 = b2 := by grind
        rw [this.1, this.2]; exact flagsLowEq_from_result rfl rfl rfl)
      hw (TaintValW.of_eq (joinVal_eq_pub_or_sec ta tb) fun hp => by grind) p hk1'' hk2''
  obtain ⟨heq, hpost⟩ := step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂) hlow' hsin' hpres hd1 hd2
  exact ⟨by rw [heq], hpost⟩

/-- Generic combinator 3: shift/rotate operations (`shl`, `shr`, `sar`, `rol`, `ror`, `rcl`,
`rcr`, `shld`, `shrd`). Reads `dst`, checks public shift count, delegates inner nondeterministic
flag/value computation, writes `dst` with `.sec` flags, and falls through. -/
public theorem sound_shift_op [Labels] {w : Width} {dst : Dst w} {cnt : ShiftCountExpr}
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hslotsIn : ∀ q ∈ env.slots, CtEnv.slotInFrame frameBound q.1 = true)
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env d₁ d₂)
    {ta valT : Taint}
    (hsc : checkShiftCount env cnt = true)
    (hd : checkReadRm env w dst = some ta)
    (hvalps : valT = .pub ∨ valT = .sec)
    (hw : checkWriteDst (scrBufs.map (fun b => b.2.length)) frameBound
      { env with flags := .sec } w dst valT = some env')
    (body : w.type → MachineData → Effects)
    (p : Std.Rco Int64) {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hbody : ∀ (a₁ a₂ : w.type) (t₁ t₂ : LeakTrace),
      cnt.interpMasked d₁ p w = cnt.interpMasked d₂ p w →
      TaintValW sp₀ (scrBufs.map Prod.fst) curRa ta a₁ a₂ →
      x64EffectsTrace t₁ st₁' (body a₁ d₁) →
      x64EffectsTrace t₂ st₂' (body a₂ d₂) →
      ∃ f₁ f₂ v₁ v₂, (valT.isPub = true → v₁ = v₂) ∧
        x64EffectsTrace t₁ st₁' (@MachineData.set w _ (.mk .W64)
          { d₁ with status := f₁ } dst v₁ p (fun d => .done ⟨d, p.upper⟩)) ∧
        x64EffectsTrace t₂ st₂' (@MachineData.set w _ (.mk .W64)
          { d₂ with status := f₂ } dst v₂ p (fun d => .done ⟨d, p.upper⟩)))
    (htr₁ : x64EffectsTrace tr₁ st₁' (@RegOrMem.interp w _ (.mk .W64) dst d₁ p body))
    (htr₂ : x64EffectsTrace tr₂ st₂' (@RegOrMem.interp w _ (.mk .W64) dst d₂ p body)) :
    tr₁ = tr₂ ∧ StepPost spTop sp₀ depthOff scrBufs curRa frameBound env d₁ d₂ p st₁' st₂'
      (.fall env') := by
  obtain ⟨p1, t1, t2, a1, a2, rfl, rfl, ha, hk1, hk2⟩ := checkReadRm_sound hlow hd p htr₁ htr₂
  obtain ⟨f1, f2, v1, v2, hvEq, hs1, hs2⟩ :=
    hbody a1 a2 t1 t2 (shiftCount_interp_eq hlow hsc p w) ha hk1 hk2
  obtain ⟨pw, _, _, d1', d2', rfl, rfl, hlow', hsin', hpres, hd1, hd2⟩ :=
    checkWriteDst_sound (env := { env with flags := .sec })
      (d₁ := { d₁ with status := f1 }) (d₂ := { d₂ with status := f2 })
      hspEq hdepth hdisjScr hslotsIn (ctLowEq_setFlags hlow .sec (fun h => by cases h))
      hw (TaintValW.of_eq hvalps hvEq) p hs1 hs2
  obtain ⟨heq, hpost⟩ := step_done_fall (env := env) (d₁ := d₁) (d₂ := d₂) hlow' hsin' hpres hd1 hd2
  exact ⟨by rw [heq], hpost⟩

end EnvLemmas

end LeanQbe.T.Amd64.Native
