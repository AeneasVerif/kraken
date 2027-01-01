module

public import LeanQbe.T.Native.CtTrace
public import LeanQbe.T.Native.CtMem
public import LeanQbe.T.Native.EffectsSem
public import LeanQbe.T.Native.CtSemCommon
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

open Std
open Kraken (Labels require_access)
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Hardware Leakage Trace Semantics over `Effects` -/

/-- Leakage-instrumented single-step operational semantics of a Kraken AArch64 `Effects` tree
(instantiating canonical `LeanQbe.T.Native.effectsTrace`). -/
public abbrev arm64EffectsTrace : LeakTrace → MachineState → Effects → Prop :=
  effectsTrace

/-- Forgetful projection from `arm64EffectsTrace` to `arm64EffectsReach`. -/
public theorem arm64EffectsTrace_to_reach (eff : Effects) {tr : LeakTrace} {st' : MachineState}
    (htr : arm64EffectsTrace tr st' eff) : arm64EffectsReach st' eff :=
  effectsTrace_to_reach eff htr
#assert_std3 arm64EffectsTrace_to_reach

/-- Soundness of `arm64EffectsTrace` against omnisemantic `Effects.All`. -/
public theorem arm64EffectsTrace_sound (eff : Effects) {P : MachineState → Prop}
    {tr : LeakTrace} {st' : MachineState}
    (hall : eff.All P) (htr : arm64EffectsTrace tr st' eff) : P st' :=
  effectsTrace_sound eff hall htr
#assert_std3 arm64EffectsTrace_sound

/-- Every `Effects.All`-safe `Effects` tree admits at least one concrete leakage trace. -/
public theorem arm64EffectsTrace_exists (eff : Effects) {P : MachineState → Prop}
    (hall : eff.All P) : ∃ tr st', arm64EffectsTrace tr st' eff ∧ P st' :=
  effectsTrace_exists eff hall
#assert_std3 arm64EffectsTrace_exists

public theorem arm64EffectsTrace_require_read_access {addr : BitVec 64} {bytes : BitVec 64}
    {ok : Unit → Effects} {tr : LeakTrace} {st' : MachineState} :
    arm64EffectsTrace tr st' (require_access require_read_access addr bytes ok) ↔
      ∃ tr', tr = accessEvents false addr bytes ++ tr' ∧ arm64EffectsTrace tr' st' (ok ()) :=
  effectsTrace_require_read_access
#assert_std3 arm64EffectsTrace_require_read_access

public theorem arm64EffectsTrace_require_write_access {addr : BitVec 64} {bytes : BitVec 64}
    {ok : Unit → Effects} {tr : LeakTrace} {st' : MachineState} :
    arm64EffectsTrace tr st' (require_access require_write_access addr bytes ok) ↔
      ∃ tr', tr = accessEvents true addr bytes ++ tr' ∧ arm64EffectsTrace tr' st' (ok ()) :=
  effectsTrace_require_write_access
#assert_std3 arm64EffectsTrace_require_write_access

/-! ## 2. Leakage-Instrumented `byteSem` Step Relations (`byteStepCT` & `ByteStepsCT`) -/

/-- Single-step leakage-instrumented transition under host-free AArch64 `stepB`. -/
@[expose] public def byteStepCT (img : CodeImage) (baseAddr : Int64) (st : MachineState)
    (tr : LeakTrace) (st' : MachineState) : Prop :=
  byteStepCTCore (fun img baseAddr s => stepB img baseAddr s .done) img baseAddr st tr st'

/-- Multi-step leakage-instrumented execution under `stepB`, stopping at the first arrival at
return address `ra` (`st.pc ≠ ra` on every taken step, eliminating post-return stutter). -/
public abbrev ByteStepsCT (img : CodeImage) (baseAddr ra : Int64) :
    MachineState → LeakTrace → MachineState → Prop :=
  StepsCT Kraken.MachineState.pc (byteStepCT img baseAddr) ra

public theorem byteStepCT_to_byteStepRel {img : CodeImage} {baseAddr : Int64}
    {st st' : MachineState} {tr : LeakTrace}
    (h : byteStepCT img baseAddr st tr st') : byteStepRel img baseAddr st st' :=
  byteStepCTCore_to_reach h
#assert_std3 byteStepCT_to_byteStepRel

public theorem byteStepCT_sound {img : CodeImage} {baseAddr : Int64}
    {st st' : MachineState} {tr : LeakTrace} {P : MachineState → Prop}
    (hstep : byteStep1 img baseAddr st P)
    (hct : byteStepCT img baseAddr st tr st') : P st' :=
  byteStepCTCore_sound (fun img baseAddr s => stepB img baseAddr s .done) hstep hct
#assert_std3 byteStepCT_sound

public theorem byteStepCT_exists {img : CodeImage} {baseAddr : Int64}
    {st : MachineState} {P : MachineState → Prop}
    (hstep : byteStep1 img baseAddr st P) :
    ∃ tr st', byteStepCT img baseAddr st tr st' ∧ P st' :=
  byteStepCTCore_exists (fun img baseAddr s => stepB img baseAddr s .done) hstep
#assert_std3 byteStepCT_exists

public theorem ByteStepsCT.pc_eq_ra {img : CodeImage} {baseAddr ra : Int64}
    {st st' : MachineState} {tr : LeakTrace}
    (h : ByteStepsCT img baseAddr ra st tr st') : st'.pc = ra :=
  StepsCT.pc_eq_ra h
#assert_std3 ByteStepsCT.pc_eq_ra

/-- Forgetful projection from `ByteStepsCT` to standard `byteSem` `ByteSteps`. -/
public theorem ByteStepsCT.toByteSteps {img : CodeImage} {baseAddr ra : Int64}
    {st st' : MachineState} {tr : LeakTrace}
    (h : ByteStepsCT img baseAddr ra st tr st') : ByteSteps img baseAddr st st' :=
  StepsCT.toSteps (fun {_ _ _} hs => byteStepCT_to_byteStepRel hs) h
#assert_std3 ByteStepsCT.toByteSteps

/-- Compatibility with `Eventually (byteStep1 ...)`: every terminating `byteSem` derivation
ending at `ra` (outside the image) admits a concrete `ByteStepsCT` trace satisfying `P`. -/
public theorem byteStepsCT_exists_of_eventually {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} {st₀ : MachineState}
    (hev : Eventually (byteStep1 img baseAddr) (fun st => st.pc = ra ∧ P st) st₀) :
    ∃ tr st', ByteStepsCT img baseAddr ra st₀ tr st' ∧ P st' :=
  stepsCT_exists_of_eventually byteStepCT_exists
    (fun h hpc => byte_eventually_sound_at_ra hra h (.refl _) hpc) hev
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
        post ins ⟨(st'.data.regs.getXReg .X0).toBitVec, outs⟩ :=
  byteStepsCT_exists_of_spec_base (M := arm64Machine) (BaseOk := fun b => b.toUInt64.toNat % 4 = 0)
    (step1 := byteStep1) (stepCT := byteStepCT) (fun {_ _ _ _} => byteStepCT_exists)
    (fun {_ _ _} hra {_ _} h hpc => byte_eventually_sound_at_ra hra h (.refl _) hpc)
    (fun _ _ => Iff.rfl) hspec.2.2 halign hfit hent hoff hdom hconf
#assert_std3 byteStepsCT_exists_of_spec

/-! ## 3. Direct `stepB` = `Instr.interp` Bridge at Loaded Instruction Indices -/

/-- Taking any `byteStepCT` transition at a loaded instruction index `k` implies 4-byte
alignment of `baseAddr`. -/
public theorem baseAlign_of_byteStepCT_at_instr
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    {k : Nat} {ins : Instr}
    (hpk : h.prog[k]? = some (.instr ins))
    {st st' : MachineState} {tr : LeakTrace}
    (hpc : st.pc = @Host.addrOf h k)
    (hstep : byteStepCT img baseAddr st tr st') :
    baseAddr.toUInt64.toNat % 4 = 0 := by
  obtain ⟨_, _, _, _, hlo, hhi⟩ := instr_pc_bounds_of_loaded hload hpk hpc
  have hinRange : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := by omega
  unfold byteStepCT byteStepCTCore stepB at hstep; dsimp only at hstep
  rw [dite_eq_left hinRange] at hstep
  by_cases hal : baseAddr.toUInt64.toNat % 4 = 0 ∧
      st.pc.toUInt64.toNat % 4 = 0 ∧
      st.pc.toUInt64.toNat + 4 ≤ baseAddr.toUInt64.toNat + img.text.size
  · exact hal.1
  · rw [dite_eq_right hal] at hstep; exact False.elim hstep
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
    {k : Nat} {ins : Instr}
    (hpk : h.prog[k]? = some (.instr ins))
    {st : MachineState} (hpc : st.pc = @Host.addrOf h k) :
    stepB img baseAddr st .done =
      @Instr.interp (Kraken.Executable.labels (@Host.exe h)) ins st.data
        ⟨st.pc, st.pc + Int64.ofNat 4⟩
        (fun data' => .done ⟨data', st.pc + Int64.ofNat 4⟩)
        (fun tgt data' => .done ⟨data', tgt⟩) :=
  stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc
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
      tr₁ = accessEvents false addr (BitVec.ofNat 64 w.bytes) ++ tr₁' ∧
      tr₂ = accessEvents false addr (BitVec.ofNat 64 w.bytes) ++ tr₂' ∧
      Mem.loadInt d₁.dmem addr w.bytes = some i₁ ∧
      Mem.loadInt d₂.dmem addr w.bytes = some i₂ ∧
      arm64EffectsTrace tr₁' st₁' (ret₁ (.ofInt _ i₁) d₁) ∧
      arm64EffectsTrace tr₂' st₂' (ret₂ (.ofInt _ i₂) d₂) := by
  dsimp only [arm64EffectsTrace, MachineData.load, MachineData.loadBytes,
    Kraken.Effects.loadBytes] at htr₁ htr₂
  rw [effectsTrace_require_read_access] at htr₁ htr₂
  rcases htr₁ with ⟨tr₁', rfl, hk₁⟩; rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
  cases hb₁ : Mem.loadBytes d₁.dmem addr w.bytes with
  | none => rw [hb₁] at hk₁; exact hk₁.elim
  | some bs₁ =>
    cases hb₂ : Mem.loadBytes d₂.dmem addr w.bytes with
    | none => rw [hb₂] at hk₂; exact hk₂.elim
    | some bs₂ =>
      rw [hb₁] at hk₁; rw [hb₂] at hk₂
      refine ⟨tr₁', tr₂', Int.ofBytes bs₁, Int.ofBytes bs₂, rfl, rfl, ?_, ?_, hk₁, hk₂⟩
      · simp [Mem.loadInt, hb₁]
      · simp [Mem.loadInt, hb₂]

public theorem store_trace_lockstep {d₁ d₂ : MachineData}
    {addr : BitVec 64} {w : MemWidth} {v₁ v₂ : w.type}
    {ret₁ ret₂ : MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : arm64EffectsTrace tr₁ st₁' (d₁.store addr (w := w) v₁ ret₁))
    (htr₂ : arm64EffectsTrace tr₂ st₂' (d₂.store addr (w := w) v₂ ret₂)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = accessEvents true addr (BitVec.ofNat 64 w.bytes) ++ tr₁' ∧
      tr₂ = accessEvents true addr (BitVec.ofNat 64 w.bytes) ++ tr₂' ∧
      Mem.loadInt d₁.dmem addr w.bytes = some i₁ ∧
      Mem.loadInt d₂.dmem addr w.bytes = some i₂ ∧
      arm64EffectsTrace tr₁' st₁'
        (ret₁ { d₁ with dmem := Mem.storeInt d₁.dmem addr w.bytes v₁.toInt }) ∧
      arm64EffectsTrace tr₂' st₂'
        (ret₂ { d₂ with dmem := Mem.storeInt d₂.dmem addr w.bytes v₂.toInt }) := by
  dsimp only [arm64EffectsTrace, MachineData.store, MachineData.storeBytes,
    Kraken.Effects.storeBytes, BitVec.toBytes] at htr₁ htr₂
  rw [Int.toBytes_length, effectsTrace_require_write_access] at htr₁ htr₂
  rcases htr₁ with ⟨tr₁', rfl, hk₁⟩; rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
  cases hb₁ : Mem.loadBytes d₁.dmem addr w.bytes with
  | none => rw [hb₁] at hk₁; exact hk₁.elim
  | some bs₁ =>
    cases hb₂ : Mem.loadBytes d₂.dmem addr w.bytes with
    | none => rw [hb₂] at hk₂; exact hk₂.elim
    | some bs₂ =>
      rw [hb₁] at hk₁; rw [hb₂] at hk₂
      refine ⟨tr₁', tr₂', Int.ofBytes bs₁, Int.ofBytes bs₂, rfl, rfl, ?_, ?_, hk₁, hk₂⟩
      · simp [Mem.loadInt, hb₁]
      · simp [Mem.loadInt, hb₂]

public theorem addrExpr_checkSPAlignment_trace {mem : AddrExpr} {d : MachineData}
    {ok : Unit → Effects} {tr : LeakTrace} {st' : MachineState}
    (htr : arm64EffectsTrace tr st' (mem.checkSPAlignment d ok)) :
    arm64EffectsTrace tr st' (ok ()) := by
  unfold AddrExpr.checkSPAlignment at htr
  split at htr <;> first | exact htr | (split at htr <;> first | exact htr.elim | exact htr)

public theorem unscaledAddrExpr_checkSPAlignment_trace {mem : UnscaledAddrExpr} {d : MachineData}
    {ok : Unit → Effects} {tr : LeakTrace} {st' : MachineState}
    (htr : arm64EffectsTrace tr st' (mem.checkSPAlignment d ok)) :
    arm64EffectsTrace tr st' (ok ()) := by
  unfold UnscaledAddrExpr.checkSPAlignment at htr
  split at htr <;> first | exact htr | (split at htr <;> first | exact htr.elim | exact htr)

public theorem xreg_beq_self (r : XReg) : (r == r) = true := by cases r <;> rfl

public theorem xreg_beq_false {r1 r2 : XReg} (h : r1 ≠ r2) : (r1 == r2) = false := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl h | rfl

public theorem reg64s_getXReg_setXReg (regs : Reg64s) (r r' : XReg) (v : BitVec 64) :
    ((regs.setXReg r v).getXReg r').toBitVec =
      if r' == r then v else (regs.getXReg r').toBitVec := by
  by_cases h : r' = r
  · subst h; simp only [xreg_beq_self, ↓reduceIte]
    cases r' <;> rfl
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
    c.evalBranchTarget p = Labels.label! l := by
  cases c <;> simp [branchTargetLabel] at h
  subst h; rfl

end LeanQbe.T.Arm64.Native
