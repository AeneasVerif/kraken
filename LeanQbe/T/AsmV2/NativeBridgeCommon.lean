module

public import LeanQbe.T.Native.Machine
public import LeanQbe.T.Native.EffectsSem
import LeanQbe.T.Native.ByteSemCommon
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free `AsmV2` Native Bridge Helpers (`LeanQbe.T.AsmV2.NativeBridgeCommon`)

Shared ISA-independent (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.X64`/`Kraken.AArch64` imports,
`<= std3`) operational step, `ArgsIn` unpacking, and low-memory initial call-state helpers
instantiated by `LeanQbe.T.Amd64.AsmV2.NativeBridge` and `LeanQbe.T.Arm64.AsmV2.NativeBridge`.
-/

set_option autoImplicit false

namespace LeanQbe.T.AsmV2

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.BenchmarkCertKit

/-! ## 1. Generic Kraken Operational Step Relation & Out-of-Image Stutter -/

/-- Operational single-step transition relation dual to an `Effects.All` step. -/
@[expose] public def krakenStepRel {Data : Type} {addrW : Nat}
    (stepDone : Kraken.MachineState Data → Kraken.Effects Data addrW)
    (s st' : Kraken.MachineState Data) : Prop :=
  effectsReach st' (stepDone s)

public theorem krakenStepRel_sound {Data : Type} {addrW : Nat}
    (stepDone : Kraken.MachineState Data → Kraken.Effects Data addrW)
    {s st' : Kraken.MachineState Data} {P : Kraken.MachineState Data → Prop}
    (hstep : (stepDone s).All P) (hr : krakenStepRel stepDone s st') : P st' :=
  effectsReach_sound (stepDone s) hstep hr

public theorem krakenStepRel_exists {Data : Type} {addrW : Nat}
    (stepDone : Kraken.MachineState Data → Kraken.Effects Data addrW)
    {s : Kraken.MachineState Data} {P : Kraken.MachineState Data → Prop}
    (hstep : (stepDone s).All P) :
    ∃ st', krakenStepRel stepDone s st' ∧ P st' :=
  effectsReach_exists (stepDone s) hstep

/-- Generic out-of-image stutter proof for any `Kraken.Executable` directive interpreter. -/
public theorem kraken_stepRel_stutter_of_ra_outside
    {Instr Const Data : Type} {addrW : Nat}
    {exe : Kraken.Executable Instr Const} {baseAddr ra : Int64} {textSize progLen : Nat}
    (interp : List (Kraken.Sized (Kraken.Directive Instr Const)) →
      Data → Int64 → (Int64 → Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW)
    (hNil : ∀ d pc (ret : Int64 → Data → Kraken.Effects Data addrW), interp [] d pc ret = ret pc d)
    (hlen : exe.program.length = progLen)
    (hstart : exe.startAddr = baseAddr)
    (htot : exe.sizeBefore progLen = textSize)
    (hfit : baseAddr.toUInt64.toNat + textSize < 2 ^ 64)
    (hra : RaOutsideImage baseAddr textSize ra) :
    ∀ (st st' : Kraken.MachineState Data), st.pc = ra →
      (effectsReach st'
        (interp (exe.directivesAtAddress st.pc) st.data st.pc
          (fun pc' s' => .done ⟨s', pc'⟩)) ↔ st' = st) := by
  intro ⟨data, pc⟩ st' hpc; dsimp only at hpc; subst hpc
  exact host_stepRel_stutter_of_ra_outside (effReach := effectsReach st') (interp := interp)
    hstart (hlen ▸ htot) hfit hra data (fun pc' s' => .done ⟨s', pc'⟩) (hNil _ _ _)

/-! ## 2. Generic 4/6-Argument `ArgsIn` Helpers & Low-Memory Initial Call State -/

/-- Construct `A.T.ArgsIn (as := [i64, i64, i64, i64])` from four `A.argAt` equalities. -/
public theorem argsIn_4_of_assign4 (A : BenchAbi) (r0 r1 r2 r3 : A.T.Reg)
    (hassign : A.T.toIsa.assignArgs [i64, i64, i64, i64] =
      some (.gpr r0, .gpr r1, .gpr r2, .gpr r3, ()))
    {s : A.T.mach.MData}
    (hg0 : A.T.mach.getGpr s r0 = A.argAt 0 s)
    (hg1 : A.T.mach.getGpr s r1 = A.argAt 1 s)
    (hg2 : A.T.mach.getGpr s r2 = A.argAt 2 s)
    (hg3 : A.T.mach.getGpr s r3 = A.argAt 3 s)
    {a0 a1 a2 a3 : BitVec 64}
    (h0 : A.argAt 0 s = a0) (h1 : A.argAt 1 s = a1)
    (h2 : A.argAt 2 s = a2) (h3 : A.argAt 3 s = a3) :
    A.T.ArgsIn (as := [i64, i64, i64, i64]) (a0, a1, a2, a3, ()) s :=
  ⟨_, hassign,
    .cons ⟨by decide, by dsimp only [i64] at *; simp [hg0, h0]⟩
      (.cons ⟨by decide, by dsimp only [i64] at *; simp [hg1, h1]⟩
        (.cons ⟨by decide, by dsimp only [i64] at *; simp [hg2, h2]⟩
          (.cons ⟨by decide, by dsimp only [i64] at *; simp [hg3, h3]⟩ .nil)))⟩

/-- Unpack `A.T.ArgsIn (as := [i64, i64, i64, i64, i64, i64])` into six `A.argAt` equalities. -/
public theorem unpack_argsIn_6 (A : BenchAbi) (r0 r1 r2 r3 r4 r5 : A.T.Reg)
    (hassign : A.T.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr r0, .gpr r1, .gpr r2, .gpr r3, .gpr r4, .gpr r5, ()))
    {s : A.T.mach.MData}
    (hg0 : A.T.mach.getGpr s r0 = A.argAt 0 s)
    (hg1 : A.T.mach.getGpr s r1 = A.argAt 1 s)
    (hg2 : A.T.mach.getGpr s r2 = A.argAt 2 s)
    (hg3 : A.T.mach.getGpr s r3 = A.argAt 3 s)
    (hg4 : A.T.mach.getGpr s r4 = A.argAt 4 s)
    (hg5 : A.T.mach.getGpr s r5 = A.argAt 5 s)
    {a0 a1 a2 a3 a4 a5 : BitVec 64}
    (hargs : A.T.ArgsIn (as := [i64, i64, i64, i64, i64, i64]) (a0, a1, a2, a3, a4, a5, ()) s) :
    A.argAt 0 s = a0 ∧ A.argAt 1 s = a1 ∧ A.argAt 2 s = a2 ∧
    A.argAt 3 s = a3 ∧ A.argAt 4 s = a4 ∧ A.argAt 5 s = a5 := by
  rcases hargs with ⟨locs, hlocs, htrel⟩
  rw [hassign] at hlocs
  have hlocsEq := Option.some.inj hlocs.symm; subst hlocsEq
  rcases htrel with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _⟩⟩⟩⟩⟩⟩
  have e0 : A.T.mach.getGpr s r0 = a0 := by simpa using x0.2
  have e1 : A.T.mach.getGpr s r1 = a1 := by simpa using x1.2
  have e2 : A.T.mach.getGpr s r2 = a2 := by simpa using x2.2
  have e3 : A.T.mach.getGpr s r3 = a3 := by simpa using x3.2
  have e4 : A.T.mach.getGpr s r4 = a4 := by simpa using x4.2
  have e5 : A.T.mach.getGpr s r5 = a5 := by simpa using x5.2
  exact ⟨hg0 ▸ e0, hg1 ▸ e1, hg2 ▸ e2, hg3 ▸ e3, hg4 ▸ e4, hg5 ▸ e5⟩

/-- Data fields for an architecture's low-memory (`< 2^63`) 6-argument initial call-state builder.
Kept separate from `LowInitStateOk : Prop` so proof terms stay out of data projections. -/
public structure LowInitStateOps (A : BenchAbi) where
  arenaBase : BitVec 64
  loAddr : BitVec 64
  mkInit : List UInt8 → (a0 a1 a2 a3 a4 a5 : BitVec 64) → A.T.mach.MData
  memBytes : List UInt8 → List UInt8
  setMem : A.T.mach.MData → Mem 64 → A.T.mach.MData

/-- Proof obligations (`Prop`) for `LowInitStateOps`, shared by `NativeMachine.conforming_init`
and `ByteSemRoCommon.conformingCallRo_of_dom_core`. -/
public structure LowInitStateOk {A : BenchAbi} (addrEq : A.T.mach.Addr = Int64)
    (L : LowInitStateOps A) : Prop where
  mem_eq : ∀ payload a0 a1 a2 a3 a4 a5,
    A.T.mach.mem (L.mkInit payload a0 a1 a2 a3 a4 a5) = (L.memBytes payload).At L.loAddr
  mem_below_2pow63 : ∀ {payload : List UInt8}, payload.length ≤ maxNativeArenaBytes →
    L.loAddr.toNat + (L.memBytes payload).length < 2 ^ 63
  stack_pre : ∀ payload a0 a1 a2 a3 a4 a5,
    A.stackPre (L.mkInit payload a0 a1 a2 a3 a4 a5) (addrEq.symm ▸ (0x1234 : Int64))
  args_eq : ∀ payload a0 a1 a2 a3 a4 a5,
    let s := L.mkInit payload a0 a1 a2 a3 a4 a5
    A.argAt 0 s = a0 ∧ A.argAt 1 s = a1 ∧ A.argAt 2 s = a2 ∧
    A.argAt 3 s = a3 ∧ A.argAt 4 s = a4 ∧ A.argAt 5 s = a5
  mem_split : ∀ {payload : List UInt8}, payload.length ≤ maxNativeArenaBytes →
    ∀ a0 a1 a2 a3 a4 a5,
      let s := L.mkInit payload a0 a1 a2 a3 a4 a5
      A.T.mach.mem s =⋆ Eq (payload.At L.arenaBase) ⋆
        A.entryFrame s (addrEq.symm ▸ (0x1234 : Int64)) maxNativeStack ⋆
        Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At L.loAddr)
  mem_setMem : ∀ s m, A.T.mach.mem (L.setMem s m) = m
  argAt_setMem : ∀ i s m, A.argAt i (L.setMem s m) = A.argAt i s
  stackPre_setMem : ∀ s m ra, A.stackPre (L.setMem s m) ra = A.stackPre s ra
  entryFrame_setMem : ∀ s m ra b, A.entryFrame (L.setMem s m) ra b = A.entryFrame s ra b

/-- Generic `NativeMachine.conforming_init` proof at `baseAddr = 0x400000`, `ra = 0x1234` from any
`LowInitStateOk`. -/
public theorem conformingInit_of_lowInitState {A : BenchAbi} {addrEq : A.T.mach.Addr = Int64}
    {L : LowInitStateOps A} (hL : LowInitStateOk addrEq L)
    (img : CodeImage) (hsz63 : img.text.size < 2 ^ 63)
    (payload : List UInt8) (hpayLen : payload.length ≤ maxNativeArenaBytes)
    (a0 a1 a2 a3 a4 a5 : BitVec 64) :
    ∃ (baseAddr : Int64) (s : A.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      RaOutsideImage baseAddr img.text.size ra ∧
      A.stackPre s (addrEq.symm ▸ ra) ∧
      (A.argAt 0 s = a0 ∧ A.argAt 1 s = a1 ∧ A.argAt 2 s = a2 ∧
       A.argAt 3 s = a3 ∧ A.argAt 4 s = a4 ∧ A.argAt 5 s = a5) ∧
      (A.T.mach.mem s =⋆ Eq (payload.At L.arenaBase) ⋆
        A.entryFrame s (addrEq.symm ▸ ra) maxNativeStack ⋆ R) := by
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 := by
    change 0x400000 + img.text.size < 2 ^ 64; omega
  exact ⟨0x400000, L.mkInit payload a0 a1 a2 a3 a4 a5, 0x1234,
    Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At L.loAddr),
    hfit0, Or.inl (by decide), hL.stack_pre payload a0 a1 a2 a3 a4 a5,
    hL.args_eq payload a0 a1 a2 a3 a4 a5, hL.mem_split hpayLen a0 a1 a2 a3 a4 a5⟩

end LeanQbe.T.AsmV2
