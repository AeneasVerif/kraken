module

import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Parser

open Kraken (WellFormedLayout)
open Kraken.X64.Parser

namespace Examples.X64.SipRound

structure State where
  v0 : BitVec 64
  v1 : BitVec 64
  v2 : BitVec 64
  v3 : BitVec 64

def stateOf (s : MachineData) : State :=
  ⟨s.regs.rax.toBitVec, s.regs.rbx.toBitVec, s.regs.rcx.toBitVec, s.regs.rdx.toBitVec⟩

def sipRoundSpec (st : State) : State :=
  let v0 := st.v0 + st.v1
  let v1 := st.v1.rotateLeft 13 ^^^ v0
  let v0 := v0.rotateLeft 32
  let v2 := st.v2 + st.v3
  let v3 := st.v3.rotateLeft 16 ^^^ v2
  let v0 := v0 + v3
  let v3 := v3.rotateLeft 21 ^^^ v0
  let v2 := v2 + v1
  let v1 := v1.rotateLeft 17 ^^^ v2
  let v2 := v2.rotateLeft 32
  ⟨v0, v1, v2, v3⟩

def sipBlockSpec (m : BitVec 64) (st : State) : State :=
  let st := sipRoundSpec (sipRoundSpec { st with v3 := st.v3 ^^^ m })
  { st with v0 := st.v0 ^^^ m }

def sipFinalizeSpec (st : State) : BitVec 64 :=
  let st := Nat.repeat sipRoundSpec 4 { st with v2 := st.v2 ^^^ 0xff#64 }
  st.v0 ^^^ st.v1 ^^^ st.v2 ^^^ st.v3

def sipRound : Program := ⸨prog|
  addq %rbx, %rax
  rolq $13, %rbx
  xorq %rax, %rbx
  rolq $32, %rax
  addq %rdx, %rcx
  rolq $16, %rdx
  xorq %rcx, %rdx
  addq %rdx, %rax
  rolq $21, %rdx
  xorq %rax, %rdx
  addq %rbx, %rcx
  rolq $17, %rbx
  xorq %rcx, %rbx
  rolq $32, %rcx⸩

abbrev sipRound2 : Program := sipRound ++ sipRound
abbrev sipRound4 : Program := sipRound2 ++ sipRound2

def sipXorIn : Program := ⸨prog| xorq %rsi, %rdx⸩
def sipXorOut : Program := ⸨prog| xorq %rsi, %rax⸩
abbrev sipBlock : Program := (sipXorIn ++ sipRound2) ++ sipXorOut

def sipFinXor : Program := ⸨prog| xorq $0xff, %rcx⸩
def sipFold : Program := ⸨prog|
  xorq %rbx, %rax
  xorq %rcx, %rax
  xorq %rdx, %rax⸩
abbrev sipFinalize : Program := (sipFinXor ++ sipRound4) ++ sipFold

abbrev sipBlockFinalize : Program := sipBlock ++ sipFinalize

theorem sipRound_correct [WellFormedLayout sipRound] {L : Kraken.Labels} :
    FragmentSpec sipRound (fun _ => True) (fun s s' =>
      stateOf s' = sipRoundSpec (stateOf s) ∧ s'.regs.rsi = s.regs.rsi) L := by
  -- TODO: teach `kstep` to step immediate `rolq` without manual zeta-unfolding.
  intro s _
  kprologue sipRound with s
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Kraken.Effects.All, beq_iff_eq, Nat.reduceEqDiff,
    ↓reduceIte]
  intro _
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Kraken.Effects.All, beq_iff_eq, Nat.reduceEqDiff,
    ↓reduceIte]
  intro _
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Kraken.Effects.All, beq_iff_eq, Nat.reduceEqDiff,
    ↓reduceIte]
  intro _
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Kraken.Effects.All, beq_iff_eq, Nat.reduceEqDiff,
    ↓reduceIte]
  intro _
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Kraken.Effects.All, beq_iff_eq, Nat.reduceEqDiff,
    ↓reduceIte]
  intro _
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Kraken.Effects.All, beq_iff_eq, Nat.reduceEqDiff,
    ↓reduceIte]
  intro _
  refine .done _ ⟨rfl, ?_, rfl⟩
  simp (config := { zetaDelta := true }) only [stateOf, sipRoundSpec, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  grind

theorem sipRound2_correct [WellFormedLayout sipRound2] {L : Kraken.Labels} :
    FragmentSpec sipRound2 (fun _ => True) (fun s s' =>
      stateOf s' = sipRoundSpec (sipRoundSpec (stateOf s)) ∧ s'.regs.rsi = s.regs.rsi) L :=
  FragmentSpec.append sipRound_correct sipRound_correct

theorem sipRound4_correct [WellFormedLayout sipRound4] {L : Kraken.Labels} :
    FragmentSpec sipRound4 (fun _ => True) (fun s s' =>
      stateOf s' = Nat.repeat sipRoundSpec 4 (stateOf s)) L :=
  FragmentSpec.append sipRound2_correct sipRound2_correct (hpost := by grind [Nat.repeat])

private theorem sipXorIn_correct [WellFormedLayout sipXorIn] {L : Kraken.Labels} (m : BitVec 64) :
    FragmentSpec sipXorIn (fun s => s.regs.rsi.toBitVec = m) (fun s s' =>
      stateOf s' = { stateOf s with v3 := (stateOf s).v3 ^^^ m } ∧ s'.regs.rsi = s.regs.rsi) L := by
  intro s hm
  kprologue sipXorIn with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, rfl⟩
  simp (config := { zetaDelta := true }) only [stateOf, ← hm]
  grind

private theorem sipXorOut_correct [WellFormedLayout sipXorOut] {L : Kraken.Labels} (m : BitVec 64) :
    FragmentSpec sipXorOut (fun s => s.regs.rsi.toBitVec = m) (fun s s' =>
      stateOf s' = { stateOf s with v0 := (stateOf s).v0 ^^^ m } ∧ s'.regs.rsi = s.regs.rsi) L := by
  intro s hm
  kprologue sipXorOut with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, rfl⟩
  simp (config := { zetaDelta := true }) only [stateOf, ← hm]
  grind

theorem sipBlock_correct [WellFormedLayout sipBlock] {L : Kraken.Labels} (m : BitVec 64) :
    FragmentSpec sipBlock (fun s => s.regs.rsi.toBitVec = m) (fun s s' =>
      stateOf s' = sipBlockSpec m (stateOf s)) L :=
  FragmentSpec.append
    (fun [WellFormedLayout (sipXorIn ++ sipRound2)] =>
      FragmentSpec.append (sipXorIn_correct m) sipRound2_correct
        (Post := fun s s' =>
          stateOf s' = sipRoundSpec (sipRoundSpec { stateOf s with v3 := (stateOf s).v3 ^^^ m }) ∧
          s'.regs.rsi = s.regs.rsi))
    (sipXorOut_correct m)
    (hpost := by grind [sipBlockSpec])

private theorem sipFinXor_correct [WellFormedLayout sipFinXor] {L : Kraken.Labels} :
    FragmentSpec sipFinXor (fun _ => True) (fun s s' =>
      stateOf s' = { stateOf s with v2 := (stateOf s).v2 ^^^ 0xff#64 }) L := by
  intro s _
  kprologue sipFinXor with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [stateOf]
  grind

private theorem sipFold_correct [WellFormedLayout sipFold] {L : Kraken.Labels} :
    FragmentSpec sipFold (fun _ => True) (fun s s' =>
      s'.regs.rax.toBitVec =
        (stateOf s).v0 ^^^ (stateOf s).v1 ^^^ (stateOf s).v2 ^^^ (stateOf s).v3) L := by
  intro s _
  kprologue sipFold with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [stateOf]
  grind

theorem sipFinalize_correct [WellFormedLayout sipFinalize] {L : Kraken.Labels} :
    FragmentSpec sipFinalize (fun _ => True) (fun s s' =>
      s'.regs.rax.toBitVec = sipFinalizeSpec (stateOf s)) L :=
  FragmentSpec.append
    (fun [WellFormedLayout (sipFinXor ++ sipRound4)] =>
      FragmentSpec.append sipFinXor_correct sipRound4_correct
        (Post := fun s s' =>
          stateOf s' = Nat.repeat sipRoundSpec 4 { stateOf s with v2 := (stateOf s).v2 ^^^ 0xff#64 }))
    sipFold_correct
    (hpost := by grind [sipFinalizeSpec])

theorem sipBlockFinalize_correct [WellFormedLayout sipBlockFinalize] {L : Kraken.Labels} (m : BitVec 64) :
    FragmentSpec sipBlockFinalize (fun s => s.regs.rsi.toBitVec = m) (fun s s' =>
      s'.regs.rax.toBitVec = sipFinalizeSpec (sipBlockSpec m (stateOf s))) L :=
  FragmentSpec.append (sipBlock_correct m) sipFinalize_correct

end Examples.X64.SipRound
