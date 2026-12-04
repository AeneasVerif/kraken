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

theorem sipRound_correct [WellFormedLayout sipRound] :
    FragmentSpec sipRound (fun _ => True) fun s s' =>
      stateOf s' = sipRoundSpec (stateOf s) := by
  -- TODO: teach `kstep` to step immediate `rolq` without manual zeta-unfolding.
  intro s _
  kprologue sipRound with s
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Effects.All, beq_iff_eq, Nat.reduceEqDiff,
    ↓reduceIte]; intro _
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Effects.All, beq_iff_eq, Nat.reduceEqDiff,
    ↓reduceIte]; intro _
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Effects.All, beq_iff_eq, Nat.reduceEqDiff,
    ↓reduceIte]; intro _
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Effects.All, beq_iff_eq, Nat.reduceEqDiff,
    ↓reduceIte]; intro _
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Effects.All, beq_iff_eq, Nat.reduceEqDiff,
    ↓reduceIte]; intro _
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [Effects.All, beq_iff_eq, Nat.reduceEqDiff,
    ↓reduceIte]; intro _
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [stateOf, sipRoundSpec, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  grind

theorem sipRound2_correct [WellFormedLayout sipRound2] :
    FragmentSpec sipRound2 (fun _ => True) fun s s' =>
      stateOf s' = sipRoundSpec (sipRoundSpec (stateOf s)) :=
  FragmentSpec.append sipRound_correct sipRound_correct

theorem sipRound4_correct [WellFormedLayout sipRound4] :
    FragmentSpec sipRound4 (fun _ => True) fun s s' =>
      stateOf s' = Nat.repeat sipRoundSpec 4 (stateOf s) :=
  FragmentSpec.append sipRound2_correct sipRound2_correct (hpost := by grind [Nat.repeat])

end Examples.X64.SipRound
