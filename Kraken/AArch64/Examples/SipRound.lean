module

import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.Tactics
import Std.Tactic.BVDecide

open Kraken (WellFormedLayout)
open Kraken.AArch64.Parser

namespace Examples.AArch64.SipRound

structure State where
  v0 : BitVec 64
  v1 : BitVec 64
  v2 : BitVec 64
  v3 : BitVec 64

def stateOf (s : MachineData) : State :=
  ⟨s.regs.X0.toBitVec, s.regs.X1.toBitVec, s.regs.X2.toBitVec, s.regs.X3.toBitVec⟩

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
  add x0, x0, x1
  eor x1, x0, x1, ror #51
  ror x0, x0, #32
  add x2, x2, x3
  eor x3, x2, x3, ror #48
  add x0, x0, x3
  eor x3, x0, x3, ror #43
  add x2, x2, x1
  eor x1, x2, x1, ror #47
  ror x2, x2, #32⸩

abbrev sipRound2 : Program := sipRound ++ sipRound
abbrev sipRound4 : Program := sipRound2 ++ sipRound2

def sipXorIn : Program := ⸨prog| eor x3, x3, x4⸩
def sipXorOut : Program := ⸨prog| eor x0, x0, x4⸩
abbrev sipBlock : Program := (sipXorIn ++ sipRound2) ++ sipXorOut

def sipFinXor : Program := ⸨prog| eor x2, x2, #0xff⸩
def sipFold : Program := ⸨prog|
  eor x0, x0, x1
  eor x0, x0, x2
  eor x0, x0, x3⸩
abbrev sipFinalize : Program := (sipFinXor ++ sipRound4) ++ sipFold

abbrev sipBlockFinalize : Program := sipBlock ++ sipFinalize

theorem sipRound_correct [WellFormedLayout sipRound] {L : Kraken.Labels} :
    FragmentSpec sipRound (fun _ => True) (fun s s' =>
      stateOf s' = sipRoundSpec (stateOf s) ∧ s'.regs.X4 = s.regs.X4) L := by
  intro s _
  kprologue sipRound with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, rfl⟩
  simp (config := { zetaDelta := true }) only [stateOf, sipRoundSpec, State.mk.injEq,
    BitVec.extractLsb'_eq_self, show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero,
    show (Int64.toInt 51).toNat = 51 from rfl, show (Int64.toInt 48).toNat = 48 from rfl,
    show (Int64.toInt 43).toNat = 43 from rfl, show (Int64.toInt 47).toNat = 47 from rfl]
  bv_decide

theorem sipRound2_correct [WellFormedLayout sipRound2] {L : Kraken.Labels} :
    FragmentSpec sipRound2 (fun _ => True) (fun s s' =>
      stateOf s' = sipRoundSpec (sipRoundSpec (stateOf s)) ∧ s'.regs.X4 = s.regs.X4) L :=
  FragmentSpec.append sipRound_correct sipRound_correct

theorem sipRound4_correct [WellFormedLayout sipRound4] {L : Kraken.Labels} :
    FragmentSpec sipRound4 (fun _ => True) (fun s s' =>
      stateOf s' = Nat.repeat sipRoundSpec 4 (stateOf s)) L :=
  FragmentSpec.append sipRound2_correct sipRound2_correct (hpost := by grind [Nat.repeat])

private theorem sipXorIn_correct [WellFormedLayout sipXorIn] {L : Kraken.Labels} (m : BitVec 64) :
    FragmentSpec sipXorIn (fun s => s.regs.X4.toBitVec = m) (fun s s' =>
      stateOf s' = { stateOf s with v3 := (stateOf s).v3 ^^^ m } ∧ s'.regs.X4 = s.regs.X4) L := by
  intro s hm
  kprologue sipXorIn with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, rfl⟩
  simp (config := { zetaDelta := true }) only [stateOf, ← hm, BitVec.extractLsb'_eq_self,
    show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero]

private theorem sipXorOut_correct [WellFormedLayout sipXorOut] {L : Kraken.Labels} (m : BitVec 64) :
    FragmentSpec sipXorOut (fun s => s.regs.X4.toBitVec = m) (fun s s' =>
      stateOf s' = { stateOf s with v0 := (stateOf s).v0 ^^^ m } ∧ s'.regs.X4 = s.regs.X4) L := by
  intro s hm
  kprologue sipXorOut with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, rfl⟩
  simp (config := { zetaDelta := true }) only [stateOf, ← hm, BitVec.extractLsb'_eq_self,
    show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero]

theorem sipBlock_correct [WellFormedLayout sipBlock] {L : Kraken.Labels} (m : BitVec 64) :
    FragmentSpec sipBlock (fun s => s.regs.X4.toBitVec = m) (fun s s' =>
      stateOf s' = sipBlockSpec m (stateOf s)) L :=
  FragmentSpec.append
    (fun [WellFormedLayout (sipXorIn ++ sipRound2)] =>
      FragmentSpec.append (sipXorIn_correct m) sipRound2_correct
        (Post := fun s s' =>
          stateOf s' = sipRoundSpec (sipRoundSpec { stateOf s with v3 := (stateOf s).v3 ^^^ m }) ∧
          s'.regs.X4 = s.regs.X4))
    (sipXorOut_correct m)
    (hpost := by grind [sipBlockSpec])

private theorem sipFinXor_correct [WellFormedLayout sipFinXor] {L : Kraken.Labels} :
    FragmentSpec sipFinXor (fun _ => True) (fun s s' =>
      stateOf s' = { stateOf s with v2 := (stateOf s).v2 ^^^ 0xff#64 }) L := by
  intro s _
  kprologue sipFinXor with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [stateOf, BitVec.extractLsb'_eq_self]
  grind

private theorem sipFold_correct [WellFormedLayout sipFold] {L : Kraken.Labels} :
    FragmentSpec sipFold (fun _ => True) (fun s s' =>
      s'.regs.X0.toBitVec =
        (stateOf s).v0 ^^^ (stateOf s).v1 ^^^ (stateOf s).v2 ^^^ (stateOf s).v3) L := by
  intro s _
  kprologue sipFold with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [stateOf, BitVec.extractLsb'_eq_self,
    show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero]

theorem sipFinalize_correct [WellFormedLayout sipFinalize] {L : Kraken.Labels} :
    FragmentSpec sipFinalize (fun _ => True) (fun s s' =>
      s'.regs.X0.toBitVec = sipFinalizeSpec (stateOf s)) L :=
  FragmentSpec.append
    (fun [WellFormedLayout (sipFinXor ++ sipRound4)] =>
      FragmentSpec.append sipFinXor_correct sipRound4_correct
        (Post := fun s s' =>
          stateOf s' = Nat.repeat sipRoundSpec 4 { stateOf s with v2 := (stateOf s).v2 ^^^ 0xff#64 }))
    sipFold_correct
    (hpost := by grind [sipFinalizeSpec])

theorem sipBlockFinalize_correct [WellFormedLayout sipBlockFinalize] {L : Kraken.Labels} (m : BitVec 64) :
    FragmentSpec sipBlockFinalize (fun s => s.regs.X4.toBitVec = m) (fun s s' =>
      s'.regs.X0.toBitVec = sipFinalizeSpec (sipBlockSpec m (stateOf s))) L :=
  FragmentSpec.append (sipBlock_correct m) sipFinalize_correct

end Examples.AArch64.SipRound
