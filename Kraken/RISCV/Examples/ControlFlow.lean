module

public import Kraken.RISCV.OmniSemantics
import Kraken.RISCV.Parser
import Kraken.Tactics

open Kraken (WellFormedLayout)
open Kraken.RISCV
open Kraken.RISCV.Parser

public section

namespace Examples.RISCV.ControlFlow

def bnezNotTaken : Program := ⸨prog|
start:
  li a0, 1
  xor a0, a0, a0
  bnez a0, start
  li a1, 42⸩

theorem bnezNotTaken_correct [WellFormedLayout bnezNotTaken] :
    FragmentSpec .rv32im bnezNotTaken (fun _ => True) fun _ s' => s'.regs.X11 = 42#32 := by
  intro s _
  kprologue bnezNotTaken with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

def bneCountedLoop : Program := ⸨prog|
  li a0, 3
  li a1, 0
  li a2, 0
loop:
  addi a2, a2, 10
  addi a0, a0, -1
  bne a0, a1, loop
  li a3, 42⸩

theorem bneCountedLoop_correct [WellFormedLayout bneCountedLoop] :
    FragmentSpec .rv32im bneCountedLoop (fun _ => True) fun _ s' =>
      s'.regs.X10 = 0#32 ∧ s'.regs.X12 = 30#32 ∧ s'.regs.X13 = 42#32 := by
  intro s _
  kprologue bneCountedLoop with s
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true, ground := true }) only [↓reduceIte]
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true, ground := true }) only [↓reduceIte]
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true, ground := true }) only [↓reduceIte]
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl, rfl, rfl⟩

/-- Symbolic loop computing `a2 := a0 * a1` by repeated addition (for any 32-bit `a0`, `a1`). -/
def mulByAdd : Program := ⸨prog|
  li a2, 0
  li a3, 1
  beqz a0, done
loop:
  add a2, a2, a1
  sub a0, a0, a3
  bnez a0, loop
done:
  nop⸩

theorem mulByAdd_correct [WellFormedLayout mulByAdd] :
    FragmentSpec .rv32im mulByAdd (fun _ => True) fun s s' =>
      s'.regs.X10 = 0#32 ∧ s'.regs.X12 = s.regs.X10 * s.regs.X11 := by
  rintro ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dmem⟩ _
  change Eventually (step1 .rv32im mulByAdd.toExecutable) _ ⟨_, mulByAdd.toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym => kstep 3; tactic =>
  by_cases h0 : x10 = 0#32
  · rw [show (x10 == 0#32) = true from beq_iff_eq.mpr h0]
    simp only [↓reduceIte]
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, h0, ?_⟩
    rw [h0, BitVec.zero_mul]
    rfl
  · have hne : (x10 == 0#32) = false := by
      cases h : (x10 == 0#32) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp h) h0
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < x10.toNat := by
      rcases Nat.eq_zero_or_pos x10.toNat with hz | hp
      · exact absurd (BitVec.eq_of_toNat_eq hz) h0
      · exact hp
    refine tailrec_loop
      (onLoop := fun k st =>
        st.pc = mulByAdd.toExecutable.addrOf 4 ∧
        0 < k ∧
        st.data.regs.X10.toNat = k ∧
        st.data.regs.X11 = x11 ∧
        st.data.regs.X13 = 1#32 ∧
        st.data.regs.X12 + BitVec.ofNat 32 k * x11 = x10 * x11)
      (onExit := fun _ st =>
        st.pc = mulByAdd.toExecutable.addrOf mulByAdd.length ∧
        st.data.regs.X10 = 0#32 ∧
        st.data.regs.X12 = x10 * x11)
      (· < ·) Nat.lt_wfRel.wf x10.toNat ?_ ?_ (fun _ h => h)
    · refine ⟨rfl, hpos, rfl, rfl, rfl, ?_⟩
      change (0#32 + 0#32) + BitVec.ofNat 32 x10.toNat * x11 = x10 * x11
      rw [BitVec.add_zero, BitVec.zero_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rintro k ⟨⟨⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16,
        y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31⟩, dm⟩, pc⟩
        ⟨hpc, hk_pos, h10, h11, h13, hinv⟩
      dsimp only at hpc h10 h11 h13 hinv
      subst hpc
      subst h11
      subst h13
      have hlt : k < 2 ^ 32 := h10 ▸ y10.isLt
      have hdec : y10 - 1#32 = BitVec.ofNat 32 (k - 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, h10, BitVec.toNat_ofNat]
        omega
      have hk_bv : BitVec.ofNat 32 k = 1#32 + BitVec.ofNat 32 (k - 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hk_bv, BitVec.add_mul, BitVec.one_mul] at hinv
      sym => kstep 3; tactic =>
      by_cases hk1 : k = 1
      · subst hk1
        have hzero : y10 - 1#32 = 0#32 := by simpa using hdec
        rw [show (y10 - 1#32 != 0#32) = false by rw [hzero]; rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        sym => kstep 1; tactic =>
        refine .done _ (.break ⟨rfl, hzero, ?_⟩)
        simpa only [Nat.sub_self, BitVec.ofNat_eq_ofNat, BitVec.zero_mul, BitVec.add_zero] using hinv
      · have hnz : (y10 - 1#32 != 0#32) = true := by
          rw [hdec]
          cases h : (BitVec.ofNat 32 (k - 1) != 0#32) with
          | true => rfl
          | false =>
            have heq : BitVec.ofNat 32 (k - 1) = 0#32 := by simpa using h
            have hnat := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at hnat
            omega
        rw [hnz]
        simp only [↓reduceIte]
        refine .done _ (.loop (k - 1) ⟨rfl, by omega, ?_, rfl, rfl, ?_⟩ (by omega) (fun _ h => h))
        · dsimp only
          rw [hdec, BitVec.toNat_ofNat]
          omega
        · dsimp only
          rw [BitVec.add_assoc]
          exact hinv

/-- info: 'Examples.RISCV.ControlFlow.bnezNotTaken_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bnezNotTaken_correct

/-- info: 'Examples.RISCV.ControlFlow.bneCountedLoop_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bneCountedLoop_correct

/-- info: 'Examples.RISCV.ControlFlow.mulByAdd_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mulByAdd_correct

end Examples.RISCV.ControlFlow
