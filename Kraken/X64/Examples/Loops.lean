module

import Kraken.Tactics
public import Kraken.X64.OmniSemantics
import Kraken.X64.Parser

open Kraken (WellFormedLayout)
open Kraken.X64.Parser

public section

namespace Examples.X64.Loops

def repeatedSquaring : Program := ⸨prog|
init:
  mov $2, %rdx
start:
  sub $0, %rbx
  jz _end
  mulx %rdx, %rdx, %rax
  sub $1, %rbx
  jmp start
_end:
  nop⸩

theorem repeatedSquaring_correct [layout : WellFormedLayout repeatedSquaring] (s : MachineData)
    (h_bounds : 2 ^ 2 ^ s.regs.rbx.toNat < 2 ^ 64) :
    Eventually (step1 repeatedSquaring.toExecutable)
      (fun s' =>
        s'.pc = repeatedSquaring.toExecutable.addrOf repeatedSquaring.length ∧
        s'.data.regs.rdx.toNat = 2 ^ 2 ^ s.regs.rbx.toNat ∧
        (0 < s.regs.rbx.toNat → s'.data.regs.rax = 0))
      ⟨s, layout.start⟩ := by
  change Eventually (step1 repeatedSquaring.toExecutable) _
    ⟨s, repeatedSquaring.toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  sym => kstep 1; tactic =>
  refine tailrec_loop
    (onLoop := fun i st =>
      st.pc = repeatedSquaring.toExecutable.addrOf 2 ∧
      st.data.regs.rbx.toNat = i ∧
      i ≤ s.regs.rbx.toNat ∧
      st.data.regs.rdx.toNat = 2 ^ 2 ^ (s.regs.rbx.toNat - i) ∧
      (i < s.regs.rbx.toNat → st.data.regs.rax = 0))
    (onExit := fun _ st =>
      st.pc = repeatedSquaring.toExecutable.addrOf repeatedSquaring.length ∧
      st.data.regs.rdx.toNat = 2 ^ 2 ^ s.regs.rbx.toNat ∧
      (0 < s.regs.rbx.toNat → st.data.regs.rax = 0))
    (· < ·) Nat.lt_wfRel.wf s.regs.rbx.toNat ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, rfl, Nat.le_refl _, by rw [Nat.sub_self]; rfl, fun h => absurd h (Nat.lt_irrefl _)⟩
  · rintro k ⟨d, pc⟩ ⟨hpc, h_rbx_k, h_k_le, h_rdx, h_rax⟩
    dsimp only at hpc h_rbx_k h_rdx h_rax
    subst hpc
    by_cases hk : k = 0
    · subst hk
      sym => kstep 2; tactic =>
      rename_i v _
      simp only [show (v == BitVec.zero 64) = true by grind, ↓reduceIte]
      sym => kstep; tactic =>
      exact .done _ (.break ⟨rfl, by simpa using h_rdx, h_rax⟩)
    · sym => kstep 2; tactic =>
      rename_i v _
      simp only [show (v == BitVec.zero 64) = false by grind, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 3; tactic =>
      have h_pow_eq :
          d.regs.rdx.toNat * d.regs.rdx.toNat = 2 ^ 2 ^ (s.regs.rbx.toNat - (k - 1)) := by
        rw [h_rdx, show s.regs.rbx.toNat - (k - 1) = (s.regs.rbx.toNat - k) + 1 by omega,
          ← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_succ]
      have h_prod_lt : d.regs.rdx.toNat * d.regs.rdx.toNat < 2 ^ 64 := by
        rw [h_pow_eq]
        exact Nat.lt_of_le_of_lt
          (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
          h_bounds
      refine .done _ (.loop (k - 1) ⟨rfl, ?_, by omega, ?_, ?_⟩ (by omega) (fun _ h => h))
      · grind
      · rw [← h_pow_eq]
        simp (config := { zetaDelta := true }) [BitVec.unsigned, ← Int.natCast_mul,
          UInt64.toNat_ofNat_of_lt h_prod_lt]
      · intro _
        apply UInt64.eq_of_toBitVec_eq
        simp (config := { zetaDelta := true }) [BitVec.unsigned, ← Int.natCast_mul,
          show (↑(d.regs.rdx.toNat * d.regs.rdx.toNat) : Int) >>> 64 = 0 by
            rw [Int.shiftRight_eq_div_pow]; omega]

end Examples.X64.Loops
