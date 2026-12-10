module

import Kraken.AArch64.WP

/-! Tests for `Kraken.AArch64.WP`: `Host`, `Program.wp` combinators, and `Host.step1_iff_interp`. -/

namespace WPTests

private def movX1X0 : Directive :=
  .instr {
    operation_size := .W64
    operation := .ADD_e (.low (.reg .X1) .W64) (.low (.reg .X0) .W64)
      (.imm { imm := .int64 0, shift := .S0 })
  }

private def prog : Program := [.label "L", movX1X0, .label "done"]

@[instance_reducible] private def wfl : Kraken.WellFormedLayout prog where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

private abbrev host : Host where
  prog := prog
  layout := wfl.toLayout
  addr_determines_offset _ _ h := @Kraken.Program.sizeBefore_eq_of_addrOf_eq _ _ prog wfl _ _ h

attribute [local instance] host

private theorem wp_mov (s : MachineData) :
    Program.wp ([] ++ [movX1X0])
      (fun s' => s' = { s with regs := s.regs.setXReg .X1 (s.regs.getXReg .X0).toBitVec })
      (fun _ _ => False) s := by
  refine Program.wp_append (Program.wp_nil (Program.wp_singleton fun _ _ => ?_))
  simp only [movX1X0, Directive.interp, Instr.interp, Operation.interp, ExtOrImmReg.interp,
    ConstExpr.interp!, MachineData.setRegOrSp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64,
    Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, Int64.toInt_zero, Effects.All,
    BitVec.take, BitVec.extractLsb'_eq_self, Reg64s.getXReg]
  rw [show BitVec.ofInt RegWidth.W64.bits 0 = 0#64 from rfl, BitVec.add_zero]
  exact Or.inl ⟨trivial, rfl⟩

private theorem step_mov_at_start (s : MachineData) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf 2 ∧
        st.data = { s with regs := s.regs.setXReg .X1 (s.regs.getXReg .X0).toBitVec })
      ⟨s, Host.addrOf 0⟩ := by
  refine Host.eventually_label (i := 0) (l := "L") rfl ?_
  exact Program.step1_of_wp_at (k := 1) (List.isInfixAt_iff_getElem?.mpr fun j hj => by
      obtain rfl : j = 0 := by simpa using hj
      rfl)
    (wp_mov s) (fun _ h => ⟨rfl, h⟩) (fun _ _ h => False.elim h)

end WPTests

namespace WPTests.Loop

private def bSelf : Directive :=
  .instr { operation_size := .W64, operation := .B (.label "L") }

private def prog : Program := [.label "L", bSelf, .label "done"]

@[instance_reducible] private def wfl : Kraken.WellFormedLayout prog where
  start := 0x2000
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

private abbrev host : Host where
  prog := prog
  layout := wfl.toLayout
  addr_determines_offset _ _ h := @Kraken.Program.sizeBefore_eq_of_addrOf_eq _ _ prog wfl _ _ h

attribute [local instance] host

private theorem b_never_reaches_done :
    Host.prog[1]? = some bSelf ∧ Host.prog[2]? = some (.label "done") ∧
    ∃ s : MachineData, ¬ Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf 2)
      ⟨s, Host.addrOf 1⟩ := by
  refine ⟨rfl, rfl, {}, ?_⟩
  have h01 : Host.addrOf 0 = Host.addrOf 1 := by decide
  have h12 : Host.addrOf 1 ≠ Host.addrOf 2 := by decide
  have hlab : Labels.label! "L" = Host.addrOf 0 :=
    Host.label!_eq_addrOf (k := 0) rfl (fun j hj => absurd hj (Nat.not_lt_zero j))
  have key : ∀ st, Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf 2) st →
      st.pc = Host.addrOf 1 → False := by
    intro st h
    induction h with
    | done st hp => exact fun hpc => h12 (hpc ▸ hp)
    | step st mid_p ht _ ih =>
      intro hpc
      obtain ⟨data, pc⟩ := st
      dsimp only at hpc
      subst hpc
      have hstep := (Host.step1_iff_interp (k := 1) (d := bSelf) rfl (by decide)).mp ht
      simp only [bSelf, Directive.interp, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
        ConstExpr.interp!, Effects.All] at hstep
      rw [hlab] at hstep
      exact ih _ hstep h01
  exact fun h => key _ h rfl

end WPTests.Loop
