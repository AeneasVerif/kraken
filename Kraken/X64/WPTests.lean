module

import Kraken.X64.Regs
import Kraken.X64.WP

/-! Tests for `Kraken.X64.WP`: `Host`, `Program.wp` combinators, and `Host.step1_iff_interp`. -/

namespace WPTests

private def movRaxRbx : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.reg (.low .rax .W64))))

private def prog : Program := [.label "L", movRaxRbx, .label "done"]

@[instance_reducible] private def layout : Kraken.LayoutSpec Instr ConstExpr :=
  { start := 0x1000, instrSize := fun _ => 2, instrSize_pos := fun _ => by decide }

private abbrev host : Host := .ofLayout prog layout (by decide)

attribute [local instance] host

private theorem wp_mov (s : MachineData) :
    Program.wp ([] ++ [movRaxRbx])
      (fun s' => s' = s.setReg (.low .rbx .W64) (s.regs.get64 .rax))
      (fun _ _ => False) s := by
  refine Program.wp_append (Program.wp_nil (Program.wp_singleton fun _ _ => ?_))
  simp only [movRaxRbx, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    Effects.All]
  rw [← Reg64s.get_low64]
  exact Or.inl ⟨rfl, rfl⟩

private theorem step_mov_at_start (s : MachineData) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf 2 ∧
        st.data = s.setReg (.low .rbx .W64) (s.regs.get64 .rax))
      ⟨s, Host.addrOf 0⟩ := by
  refine Host.eventually_label (i := 0) (l := "L") rfl ?_
  exact Program.step1_of_wp_at (k := 1) (List.isInfixAt_singleton.mpr rfl)
    (wp_mov s) (fun _ h => ⟨rfl, h⟩) (fun _ _ h => False.elim h)

end WPTests

namespace WPTests.Loop

private def jmpSelf : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label "L") .after_current_instruction))))

private def prog : Program := [.label "L", jmpSelf, .label "done"]

@[instance_reducible] private def layout : Kraken.LayoutSpec Instr ConstExpr :=
  { start := 0x2000, instrSize := fun _ => 2, instrSize_pos := fun _ => by decide }

private abbrev host : Host := .ofLayout prog layout (by decide)

attribute [local instance] host

private theorem jmp_never_reaches_done :
    Host.prog[1]? = some jmpSelf ∧ Host.prog[2]? = some (.label "done") ∧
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
      have hstep := (Host.step1_iff_interp (k := 1) (d := jmpSelf) rfl (by decide)).mp ht
      simp only [jmpSelf, Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
        ConstExpr.interp!, Effects.All] at hstep
      rw [hlab, Int64.ofBitVec_toBitVec, Int64.add_comm, Int64.sub_add_cancel] at hstep
      exact ih _ hstep h01
  exact fun h => key _ h rfl

end WPTests.Loop
