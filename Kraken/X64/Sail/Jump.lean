import Kraken.X64.Sail.Operand

/-!
# `jmp`, `jne` and `jns`

Kraken's `jmp` to a relative target and its `jne` and `jns` against the Sail model's `JMP`, `JNE`
and `JNS`, which take an 8-bit displacement from the end of the instruction.
-/

open SailX86.Functions (execute_JMP execute_JNE execute_JNS)

namespace Kraken.X64.Sail

variable [Labels] [AddressSize] {c : Bool} {s : MachineData} {σ : State} {p : Std.Rco Int64}

omit [Labels] [AddressSize] in
/-- The model's `JMP` moves the program counter to the address at its displacement. -/
private theorem run_execute_JMP {t : Int64} {rel8 : BitVec 8} (h : Rel c ⟨s, p.upper⟩ σ)
    (ht : t.toBitVec = p.upper.toBitVec + rel8.signExtend 64) :
    ∃ σ', run (execute_JMP rel8) σ = .ok () σ' ∧ Rel c ⟨s, t⟩ σ' :=
  ⟨_, by simp [execute_JMP, sail_run, run_readReg_rip h.rip, _root_.Sail.BitVec.signExtend, ← ht],
    h.write_rip t⟩

/--
A model computation that jumps exactly when the condition `cc` holds simulates Kraken's conditional
jump to a label at the model's displacement.
-/
private theorem jcc_refines {w : Width} {cc : CondCode} {l : Label} {t : Int64} {rel8 : BitVec 8}
    {m : SailX86.SailM Unit} (h : Rel c ⟨s, p.upper⟩ σ) (hl : label? l = some t)
    (ht : t.toBitVec = p.upper.toBitVec + rel8.signExtend 64)
    (hm : run m σ = run (if cc.interp s.status then execute_JMP rel8 else pure ()) σ) :
    Refines c (step (w := w) (.jcc cc l) p s) m σ := by
  intro post hpost
  rw [hm]
  cases hcc : cc.interp s.status <;>
    simp [step, Operation.interp, hcc, Effects.All_resolve_label, hl] at hpost
  · exact ⟨_, _, by simp [sail_run], h, hpost⟩
  · obtain ⟨σ', hrun, hrel⟩ := run_execute_JMP h ht
    exact ⟨_, _, by simpa using hrun, hrel, hpost⟩

/-- Kraken's conditional jump to a resolved label cannot fail, whatever the model does. -/
theorem jcc_safe {w : Width} {cc : CondCode} {l : Label} {t : Int64}
    {m : SailX86.SailM Unit} (hl : label? l = some t) :
    Safe (step (w := w) (.jcc cc l) p s) m σ := by
  intro _ _
  simp only [step, Operation.interp]
  split <;> simp [Effects.All, hl]

/-- The model's `JMP` simulates Kraken's `jmp` to a relative target. -/
theorem jmp_refines {w : Width} {t : ConstExpr} {d : Int64} {rel8 : BitVec 8}
    (h : Rel c ⟨s, p.upper⟩ σ) (ht : Yields (t.interp p) d)
    (hd : d.toBitVec = rel8.signExtend 64) :
    Refines c (step (w := w) (.jmp (.rel t)) p s) (execute_JMP rel8) σ := by
  intro post hpost
  obtain ⟨σ', hrun, hrel⟩ :=
    run_execute_JMP (t := .ofBitVec (p.upper + d).toBitVec) (rel8 := rel8) h (by simp [hd])
  exact ⟨σ', _, hrun, hrel, (ht _ _).mp hpost⟩

/-- Kraken's `jmp` to a relative target cannot fail, whatever the model does. -/
theorem jmp_safe {w : Width} {t : ConstExpr} {d : Int64} {m : SailX86.SailM Unit}
    (ht : Yields (t.interp p) d) : Safe (step (w := w) (.jmp (.rel t)) p s) m σ := by
  intro _ _
  exact (ht _ _).mpr trivial

/-- The model's `JNE` simulates Kraken's `jne` to a label at the model's displacement. -/
theorem jne_refines {w : Width} {l : Label} {t : Int64} {rel8 : BitVec 8}
    (h : Rel c ⟨s, p.upper⟩ σ) (hl : label? l = some t)
    (ht : t.toBitVec = p.upper.toBitVec + rel8.signExtend 64) :
    Refines c (step (w := w) (.jcc .nz l) p s) (execute_JNE rel8) σ := by
  obtain ⟨fl, hfl, hrel⟩ := h.flags
  refine jcc_refines h hl ht ?_
  simp [execute_JNE, sail_run, run_readReg_rflags hfl, CondCode.interp,
    show s.status.zf = fl[6] from hrel.2.1, SailX86.Functions._get_rflags_type_ZF,
    _root_.Sail.BitVec.extractLsb, BitVec.eq_of_getLsbD_eq_iff]

/-- The model's `JNS` simulates Kraken's `jns` to a label at the model's displacement. -/
theorem jns_refines {w : Width} {l : Label} {t : Int64} {rel8 : BitVec 8}
    (h : Rel c ⟨s, p.upper⟩ σ) (hl : label? l = some t)
    (ht : t.toBitVec = p.upper.toBitVec + rel8.signExtend 64) :
    Refines c (step (w := w) (.jcc .ns l) p s) (execute_JNS rel8) σ := by
  obtain ⟨fl, hfl, hrel⟩ := h.flags
  refine jcc_refines h hl ht ?_
  simp [execute_JNS, sail_run, run_readReg_rflags hfl, CondCode.interp,
    show s.status.sf = fl[7] from hrel.2.2.1, SailX86.Functions._get_rflags_type_SF,
    _root_.Sail.BitVec.extractLsb, BitVec.eq_of_getLsbD_eq_iff]

end Kraken.X64.Sail
