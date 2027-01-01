module

public import KrakenSDM.Proofs.AddMem
public import KrakenSDM.Proofs.AddImm
import all Kraken.Mem

open Kraken.X64

/-!
# Flag-only two-operand operations

`cmp` computes `sub`'s result and flags and `test` computes `and`'s, but neither writes an operand.
`Cmpish` reuses an `Alu`'s result and flag functions and its `run` lemma, and records what differs:
Kraken's constructor, which only sets the flags, and the spec's core instruction, which is the
`Alu`'s without its result. The spec's forms differ from the `Alu` forms in shape only: no
write-back, the lock check before the memory read, and a plain `Memory_Read`. Each form is defined
here once with the core abstracted (`alu_form`, from the `CMP` forms; `TEST`'s are the same code at
`Instr_TEST`, by `rfl`), and each step lemma is proved once per form, over any core. Kraken's side,
the post-states and the relation are shared by every shape: only the flags and the instruction
pointer change.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- `x.bind` of a continuation that keeps the state and returns `()` is `x`. -/
theorem _root_.KrakenSDM.Outcome.bind_unit_snd (x : Outcome (Unit × St)) : x.bind (fun p => .ok ((), p.2)) = x := by
  induction x with
  | ok a => rfl
  | exc v => rfl
  | fail m => rfl
  | choose w k ih => simp only [Outcome.bind, ih]

/-- A two-operand operation that only sets flags: Kraken's `kop a b` and the spec's `instr` compute
`A`'s result of `a` (as the destination) and `b` (as the source), set `A`'s flags from it, and write
no operand. Kraken reads `a` first. -/
structure Cmpish where
  A : Alu
  kop : ∀ {w}, RegOrMem w → Operand w → Operation w
  instr : Int → Bits → Bits → M Unit
  instr_run : ∀ n x y σ, (instr n x y).run σ = ((A.instr n x y).run σ).bind fun r => .ok ((), r.2)
  interp : ∀ [Labels] [AddressSize] {w} (a : RegOrMem w) (b : Operand w) (p : Std.Rco Int64) (s : MachineData)
      (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects),
    Operation.interp (kop a b) p s next jmp =
      readPair true a b s p (fun x y s =>
        let c := s.status.cf
        kpick A.afU fun f =>
          next { s with status := StatusFlags.from_result (A.res c x y) ⟨A.cf c x y, A.af c x y f, A.of c x y⟩ })
  /-- `kop` is legacy-encoded (for `addr64_tac`). -/
  kop_vex : ∀ {w} (a : RegOrMem w) (b : Operand w), (kop a b).vex = false := by intros; rfl

attribute [op_legacy] Cmpish.kop_vex

/-- `cmp`: `sub` without the write-back. -/
def Cmpish.cmp : Cmpish where
  A := .sub
  kop := .cmp
  instr := Instr_CMP
  instr_run _ _ _ _ := by
    simp only [Instr_CMP, Alu.sub, Instr_SUB, run_bind, run_RFLAGS, run_pure, Outcome.bind_ok, Outcome.bind_assoc,
      Outcome.bind_unit_snd]
  interp _ _ _ _ _ _ := rfl

/-- `test`: `and` without the write-back. -/
def Cmpish.test : Cmpish where
  A := .and
  kop := .test
  instr := Instr_TEST
  instr_run _ _ _ _ := by
    simp only [Instr_TEST, Alu.and, Instr_AND, run_bind, run_RFLAGS, run_pure, Outcome.bind_ok, Outcome.bind_assoc,
      Outcome.bind_unit_snd]
  interp _ _ _ _ _ _ := rfl

/-- The spec's core instruction sets `A`'s flags and nothing else. -/
theorem Cmpish.run (C : Cmpish) (n : Nat) (hn : 8 ≤ n) (x y : BitVec n) (σ : St) :
    (C.instr n ⟨n, x⟩ ⟨n, y⟩).run σ = pick C.A.afU fun a =>
      .ok ((), { σ with
        rflags := aluFlags σ.rflags (C.A.res (σ.rflags.getLsbD 0) x y) (C.A.cf (σ.rflags.getLsbD 0) x y)
          (C.A.af (σ.rflags.getLsbD 0) x y a) (C.A.of (σ.rflags.getLsbD 0) x y) }) := by
  rw [C.instr_run, C.A.run n hn, pick_bind]
  rfl

alu_form cmpRR_39 from Form.CMP_GPRv_GPRv_39 over Instr_CMP
alu_form cmpRR_3B from Form.CMP_GPRv_GPRv_3B over Instr_CMP
alu_form cmpRR8_38 from Form.CMP_GPR8_GPR8_38 over Instr_CMP
alu_form cmpRR8_3A from Form.CMP_GPR8_GPR8_3A over Instr_CMP
alu_form cmpMR from Form.CMP_MEMv_GPRv over Instr_CMP
alu_form cmpMR8 from Form.CMP_MEMb_GPR8 over Instr_CMP
alu_form cmpRM from Form.CMP_GPRv_MEMv over Instr_CMP
alu_form cmpRM8 from Form.CMP_GPR8_MEMb over Instr_CMP
alu_form cmpRIb from Form.CMP_GPRv_IMMb over Instr_CMP
alu_form cmpRIz from Form.CMP_GPRv_IMMz over Instr_CMP
alu_form cmpRI8 from Form.CMP_GPR8_IMMb_80r7 over Instr_CMP
alu_form cmpAX from Form.CMP_OrAX_IMMz over Instr_CMP
alu_form cmpAL from Form.CMP_AL_IMMb over Instr_CMP
alu_form cmpMIb from Form.CMP_MEMv_IMMb over Instr_CMP
alu_form cmpMIz from Form.CMP_MEMv_IMMz over Instr_CMP
alu_form cmpMI8 from Form.CMP_MEMb_IMMb_80r7 over Instr_CMP
-- `TEST`'s accumulator forms also reject a `REX2` prefix, so they are not `CMP`'s code.
alu_form testAX from Form.TEST_OrAX_IMMz over Instr_TEST
alu_form testAL from Form.TEST_AL_IMMb over Instr_TEST

end KrakenSDM.Spec
