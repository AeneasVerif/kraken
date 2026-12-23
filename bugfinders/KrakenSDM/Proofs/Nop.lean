module

public import KrakenSDM.Proofs.Jcc
public import KrakenSDM.Proofs.AddrExpr

open Kraken.X64

/-!
# `nop`

Soundness and completeness of Kraken's `nop` against the interim spec `interim/NOP.xml` (Intel has
not published NOP yet: https://github.com/intel/SDM/issues/11). Kraken's `nop` is the one-byte
`90` (sized NOPs, `.nop n` and `.nops n`, are directives since kraken#381). Both sides only move on
to the end of the instruction: the spec's `NOP_90` form sets `Next_IP` to it.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The state after a step that only moves on to `v`. -/
def nopPost (σ : St) (v : BitVec 64) : St := { resetStep σ with nextIp := v, rip := v }

/-- The spec's `NOP_90` without `REX.B` (and without `F2`/`F3`, which the encoder never emits): it
only sets `Next_IP` to the end of the instruction. -/
theorem nop90_run (e : Enc) (pc : BitVec 64) (σ : St) (hf : e.form = .NOP_90) (hB : e.fields.rexB = 0)
    (hrep : e.fields.rep = none) :
    Sdm.runAt e pc σ = .ok ((), nopPost σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hc : Logic.not (Logic.and (Logic.and (IsaEq.eq (e.decode pc σ.ds).context.rep_prefix 0)
      (IsaEq.eq (e.decode pc σ.ds).context.rex_b3 (Isa.bv 1 0)))
      (IsaEq.eq (e.decode pc σ.ds).context.rex_b4 (Isa.bv 1 0))) = false := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hB, hrep]; rfl
  simp only [Sdm.runAt, step, hf, FormName.run_NOP_90, Form.NOP_90, hc, Bool.false_eq_true, ite_false, run_bind,
    run_Branch_Taken_write, run_modify, Outcome.bind, cond_LockPrefix_run]
  rfl

/-- The spec's step for `nop`'s one encoding: it moves on to the end of the instruction. -/
theorem nop_step [Labels] (w : Width) (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular .W64 w .nop) choice (·.interp! p) = some e) (s : MachineData) (σ : St)
    (hs : Setting e s p σ) : Sdm.runAt e p.lower.toBitVec σ = .ok ((), nopPost σ p.upper.toBitVec) := by
  obtain ⟨hinv, hrel, hp⟩ := hs
  have hlen := hp.len
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, List.mem_singleton] at hr
  subst hr
  simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
    form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, Fields.pre, SegPrefix.byte,
    List.foldlM] at hm
  subst hm
  rw [nop90_run _ _ _ rfl rfl rfl, hlen]; rfl

/-- Kraken's `nop` matches Intel's spec (the interim `NOP.xml`). -/
theorem nop_matches (w : Width) : MatchesSDM (.regular .W64 w .nop) :=
  matches_of_step _ fun p choice e he s σ hs => by
    have hrun := nop_step w p choice e he s σ hs
    obtain ⟨hinv, hrel, _⟩ := hs
    have hok := jccNext_ok σ s p hinv hrel
    exact ⟨false, fun _ => nopPost σ p.upper.toBitVec, fun _ => ⟨s, p.upper⟩,
      by rw [hrun]; exact Outcome.picks_ok false fun _ => ((), nopPost σ p.upper.toBitVec),
      fun _ => ⟨hok.1, rfl, hok.2⟩, fun _ => Iff.rfl⟩

/-- `nop`'s one encoding is one byte, wherever it is. -/
theorem nop_placeable (w : Width) : Placeable (.regular .W64 w .nop) :=
  placeable_of_noMem _ [row0 .NOP_90 []] (fun _ => rfl) fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact formRow_noMem _ _ _ _ rfl

end KrakenSDM.Spec
