module

public import KrakenSDM.Generated.Code
public import KrakenSDM.Lemmas
public import KrakenSDM.Proofs.Bridge
public import KrakenSDM.Proofs.Operands
public import KrakenSDM.Proofs.Memory
public import KrakenSDM.Proofs.Address
public import KrakenSDM.Proofs.Glue
public import KrakenSDM.Proofs.Alu

open Kraken.X64

/-!
# Two-operand ALU operations with register operands

Soundness and completeness of Kraken's two-operand ALU operations (`Alu`: `add`, `adc`, `sub`, `sbb`, `and`, `or`, `xor`) between
registers.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The state after Intel's `A` of `v` into the low `w` bits of register `d`, ending at `nip`, with
`a` as AF if `A` leaves it undefined. -/
def aluPost (A : Alu) (w : Width) (d : Reg64) (v : BitVec w.bits) (σ : St) (nip : BitVec 64) (a : Bool) : St :=
  let x := (σ.gpr d.fin).setWidth w.bits
  let c := σ.rflags.getLsbD 0
  { σ with
    gpr := update σ.gpr d.fin (wr w (σ.gpr d.fin) (A.res c x v))
    rflags := aluFlags σ.rflags (A.res c x v) (A.cf c x v) (A.af c x v a) (A.of c x v)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- Kraken's state after `A` of `y` into the low `w` bits of register `d`, with `a` as AF if `A`
leaves it undefined. -/
def aluK (A : Alu) (w : Width) (d : Reg64) (y : BitVec w.bits) (s : MachineData) (pc : Int64) (a : Bool) :
    MachineState :=
  let x := s.regs.get (Reg.low d w)
  let c := s.status.cf
  ⟨{ s with
      regs := s.regs.set (Reg.low d w) (A.res c x y)
      status := StatusFlags.from_result (A.res c x y) ⟨A.cf c x y, A.af c x y a, A.of c x y⟩ }, pc⟩

theorem alu_rel (A : Alu) (w : Width) (hw : Wide w) (d : Reg64) (v : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (a : Bool) :
    Inv (aluPost A w d v σ pc.toBitVec a) ∧ Rel (aluK A w d v s pc a) (aluPost A w d v σ pc.toBitVec a) := by
  have hc : _ = s.status.cf := hrel.cf
  constructor
  · exact hinv.congr rfl (by simp only [aluPost, aluFlags]; rw [setStatus_ac])
  · obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
    refine { hrel with gpr := ?_, flags := ?_, df := ?_, pc := rfl }
    · intro r
      simp only [aluK, aluPost, update_fin, Reg64s.set_low _ _ w hw, Reg64s.get_low, Reg64s.get64_set64, hg, hc]
    · simp only [aluK, aluPost, Reg64s.get_low, ← hg, hc]
      exact flagsOf_aluFlags _ _ _ _ _
    · simp only [aluPost, aluFlags]; rw [setStatus_df]; exact hdf

-- Register source: `op r, r` at 16, 32 or 64 bits

/-- The register fields of an ALU operation with opcode `op`, ModRM register `rm` and reg-field
register `rg`. -/
def rrFields (w : Width) (op : UInt8) (rg rm : Reg64) : Fields :=
  { osz := w == .W16, rexW := w == .W64, rexR := rg.num / 8, rexB := rm.num / 8, opcode := [op],
    modrm := some (3, rg.num % 8, rm.num % 8) }

/-- The spec's `op r/m, r` (`base+1 /r`), register form, at width `w`. -/
theorem ALU_01_run_w (A : Alu) (w : Width) (hw : Wide w) (d s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hf : e.fields = rrFields w (UInt8.ofNat (A.base + 1)) s d) (ho : e.operandSize = w.bits) :
    (step (A.op.rrv_01.run (e.decode pc σ.ds))).run σ =
      pick A.afU fun a => .ok ((), aluPost A w d ((σ.gpr s.fin).setWidth w.bits) σ (pc + BitVec.ofNat 64 e.ipOffset) a) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  rw [A.f_rrv_01]
  simp only [step, aluRR_01, Enc.decode, Enc.context, hf, rrFields, ho, Option.getD_some, idx_bits]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  simp only [Read_GPR_run, hlma, hcs, run_bind, Outcome.bind, cond_LockPrefix_run,
    run_Next_IP_write, slice_low, A.run _ (Wide.le w hw), run_Branch_Taken, Bool.false_eq_true, ite_false, pick_bind]
  simp only [Write_GPR_run_w, hlma, hcs, hw]
  simp only [Outcome.bind, run_Next_IP, run_RIP_write, Bool.false_eq_true, ite_false, run_bind]
  rfl

theorem interp_alu_rr [Labels] (A : Alu) (w : Width) (d s : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (A.kop (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) st p).All post ↔
    Pick.all A.afU (fun a => post (aluK A w d (st.regs.get (Reg.low s w)) st p.upper a)) := by
  simp only [Kraken.run, Instr.interp, Alu.interp, readPair_reg_reg, kpick_all, MachineData.set,
    MachineData.setReg, Kraken.Effects.All]
  rfl

/-- The spec's `op r, r/m` (`base+3 /r`), register form, at width `w`. -/
theorem ALU_03_run_w (A : Alu) (w : Width) (hw : Wide w) (d s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hf : e.fields = rrFields w (UInt8.ofNat (A.base + 3)) d s) (ho : e.operandSize = w.bits) :
    (step (A.op.rrv_03.run (e.decode pc σ.ds))).run σ =
      pick A.afU fun a => .ok ((), aluPost A w d ((σ.gpr s.fin).setWidth w.bits) σ (pc + BitVec.ofNat 64 e.ipOffset) a) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  rw [A.f_rrv_03]
  simp only [step, aluRR_03, Enc.decode, Enc.context, hf, rrFields, ho, Option.getD_some, idx_bits]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  simp only [Read_GPR_run, hlma, hcs, run_bind, Outcome.bind, cond_LockPrefix_run,
    run_Next_IP_write, slice_low, A.run _ (Wide.le w hw), run_Branch_Taken, Bool.false_eq_true, ite_false, pick_bind]
  simp only [Write_GPR_run_w, hlma, hcs, hw]
  simp only [Outcome.bind, run_Next_IP, run_RIP_write, Bool.false_eq_true, ite_false, run_bind]
  rfl

/-- What `encode` gives for `op r, r` at a wide width: `base+1 /r` or `base+3 /r`, with `66` for 16
bits and `REX.W` for 64. -/
theorem encode_alu_rr (A : Alu) (w : Width) (hw : Wide w) (d s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (A.kop (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) choice val = some e) :
    e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧
    ((e.fields = rrFields w (UInt8.ofNat (A.base + 1)) s d ∧ e.form = A.op.rrv_01) ∨
     (e.fields = rrFields w (UInt8.ofNat (A.base + 3)) d s ∧ e.form = A.op.rrv_03)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [((A.encoder w) _ _ val).1] at hr
  cases w <;> try exact absurd hw id
  all_goals
    simp only [aluRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, Alu.encoding, aluEnc, escOf, Width.beq_eq, Place.ofReg, Place.ofRm, Place.apply, regNum,
        Fields.finish, Fields.rex?, List.foldlM] at hm <;>
      subst hm <;> simp (config := {decide := true}) [rrFields] <;> omega

/-- Kraken's `op r, r` at 16, 32 or 64 bits matches Intel's spec, in both encodings. -/
theorem alu_rr_matches (A : Alu) (w : Width) (hw : Wide w) (d s : Reg64) :
    MatchesSDM (.regular .W64 w (A.kop (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨ho, hlen, h01 | h03⟩ := encode_alu_rr A w hw d s choice _ e he
  all_goals
    have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
    have hr := alu_rel A w hw d (s₀.regs.get (.low s w)) s₀ σ p.upper _ hinv hrel
    simp only [Reg64s.get_low, ← hrel.gpr] at hr
    refine ⟨A.afU, _, _, ?_, fun a => ⟨(hr a).1, rfl, (hr a).2⟩,
      fun post => by rw [interp_alu_rr, Reg64s.get_low, ← hrel.gpr]⟩
  · simp only [Sdm.runAt, h01.2, ALU_01_run_w A w hw d s σ hinv _ e h01.1 ho, hu]; exact Outcome.picks_ok _ _
  · simp only [Sdm.runAt, h03.2, ALU_03_run_w A w hw d s σ hinv _ e h03.1 ho, hu]; exact Outcome.picks_ok _ _

end KrakenSDM.Spec
