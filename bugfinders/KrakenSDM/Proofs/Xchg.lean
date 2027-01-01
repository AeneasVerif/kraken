module

public import KrakenSDM.Proofs.Add8
public import KrakenSDM.Proofs.AddImm
public import KrakenSDM.Proofs.Nop
public import KrakenSDM.Proofs.Bswap

open Kraken.X64

/-!
# `xchg`

Soundness and completeness of Kraken's `xchg r, r` at every width, for every pair of registers an
assembler accepts: `86 /r` at 8 bits (including `ah`..`bh` without REX), `87 /r` at 16, 32 and 64
bits, `90+r` when exactly one register is the accumulator, and `90` / `66 90` (the spec's `NOP_90`)
for `rax, rax` at 64 and 16 bits, which leave the register unchanged as the exchange does. At 32
bits `xchg eax, eax` is `87 C0`, which zeroes the upper half of `rax` on both sides.

Kraken writes the destination first and the source second, the spec the other way round; the two
orders leave the same registers (`xchg_comm`): the registers differ, are the same, or are the low
and high bytes of one register. A memory destination is out of scope: the exchange locks
implicitly, which the environment does not model (GAP-3).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The base register's value after Kraken writes `v` to `x`, from its old value `old`. -/
def updR {w} (x : Reg w) (old : BitVec 64) (v : BitVec w.bits) : BitVec 64 :=
  match x with
  | .low _ .W64 => v
  | .low _ .W32 => v.zeroExtend _
  | .low _ .W16 => old.replaceLow v
  | .low _ .W8 => old.replaceLow v
  | .ah | .bh | .ch | .dh => old.replaceLow (BitVec.append v ((old.drop 0).take 8))

theorem set_get64 (regs : Reg64s) {w} (x : Reg w) (v : BitVec w.bits) (q : Reg64) :
    (regs.set x v).get64 q = if q = x.base then updR x (regs.get64 x.base) v else regs.get64 q := by
  cases x with
  | low r w => cases w <;> simp only [Reg64s.set, updR, Reg.base, Reg64s.get64_set64] <;> rfl
  | _ => simp only [Reg64s.set, updR, Reg.base, Reg64s.get64_set64, Reg64s.get, Reg.offset] <;> rfl


/-- Writing a low byte and the high byte of the same register commute (as `xchg` does them). -/
theorem swap_lh (X : BitVec 64) :
    updR (.low .rax .W8) (updR Reg.ah X ((X.drop 0).take 8)) ((X.drop 8).take 8) =
      updR Reg.ah (updR (.low .rax .W8) X ((X.drop 8).take 8)) ((X.drop 0).take 8) := by
  simp only [updR, BitVec.replaceLow, BitVec.take, BitVec.drop]
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.append_eq]
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i) with h | ⟨h1, h2⟩ | h
  · simp [h, show i < 16 by omega, show i < 56 by omega, hi]
  · have e2 : 8 + (i - 8) = i := by omega
    simp [show ¬ i < 8 by omega, h2, e2, show i - 8 < 8 by omega, show i - 8 < 56 by omega, hi]
  · have e1 : 16 + (i - 16) = i := by omega
    have e2 : 8 + (i - 8) = i := by omega
    simp [show ¬ i < 8 by omega, show ¬ i < 16 by omega, e1, e2, show i - 16 < 48 by omega,
      show i - 8 < 56 by omega, hi]

theorem other_base (regs : Reg64s) {w} (d s : Reg w) (q : Reg64) (hb : d.base ≠ s.base) :
    ((regs.set s (regs.get d)).set d (regs.get s)).get64 q =
      ((regs.set d (regs.get s)).set s (regs.get d)).get64 q := by
  have hb' : s.base ≠ d.base := Ne.symm hb
  simp only [set_get64]
  by_cases h1 : q = s.base
  · subst h1; simp only [hb', hb, ite_true, ite_false]
  · by_cases h2 : q = d.base
    · subst h2; simp only [hb', hb, ite_true, ite_false]
    · simp only [h1, h2, ite_false]

/-- The spec's two writes of `xchg` (`s`, then `d`) and Kraken's (`d`, then `s`) leave the same
registers: the bases differ, the registers are the same, or one is a low byte and the other the
high byte of the same register. -/
theorem xchg_comm (regs : Reg64s) {w} (d s : Reg w) (q : Reg64) :
    ((regs.set s (regs.get d)).set d (regs.get s)).get64 q =
      ((regs.set d (regs.get s)).set s (regs.get d)).get64 q := by
  by_cases hds : d = s
  · subst hds; rfl
  by_cases hb : d.base = s.base
  case neg => exact other_base regs d s q hb
  cases d <;> cases s <;> simp only [Reg.base, reduceCtorEq] at hb
  all_goals first
    | (subst hb; exact absurd rfl hds)
    | exact absurd rfl hds
    | skip
  all_goals (try subst hb)
  all_goals
    simp only [set_get64, Reg.base, Reg64s.get, Reg.offset]
    split
    · simp only [ite_true, updR, Width.bits]
      generalize regs.get64 _ = X
      simp only [BitVec.replaceLow, BitVec.take, BitVec.drop]
      ext i hi
      simp only [BitVec.getElem_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_extractLsb', BitVec.append_eq]
      rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i) with h | ⟨h1, h2⟩ | h
      · simp [h, show i < 16 by omega, show i < 56 by omega, hi]
      · have e2 : 8 + (i - 8) = i := by omega
        simp [show ¬ i < 8 by omega, h2, e2, show i - 8 < 8 by omega, show i - 8 < 56 by omega, hi]
      · have e1 : 16 + (i - 16) = i := by omega
        have e2 : 8 + (i - 8) = i := by omega
        simp [show ¬ i < 8 by omega, show ¬ i < 16 by omega, e1, e2, show i - 16 < 48 by omega,
          show i - 8 < 56 by omega, hi]
    · rename_i h; simp only [h, ite_false]


theorem interp_xchg_rr [Labels] (w : Width) (d s : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.xchg (.reg d) s)) st p).All post ↔
      post ⟨(st.setReg d (st.regs.get s)).setReg s (st.regs.get d), p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, Kraken.Effects.All]

/-- The registers after the spec's two writes of an `xchg` at 16, 32 or 64 bits: `s` gets `d`'s
value, then `d` gets `s`'s. -/
def xchgG (w : Width) (d s : Reg64) (g : Fin 32 → BitVec 64) : Fin 32 → BitVec 64 :=
  let g1 := update g s.fin (wr w (g s.fin) ((g d.fin).setWidth w.bits))
  update g1 d.fin (wr w (g1 d.fin) ((g s.fin).setWidth w.bits))

/-- The state after a step that only writes the registers `g`, ending at `nip`. -/
def gprPost (σ : St) (g : Fin 32 → BitVec 64) (nip : BitVec 64) : St :=
  { σ with gpr := g, rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem XCHG_RR_run (w : Width) (hw : Wide w) (d s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, s.num % 8, d.num % 8)) (hR : e.fields.rexR = s.num / 8)
    (hB : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.XCHG_GPRv_GPRv (e.decode pc σ.ds))).run σ =
      .ok ((), gprPost σ (xchgG w d s σ.gpr) (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ (r : Reg64) (v : BitVec w.bits),
      (Write_GPR (idx r) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr r.fin (wr w (τ.gpr r.fin) v) }) :=
    fun τ h1 h2 r v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) r w hw v
  simp only [step, Form.XCHG_GPRv_GPRv, hdr, hsr, hos, hip, Instr_XCHG]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Read_GPR_run, hlma, hcs, slice_low,
    cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_Next_IP_write, Id.run_pure]
  rw [hW]
  · simp only [Outcome.bind]
    rw [hW]
    · simp only [Outcome.bind, run_Branch_Taken, Bool.false_eq_true, ite_false, run_bind, run_Next_IP,
        run_RIP_write]
      rfl
    all_goals rfl
  all_goals rfl

theorem isAcc_low (d : Reg64) (w : Width) : (Reg.low d w).isAcc = decide (d = .rax) := by
  cases d <;> rfl

theorem encode_xchg_w (w : Width) (hw : Wide w) (d s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.xchg (.reg (.low d w)) (.low s w))) choice val = some e) :
    e.bytes.length = e.ipOffset ∧
    ((e.form = .XCHG_GPRv_GPRv ∧ e.operandSize = w.bits ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧
        e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8) ∨
      (e.form = .XCHG_GPRv_OrAX_0 ∧ e.operandSize = w.bits ∧ s = .rax ∧ e.fields.opcode = setLow [0x90] d.num ∧
        e.fields.rexB = d.num / 8) ∨
      (e.form = .XCHG_GPRv_OrAX_0 ∧ e.operandSize = w.bits ∧ d = .rax ∧ e.fields.opcode = setLow [0x90] s.num ∧
        e.fields.rexB = s.num / 8) ∨
      (e.form = .NOP_90 ∧ (w = .W16 ∨ w = .W64) ∧ d = .rax ∧ s = .rax ∧ e.fields.rexB = 0 ∧ e.fields.rep = none)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, xchgRows, isAcc_low] at hr
  cases w
  · exact absurd hw id
  all_goals
    by_cases hd : d = .rax <;> by_cases hs : s = .rax <;>
      simp (config := {decide := true}) [hd, hs] at hr <;> subst hr <;>
      simp [Row.encode, row, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.ofReg, Place.ofRm, Place.ofOpReg, Place.apply, regNum, Fields.finish,
        Fields.rex?, Fields.pre, List.foldlM] at hm <;>
      subst hm <;> simp (config := {decide := true}) [setLow, hd, hs] <;> omega


theorem XCHG_OrAX_run (w : Width) (hw : Wide w) (r : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hop : e.fields.opcode = setLow [0x90] r.num) (hB : e.fields.rexB = r.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.XCHG_GPRv_OrAX_0 (e.decode pc σ.ds))).run σ =
      .ok ((), gprPost σ (xchgG w r .rax σ.gpr) (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++
      Sliceable.slice (e.decode pc σ.ds).opcode (0 : Int) (3 : Int) = idx r := by
    simp only [Enc.decode, Enc.context, hop, hB, opcode_low r 0x90, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ (q : Reg64) (v : BitVec w.bits),
      (Write_GPR (idx q) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr q.fin (wr w (τ.gpr q.fin) v) }) :=
    fun τ h1 h2 q v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) q w hw v
  simp only [step, Form.XCHG_GPRv_OrAX_0, hd, hos, hip, Instr_XCHG]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Read_GPR_run, hlma, hcs, slice_low,
    RAX, gprRead, run_get, run_pure, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_Next_IP_write,
    Id.run_pure]
  rw [Write_RAX_run _ w hw]
  simp only [Outcome.bind]
  rw [hW]
  · simp only [Outcome.bind, run_Branch_Taken, Bool.false_eq_true, ite_false, run_bind, run_Next_IP,
      run_RIP_write]
    rfl
  all_goals rfl

theorem xchgG_rel (w : Width) (hw : Wide w) (d s : Reg64) (g : Fin 32 → BitVec 64) (regs : Reg64s)
    (hg : ∀ q : Reg64, g q.fin = regs.get64 q) (q : Reg64) :
    xchgG w d s g q.fin =
      ((regs.set (.low s w) (regs.get (.low d w))).set (.low d w) (regs.get (.low s w))).get64 q := by
  simp only [xchgG, update_fin, Reg64s.set_low _ _ w hw, Reg64s.get64_set64, Reg64s.get_low, hg]

theorem gprPost_rel (σ : St) (G : Fin 32 → BitVec 64) (s : MachineData) (R : Reg64s)
    (hG : ∀ q : Reg64, G q.fin = R.get64 q) (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (gprPost σ G pc.toBitVec) ∧ Rel ⟨{ s with regs := R }, pc⟩ (gprPost σ G pc.toBitVec) :=
  ⟨Inv_data σ hinv _ _ _ _ _ _, { hrel with gpr := hG, pc := rfl }⟩

theorem wr_self (w : Width) (hw : w = .W16 ∨ w = .W64) (x : BitVec 64) : wr w x (x.setWidth w.bits) = x := by
  rcases hw with rfl | rfl
  · simp only [wr, BitVec.replaceLow, BitVec.drop, Width.bits]
    ext i hi
    simp only [BitVec.getElem_setWidth, BitVec.append_eq, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb']
    by_cases h : i < 16
    · simp [h, BitVec.getLsbD_eq_getElem hi]
    · have e : 16 + (i - 16) = i := by omega
      simp [h, e, show i - 16 < 48 by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [wr, Width.bits]


theorem encode_xchg8 (d s : Reg .W8) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (.xchg (.reg d) s)) choice val = some e) :
    e.form = .XCHG_GPR8_GPR8 ∧ e.bytes.length = e.ipOffset ∧
    ((regNum d).2.1 → e.rex = true) ∧ ((regNum d).2.2 → e.rex = false) ∧
    ((regNum s).2.1 → e.rex = true) ∧ ((regNum s).2.2 → e.rex = false) ∧
    e.fields.modrm = some (3, (regNum s).1 % 8, (regNum d).1 % 8) ∧
    e.fields.rexR = (regNum s).1 / 8 ∧ e.fields.rexB = (regNum d).1 / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, xchgRows, show (Width.W8 == Width.W8) = true from rfl, ite_true,
    List.mem_singleton] at hr
  subst hr
  simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
    form_encoding, escOf, Width.beq_eq, Place.ofReg, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
    Fields.finish, pure, decide_false, ite_false, Bool.false_or,
    Bool.false_and, reduceCtorEq, List.nil_append, Option.getD_some] at hm
  split at hm
  · simp at hm
  · rename_i x hx
    simp only [Option.some.injEq] at hm
    subst hm
    obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
    simp only [Enc.rex]
    rw [hx]; simp only [Option.getD_some]
    refine ⟨trivial, by simp, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro hh; first | exact h1 (by simp [hh]) | exact h4 (by simp [hh]))
      | simp

theorem hg_set (g : Fin 32 → BitVec 64) (regs : Reg64s) (hg : ∀ q : Reg64, g q.fin = regs.get64 q)
    {w} (r : Reg w) (v : BitVec w.bits) :
    ∀ q : Reg64, update g r.base.fin ((regs.set r v).get64 r.base) q.fin = (regs.set r v).get64 q := by
  intro q
  rw [update_fin]
  split
  · subst_vars; rfl
  · rw [Reg64s.get64_set_other _ _ _ _ (by assumption)]; exact hg q

theorem XCHG_RR8_run (d s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, (regNum s).1 % 8, (regNum d).1 % 8)) (hR : e.fields.rexR = (regNum s).1 / 8)
    (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) :
    ∃ G, (∀ q : Reg64, G q.fin = ((regs.set s (regs.get d)).set d (regs.get s)).get64 q) ∧
      (step (Form.XCHG_GPR8_GPR8 (e.decode pc σ.ds))).run σ =
        .ok ((), gprPost σ G (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  have hsr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum s).1 / 8)) ++ Isa.bv 3 ((regNum s).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some]
  have hg1 := hg_set σ.gpr regs hg s (regs.get d)
  have hg2 := hg_set _ _ hg1 d (regs.get s)
  refine ⟨_, hg2, ?_⟩
  simp only [step, Form.XCHG_GPR8_GPR8, hdr, hsr, rexflag, Instr_XCHG]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind]
  rw [Read_GPR8_run (resetStep σ) hlma hcs s _ hs1 hs2 regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_bind, hip,
    run_Next_IP_write, Id.run_pure]
  rw [Write_GPR8_run { resetStep σ with nextIp := _ } hlma hcs s _ hs1 hs2 regs hg]
  simp only [Outcome.bind]
  rw [Write_GPR8_run { resetStep σ with nextIp := _, gpr := _ } hlma hcs d _ hd1 hd2 _ hg1]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl


theorem xchg_finish [Labels] (w : Width) (d s : Reg w) (p : Std.Rco Int64) (e : Enc) (s₀ : MachineData) (σ : St)
    (hinv : Inv σ) (hrel : Rel ⟨s₀, p.lower⟩ σ) (G : Fin 32 → BitVec 64)
    (hG : ∀ q : Reg64, G q.fin = ((s₀.regs.set d (s₀.regs.get s)).set s (s₀.regs.get d)).get64 q)
    (hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), gprPost σ G p.upper.toBitVec)) :
    DetStep (.regular .W64 w (.xchg (.reg d) s)) e s₀ p σ := by
  have hr := gprPost_rel σ G s₀ _ hG p.upper _ hinv hrel
  exact ⟨false, fun _ => _, fun _ => _, by rw [hrun]; exact Outcome.picks_ok false fun _ => ((), gprPost σ G p.upper.toBitVec),
    fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_xchg_rr w d s s₀ p post⟩

/-- Kraken's `xchg r, r` matches Intel's spec at every width, for every pair of registers an
assembler accepts. -/
theorem xchg_matches (w : Width) (d s : Reg w) : MatchesSDM (.regular .W64 w (.xchg (.reg d) s)) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  by_cases h8 : w = .W8
  · subst h8
    obtain ⟨hf, hlen, hd1, hd2, hs1, hs2, hrm, hR, hB⟩ := encode_xchg8 d s choice _ e he
    have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
    obtain ⟨G, hG, hrun⟩ := XCHG_RR8_run d s σ hinv s₀.regs hrel.gpr p.lower.toBitVec e hrm hR hB hd1 hd2 hs1 hs2
    refine xchg_finish _ d s p e s₀ σ hinv hrel G (fun q => by rw [hG, xchg_comm]) ?_
    rw [Sdm.runAt, hf, FormName.run_XCHG_GPR8_GPR8, hrun, hu]
  have hw : Wide w := by cases w <;> first | trivial | exact absurd rfl h8
  cases d with | low d _ => ?_ | _ => exact absurd hw id
  cases s with | low s _ => ?_ | _ => exact absurd hw id
  obtain ⟨hlen, ⟨hf, ho, hrm, hR, hB⟩ | ⟨hf, ho, rfl, hop, hB⟩ | ⟨hf, ho, rfl, hop, hB⟩ | ⟨hf, hw', rfl, rfl, hB, hrep⟩⟩ :=
    encode_xchg_w w hw d s choice _ e he
  all_goals have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  · refine xchg_finish _ _ _ p e s₀ σ hinv hrel (xchgG w d s σ.gpr) (fun q => by rw [xchgG_rel w hw d s _ _ hrel.gpr, xchg_comm]) ?_
    rw [Sdm.runAt, hf, FormName.run_XCHG_GPRv_GPRv, XCHG_RR_run w hw d s σ hinv _ e hrm hR hB ho, hu]
  · refine xchg_finish _ _ _ p e s₀ σ hinv hrel (xchgG w d .rax σ.gpr) (fun q => by rw [xchgG_rel w hw d .rax _ _ hrel.gpr, xchg_comm]) ?_
    rw [Sdm.runAt, hf, FormName.run_XCHG_GPRv_OrAX_0, XCHG_OrAX_run w hw d σ hinv _ e hop hB ho, hu]
  · refine xchg_finish _ _ _ p e s₀ σ hinv hrel (xchgG w s .rax σ.gpr) (fun q => by rw [xchgG_rel w hw s .rax _ _ hrel.gpr]) ?_
    rw [Sdm.runAt, hf, FormName.run_XCHG_GPRv_OrAX_0, XCHG_OrAX_run w hw s σ hinv _ e hop hB ho, hu]
  · refine xchg_finish _ _ _ p e s₀ σ hinv hrel σ.gpr (fun q => ?_) ?_
    · simp only [Reg64s.set_low _ _ w hw, Reg64s.get64_set64, Reg64s.get_low, hrel.gpr]
      split
      · subst_vars; simp only [ite_true, wr_self w hw']
      · rfl
    · rw [nop90_run e _ σ hf hB hrep, hu]; rfl

theorem xchg_placeable (w : Width) (d s : Reg w) : Placeable (.regular .W64 w (.xchg (.reg d) s)) :=
  have ⟨r₀, h⟩ : ∃ r₀, xchgRows w (.reg d) s = [r₀] := by
    simp only [xchgRows]
    cases w <;> simp only [show (Width.W8 == Width.W8) = true from rfl, show (Width.W16 == Width.W8) = false from rfl,
      show (Width.W32 == Width.W8) = false from rfl, show (Width.W64 == Width.W8) = false from rfl,
      ite_true, ite_false, Bool.false_eq_true]
    all_goals first
      | exact ⟨_, rfl⟩
      | (cases d.isAcc <;> cases s.isAcc <;> exact ⟨_, rfl⟩)
  placeable_of_one_row _ r₀ fun val => by rw [rows_xchg, h]

end KrakenSDM.Spec
