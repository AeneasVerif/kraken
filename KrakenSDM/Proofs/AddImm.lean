module

public import KrakenSDM.Proofs.Jcc
public import KrakenSDM.Proofs.Value

/-!
# `op r, imm`

Soundness and completeness of Kraken's two-operand ALU operations (`Alu`) with a register
destination and an immediate source, at 16, 32 and 64 bits, for any constant (a literal, a label,
or arithmetic on them), in each encoding the encoder produces: `83 /digit ib` when the value fits a
sign-extended byte, `81 /digit iz`, and the accumulator form (`05 iz` for `add`) when the
destination is `ax`, `eax` or `rax`.

The immediate is the constant's value under Kraken's `ConstExpr.value`, truncated to the operand
width, as Kraken's `Operand.interp` truncates it; at 64 bits the encoder requires a sign-extended
32-bit value (`immOk`), and the spec sign-extends the 4 bytes back to the same 64-bit value.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem immFields_spec (w : Width) (hw : Wide w) (v : Int64) (short : Option (List UInt8)) (full : List UInt8)
    (h : immFields w v = some (short, full)) :
    immOk w (some v) = true ∧ full = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat ∧
      ∀ s ∈ short, s = leBytes 1 (v.toBitVec.setWidth w.bits).toNat ∧
        ((v.toBitVec.setWidth w.bits).setWidth 8).signExtend w.bits = v.toBitVec.setWidth w.bits := by
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  unfold immFields at h
  simp only [h8, Bool.false_eq_true, ite_false] at h
  split at h <;> rename_i h64 <;> split at h <;> rename_i hs <;>
    simp only [guard, bind, Option.bind] at h <;> split at h <;> rename_i hg <;>
    simp only [pure, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;>
    simp_all [immOk, BitVec.truncate]

theorem encode_alu_ri (A : Alu) (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (A.kop (.reg (.low d w)) (.imm c))) choice val = some e) :
    ∃ v, val c = some v ∧ immOk w (some v) = true ∧ e.operandSize = w.bits ∧
      ((e.form = A.op.rivb ∧ e.fields.modrm = some (3, A.digit, d.num % 8) ∧ e.fields.rexB = d.num / 8 ∧
          ((v.toBitVec.setWidth w.bits).setWidth 8).signExtend w.bits = v.toBitVec.setWidth w.bits ∧
          e.bytes.drop e.ipOffset = leBytes 1 (v.toBitVec.setWidth w.bits).toNat) ∨
       (e.form = A.op.rivz ∧ e.fields.modrm = some (3, A.digit, d.num % 8) ∧ e.fields.rexB = d.num / 8 ∧
          e.bytes.drop e.ipOffset = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat) ∨
       (e.form = A.op.ax ∧ d = .rax ∧
          e.bytes.drop e.ipOffset = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat)) ∧
      e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [((A.encoder w) _ _ val).1] at hr
  simp only [aluRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  cases hi : immFields w v with
  | none => simp [hv, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  simp only [hv, hi, Option.bind_some] at hr
  obtain ⟨hok, hfull, hshort⟩ := immFields_spec w hw v short full hi
  refine ⟨v, rfl, hok, ?_⟩
  cases w <;> try exact absurd hw id
  all_goals
    simp (config := {decide := true}) only [Bool.false_eq_true, ite_false, isMem, List.mem_append, List.mem_map,
      Option.mem_toList, List.mem_singleton] at hr
    rcases hr with (⟨s, hs, rfl⟩ | rfl) | hr
    · obtain ⟨rfl, hse⟩ := hshort s hs
      simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, Alu.encoding, aluEnc, escOf, Width.beq_eq, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl, hse, by (repeat' split) <;> simp [leBytes, Width.bits]⟩, by simp only [List.length_append, List.length_cons]; (repeat' split) <;> simp [leBytes]⟩
    · simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, Alu.encoding, aluEnc, escOf, Width.beq_eq, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, by (repeat' split) <;> simp [hfull]⟩), by simp only [List.length_append, List.length_cons]; (repeat' split) <;> simp [leBytes, hfull]⟩
    · split at hr
      · rename_i heq
        simp only [List.mem_singleton] at hr
        subst hr
        simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, Alu.encoding, aluEnc, escOf, Width.beq_eq, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
        subst hm
        exact ⟨rfl, Or.inr (Or.inr ⟨rfl, by cases heq; rfl, by simp [hfull]⟩), by simp only [List.length_cons]; (repeat' split) <;> simp [leBytes, hfull]⟩
      · simp at hr

theorem ALU_IMMb_run (A : Alu) (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, A.digit, d.num % 8)) (hb : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits)
    (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (A.op.rivb.run (e.decode pc σ.ds))).run σ =
      pick A.afU fun a => .ok ((), aluPost A w d (x.signExtend w.bits) σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64) a) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hb, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  rw [A.f_rivb]
  simp only [step, aluRIb, hd, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  have hσ := Inv_resetStep σ h
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, hfetch, cond_LockPrefix_run, slice_low]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  simp only [hlock, Bool.false_eq_true, ite_false, hip, hx, run_bind, run_Next_IP_write, Outcome.bind,
    A.run _ (Wide.le w hw)]
  simp only [pick_bind, Outcome.bind]
  refine pick_congr _ fun a => ?_
  rw [Write_GPR_run_w { resetStep σ with rflags := _, nextIp := _ } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem ALU_IMMz_run (A : Alu) (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, A.digit, d.num % 8)) (hb : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits)
    (m : Nat) (x : BitVec m)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip (Isa.Min w.bits 32)).run (resetStep σ) = .ok (⟨m, x⟩, resetStep σ)) :
    (step (A.op.rivz.run (e.decode pc σ.ds))).run σ =
      pick A.afU fun a => .ok ((), aluPost A w d (x.signExtend w.bits) σ
        (pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8)) a) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hb, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  rw [A.f_rivz]
  simp only [step, aluRIz, hd, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, hfetch, cond_LockPrefix_run, slice_low]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hdiv : Isa.div (Isa.Min (w.bits : Int) 32) 8 = .ok (min (w.bits : Int) 32 / 8) := by
    simp only [Isa.div, Isa.Min]; cases w <;> rfl
  have hip : (e.decode pc σ.ds).ip + (min (w.bits : Int) 32 / 8) =
      ⟨64, pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8)⟩ := rfl
  have hx : Isa.Sign_Extend ⟨m, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  simp only [hlock, Bool.false_eq_true, ite_false, hx, run_bind, run_lift_ok, hdiv, Outcome.bind, hip,
    run_Next_IP_write, A.run _ (Wide.le w hw)]
  simp only [pick_bind, Outcome.bind]
  refine pick_congr _ fun a => ?_
  rw [Write_GPR_run_w { resetStep σ with rflags := _, nextIp := _ } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem Write_RAX_run (σ : St) (w : Width) (hw : Wide w) (v : BitVec w.bits) :
    (Write_RAX ⟨w.bits, v⟩).run σ = .ok ((), { σ with gpr := update σ.gpr Reg64.rax.fin (wr w (σ.gpr Reg64.rax.fin) v) }) := by
  cases w <;> try exact absurd hw id
  all_goals simp [Write_RAX, RAX_write, RAX, gprRead, gprWrite, Merge_GPR, wr, replaceLow16, Bits.as_zext32] <;> rfl

theorem ALU_OrAX_run (A : Alu) (w : Width) (hw : Wide w) (σ : St) (pc : BitVec 64) (e : Enc) (ho : e.operandSize = w.bits)
    (m : Nat) (x : BitVec m)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip (Isa.Min w.bits 32)).run (resetStep σ) = .ok (⟨m, x⟩, resetStep σ)) :
    (step (A.op.ax.run (e.decode pc σ.ds))).run σ =
      pick A.afU fun a => .ok ((), aluPost A w .rax (x.signExtend w.bits) σ
        (pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8)) a) := by
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  rw [A.f_ax]
  simp only [step, aluAX, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [RAX, gprRead, run_bind, run_get, run_pure, Outcome.bind, hfetch, cond_LockPrefix_run, slice_low]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hdiv : Isa.div (Isa.Min (w.bits : Int) 32) 8 = .ok (min (w.bits : Int) 32 / 8) := by
    simp only [Isa.div, Isa.Min]; cases w <;> rfl
  have hip : (e.decode pc σ.ds).ip + (min (w.bits : Int) 32 / 8) =
      ⟨64, pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8)⟩ := rfl
  have hx : Isa.Sign_Extend ⟨m, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  simp only [hlock, Bool.false_eq_true, ite_false, hx, run_bind, run_lift_ok, hdiv, Outcome.bind, hip,
    run_Next_IP_write, A.run _ (Wide.le w hw)]
  simp only [pick_bind, Outcome.bind]
  refine pick_congr _ fun a => ?_
  simp only [Write_RAX_run _ w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl


theorem interp_alu_ri [Labels] (A : Alu) (w : Width) (d : Reg64) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (A.kop (.reg (.low d w)) (.imm c))) st p).All post ↔
    Pick.all A.afU (fun a => post (aluK A w d (v.toBitVec.truncate w.bits) st p.upper a)) := by
  simp only [Kraken.run, Instr.interp, Alu.interp, readPair_reg_imm, Effects.All]
  simp only [interp!_of_value hv, kpick_all, MachineData.set, MachineData.setReg, Effects.All]
  rfl

theorem imm_full16 (v : Int64) :
    (BitVec.ofNat 16 (((leBytes 2 (v.toBitVec.setWidth 16).toNat).foldr (fun b acc => b.toNat + 256 * acc) 0))
      ).signExtend 16 = v.toBitVec.setWidth 16 := by
  simp [leBytes, List.range_succ, Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem imm_full32 (v : Int64) :
    (BitVec.ofNat 32 (((leBytes 4 (v.toBitVec.setWidth 32).toNat).foldr (fun b acc => b.toNat + 256 * acc) 0))
      ).signExtend 32 = v.toBitVec.setWidth 32 := by
  rw [foldr_leBytes4]; apply BitVec.eq_of_toNat_eq; simp

theorem imm_full64 (v : Int64) (h : fitsSigned 32 v.toInt) :
    (BitVec.ofNat 32 (((leBytes 4 v.toBitVec.toNat).foldr (fun b acc => b.toNat + 256 * acc) 0))
      ).signExtend 64 = v.toBitVec := by
  rw [foldr_leBytes4]
  have hs := sext 32 (by decide) (by decide) v h
  have he : BitVec.ofNat 32 (v.toBitVec.toNat % 2 ^ 32) = BitVec.ofNat 32 ((v.toInt % 2 ^ 32).toNat % 2 ^ 32) := by
    rw [ofNat_mod_eq_ofInt]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt, Int64.toInt, BitVec.toInt]
    have := v.toBitVec.isLt
    split <;> omega
  rw [he, hs]

theorem imm_short (w : Width) (v : BitVec w.bits) (h : (v.setWidth 8).signExtend w.bits = v) :
    (BitVec.ofNat 8 (((leBytes 1 v.toNat).foldr (fun b acc => b.toNat + 256 * acc) 0))).signExtend w.bits = v := by
  rw [foldr_leBytes1]; conv => rhs; rw [← h]
  congr 1; apply BitVec.eq_of_toNat_eq; simp

/-- An immediate of `n` bytes at the end of a placed encoding: its fetch, and where the
instruction ends. -/
theorem fetch_imm (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (bs : List UInt8) (n : Nat) (size : Int)
    (hd : e.bytes.drop e.ipOffset = bs) (hbs : bs.length = n) (hn : (size / 8).toNat = n)
    (h15 : e.bytes.length ≤ 15) (hle : e.ipOffset ≤ e.bytes.length) :
    (Mem_Fetch ⟨64, p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset⟩ size).run σ =
      .ok (⟨8 * n, BitVec.ofNat _ (bs.foldr (fun b acc => b.toNat + 256 * acc) 0)⟩, σ) ∧
    p.upper.toBitVec = p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset + BitVec.ofNat 64 n := by
  have hlen : e.bytes.length = e.ipOffset + n := by
    rw [← hbs, ← hd, List.length_drop]; omega
  have hf := fetch_placed e p σ h hp hrip e.ipOffset size (by omega) (by omega)
  rw [hn, ← hbs, hd, List.take_of_length_le (Nat.le_refl _)] at hf
  rw [hbs] at hf
  refine ⟨hf, ?_⟩
  rw [hp.len, hlen, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-- An immediate of `n` bytes at the end of a placed encoding, after the bytes `head`: its fetch,
and where the instruction ends. -/
theorem fetch_tail (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (head bs : List UInt8) (n : Nat) (size : Int)
    (hb : e.bytes = head ++ bs) (hbs : bs.length = n) (hn : (size / 8).toNat = n) (h15 : e.bytes.length ≤ 15) :
    (Mem_Fetch ⟨64, p.lower.toBitVec + BitVec.ofNat 64 head.length⟩ size).run σ =
      .ok (⟨8 * n, BitVec.ofNat _ (bs.foldr (fun b acc => b.toNat + 256 * acc) 0)⟩, σ) ∧
    p.upper.toBitVec = p.lower.toBitVec + BitVec.ofNat 64 head.length + BitVec.ofNat 64 n := by
  have hlen : e.bytes.length = head.length + n := by rw [hb, List.length_append, hbs]
  have hf := fetch_placed e p σ h hp hrip head.length size (by omega) (by omega)
  rw [hn, hb, List.drop_left, List.take_of_length_le (by omega)] at hf
  refine ⟨hf, ?_⟩
  rw [hp.len, hlen, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-- The spec's step for any encoding of `add r, imm` at a wide width: Intel's ADD of the
immediate, value `v` truncated to the width, ending at the instruction's end. -/
theorem alu_ri_step [Labels] (A : Alu) (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) (p : Std.Rco Int64)
    (choice : Nat) (e : Enc)
    (he : encode (.regular .W64 w (A.kop (.reg (.low d w)) (.imm c))) choice (·.value p) = some e)
    (s : MachineData) (σ : St) (hs : Setting e s p σ) :
    ∃ v, c.value p = some v ∧
      Sdm.runAt e p.lower.toBitVec σ = pick A.afU fun a => .ok ((), aluPost A w d (v.toBitVec.setWidth w.bits) σ p.upper.toBitVec a) := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨v, hv, hok, ho, hcase, h15, hle⟩ := encode_alu_ri A w hw d c choice _ e he
  refine ⟨v, hv, ?_⟩
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  rcases hcase with ⟨hform, hrm, hb, hse, hd⟩ | ⟨hform, hrm, hb, hd⟩ | ⟨hform, rfl, hd⟩
  · obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ 1 8 hd (by simp [leBytes]) rfl h15 hle
    simp only [Sdm.runAt, hform]
    rw [ALU_IMMb_run A w hw d σ hinv _ e hrm hb ho _ hf, imm_short w _ hse, ← hup]
  all_goals
    have hz : ((min (w.bits : Int) 32 / 8)).toNat = min w.bytes 4 := by cases w <;> first | exact absurd hw id | rfl
    have hz' : BitVec.ofInt 64 (min (w.bits : Int) 32 / 8) = BitVec.ofNat 64 (min w.bytes 4) := by
      cases w <;> first | exact absurd hw id | rfl
    have hm : (Isa.Min (w.bits : Int) 32 / 8).toNat = min w.bytes 4 := hz
    obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ (min w.bytes 4) (Isa.Min w.bits 32) hd (by simp [leBytes]) hm h15 hle
    have hx : (BitVec.ofNat (8 * min w.bytes 4) ((leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat).foldr
        (fun b acc => b.toNat + 256 * acc) 0)).signExtend w.bits = v.toBitVec.setWidth w.bits := by
      cases w <;> first | exact absurd hw id | skip
      · exact imm_full16 v
      · exact imm_full32 v
      · have h32 : fitsSigned 32 v.toInt = true := by
          exact hok
        exact imm_full64 v h32
    simp only [Sdm.runAt, hform]
  · rw [ALU_IMMz_run A w hw d σ hinv _ e hrm hb ho _ _ hf, hx, hz', ← hup]
  · rw [ALU_OrAX_run A w hw σ _ e ho _ _ hf, hx, hz', ← hup]

/-- Kraken's `op r, imm` at 16, 32 or 64 bits matches Intel's spec, for every constant (literal or
label), in each of the three encodings (`83 /digit ib`, `81 /digit iz`, `base+5 iz`). -/
theorem alu_ri_matches (A : Alu) (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) :
    MatchesSDM (.regular .W64 w (A.kop (.reg (.low d w)) (.imm c))) := by
  refine matches_of_step _ fun p choice e he s₀ σ hs => ⟨?_⟩
  obtain ⟨v, hv, hrun⟩ := alu_ri_step A w hw d c p choice e he s₀ σ hs
  obtain ⟨hinv, hrel, _⟩ := hs
  have hr := alu_rel A w hw d (v.toBitVec.setWidth w.bits) s₀ σ p.upper _ hinv hrel
  refine ⟨A.afU, _, _, by rw [hrun]; exact Outcome.picks_ok _ _, fun a => ⟨(hr a).1, rfl, (hr a).2⟩, fun post => ?_⟩
  rw [interp_alu_ri (hv := hv)] <;> exact Iff.rfl

/-- `op r, imm` at a wide width is placeable with its `81 /digit iz` form, whose length does not
depend on the immediate's value. -/
theorem alu_ri_placeable (A : Alu) (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) :
    Placeable (.regular .W64 w (A.kop (.reg (.low d w)) (.imm c))) := by
  refine ⟨(if w = .W16 then 1 else 0) + (if w = .W64 ∨ 8 ≤ d.num then 1 else 0) + 2 + min w.bytes 4, ?_⟩
  intro _ lower hp
  generalize hval : (fun c : ConstExpr => c.value ⟨lower, lower + Int64.ofNat ((if w = .W16 then 1 else 0) +
    (if w = .W64 ∨ 8 ≤ d.num then 1 else 0) + 2 + min w.bytes 4)⟩) = val at hp ⊢
  obtain ⟨hrows, hscope, -, henc⟩ := (A.encoder w) (.reg (.low d w)) (.imm c) val
  rw [hscope, henc] at hp
  cases hv : val c with
  | none => simp [hv, immOk] at hp
  | some v =>
  have hok : immOk w (some v) = true := by simp_all
  cases hi : immFields w v with
  | none =>
    exfalso
    unfold immFields at hi
    simp only [immOk] at hok
    cases w <;> try exact absurd hw id
    case W16 =>
      rw [show (Width.W16 == Width.W64) = false from rfl] at hok hi
      simp only [Bool.false_eq_true, ite_false] at hok hi
      simp [guard] at hi; simp [Width.bits] at hok; omega
    case W32 =>
      rw [show (Width.W32 == Width.W64) = false from rfl] at hok hi
      simp only [Bool.false_eq_true, ite_false] at hok hi
      simp [guard] at hi; simp [Width.bits] at hok; omega
    case W64 =>
      rw [show (Width.W64 == Width.W64) = true from rfl] at hok hi
      simp only [ite_true] at hok hi
      simp [guard, hok] at hi
  | some sf =>
  obtain ⟨short, full⟩ := sf
  obtain ⟨_, hfull, _⟩ := immFields_spec w hw v short full hi
  let r : Row := row w A.op.rivz [.ofRm (.reg (.low d w)), .imm full]
  have hrow : r ∈ rows (.regular .W64 w (A.kop (.reg (.low d w)) (.imm c))) val := by
    have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
    simp [hrows, aluRows, hv, hi, h8, isMem, r]
  obtain ⟨e, he, he', hlen⟩ : ∃ e, r.encode val false = some e ∧ r.encode val true = some e ∧ e.bytes.length =
      (if w = .W16 then 1 else 0) + (if w = .W64 ∨ 8 ≤ d.num then 1 else 0) + 2 + min w.bytes 4 := by
    cases w <;> try exact absurd hw id
    all_goals
      simp (config := {decide := true}) [r, Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, Alu.encoding, aluEnc, escOf, Width.beq_eq, Place.ofRm, Place.apply, regNum, Fields.finish,
        Fields.rex?, List.foldlM, hfull, leBytes]
      try (by_cases h8 : 8 ≤ d.num <;> simp [h8])
  have hmem : e ∈ encodings (.regular .W64 w (A.kop (.reg (.low d w)) (.imm c))) val := by
    simp only [encodings, List.mem_flatMap]
    exact ⟨r, hrow, by simp [Row.encodings, he, he']⟩
  obtain ⟨ch, hc⟩ := encode_of_mem hmem
  exact ⟨ch, e, hc, hlen⟩

end KrakenSDM.Spec
