module

public import KrakenSDM.Proofs.Reg8

/-!
# 8-bit `op r8, r8` and `op r8, imm8`

Soundness and completeness of Kraken's two-operand ALU operations (`Alu`) between two 8-bit
registers, in both encodings (`00 /r` and `02 /r` for `add`), for every pair an assembler accepts: `al`..`bl` with anything,
`spl`..`dil` and `r8b`..`r15b` (which need a REX prefix), and `ah`..`bh` (which forbid one). The
encoder rejects the mixtures no assembler accepts (`ah` with `sil`, say), so they hold vacuously, as
`Encodable.lean` states. Writing `ah` changes bits 8 to 15 of `rax` on both sides.

The same holds for `op r8, imm8`, in both encodings (`80 /digit ib` and, for `add`, `04 ib`), for
every constant.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The REX facts `Read_GPR8` and `Write_GPR8` need, from a successful `rex?`: an operand that
needs a REX prefix gets one, and one that forbids it does not. -/
theorem rex_facts (f : Fields) (x : Option UInt8) (h : f.rex? = some x) :
    (f.needRex → x.isSome) ∧ (f.rexR ≠ 0 → x.isSome) ∧ (f.rexB ≠ 0 → x.isSome) ∧ (f.noRex → x.isSome = false) := by
  simp only [Fields.rex?] at h
  split at h
  · simp at h
  · rename_i hu
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hh <;> split <;> simp_all

theorem encode_alu_rr8 (A : Alu) (d s : Reg .W8) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (A.kop (.reg d) (.regOrMem (.reg s)))) choice val = some e) :
    e.operandSize = 8 ∧ e.bytes.length = e.ipOffset ∧
    ((regNum d).2.1 → e.rex = true) ∧ ((regNum d).2.2 → e.rex = false) ∧
    ((regNum s).2.1 → e.rex = true) ∧ ((regNum s).2.2 → e.rex = false) ∧
    ((e.form = A.op.rr8_00 ∧ e.fields.modrm = some (3, (regNum s).1 % 8, (regNum d).1 % 8) ∧
        e.fields.rexR = (regNum s).1 / 8 ∧ e.fields.rexB = (regNum d).1 / 8) ∨
     (e.form = A.op.rr8_02 ∧ e.fields.modrm = some (3, (regNum d).1 % 8, (regNum s).1 % 8) ∧
        e.fields.rexR = (regNum d).1 / 8 ∧ e.fields.rexB = (regNum s).1 / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [((A.encoder .W8) _ _ val).1] at hr
  simp only [aluRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
  · simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, Alu.encoding, aluEnc, escOf, Width.beq_eq, Place.ofReg, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
      Fields.finish, pure, decide_true, decide_false, ite_true, ite_false, Bool.false_or, 
      Bool.false_and, reduceCtorEq, List.nil_append, Option.getD_some] at hm
    split at hm
    · simp at hm
    · rename_i x hx
      simp only [Option.some.injEq] at hm
      subst hm
      obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
      simp only [Enc.rex]
      rw [hx]; simp only [Option.getD_some]
      refine ⟨by decide, by simp, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (intro hh; first | exact h1 (by simp [hh]) | exact h4 (by simp [hh]))
        | simp

/-- The register file after Kraken writes `v` to 8-bit register `d` differs only in `d`'s base. -/
theorem Reg64s.get64_set_other (regs : Reg64s) {w} (d : Reg w) (v : BitVec w.bits) (r : Reg64) (h : r ≠ d.base) :
    (regs.set d v).get64 r = regs.get64 r := by
  cases d <;> (try cases w) <;> simp_all [Reg64s.set, Reg.base, Reg64s.get64_set64]

/-- The state after Intel's 8-bit `A` of `v` into register `d`, whose value is `regs.get d`. -/
def alu8Post (A : Alu) (d : Reg .W8) (v : BitVec 8) (regs : Reg64s) (σ : St) (nip : BitVec 64) (a : Bool) : St :=
  let x := regs.get d
  let c := σ.rflags.getLsbD 0
  { σ with
    gpr := update σ.gpr d.base.fin ((regs.set d (A.res c x v)).get64 d.base)
    rflags := aluFlags σ.rflags (A.res c x v) (A.cf c x v) (A.af c x v a) (A.of c x v)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- Kraken's state after 8-bit `A` of `y` into register `d`. -/
def alu8K (A : Alu) (d : Reg .W8) (y : BitVec 8) (s : MachineData) (pc : Int64) (a : Bool) : MachineState :=
  let x := s.regs.get d
  let c := s.status.cf
  ⟨{ s with
      regs := s.regs.set d (A.res c x y)
      status := StatusFlags.from_result (A.res c x y) ⟨A.cf c x y, A.af c x y a, A.of c x y⟩ }, pc⟩

theorem alu8_rel (A : Alu) (d : Reg .W8) (v : BitVec 8) (s : MachineData) (σ : St) (pc pc' : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (a : Bool) :
    Inv (alu8Post A d v s.regs σ pc.toBitVec a) ∧ Rel (alu8K A d v s pc a) (alu8Post A d v s.regs σ pc.toBitVec a) := by
  have hc : _ = s.status.cf := hrel.cf
  constructor
  · exact hinv.congr rfl (by simp only [alu8Post, aluFlags]; rw [setStatus_ac])
  · obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
    refine { hrel with gpr := ?_, flags := ?_, df := ?_, pc := rfl }
    · intro r
      simp only [alu8K, alu8Post, update_fin, hc]
      split
      · subst_vars; rfl
      · rw [Reg64s.get64_set_other _ _ _ _ (by assumption)]; exact hg r
    · simp only [alu8K, alu8Post, hc]
      exact flagsOf_aluFlags _ _ _ _ _
    · simp only [alu8Post, aluFlags]; rw [setStatus_df]; exact hdf

theorem interp_alu_rr8 [Labels] (A : Alu) (d s : Reg .W8) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 .W8 (A.kop (.reg d) (.regOrMem (.reg s)))) st p).All post ↔
    Pick.all A.afU (fun a => post (alu8K A d (st.regs.get s) st p.upper a)) := by
  simp only [Kraken.run, Instr.interp, Alu.interp, readPair_reg_reg, kpick_all, MachineData.set,
    MachineData.setReg, Effects.All]
  rfl

/-- The REX flag an 8-bit form passes to `Read_GPR8` and `Write_GPR8`. -/
theorem rexflag (e : Enc) (pc : BitVec 64) (ds : Segment) :
    Logic.or (Logic.or (Logic.or (e.decode pc ds).context.rex_prefix_present (e.decode pc ds).context.rex2_prefix_present)
      (e.decode pc ds).context.vex_prefix_present) (e.decode pc ds).context.evex_prefix_present =
    e.rex := by
  simp [Enc.decode, Enc.context, Enc.rex, Logic.or]

theorem ALU_GPR8_00_run (A : Alu) (d s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s) (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q)
    (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, (regNum s).1 % 8, (regNum d).1 % 8)) (hR : e.fields.rexR = (regNum s).1 / 8)
    (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) :
    (step (A.op.rr8_00.run (e.decode pc σ.ds))).run σ =
      pick A.afU fun a => .ok ((), alu8Post A d (regs.get s) regs σ (pc + BitVec.ofNat 64 e.ipOffset) a) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  have hsr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum s).1 / 8)) ++ Isa.bv 3 ((regNum s).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some]
  rw [A.f_rr8_00]
  simp only [step, aluRR8_00, hdr, hsr, rexflag]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind]
  rw [Read_GPR8_run (resetStep σ) hlma hcs s _ hs1 hs2 regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_bind, hip,
    run_Next_IP_write]
  rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, A.run 8 (by decide)]
  simp only [pick_bind, Outcome.bind]
  refine pick_congr _ fun a => ?_
  rw [Write_GPR8_run { resetStep σ with rflags := _, nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem ALU_GPR8_02_run (A : Alu) (d s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s) (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q)
    (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, (regNum d).1 % 8, (regNum s).1 % 8)) (hR : e.fields.rexR = (regNum d).1 / 8)
    (hB : e.fields.rexB = (regNum s).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) :
    (step (A.op.rr8_02.run (e.decode pc σ.ds))).run σ =
      pick A.afU fun a => .ok ((), alu8Post A d (regs.get s) regs σ (pc + BitVec.ofNat 64 e.ipOffset) a) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum s).1 / 8)) ++ Isa.bv 3 ((regNum s).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  rw [A.f_rr8_02]
  simp only [step, aluRR8_02, hdr, hsr, rexflag]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind]
  rw [Read_GPR8_run (resetStep σ) hlma hcs s _ hs1 hs2 regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_bind, hip,
    run_Next_IP_write]
  rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, A.run 8 (by decide)]
  simp only [pick_bind, Outcome.bind]
  refine pick_congr _ fun a => ?_
  rw [Write_GPR8_run { resetStep σ with rflags := _, nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's 8-bit `op r8, r8` matches Intel's spec, for every pair of 8-bit registers an assembler
accepts, including `ah`..`bh` (without REX) and `spl`..`dil`, `r8b`..`r15b` (with REX). -/
theorem alu_rr8_matches (A : Alu) (d s : Reg .W8) :
    MatchesSDM (.regular .W64 .W8 (A.kop (.reg d) (.regOrMem (.reg s)))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨ho, hlen, hd1, hd2, hs1, hs2, h00 | h02⟩ := encode_alu_rr8 A d s choice _ e he
  all_goals
    have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
    have hr := alu8_rel A d (s₀.regs.get s) s₀ σ p.upper _ hinv hrel
    refine ⟨A.afU, _, _, ?_, fun a => ⟨(hr a).1, rfl, (hr a).2⟩, fun post => interp_alu_rr8 A d s s₀ p post⟩
  · obtain ⟨hf, hrm, hR, hB⟩ := h00
    simp only [Sdm.runAt, hf, ALU_GPR8_00_run A d s σ hinv s₀.regs hrel.gpr _ e hrm hR hB hd1 hd2 hs1 hs2, hu]
    exact Outcome.picks_ok _ _
  · obtain ⟨hf, hrm, hR, hB⟩ := h02
    simp only [Sdm.runAt, hf, ALU_GPR8_02_run A d s σ hinv s₀.regs hrel.gpr _ e hrm hR hB hd1 hd2 hs1 hs2, hu]
    exact Outcome.picks_ok _ _

theorem encode_alu_ri8 (A : Alu) (d : Reg .W8) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (A.kop (.reg d) (.imm c))) choice val = some e) :
    ∃ v, val c = some v ∧ immOk .W8 (some v) = true ∧ e.operandSize = 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toBitVec.setWidth 8).toNat ∧
      e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length ∧
      ((e.form = A.op.ri8 ∧ e.fields.modrm = some (3, A.digit, (regNum d).1 % 8) ∧
          e.fields.rexB = (regNum d).1 / 8 ∧
          ((regNum d).2.1 → e.rex = true) ∧
          ((regNum d).2.2 → e.rex = false)) ∨
       (e.form = A.op.al ∧ d = .low .rax .W8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [((A.encoder .W8) _ _ val).1] at hr
  simp only [aluRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  cases hi : immFields .W8 v with
  | none => simp [hv, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  simp only [hv, hi, Option.bind_some] at hr
  have hok : immOk .W8 (some v) = true := by
    unfold immFields at hi; simp only [immOk]
    rw [show (Width.W8 == Width.W64) = false from rfl] at hi ⊢
    simp only [Bool.false_eq_true, ite_false] at hi ⊢
    simp only [guard, bind, Option.bind] at hi
    split at hi <;> simp_all
  have hfull : full = leBytes 1 (v.toBitVec.setWidth 8).toNat := by
    unfold immFields at hi
    rw [show (Width.W8 == Width.W64) = false from rfl] at hi
    simp only [Bool.false_eq_true, ite_false, guard, bind, Option.bind] at hi
    split at hi <;> simp_all [BitVec.truncate, Width.bytes, Width.bits]
  refine ⟨v, rfl, hok, ?_⟩
  simp only [show (Width.W8 == Width.W8) = true from rfl, ite_true, isMem, List.mem_append, List.mem_singleton] at hr
  rcases hr with rfl | hr
  · simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, Alu.encoding, aluEnc, escOf, Width.beq_eq, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
      Fields.finish, pure, decide_false, ite_true, ite_false, Bool.false_or, 
      Bool.false_and, reduceCtorEq, List.nil_append, List.cons_append, Option.getD_some] at hm
    split at hm
    · simp at hm
    · rename_i x hx
      simp only [Option.some.injEq] at hm
      subst hm
      obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
      simp only [Enc.rex]
      rw [hx]; simp only [Option.getD_some]
      refine ⟨trivial, by rw [List.append_nil, List.drop_left, hfull], ?_, by simp, Or.inl ⟨by simp, trivial, trivial, ?_, ?_⟩⟩
      · rcases x with _ | _ <;> simp [hfull, leBytes]
      · intro hh; exact h1 hh
      · intro hh; exact h4 hh
  · split at hr
    · simp only [List.mem_singleton] at hr
      subst hr
      simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, Alu.encoding, aluEnc, escOf, Width.beq_eq, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
      rename_i heq
      subst hm
      exact ⟨rfl, by simp [hfull], by simp [hfull, leBytes], by simp, Or.inr ⟨rfl, by cases heq; rfl⟩⟩
    · simp at hr

theorem AL_run (σ : St) (regs : Reg64s) (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) :
    AL.run σ = .ok (⟨8, regs.get (.low .rax .W8)⟩, σ) := by
  simp [AL, gprPartRead, gprRead, Reg64s.get, Reg.base, Reg.offset]
  simp [← hg, Reg64.fin, Reg64.num, BitVec.take, BitVec.drop, extractLsb'_zero]

theorem AL_write_run (σ : St) (regs : Reg64s) (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (v : BitVec 8) :
    (AL_write ⟨8, v⟩).run σ =
      .ok ((), { σ with gpr := update σ.gpr Reg64.rax.fin ((regs.set (.low .rax .W8) v).get64 .rax) }) := by
  simp only [AL_write, gprPartWrite_run, setSlice_low8, Reg64s.set,
    Reg64s.get64_set64, ite_true, ← hg]
  rfl

theorem ALU_GPR8_IMMb_run (A : Alu) (d : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, A.digit, (regNum d).1 % 8)) (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false)
    (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (A.op.ri8.run (e.decode pc σ.ds))).run σ =
      pick A.afU fun a => .ok ((), alu8Post A d (x.signExtend 8) regs σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64) a) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  rw [A.f_ri8]
  simp only [step, aluRI8, hdr, rexflag]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (8 : Int) = ⟨8, x.signExtend 8⟩ := by simp [Isa.Sign_Extend]
  simp only [Outcome.bind, hfetch, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hip, hx, run_bind,
    run_Next_IP_write]
  rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, A.run 8 (by decide)]
  simp only [pick_bind, Outcome.bind]
  refine pick_congr _ fun a => ?_
  rw [Write_GPR8_run { resetStep σ with rflags := _, nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem ALU_AL_IMMb_run (A : Alu) (σ : St) (regs : Reg64s) (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64)
    (e : Enc) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (A.op.al.run (e.decode pc σ.ds))).run σ =
      pick A.afU fun a => .ok ((), alu8Post A (.low .rax .W8) (x.signExtend 8) regs σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64) a) := by
  rw [A.f_al]
  simp only [step, aluAL]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [AL_run (resetStep σ) regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (8 : Int) = ⟨8, x.signExtend 8⟩ := by simp [Isa.Sign_Extend]
  simp only [Outcome.bind, hfetch, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hip, hx, run_bind,
    run_Next_IP_write]
  rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, A.run 8 (by decide)]
  simp only [pick_bind, Outcome.bind]
  refine pick_congr _ fun a => ?_
  rw [AL_write_run { resetStep σ with rflags := _, nextIp := _ } regs hg]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem interp_alu_ri8 [Labels] (A : Alu) (d : Reg .W8) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 .W8 (A.kop (.reg d) (.imm c))) st p).All post ↔
    Pick.all A.afU (fun a => post (alu8K A d (v.toBitVec.truncate 8) st p.upper a)) := by
  simp only [Kraken.run, Instr.interp, Alu.interp, readPair_reg_imm, Effects.All]
  simp only [interp!_of_value hv, kpick_all, MachineData.set, MachineData.setReg, Effects.All]
  rfl

theorem imm8 (v : Int64) :
    (BitVec.ofNat 8 (((leBytes 1 (v.toBitVec.setWidth 8).toNat).foldr (fun b acc => b.toNat + 256 * acc) 0))
      ).signExtend 8 = v.toBitVec.setWidth 8 := by
  rw [foldr_leBytes1]; apply BitVec.eq_of_toNat_eq; simp

/-- The spec's step for any encoding of 8-bit `add r8, imm8`. -/
theorem alu_ri8_step [Labels] (A : Alu) (d : Reg .W8) (c : ConstExpr) (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular .W64 .W8 (A.kop (.reg d) (.imm c))) choice (·.value p) = some e)
    (s : MachineData) (σ : St) (hs : Setting e s p σ) :
    ∃ v, c.value p = some v ∧
      Sdm.runAt e p.lower.toBitVec σ = pick A.afU fun a => .ok ((), alu8Post A d (v.toBitVec.setWidth 8) s.regs σ p.upper.toBitVec a) := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨v, hv, -, -, hd, h15, hle, hcase⟩ := encode_alu_ri8 A d c choice _ e he
  refine ⟨v, hv, ?_⟩
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ 1 8 hd (by simp [leBytes]) rfl h15 hle
  rcases hcase with ⟨hform, hrm, hB, hd1, hd2⟩ | ⟨hform, rfl⟩
  · simp only [Sdm.runAt, hform]
    rw [ALU_GPR8_IMMb_run A d σ hinv s.regs hrel.gpr _ e hrm hB hd1 hd2 _ hf, imm8, ← hup]
  · simp only [Sdm.runAt, hform]
    rw [ALU_AL_IMMb_run A σ s.regs hrel.gpr _ e _ hf, imm8, ← hup]

/-- Kraken's 8-bit `op r8, imm8` matches Intel's spec, for every 8-bit register and constant, in
both encodings (`80 /digit ib`, `base+4 ib`). -/
theorem alu_ri8_matches (A : Alu) (d : Reg .W8) (c : ConstExpr) :
    MatchesSDM (.regular .W64 .W8 (A.kop (.reg d) (.imm c))) := by
  refine matches_of_step _ fun p choice e he s₀ σ hs => ⟨?_⟩
  obtain ⟨v, hv, hrun⟩ := alu_ri8_step A d c p choice e he s₀ σ hs
  obtain ⟨hinv, hrel, _⟩ := hs
  have hr := alu8_rel A d (v.toBitVec.setWidth 8) s₀ σ p.upper _ hinv hrel
  refine ⟨A.afU, _, _, by rw [hrun]; exact Outcome.picks_ok _ _, fun a => ⟨(hr a).1, rfl, (hr a).2⟩, fun post => ?_⟩
  rw [interp_alu_ri8 (hv := hv)] <;> exact Iff.rfl

/-- `op r8, imm8` is placeable with its `80 /digit ib` form, whose length does not depend on the
immediate's value. -/
theorem alu_ri8_placeable (A : Alu) (d : Reg .W8) (c : ConstExpr) :
    Placeable (.regular .W64 .W8 (A.kop (.reg d) (.imm c))) := by
  refine ⟨(if 8 ≤ (regNum d).1 ∨ (regNum d).2.1 then 1 else 0) + 3, ?_⟩
  intro _ lower hp
  generalize hval : (fun c : ConstExpr => c.value ⟨lower, lower + Int64.ofNat
    ((if 8 ≤ (regNum d).1 ∨ (regNum d).2.1 then 1 else 0) + 3)⟩) = val at hp ⊢
  obtain ⟨hrows, hscope, -, henc⟩ := (A.encoder .W8) (.reg d) (.imm c) val
  rw [hscope, henc] at hp
  cases hv : val c with
  | none => simp [hv, immOk] at hp
  | some v =>
  have hok : immOk .W8 (some v) = true := by simp_all
  have hi : immFields .W8 v = some (some (leBytes 1 (v.toBitVec.setWidth 8).toNat),
      leBytes 1 (v.toBitVec.setWidth 8).toNat) := by
    unfold immFields; simp only [immOk] at hok
    rw [show (Width.W8 == Width.W64) = false from rfl] at hok ⊢
    simp only [Bool.false_eq_true, ite_false] at hok ⊢
    have h' : -128 ≤ v.toInt ∧ v.toInt < 256 := by simpa [Width.bits] using hok
    simp [guard, h', BitVec.truncate, Width.bytes, Width.bits]
  let r : Row := row .W8 A.op.ri8 [.ofRm (.reg d), .imm (leBytes 1 (v.toBitVec.setWidth 8).toNat)]
  have hrow : r ∈ rows (.regular .W64 .W8 (A.kop (.reg d) (.imm c))) val := by
    simp [hrows, aluRows, hv, hi, isMem, r, show (Width.W8 == Width.W8) = true from rfl]
  obtain ⟨e, he, he', hlen⟩ : ∃ e, r.encode val false = some e ∧ r.encode val true = some e ∧ e.bytes.length =
      (if 8 ≤ (regNum d).1 ∨ (regNum d).2.1 then 1 else 0) + 3 := by
    cases d with
    | low q => cases q <;> simp (config := {decide := true}) [r, Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, Alu.encoding, aluEnc, escOf, Width.beq_eq, Place.ofRm, Place.apply,
        regNum, Reg64.num, Fields.finish, Fields.rex?, List.foldlM, leBytes]
    | _ => simp (config := {decide := true}) [r, Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, Alu.encoding, aluEnc, escOf, Width.beq_eq, Place.ofRm, Place.apply, regNum,
        Fields.finish, Fields.rex?, List.foldlM, leBytes]
  have hmem : e ∈ encodings (.regular .W64 .W8 (A.kop (.reg d) (.imm c))) val := by
    simp only [encodings, List.mem_flatMap]
    exact ⟨r, hrow, by simp [Row.encodings, he, he']⟩
  obtain ⟨ch, hc⟩ := encode_of_mem hmem
  exact ⟨ch, e, hc, hlen⟩

end KrakenSDM.Spec
