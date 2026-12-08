module

public import KrakenSDM.Proofs.Cmpish
import all Kraken.Mem

/-!
# `cmp` and `test`

Soundness and completeness of Kraken's `cmp` and `test` (`Cmpish`), at every width and operand
shape the encoder emits. The step lemmas are stated over any core instruction, so each holds for
both operations; the post-states, the relation and Kraken's side are shared by all shapes.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The state after the spec's flag-only `C` of `x` and `y` at width `w`, ending at `nip`. -/
def cmpPost (C : Cmpish) (w : Width) (x y : BitVec w.bits) (σ : St) (nip : BitVec 64) (a : Bool) : St :=
  let c := σ.rflags.getLsbD 0
  { σ with
    rflags := aluFlags σ.rflags (C.A.res c x y) (C.A.cf c x y) (C.A.af c x y a) (C.A.of c x y)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- Kraken's state after flag-only `C` of `x` and `y` at width `w`. -/
def cmpK (C : Cmpish) (w : Width) (x y : BitVec w.bits) (s : MachineData) (pc : Int64) (a : Bool) : MachineState :=
  let c := s.status.cf
  ⟨{ s with status := StatusFlags.from_result (C.A.res c x y) ⟨C.A.cf c x y, C.A.af c x y a, C.A.of c x y⟩ }, pc⟩

theorem cmp_rel (C : Cmpish) (w : Width) (x y : BitVec w.bits) (s : MachineData) (σ : St) (pc pc' : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (a : Bool) :
    Inv (cmpPost C w x y σ pc.toBitVec a) ∧ Rel (cmpK C w x y s pc a) (cmpPost C w x y σ pc.toBitVec a) := by
  have hc : _ = s.status.cf := hrel.cf
  constructor
  · exact hinv.congr rfl (by simp only [cmpPost, aluFlags]; rw [setStatus_ac])
  · obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
    refine { hrel with flags := ?_, df := ?_, pc := rfl }
    · simp only [cmpK, cmpPost, hc]
      exact flagsOf_aluFlags _ _ _ _ _
    · simp only [cmpPost, aluFlags]; rw [setStatus_df]; exact hdf

/-- What every form does once both operands are read: write `Next_IP`, run the core instruction on
`x` and `y` at width `w`, and finish the step. -/
def cmpTail (I : Int → Bits → Bits → M Unit) (w : Width) (nip : BitVec 64) (x y : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  I (w.bits : Int) x y
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem cmpTail_run (C : Cmpish) (w : Width) (σ : St) (nip : BitVec 64) (x y : BitVec w.bits) :
    ((cmpTail C.instr w nip ⟨w.bits, x⟩ ⟨w.bits, y⟩).run (resetStep σ)).Picks C.A.afU
      fun a => ((), cmpPost C w x y σ nip a) := by
  have h8 : 8 ≤ w.bits := by cases w <;> decide
  simp only [cmpTail, run_bind, run_Next_IP_write, Outcome.bind, C.run _ h8, pick_bind]
  refine Outcome.picks_pick _ fun a => ?_
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's flag-only `C` between registers. -/
theorem interp_cmp_rr [Labels] (C : Cmpish) (w : Width) (d s : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (C.kop (.reg d) (.regOrMem (.reg s)))) st p).All post ↔
    Pick.all C.A.afU (fun a => post (cmpK C w (st.regs.get d) (st.regs.get s) st p.upper a)) := by
  simp only [Kraken.run, Instr.interp, Cmpish.interp, readPair_reg_reg, kpick_all, Effects.All]
  rfl

/-- The spec's `r/m, r` register form (`CMP` `39 /r`, `TEST` `85 /r`) at a wide width, with any
opcode byte: `x` from `ModRM.r/m`, `y` from `ModRM.reg`. -/
theorem CMP_RR_39_run (I : Int → Bits → Bits → M Unit) (w : Width) (d s : Reg64) (σ : St) (h : Inv σ)
    (pc : BitVec 64) (e : Enc) (op : UInt8) (hf : e.fields = rrFields w op s d) (ho : e.operandSize = w.bits) :
    (step (cmpRR_39 I (e.decode pc σ.ds))).run σ =
      (cmpTail I w (pc + BitVec.ofNat 64 e.ipOffset) ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩
        ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [step, cmpRR_39, Enc.decode, Enc.context, hf, rrFields, ho, Option.getD_some, idx_bits]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  simp only [Read_GPR_run, hlma, hcs, run_bind, Outcome.bind, cond_LockPrefix_run, slice_low, Bool.false_eq_true,
    ite_false, cmpTail]
  rfl

/-- The spec's `r, r/m` register form (`CMP` `3B /r`) at a wide width: `x` from `ModRM.reg`, `y` from
`ModRM.r/m`. -/
theorem CMP_RR_3B_run (I : Int → Bits → Bits → M Unit) (w : Width) (d s : Reg64) (σ : St) (h : Inv σ)
    (pc : BitVec 64) (e : Enc) (op : UInt8) (hf : e.fields = rrFields w op d s) (ho : e.operandSize = w.bits) :
    (step (cmpRR_3B I (e.decode pc σ.ds))).run σ =
      (cmpTail I w (pc + BitVec.ofNat 64 e.ipOffset) ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩
        ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [step, cmpRR_3B, Enc.decode, Enc.context, hf, rrFields, ho, Option.getD_some, idx_bits]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  simp only [Read_GPR_run, hlma, hcs, run_bind, Outcome.bind, cond_LockPrefix_run, slice_low, Bool.false_eq_true,
    ite_false, cmpTail]
  rfl

/-- A flag-only operation between wide registers matches the spec, given what its encoder emits:
the `r/m, r` form or the `r, r/m` form, with any opcode byte. -/
theorem cmpish_rr_matches (C : Cmpish) (w : Width) (d s : Reg64)
    (henc : ∀ choice val e, encode (.regular .W64 w (C.kop (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) choice val = some e →
      e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧ ∃ op,
        (e.fields = rrFields w op s d ∧ e.form.run = cmpRR_39 C.instr) ∨
        (e.fields = rrFields w op d s ∧ e.form.run = cmpRR_3B C.instr)) :
    MatchesSDM (.regular .W64 w (C.kop (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨ho, hlen, op, h | h⟩ := henc choice _ e he
  all_goals
    have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
    have hd : (σ.gpr d.fin).setWidth w.bits = s₀.regs.get (.low d w) := by rw [Reg64s.get_low, hrel.gpr]
    have hs : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, hrel.gpr]
    have hr := cmp_rel C w (s₀.regs.get (.low d w)) (s₀.regs.get (.low s w)) s₀ σ p.upper _ hinv hrel
    refine ⟨C.A.afU, _, _, ?_, fun a => ⟨(hr a).1, rfl, (hr a).2⟩, interp_cmp_rr C w _ _ s₀ p⟩
  · rw [Sdm.runAt, h.2, CMP_RR_39_run _ w d s σ hinv _ e op h.1 ho, hu, hd, hs]
    exact cmpTail_run C w σ _ _ _
  · rw [Sdm.runAt, h.2, CMP_RR_3B_run _ w d s σ hinv _ e op h.1 ho, hu, hd, hs]
    exact cmpTail_run C w σ _ _ _

/-- The encoding strings of `cmp`'s forms. -/
theorem cmpEnc : AluOp.cmp.Encodings 0x38 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What `encode` gives for `cmp r, r` at a wide width: `39 /r` or `3B /r`. -/
theorem encode_cmp_rr (w : Width) (hw : Wide w) (d s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.cmp (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) choice val = some e) :
    e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧ ∃ op,
      (e.fields = rrFields w op s d ∧ e.form.run = cmpRR_39 Cmpish.cmp.instr) ∨
      (e.fields = rrFields w op d s ∧ e.form.run = cmpRR_3B Cmpish.cmp.instr) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [((AluInstr.cmp w) _ _ val).1] at hr
  cases w <;> try exact absurd hw id
  all_goals
    simp only [aluRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, cmpEnc.rrv_01,
        aluEnc, escOf, Width.beq_eq, Place.ofReg, Place.ofRm, Place.apply, regNum,
        Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      exact ⟨rfl, by simp <;> omega, 57, Or.inl ⟨by simp (config := {decide := true}) [rrFields], rfl⟩⟩
    · simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, cmpEnc.rrv_03,
        aluEnc, escOf, Width.beq_eq, Place.ofReg, Place.ofRm, Place.apply, regNum,
        Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      exact ⟨rfl, by simp <;> omega, 59, Or.inr ⟨by simp (config := {decide := true}) [rrFields], rfl⟩⟩

/-- Kraken's `cmp r, r` at 16, 32 or 64 bits matches Intel's spec, in both encodings. -/
theorem cmp_rr_matches (w : Width) (hw : Wide w) (d s : Reg64) :
    MatchesSDM (.regular .W64 w (.cmp (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) :=
  cmpish_rr_matches .cmp w d s (encode_cmp_rr w hw d s)

/-- What `encode` gives for `test r, r` at a wide width: `85 /r`, with the second register in
`ModRM.reg`. -/
theorem encode_test_rr (w : Width) (hw : Wide w) (d s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.test (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) choice val = some e) :
    e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧ ∃ op,
      (e.fields = rrFields w op s d ∧ e.form.run = cmpRR_39 Cmpish.test.instr) ∨
      (e.fields = rrFields w op d s ∧ e.form.run = cmpRR_3B Cmpish.test.instr) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  cases w <;> try exact absurd hw id
  all_goals
    simp (config := {decide := true}) only [instr_eqns, testRows, isMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, form_encoding,
      escOf, Width.beq_eq, Place.ofReg, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, List.foldlM] at hm
    subst hm
    exact ⟨rfl, by simp <;> omega, 133, Or.inl ⟨by simp (config := {decide := true}) [rrFields], rfl⟩⟩

/-- Kraken's `test r, r` at 16, 32 or 64 bits matches Intel's spec. -/
theorem test_rr_matches (w : Width) (hw : Wide w) (d s : Reg64) :
    MatchesSDM (.regular .W64 w (.test (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) :=
  cmpish_rr_matches .test w d s (encode_test_rr w hw d s)

-- 8-bit registers

/-- The spec's 8-bit `r/m8, r8` register form (`CMP` `38 /r`, `TEST` `84 /r`): `x` from `ModRM.r/m`
(`d`), `y` from `ModRM.reg` (`s`). -/
theorem CMP_RR8_38_run (I : Int → Bits → Bits → M Unit) (d s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, (regNum s).1 % 8, (regNum d).1 % 8)) (hR : e.fields.rexR = (regNum s).1 / 8)
    (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) :
    (step (cmpRR8_38 I (e.decode pc σ.ds))).run σ =
      (cmpTail I .W8 (pc + BitVec.ofNat 64 e.ipOffset) ⟨8, regs.get d⟩ ⟨8, regs.get s⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  have hsr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum s).1 / 8)) ++ Isa.bv 3 ((regNum s).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some]
  simp only [step, cmpRR8_38, hdr, hsr, rexflag]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind]
  rw [Read_GPR8_run (resetStep σ) hlma hcs s _ hs1 hs2 regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, cmpTail, run_bind]
  rfl

/-- The spec's 8-bit `r8, r/m8` register form (`CMP` `3A /r`): `x` from `ModRM.reg` (`d`), `y` from
`ModRM.r/m` (`s`). -/
theorem CMP_RR8_3A_run (I : Int → Bits → Bits → M Unit) (d s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, (regNum d).1 % 8, (regNum s).1 % 8)) (hR : e.fields.rexR = (regNum d).1 / 8)
    (hB : e.fields.rexB = (regNum s).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) :
    (step (cmpRR8_3A I (e.decode pc σ.ds))).run σ =
      (cmpTail I .W8 (pc + BitVec.ofNat 64 e.ipOffset) ⟨8, regs.get d⟩ ⟨8, regs.get s⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum s).1 / 8)) ++ Isa.bv 3 ((regNum s).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  simp only [step, cmpRR8_3A, hdr, hsr, rexflag]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind]
  rw [Read_GPR8_run (resetStep σ) hlma hcs s _ hs1 hs2 regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, cmpTail, run_bind]
  rfl

/-- What an 8-bit register pair's encoding must give: the REX facts both registers need, and the
`r/m8, r8` or `r8, r/m8` form with matching ModRM and REX fields. -/
def RR8Enc (C : Cmpish) (d s : Reg .W8) (e : Enc) : Prop :=
  e.bytes.length = e.ipOffset ∧
    ((regNum d).2.1 → e.rex = true) ∧ ((regNum d).2.2 → e.rex = false) ∧
    ((regNum s).2.1 → e.rex = true) ∧ ((regNum s).2.2 → e.rex = false) ∧
    ((e.form.run = cmpRR8_38 C.instr ∧ e.fields.modrm = some (3, (regNum s).1 % 8, (regNum d).1 % 8) ∧
        e.fields.rexR = (regNum s).1 / 8 ∧ e.fields.rexB = (regNum d).1 / 8) ∨
     (e.form.run = cmpRR8_3A C.instr ∧ e.fields.modrm = some (3, (regNum d).1 % 8, (regNum s).1 % 8) ∧
        e.fields.rexR = (regNum d).1 / 8 ∧ e.fields.rexB = (regNum s).1 / 8))

/-- A flag-only operation between 8-bit registers matches the spec, given what its encoder emits. -/
theorem cmpish_rr8_matches (C : Cmpish) (d s : Reg .W8)
    (henc : ∀ choice val e, encode (.regular .W64 .W8 (C.kop (.reg d) (.regOrMem (.reg s)))) choice val = some e →
      RR8Enc C d s e) :
    MatchesSDM (.regular .W64 .W8 (C.kop (.reg d) (.regOrMem (.reg s)))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hlen, hd1, hd2, hs1, hs2, h | h⟩ := henc choice _ e he
  all_goals
    have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
    have hr := cmp_rel C .W8 (s₀.regs.get d) (s₀.regs.get s) s₀ σ p.upper _ hinv hrel
    refine ⟨C.A.afU, _, _, ?_, fun a => ⟨(hr a).1, rfl, (hr a).2⟩, interp_cmp_rr C .W8 _ _ s₀ p⟩
    obtain ⟨hf, hrm, hR, hB⟩ := h
  · rw [Sdm.runAt, hf, CMP_RR8_38_run _ d s σ hinv s₀.regs hrel.gpr _ e hrm hR hB hd1 hd2 hs1 hs2, hu]
    exact cmpTail_run C .W8 σ _ _ _
  · rw [Sdm.runAt, hf, CMP_RR8_3A_run _ d s σ hinv s₀.regs hrel.gpr _ e hrm hR hB hd1 hd2 hs1 hs2, hu]
    exact cmpTail_run C .W8 σ _ _ _

theorem encode_cmp_rr8 (d s : Reg .W8) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (.cmp (.reg d) (.regOrMem (.reg s)))) choice val = some e) :
    RR8Enc .cmp d s e := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [((AluInstr.cmp .W8) _ _ val).1] at hr
  simp only [aluRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
  · simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, cmpEnc.rr8_00,
      cmpEnc.rr8_02, aluEnc, escOf, Width.beq_eq, Place.ofReg, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
      Fields.finish, pure, decide_true, decide_false, ite_true, ite_false, Bool.false_or,
      Bool.false_and, reduceCtorEq, List.nil_append, Option.getD_some] at hm
    split at hm
    · simp at hm
    · rename_i x hx
      simp only [Option.some.injEq] at hm
      subst hm
      obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
      simp only [RR8Enc, Enc.rex]
      rw [hx]; simp only [Option.getD_some]
      refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (intro hh; first | exact h1 (by simp [hh]) | exact h4 (by simp [hh]))
        | (refine Or.inl ⟨?_, by simp, by simp, by simp⟩; rfl)
        | (refine Or.inr ⟨?_, by simp, by simp, by simp⟩; rfl)

/-- Kraken's 8-bit `cmp r8, r8` matches Intel's spec, for every pair of 8-bit registers an assembler
accepts, in both encodings. -/
theorem cmp_rr8_matches (d s : Reg .W8) : MatchesSDM (.regular .W64 .W8 (.cmp (.reg d) (.regOrMem (.reg s)))) :=
  cmpish_rr8_matches .cmp d s (encode_cmp_rr8 d s)

theorem encode_test_rr8 (d s : Reg .W8) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (.test (.reg d) (.regOrMem (.reg s)))) choice val = some e) :
    RR8Enc .test d s e := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp (config := {decide := true}) only [instr_eqns, testRows, isMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, form_encoding,
    escOf, Width.beq_eq, Place.ofReg, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
    Fields.finish, pure, decide_true, decide_false, ite_false, Bool.false_or,
    Bool.false_and, reduceCtorEq, List.nil_append, Option.getD_some] at hm
  split at hm
  · simp at hm
  · rename_i x hx
    simp only [Option.some.injEq] at hm
    subst hm
    obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
    simp only [RR8Enc, Enc.rex]
    rw [hx]; simp only [Option.getD_some]
    refine ⟨by simp, ?_, ?_, ?_, ?_, Or.inl ⟨rfl, by simp, by simp, by simp⟩⟩
    all_goals (intro hh; first | exact h1 (by simp [hh]) | exact h4 (by simp [hh]))

/-- Kraken's 8-bit `test r8, r8` matches Intel's spec, for every pair of 8-bit registers an assembler
accepts. -/
theorem test_rr8_matches (d s : Reg .W8) : MatchesSDM (.regular .W64 .W8 (.test (.reg d) (.regOrMem (.reg s)))) :=
  cmpish_rr8_matches .test d s (encode_test_rr8 d s)

-- A memory operand and a register

/-- The rows of `op` at address size `aw` (`AddrW`): `rs`, the rows at 64 bits, with a `67` at 32. -/
theorem rows_aw {aw : Width} (haw : AddrW aw) (w : Width) (op : Operation w) (m : Option AddrExpr) (rs : List Row)
    (val : Val) (h32 : rows (.regular .W32 w op) val = rows32 m rs) (h64 : rows (.regular .W64 w op) val = rs)
    (hvex : op.vex = false) (r : Row) (hr : r ∈ rows (.regular aw w op) val) : r ∈ rs.map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [h32] at hr
    unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · have hok := rows_ok64_regular w op val hvex r hr
    rw [h64] at hr
    exact List.mem_map.mpr ⟨r, hr, Row.withAsz_false_of_ok hok⟩

/-- `cmp`'s rows at address size `aw`: `aluRows`, with a `67` at 32. -/
theorem cmp_rows_aw {aw : Width} (haw : AddrW aw) (w : Width) (a : RegOrMem w) (b : Operand w) (val : Val) (r : Row)
    (hr : r ∈ rows (.regular aw w (.cmp a b)) val) : r ∈ (aluRows .cmp val w a b).map (·.withAsz (aw == .W32)) :=
  rows_aw haw w _ (memOf? a b) _ val rfl rfl rfl r hr

/-- `test`'s rows at address size `aw`: `testRows`, with a `67` at 32. -/
theorem test_rows_aw {aw : Width} (haw : AddrW aw) (w : Width) (a : RegOrMem w) (b : Operand w) (val : Val) (r : Row)
    (hr : r ∈ rows (.regular aw w (.test a b)) val) : r ∈ (testRows val w a b).map (·.withAsz (aw == .W32)) :=
  rows_aw haw w _ (memOf? a b) _ val rfl rfl rfl r hr

/-- Kraken's flag-only `C` of memory and a register. -/
theorem interp_cmp_mr [Labels] (C : Cmpish) (aw : Width) (w : Width) (m : AddrExpr) (r : Reg w) (st : MachineData)
    (p : Std.Rco Int64) (d : Int64) (hd : m.disp.value p = some d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (C.kop (.mem m) (.regOrMem (.reg r)))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      Pick.all C.A.afU (fun a => post (cmpK C w (BitVec.ofInt w.bits i) (st.regs.get r) st p.upper a)) := by
  simp only [Kraken.run, Instr.interp, Cmpish.interp, readPair, Operand.interp, RegOrMem.interp, MachineData.load,
    Effects.All, ite_true]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes with
  | none => simp [Effects.All]
  | some i => simp only [Effects.All, kpick_all, Option.some.injEq, exists_eq_left']; rfl

/-- Kraken's flag-only `C` of a register and memory. -/
theorem interp_cmp_rm [Labels] (C : Cmpish) (aw : Width) (w : Width) (r : Reg w) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (d : Int64) (hd : m.disp.value p = some d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (C.kop (.reg r) (.regOrMem (.mem m)))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      Pick.all C.A.afU (fun a => post (cmpK C w (st.regs.get r) (BitVec.ofInt w.bits i) st p.upper a)) := by
  simp only [Kraken.run, Instr.interp, Cmpish.interp, readPair, Operand.interp, RegOrMem.interp, MachineData.load,
    Effects.All, ite_true]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes with
  | none => simp [Effects.All]
  | some i => simp only [Effects.All, kpick_all, Option.some.injEq, exists_eq_left']; rfl

/-- `MemStep` for a form that reads memory at `A`, in segment `seg`, and then runs `cmpTail` on
`x v` and `y v` for the loaded value `v`, where Kraken's side ends in `cmpK` of the same values. -/
theorem cmp_memStep [Labels] (C : Cmpish) {i : Instr} {e : Enc} {s : MachineData} {p : Std.Rco Int64} {σ : St}
    (hinv : Inv σ) (hrel : Rel ⟨s, p.lower⟩ σ) (w : Width) (seg : Segment) (hseg : NullData seg) (A : BitVec 64)
    (tail : Bits → M Unit) (x y : Int → BitVec w.bits)
    (hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ (w.bits : Int)).run (resetStep σ)).bind fun r => (tail r.1).run r.2)
    (htail : ∀ v, tail ⟨w.bits, BitVec.ofInt w.bits v⟩ = cmpTail C.instr w p.upper.toBitVec ⟨w.bits, x v⟩ ⟨w.bits, y v⟩)
    (hK : ∀ post, (Kraken.run i s p).All post ↔
      ∃ v, Mem.loadInt s.dmem A w.bytes = some v ∧ Pick.all C.A.afU (fun a => post (cmpK C w (x v) (y v) s p.upper a))) :
    MemStepA i e s p σ :=
  MemStepG.ofPicks ⟨_, w, seg, A, _, tail, C.A.afU, _, _, Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    hrun, hK, fun v _ =>
    have hr := cmp_rel C w (x v) (y v) s σ p.upper _ hinv hrel
    ⟨by rw [htail]; exact cmpTail_run C w σ _ _ _, fun a => ⟨(hr a).1, rfl, (hr a).2⟩⟩⟩

/-- What the encoder gives for a row with memory in `ModRM.r/m` and register number `g` in
`ModRM.reg`, as `encode_alu_mr` states it, with the form's code `f`. -/
def MemEnc (aw : Width) (f : Decode → M Unit) (w : Width) (m : AddrExpr) (g : Nat) (val : Val) (e : Enc) : Prop :=
  e.form.run = f ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, g % 8, rm) ∧ e.fields.rexR = g / 8 ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15

/-- The spec's `m, r` form (`CMP` `39 /r`, `TEST` `85 /r`) at a wide width, up to the memory read:
`x` from memory, `y` from `ModRM.reg`. -/
theorem CMP_MR_step (I : Int → Bits → Bits → M Unit) (w : Width) (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (md rm : Nat) (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hrexR : e.fields.rexR = s.num / 8)
    (ho : e.operandSize = w.bits) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (cmpMR I (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (cmpTail I w nip r.1 ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_os : (e.decodeA pc σ.ds).operand_size = w.bits := by simp [Enc.decodeA, Enc.decode, ho]
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx s := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, cmpMR, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, slice_low, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, Outcome.bind_assoc,
    cmpTail, run_bind]
  rfl

/-- The spec's `r, m` form (`CMP` `3B /r`) at a wide width, up to the memory read: `x` from
`ModRM.reg`, `y` from memory. -/
theorem CMP_RM_step (I : Int → Bits → Bits → M Unit) (w : Width) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (md rm : Nat) (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    (ho : e.operandSize = w.bits) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (cmpRM I (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (cmpTail I w nip ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_os : (e.decodeA pc σ.ds).operand_size = w.bits := by simp [Enc.decodeA, Enc.decode, ho]
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, cmpRM, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, slice_low, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, Outcome.bind_assoc,
    cmpTail, run_bind]
  rfl

/-- The spec's 8-bit `m8, r8` form (`CMP` `38 /r`, `TEST` `84 /r`), up to the memory read. -/
theorem CMP_MR8_step (I : Int → Bits → Bits → M Unit) (s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, (regNum s).1 % 8, rm)) (hrexR : e.fields.rexR = (regNum s).1 / 8)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (cmpMR8 I (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8.bits : Nat) : Int)).run (resetStep σ)).bind fun r =>
          (cmpTail I .W8 nip r.1 ⟨8, regs.get s⟩).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum s).1 / 8)) ++ Isa.bv 3 ((regNum s).1 % 8) := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hg' : ∀ q : Reg64, (resetStep σ).gpr q.fin = regs.get64 q := hg
  simp only [step, cmpMR8, hd_as, hd_mod, hd_rm, hd_ip, hd_reg, rexflagA]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [Read_GPR8_run (resetStep σ) hlma hcs s _ hs1 hs2 regs hg']
  simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, Outcome.bind_assoc,
    cmpTail, run_bind]
  rfl

/-- The spec's 8-bit `r8, m8` form (`CMP` `3A /r`), up to the memory read. -/
theorem CMP_RM8_step (I : Int → Bits → Bits → M Unit) (d : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, (regNum d).1 % 8, rm)) (hrexR : e.fields.rexR = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (cmpRM8 I (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8.bits : Nat) : Int)).run (resetStep σ)).bind fun r =>
          (cmpTail I .W8 nip ⟨8, regs.get d⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hg' : ∀ q : Reg64, (resetStep σ).gpr q.fin = regs.get64 q := hg
  simp only [step, cmpRM8, hd_as, hd_mod, hd_rm, hd_ip, hd_reg, rexflagA]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg']
  simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, Outcome.bind_assoc,
    cmpTail, run_bind]
  rfl

/-- A flag-only `i` whose encoder emits the wide `m, r` form matches the spec, given Kraken's side
in terms of the loaded value and register `s`. -/
theorem cmpish_mr_matches (C : Cmpish) (i : Instr) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (s : Reg64)
    (henc : ∀ [Labels] (p : Std.Rco Int64) choice e, encode i choice (·.value p) = some e →
      MemEnc aw (cmpMR C.instr) w m s.num (·.value p) e)
    (hK : ∀ [Labels] (st : MachineData) (p : Std.Rco Int64) d, m.disp.value p = some d → ∀ post,
      (Kraken.run i st p).All post ↔ ∃ v, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some v ∧
        Pick.all C.A.afU fun a => post (cmpK C w (BitVec.ofInt w.bits v) (st.regs.get (.low s w)) st p.upper a))
    (hi : i.legacy = true := by addr64_tac) :
    MatchesSDM i := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ := henc p choice e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail (by rw [memFieldsN_one]; exact hm) hB hX aw haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hs⟩ := CMP_MR_step C.instr w s σ hinv p.lower.toBitVec e _ _ hrm hR ho _ _ haw hasz hEA
  have ha : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, hrel.gpr]
  rw [ha] at hs
  exact cmp_memStep C hinv hrel w seg hseg _
    (fun v => cmpTail C.instr w p.upper.toBitVec v ⟨w.bits, s₀.regs.get (.low s w)⟩)
    (fun v => BitVec.ofInt w.bits v) (fun _ => s₀.regs.get (.low s w))
    (by rw [Sdm.runAtA, hform]; exact hs) (fun _ => rfl) (hK s₀ p d hd)

/-- A flag-only `i` whose encoder emits the wide `r, m` form matches the spec. -/
theorem cmpish_rm_matches (C : Cmpish) (i : Instr) {aw : Width} (haw : AddrW aw) (w : Width) (dr : Reg64) (m : AddrExpr)
    (henc : ∀ [Labels] (p : Std.Rco Int64) choice e, encode i choice (·.value p) = some e →
      MemEnc aw (cmpRM C.instr) w m dr.num (·.value p) e)
    (hK : ∀ [Labels] (st : MachineData) (p : Std.Rco Int64) d, m.disp.value p = some d → ∀ post,
      (Kraken.run i st p).All post ↔ ∃ v, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some v ∧
        Pick.all C.A.afU fun a => post (cmpK C w (st.regs.get (.low dr w)) (BitVec.ofInt w.bits v) st p.upper a))
    (hi : i.legacy = true := by addr64_tac) :
    MatchesSDM i := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ := henc p choice e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail (by rw [memFieldsN_one]; exact hm) hB hX aw haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hs⟩ := CMP_RM_step C.instr w dr σ hinv p.lower.toBitVec e _ _ hrm hR ho _ _ haw hasz hEA
  have ha : (σ.gpr dr.fin).setWidth w.bits = s₀.regs.get (.low dr w) := by rw [Reg64s.get_low, hrel.gpr]
  rw [ha] at hs
  exact cmp_memStep C hinv hrel w seg hseg _ _ (fun _ => s₀.regs.get (.low dr w)) (fun v => BitVec.ofInt w.bits v)
    (by rw [Sdm.runAtA, hform]; exact hs) (fun _ => rfl) (hK s₀ p d hd)

/-- A flag-only `i` whose encoder emits the 8-bit `m8, r8` form matches the spec. -/
theorem cmpish_mr8_matches (C : Cmpish) (i : Instr) {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : Reg .W8)
    (henc : ∀ [Labels] (p : Std.Rco Int64) choice e, encode i choice (·.value p) = some e →
      ((regNum s).2.1 → e.rex = true) ∧ ((regNum s).2.2 → e.rex = false) ∧
      MemEnc aw (cmpMR8 C.instr) .W8 m (regNum s).1 (·.value p) e)
    (hK : ∀ [Labels] (st : MachineData) (p : Std.Rco Int64) d, m.disp.value p = some d → ∀ post,
      (Kraken.run i st p).All post ↔ ∃ v, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) 1 = some v ∧
        Pick.all C.A.afU fun a => post (cmpK C .W8 (BitVec.ofInt 8 v) (st.regs.get s) st p.upper a))
    (hi : i.legacy = true := by addr64_tac) :
    MatchesSDM i := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨hs1, hs2, hform, -, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ := henc p choice e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail (by rw [memFieldsN_one]; exact hm) hB hX aw haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hs⟩ := CMP_MR8_step C.instr s σ hinv s₀.regs hrel.gpr p.lower.toBitVec e _ _ hrm hR hs1 hs2 _ _ haw hasz hEA
  exact cmp_memStep C hinv hrel .W8 seg hseg _ (fun v => cmpTail C.instr .W8 p.upper.toBitVec v ⟨8, s₀.regs.get s⟩)
    (fun v => BitVec.ofInt 8 v) (fun _ => s₀.regs.get s)
    (by rw [Sdm.runAtA, hform]; exact hs) (fun _ => rfl) (hK s₀ p d hd)

/-- A flag-only `i` whose encoder emits the 8-bit `r8, m8` form matches the spec. -/
theorem cmpish_rm8_matches (C : Cmpish) (i : Instr) {aw : Width} (haw : AddrW aw) (dr : Reg .W8) (m : AddrExpr)
    (henc : ∀ [Labels] (p : Std.Rco Int64) choice e, encode i choice (·.value p) = some e →
      ((regNum dr).2.1 → e.rex = true) ∧ ((regNum dr).2.2 → e.rex = false) ∧
      MemEnc aw (cmpRM8 C.instr) .W8 m (regNum dr).1 (·.value p) e)
    (hK : ∀ [Labels] (st : MachineData) (p : Std.Rco Int64) d, m.disp.value p = some d → ∀ post,
      (Kraken.run i st p).All post ↔ ∃ v, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) 1 = some v ∧
        Pick.all C.A.afU fun a => post (cmpK C .W8 (st.regs.get dr) (BitVec.ofInt 8 v) st p.upper a))
    (hi : i.legacy = true := by addr64_tac) :
    MatchesSDM i := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨hd1, hd2, hform, -, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ := henc p choice e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail (by rw [memFieldsN_one]; exact hm) hB hX aw haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hs⟩ := CMP_RM8_step C.instr dr σ hinv s₀.regs hrel.gpr p.lower.toBitVec e _ _ hrm hR hd1 hd2 _ _ haw hasz hEA
  exact cmp_memStep C hinv hrel .W8 seg hseg _ _ (fun _ => s₀.regs.get dr) (fun v => BitVec.ofInt 8 v)
    (by rw [Sdm.runAtA, hform]; exact hs) (fun _ => rfl) (hK s₀ p d hd)

theorem encode_cmp_mr {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.cmp (.mem m) (.regOrMem (.reg (.low s w))))) choice val = some e) :
    MemEnc aw (cmpMR Cmpish.cmp.instr) w m s.num val e := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := cmp_rows_aw haw _ _ _ val r hr
  unfold MemEnc
  generalize (aw == .W32) = a at hr ⊢
  simp only [aluRows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low s w)) m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, h8, FormName.digits, cmpEnc.mrv, aluEnc], rfl⟩) e he
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  have hform : e.form = AluOp.cmp.mrv := by simp [hf, Row.withAsz, row, formRow, h8]
  refine ⟨by rw [hform]; rfl, ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl], by simp [hfl], by simp [hfl],
    by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id | simp [Row.withAsz, row, formRow, cmpEnc.mrv, aluEnc, FormEncoding.sizeFor, Width.beq_eq]

theorem encode_cmp_rm {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (dr : Reg64) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.cmp (.reg (.low dr w)) (.regOrMem (.mem m)))) choice val = some e) :
    MemEnc aw (cmpRM Cmpish.cmp.instr) w m dr.num val e := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := cmp_rows_aw haw _ _ _ val r hr
  unfold MemEnc
  generalize (aw == .W32) = a at hr ⊢
  simp only [aluRows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low dr w)) m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, h8, FormName.digits, cmpEnc.rmv, aluEnc], rfl⟩) e he
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  have hform : e.form = AluOp.cmp.rmv := by simp [hf, Row.withAsz, row, formRow, h8]
  refine ⟨by rw [hform]; rfl, ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl], by simp [hfl], by simp [hfl],
    by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id | simp [Row.withAsz, row, formRow, cmpEnc.rmv, aluEnc, FormEncoding.sizeFor, Width.beq_eq]

theorem encode_cmp_mr8 {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : Reg .W8) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw .W8 (.cmp (.mem m) (.regOrMem (.reg s)))) choice val = some e) :
    ((regNum s).2.1 → e.rex = true) ∧ ((regNum s).2.2 → e.rex = false) ∧
      MemEnc aw (cmpMR8 Cmpish.cmp.instr) .W8 m (regNum s).1 val e := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := cmp_rows_aw haw _ _ _ val r hr
  unfold MemEnc
  generalize (aw == .W32) = a at hr ⊢
  simp only [aluRows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  have h8 : (Width.W8 == .W8) = true := rfl
  obtain ⟨hf, ho, ⟨y, hy⟩, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg s) m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, h8, FormName.digits, cmpEnc.mr8, aluEnc], rfl⟩) e he
  obtain ⟨h1, h2⟩ := Enc.rex_of_fields e y hy
  simp only [hfl, Place.regBits_ofReg] at h1 h2
  have hform : e.form = AluOp.cmp.mr8 := by simp [hf, Row.withAsz, row, formRow, h8]
  refine ⟨h1, h2, by rw [hform]; rfl, ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl], by simp [hfl], by simp [hfl],
    by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; simp [Row.withAsz, row, formRow, cmpEnc.mr8, aluEnc, FormEncoding.sizeFor, Width.beq_eq]

theorem encode_cmp_rm8 {aw : Width} (haw : AddrW aw) (dr : Reg .W8) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw .W8 (.cmp (.reg dr) (.regOrMem (.mem m)))) choice val = some e) :
    ((regNum dr).2.1 → e.rex = true) ∧ ((regNum dr).2.2 → e.rex = false) ∧
      MemEnc aw (cmpRM8 Cmpish.cmp.instr) .W8 m (regNum dr).1 val e := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := cmp_rows_aw haw _ _ _ val r hr
  unfold MemEnc
  generalize (aw == .W32) = a at hr ⊢
  simp only [aluRows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  have h8 : (Width.W8 == .W8) = true := rfl
  obtain ⟨hf, ho, ⟨y, hy⟩, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg dr) m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, h8, FormName.digits, cmpEnc.rm8, aluEnc], rfl⟩) e he
  obtain ⟨h1, h2⟩ := Enc.rex_of_fields e y hy
  simp only [hfl, Place.regBits_ofReg] at h1 h2
  have hform : e.form = AluOp.cmp.rm8 := by simp [hf, Row.withAsz, row, formRow, h8]
  refine ⟨h1, h2, by rw [hform]; rfl, ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl], by simp [hfl], by simp [hfl],
    by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; simp [Row.withAsz, row, formRow, cmpEnc.rm8, aluEnc, FormEncoding.sizeFor, Width.beq_eq]

/-- Kraken's `cmp m, r` at 16, 32 or 64 bits matches Intel's spec, for every memory operand an
assembler accepts. -/
theorem cmp_mr_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (s : Reg64) :
    MatchesSDM (.regular aw w (.cmp (.mem m) (.regOrMem (.reg (.low s w))))) :=
  cmpish_mr_matches .cmp _ haw w m s (fun _ _ _ he => encode_cmp_mr haw w hw m s _ _ _ he)
    (fun st p d hd => interp_cmp_mr .cmp aw w m _ st p d hd)

/-- Kraken's `cmp r, m` at 16, 32 or 64 bits matches Intel's spec. -/
theorem cmp_rm_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (dr : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.cmp (.reg (.low dr w)) (.regOrMem (.mem m)))) :=
  cmpish_rm_matches .cmp _ haw w dr m (fun _ _ _ he => encode_cmp_rm haw w hw dr m _ _ _ he)
    (fun st p d hd => interp_cmp_rm .cmp aw w _ m st p d hd)

/-- Kraken's 8-bit `cmp m, r8` matches Intel's spec. -/
theorem cmp_mr8_matches {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : Reg .W8) :
    MatchesSDM (.regular aw .W8 (.cmp (.mem m) (.regOrMem (.reg s)))) :=
  cmpish_mr8_matches .cmp _ haw m s (fun _ _ _ he => encode_cmp_mr8 haw m s _ _ _ he)
    (fun st p d hd => interp_cmp_mr .cmp aw .W8 m s st p d hd)

/-- Kraken's 8-bit `cmp r8, m` matches Intel's spec. -/
theorem cmp_rm8_matches {aw : Width} (haw : AddrW aw) (dr : Reg .W8) (m : AddrExpr) :
    MatchesSDM (.regular aw .W8 (.cmp (.reg dr) (.regOrMem (.mem m)))) :=
  cmpish_rm8_matches .cmp _ haw dr m (fun _ _ _ he => encode_cmp_rm8 haw dr m _ _ _ he)
    (fun st p d hd => interp_cmp_rm .cmp aw .W8 dr m st p d hd)

/-- `test`'s memory form at a wide width, `85 /r`: the encoder emits it for `test m, r` and, with the
operands swapped, for `test r, m`. -/
theorem encode_test_mem (w : Width) (hw : Wide w) (m : AddrExpr) (s : Reg64) (i : Instr)
    {aw : Width}
    (hrows : ∀ val, ∀ r ∈ rows i val, r ∈ [row w .TEST_MEMv_GPRv [.ofReg (Reg.low s w), .ofRm (RegOrMem.mem (w := w) m)]].map (·.withAsz (aw == .W32)))
    (choice : Nat) (val : Val) (e : Enc) (he : encode i choice val = some e) :
    MemEnc aw (cmpMR Cmpish.test.instr) w m s.num val e := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := hrows val r hr
  unfold MemEnc
  generalize (aw == .W32) = a at hr ⊢
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low s w)) m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩) e he
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  have hform : e.form = .TEST_MEMv_GPRv := by simp [hf, Row.withAsz, row, formRow]
  refine ⟨by rw [hform]; rfl, ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl], by simp [hfl], by simp [hfl],
    by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id | simp [Row.withAsz, row, formRow, form_encoding, FormEncoding.sizeFor, Width.beq_eq]

/-- `test`'s 8-bit memory form, `84 /r`, for `test m, r8` and `test r8, m`. -/
theorem encode_test_mem8 (m : AddrExpr) (s : Reg .W8) (i : Instr)
    {aw : Width}
    (hrows : ∀ val, ∀ r ∈ rows i val, r ∈ [row .W8 .TEST_MEMb_GPR8 [.ofReg s, .ofRm (RegOrMem.mem (w := .W8) m)]].map (·.withAsz (aw == .W32)))
    (choice : Nat) (val : Val) (e : Enc) (he : encode i choice val = some e) :
    ((regNum s).2.1 → e.rex = true) ∧ ((regNum s).2.2 → e.rex = false) ∧
      MemEnc aw (cmpMR8 Cmpish.test.instr) .W8 m (regNum s).1 val e := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := hrows val r hr
  unfold MemEnc
  generalize (aw == .W32) = a at hr ⊢
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  obtain ⟨hf, ho, ⟨y, hy⟩, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg s) m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩) e he
  obtain ⟨h1, h2⟩ := Enc.rex_of_fields e y hy
  simp only [hfl, Place.regBits_ofReg] at h1 h2
  have hform : e.form = .TEST_MEMb_GPR8 := by simp [hf, Row.withAsz, row, formRow]
  refine ⟨h1, h2, by rw [hform]; rfl, ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl], by simp [hfl], by simp [hfl],
    by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; simp [Row.withAsz, row, formRow, form_encoding, FormEncoding.sizeFor, Width.beq_eq]

/-- `test`'s flags are symmetric in its operands. -/
theorem cmpK_test_comm (w : Width) (x y : BitVec w.bits) (s : MachineData) (pc : Int64) (a : Bool) :
    cmpK .test w x y s pc a = cmpK .test w y x s pc a := by
  simp only [cmpK, Cmpish.test, Alu.and, BitVec.and_comm]

/-- Kraken's `test m, r` at 16, 32 or 64 bits matches Intel's spec, for every memory operand an
assembler accepts. -/
theorem test_mr_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (s : Reg64) :
    MatchesSDM (.regular aw w (.test (.mem m) (.regOrMem (.reg (.low s w))))) :=
  cmpish_mr_matches .test _ haw w m s
    (fun _ _ _ he => encode_test_mem w hw m s _ (fun val r hr => by
      have h := test_rows_aw haw w _ _ val r hr; cases w <;> first | exact absurd hw id | exact h) _ _ _ he)
    (fun st p d hd => interp_cmp_mr .test aw w m _ st p d hd)

/-- Kraken's `test r, m` at 16, 32 or 64 bits matches Intel's spec: the encoder swaps the operands
into `test m, r`, whose flags are the same. -/
theorem test_rm_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (s : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.test (.reg (.low s w)) (.regOrMem (.mem m)))) :=
  cmpish_mr_matches .test _ haw w m s
    (fun _ _ _ he => encode_test_mem w hw m s _ (fun val r hr => by
      have h := test_rows_aw haw w _ _ val r hr; cases w <;> first | exact absurd hw id | exact h) _ _ _ he)
    (fun st p d hd post => by
      refine (interp_cmp_rm .test aw w (.low s w) m st p d hd post).trans ?_
      exact exists_congr fun _ => and_congr_right fun _ => Pick.all_congr fun _ => by rw [cmpK_test_comm])

/-- Kraken's 8-bit `test m, r8` matches Intel's spec. -/
theorem test_mr8_matches {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : Reg .W8) :
    MatchesSDM (.regular aw .W8 (.test (.mem m) (.regOrMem (.reg s)))) :=
  cmpish_mr8_matches .test _ haw m s (fun _ _ _ he => encode_test_mem8 m s _ (fun val r hr => test_rows_aw haw .W8 _ _ val r hr) _ _ _ he)
    (fun st p d hd => interp_cmp_mr .test aw .W8 m s st p d hd)

/-- Kraken's 8-bit `test r8, m` matches Intel's spec, through the swapped `test m, r8`. -/
theorem test_rm8_matches {aw : Width} (haw : AddrW aw) (s : Reg .W8) (m : AddrExpr) :
    MatchesSDM (.regular aw .W8 (.test (.reg s) (.regOrMem (.mem m)))) :=
  cmpish_mr8_matches .test _ haw m s (fun _ _ _ he => encode_test_mem8 m s _ (fun val r hr => test_rows_aw haw .W8 _ _ val r hr) _ _ _ he)
    (fun st p d hd post => by
      refine (interp_cmp_rm .test aw .W8 s m st p d hd post).trans ?_
      exact exists_congr fun _ => and_congr_right fun _ => Pick.all_congr fun _ => by rw [cmpK_test_comm])

-- Immediates

/-- `DetStep` for a form that runs `cmpTail` on `x` and `y`, where Kraken's side ends in `cmpK` of the
same values. -/
theorem cmp_detStep [Labels] (C : Cmpish) {i : Instr} {e : Enc} {s : MachineData} {p : Std.Rco Int64} {σ : St}
    (hinv : Inv σ) (hrel : Rel ⟨s, p.lower⟩ σ) (w : Width) (x y : BitVec w.bits)
    (hrun : Sdm.runAt e p.lower.toBitVec σ =
      (cmpTail C.instr w p.upper.toBitVec ⟨w.bits, x⟩ ⟨w.bits, y⟩).run (resetStep σ))
    (hK : ∀ post, (Kraken.run i s p).All post ↔ Pick.all C.A.afU (fun a => post (cmpK C w x y s p.upper a))) :
    DetStep i e s p σ :=
  have hr := cmp_rel C w x y s σ p.upper _ hinv hrel
  ⟨C.A.afU, _, _, by rw [hrun]; exact cmpTail_run C w σ _ _ _, fun a => ⟨(hr a).1, rfl, (hr a).2⟩, hK⟩

/-- Kraken's flag-only `C` of a register and a constant. -/
theorem interp_cmp_ri [Labels] (C : Cmpish) (w : Width) (r : Reg w) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (C.kop (.reg r) (.imm c))) st p).All post ↔
    Pick.all C.A.afU (fun a => post (cmpK C w (st.regs.get r) (v.toBitVec.truncate w.bits) st p.upper a)) := by
  rw [← interp!_of_value hv]
  simp only [Kraken.run, Instr.interp, Cmpish.interp, readPair_reg_imm, Effects.All]
  simp only [kpick_all, Effects.All]
  rfl

/-- The spec's `r/m, imm8` register form (`CMP` `83 /7 ib`) at a wide width, with any `/digit`. -/
theorem CMP_RIb_run (I : Int → Bits → Bits → M Unit) (w : Width) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (g : Nat) (hrm : e.fields.modrm = some (3, g, d.num % 8)) (hb : e.fields.rexB = d.num / 8)
    (ho : e.operandSize = w.bits) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (cmpRIb I (e.decode pc σ.ds))).run σ =
      (cmpTail I w (pc + BitVec.ofNat 64 e.ipOffset + 1#64) ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩
        ⟨w.bits, x.signExtend w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hb, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  simp only [step, cmpRIb, hd, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, hfetch, cond_LockPrefix_run, slice_low]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  simp only [hlock, Bool.false_eq_true, ite_false, hip, hx, cmpTail, run_bind]
  rfl

/-- The spec's `r/m, imm` register form (`CMP` `81 /7 iz`, `TEST` `F7 /0 iz`) at a wide width. -/
theorem CMP_RIz_run (I : Int → Bits → Bits → M Unit) (w : Width) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (g : Nat) (hrm : e.fields.modrm = some (3, g, d.num % 8)) (hb : e.fields.rexB = d.num / 8)
    (ho : e.operandSize = w.bits) (m : Nat) (x : BitVec m)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip (Isa.Min w.bits 32)).run (resetStep σ) = .ok (⟨m, x⟩, resetStep σ)) :
    (step (cmpRIz I (e.decode pc σ.ds))).run σ =
      (cmpTail I w (pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8))
        ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩ ⟨w.bits, x.signExtend w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hb, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  simp only [step, cmpRIz, hd, hos]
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
  simp only [hlock, Bool.false_eq_true, ite_false, hx, run_bind, run_lift_ok, hdiv, Outcome.bind, hip, cmpTail]
  rfl

/-- The spec's accumulator form (`CMP` `3D iz`) at a wide width. -/
theorem CMP_AX_run (I : Int → Bits → Bits → M Unit) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc)
    (ho : e.operandSize = w.bits) (m : Nat) (x : BitVec m)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip (Isa.Min w.bits 32)).run (resetStep σ) = .ok (⟨m, x⟩, resetStep σ)) :
    (step (cmpAX I (e.decode pc σ.ds))).run σ =
      (cmpTail I w (pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8))
        ⟨w.bits, (σ.gpr Reg64.rax.fin).setWidth w.bits⟩ ⟨w.bits, x.signExtend w.bits⟩).run (resetStep σ) := by
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  simp only [step, cmpAX, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [RAX, gprRead, run_bind, run_get, run_pure, Outcome.bind, hfetch, cond_LockPrefix_run, slice_low]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hdiv : Isa.div (Isa.Min (w.bits : Int) 32) 8 = .ok (min (w.bits : Int) 32 / 8) := by
    simp only [Isa.div, Isa.Min]; cases w <;> rfl
  have hip : (e.decode pc σ.ds).ip + (min (w.bits : Int) 32 / 8) =
      ⟨64, pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8)⟩ := rfl
  have hx : Isa.Sign_Extend ⟨m, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  simp only [hlock, Bool.false_eq_true, ite_false, hx, run_bind, run_lift_ok, hdiv, Outcome.bind, hip, cmpTail]
  rfl

/-- `TEST`'s accumulator form (`A9 iz`) at a wide width: `CMP`'s, after its `REX2` check, which no
encoding the encoder emits fails. -/
theorem TEST_AX_run (I : Int → Bits → Bits → M Unit) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc)
    (ho : e.operandSize = w.bits) (m : Nat) (x : BitVec m)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip (Isa.Min w.bits 32)).run (resetStep σ) = .ok (⟨m, x⟩, resetStep σ)) :
    (step (testAX I (e.decode pc σ.ds))).run σ =
      (cmpTail I w (pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8))
        ⟨w.bits, (σ.gpr Reg64.rax.fin).setWidth w.bits⟩ ⟨w.bits, x.signExtend w.bits⟩).run (resetStep σ) := by
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  simp only [step, testAX, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [RAX, gprRead, run_bind, run_get, run_pure, Outcome.bind, hfetch, slice_low]
  have hrex2 : (e.decode pc σ.ds).context.rex2_prefix_present = false := rfl
  have hdiv : Isa.div (Isa.Min (w.bits : Int) 32) 8 = .ok (min (w.bits : Int) 32 / 8) := by
    simp only [Isa.div, Isa.Min]; cases w <;> rfl
  have hx : Isa.Sign_Extend ⟨m, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  simp only [hrex2, Logic.not, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, hx, run_bind, hdiv,
    cmpTail]
  rfl

/-- What the encoder gives for a flag-only `C` of wide register `d` and constant `c`, as
`encode_alu_ri` states it: the sign-extended `imm8` form, the full-immediate form (each with any
`/digit`), or the accumulator form. -/
def RIEnc (C : Cmpish) (w : Width) (d : Reg64) (c : ConstExpr) (val : Val) (e : Enc) : Prop :=
  ∃ v, val c = some v ∧ immOk w (some v) = true ∧ e.operandSize = w.bits ∧
    ((e.form.run = cmpRIb C.instr ∧ ∃ g, e.fields.modrm = some (3, g, d.num % 8) ∧ e.fields.rexB = d.num / 8 ∧
        ((v.toBitVec.setWidth w.bits).setWidth 8).signExtend w.bits = v.toBitVec.setWidth w.bits ∧
        e.bytes.drop e.ipOffset = leBytes 1 (v.toBitVec.setWidth w.bits).toNat) ∨
     (e.form.run = cmpRIz C.instr ∧ ∃ g, e.fields.modrm = some (3, g, d.num % 8) ∧ e.fields.rexB = d.num / 8 ∧
        e.bytes.drop e.ipOffset = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat) ∨
     ((e.form.run = cmpAX C.instr ∨ e.form.run = testAX C.instr) ∧ d = .rax ∧
        e.bytes.drop e.ipOffset = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat)) ∧
    e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length

/-- A flag-only operation of a wide register and a constant matches the spec, given what its encoder
emits. -/
theorem cmpish_ri_matches (C : Cmpish) (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr)
    (henc : ∀ [Labels] (p : Std.Rco Int64) choice e,
      encode (.regular .W64 w (C.kop (.reg (.low d w)) (.imm c))) choice (·.value p) = some e →
      RIEnc C w d c (·.value p) e) :
    MatchesSDM (.regular .W64 w (C.kop (.reg (.low d w)) (.imm c))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨v, hv, hok, ho, hcase, h15, hle⟩ := henc p choice e he
  replace hv : c.value p = some v := hv
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  have hK : ∀ post, (Kraken.run (.regular .W64 w (C.kop (.reg (.low d w)) (.imm c))) s₀ p).All post ↔
      Pick.all C.A.afU (fun a => post (cmpK C w (s₀.regs.get (.low d w)) (v.toBitVec.setWidth w.bits) s₀ p.upper a)) :=
    fun post => by
      rw [interp_cmp_ri (hv := hv)] <;> exact Iff.rfl
  have hdx : (σ.gpr d.fin).setWidth w.bits = s₀.regs.get (.low d w) := by rw [Reg64s.get_low, hrel.gpr]
  refine cmp_detStep C hinv hrel w _ _ ?_ hK
  rcases hcase with ⟨hform, g, hrm, hb, hse, hd⟩ | ⟨hform, g, hrm, hb, hd⟩ | ⟨hform, rfl, hd⟩
  · obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ 1 8 hd (by simp [leBytes]) rfl h15 hle
    rw [Sdm.runAt, hform, CMP_RIb_run _ w d σ hinv _ e g hrm hb ho _ hf, imm_short w _ hse, ← hup, hdx]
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
      · exact imm_full64 v hok
  · rw [Sdm.runAt, hform, CMP_RIz_run _ w d σ hinv _ e g hrm hb ho _ _ hf, hx, hz', ← hup, hdx]
  · rcases hform with hform | hform
    · rw [Sdm.runAt, hform, CMP_AX_run _ w σ _ e ho _ _ hf, hx, hz', ← hup, hdx]
    · rw [Sdm.runAt, hform, TEST_AX_run _ w σ _ e ho _ _ hf, hx, hz', ← hup, hdx]

theorem encode_cmp_ri (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.cmp (.reg (.low d w)) (.imm c))) choice val = some e) :
    RIEnc .cmp w d c val e := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [((AluInstr.cmp w) _ _ val).1] at hr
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
  refine ⟨v, hv, hok, ?_⟩
  cases w <;> try exact absurd hw id
  all_goals
    simp (config := {decide := true}) only [Bool.false_eq_true, ite_false, isMem, List.mem_append, List.mem_map,
      Option.mem_toList, List.mem_singleton] at hr
    rcases hr with (⟨s, hs, rfl⟩ | rfl) | hr
    · obtain ⟨rfl, hse⟩ := hshort s hs
      simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, cmpEnc.rivb, aluEnc,
        escOf, Width.beq_eq, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      exact ⟨rfl, Or.inl ⟨rfl, _, rfl, rfl, hse, by (repeat' split) <;> simp [leBytes, Width.bits]⟩,
        by simp only [List.length_append, List.length_cons]; (repeat' split) <;> simp [leBytes]⟩
    · simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, cmpEnc.rivz, aluEnc,
        escOf, Width.beq_eq, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      exact ⟨rfl, Or.inr (Or.inl ⟨rfl, _, rfl, rfl, by (repeat' split) <;> simp [hfull]⟩),
        by simp only [List.length_append, List.length_cons]; (repeat' split) <;> simp [leBytes, hfull]⟩
    · split at hr
      · rename_i heq
        simp only [List.mem_singleton] at hr
        subst hr
        simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, cmpEnc.ax, aluEnc,
          escOf, Width.beq_eq, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
        subst hm
        exact ⟨rfl, Or.inr (Or.inr ⟨Or.inl rfl, by cases heq; rfl, by simp [hfull]⟩),
          by simp only [List.length_cons]; (repeat' split) <;> simp [leBytes, hfull]⟩
      · simp at hr

/-- Kraken's `cmp r, imm` at 16, 32 or 64 bits matches Intel's spec, for every constant (literal or
label), in each of the three encodings (`83 /7 ib`, `81 /7 iz`, `3D iz`). -/
theorem cmp_ri_matches (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) :
    MatchesSDM (.regular .W64 w (.cmp (.reg (.low d w)) (.imm c))) :=
  cmpish_ri_matches .cmp w hw d c (fun _ _ _ he => encode_cmp_ri w hw d c _ _ _ he)

theorem encode_test_ri (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.test (.reg (.low d w)) (.imm c))) choice val = some e) :
    RIEnc .test w d c val e := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, testRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  cases hi : immFields w v with
  | none => simp [hv, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  simp only [hv, hi, Option.bind_some] at hr
  obtain ⟨hok, hfull, -⟩ := immFields_spec w hw v short full hi
  refine ⟨v, hv, hok, ?_⟩
  cases w <;> try exact absurd hw id
  all_goals
    simp (config := {decide := true}) only [isMem, List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | hr
    · simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, form_encoding,
        escOf, Width.beq_eq, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      exact ⟨rfl, Or.inr (Or.inl ⟨rfl, _, rfl, rfl, by (repeat' split) <;> simp [hfull]⟩),
        by simp only [List.length_append, List.length_cons]; (repeat' split) <;> simp [leBytes, hfull]⟩
    · split at hr
      · rename_i heq
        simp only [List.mem_singleton] at hr
        subst hr
        simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, form_encoding,
          escOf, Width.beq_eq, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
        subst hm
        exact ⟨rfl, Or.inr (Or.inr ⟨Or.inr rfl, by cases heq; rfl, by simp [hfull]⟩),
          by simp only [List.length_cons]; (repeat' split) <;> simp [leBytes, hfull]⟩
      · simp at hr

/-- Kraken's `test r, imm` at 16, 32 or 64 bits matches Intel's spec, for every constant (literal or
label), in both encodings (`F7 /0 iz`, `A9 iz`). -/
theorem test_ri_matches (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) :
    MatchesSDM (.regular .W64 w (.test (.reg (.low d w)) (.imm c))) :=
  cmpish_ri_matches .test w hw d c (fun _ _ _ he => encode_test_ri w hw d c _ _ _ he)

-- 8-bit immediates

/-- The spec's 8-bit `r/m8, imm8` register form (`CMP` `80 /7 ib`, `TEST` `F6 /0 ib`), with any `/digit`. -/
theorem CMP_RI8_run (I : Int → Bits → Bits → M Unit) (d : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc) (g : Nat)
    (hrm : e.fields.modrm = some (3, g, (regNum d).1 % 8)) (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (cmpRI8 I (e.decode pc σ.ds))).run σ =
      (cmpTail I .W8 (pc + BitVec.ofNat 64 e.ipOffset + 1#64) ⟨8, regs.get d⟩ ⟨8, x.signExtend 8⟩).run
        (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  simp only [step, cmpRI8, hdr, rexflag]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (8 : Int) = ⟨8, x.signExtend 8⟩ := by simp [Isa.Sign_Extend]
  simp only [Outcome.bind, hfetch, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hip, hx, run_bind,
    cmpTail]
  rfl

/-- The spec's 8-bit accumulator form (`CMP` `3C ib`). -/
theorem CMP_AL_run (I : Int → Bits → Bits → M Unit) (σ : St) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (cmpAL I (e.decode pc σ.ds))).run σ =
      (cmpTail I .W8 (pc + BitVec.ofNat 64 e.ipOffset + 1#64) ⟨8, regs.get (.low .rax .W8)⟩
        ⟨8, x.signExtend 8⟩).run (resetStep σ) := by
  simp only [step, cmpAL]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [AL_run (resetStep σ) regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (8 : Int) = ⟨8, x.signExtend 8⟩ := by simp [Isa.Sign_Extend]
  simp only [Outcome.bind, hfetch, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hip, hx, run_bind,
    cmpTail]
  rfl

/-- `TEST`'s 8-bit accumulator form (`A8 ib`): `CMP`'s, after its `REX2` check. -/
theorem TEST_AL_run (I : Int → Bits → Bits → M Unit) (σ : St) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (testAL I (e.decode pc σ.ds))).run σ =
      (cmpTail I .W8 (pc + BitVec.ofNat 64 e.ipOffset + 1#64) ⟨8, regs.get (.low .rax .W8)⟩
        ⟨8, x.signExtend 8⟩).run (resetStep σ) := by
  simp only [step, testAL]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [AL_run (resetStep σ) regs hg]
  have hrex2 : (e.decode pc σ.ds).context.rex2_prefix_present = false := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (8 : Int) = ⟨8, x.signExtend 8⟩ := by simp [Isa.Sign_Extend]
  simp only [Outcome.bind, hfetch, hrex2, Logic.not, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, hx,
    run_bind, cmpTail]
  rfl

/-- What the encoder gives for a flag-only `C` of 8-bit register `d` and constant `c`: the `/digit`
form or the accumulator form. -/
def RI8Enc (C : Cmpish) (d : Reg .W8) (c : ConstExpr) (val : Val) (e : Enc) : Prop :=
  ∃ v, val c = some v ∧ e.bytes.drop e.ipOffset = leBytes 1 (v.toBitVec.setWidth 8).toNat ∧
    e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length ∧
    ((e.form.run = cmpRI8 C.instr ∧ ∃ g, e.fields.modrm = some (3, g, (regNum d).1 % 8) ∧
        e.fields.rexB = (regNum d).1 / 8 ∧ ((regNum d).2.1 → e.rex = true) ∧ ((regNum d).2.2 → e.rex = false)) ∨
     ((e.form.run = cmpAL C.instr ∨ e.form.run = testAL C.instr) ∧ d = .low .rax .W8))

/-- A flag-only operation of an 8-bit register and a constant matches the spec, given what its
encoder emits. -/
theorem cmpish_ri8_matches (C : Cmpish) (d : Reg .W8) (c : ConstExpr)
    (henc : ∀ [Labels] (p : Std.Rco Int64) choice e,
      encode (.regular .W64 .W8 (C.kop (.reg d) (.imm c))) choice (·.value p) = some e → RI8Enc C d c (·.value p) e) :
    MatchesSDM (.regular .W64 .W8 (C.kop (.reg d) (.imm c))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨v, hv, hd, h15, hle, hcase⟩ := henc p choice e he
  replace hv : c.value p = some v := hv
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
  obtain ⟨hf, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrip _ 1 8 hd (by simp [leBytes]) rfl h15 hle
  have hK : ∀ post, (Kraken.run (.regular .W64 .W8 (C.kop (.reg d) (.imm c))) s₀ p).All post ↔
      Pick.all C.A.afU (fun a => post (cmpK C .W8 (s₀.regs.get d) (v.toBitVec.setWidth 8) s₀ p.upper a)) :=
    fun post => by
      rw [interp_cmp_ri (hv := hv)] <;> exact Iff.rfl
  refine cmp_detStep C hinv hrel .W8 _ _ ?_ hK
  rcases hcase with ⟨hform, g, hrm, hB, hd1, hd2⟩ | ⟨hform | hform, rfl⟩
  · rw [Sdm.runAt, hform, CMP_RI8_run _ d σ hinv s₀.regs hrel.gpr _ e g hrm hB hd1 hd2 _ hf, imm8, ← hup]
  · rw [Sdm.runAt, hform, CMP_AL_run _ σ s₀.regs hrel.gpr _ e _ hf, imm8, ← hup]
  · rw [Sdm.runAt, hform, TEST_AL_run _ σ s₀.regs hrel.gpr _ e _ hf, imm8, ← hup]

theorem encode_cmp_ri8 (d : Reg .W8) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (.cmp (.reg d) (.imm c))) choice val = some e) :
    ∃ v, val c = some v ∧ immOk .W8 (some v) = true ∧ e.operandSize = 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toBitVec.setWidth 8).toNat ∧
      e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length ∧
      ((e.form = AluOp.cmp.ri8 ∧ e.fields.modrm = some (3, 7, (regNum d).1 % 8) ∧
          e.fields.rexB = (regNum d).1 / 8 ∧
          ((regNum d).2.1 → e.rex = true) ∧
          ((regNum d).2.2 → e.rex = false)) ∨
       (e.form = AluOp.cmp.al ∧ d = .low .rax .W8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [((AluInstr.cmp .W8) _ _ val).1] at hr
  simp only [aluRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  cases hi : immFields .W8 v with
  | none => simp [hv, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  simp only [hv, hi, Option.bind_some] at hr
  obtain ⟨hok, hfull⟩ := immFields_w8 v short full hi
  refine ⟨v, rfl, hok, ?_⟩
  simp only [show (Width.W8 == Width.W8) = true from rfl, ite_true, isMem, List.mem_append, List.mem_singleton] at hr
  rcases hr with rfl | hr
  · simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, cmpEnc.ri8, aluEnc,
      escOf, Width.beq_eq, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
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
      simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, cmpEnc.al, aluEnc,
        escOf, Width.beq_eq, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
      rename_i heq
      subst hm
      exact ⟨rfl, by simp [hfull], by simp [hfull, leBytes], by simp, Or.inr ⟨rfl, by cases heq; rfl⟩⟩
    · simp at hr

/-- Kraken's 8-bit `cmp r8, imm8` matches Intel's spec, for every 8-bit register and constant, in
both encodings (`80 /7 ib`, `3C ib`). -/
theorem cmp_ri8_matches (d : Reg .W8) (c : ConstExpr) :
    MatchesSDM (.regular .W64 .W8 (.cmp (.reg d) (.imm c))) :=
  cmpish_ri8_matches .cmp d c fun _ _ _ he => by
    obtain ⟨v, hv, -, -, hd, h15, hle, hc⟩ := encode_cmp_ri8 d c _ _ _ he
    refine ⟨v, hv, hd, h15, hle, ?_⟩
    rcases hc with ⟨hf, hrest⟩ | ⟨hf, hd⟩
    · exact Or.inl ⟨by rw [hf]; rfl, 7, hrest⟩
    · exact Or.inr ⟨Or.inl (by rw [hf]; rfl), hd⟩

theorem encode_test_ri8 (d : Reg .W8) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (.test (.reg d) (.imm c))) choice val = some e) :
    ∃ v, val c = some v ∧ immOk .W8 (some v) = true ∧ e.operandSize = 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toBitVec.setWidth 8).toNat ∧
      e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length ∧
      ((e.form = .TEST_GPR8_IMMb_F6r0 ∧ e.fields.modrm = some (3, 0, (regNum d).1 % 8) ∧
          e.fields.rexB = (regNum d).1 / 8 ∧
          ((regNum d).2.1 → e.rex = true) ∧
          ((regNum d).2.2 → e.rex = false)) ∨
       (e.form = .TEST_AL_IMMb ∧ d = .low .rax .W8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, testRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  cases hi : immFields .W8 v with
  | none => simp [hv, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  simp only [hv, hi, Option.bind_some] at hr
  obtain ⟨hok, hfull⟩ := immFields_w8 v short full hi
  refine ⟨v, rfl, hok, ?_⟩
  simp only [show (Width.W8 == Width.W8) = true from rfl, ite_true, isMem, List.mem_append, List.mem_singleton] at hr
  rcases hr with rfl | hr
  · simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, form_encoding,
      escOf, Width.beq_eq, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
      Fields.finish, pure, decide_false, ite_false, Bool.false_or,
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
      simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, form_encoding,
        escOf, Width.beq_eq, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
      rename_i heq
      subst hm
      exact ⟨rfl, by simp [hfull], by simp [hfull, leBytes], by simp, Or.inr ⟨rfl, by cases heq; rfl⟩⟩
    · simp at hr

/-- Kraken's 8-bit `test r8, imm8` matches Intel's spec, for every 8-bit register and constant, in
both encodings (`F6 /0 ib`, `A8 ib`). -/
theorem test_ri8_matches (d : Reg .W8) (c : ConstExpr) :
    MatchesSDM (.regular .W64 .W8 (.test (.reg d) (.imm c))) :=
  cmpish_ri8_matches .test d c fun _ _ _ he => by
    obtain ⟨v, hv, -, -, hd, h15, hle, hc⟩ := encode_test_ri8 d c _ _ _ he
    refine ⟨v, hv, hd, h15, hle, ?_⟩
    rcases hc with ⟨hf, hrest⟩ | ⟨hf, hd⟩
    · exact Or.inl ⟨by rw [hf]; rfl, 0, hrest⟩
    · exact Or.inr ⟨Or.inr (by rw [hf]; rfl), hd⟩

-- A memory operand and a constant

/-- Kraken's flag-only `C` of memory and a constant with value `v`. -/
theorem interp_cmp_mi [Labels] (C : Cmpish) (aw : Width) (w : Width) (m : AddrExpr) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) (d : Int64) (hd : m.disp.value p = some d) (v : Int64) (hv : c.value p = some v)
    (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (C.kop (.mem m) (.imm c))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      Pick.all C.A.afU (fun a => post (cmpK C w (BitVec.ofInt w.bits i) (v.toBitVec.setWidth w.bits) st p.upper a)) := by
  simp only [Kraken.run, Instr.interp, Cmpish.interp, readPair, Operand.interp, RegOrMem.interp, MachineData.load,
    Effects.All, ite_true]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes with
  | none => simp [Effects.All]
  | some i =>
    rw [interp!_of_value hv]
    simp only [Option.some.injEq, exists_eq_left', kpick_all, hv]
    rfl

/-- The spec's `r/m, imm8` memory form (`CMP` `83 /7 ib`), up to the memory read. -/
theorem CMP_MIb_step (I : Int → Bits → Bits → M Unit) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md g rm : Nat)
    (hmodrm : e.fields.modrm = some (md, g, rm)) (ho : e.operandSize = w.bits) (addr nip upper : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + 1#64 = upper) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (cmpMIb I (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (cmpTail I w upper r.1 ⟨w.bits, x.signExtend w.bits⟩).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  have hip : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, cmpMIb, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hx, hip, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false,
    Outcome.bind_assoc, cmpTail, run_bind]

/-- The spec's `r/m, imm` memory form (`CMP` `81 /7 iz`, `TEST` `F7 /0 iz`), up to the memory read. -/
theorem CMP_MIz_step (I : Int → Bits → Bits → M Unit) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md g rm : Nat)
    (hmodrm : e.fields.modrm = some (md, g, rm)) (ho : e.operandSize = w.bits) (addr nip upper : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8) = upper) (n : Nat) (x : BitVec n)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ (Isa.Min w.bits 32)).run (resetStep σ) = .ok (⟨n, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (cmpMIz I (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (cmpTail I w upper r.1 ⟨w.bits, x.signExtend w.bits⟩).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hx : Isa.Sign_Extend ⟨n, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  have hdiv : Isa.div (Isa.Min (w.bits : Int) 32) 8 = .ok (min (w.bits : Int) 32 / 8) := by
    simp only [Isa.div, Isa.Min]; cases w <;> rfl
  have hip : (⟨64, nip⟩ : Bits) + (min (w.bits : Int) 32 / 8) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, cmpMIz, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hx, run_lift_ok, hdiv, hip, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true,
    ite_false, Outcome.bind_assoc, cmpTail, run_bind]

/-- The spec's `r/m8, imm8` memory form (`CMP` `80 /7 ib`, `TEST` `F6 /0 ib`), up to the memory read. -/
theorem CMP_MI8_step (I : Int → Bits → Bits → M Unit) (σ : St) (pc : BitVec 64) (e : Enc) (md g rm : Nat)
    (hmodrm : e.fields.modrm = some (md, g, rm)) (ho : e.operandSize = 8) (addr nip upper : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + 1#64 = upper) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (cmpMI8 I (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8.bits : Nat) : Int)).run (resetStep σ)).bind fun r =>
          (cmpTail I .W8 upper r.1 ⟨8, x.signExtend 8⟩).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, -, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm .W8 ho haw hasz
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (8 : Int) = ⟨8, x.signExtend 8⟩ := by simp [Isa.Sign_Extend]
  have hip : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, cmpMI8, hd_as, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hx, hip, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false,
    Outcome.bind_assoc, cmpTail, run_bind]
  rfl

/-- What the encoder gives for a flag-only `C` of memory and constant `c`, as `encode_alu_mi` states
it, with `/digit` `g`: the sign-extended `imm8` form, the full-immediate form, or the 8-bit form. -/
def MIEnc (aw : Width) (C : Cmpish) (w : Width) (m : AddrExpr) (c : ConstExpr) (g : Nat) (val : Val) (e : Enc) : Prop :=
  ∃ v, val c = some v ∧ immOk w (some v) = true ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, g, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre ib : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ ib ∧ e.bytes.length ≤ 15 ∧
        ((e.form.run = cmpMIb C.instr ∧ Wide w ∧ ib = leBytes 1 (v.toBitVec.setWidth w.bits).toNat ∧
            ((v.toBitVec.setWidth w.bits).setWidth 8).signExtend w.bits = v.toBitVec.setWidth w.bits) ∨
         (e.form.run = cmpMIz C.instr ∧ Wide w ∧ ib = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat) ∨
         (e.form.run = cmpMI8 C.instr ∧ w = .W8 ∧ ib = leBytes 1 (v.toBitVec.setWidth w.bits).toNat))

/-- A flag-only operation of memory and a constant matches the spec, at every width, given what its
encoder emits. -/
theorem cmpish_mi_matches (C : Cmpish) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (c : ConstExpr) (g : Nat)
    (henc : ∀ [Labels] (p : Std.Rco Int64) choice e,
      encode (.regular aw w (C.kop (.mem m) (.imm c))) choice (·.value p) = some e →
      MIEnc aw C w m c g (·.value p) e) :
    MatchesSDM (.regular aw w (C.kop (.mem m) (.imm c))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨v, hv, hok, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, ib, hpre, hbytes, h15, hcase⟩ :=
    henc p choice e he
  replace hv : c.value p = some v := hv
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail (by rw [memFieldsN_one]; exact hm) hB hX aw haw
    pre ib hbytes h15
  rw [hpre] at hEA
  suffices h : ∃ seg : Segment, NullData seg ∧ Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d⟩ (w.bits : Int)).run
        (resetStep σ)).bind fun r =>
        (cmpTail C.instr w p.upper.toBitVec r.1 ⟨w.bits, v.toBitVec.setWidth w.bits⟩).run r.2 by
    obtain ⟨seg, hseg, hs⟩ := h
    exact cmp_memStep C hinv hrel w seg hseg _
      (fun r => cmpTail C.instr w p.upper.toBitVec r ⟨w.bits, v.toBitVec.setWidth w.bits⟩)
      (fun i => BitVec.ofInt w.bits i) (fun _ => v.toBitVec.setWidth w.bits) hs (fun _ => rfl)
      (interp_cmp_mi C aw w m c s₀ p d hd v hv)
  have hrip : σ.rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  have hplaced' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hhead : (pre ++ tail).length = pre.length + tail.length := List.length_append
  rcases hcase with ⟨hform, hw, rfl, hse⟩ | ⟨hform, hw, rfl⟩ | ⟨hform, rfl, rfl⟩
  · obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrip _ _ 1 8 hbytes (by simp [leBytes]) rfl h15
    rw [hhead, hpre] at hf hup
    obtain ⟨seg, hseg, hs⟩ := CMP_MIb_step C.instr w σ _ e _ _ _ hrm ho _ _ _ haw hasz hEA hup.symm _ hf
    refine ⟨seg, hseg, ?_⟩
    rw [Sdm.runAtA, hform, hs, imm_short w _ hse]
  · have hz : ((min (w.bits : Int) 32 / 8)).toNat = min w.bytes 4 := by cases w <;> first | exact absurd hw id | rfl
    have hz' : BitVec.ofInt 64 (min (w.bits : Int) 32 / 8) = BitVec.ofNat 64 (min w.bytes 4) := by
      cases w <;> first | exact absurd hw id | rfl
    have hm' : (Isa.Min (w.bits : Int) 32 / 8).toNat = min w.bytes 4 := hz
    obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrip _ _ (min w.bytes 4) (Isa.Min w.bits 32) hbytes
      (by simp [leBytes]) hm' h15
    rw [hhead, hpre] at hf hup
    have hx : (BitVec.ofNat (8 * min w.bytes 4) ((leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat).foldr
        (fun b acc => b.toNat + 256 * acc) 0)).signExtend w.bits = v.toBitVec.setWidth w.bits := by
      cases w <;> first | exact absurd hw id | skip
      · exact imm_full16 v
      · exact imm_full32 v
      · exact imm_full64 v hok
    obtain ⟨seg, hseg, hs⟩ := CMP_MIz_step C.instr w σ _ e _ _ _ hrm ho _ _ _ haw hasz hEA (by rw [hz', hup]) _ _ hf
    refine ⟨seg, hseg, ?_⟩
    rw [Sdm.runAtA, hform, hs, hx]
  · obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrip _ _ 1 8 hbytes (by simp [leBytes]) rfl h15
    rw [hhead, hpre] at hf hup
    obtain ⟨seg, hseg, hs⟩ := CMP_MI8_step C.instr σ _ e _ _ _ hrm ho _ _ _ haw hasz hEA hup.symm _ hf
    refine ⟨seg, hseg, ?_⟩
    rw [Sdm.runAtA, hform, hs, imm8]

/-- A memory row with `/digit` `g` and immediate bytes `ib`, with a `67` exactly when `a`, as the
memory-immediate encoders use it. -/
theorem encode_mi_row (w : Width) (m : AddrExpr) (g : Nat) (val : Val) (wide : Bool) (e : Enc) (f : FormName)
    (ib : List UInt8) (a : Bool) (hf : f.encoding.modrm = some (some g))
    (hib : a.toNat + ((w == .W16) || f.encoding.mandatoryPrefix == some 0x66).toNat + ib.length ≤ 5)
    (he : ((row w f [.ofRm (RegOrMem.mem (w := w) m), .imm ib]).withAsz a).encode val wide = some e) :
    e.form = f ∧ e.operandSize = (row w f [.ofRm (RegOrMem.mem (w := w) m), .imm ib]).operandSize ∧ e.fields.asz = a ∧
      ∃ md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
        e.fields.modrm = some (md, g, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
        ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ ib ∧ e.bytes.length ≤ 15 := by
  obtain ⟨hf', ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ ((w == .W16) || f.encoding.mandatoryPrefix == some 0x66) _ a rfl
      (FormName.opcodeBytes_length _) (.digit g) trivial m ib hib
      (Or.inr (by simp [Row.withAsz, row, formRow, FormName.digits, hf, Place.ofRm])) e he
  exact ⟨by simpa [Row.withAsz, row, formRow] using hf', ho, by simp [hfl], md, rm, b, x, tail, hm,
    by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

theorem encode_cmp_mi {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.cmp (.mem m) (.imm c))) choice val = some e) :
    MIEnc aw .cmp w m c 7 val e := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr' := cmp_rows_aw haw w _ _ val r hr
  clear hr
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  unfold MIEnc
  generalize (aw == .W32) = a at he ⊢
  unfold aluRows at hr
  cases hvc : val c with
  | none => simp [hvc] at hr
  | some v =>
  cases hi : immFields w v with
  | none => simp [hvc, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  simp only [hvc, hi, Option.bind_some] at hr
  refine ⟨v, rfl, ?_⟩
  cases w
  case W8 =>
    obtain ⟨hok, hfull⟩ := immFields_w8 v short full hi
    simp (config := {decide := true}) only [ite_true, isMem, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hr
    subst hr
    obtain ⟨hf, ho, hasz, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hb, h15⟩ :=
      encode_mi_row _ m 7 val wide e _ full a (by simp [cmpEnc.mi8, aluEnc])
        (by cases a <;> simp [hfull, leBytes, Width.beq_eq, cmpEnc.mi8, aluEnc]) he
    refine ⟨hok, by rw [ho]; simp [row, formRow, cmpEnc.mi8, aluEnc, FormEncoding.sizeFor, Width.beq_eq],
      hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, full, hpre, hb, h15,
      Or.inr (Or.inr ⟨by rw [hf]; rfl, rfl, hfull⟩)⟩
  all_goals
    obtain ⟨hok, hfull, hshort⟩ := immFields_spec _ (by trivial) v short full hi
    simp (config := {decide := true}) only [ite_false, isMem, List.mem_append, List.mem_map,
      Option.mem_toList, List.mem_singleton, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨s, hs, rfl⟩ | rfl
    · obtain ⟨rfl, hse⟩ := hshort s hs
      obtain ⟨hf, ho, hasz, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hb, h15⟩ :=
        encode_mi_row _ m 7 val wide e _ _ a (by simp [cmpEnc.mivb, aluEnc])
        (by cases a <;> simp [leBytes, Width.beq_eq, cmpEnc.mivb, aluEnc]) he
      refine ⟨hok, by rw [ho]; simp [row, formRow, cmpEnc.mivb, aluEnc, FormEncoding.sizeFor, Width.beq_eq],
        hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, _, hpre, hb, h15,
        Or.inl ⟨by rw [hf]; rfl, trivial, rfl, hse⟩⟩
    · obtain ⟨hf, ho, hasz, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hb, h15⟩ :=
        encode_mi_row _ m 7 val wide e _ full a (by simp [cmpEnc.mivz, aluEnc])
        (by cases a <;> simp [hfull, leBytes, Width.beq_eq, cmpEnc.mivz, aluEnc]) he
      refine ⟨hok, by rw [ho]; simp [row, formRow, cmpEnc.mivz, aluEnc, FormEncoding.sizeFor, Width.beq_eq],
        hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, full, hpre, hb, h15,
        Or.inr (Or.inl ⟨by rw [hf]; rfl, trivial, hfull⟩)⟩

/-- Kraken's `cmp m, imm` matches Intel's spec, at every width, for every constant (literal or label)
and every memory operand an assembler accepts, in each encoding (`83 /7 ib`, `81 /7 iz`, `80 /7 ib`). -/
theorem cmp_mi_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.regular aw w (.cmp (.mem m) (.imm c))) :=
  cmpish_mi_matches .cmp haw w m c 7 (fun _ _ _ he => encode_cmp_mi haw w m c _ _ _ he)

theorem encode_test_mi {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.test (.mem m) (.imm c))) choice val = some e) :
    MIEnc aw .test w m c 0 val e := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr' := test_rows_aw haw w _ _ val r hr
  clear hr
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  unfold MIEnc
  generalize (aw == .W32) = a at he ⊢
  simp only [testRows] at hr
  cases hvc : val c with
  | none => simp [hvc] at hr
  | some v =>
  cases hi : immFields w v with
  | none => simp [hvc, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  simp only [hvc, hi, Option.bind_some] at hr
  refine ⟨v, rfl, ?_⟩
  cases w
  case W8 =>
    obtain ⟨hok, hfull⟩ := immFields_w8 v short full hi
    simp (config := {decide := true}) only [isMem, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at hr
    subst hr
    obtain ⟨hf, ho, hasz, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hb, h15⟩ :=
      encode_mi_row _ m 0 val wide e _ full a rfl
        (by cases a <;> simp [hfull, leBytes, Width.beq_eq, form_encoding]) he
    refine ⟨hok, by rw [ho]; simp [row, formRow, form_encoding, FormEncoding.sizeFor, Width.beq_eq],
      hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, full, hpre, hb, h15,
      Or.inr (Or.inr ⟨by rw [hf]; rfl, rfl, hfull⟩)⟩
  all_goals
    obtain ⟨hok, hfull, -⟩ := immFields_spec _ (by trivial) v short full hi
    simp (config := {decide := true}) only [isMem, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at hr
    subst hr
    obtain ⟨hf, ho, hasz, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hb, h15⟩ :=
      encode_mi_row _ m 0 val wide e _ full a rfl
        (by cases a <;> simp [hfull, leBytes, Width.beq_eq, form_encoding]) he
    refine ⟨hok, by rw [ho]; simp [row, formRow, form_encoding, FormEncoding.sizeFor, Width.beq_eq],
      hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, full, hpre, hb, h15,
      Or.inr (Or.inl ⟨by rw [hf]; rfl, trivial, hfull⟩)⟩

/-- Kraken's `test m, imm` matches Intel's spec, at every width, for every constant (literal or label)
and every memory operand an assembler accepts, in each encoding (`F7 /0 iz`, `F6 /0 ib`). -/
theorem test_mi_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.regular aw w (.test (.mem m) (.imm c))) :=
  cmpish_mi_matches .test haw w m c 0 (fun _ _ _ he => encode_test_mi haw w m c _ _ _ he)

-- Placeability

theorem cmp_rr_placeable (w : Width) (d s : Reg w) :
    Placeable (.regular .W64 w (.cmp (.reg d) (.regOrMem (.reg s)))) :=
  placeable_of_fixed _ literals fun _ p => by
    cases w <;> simp only [encodings, ((AluInstr.cmp _) _ _ _).1, aluRows, row, formRow, FormName.digits,
      Width.beq_eq, reduceCtorEq, decide_true, decide_false, ite_true, ite_false, cmpEnc.rr8_00, cmpEnc.rr8_02,
      cmpEnc.rrv_01, cmpEnc.rrv_03, aluEnc, List.nil_append] <;> rfl

theorem cmp_mr_placeable (w : Width) (m : AddrExpr) (s : Reg w) :
    Placeable (.regular .W64 w (.cmp (.mem m) (.regOrMem (.reg s)))) :=
  placeable_of_one_row _ _ fun val => ((AluInstr.cmp w) (.mem m) (.regOrMem (.reg s)) val).1

theorem cmp_rm_placeable (w : Width) (d : Reg w) (m : AddrExpr) :
    Placeable (.regular .W64 w (.cmp (.reg d) (.regOrMem (.mem m)))) :=
  placeable_of_one_row _ _ fun val => ((AluInstr.cmp w) (.reg d) (.regOrMem (.mem m)) val).1

theorem test_rr_placeable (w : Width) (d s : Reg w) :
    Placeable (.regular .W64 w (.test (.reg d) (.regOrMem (.reg s)))) :=
  placeable_of_one_row _ _ fun _ => rfl

theorem test_mr_placeable (w : Width) (m : AddrExpr) (s : Reg w) :
    Placeable (.regular .W64 w (.test (.mem m) (.regOrMem (.reg s)))) :=
  placeable_of_one_row _ _ fun _ => rfl

theorem test_rm_placeable (w : Width) (d : Reg w) (m : AddrExpr) :
    Placeable (.regular .W64 w (.test (.reg d) (.regOrMem (.mem m)))) :=
  placeable_of_one_row _ _ fun _ => rfl

/-- Whenever an instruction of `o` and a constant is encodable, its row of form `f` with the full
immediate, if among its rows, is like that row with a zero immediate (`placeable_of_row`). -/
theorem imm_row_like (i : Instr) (w : Width) (o : RegOrMem w) (c : ConstExpr) (f : FormName)
    (hok : ∀ val, (i.inScope && i.isEncodable val) = true →
      (o.inScope && (immOk w (val c) && o.ok val && rexOk w o.needsRex o.isHigh)) = true)
    (hrow : ∀ val v short full, val c = some v → immFields w v = some (short, full) →
      row w f [.ofRm o, .imm full] ∈ rows i val) :
    ∀ val : Val, (i.inScope && i.isEncodable val) = true →
      ∃ r ∈ rows i val, r.Like (row w f [.ofRm o, .imm (leBytes (min w.bytes 4) 0)]) ∧ (r.encode val false).isSome := by
  intro val hp
  have h := hok val hp
  simp only [Bool.and_eq_true] at h
  obtain ⟨hs, ⟨hi, hmok⟩, hrex⟩ := h
  cases hv : val c with
  | none => simp [hv, immOk] at hi
  | some v =>
  rw [hv] at hi
  obtain ⟨short, full, hif⟩ : ∃ short full, immFields w v = some (short, full) := by
    have := immFields_isSome w v
    rw [hi] at this
    obtain ⟨⟨short, full⟩, h⟩ := Option.isSome_iff_exists.mp this
    exact ⟨short, full, h⟩
  have hfull : full = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat := by
    cases w
    · exact (immFields_w8 v short full hif).2
    all_goals exact (immFields_spec _ (by trivial) v short full hif).2.1
  refine ⟨row w f [.ofRm o, .imm full], hrow val v short full hv hif,
    ⟨rfl, rfl, rfl, Places.Like.append_left
      (.cons (.inl rfl) (.cons (.inr ⟨_, _, rfl, rfl, by simp [hfull, leBytes]⟩) .nil)) _⟩, ?_⟩
  rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_ofRm_imm]
  simp only [rexOk, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hrex
  simp [hs, hmok]
  exact hrex.symm

/-- An instruction of `o` and a constant is placeable if, whenever it is encodable, its row of form
`f` with the full immediate is among its rows: that row's length depends on neither the
immediate's value nor (with a 32-bit displacement) the displacement's. -/
theorem imm_row_placeable (i : Instr) (w : Width) (o : RegOrMem w) (c : ConstExpr) (f : FormName)
    (hok : ∀ val, (i.inScope && i.isEncodable val) = true →
      (o.inScope && (immOk w (val c) && o.ok val && rexOk w o.needsRex o.isHigh)) = true)
    (hrow : ∀ val v short full, val c = some v → immFields w v = some (short, full) →
      row w f [.ofRm o, .imm full] ∈ rows i val) :
    Placeable i :=
  placeable_of_row _ _ (imm_row_like i w o c f hok hrow)

/-- `cmp`'s rows with a constant are encodable as `aluRows` says. -/
theorem cmp_imm_ok (w : Width) (o : RegOrMem w) (c : ConstExpr) (val : Val)
    (hp : ((Instr.regular .W64 w (.cmp o (.imm c))).inScope &&
      (Instr.regular .W64 w (.cmp o (.imm c))).isEncodable val) = true) :
    (o.inScope && (immOk w (val c) && o.ok val && rexOk w o.needsRex o.isHigh)) = true := by
  obtain ⟨-, hscope, -, henc⟩ := (AluInstr.cmp w) o (.imm c) val
  rw [hscope, henc] at hp
  simpa using hp

/-- `test`'s rows with a constant are encodable as `testRows` says. -/
theorem test_imm_ok (w : Width) (o : RegOrMem w) (c : ConstExpr) (val : Val)
    (hp : ((Instr.regular .W64 w (.test o (.imm c))).inScope &&
      (Instr.regular .W64 w (.test o (.imm c))).isEncodable val) = true) :
    (o.inScope && (immOk w (val c) && o.ok val && rexOk w o.needsRex o.isHigh)) = true := by
  rw [inScope_test, isEncodable_test_imm] at hp
  simpa using hp

/-- `cmp r, imm` at a wide width is placeable with its `81 /7 iz` form. -/
theorem cmp_ri_placeable (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) :
    Placeable (.regular .W64 w (.cmp (.reg (.low d w)) (.imm c))) :=
  imm_row_placeable _ w _ c AluOp.cmp.rivz (cmp_imm_ok w _ c) fun val v short full hv hi => by
    have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
    simp [((AluInstr.cmp w) _ _ val).1, aluRows, hv, hi, h8, isMem]

/-- `cmp r8, imm8` is placeable with its `80 /7 ib` form. -/
theorem cmp_ri8_placeable (d : Reg .W8) (c : ConstExpr) :
    Placeable (.regular .W64 .W8 (.cmp (.reg d) (.imm c))) :=
  imm_row_placeable _ .W8 _ c AluOp.cmp.ri8 (cmp_imm_ok .W8 _ c) fun val v short full hv hi => by
    simp [((AluInstr.cmp .W8) _ _ val).1, aluRows, hv, hi, isMem, show (Width.W8 == Width.W8) = true from rfl]

/-- `cmp m, imm`'s full-immediate row (`placeable_of_row`). -/
theorem cmp_mi_like (w : Width) (m : AddrExpr) (c : ConstExpr) (val : Val)
    (hp : ((Instr.regular .W64 w (.cmp (.mem m) (.imm c))).inScope &&
      (Instr.regular .W64 w (.cmp (.mem m) (.imm c))).isEncodable val) = true) :
    ∃ r ∈ rows (.regular .W64 w (.cmp (.mem m) (.imm c))) val,
      r.Like (row w (if w = .W8 then AluOp.cmp.mi8 else AluOp.cmp.mivz) [.ofRm (RegOrMem.mem (w := w) m), .imm (leBytes (min w.bytes 4) 0)]) ∧
      (r.encode val false).isSome :=
  imm_row_like _ w _ c _ (cmp_imm_ok w _ c) (fun val v short full hv hi => by
    cases w <;> simp (config := {decide := true}) [((AluInstr.cmp _) _ _ val).1, aluRows, hv, hi, isMem]) val hp

/-- `cmp m, imm` is placeable with its full-immediate form. -/
theorem cmp_mi_placeable (w : Width) (m : AddrExpr) (c : ConstExpr) : Placeable (.regular .W64 w (.cmp (.mem m) (.imm c))) :=
  placeable_of_row _ _ (cmp_mi_like w m c)

/-- `cmp m, imm` at a 32-bit address size, with `m` in scope there: the rows at 64 bits with a `67`. -/
theorem cmp32_mi_placeable (w : Width) (m : AddrExpr) (c : ConstExpr) (hm : m.inScope32 = true) :
    Placeable (.regular .W32 w (.cmp (.mem m) (.imm c))) :=
  placeable_of_rows32 _ _ (some m) _ (fun val => ((AluInstr32.cmp w) _ _ val).1) hm
    (fun val => ((AluInstr32.cmp w) _ _ val).2.2)
    (inScope_of_memOf32 (.mem m : RegOrMem w) (.imm c) hm) (cmp_mi_like w m c)

/-- `cmp m, r` at a 32-bit address size, with `m` in scope there. -/
theorem cmp32_mr_placeable (w : Width) (m : AddrExpr) (s : Reg w) (hm : m.inScope32 = true) :
    Placeable (.regular .W32 w (.cmp (.mem m) (.regOrMem (.reg s)))) :=
  placeable_of_rows32_one _ (some m) _ (fun val => by rw [((AluInstr32.cmp w) _ _ val).1]; rfl) hm

/-- `cmp r, m` at a 32-bit address size, with `m` in scope there. -/
theorem cmp32_rm_placeable (w : Width) (d : Reg w) (m : AddrExpr) (hm : m.inScope32 = true) :
    Placeable (.regular .W32 w (.cmp (.reg d) (.regOrMem (.mem m)))) :=
  placeable_of_rows32_one _ (some m) _ (fun val => by rw [((AluInstr32.cmp w) _ _ val).1]; rfl) hm

/-- `test r, imm` at a wide width is placeable with its `F7 /0 iz` form. -/
theorem test_ri_placeable (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) :
    Placeable (.regular .W64 w (.test (.reg (.low d w)) (.imm c))) :=
  imm_row_placeable _ w _ c .TEST_GPRv_IMMz_F7r0 (test_imm_ok w _ c) fun val v short full hv hi => by
    have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
    simp [instr_eqns, testRows, hv, hi, h8, isMem]

/-- `test r8, imm8` is placeable with its `F6 /0 ib` form. -/
theorem test_ri8_placeable (d : Reg .W8) (c : ConstExpr) :
    Placeable (.regular .W64 .W8 (.test (.reg d) (.imm c))) :=
  imm_row_placeable _ .W8 _ c .TEST_GPR8_IMMb_F6r0 (test_imm_ok .W8 _ c) fun val v short full hv hi => by
    simp [instr_eqns, testRows, hv, hi, isMem, show (Width.W8 == Width.W8) = true from rfl]

/-- `test m, imm`'s full-immediate row (`placeable_of_row`). -/
theorem test_mi_like (w : Width) (m : AddrExpr) (c : ConstExpr) (val : Val)
    (hp : ((Instr.regular .W64 w (.test (.mem m) (.imm c))).inScope &&
      (Instr.regular .W64 w (.test (.mem m) (.imm c))).isEncodable val) = true) :
    ∃ r ∈ rows (.regular .W64 w (.test (.mem m) (.imm c))) val,
      r.Like (row w (if w = .W8 then .TEST_MEMb_IMMb_F6r0 else .TEST_MEMv_IMMz_F7r0) [.ofRm (RegOrMem.mem (w := w) m), .imm (leBytes (min w.bytes 4) 0)]) ∧
      (r.encode val false).isSome :=
  imm_row_like _ w _ c _ (test_imm_ok w _ c) (fun val v short full hv hi => by
    cases w <;> simp (config := {decide := true}) [instr_eqns, testRows, hv, hi, isMem] <;> rfl) val hp

/-- `test m, imm` is placeable with its full-immediate form. -/
theorem test_mi_placeable (w : Width) (m : AddrExpr) (c : ConstExpr) : Placeable (.regular .W64 w (.test (.mem m) (.imm c))) :=
  placeable_of_row _ _ (test_mi_like w m c)

/-- `test m, imm` at a 32-bit address size, with `m` in scope there: the rows at 64 bits with a `67`. -/
theorem test32_mi_placeable (w : Width) (m : AddrExpr) (c : ConstExpr) (hm : m.inScope32 = true) :
    Placeable (.regular .W32 w (.test (.mem m) (.imm c))) :=
  placeable_of_rows32 _ _ (some m) _ (fun val => ((AluInstr32.test w) _ _ val).1) hm
    (fun val => ((AluInstr32.test w) _ _ val).2.2)
    (inScope_of_memOf32 (.mem m : RegOrMem w) (.imm c) hm) (test_mi_like w m c)

/-- `test m, r` at a 32-bit address size, with `m` in scope there. -/
theorem test32_mr_placeable (w : Width) (m : AddrExpr) (s : Reg w) (hm : m.inScope32 = true) :
    Placeable (.regular .W32 w (.test (.mem m) (.regOrMem (.reg s)))) :=
  placeable_of_rows32_one _ (some m) _ (fun val => by rw [((AluInstr32.test w) _ _ val).1]; rfl) hm

/-- `test r, m` at a 32-bit address size, with `m` in scope there. -/
theorem test32_rm_placeable (w : Width) (d : Reg w) (m : AddrExpr) (hm : m.inScope32 = true) :
    Placeable (.regular .W32 w (.test (.reg d) (.regOrMem (.mem m)))) :=
  placeable_of_rows32_one _ (some m) _ (fun val => by rw [((AluInstr32.test w) _ _ val).1]; rfl) hm

end KrakenSDM.Spec
