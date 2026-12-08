module

public import KrakenSDM.Proofs.Cmov
public import KrakenSDM.Proofs.AddMem
import all Kraken.Mem

/-!
# `mov`

Soundness and completeness of Kraken's `mov` at every width the encoder emits:

- register to register, in both encodings (`88`/`89 /r` and `8A`/`8B /r`), every 8-bit register an
  assembler accepts included;
- an immediate into a register, in both encodings (`C6`/`C7 /0` and `B0`/`B8+r`), for any constant.
  At 64 bits `C7 /0` takes a sign-extended 32-bit value and `B8+r` (`movabs`) the full 64 bits;
- a load from, and a store of a register or an immediate to, every memory operand in scope
  (`8A`/`8B /r`, `88`/`89 /r`, `C6`/`C7 /0`), here in their ModRM encodings (`*_modrm`);
  `Moffs.lean` adds the `moffs` ones (`A0`-`A3`) and states the theorems for every encoding.

A store reads nothing first: `movStore_step` states that step for `matches_of_fault`, the spec's
store faulting exactly where Kraken's is unmapped.

`mov` sets no flags. A 32-bit write zeroes the register's upper half on both sides (`regPost`); an
8- or 16-bit write merges.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem Row.encode_form (val : Val) (wide : Bool) (r : Row) (e : Enc) (h : r.encode val wide = some e) :
    e.form = r.form := by
  simp only [Row.encode, Option.bind_eq_bind] at h
  cases hf : r.places.foldlM (Place.apply val wide) r.base with
  | none => simp [hf] at h
  | some f =>
    simp only [hf, Option.bind_some, Fields.finish, Option.bind_eq_bind] at h
    cases hr : f.rex? with
    | none => simp [hr] at h
    | some y => simp only [hr, Option.bind_some, Option.pure_def, Option.some.injEq] at h; subst h; rfl

/-- An encoding from a `moffs` row has the `moffs` form. -/
theorem moffs_encode_form (val : Val) {w : Width} (reg : Reg w) (m : AddrExpr) (load : Bool) (r : Row)
    (hr : r ∈ moffsRows val reg m load) (wide : Bool) (e : Enc) (he : r.encode val wide = some e) :
    e.form = moffsForm w load := by
  simp only [moffsRows] at hr
  split at hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    rw [Row.encode_form val wide _ e he]; rfl
  · exact absurd hr List.not_mem_nil

/-- The rows of `mov dst, src` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem mov_rows_aw {aw : Width} (haw : AddrW aw) (w : Width) (dst : Dst w) (src : Operand w) (val : Val)
    (r : Row) (hr : r ∈ rows (.regular aw w (.mov dst src)) val) :
    r ∈ (movRows val w dst src).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [show rows (.regular .W32 w (.mov dst src)) val = rows32 (memOf? dst src) (movRows val w dst src) from rfl]
      at hr
    unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · have hok := rows_ok64_regular w (.mov dst src) val rfl r hr
    rw [rows_mov] at hr
    exact List.mem_map.mpr ⟨r, hr, Row.withAsz_false_of_ok hok⟩

/-- A `moffs` row has the `moffs` form. -/
theorem moffsRows_form (val : Val) {w : Width} (reg : Reg w) (m : AddrExpr) (load : Bool) (r : Row)
    (hr : r ∈ moffsRows val reg m load) : r.form = moffsForm w load := by
  simp only [moffsRows] at hr
  split at hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; rfl
  · exact absurd hr List.not_mem_nil

/-- A memory operand in scope at a 32-bit address size names a register, so it has no `moffs` row. -/
theorem moffsRows_nil32 (val : Val) {w : Width} (reg : Reg w) (m : AddrExpr) (load : Bool)
    (hm : m.inScope32 = true) : moffsRows val reg m load = [] := by
  obtain ⟨base, idx, disp⟩ := m
  have h : ¬ (base = none ∧ idx = none) := fun ⟨hb, hi⟩ => by subst hb hi; cases hm
  cases reg with
  | low q _ => cases q <;> first | rfl | (simp only [moffsRows, moffsAddr]; split <;> simp_all)
  | _ => rfl

/-- An encoding of `mov` at a 32-bit address size is never a `moffs` one. -/
theorem mov32_not_moffs {w : Width} (dst : Dst w) (src : Operand w) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W32 w (.mov dst src)) choice val = some e) (load : Bool) :
    e.form ≠ moffsForm w load := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.regular .W32 w (.mov dst src)) val = rows32 (memOf? dst src) (movRows val w dst src) from rfl]
    at hr
  unfold rows32 at hr
  split at hr
  case isFalse => cases hr
  rename_i hm
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
  clear hr
  rw [Row.encode_form _ _ _ e he]
  intro hf
  rcases dst with d | m <;> rcases src with (s | s) | c <;>
    simp only [memOf?, memInScope32, Option.any_none, Option.any_some, Bool.false_eq_true] at hm
  · simp only [movRows, moffsRows_nil32 val d s true hm, List.mem_cons, List.not_mem_nil, or_false] at hr'
    subst hr'
    simp only [Row.withAsz, row, formRow] at hf
    cases w <;> cases load <;> exact absurd hf (by decide)
  · simp only [movRows, moffsRows_nil32 val s m false hm, List.mem_cons, List.not_mem_nil, or_false] at hr'
    subst hr'
    simp only [Row.withAsz, row, formRow] at hf
    cases w <;> cases load <;> exact absurd hf (by decide)
  · simp only [movRows] at hr'
    split at hr'
    · cases hr'
    · split at hr'
      · cases hr'
      · simp only [isMem, List.append_nil, List.mem_singleton] at hr'
        subst hr'
        simp only [Row.withAsz, row, formRow] at hf
        cases w <;> cases load <;> exact absurd hf (by decide)

theorem encode_mov_rr (w : Width) (hw : Wide w) (d s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.mov (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) choice val = some e) :
    e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧
    ((e.form = .MOV_GPRv_GPRv_89 ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧
        e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8) ∨
     (e.form = .MOV_GPRv_GPRv_8B ∧ e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧
        e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, movRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  cases w <;> try exact absurd hw id
  all_goals
    simp (config := {decide := true}) only [ite_false] at hr
    rcases hr with rfl | rfl <;>
    simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofReg, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?,
      List.foldlM] at hm <;>
    subst hm <;> simp (config := {decide := true}) <;> omega

theorem Instr_MOV_eq (os : Int) (x : Bits) : Instr_MOV os x = x := rfl

theorem MOV_89_run (w : Width) (hw : Wide w) (d s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrm : e.fields.modrm = some (3, s.num % 8, d.num % 8)) (hR : e.fields.rexR = s.num / 8)
    (hB : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.MOV_GPRv_GPRv_89 (e.decode pc σ.ds))).run σ =
      .ok ((), regPost w d ((σ.gpr s.fin).setWidth w.bits) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.MOV_GPRv_GPRv_89, hdr, hsr, hos, hip, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Read_GPR_run, hlma, hcs, slice_low,
    cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [Write_GPR_run_w { σ with nextIp := _, branchTaken := false, defaultErrorCode := 0 } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken, Bool.false_eq_true, ite_false, run_bind, run_Next_IP, run_RIP_write]
  rfl

theorem MOV_8B_run (w : Width) (hw : Wide w) (d s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.MOV_GPRv_GPRv_8B (e.decode pc σ.ds))).run σ =
      .ok ((), regPost w d ((σ.gpr s.fin).setWidth w.bits) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.MOV_GPRv_GPRv_8B, hdr, hsr, hos, hip, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Read_GPR_run, hlma, hcs, slice_low,
    cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [Write_GPR_run_w { σ with nextIp := _, branchTaken := false, defaultErrorCode := 0 } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken, Bool.false_eq_true, ite_false, run_bind, run_Next_IP, run_RIP_write]
  rfl

/-- Kraken's `mov r, r`. -/
theorem interp_mov_rr [Labels] {w : Width} (d s : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.mov (.reg d) (.regOrMem (.reg s)))) st p).All post ↔
      post ⟨st.setReg d (st.regs.get s), p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    Effects.All]

/-- Kraken's `mov r, r` matches Intel's spec at 16, 32 and 64 bits, in both encodings (`89 /r`,
`8B /r`). At 32 bits both sides zero the destination's upper half. -/
theorem mov_rr_matches (w : Width) (hw : Wide w) (d s : Reg64) :
    MatchesSDM (.regular .W64 w (.mov (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨ho, hlen, h89 | h8B⟩ := encode_mov_rr w hw d s choice _ e he
  all_goals
    have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
    have hv : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, hrel.gpr]
    have hr := regPost_rel w hw d (s₀.regs.get (.low s w)) s₀ σ p.upper _ hinv hrel
    refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_mov_rr _ _ s₀ p post⟩
  · obtain ⟨hf, hrm, hR, hB⟩ := h89
    simp only [Sdm.runAt, hf]
    rw [show FormName.MOV_GPRv_GPRv_89.run = Form.MOV_GPRv_GPRv_89 from rfl,
      MOV_89_run w hw d s σ hinv _ e hrm hR hB ho, hu, hv]
    exact Outcome.picks_ok false fun _ => ((), regPost w d (s₀.regs.get (.low s w)) σ p.upper.toBitVec)
  · obtain ⟨hf, hrm, hR, hB⟩ := h8B
    simp only [Sdm.runAt, hf]
    rw [show FormName.MOV_GPRv_GPRv_8B.run = Form.MOV_GPRv_GPRv_8B from rfl,
      MOV_8B_run w hw d s σ hinv _ e hrm hR hB ho, hu, hv]
    exact Outcome.picks_ok false fun _ => ((), regPost w d (s₀.regs.get (.low s w)) σ p.upper.toBitVec)

theorem mov_rr_placeable (w : Width) (d s : Reg w) :
    Placeable (.regular .W64 w (.mov (.reg d) (.regOrMem (.reg s)))) :=
  placeable_of_fixed _ literals fun _ _ => by cases w <;> rfl

theorem encode_mov_rr8 (d s : Reg .W8) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (.mov (.reg d) (.regOrMem (.reg s)))) choice val = some e) :
    e.bytes.length = e.ipOffset ∧
    ((regNum d).2.1 → e.rex = true) ∧ ((regNum d).2.2 → e.rex = false) ∧
    ((regNum s).2.1 → e.rex = true) ∧ ((regNum s).2.2 → e.rex = false) ∧
    ((e.form = .MOV_GPR8_GPR8_88 ∧ e.fields.modrm = some (3, (regNum s).1 % 8, (regNum d).1 % 8) ∧
        e.fields.rexR = (regNum s).1 / 8 ∧ e.fields.rexB = (regNum d).1 / 8) ∨
     (e.form = .MOV_GPR8_GPR8_8A ∧ e.fields.modrm = some (3, (regNum d).1 % 8, (regNum s).1 % 8) ∧
        e.fields.rexR = (regNum d).1 / 8 ∧ e.fields.rexB = (regNum s).1 / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp (config := {decide := true}) only [instr_eqns, movRows, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
  · simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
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
      refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (intro hh; first | exact h1 (by simp [hh]) | exact h4 (by simp [hh]))
        | simp

theorem MOV_GPR8_88_run (d s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, (regNum s).1 % 8, (regNum d).1 % 8)) (hR : e.fields.rexR = (regNum s).1 / 8)
    (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) :
    (step (Form.MOV_GPR8_GPR8_88 (e.decode pc σ.ds))).run σ =
      .ok ((), set8Post d (regs.get s) regs σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  have hsr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum s).1 / 8)) ++ Isa.bv 3 ((regNum s).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.MOV_GPR8_GPR8_88, hdr, hsr, rexflag, hip, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs s _ hs1 hs2 regs hg]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_bind, run_Next_IP_write]
  rw [Write_GPR8_run { resetStep σ with nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem MOV_GPR8_8A_run (d s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, (regNum d).1 % 8, (regNum s).1 % 8)) (hR : e.fields.rexR = (regNum d).1 / 8)
    (hB : e.fields.rexB = (regNum s).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) :
    (step (Form.MOV_GPR8_GPR8_8A (e.decode pc σ.ds))).run σ =
      .ok ((), set8Post d (regs.get s) regs σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum s).1 / 8)) ++ Isa.bv 3 ((regNum s).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.MOV_GPR8_GPR8_8A, hdr, hsr, rexflag, hip, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs s _ hs1 hs2 regs hg]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_bind, run_Next_IP_write]
  rw [Write_GPR8_run { resetStep σ with nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's 8-bit `mov r8, r8` matches Intel's spec, in both encodings (`88 /r`, `8A /r`), for every
pair of 8-bit registers an assembler accepts. -/
theorem mov_rr8_matches (d s : Reg .W8) :
    MatchesSDM (.regular .W64 .W8 (.mov (.reg d) (.regOrMem (.reg s)))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hlen, hd1, hd2, hs1, hs2, h88 | h8A⟩ := encode_mov_rr8 d s choice _ e he
  all_goals
    have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
    have hr := set8_rel d (s₀.regs.get s) s₀ σ p.upper _ hinv hrel
    refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_mov_rr _ _ s₀ p post⟩
  · obtain ⟨hf, hrm, hR, hB⟩ := h88
    simp only [Sdm.runAt, hf]
    rw [show FormName.MOV_GPR8_GPR8_88.run = Form.MOV_GPR8_GPR8_88 from rfl,
      MOV_GPR8_88_run d s σ hinv s₀.regs hrel.gpr _ e hrm hR hB hd1 hd2 hs1 hs2, hu]
    exact Outcome.picks_ok false fun _ => ((), set8Post d (s₀.regs.get s) s₀.regs σ p.upper.toBitVec)
  · obtain ⟨hf, hrm, hR, hB⟩ := h8A
    simp only [Sdm.runAt, hf]
    rw [show FormName.MOV_GPR8_GPR8_8A.run = Form.MOV_GPR8_GPR8_8A from rfl,
      MOV_GPR8_8A_run d s σ hinv s₀.regs hrel.gpr _ e hrm hR hB hd1 hd2 hs1 hs2, hu]
    exact Outcome.picks_ok false fun _ => ((), set8Post d (s₀.regs.get s) s₀.regs σ p.upper.toBitVec)

theorem encode_mov_ri (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.mov (.reg (.low d w)) (.imm c))) choice val = some e) :
    ∃ v, val c = some v ∧ e.operandSize = w.bits ∧ e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length ∧
      e.fields.rexB = d.num / 8 ∧
      ((e.form = .MOV_GPRv_IMMz ∧ immOk w (some v) = true ∧ e.fields.modrm = some (3, 0, d.num % 8) ∧
          e.bytes.drop e.ipOffset = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat) ∨
       (e.form = .MOV_GPRv_IMMv ∧ e.fields.opcode = setLow [0xB8] d.num ∧
          e.bytes.drop e.ipOffset = leBytes w.bytes (v.toBitVec.setWidth w.bits).toNat)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, movRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  refine ⟨v, rfl, ?_⟩
  simp only [hv] at hr
  cases hi : immFields w v with
  | none =>
    simp only [hi] at hr
    cases w <;> try exact absurd hw id
    all_goals simp (config := {decide := true}) only [ite_true, ite_false, Option.map_none, Option.toList,
      List.map_nil, List.nil_append, List.not_mem_nil, List.map_cons, List.mem_singleton] at hr
    subst hr
    simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofOpReg, Place.apply, regNum, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    simp (config := {decide := true}) [setLow, leBytes] <;>
      by_cases h8 : 8 ≤ d.num <;> simp [h8]
  | some sf =>
  obtain ⟨short, full⟩ := sf
  obtain ⟨hok, hfull, -⟩ := immFields_spec w hw v short full hi
  simp only [hi] at hr
  cases w <;> try exact absurd hw id
  all_goals
    simp (config := {decide := true}) only [ite_true, ite_false, Option.map_some, Option.toList,
      List.map_nil, List.map_cons, isMem, List.mem_append, List.mem_singleton,
      show (Width.W16 == Width.W8) = false from rfl, show (Width.W32 == Width.W8) = false from rfl,
      show (Width.W64 == Width.W8) = false from rfl] at hr
    rcases hr with rfl | rfl
    all_goals
      simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.ofOpReg, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?,
        List.foldlM] at hm
      subst hm
      simp (config := {decide := true}) [setLow, leBytes, hfull, hok] <;>
        by_cases h8 : 8 ≤ d.num <;> simp [h8]

theorem MOV_IMMz_run (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, 0, d.num % 8)) (hb : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits)
    (m : Nat) (x : BitVec m)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip (Isa.Min w.bits 32)).run (resetStep σ) = .ok (⟨m, x⟩, resetStep σ)) :
    (step (Form.MOV_GPRv_IMMz (e.decode pc σ.ds))).run σ =
      .ok ((), regPost w d (x.signExtend w.bits) σ
        (pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8))) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hb, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  simp only [step, Form.MOV_GPRv_IMMz, hd, hos, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hdiv : Isa.div (Isa.Min (w.bits : Int) 32) 8 = .ok (min (w.bits : Int) 32 / 8) := by
    simp only [Isa.div, Isa.Min]; cases w <;> rfl
  have hip : (e.decode pc σ.ds).ip + (min (w.bits : Int) 32 / 8) =
      ⟨64, pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8)⟩ := rfl
  have hx : Isa.Sign_Extend ⟨m, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  simp only [hfetch, Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hx, run_bind,
    run_lift_ok, hdiv, hip, run_Next_IP_write]
  rw [Write_GPR_run_w { resetStep σ with nextIp := _ } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The register a one-byte `+r` opcode names. -/
theorem opcode_low1 (n : Nat) (b : UInt8) :
    Sliceable.slice (Isa.bv 8 (((setLow [b] n).getLast?.getD 0).toNat)) (0 : Int) (3 : Int) =
      Isa.bv 3 (n % 8) := by
  simp [setLow, Isa.bv, Sliceable.slice_mk]
  apply BitVec.eq_of_toNat_eq; simp

theorem MOV_IMMv_run (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hop : e.fields.opcode = setLow [0xB8] d.num) (hb : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits)
    (m : Nat) (x : BitVec m)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip w.bits).run (resetStep σ) = .ok (⟨m, x⟩, resetStep σ)) :
    (step (Form.MOV_GPRv_IMMv (e.decode pc σ.ds))).run σ =
      .ok ((), regPost w d (x.signExtend w.bits) σ
        (pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 ((w.bits : Int) / 8))) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++
      Sliceable.slice (e.decode pc σ.ds).opcode (0 : Int) (3 : Int) = idx d := by
    simp only [Enc.decode, Enc.context, hop, hb, opcode_low1 d.num 0xB8, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  simp only [step, Form.MOV_GPRv_IMMv, hd, hos, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hdiv : Isa.div (w.bits : Int) 8 = .ok ((w.bits : Int) / 8) := by
    simp only [Isa.div]; cases w <;> rfl
  have hip : (e.decode pc σ.ds).ip + ((w.bits : Int) / 8) =
      ⟨64, pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 ((w.bits : Int) / 8)⟩ := rfl
  have hx : Isa.Sign_Extend ⟨m, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  simp only [hfetch, Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hx, run_bind,
    run_lift_ok, hdiv, hip, run_Next_IP_write]
  rw [Write_GPR_run_w { resetStep σ with nextIp := _ } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem foldr_leBytes8 (v : Nat) : (leBytes 8 v).foldr (fun b acc => b.toNat + 256 * acc) 0 = v % 2 ^ 64 := by
  simp [leBytes, List.range_succ, Nat.shiftRight_eq_div_pow]
  omega

theorem imm_full64v (v : Int64) :
    (BitVec.ofNat 64 (((leBytes 8 v.toBitVec.toNat).foldr (fun b acc => b.toNat + 256 * acc) 0))
      ).signExtend 64 = v.toBitVec := by
  rw [foldr_leBytes8, Nat.mod_eq_of_lt v.toBitVec.isLt]; simp

/-- Kraken's `mov r, imm`: the constant's value, truncated to the width. -/
theorem interp_mov_ri [Labels] {w : Width} (d : Reg w) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.mov (.reg d) (.imm c))) st p).All post ↔
      post ⟨st.setReg d (v.toBitVec.setWidth w.bits), p.upper⟩ := by
  rw [← interp!_of_value hv]
  simp only [Kraken.run, Instr.interp, Operation.interp, Operand.interp, Effects.All]
  simp only [MachineData.set, Effects.All, BitVec.truncate]

/-- The spec's step for any encoding of `mov r, imm` at a wide width. -/
theorem mov_ri_step [Labels] (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) (p : Std.Rco Int64)
    (choice : Nat) (e : Enc)
    (he : encode (.regular .W64 w (.mov (.reg (.low d w)) (.imm c))) choice (·.value p) = some e)
    (s : MachineData) (σ : St) (hs : Setting e s p σ) :
    ∃ v, c.value p = some v ∧
      Sdm.runAt e p.lower.toBitVec σ = .ok ((), regPost w d (v.toBitVec.setWidth w.bits) σ p.upper.toBitVec) := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨v, hv, ho, h15, hle, hb, hcase⟩ := encode_mov_ri w hw d c choice _ e he
  refine ⟨v, hv, ?_⟩
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  rcases hcase with ⟨hform, hok, hrm, hd⟩ | ⟨hform, hop, hd⟩
  · have hz' : BitVec.ofInt 64 (min (w.bits : Int) 32 / 8) = BitVec.ofNat 64 (min w.bytes 4) := by
      cases w <;> first | exact absurd hw id | rfl
    have hm : (Isa.Min (w.bits : Int) 32 / 8).toNat = min w.bytes 4 := by
      cases w <;> first | exact absurd hw id | rfl
    obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ (min w.bytes 4) (Isa.Min w.bits 32) hd (by simp [leBytes]) hm h15 hle
    have hx : (BitVec.ofNat (8 * min w.bytes 4) ((leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat).foldr
        (fun b acc => b.toNat + 256 * acc) 0)).signExtend w.bits = v.toBitVec.setWidth w.bits := by
      cases w <;> first | exact absurd hw id | skip
      · exact imm_full16 v
      · exact imm_full32 v
      · exact imm_full64 v hok
    simp only [Sdm.runAt, hform]
    rw [show FormName.MOV_GPRv_IMMz.run = Form.MOV_GPRv_IMMz from rfl,
      MOV_IMMz_run w hw d σ hinv _ e hrm hb ho _ _ hf, hx, hz', ← hup]
  · have hz' : BitVec.ofInt 64 ((w.bits : Int) / 8) = BitVec.ofNat 64 w.bytes := by
      cases w <;> first | exact absurd hw id | rfl
    have hm : ((w.bits : Int) / 8).toNat = w.bytes := by
      cases w <;> first | exact absurd hw id | rfl
    obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ w.bytes w.bits hd (by simp [leBytes]) hm h15 hle
    have hx : (BitVec.ofNat (8 * w.bytes) ((leBytes w.bytes (v.toBitVec.setWidth w.bits).toNat).foldr
        (fun b acc => b.toNat + 256 * acc) 0)).signExtend w.bits = v.toBitVec.setWidth w.bits := by
      cases w <;> first | exact absurd hw id | skip
      · exact imm_full16 v
      · exact imm_full32 v
      · simpa using imm_full64v v
    simp only [Sdm.runAt, hform]
    rw [show FormName.MOV_GPRv_IMMv.run = Form.MOV_GPRv_IMMv from rfl,
      MOV_IMMv_run w hw d σ hinv _ e hop hb ho _ _ hf, hx, hz', ← hup]

/-- Kraken's `mov r, imm` at 16, 32 or 64 bits matches Intel's spec, for every constant (literal or
label), in each encoding: `C7 /0 iz` and `B8+r` with a full-width immediate (at 64 bits, `movabs`
with 8 bytes). -/
theorem mov_ri_matches (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) :
    MatchesSDM (.regular .W64 w (.mov (.reg (.low d w)) (.imm c))) := by
  refine matches_of_step _ fun p choice e he s₀ σ hs => ⟨?_⟩
  obtain ⟨v, hv, hrun⟩ := mov_ri_step w hw d c p choice e he s₀ σ hs
  obtain ⟨hinv, hrel, _⟩ := hs
  have hr := regPost_rel w hw d (v.toBitVec.setWidth w.bits) s₀ σ p.upper _ hinv hrel
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), regPost w d (v.toBitVec.setWidth w.bits) σ p.upper.toBitVec)
  exact interp_mov_ri (hv := hv) ..

/-- `mov r, imm` at a wide width is placeable with its `B8+r` form, whose length does not depend on
the immediate's value. -/
theorem mov_ri_placeable (w : Width) (hw : Wide w) (d : Reg64) (c : ConstExpr) :
    Placeable (.regular .W64 w (.mov (.reg (.low d w)) (.imm c))) := by
  refine placeable_of_row _ (row w .MOV_GPRv_IMMv [.ofOpReg (.low d w), .imm (leBytes w.bytes 0)]) fun val hp => ?_
  obtain ⟨r, hr, -⟩ := exists_row _ val hp
  simp only [instr_eqns, movRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  simp only [hv] at hr
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  obtain ⟨bs, hbs, hlen⟩ : ∃ bs, (if w == .W64 then some (leBytes 8 v.toBitVec.toNat)
      else (immFields w v).map (·.2)) = some bs ∧ bs.length = w.bytes := by
    cases w <;> try exact absurd hw id
    case W64 => exact ⟨_, rfl, by simp [leBytes]⟩
    all_goals
      cases hi : immFields _ v with
      | none => simp (config := {decide := true}) [hi] at hr
      | some sf =>
        obtain ⟨short, full⟩ := sf
        obtain ⟨-, hfull, -⟩ := immFields_spec _ hw v short full hi
        exact ⟨full, by simp (config := {decide := true}), by simp [hfull, leBytes]⟩
  refine ⟨row w .MOV_GPRv_IMMv [.ofOpReg (.low d w), .imm bs], ?_, ⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · simp only [instr_eqns, movRows, hv, hbs, h8, Bool.false_eq_true, ite_false, Option.toList, List.map_cons,
      List.map_nil, List.mem_append, List.mem_singleton, or_true]
  · exact .cons (.inl rfl) (.cons (.inr ⟨_, _, rfl, rfl, by simp [hlen, leBytes]⟩) .nil)
  · cases w <;> try exact absurd hw id
    all_goals simp (config := {decide := true}) [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits,
      FormEncoding.sizeFor, form_encoding, escOf, Place.ofOpReg, Place.apply, regNum, Fields.finish,
      Fields.rex?, List.foldlM]

theorem encode_mov_ri8 (d : Reg .W8) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (.mov (.reg d) (.imm c))) choice val = some e) :
    ∃ v, val c = some v ∧ e.bytes.drop e.ipOffset = leBytes 1 (v.toBitVec.setWidth 8).toNat ∧
      e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length ∧ e.fields.rexB = (regNum d).1 / 8 ∧
      ((regNum d).2.1 → e.rex = true) ∧ ((regNum d).2.2 → e.rex = false) ∧
      ((e.form = .MOV_GPR8_IMMb_C6r0 ∧ e.fields.modrm = some (3, 0, (regNum d).1 % 8)) ∨
       (e.form = .MOV_GPR8_IMMb_B0 ∧ e.fields.opcode = setLow [0xB0] (regNum d).1)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, movRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  cases hi : immFields .W8 v with
  | none => simp (config := {decide := true}) [hv, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  have hfull : full = leBytes 1 (v.toBitVec.setWidth 8).toNat := by
    unfold immFields at hi
    rw [show (Width.W8 == Width.W64) = false from rfl] at hi
    simp only [Bool.false_eq_true, ite_false, guard, bind, Option.bind] at hi
    split at hi <;> simp_all [BitVec.truncate, Width.bytes, Width.bits]
  refine ⟨v, rfl, ?_⟩
  simp (config := {decide := true}) only [hv, hi, ite_true, ite_false, Option.map_some, Option.toList,
    List.map_nil, List.map_cons, isMem, List.mem_append, List.mem_singleton,
    show (Width.W8 == Width.W8) = true from rfl] at hr
  rcases hr with rfl | rfl
  all_goals
    simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Width.beq_eq, Place.ofRm, Place.ofOpReg, Place.apply, List.foldlM, bind,
      Option.bind, Fields.finish, pure, decide_false, ite_false, Bool.false_or,
      Bool.false_and, reduceCtorEq, List.nil_append, List.cons_append, Option.getD_some] at hm
    split at hm
    · simp at hm
    · rename_i x hx
      simp only [Option.some.injEq] at hm
      subst hm
      obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
      simp only [Enc.rex]
      rw [hx]; simp only [Option.getD_some]
      refine ⟨by simp [hfull], ?_, by simp, by simp, ?_, ?_, by simp⟩
      · rcases x with _ | _ <;> simp [hfull, leBytes, setLow]
      · intro hh; exact h1 (by simpa using hh)
      · intro hh; exact h4 (by simpa using hh)

theorem MOV_GPR8_C6_run (d : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, 0, (regNum d).1 % 8)) (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (Form.MOV_GPR8_IMMb_C6r0 (e.decode pc σ.ds))).run σ =
      .ok ((), set8Post d (x.signExtend 8) regs σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  simp only [step, Form.MOV_GPR8_IMMb_C6r0, hdr, rexflag, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (8 : Int) = ⟨8, x.signExtend 8⟩ := by simp [Isa.Sign_Extend]
  simp only [hfetch, Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hip, hx, run_bind,
    run_Next_IP_write]
  rw [Write_GPR8_run { resetStep σ with nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem MOV_GPR8_B0_run (d : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hop : e.fields.opcode = setLow [0xB0] (regNum d).1) (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (Form.MOV_GPR8_IMMb_B0 (e.decode pc σ.ds))).run σ =
      .ok ((), set8Post d (x.signExtend 8) regs σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++
      Sliceable.slice (e.decode pc σ.ds).opcode (0 : Int) (3 : Int) =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hop, hB, opcode_low1 _ 0xB0]
  simp only [step, Form.MOV_GPR8_IMMb_B0, hdr, rexflag, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (8 : Int) = ⟨8, x.signExtend 8⟩ := by simp [Isa.Sign_Extend]
  simp only [hfetch, Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hip, hx, run_bind,
    run_Next_IP_write]
  rw [Write_GPR8_run { resetStep σ with nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's 8-bit `mov r8, imm8` matches Intel's spec, for every 8-bit register and constant, in
both encodings (`C6 /0 ib`, `B0+r ib`). -/
theorem mov_ri8_matches (d : Reg .W8) (c : ConstExpr) :
    MatchesSDM (.regular .W64 .W8 (.mov (.reg d) (.imm c))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, hd, h15, hle, hB, hd1, hd2, hcase⟩ := encode_mov_ri8 d c choice _ e he
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hσ := Inv_resetStep σ hinv
  obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrel.pc _ 1 8 hd (by simp [leBytes]) rfl h15 hle
  have hrun : Sdm.runAt e p.lower.toBitVec σ =
      .ok ((), set8Post d (v.toBitVec.setWidth 8) s₀.regs σ p.upper.toBitVec) := by
    rcases hcase with ⟨hform, hrm⟩ | ⟨hform, hop⟩
    · simp only [Sdm.runAt, hform]
      rw [show FormName.MOV_GPR8_IMMb_C6r0.run = Form.MOV_GPR8_IMMb_C6r0 from rfl,
        MOV_GPR8_C6_run d σ hinv s₀.regs hrel.gpr _ e hrm hB hd1 hd2 _ hf, imm8, ← hup]
    · simp only [Sdm.runAt, hform]
      rw [show FormName.MOV_GPR8_IMMb_B0.run = Form.MOV_GPR8_IMMb_B0 from rfl,
        MOV_GPR8_B0_run d σ hinv s₀.regs hrel.gpr _ e hop hB hd1 hd2 _ hf, imm8, ← hup]
  have hr := set8_rel d (v.toBitVec.setWidth 8) s₀ σ p.upper _ hinv hrel
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), set8Post d (v.toBitVec.setWidth 8) s₀.regs σ p.upper.toBitVec)
  exact interp_mov_ri (hv := hv) ..

/-- `mov r8, imm8` is placeable with its `B0+r ib` form. -/
theorem mov_ri8_placeable (d : Reg .W8) (c : ConstExpr) :
    Placeable (.regular .W64 .W8 (.mov (.reg d) (.imm c))) := by
  refine placeable_of_row _ (row .W8 .MOV_GPR8_IMMb_B0 [.ofOpReg d, .imm (leBytes 1 0)]) fun val hp => ?_
  obtain ⟨r, hr, -⟩ := exists_row _ val hp
  simp only [instr_eqns, movRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  cases hi : immFields .W8 v with
  | none => simp (config := {decide := true}) [hv, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  have hfull : full = leBytes 1 (v.toBitVec.setWidth 8).toNat := by
    unfold immFields at hi
    rw [show (Width.W8 == Width.W64) = false from rfl] at hi
    simp only [Bool.false_eq_true, ite_false, guard, bind, Option.bind] at hi
    split at hi <;> simp_all [BitVec.truncate, Width.bytes, Width.bits]
  refine ⟨row .W8 .MOV_GPR8_IMMb_B0 [.ofOpReg d, .imm full], ?_, ⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · simp (config := {decide := true}) [instr_eqns, movRows, hv, hi]
  · exact .cons (.inl rfl) (.cons (.inr ⟨_, _, rfl, rfl, by simp [hfull, leBytes]⟩) .nil)
  · cases d with
    | low q => cases q <;> simp (config := {decide := true}) [Row.encode, row, formRow, FormName.opcodeBytes,
        FormName.digits, FormEncoding.sizeFor, form_encoding, escOf, Place.ofOpReg, Place.apply, regNum,
        Reg64.num, Fields.finish, Fields.rex?, List.foldlM]
    | _ => simp (config := {decide := true}) [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits,
        FormEncoding.sizeFor, form_encoding, escOf, Place.ofOpReg, Place.apply, regNum, Fields.finish,
        Fields.rex?, List.foldlM]

/-- Kraken's `mov r, m`: the load at `memAddr` must succeed. -/
theorem interp_mov_rm [Labels] {aw w : Width} (dr : Reg w) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.value p = some dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.mov (.reg dr) (.regOrMem (.mem m)))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      Pick.all false fun _ => post ⟨st.setReg dr (BitVec.ofInt w.bits i), p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.load,
    MachineData.set, Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Effects.All]
  | some i => simp only [Effects.All, Pick.all, Option.some.injEq, exists_eq_left', Bool.false_eq_true, ite_false]

theorem encode_mov_rm {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (d : Reg64) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.mov (.reg (.low d w)) (.regOrMem (.mem m)))) choice val = some e)
    (hmo : e.form ≠ moffsForm w true) :
    e.form = .MOV_GPRv_MEMv_1 ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := mov_rows_aw haw w _ _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [movRows, h8, Bool.false_eq_true, ite_false, List.map_cons, List.mem_cons] at hr
  rcases hr with rfl | hr
  case inr =>
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact absurd ((Row.encode_form _ _ _ e he).trans (moffsRows_form _ _ _ _ r' hr')) hmo
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low d w)) m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding], rfl⟩) e he
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  refine ⟨by simp [hf, Row.withAsz, row, formRow], ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl],
    by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id |
    simp (config := {decide := true}) [Row.withAsz, row, formRow, form_encoding, FormEncoding.sizeFor]

/-- What `mov r, m` does once the operand has been read. -/
def movLoadTail (d : Reg64) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Write_GPR (idx d) v
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `mov r, r/m` memory form (`8B /r`), up to the memory read. -/
theorem MOV_GPRv_MEMv_step (w : Width) (d : Reg64) (σ : St) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOV_GPRv_MEMv_1 (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (movLoadTail d nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_os : (e.decodeA pc σ.ds).operand_size = w.bits := by simp [Enc.decodeA, Enc.decode, ho]
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.MOV_GPRv_MEMv_1, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, Outcome.bind_assoc,
    movLoadTail, run_bind]

theorem movLoadTail_run (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (v : BitVec w.bits) :
    (movLoadTail d nip ⟨w.bits, v⟩).run (resetStep σ) = .ok ((), regPost w d v σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [movLoadTail, run_bind, Outcome.bind, run_Next_IP_write]
  rw [Write_GPR_run_w { resetStep σ with nextIp := _ } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's `mov r, m` matches Intel's spec at 16, 32 and 64 bits, for every memory operand in
scope, at either address size, in its ModRM encoding (`8B /r`); `Moffs.lean` adds the `moffs` one. -/
theorem mov_rm_modrm [Labels] {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (d : Reg64) (m : AddrExpr)
    (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular aw w (.mov (.reg (.low d w)) (.regOrMem (.mem m)))) choice (·.value p) = some e)
    (s₀ : MachineData) (σ : St) (hs : Setting e s₀ p σ) (hmo : e.form ≠ moffsForm w true) :
    MemStepA (.regular aw w (.mov (.reg (.low d w)) (.regOrMem (.mem m)))) e s₀ p σ := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  refine MemStepG.ofPicks ?_
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_mov_rm haw w hw d m choice _ e he hmo
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MOV_GPRv_MEMv_step w d σ p.lower.toBitVec e md rm hrm hR ho haw hasz _ _ hEA
  refine ⟨_, w, seg, _, .Memory_Read, _, false, fun i _ => regPost w d (BitVec.ofInt w.bits i) σ p.upper.toBitVec,
    fun i _ => ⟨s₀.setReg (.low d w) (BitVec.ofInt w.bits i), p.upper⟩,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform]; exact hstep, interp_mov_rm _ m s₀ p dp hd, fun i _ => ?_⟩
  have hr := regPost_rel w hw d (BitVec.ofInt w.bits i) s₀ σ p.upper _ hinv hrel
  refine ⟨?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
  rw [movLoadTail_run w hw d σ hinv _ _]
  exact Outcome.picks_ok false fun _ => ((), regPost w d (BitVec.ofInt w.bits i) σ p.upper.toBitVec)

theorem encode_mov_rm8 {aw : Width} (haw : AddrW aw) (dr : Reg .W8) (m : AddrExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.regular aw .W8 (.mov (.reg dr) (.regOrMem (.mem m)))) choice val = some e)
    (hmo : e.form ≠ moffsForm .W8 true) :
    e.form = .MOV_GPR8_MEMb_1 ∧ ((regNum dr).2.1 → e.rex = true) ∧ ((regNum dr).2.2 → e.rex = false) ∧
    e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, (regNum dr).1 % 8, rm) ∧ e.fields.rexR = (regNum dr).1 / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := mov_rows_aw haw .W8 _ _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  have h8 : (Width.W8 == .W8) = true := rfl
  simp only [movRows, h8, ite_true, List.map_cons, List.mem_cons] at hr
  rcases hr with rfl | hr
  case inr =>
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact absurd ((Row.encode_form _ _ _ e he).trans (moffsRows_form _ _ _ _ r' hr')) hmo
  obtain ⟨hf, -, ⟨y, hy⟩, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg dr) m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding], rfl⟩) e he
  obtain ⟨h1, h2⟩ := Enc.rex_of_fields e y hy
  simp only [hfl, Place.regBits_ofReg] at h1 h2
  refine ⟨by simp [hf, Row.withAsz, row, formRow], h1, h2, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl],
    by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-- What `mov r8, m8` does once the operand has been read. -/
def movLoadTail8 (d : Reg .W8) (rex : Bool) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Write_GPR8 ((Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8)) rex v
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `mov r8, r/m8` memory form (`8A /r`), up to the memory read. -/
theorem MOV_GPR8_MEMb_step (d : Reg .W8) (σ : St) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, (regNum d).1 % 8, rm)) (hrexR : e.fields.rexR = (regNum d).1 / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOV_GPR8_MEMb_1 (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8.bits : Nat) : Int)).run (resetStep σ)).bind fun r =>
          (movLoadTail8 d e.rex nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.MOV_GPR8_MEMb_1, hd_as, hd_mod, hd_rm, hd_ip, hd_reg, rexflagA, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, Outcome.bind_assoc,
    movLoadTail8, run_bind]
  rfl

theorem movLoadTail8_run (d : Reg .W8) (rex : Bool) (hd1 : (regNum d).2.1 → rex = true)
    (hd2 : (regNum d).2.2 → rex = false) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (nip : BitVec 64) (v : BitVec 8) :
    (movLoadTail8 d rex nip ⟨8, v⟩).run (resetStep σ) = .ok ((), set8Post d v regs σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [movLoadTail8, run_bind, Outcome.bind, run_Next_IP_write]
  rw [Write_GPR8_run { resetStep σ with nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's 8-bit `mov r8, m` matches Intel's spec, for every 8-bit register and memory operand in
scope, in its ModRM encoding (`8A /r`). -/
theorem mov_rm8_modrm [Labels] {aw : Width} (haw : AddrW aw) (dr : Reg .W8) (m : AddrExpr) (p : Std.Rco Int64)
    (choice : Nat) (e : Enc)
    (he : encode (.regular aw .W8 (.mov (.reg dr) (.regOrMem (.mem m)))) choice (·.value p) = some e)
    (s₀ : MachineData) (σ : St) (hs : Setting e s₀ p σ) (hmo : e.form ≠ moffsForm .W8 true) :
    MemStepA (.regular aw .W8 (.mov (.reg dr) (.regOrMem (.mem m)))) e s₀ p σ := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  refine MemStepG.ofPicks ?_
  obtain ⟨hform, hd1, hd2, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_mov_rm8 haw dr m choice _ e he hmo
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MOV_GPR8_MEMb_step dr σ p.lower.toBitVec e md rm hrm hR haw hasz _ _ hEA
  refine ⟨_, .W8, seg, _, .Memory_Read, _, false, fun i _ => set8Post dr (BitVec.ofInt 8 i) s₀.regs σ p.upper.toBitVec,
    fun i _ => ⟨s₀.setReg dr (BitVec.ofInt 8 i), p.upper⟩,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform]; exact hstep, interp_mov_rm _ m s₀ p dp hd, fun i _ => ?_⟩
  have hr := set8_rel dr (BitVec.ofInt 8 i) s₀ σ p.upper _ hinv hrel
  refine ⟨?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
  rw [movLoadTail8_run dr _ hd1 hd2 σ hinv s₀.regs hrel.gpr _ _]
  exact Outcome.picks_ok false fun _ => ((), set8Post dr (BitVec.ofInt 8 i) s₀.regs σ p.upper.toBitVec)


/-- The state after Intel's `mov` stores `v` at `A`, ending at `nip`. -/
def movMemPost (w : Width) (A : BitVec 64) (v : BitVec w.bits) (σ : St) (nip : BitVec 64) : St :=
  { σ with
    mem := σ.mem.storeBytes A (wbytes w.bytes v)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- Kraken's state after `mov` stores `v` at `A`. -/
def movMemK (w : Width) (A : BitVec 64) (v : BitVec w.bits) (s : MachineData) (pc : Int64) : MachineState :=
  ⟨{ s with dmem := Mem.storeInt s.dmem A w.bytes v.toInt }, pc⟩

theorem movMem_rel (w : Width) (A : BitVec 64) (v : BitVec w.bits) (s : MachineData) (σ : St) (pc pc' : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (j : Int) (hload : Mem.loadInt s.dmem A w.bytes = some j) :
    Inv (movMemPost w A v σ pc.toBitVec) ∧ Rel (movMemK w A v s pc) (movMemPost w A v σ pc.toBitVec) := by
  refine ⟨Inv_data σ hinv _ _ _ _ _ _, ?_⟩
  obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
  refine { hrel with pc := rfl, mem := ?_, memLow := ?_ }
  · simp only [movMemPost, movMemK, Mem.storeInt, hm]; exact congrArg _ (wbytes_eq_w w v)
  · simp only [movMemK, Mem.storeInt]
    exact low_storeBytes s.dmem hlow A w.bytes j hload _ (Int.toBytes_length _ _)

/-- A step that stores `v` at `A` with nothing read first: the spec's store faults exactly where
Kraken's is unmapped. -/
theorem movStore_step [Labels] {run : Enc → BitVec 64 → St → Outcome (Unit × St)} (i : Instr) (e : Enc)
    (s : MachineData) (p : Std.Rco Int64) (σ : St)
    (hinv : Inv σ) (hrel : Rel ⟨s, p.lower⟩ σ) (w : Width) (seg : Segment) (hseg : NullData seg)
    (A : BitVec 64) (v : BitVec w.bits)
    (hrun : run e p.lower.toBitVec σ =
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨w.bits, v⟩).run (popStart σ p.upper.toBitVec)).bind fun r => setMemTail.run r.2)
    (hK : ∀ post, (Kraken.run i s p).All post ↔
      (∃ j, Mem.loadInt s.dmem A w.bytes = some j) ∧ Pick.all false (fun _ => post (movMemK w A v s p.upper))) :
    FaultStepG run i e s p σ := by
  refine ⟨∃ j, Mem.loadInt s.dmem A w.bytes = some j, false, fun _ => movMemPost w A v σ p.upper.toBitVec,
    fun _ => movMemK w A v s p.upper, hK, fun hQ P => ?_, fun ⟨j, hj⟩ => ?_⟩
  · cases hl : Mem.loadInt s.dmem A w.bytes with
    | some j => exact absurd ⟨j, hl⟩ hQ
    | none =>
      rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Write_fault_w w _ (popStart_inv σ _ hinv) s.dmem hrel.mem seg hseg A hl v _
  · have hr := movMem_rel w A v s σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    have hdet := (Logical_Mem_Write_det_w w _ (popStart_inv σ p.upper.toBitVec hinv) s.dmem hrel.mem hrel.memLow
      seg hseg A j hj v).bind_det (f := fun r => setMemTail.run r.2) (b := ((), movMemPost w A v σ p.upper.toBitVec))
      (by simp only [setMemTail, run_bind, run_Branch_Taken, Outcome.bind]; rfl)
    rw [hrun]
    exact hdet.all P

/-- Kraken's `mov m, r`: the store must succeed. -/
theorem interp_mov_mr [Labels] {aw w : Width} (m : AddrExpr) (r : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.value p = some dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.mov (.mem m) (.regOrMem (.reg r)))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some j) ∧
      Pick.all false (fun _ => post (movMemK w (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) (st.regs.get r) st
        p.upper)) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
    Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.store,
    Effects.All_require_write_access]
  split
  · rename_i j hj; simp only [Effects.All, Pick.all, hj]; exact ⟨fun h => ⟨⟨j, rfl⟩, h⟩, fun h => h.2⟩
  · rename_i hj; simp [Effects.All, hj]

theorem encode_mov_mr {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (s : Reg64)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.mov (.mem m) (.regOrMem (.reg (.low s w))))) choice val = some e)
    (hmo : e.form ≠ moffsForm w false) :
    e.form = .MOV_MEMv_GPRv_1 ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, s.num % 8, rm) ∧ e.fields.rexR = s.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := mov_rows_aw haw w _ _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [movRows, h8, Bool.false_eq_true, ite_false, List.map_cons, List.mem_cons] at hr
  rcases hr with rfl | hr
  case inr =>
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact absurd ((Row.encode_form _ _ _ e he).trans (moffsRows_form _ _ _ _ r' hr')) hmo
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low s w)) m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding], rfl⟩) e he
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  refine ⟨by simp [hf, Row.withAsz, row, formRow], ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl],
    by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id |
    simp (config := {decide := true}) [Row.withAsz, row, formRow, form_encoding, FormEncoding.sizeFor]

/-- The spec's `mov r/m, r` memory form (`89 /r`), up to the store. -/
theorem MOV_MEMv_GPRv_step (w : Width) (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hrexR : e.fields.rexR = s.num / 8)
    (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOV_MEMv_GPRv_1 (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩).run (popStart σ nip)).bind
          fun r => setMemTail.run r.2 := by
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
  simp only [step, Form.MOV_MEMv_GPRv_1, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, hH, slice_low, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, run_bind,
    run_Next_IP_write]
  rfl

/-- Kraken's `mov m, r` matches Intel's spec at 16, 32 and 64 bits, for every memory operand in
scope, in its ModRM encoding (`89 /r`): nothing is read first, and the store faults on both sides or
on neither. -/
theorem mov_mr_modrm [Labels] {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (s : Reg64)
    (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular aw w (.mov (.mem m) (.regOrMem (.reg (.low s w))))) choice (·.value p) = some e)
    (s₀ : MachineData) (σ : St) (hs : Setting e s₀ p σ) (hmo : e.form ≠ moffsForm w false) :
    FaultStepA (.regular aw w (.mov (.mem m) (.regOrMem (.reg (.low s w))))) e s₀ p σ := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_mov_mr haw w hw m s choice _ e he hmo
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MOV_MEMv_GPRv_step w s σ hinv p.lower.toBitVec e md rm hrm hR ho haw hasz _ _ hEA
  have hx : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, hrel.gpr]
  refine movStore_step _ e s₀ p σ hinv hrel w seg hseg _ (s₀.regs.get (.low s w)) ?_ (interp_mov_mr m _ s₀ p dp hd)
  simp only [Sdm.runAtA, hform]
  rw [show FormName.MOV_MEMv_GPRv_1.run = Form.MOV_MEMv_GPRv_1 from rfl, hstep, hx]

theorem encode_mov_mr8 {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : Reg .W8) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.regular aw .W8 (.mov (.mem m) (.regOrMem (.reg s)))) choice val = some e)
    (hmo : e.form ≠ moffsForm .W8 false) :
    e.form = .MOV_MEMb_GPR8_1 ∧ ((regNum s).2.1 → e.rex = true) ∧ ((regNum s).2.2 → e.rex = false) ∧
    e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, (regNum s).1 % 8, rm) ∧ e.fields.rexR = (regNum s).1 / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := mov_rows_aw haw .W8 _ _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  have h8 : (Width.W8 == .W8) = true := rfl
  simp only [movRows, h8, ite_true, List.map_cons, List.mem_cons] at hr
  rcases hr with rfl | hr
  case inr =>
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact absurd ((Row.encode_form _ _ _ e he).trans (moffsRows_form _ _ _ _ r' hr')) hmo
  obtain ⟨hf, -, ⟨y, hy⟩, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg s) m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding], rfl⟩) e he
  obtain ⟨h1, h2⟩ := Enc.rex_of_fields e y hy
  simp only [hfl, Place.regBits_ofReg] at h1 h2
  refine ⟨by simp [hf, Row.withAsz, row, formRow], h1, h2, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl],
    by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-- The spec's `mov r/m8, r8` memory form (`88 /r`), up to the store. -/
theorem MOV_MEMb_GPR8_step (s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, (regNum s).1 % 8, rm)) (hrexR : e.fields.rexR = (regNum s).1 / 8)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOV_MEMb_GPR8_1 (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨Width.W8.bits, regs.get s⟩).run (popStart σ nip)).bind
          fun r => setMemTail.run r.2 := by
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
  simp only [step, Form.MOV_MEMb_GPR8_1, hd_as, hd_mod, hd_rm, hd_ip, hd_reg, rexflagA, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind]
  rw [Read_GPR8_run (resetStep σ) hlma hcs s _ hs1 hs2 regs hg']
  simp only [Outcome.bind, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, run_bind,
    run_Next_IP_write]
  rfl

/-- Kraken's 8-bit `mov m, r8` matches Intel's spec, for every 8-bit register and memory operand in
scope, in its ModRM encoding (`88 /r`). -/
theorem mov_mr8_modrm [Labels] {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : Reg .W8) (p : Std.Rco Int64)
    (choice : Nat) (e : Enc)
    (he : encode (.regular aw .W8 (.mov (.mem m) (.regOrMem (.reg s)))) choice (·.value p) = some e)
    (s₀ : MachineData) (σ : St) (hs : Setting e s₀ p σ) (hmo : e.form ≠ moffsForm .W8 false) :
    FaultStepA (.regular aw .W8 (.mov (.mem m) (.regOrMem (.reg s)))) e s₀ p σ := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨hform, hs1, hs2, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_mov_mr8 haw m s choice _ e he hmo
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ :=
    MOV_MEMb_GPR8_step s σ hinv s₀.regs hrel.gpr p.lower.toBitVec e md rm hrm hR hs1 hs2 haw hasz _ _ hEA
  refine movStore_step _ e s₀ p σ hinv hrel .W8 seg hseg _ (s₀.regs.get s) ?_ (interp_mov_mr m _ s₀ p dp hd)
  simp only [Sdm.runAtA, hform]
  rw [show FormName.MOV_MEMb_GPR8_1.run = Form.MOV_MEMb_GPR8_1 from rfl, hstep]

theorem encode_mov_mi {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (c : ConstExpr) (choice : Nat)
    (val : Val) (e : Enc) (he : encode (.regular aw w (.mov (.mem m) (.imm c))) choice val = some e) :
    ∃ v, val c = some v ∧ immOk w (some v) = true ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, 0, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat ∧ e.bytes.length ≤ 15 ∧
        ((e.form = .MOV_MEMv_IMMz_1 ∧ Wide w) ∨ (e.form = .MOV_MEMb_IMMb_1 ∧ w = .W8)) := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr' := mov_rows_aw haw w _ _ val r hr
  clear hr
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  generalize (aw == .W32) = a at he ⊢
  simp only [movRows] at hr
  cases hvc : val c with
  | none => simp [hvc] at hr
  | some v =>
  cases hi : immFields w v with
  | none => simp [hvc, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  have hok : immOk w (some v) = true := by
    have := immFields_isSome w v; rw [hi] at this; simpa using this.symm
  have hfull : full = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat := by
    cases w
    · exact (immFields_w8 v short full hi).2
    all_goals exact (immFields_spec _ (by trivial) v short full hi).2.1
  simp only [hvc, hi, List.append_nil, List.mem_singleton, isMem] at hr
  subst hr
  refine ⟨v, rfl, hok, ?_⟩
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit 0) trivial m full
      (by cases a <;> cases w <;>
        simp (config := {decide := true}) [hfull, leBytes, row, formRow, form_encoding])
      (Or.inr (by cases w <;> rfl)) e he
  refine ⟨?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl],
    pre, hpre, by rw [hb, hfull], h15, ?_⟩
  -- Each width's row is concrete: checking these by evaluation is cheap, while `simp` unfolding the
  -- generated `FormName.encoding` is not.
  · rw [ho]; cases w <;> rfl
  · rw [hf]; cases w
    · exact Or.inr ⟨rfl, rfl⟩
    all_goals exact Or.inl ⟨rfl, trivial⟩

/-- Kraken's `mov m, imm`, where the constant has value `v`: the store must succeed. -/
theorem interp_mov_mi [Labels] (aw w : Width) (m : AddrExpr) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.value p = some dp) {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.mov (.mem m) (.imm c))) st p).All post ↔
    (∃ j, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some j) ∧
      Pick.all false (fun _ => post (movMemK w (memAddrA aw st.regs.get64 p.upper.toBitVec m dp)
        (v.toBitVec.setWidth w.bits) st p.upper)) := by
  rw [← interp!_of_value hv]
  simp only [Kraken.run, Instr.interp, Operation.interp, Operand.interp, Effects.All]
  simp only [MachineData.set]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.store,
    Effects.All_require_write_access, BitVec.truncate]
  split
  · rename_i j hj; simp only [Effects.All, Pick.all, hj]; exact ⟨fun h => ⟨⟨j, rfl⟩, h⟩, fun h => h.2⟩
  · rename_i hj; simp [Effects.All, hj]

/-- The spec's `mov r/m, imm` (`C7 /0 iz`) memory form, up to the store. -/
theorem MOV_MEMv_IMMz_step (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, 0, rm)) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip upper : BitVec 64)
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8) = upper) (n : Nat) (x : BitVec n)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ (Isa.Min w.bits 32)).run (resetStep σ) = .ok (⟨n, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOV_MEMv_IMMz_1 (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨w.bits, x.signExtend w.bits⟩).run (popStart σ upper)).bind
          fun r => setMemTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hx : Isa.Sign_Extend ⟨n, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  have hdiv : Isa.div (Isa.Min (w.bits : Int) 32) 8 = .ok (min (w.bits : Int) 32 / 8) := by
    simp only [Isa.div, Isa.Min]; cases w <;> rfl
  have hip : (⟨64, nip⟩ : Bits) + (min (w.bits : Int) 32 / 8) = ⟨64, upper⟩ := by rw [← hup]; rfl
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.MOV_MEMv_IMMz_1, hd_as, hd_os, hd_mod, hd_rm, hd_ip, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hx, run_lift_ok, hdiv, hip, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true,
    ite_false, run_bind, run_Next_IP_write]
  rfl

/-- The spec's `mov r/m8, imm8` (`C6 /0 ib`) memory form, up to the store. -/
theorem MOV_MEMb_IMMb_step (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, 0, rm)) (ho : e.operandSize = 8) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip upper : BitVec 64)
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + 1#64 = upper) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOV_MEMb_IMMb_1 (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨Width.W8.bits, x.signExtend 8⟩).run (popStart σ upper)).bind
          fun r => setMemTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, -, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm .W8 ho haw hasz
  have hx : Isa.Sign_Extend ⟨8, x⟩ (8 : Int) = ⟨8, x.signExtend 8⟩ := by simp [Isa.Sign_Extend]
  have hip : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.MOV_MEMb_IMMb_1, hd_as, hd_mod, hd_rm, hd_ip, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hx, hip, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true,
    ite_false, run_bind, run_Next_IP_write]
  rfl

/-- Kraken's `mov m, imm` matches Intel's spec at every width, for every constant (literal or label)
and every memory operand in scope (`C6 /0 ib`, `C7 /0 iz`): the store faults on both sides or on
neither. -/
theorem mov_mi_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.regular aw w (.mov (.mem m) (.imm c))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨v, hv, hok, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15, hcase⟩ :=
    encode_mov_mi haw w m c choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre _ hbytes h15
  rw [hpre] at hEA
  have hσ := Inv_resetStep σ hinv
  have hplaced' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hhead : (pre ++ tail).length = pre.length + tail.length := List.length_append
  have hK : ∀ post, (Kraken.run (.regular aw w (.mov (.mem m) (.imm c))) s₀ p).All post ↔
      (∃ j, Mem.loadInt s₀.dmem (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) w.bytes = some j) ∧
      Pick.all false (fun _ => post (movMemK w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp)
        (v.toBitVec.setWidth w.bits) s₀ p.upper)) := by
    intro post; rw [interp_mov_mi aw w m c s₀ p dp hd post (hv := hv)]
  rcases hcase with ⟨hform, hw⟩ | ⟨hform, rfl⟩
  · have hz' : BitVec.ofInt 64 (min (w.bits : Int) 32 / 8) = BitVec.ofNat 64 (min w.bytes 4) := by
      cases w <;> first | exact absurd hw id | rfl
    have hm' : (Isa.Min (w.bits : Int) 32 / 8).toNat = min w.bytes 4 := by
      cases w <;> first | exact absurd hw id | rfl
    obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrel.pc _ _ (min w.bytes 4) (Isa.Min w.bits 32) hbytes
      (by simp [leBytes]) hm' h15
    rw [hhead, hpre] at hf hup
    have hx : (BitVec.ofNat (8 * min w.bytes 4) ((leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat).foldr
        (fun b acc => b.toNat + 256 * acc) 0)).signExtend w.bits = v.toBitVec.setWidth w.bits := by
      cases w <;> first | exact absurd hw id | skip
      · exact imm_full16 v
      · exact imm_full32 v
      · exact imm_full64 v hok
    obtain ⟨seg, hseg, hs⟩ := MOV_MEMv_IMMz_step w σ _ e _ _ hrm ho haw hasz _ _ _ hEA (by rw [hz', hup]) _ _ hf
    refine movStore_step _ e s₀ p σ hinv hrel w seg hseg _ _ ?_ hK
    simp only [Sdm.runAtA, hform]
    rw [show FormName.MOV_MEMv_IMMz_1.run = Form.MOV_MEMv_IMMz_1 from rfl, hs, hx]
  · rw [show min Width.W8.bytes 4 = 1 from rfl] at hbytes
    obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrel.pc _ _ 1 8 hbytes (by simp [leBytes]) rfl h15
    rw [hhead, hpre] at hf hup
    obtain ⟨seg, hseg, hs⟩ := MOV_MEMb_IMMb_step σ _ e _ _ hrm ho haw hasz _ _ _ hEA hup.symm _ hf
    refine movStore_step _ e s₀ p σ hinv hrel .W8 seg hseg _ _ ?_ hK
    simp only [Sdm.runAtA, hform]
    rw [show FormName.MOV_MEMb_IMMb_1.run = Form.MOV_MEMb_IMMb_1 from rfl, hs, imm8]

/-- `mov m, imm` has one row, like the one with a zero immediate, which encodes wherever the
instruction is encodable. -/
theorem mov_mi_like (w : Width) (m : AddrExpr) (c : ConstExpr) (val : Val)
    (hp : ((Instr.regular .W64 w (.mov (.mem m) (.imm c))).inScope &&
      (Instr.regular .W64 w (.mov (.mem m) (.imm c))).isEncodable val) = true) :
    ∃ r ∈ rows (.regular .W64 w (.mov (.mem m) (.imm c))) val,
      r.Like (row w (if w = .W8 then .MOV_MEMb_IMMb_1 else .MOV_MEMv_IMMz_1)
        [.ofRm (RegOrMem.mem (w := w) m), .imm (leBytes (min w.bytes 4) 0)]) ∧
      (r.encode val false).isSome := by
  let fm : FormName := if w = .W8 then .MOV_MEMb_IMMb_1 else .MOV_MEMv_IMMz_1
  obtain ⟨r, hr, hs⟩ := exists_row _ val hp
  simp only [instr_eqns, movRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  cases hi : immFields w v with
  | none => simp [hv, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  have hfull : full = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat := by
    cases w
    · exact (immFields_w8 v short full hi).2
    all_goals exact (immFields_spec _ (by trivial) v short full hi).2.1
  simp only [hv, hi, List.append_nil, List.mem_singleton, isMem] at hr
  subst hr
  have hlike : Places.Like [Place.ofRm (RegOrMem.mem (w := w) m), .imm full]
      [Place.ofRm (RegOrMem.mem (w := w) m), .imm (leBytes (min w.bytes 4) 0)] :=
    .cons (.inl rfl) (.cons (.inr ⟨_, _, rfl, rfl, by simp [hfull, leBytes]⟩) .nil)
  refine ⟨_, by simp only [instr_eqns, movRows, hv, hi, List.append_nil, isMem, List.mem_singleton], ?_, hs⟩
  cases w <;> exact ⟨rfl, rfl, rfl, Places.Like.append_left hlike _⟩

/-- `mov m, imm` is placeable with its one row and a 32-bit displacement, whose length depends on
neither value. -/
theorem mov_mi_placeable (w : Width) (m : AddrExpr) (c : ConstExpr) :
    Placeable (.regular .W64 w (.mov (.mem m) (.imm c))) :=
  placeable_of_row _ _ (mov_mi_like w m c)

/-- `mov m, imm` at a 32-bit address size, with a memory operand in scope there, is placeable with
its row at 64 bits and a `67`. -/
theorem mov32_mi_placeable (w : Width) (m : AddrExpr) (c : ConstExpr) (hm : m.inScope32 = true) :
    Placeable (.regular .W32 w (.mov (.mem m) (.imm c))) :=
  placeable_of_rows32 _ (.regular .W64 w (.mov (.mem m) (.imm c))) (some m) _ (fun _ => rfl) hm (fun _ => rfl)
    (by rw [inScope_mov]; exact inScope_of_memOf32 (.mem m : RegOrMem w) (.imm c) hm) (mov_mi_like w m c)

end KrakenSDM.Spec
