module

public import KrakenSDM.Proofs.Bswap
public import KrakenSDM.Proofs.Add8
public import KrakenSDM.Proofs.Jcc
public import KrakenSDM.Proofs.Encodable
import all Kraken.Mem

open Kraken.X64

/-!
# `setcc`

Soundness and completeness of Kraken's `setcc` (`0F 90+cc`) for every condition, into every 8-bit
register an assembler accepts (`ah`..`bh` without REX, `spl`..`dil` and `r8b`..`r15b` with it) and
into every memory operand in scope. The condition is evaluated as for `jcc` (`Condition_Holds_run`).

Into memory nothing is read first, and the store can fault: `matches_of_fault` (`Glue.lean`) states
that step, the spec faulting exactly where Kraken's store is unmapped.
-/

@[expose] public section

namespace KrakenSDM.Spec


/-- The body every generated `SET*_GPR8` form shares. -/
def setRForm (d : Decode) : M Unit := do
  let cond := (Sliceable.slice d.opcode (0 : Int) (4 : Int))
  if (← cond_LockPrefix d.context) then Isa.raise 6
  Next_IP_write d.ip
  let result := (← Instr_SETcc cond)
  Write_GPR8 ((d.context.rex_b4 ++ d.context.rex_b3) ++ d.rm) (Logic.or (Logic.or (Logic.or d.context.rex_prefix_present
    d.context.rex2_prefix_present) d.context.vex_prefix_present) d.context.evex_prefix_present) result

theorem set_form_r (cc : CondCode) : (cc.setForm false).run = setRForm := by
  cases cc <;> rfl

/-- The byte `setcc` writes. -/
def setVal (b : Bool) : BitVec 8 := BitVec.ofNat 8 b.toNat

theorem Instr_SETcc_run (cc : CondCode) (σ : St) :
    (Instr_SETcc (Isa.bv 4 cc.nibble)).run σ = .ok (⟨8, setVal (cc.interp (flagsOf σ.rflags))⟩, σ) := by
  simp only [Instr_SETcc, run_bind, Condition_Holds_run, Outcome.bind, run_pure]
  cases cc.interp (flagsOf σ.rflags) <;> rfl

/-- The state after Intel writes `v` to 8-bit register `d`, whose register file is `regs`. -/
def set8Post (d : Reg .W8) (v : BitVec 8) (regs : Reg64s) (σ : St) (nip : BitVec 64) : St :=
  { σ with
    gpr := update σ.gpr d.base.fin ((regs.set d v).get64 d.base)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem set8_rel (d : Reg .W8) (v : BitVec 8) (s : MachineData) (σ : St) (pc pc' : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (set8Post d v s.regs σ pc.toBitVec) ∧ Rel ⟨s.setReg d v, pc⟩ (set8Post d v s.regs σ pc.toBitVec) := by
  refine ⟨Inv_data σ hinv _ _ _ _ _ _, ?_⟩
  refine { hrel with gpr := fun r => ?_, pc := rfl }
  simp only [set8Post, MachineData.setReg, update_fin]
  split
  · subst_vars; rfl
  · rw [Reg64s.get64_set_other _ _ _ _ (by assumption)]; exact hrel.gpr r

/-- Kraken's `setcc r8`. -/
theorem interp_set_r [Labels] (cc : CondCode) (d : Reg .W8) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 .W8 (.setcc cc (.reg d))) st p).All post ↔
      post ⟨st.setReg d (setVal (cc.interp st.status)), p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, MachineData.set, Kraken.Effects.All]
  rfl

theorem encode_set_r (cc : CondCode) (d : Reg .W8) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (.setcc cc (.reg d))) choice val = some e) :
    e.form.run = setRForm ∧ e.bytes.length = e.ipOffset ∧ e.fields.modrm = some (3, 0, (regNum d).1 % 8) ∧
      e.fields.rexB = (regNum d).1 / 8 ∧ ((regNum d).2.1 → e.rex = true) ∧ ((regNum d).2.2 → e.rex = false) ∧
      e.fields.opcode = [0x0F, UInt8.ofNat (0x90 + cc.nibble)] := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, setRows, isMem, show (Width.W8 != Width.W8) = false from rfl, Bool.false_eq_true, ite_false,
    List.mem_singleton] at hr
  subst hr
  have hrun := set_form_r cc
  cases cc <;>
  · simp only [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, CondCode.setForm,
      form_encoding, escOf, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
      Fields.finish, pure, ite_false, Bool.false_or,
      Bool.false_and, reduceCtorEq, List.nil_append, Option.getD_some] at hm
    split at hm
    · simp at hm
    · rename_i x hx
      simp only [Option.some.injEq] at hm
      subst hm
      obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
      simp only [Enc.rex]
      rw [hx]; simp only [Option.getD_some]
      refine ⟨hrun, by simp, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (intro hh; first | exact h1 (by simp [hh]) | exact h4 (by simp [hh]))
        | simp [CondCode.nibble]
        | rfl

theorem nibble_slice_set (cc : CondCode) :
    Sliceable.slice (Isa.bv 8 (([0x0F, UInt8.ofNat (0x90 + cc.nibble)] : List UInt8).getLast?.getD 0).toNat) 0 4 =
      Isa.bv 4 cc.nibble := by
  cases cc <;> rfl

theorem SET_GPR8_run (cc : CondCode) (d : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, 0, (regNum d).1 % 8)) (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false)
    (hop : e.fields.opcode = [0x0F, UInt8.ofNat (0x90 + cc.nibble)]) :
    (step (setRForm (e.decode pc σ.ds))).run σ =
      .ok ((), set8Post d (setVal (cc.interp (flagsOf σ.rflags))) regs σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  have hcond : Sliceable.slice (e.decode pc σ.ds).opcode 0 4 = Isa.bv 4 cc.nibble := by
    simp only [Enc.decode, hop]; exact nibble_slice_set cc
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, setRForm, hdr, hcond, rexflag, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, cond_LockPrefix_run, hlock,
    Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_SETcc_run]
  rw [Write_GPR8_run { σ with nextIp := _, branchTaken := false, defaultErrorCode := 0 } hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind, run_Branch_Taken, Bool.false_eq_true, ite_false, run_bind, run_Next_IP, run_RIP_write]
  rfl

/-- Kraken's `setcc r8` matches Intel's spec, for every condition and every 8-bit register an
assembler accepts. -/
theorem setcc_r_matches (cc : CondCode) (d : Reg .W8) :
    MatchesSDM (.regular .W64 .W8 (.setcc cc (.reg d))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hf, hlen, hrm, hB, hd1, hd2, hop⟩ := encode_set_r cc d choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := set8_rel d (setVal (cc.interp s₀.status)) s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ =
      .ok ((), set8Post d (setVal (cc.interp s₀.status)) s₀.regs σ p.upper.toBitVec) := by
    have hfl : flagsOf σ.rflags = s₀.status := hrel.flags
    simp only [Sdm.runAt, hf, ← hu, ← hfl]
    exact SET_GPR8_run cc d σ hinv s₀.regs hrel.gpr _ e hrm hB hd1 hd2 hop
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_set_r cc d s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), set8Post d (setVal (cc.interp s₀.status)) s₀.regs σ p.upper.toBitVec)

theorem setcc_placeable (cc : CondCode) (dst : Dst .W8) : Placeable (.regular .W64 .W8 (.setcc cc dst)) := by
  exact placeable_of_one_row _ (row0 (cc.setForm (isMem dst)) [.digit 0, .ofRm dst]) fun val => by
    simp only [instr_eqns, setRows, show (Width.W8 != Width.W8) = false from rfl, Bool.false_eq_true, ite_false]

/-- The body every generated `SET*_MEMb` form shares. -/
def setMForm (d : Decode) : M Unit := do
  let cond := (Sliceable.slice d.opcode (0 : Int) (4 : Int))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) :=
    (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (← cond_LockPrefix d.context) then Isa.raise 6
  Next_IP_write next_ip0
  let result := (← Instr_SETcc cond)
  Logical_Mem_Write segment effective_address result

theorem set_form_m (cc : CondCode) : (cc.setForm true).run = setMForm := by
  cases cc <;> rfl

/-- `setRows` without a `67` is `setRows`. -/
theorem setRows_withAsz_false (cc : CondCode) (w : Width) (dst : Dst w) :
    (setRows cc w dst).map (·.withAsz false) = setRows cc w dst := by
  unfold setRows; split <;> rfl

/-- The rows of `setcc m` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem set_m_rows (cc : CondCode) {aw : Width} (haw : AddrW aw) (m : AddrExpr) (val : Val) (r : Row)
    (hr : r ∈ rows (.regular aw .W8 (.setcc cc (.mem m))) val) :
    r ∈ (setRows cc .W8 (.mem m)).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · simp only [instr_eqns] at hr; unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · simp only [instr_eqns] at hr; rw [show (Width.W64 == Width.W32) = false from rfl, setRows_withAsz_false]; exact hr

theorem encode_set_m (cc : CondCode) {aw : Width} (haw : AddrW aw) (m : AddrExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.regular aw .W8 (.setcc cc (.mem m))) choice val = some e) :
    e.form.run = setMForm ∧ e.fields.opcode = [0x0F, UInt8.ofNat (0x90 + cc.nibble)] ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, 0, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := set_m_rows cc haw m val r hr
  generalize (aw == .W32) = a at hr ⊢
  simp only [setRows, isMem, show (Width.W8 != Width.W8) = false from rfl, Bool.false_eq_true, ite_false,
    List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  have hrun := set_form_m cc
  cases cc <;>
  · obtain ⟨hform, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit 0) trivial m [] (pre_len_le _ _)
        (Or.inl ⟨by simp [Row.withAsz, row0, formRow, FormName.digits, form_encoding, Place.ofRm, CondCode.setForm],
          rfl⟩) e hm
    refine ⟨by rw [hform]; exact hrun, by simp [hfl, FormName.opcodeBytes, form_encoding, escOf, CondCode.setForm,
      CondCode.nibble], by simp [hfl], wide, md, rm, b, x, tail, hmf, by simp [hfl, Place.regBits], by simp [hfl],
      by simp [hfl], pre, hpre, hb, h15⟩

/-- What `setcc m` does after the store. -/
def setMemTail : M Unit := do unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `setcc m`, up to the store, at address size `aw` (with a `67` exactly at 32). -/
theorem SET_MEMb_step (cc : CondCode) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, 0, rm)) (hop : e.fields.opcode = [0x0F, UInt8.ofNat (0x90 + cc.nibble)])
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (setMForm (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨8, setVal (cc.interp (flagsOf σ.rflags))⟩).run (popStart σ nip)).bind
          fun r => setMemTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hcond : Sliceable.slice (e.decodeA pc σ.ds).opcode 0 4 = Isa.bv 4 cc.nibble := by
    simp only [Enc.decodeA, Enc.decode, hop]; exact nibble_slice_set cc
  simp only [step, setMForm, hd_as, hd_mod, hd_rm, hd_ip, hcond]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false]
  simp only [run_bind, run_Next_IP_write, Outcome.bind, Instr_SETcc_run]
  rfl

/-- The state after Intel's `setcc` stores `v` at `A`, ending at `nip`. -/
def setMemPost (A : BitVec 64) (v : BitVec 8) (σ : St) (nip : BitVec 64) : St :=
  { σ with
    mem := σ.mem.storeBytes A (wbytes 1 v)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- Kraken's state after `setcc` stores `v` at `A`. -/
def setMemK (A : BitVec 64) (v : BitVec 8) (s : MachineData) (pc : Int64) : MachineState :=
  ⟨{ s with dmem := Mem.storeInt s.dmem A Width.W8.bytes v.toInt }, pc⟩

theorem setMem_rel (A : BitVec 64) (v : BitVec 8) (s : MachineData) (σ : St) (pc pc' : Int64) (hinv : Inv σ)
    (hrel : Rel ⟨s, pc'⟩ σ) (j : Int) (hload : Mem.loadInt s.dmem A Width.W8.bytes = some j) :
    Inv (setMemPost A v σ pc.toBitVec) ∧ Rel (setMemK A v s pc) (setMemPost A v σ pc.toBitVec) := by
  refine ⟨Inv_data σ hinv _ _ _ _ _ _, ?_⟩
  obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
  refine { hrel with pc := rfl, mem := ?_, memLow := ?_ }
  · simp only [setMemPost, setMemK, Mem.storeInt, hm]; exact congrArg _ (wbytes_eq_w .W8 v)
  · simp only [setMemK, Mem.storeInt]
    exact low_storeBytes s.dmem hlow A Width.W8.bytes j hload _ (Int.toBytes_length _ _)

/-- Kraken's `setcc m` at address size `aw`: the store at `memAddrA` must succeed. -/
theorem interp_set_m [Labels] (cc : CondCode) (aw : Width) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (d : Int64) (hd : m.disp.interp! p = d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw .W8 (.setcc cc (.mem m))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) Width.W8.bytes = some j) ∧
      Pick.all false (fun _ => post (setMemK (memAddrA aw st.regs.get64 p.upper.toBitVec m d)
        (setVal (cc.interp st.status)) st p.upper)) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, MachineData.set, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.store_eq,
    Kraken.Effects.All_require_write_access]
  split
  · rename_i j hj; simp only [Kraken.Effects.All, Pick.all, hj]; exact ⟨fun h => ⟨⟨j, rfl⟩, h⟩, fun h => h.2⟩
  · rename_i hj; simp [Kraken.Effects.All, hj]

/-- Kraken's `setcc m` matches Intel's spec, for every condition and every memory operand in scope,
at either address size: the store faults on both sides or on neither. -/
theorem setcc_m_matches (cc : CondCode) {aw : Width} (haw : AddrW aw) (m : AddrExpr) :
    MatchesSDM (.regular aw .W8 (.setcc cc (.mem m))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hform, hop, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_set_m cc haw m choice _ e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := SET_MEMb_step cc σ p.lower.toBitVec e md rm hrm hop haw hasz _ _ hEA
  have hfl : flagsOf σ.rflags = s₀.status := hrel.flags
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m d = A at hstep
  generalize hv : setVal (cc.interp s₀.status) = v
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨8, v⟩).run (popStart σ p.upper.toBitVec)).bind fun r => setMemTail.run r.2 := by
    simp only [Sdm.runAtA, hform]; rw [hstep, hfl, hv]
  refine ⟨∃ j, Mem.loadInt s₀.dmem A Width.W8.bytes = some j, false, fun _ => setMemPost A v σ p.upper.toBitVec,
    fun _ => setMemK A v s₀ p.upper, fun post => ?_, fun hQ P => ?_, fun ⟨j, hj⟩ => ?_⟩
  · rw [interp_set_m cc aw m s₀ p d hd post, hA, hv]
  · cases hl : Mem.loadInt s₀.dmem A Width.W8.bytes with
    | some j => exact absurd ⟨j, hl⟩ hQ
    | none =>
      rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Write_fault_w .W8 _ (popStart_inv σ _ hinv) s₀.dmem hrel.mem seg hseg A hl v _
  · have hr := setMem_rel A v s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    have hdet := (Logical_Mem_Write_det_w .W8 _ (popStart_inv σ p.upper.toBitVec hinv) s₀.dmem hrel.mem hrel.memLow
      seg hseg A j hj v).bind_det (f := fun r => setMemTail.run r.2) (b := ((), setMemPost A v σ p.upper.toBitVec))
      (by simp only [setMemTail, run_bind, run_Branch_Taken, Outcome.bind]; rfl)
    rw [hrun]
    exact hdet.all P

/-- Every `setcc` at a 32-bit address size has `MatchesSDM` and `Placeable`: into a memory operand
in scope there (`memInScope32`), at 8 bits, it has the row at 64 bits with a `67`, and otherwise
none. -/
theorem setcc32_proved (cc : CondCode) (w : Width) (dst : Dst w) :
    MatchesSDM (.regular .W32 w (.setcc cc dst)) ∧ Placeable (.regular .W32 w (.setcc cc dst)) := by
  cases h : memInScope32 dst.mem?
  · exact matches_of_no_rows _ fun val => by simp only [instr_eqns]; unfold rows32; rw [h]; rfl
  · rcases dst with d | m
    · cases h
    · by_cases hw : w = .W8
      · subst hw
        exact ⟨setcc_m_matches cc (.inl rfl) m,
          placeable_of_one_row _ _ fun val => by simp only [instr_eqns]; unfold rows32; rw [h]; rfl⟩
      · have h8 : (w != .W8) = true := by cases w <;> first | exact absurd rfl hw | rfl
        exact matches_of_no_rows _ fun val => by
          simp only [instr_eqns]; unfold rows32; rw [h]; simp only [setRows, h8, ite_true, List.map_nil]

end KrakenSDM.Spec
