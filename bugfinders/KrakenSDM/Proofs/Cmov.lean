module

public import KrakenSDM.Proofs.Setcc
import all Kraken.Mem

open Kraken.X64

/-!
# `cmovcc`

Soundness and completeness of Kraken's `cmovcc` (`0F 40+cc /r`) at 16, 32 and 64 bits (the widths
the encoder emits), for every condition, from a register and from every memory operand in scope.

Two points where the condition does not matter, checked on both sides:

- At 32 bits the destination is written either way, with the source or with its own low half, so
  its upper half is zeroed even when the condition is false (Kraken's `setReg`, the spec's
  `Write_GPR`; `regPost`).
- The memory operand is read before the condition is evaluated, so an unmapped address faults on
  both sides even when the condition is false (`interp_cmov_rm`, `CMOV_RM_step`).
-/

@[expose] public section

namespace KrakenSDM.Spec


/-- The body every generated `CMOV*_GPRv_GPRv` form shares. -/
def cmovRForm (d : Decode) : M Unit := do
  let cond := (Sliceable.slice d.opcode (0 : Int) (4 : Int))
  let src1 := (← Read_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d.operand_size)
  let src2 := (← Read_GPR ((d.context.rex_b4 ++ d.context.rex_b3) ++ d.rm) d.operand_size)
  if (← cond_LockPrefix d.context) then Isa.raise 6
  Next_IP_write d.ip
  let result := (← Instr_CMOVcc d.operand_size src1 src2 cond)
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result

/-- The body every generated `CMOV*_GPRv_MEMv` form shares. -/
def cmovMForm (d : Decode) : M Unit := do
  let cond := (Sliceable.slice d.opcode (0 : Int) (4 : Int))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) :=
    (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let src1 := (← Read_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d.operand_size)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (← cond_LockPrefix d.context) then Isa.raise 6
  let src2 := (← Logical_Mem_Read segment effective_address d.operand_size)
  Next_IP_write next_ip0
  let result := (← Instr_CMOVcc d.operand_size src1 src2 cond)
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result

theorem cmov_form_r (cc : CondCode) : (cc.cmovForm false).run = cmovRForm := by
  cases cc <;> rfl

theorem cmov_form_m (cc : CondCode) : (cc.cmovForm true).run = cmovMForm := by
  cases cc <;> rfl

theorem Instr_CMOVcc_run (cc : CondCode) (σ : St) (os : Int) (n : Nat) (a b : BitVec n) :
    (Instr_CMOVcc os ⟨n, a⟩ ⟨n, b⟩ (Isa.bv 4 cc.nibble)).run σ =
      .ok (⟨n, if cc.interp (flagsOf σ.rflags) then b else a⟩, σ) := by
  simp only [Instr_CMOVcc, run_bind, Condition_Holds_run, Outcome.bind, run_pure]
  cases cc.interp (flagsOf σ.rflags) <;> rfl

theorem nibble_slice_cmov (cc : CondCode) :
    Sliceable.slice (Isa.bv 8 (([0x0F, UInt8.ofNat (0x40 + cc.nibble)] : List UInt8).getLast?.getD 0).toNat) 0 4 =
      Isa.bv 4 cc.nibble := by
  cases cc <;> rfl

theorem encode_cmov_rr (cc : CondCode) (w : Width) (d s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.cmovcc cc (.low d w) (.reg (.low s w)))) choice val = some e) :
    Wide w ∧ e.form.run = cmovRForm ∧ e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧
      e.fields.opcode = [0x0F, UInt8.ofNat (0x40 + cc.nibble)] := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, cmovRows, isMem] at hr
  cases w <;> simp only [show (Width.W8 == Width.W8) = true from rfl, show (Width.W16 == Width.W8) = false from rfl,
      show (Width.W32 == Width.W8) = false from rfl, show (Width.W64 == Width.W8) = false from rfl,
      ite_true, ite_false, Bool.false_eq_true, List.not_mem_nil, List.mem_singleton] at hr
  all_goals
    subst hr
    have hrun := cmov_form_r cc
    simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      cmovForm_encoding, escOf, Place.ofReg, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨trivial, hrun, ?_⟩
    simp (config := {decide := true})
    try omega

theorem ite_bits {n : Nat} (c : Prop) [Decidable c] (a b : BitVec n) :
    (if c then (⟨n, a⟩ : Bits) else ⟨n, b⟩) = ⟨n, if c then a else b⟩ := by
  split <;> rfl

/-- Kraken's `cmovcc r, r`. -/
theorem interp_cmov_rr [Labels] (cc : CondCode) (w : Width) (d s : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.cmovcc cc (.low d w) (.reg (.low s w)))) st p).All post ↔
      post ⟨st.setReg (.low d w) (if cc.interp st.status then st.regs.get (.low s w) else st.regs.get (.low d w)),
        p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All]

/-- The spec's `cmovcc r, r/m`, register form. -/
theorem CMOV_RR_run (cc : CondCode) (w : Width) (hw : Wide w) (d s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) (ho : e.operandSize = w.bits)
    (hop : e.fields.opcode = [0x0F, UInt8.ofNat (0x40 + cc.nibble)]) :
    (step (cmovRForm (e.decode pc σ.ds))).run σ =
      .ok ((), regPost w d (if cc.interp (flagsOf σ.rflags) then (σ.gpr s.fin).setWidth w.bits
        else (σ.gpr d.fin).setWidth w.bits) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hcond : Sliceable.slice (e.decode pc σ.ds).opcode 0 4 = Isa.bv 4 cc.nibble := by
    simp only [Enc.decode, hop]; exact nibble_slice_cmov cc
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, cmovRForm, hdr, hsr, hcond, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Read_GPR_run, hlma, hcs, slice_low,
    cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_CMOVcc_run]
  rw [Write_GPR_run_w { σ with nextIp := _, branchTaken := false, defaultErrorCode := 0 } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken, Bool.false_eq_true, ite_false, run_bind, run_Next_IP, run_RIP_write]
  rfl

/-- Kraken's `cmovcc r, r` matches Intel's spec at 16, 32 and 64 bits, for every condition. At 32
bits both sides write the register, zeroing its upper half, whether or not the condition holds. -/
theorem cmov_rr_matches (cc : CondCode) (w : Width) (d s : Reg64) :
    MatchesSDM (.regular .W64 w (.cmovcc cc (.low d w) (.reg (.low s w)))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hw, hf, ho, hlen, hrm, hR, hB, hop⟩ := encode_cmov_rr cc w d s choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hfl : flagsOf σ.rflags = s₀.status := hrel.flags
  generalize hv : (if cc.interp s₀.status then s₀.regs.get (.low s w) else s₀.regs.get (.low d w)) = v
  have hr := regPost_rel w hw d v s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), regPost w d v σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf, ← hu, ← hv, Reg64s.get_low, ← hrel.gpr, ← hfl]
    exact CMOV_RR_run cc w hw d s σ hinv _ e hrm hR hB ho hop
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => by rw [interp_cmov_rr, hv]; rfl⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), regPost w d v σ p.upper.toBitVec)

/-- Kraken's `cmovcc r, m` at address size `aw`: the load at `memAddrA` must succeed whether or not
the condition holds. -/
theorem interp_cmov_rm [Labels] (cc : CondCode) (aw w : Width) (d : Reg64) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.cmovcc cc (.low d w) (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      Pick.all false fun _ => post ⟨st.setReg (.low d w)
        (if cc.interp st.status then BitVec.ofInt w.bits i else st.regs.get (.low d w)), p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load_eq, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp only [Kraken.Effects.All, Pick.all, Option.some.injEq, exists_eq_left']; rfl

/-- What `cmovcc r, m` does once the operand has been read. -/
def cmovMemTail (cc : CondCode) (w : Width) (d : Reg64) (nip : BitVec 64) (a v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_CMOVcc (w.bits : Int) a v (Isa.bv 4 cc.nibble)
  Write_GPR (idx d) r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `cmovcc r, r/m` memory form, up to the memory read, which happens whatever the
condition, at address size `aw` (with a `67` exactly at 32). -/
theorem CMOV_RM_step (cc : CondCode) (w : Width) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    (ho : e.operandSize = w.bits) (hop : e.fields.opcode = [0x0F, UInt8.ofNat (0x40 + cc.nibble)])
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (cmovMForm (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (cmovMemTail cc w d nip ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++
      (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hcond : Sliceable.slice (e.decodeA pc σ.ds).opcode 0 4 = Isa.bv 4 cc.nibble := by
    simp only [Enc.decodeA, Enc.decode, hop]; exact nibble_slice_cmov cc
  simp only [step, cmovMForm, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg, hcond]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hH, run_bind]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, slice_low, Outcome.bind_assoc, cmovMemTail, run_bind]
  rfl

theorem cmovMemTail_run (cc : CondCode) (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ)
    (nip : BitVec 64) (v : BitVec w.bits) :
    (cmovMemTail cc w d nip ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩ ⟨w.bits, v⟩).run (resetStep σ) =
      .ok ((), regPost w d (if cc.interp (flagsOf σ.rflags) then v else (σ.gpr d.fin).setWidth w.bits) σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [cmovMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_CMOVcc_run]
  rw [Write_GPR_run_w { resetStep σ with nextIp := _ } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `cmovRows` without a `67` is `cmovRows`. -/
theorem cmovRows_withAsz_false (cc : CondCode) (w : Width) (dst : Reg w) (src : RegOrMem w) :
    (cmovRows cc w dst src).map (·.withAsz false) = cmovRows cc w dst src := by
  unfold cmovRows; split <;> rfl

/-- The rows of `cmovcc r, m` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem cmov_rm_rows (cc : CondCode) {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg w) (m : AddrExpr)
    (val : Val) (r : Row) (hr : r ∈ rows (.regular aw w (.cmovcc cc d (.mem m))) val) :
    r ∈ (cmovRows cc w d (.mem m)).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · simp only [instr_eqns] at hr; unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · simp only [instr_eqns] at hr; rw [show (Width.W64 == Width.W32) = false from rfl, cmovRows_withAsz_false]; exact hr

theorem encode_cmov_rm (cc : CondCode) {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg64) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.cmovcc cc (.low d w) (.mem m))) choice val = some e) :
    Wide w ∧ e.form.run = cmovMForm ∧ e.operandSize = w.bits ∧
    e.fields.opcode = [0x0F, UInt8.ofNat (0x40 + cc.nibble)] ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := cmov_rm_rows cc haw w _ m val r hr
  generalize (aw == .W32) = a at hr ⊢
  have hw : Wide w := by
    cases w <;> first | trivial | simp [cmovRows] at hr
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [cmovRows, isMem, h8, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil,
    List.mem_singleton] at hr
  subst hr
  have hrun := cmov_form_m cc
  have hfm : (cc.cmovForm true).encoding.mandatoryPrefix = none ∧ (cc.cmovForm true).digits = [] ∧
      (cc.cmovForm true).encoding.sizeFor (if w == .W64 then 64 else if w == .W16 then 16 else 32) = w.bits ∧
      (cc.cmovForm true).opcodeBytes = [0x0F, UInt8.ofNat (0x40 + cc.nibble)] := by
    cases cc <;> cases w <;> first | exact absurd hw id | decide
  obtain ⟨hmp, hdig, hsz, hob⟩ := hfm
  obtain ⟨hform, ho, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low d w)) m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row, formRow, hdig, Place.ofRm], rfl⟩) e hm
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  refine ⟨hw, by rw [hform]; exact hrun, by rw [ho]; simp only [Row.withAsz, row, formRow, hmp]; simpa using hsz,
    by simp [hfl, hob], by simp [hfl], wide, md, rm, b, x, tail, hmf,
    by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-- Kraken's `cmovcc r, m` matches Intel's spec at 16, 32 and 64 bits, for every condition and
every memory operand in scope, at either address size. Both sides read memory whether or not the
condition holds, so an unmapped operand faults on both sides either way; at 32 bits both zero the
upper half of the register either way. -/
theorem cmov_rm_matches (cc : CondCode) {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.cmovcc cc (.low d w) (.mem m))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨hw, hform, ho, hop, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_cmov_rm cc haw w d m choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := CMOV_RM_step cc w d σ hinv p.lower.toBitVec e md rm hrm hR ho hop haw hasz _ _ hEA
  have hfl : flagsOf (resetStep σ).rflags = s₀.status := hrel.flags
  have hx : (σ.gpr d.fin).setWidth w.bits = s₀.regs.get (.low d w) := by rw [Reg64s.get_low, hrel.gpr]
  refine ⟨_, w, seg, _, .Memory_Read, _, false, fun i _ => regPost w d
      (if cc.interp s₀.status then BitVec.ofInt w.bits i else s₀.regs.get (.low d w)) σ p.upper.toBitVec,
    fun i _ => ⟨s₀.setReg (.low d w) (if cc.interp s₀.status then BitVec.ofInt w.bits i else s₀.regs.get (.low d w)),
      p.upper⟩,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, by simp only [Sdm.runAtA, hform]; exact hstep,
    interp_cmov_rm cc aw w d m s₀ p dp hd, fun i _ => ?_⟩
  have hr := regPost_rel w hw d (if cc.interp s₀.status then BitVec.ofInt w.bits i else s₀.regs.get (.low d w))
    s₀ σ p.upper _ hinv hrel
  refine ⟨?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
  rw [cmovMemTail_run cc w hw d σ hinv _ _]
  simp only [show flagsOf σ.rflags = s₀.status from hfl, hx]
  exact Outcome.picks_ok false fun _ => ((), regPost w d
    (if cc.interp s₀.status then BitVec.ofInt w.bits i else s₀.regs.get (.low d w)) σ p.upper.toBitVec)

theorem cmov_placeable (cc : CondCode) (w : Width) (d : Reg w) (src : RegOrMem w) (hw : w ≠ .W8) :
    Placeable (.regular .W64 w (.cmovcc cc d src)) := by
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd rfl hw | rfl
  exact placeable_of_one_row _ (row w (cc.cmovForm (isMem src)) [.ofReg d, .ofRm src]) fun val => by
    simp only [instr_eqns, cmovRows, h8, Bool.false_eq_true, ite_false]

end KrakenSDM.Spec
