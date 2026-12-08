module

public import KrakenSDM.Proofs.Imul
import all Kraken.Mem

/-!
# Two- and three-operand `imul`

Soundness and completeness of Kraken's `imul d, s` (`0F AF /r`), `imul d, s, c` and `imul d, c`
(`6B /r ib`, `69 /r iz`; the latter is `imul d, d, c`), at 16, 32 and 64 bits (there is no 8-bit
form), from every register and every memory operand in scope. `d` gets the truncated product; CF
and OF are set when it is not the signed product (`imulBad`). SF, ZF, AF and PF are undefined on both
sides, as for `mul`.

Kraken's `imul d, s1, s2` with a register `s2` has no encoding before APX, so the encoder emits none.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem ofInt_toInt_mul {n : Nat} (a b : BitVec n) : BitVec.ofInt n (a.toInt * b.toInt) = a * b := by
  apply BitVec.eq_of_toInt_eq; simp [BitVec.toInt_ofInt, BitVec.toInt_mul]

/-- IMUL's CF and OF with two or three operands: the truncated product is not the signed product. -/
def imulBad {n : Nat} (a b : BitVec n) : Bool := !decide ((a.toInt * b.toInt).bmod (2 ^ n) = a.toInt * b.toInt)

theorem imulBad_eq {n : Nat} (a b : BitVec n) : imulBad a b = ((a * b).toInt != a.toInt * b.toInt) := by
  rw [imulBad, BitVec.toInt_mul]
  generalize a.toInt * b.toInt = P
  rw [bne, Bool.not_inj_iff]
  by_cases h : P.bmod (2 ^ n) = P
  · rw [decide_eq_true h, h]; exact (beq_self_eq_true P).symm
  · rw [decide_eq_false h]; exact (beq_eq_false_iff_ne.mpr h).symm

theorem Instr_IMUL_SINGLE_run (w : Width) (a b : BitVec w.bits) (σ : St) :
    (Instr_IMUL_SINGLE w.bits ⟨w.bits, a⟩ ⟨w.bits, b⟩).run σ =
      choose4 fun sf zf af pf => .ok (⟨w.bits, a * b⟩,
        { σ with rflags := setStatus σ.rflags (imulBad a b) pf af zf sf (imulBad a b) }) := by
  simp [-Isa.setSlice_mk, Instr_IMUL_SINGLE,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    RFLAGS_Type.set_CF, Isa.unspec]
  simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl]
  simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit_ite, setSlice_bit, run_RFLAGS_write, Outcome.bind]
  simp [choose4, imulBad, setStatus, ofInt_toInt_mul]

/-- What two- and three-operand IMUL do once both operands are read. -/
def imulTail (w : Width) (d : Reg64) (nip : BitVec 64) (a b : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_IMUL_SINGLE (w.bits : Int) a b
  Write_GPR (idx d) r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The state after Intel's two- or three-operand IMUL of `a` by `b` into `d`, ending at `nip`. -/
def imul2Step (w : Width) (d : Reg64) (a b : BitVec w.bits) (σ : St) (nip : BitVec 64) (f : Flags4) : St :=
  { regPost w d (a * b) σ nip with
    rflags := setStatus σ.rflags (imulBad a b) f.2.2.2 f.2.2.1 f.2.1 f.1 (imulBad a b) }

theorem imulTail_run (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (a b : BitVec w.bits) :
    (imulTail w d nip ⟨w.bits, a⟩ ⟨w.bits, b⟩).run (resetStep σ) =
      choose4 fun sf zf af pf => .ok ((), imul2Step w d a b σ nip (sf, zf, af, pf)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [imulTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_IMUL_SINGLE_run, choose4_bind]
  simp only [choose4, Outcome.bind]
  congr; funext sf; congr; funext zf; congr; funext af; congr; funext pf
  generalize hfl : setStatus (resetStep σ).rflags (imulBad a b) (pf.getLsbD 0) (af.getLsbD 0) (zf.getLsbD 0)
    (sf.getLsbD 0) (imulBad a b) = fl
  rw [Write_GPR_run_w { resetStep σ with nextIp := nip, rflags := fl } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind, run_Next_IP,
    run_RIP_write]
  subst hfl
  rfl

/-- Kraken's state after two- or three-operand `imul` of `a` by `b` into `d`. -/
def imul2K (w : Width) (d : Reg64) (a b : BitVec w.bits) (s : MachineData) (pc : Int64) (f : Flags4) : MachineState :=
  let c := (a * b).toInt != a.toInt * b.toInt
  ⟨{ s.setReg (.low d w) (a * b) with
      status := { cf := c, pf := f.2.2.2, af := f.2.2.1, zf := f.2.1, sf := f.1, of := c } }, pc⟩

theorem imul2_rel (w : Width) (hw : Wide w) (d : Reg64) (a b : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (f : Flags4) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (imul2Step w d a b σ pc.toBitVec f) ∧ Rel (imul2K w d a b s pc f) (imul2Step w d a b σ pc.toBitVec f) := by
  refine ⟨Inv_flags σ hinv _ _ _ _ _ _ _ _, ?_⟩
  have hr := (regPost_rel w hw d (a * b) s σ pc pc' hinv hrel).2
  have hfl : flagsOf (imul2Step w d a b σ pc.toBitVec f).rflags = (imul2K w d a b s pc f).data.status := by
    simp only [imul2Step, imul2K, flagsOf_setStatus, imulBad_eq]
  have hdf : (imul2Step w d a b σ pc.toBitVec f).rflags.getLsbD 10 = (imul2K w d a b s pc f).data.df := by
    simp only [imul2Step, imul2K]; rw [setStatus_df]; exact hrel.df
  exact { hr with flags := hfl, df := hdf }


theorem flags4_all (P : Bool → Bool → Bool → Bool → Prop) : (∀ sf zf af pf, P sf zf af pf) ↔ ∀ f : Flags4, P f.1 f.2.1 f.2.2.1 f.2.2.2 :=
  ⟨fun h f => h _ _ _ _, fun h sf zf af pf => h (sf, zf, af, pf)⟩

theorem interp_imul_rr [Labels] (w : Width) (d s : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.imul none (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) st p).All post ↔
      ∀ f : Flags4, post (imul2K w d (st.regs.get (.low d w)) (st.regs.get (.low s w)) st p.upper f) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Operand.interp, MachineData.set,
    Effects.All]
  exact flags4_all _

/-- The spec's `imul r, r/m` (`0F AF /r`), register form. -/
theorem IMUL_RR_run (w : Width) (d s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.IMUL_GPRv_GPRv (e.decode pc σ.ds))).run σ =
      (imulTail w d (pc + BitVec.ofNat 64 e.ipOffset) ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩
        ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.IMUL_GPRv_GPRv, hdr, hsr, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, slice_low, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, imulTail, run_bind]
  rfl

theorem encode_imul_rr (w : Width) (d s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.imul none (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) choice val = some e) :
    Wide w ∧ e.form = .IMUL_GPRv_GPRv ∧ e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, imulRows] at hr
  cases w <;> simp (config := {decide := true}) only [ite_true, ite_false, List.not_mem_nil, List.mem_singleton,
    isMem, Bool.false_eq_true] at hr
  all_goals
    subst hr
    simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofReg, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨trivial, ?_⟩
    simp (config := {decide := true})
    try omega

/-- Kraken's `imul r, r` matches Intel's spec at 16, 32 and 64 bits. -/
theorem imul_rr_matches (w : Width) (d s : Reg64) :
    MatchesSDM (.regular .W64 w (.imul none (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) := by
  refine matches_of_stepAll Flags4 _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hw, hf, ho, hlen, hrm, hR, hB⟩ := encode_imul_rr w d s choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hrun : Sdm.runAt e p.lower.toBitVec σ = choose4 fun sf zf af pf => .ok ((), imul2Step w d
      (s₀.regs.get (.low d w)) (s₀.regs.get (.low s w)) σ p.upper.toBitVec (sf, zf, af, pf)) := by
    simp only [Sdm.runAt, hf, ← hu, Reg64s.get_low, ← hrel.gpr, FormName.run_IMUL_GPRv_GPRv]
    rw [IMUL_RR_run w d s σ hinv _ e hrm hR hB ho, imulTail_run w hw d σ hinv]
  refine ⟨fun f => imul2Step w d (s₀.regs.get (.low d w)) (s₀.regs.get (.low s w)) σ p.upper.toBitVec f,
    fun f => imul2K w d (s₀.regs.get (.low d w)) (s₀.regs.get (.low s w)) s₀ p.upper f, ?_, fun f => ?_,
    interp_imul_rr w d s s₀ p⟩
  · rw [hrun]; exact choose4_picks fun f => ((), imul2Step w d (s₀.regs.get (.low d w)) (s₀.regs.get (.low s w)) σ p.upper.toBitVec f)
  · have hr := imul2_rel w hw d (s₀.regs.get (.low d w)) (s₀.regs.get (.low s w)) s₀ σ p.upper _ f hinv hrel
    exact ⟨hr.1, rfl, hr.2⟩


theorem interp_imul_rm [Labels] (aw : Width) (w : Width) (d : Reg64) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.value p = some dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.imul none (.reg (.low d w)) (.regOrMem (.mem m)))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      ∀ f : Flags4, post (imul2K w d (st.regs.get (.low d w)) (BitVec.ofInt w.bits i) st p.upper f) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Operand.interp, MachineData.load,
    MachineData.set, Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Effects.All]
  | some i =>
    simp only [Effects.All, Option.some.injEq, exists_eq_left']
    exact flags4_all _

/-- The spec's `imul r, m` (`0F AF /r`), up to the memory read. -/
theorem IMUL_RM_step (w : Width) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.IMUL_GPRv_MEMv (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (imulTail w d nip ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.IMUL_GPRv_MEMv, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hH, run_bind]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, slice_low, Outcome.bind_assoc, imulTail, run_bind]
  rfl

/-- A row without a `67` is the row. -/
theorem row_withAsz_false (w : Width) (f : FormName) (ps : List Place) : (row w f ps).withAsz false = row w f ps := rfl

/-- `imulImmRows` without a `67` is `imulImmRows`. -/
theorem imulImmRows_withAsz_false (val : Val) (w : Width) (d : Reg w) (s : RegOrMem w) (c : ConstExpr) :
    (imulImmRows val w d s c).map (·.withAsz false) = imulImmRows val w d s c := by
  unfold imulImmRows
  split
  · rfl
  · simp [Function.comp_def, row_withAsz_false]

/-- `imulRows` without a `67` is `imulRows`. -/
theorem imulRows_withAsz_false (val : Val) (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) :
    (imulRows val w dst src1 src2).map (·.withAsz false) = imulRows val w dst src1 src2 := by
  unfold imulRows
  split
  · rfl
  · split <;> first | rfl | exact imulImmRows_withAsz_false ..

/-- The rows of a two- or three-operand `imul` at address size `aw`: those at 64 bits, with a `67`
at 32. -/
theorem imul_rows {aw : Width} (haw : AddrW aw) (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w)
    (src2 : Operand w) (val : Val) (r : Row) (hr : r ∈ rows (.regular aw w (.imul dst src1 src2)) val) :
    r ∈ (imulRows val w dst src1 src2).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [show rows (.regular .W32 w (.imul dst src1 src2)) val =
      rows32 (memOf? src1 src2) (imulRows val w dst src1 src2) from rfl] at hr
    unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [show rows (.regular .W64 w (.imul dst src1 src2)) val = imulRows val w dst src1 src2 from rfl,
      ← imulRows_withAsz_false] at hr
    exact hr

theorem encode_imul_rm {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg64) (m : AddrExpr) (choice : Nat)
    (val : Val) (e : Enc)
    (he : encode (.regular aw w (.imul none (.reg (.low d w)) (.regOrMem (.mem m)))) choice val = some e) :
    Wide w ∧ e.form = .IMUL_GPRv_MEMv ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := imul_rows haw w _ _ _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  have hw : Wide w := by cases w <;> first | trivial | simp [imulRows] at hr
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [imulRows, h8, isMem, Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.map_nil,
    List.mem_singleton] at hr
  subst hr
  obtain ⟨hform, ho, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low d w)) m []
      (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩) e hm
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  refine ⟨hw, hform, ?_, by simp [hfl], wide, md, rm, b, x, tail, hmf,
    by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id | rfl

/-- Kraken's `imul r, m` matches Intel's spec at 16, 32 and 64 bits, for every memory operand in scope,
at either address size. -/
theorem imul_rm_matches {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.imul none (.reg (.low d w)) (.regOrMem (.mem m)))) := by
  refine matches_of_memAllA Flags4 _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hw, hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_imul_rm haw w d m choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := IMUL_RM_step w d σ hinv p.lower.toBitVec e md rm hrm hR ho haw hasz _ _ hEA
  have hx : (σ.gpr d.fin).setWidth w.bits = s₀.regs.get (.low d w) := by rw [Reg64s.get_low, hrel.gpr]
  refine ⟨resetStep σ, w, seg, memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp, .Memory_Read,
    imulTail w d p.upper.toBitVec ⟨w.bits, s₀.regs.get (.low d w)⟩,
    fun v f => imul2Step w d (s₀.regs.get (.low d w)) (BitVec.ofInt w.bits v) σ p.upper.toBitVec f,
    fun v f => imul2K w d (s₀.regs.get (.low d w)) (BitVec.ofInt w.bits v) s₀ p.upper f,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform, FormName.run_IMUL_GPRv_MEMv, ← hx]; exact hstep, interp_imul_rm aw w d m s₀ p dp hd,
    fun v _ => ⟨?_, fun f => ?_⟩⟩
  · rw [imulTail_run w hw d σ hinv]
    exact choose4_picks fun f => ((), imul2Step w d (s₀.regs.get (.low d w)) (BitVec.ofInt w.bits v) σ p.upper.toBitVec f)
  · have hr := imul2_rel w hw d (s₀.regs.get (.low d w)) (BitVec.ofInt w.bits v) s₀ σ p.upper _ f hinv hrel
    exact ⟨hr.1, rfl, hr.2⟩


/-- `imul d, s, c` from a register, and `imul d, c`, which is `imul d, d, c`. -/
def ImulRI (w : Width) (d s : Reg64) (c : ConstExpr) (i : Instr) : Prop :=
  i = .regular .W64 w (.imul (some (.reg (.low d w))) (.reg (.low s w)) (.imm c)) ∨
    (i = .regular .W64 w (.imul none (.reg (.low d w)) (.imm c)) ∧ s = d)

theorem ImulRI.rows {w d s c i} (h : ImulRI w d s c i) (hw : Wide w) (val : Val) :
    rows i val = imulImmRows val w (.low d w) (.reg (.low s w)) c := by
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  rcases h with rfl | ⟨rfl, rfl⟩ <;> cases w <;> first | exact absurd hw id | rfl

theorem ImulRI.interp [Labels] {w d s c i} (h : ImulRI w d s c i) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run i st p).All post ↔
      ∀ f : Flags4, post (imul2K w d (st.regs.get (.low s w)) (v.toBitVec.setWidth w.bits) st p.upper f) := by
  rw [← interp!_of_value hv]
  rcases h with rfl | ⟨rfl, rfl⟩ <;>
  · simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Operand.interp, Effects.All]
    simp only [MachineData.set, Effects.All]
    exact flags4_all _

theorem encode_imul_ri {w d s c i} (h : ImulRI w d s c i) (hw : Wide w) (choice : Nat) (val : Val) (e : Enc)
    (he : encode i choice val = some e) :
    ∃ v, val c = some v ∧ immOk w (some v) = true ∧ e.operandSize = w.bits ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧
      ((e.form = .IMUL_GPRv_GPRv_IMMb ∧
          ((v.toBitVec.setWidth w.bits).setWidth 8).signExtend w.bits = v.toBitVec.setWidth w.bits ∧
          e.bytes.drop e.ipOffset = leBytes 1 (v.toBitVec.setWidth w.bits).toNat) ∨
       (e.form = .IMUL_GPRv_GPRv_IMMz ∧
          e.bytes.drop e.ipOffset = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat)) ∧
      e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [h.rows hw] at hr
  simp only [imulImmRows] at hr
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
    rcases hr with ⟨b, hb, rfl⟩ | rfl
    · obtain ⟨rfl, hse⟩ := hshort b hb
      simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.ofReg, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?,
        List.foldlM] at hm
      subst hm
      refine ⟨rfl, ?_, ?_, ?_, Or.inl ⟨rfl, hse, by (repeat' split) <;> simp [leBytes, Width.bits]⟩,
        by simp only [List.length_append, List.length_cons]; (repeat' split) <;> simp [leBytes], by simp⟩ <;>
        simp (config := {decide := true}) <;> omega
    · simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.ofReg, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?,
        List.foldlM] at hm
      subst hm
      refine ⟨rfl, ?_, ?_, ?_, Or.inr ⟨rfl, by (repeat' split) <;> simp [hfull]⟩,
        by simp only [List.length_append, List.length_cons]; (repeat' split) <;> simp [leBytes, hfull], by simp⟩ <;>
        simp (config := {decide := true}) <;> omega


theorem IMUL_RIb_run (w : Width) (d s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) (ho : e.operandSize = w.bits) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (Form.IMUL_GPRv_GPRv_IMMb (e.decode pc σ.ds))).run σ =
      (imulTail w d (pc + BitVec.ofNat 64 e.ipOffset + 1#64) ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩
        ⟨w.bits, x.signExtend w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  simp only [step, Form.IMUL_GPRv_GPRv_IMMb, hdr, hsr, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, hfetch, slice_low, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hip, hx,
    imulTail, run_bind]
  rfl

theorem IMUL_RIz_run (w : Width) (d s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) (ho : e.operandSize = w.bits) (m : Nat) (x : BitVec m)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip (Isa.Min w.bits 32)).run (resetStep σ) = .ok (⟨m, x⟩, resetStep σ)) :
    (step (Form.IMUL_GPRv_GPRv_IMMz (e.decode pc σ.ds))).run σ =
      (imulTail w d (pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8))
        ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩ ⟨w.bits, x.signExtend w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hdiv : Isa.div (Isa.Min (w.bits : Int) 32) 8 = .ok (min (w.bits : Int) 32 / 8) := by
    simp only [Isa.div, Isa.Min]; cases w <;> rfl
  have hip : (e.decode pc σ.ds).ip + (min (w.bits : Int) 32 / 8) =
      ⟨64, pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8)⟩ := rfl
  have hx : Isa.Sign_Extend ⟨m, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  simp only [step, Form.IMUL_GPRv_GPRv_IMMz, hdr, hsr, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, hfetch, slice_low, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hx,
    run_bind, run_lift_ok, hdiv, hip, imulTail]
  rfl

/-- Kraken's `imul d, s, c` and `imul d, c` from registers match Intel's spec at 16, 32 and 64
bits, for every constant, in both encodings (`6B /r ib`, `69 /r iz`). -/
theorem imul_ri_matches (w : Width) (hw : Wide w) (d s : Reg64) (c : ConstExpr) (i : Instr) (hi : ImulRI w d s c i) :
    MatchesSDM i := by
  have hi64 : i.addr64 = true := by rcases hi with rfl | ⟨rfl, -⟩ <;> rfl
  refine matches_of_stepAll Flags4 _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, hok, ho, hrm, hR, hB, hcase, h15, hle⟩ := encode_imul_ri hi hw choice _ e he
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  have hx : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, hrel.gpr]
  have hrun : Sdm.runAt e p.lower.toBitVec σ = choose4 fun sf zf af pf => .ok ((), imul2Step w d
      (s₀.regs.get (.low s w)) (v.toBitVec.setWidth w.bits) σ p.upper.toBitVec (sf, zf, af, pf)) := by
    rw [← imulTail_run w hw d σ hinv, ← hx]
    rcases hcase with ⟨hform, hse, hd⟩ | ⟨hform, hd⟩
    · obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ 1 8 hd (by simp [leBytes]) rfl h15 hle
      simp only [Sdm.runAt, hform, FormName.run_IMUL_GPRv_GPRv_IMMb]
      rw [IMUL_RIb_run w d s σ hinv _ e hrm hR hB ho _ hf, imm_short w _ hse, ← hup]
    · have hz : ((min (w.bits : Int) 32 / 8)).toNat = min w.bytes 4 := by cases w <;> first | exact absurd hw id | rfl
      have hz' : BitVec.ofInt 64 (min (w.bits : Int) 32 / 8) = BitVec.ofNat 64 (min w.bytes 4) := by
        cases w <;> first | exact absurd hw id | rfl
      have hm : (Isa.Min (w.bits : Int) 32 / 8).toNat = min w.bytes 4 := hz
      obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ (min w.bytes 4) (Isa.Min w.bits 32) hd (by simp [leBytes]) hm h15 hle
      have hxx : (BitVec.ofNat (8 * min w.bytes 4) ((leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat).foldr
          (fun b acc => b.toNat + 256 * acc) 0)).signExtend w.bits = v.toBitVec.setWidth w.bits := by
        cases w <;> first | exact absurd hw id | skip
        · exact imm_full16 v
        · exact imm_full32 v
        · exact imm_full64 v hok
      simp only [Sdm.runAt, hform, FormName.run_IMUL_GPRv_GPRv_IMMz]
      rw [IMUL_RIz_run w d s σ hinv _ e hrm hR hB ho _ _ hf, hxx, hz', ← hup]
  refine ⟨fun f => imul2Step w d (s₀.regs.get (.low s w)) (v.toBitVec.setWidth w.bits) σ p.upper.toBitVec f,
    fun f => imul2K w d (s₀.regs.get (.low s w)) (v.toBitVec.setWidth w.bits) s₀ p.upper f, ?_, fun f => ?_,
    fun post => ?_⟩
  · rw [hrun]; exact choose4_picks fun f => ((), imul2Step w d (s₀.regs.get (.low s w)) (v.toBitVec.setWidth w.bits) σ p.upper.toBitVec f)
  · have hr := imul2_rel w hw d (s₀.regs.get (.low s w)) (v.toBitVec.setWidth w.bits) s₀ σ p.upper _ f hinv hrel
    exact ⟨hr.1, rfl, hr.2⟩
  · rw [hi.interp s₀ p hv]


theorem interp_imul_rmi [Labels] (aw : Width) (w : Width) (d : Reg64) (m : AddrExpr) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.value p = some dp) {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.imul (some (.reg (.low d w))) (.mem m) (.imm c))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      ∀ f : Flags4, post (imul2K w d (BitVec.ofInt w.bits i) (v.toBitVec.setWidth w.bits) st p.upper f) := by
  rw [← interp!_of_value hv]
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Operand.interp, MachineData.load,
    Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Effects.All]
  | some i =>
    simp only [Effects.All, Option.some.injEq, exists_eq_left']
    simp only [MachineData.set, Effects.All]
    exact flags4_all _

/-- The spec's `imul r, m, imm8` (`6B /r ib`), up to the memory read. -/
theorem IMUL_RMIb_step (w : Width) (d : Reg64) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip upper : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + 1#64 = upper) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.IMUL_GPRv_MEMv_IMMb (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (imulTail w d upper r.1 ⟨w.bits, x.signExtend w.bits⟩).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  have hip : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, Form.IMUL_GPRv_MEMv_IMMb, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hx, hip, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false,
    run_bind, Outcome.bind_assoc, imulTail]

/-- The spec's `imul r, m, imm16/32` (`69 /r iz`), up to the memory read. -/
theorem IMUL_RMIz_step (w : Width) (d : Reg64) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip upper : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8) = upper) (n : Nat) (x : BitVec n)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ (Isa.Min w.bits 32)).run (resetStep σ) = .ok (⟨n, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.IMUL_GPRv_MEMv_IMMz (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (imulTail w d upper r.1 ⟨w.bits, x.signExtend w.bits⟩).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hx : Isa.Sign_Extend ⟨n, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  have hdiv : Isa.div (Isa.Min (w.bits : Int) 32) 8 = .ok (min (w.bits : Int) 32 / 8) := by
    simp only [Isa.div, Isa.Min]; cases w <;> rfl
  have hip : (⟨64, nip⟩ : Bits) + (min (w.bits : Int) 32 / 8) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, Form.IMUL_GPRv_MEMv_IMMz, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hx, run_lift_ok, hdiv, hip, hH, cond_LockPrefix_run, hd_lock,
    Bool.false_eq_true, ite_false, run_bind, Outcome.bind_assoc, imulTail]


theorem encode_imul_rmi {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg64) (m : AddrExpr) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.imul (some (.reg (.low d w))) (.mem m) (.imm c))) choice val = some e) :
    Wide w ∧ ∃ v, val c = some v ∧ immOk w (some v) = true ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧
      ∃ pre ib : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ ib ∧ e.bytes.length ≤ 15 ∧
        ((e.form = .IMUL_GPRv_MEMv_IMMb ∧ ib = leBytes 1 (v.toBitVec.setWidth w.bits).toNat ∧
            ((v.toBitVec.setWidth w.bits).setWidth 8).signExtend w.bits = v.toBitVec.setWidth w.bits) ∨
         (e.form = .IMUL_GPRv_MEMv_IMMz ∧ ib = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat)) := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := imul_rows haw w _ _ _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  have hw : Wide w := by cases w <;> first | trivial | simp [imulRows] at hr
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [imulRows, h8, Bool.false_eq_true, ite_false, imulImmRows] at hr
  refine ⟨hw, ?_⟩
  cases hvc : val c with
  | none => simp [hvc] at hr
  | some v =>
  cases hi : immFields w v with
  | none => simp [hvc, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  simp only [hvc, hi, Option.bind_some] at hr
  obtain ⟨hok, hfull, hshort⟩ := immFields_spec w hw v short full hi
  refine ⟨v, rfl, hok, ?_⟩
  have key : ∀ (f : FormName) (ib : List UInt8), f.encoding.modrm = some none → f.encoding.mandatoryPrefix = none →
      ib.length ≤ min w.bytes 4 →
      ((row w f [.ofReg (Reg.low d w), .ofRm (RegOrMem.mem (w := w) m), .imm ib]).withAsz a).encode val wide = some e →
      e.form = f ∧ e.operandSize = (row w f [.ofReg (Reg.low d w), .ofRm (RegOrMem.mem (w := w) m), .imm ib]).operandSize ∧
      e.fields.asz = a ∧
      ∃ md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
        e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
        e.fields.rexX = x ∧
        ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ ib ∧ e.bytes.length ≤ 15 := by
    intro f ib hf hmp hib he
    obtain ⟨hf', ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low d w)) m ib
        (by
          have ho : (w == .W16).toNat + min w.bytes 4 ≤ 4 := by cases w <;> decide
          have hosz : (row w f [.ofReg (Reg.low d w), .ofRm (RegOrMem.mem (w := w) m), .imm ib]).base.osz = (w == .W16) := by
            simp [row, formRow, hmp]
          rw [hosz]; cases a <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega)
        (Or.inr (by simp [Row.withAsz, row, formRow, FormName.digits, hf, Place.ofRm])) e he
    simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
    exact ⟨hf', ho, by simp [hfl], md, rm, b, x, tail, hm, by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre,
      hpre, hb, h15⟩
  have hsz : ∀ f : FormName, f.encoding.mandatoryPrefix = none → f.encoding.operandSize = none →
      f.encoding.default64 = false → ∀ ps, (row w f ps).operandSize = w.bits := by
    intro f h1 h2 h3 ps
    simp only [row, formRow, FormEncoding.sizeFor, h1, h2, h3]
    cases w <;> first | exact absurd hw id | rfl
  simp only [isMem, ite_true, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    List.mem_append, List.mem_map, Option.mem_toList, List.mem_singleton] at hr
  rcases hr with ⟨s, hs, rfl⟩ | rfl
  · obtain ⟨rfl, hse⟩ := hshort s hs
    obtain ⟨hf, ho, ha, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hb, h15⟩ :=
      key _ _ rfl rfl (by cases w <;> simp [leBytes, Width.bytes]) he
    exact ⟨by rw [ho]; exact hsz _ rfl rfl rfl _, ha, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, _, hpre, hb,
      h15, Or.inl ⟨hf, rfl, hse⟩⟩
  · obtain ⟨hf, ho, ha, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hb, h15⟩ :=
      key _ full rfl rfl (by simp [hfull, leBytes]) he
    exact ⟨by rw [ho]; exact hsz _ rfl rfl rfl _, ha, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, full, hpre,
      hb, h15, Or.inr ⟨hf, hfull⟩⟩

/-- Kraken's `imul r, m, imm` matches Intel's spec at 16, 32 and 64 bits, for every constant and
every memory operand in scope, in both encodings (`6B /r ib`, `69 /r iz`), at either address size. -/
theorem imul_rmi_matches {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg64) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.regular aw w (.imul (some (.reg (.low d w))) (.mem m) (.imm c))) := by
  refine matches_of_memAllA Flags4 _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hw, v, hv, hok, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, ib, hpre, hbytes, h15, hcase⟩ :=
    encode_imul_rmi haw w d m c choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre ib hbytes h15
  rw [hpre] at hEA
  have hrip : σ.rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  have hplaced' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hhead : (pre ++ tail).length = pre.length + tail.length := List.length_append
  obtain ⟨seg, hseg, hstep⟩ : ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e p.lower.toBitVec σ =
        ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp⟩ (w.bits : Int)).run
          (resetStep σ)).bind fun r =>
          (imulTail w d p.upper.toBitVec r.1 ⟨w.bits, v.toBitVec.setWidth w.bits⟩).run r.2 := by
    rcases hcase with ⟨hform, rfl, hse⟩ | ⟨hform, rfl⟩
    · obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrip _ _ 1 8 hbytes (by simp [leBytes]) rfl h15
      rw [hhead, hpre] at hf hup
      obtain ⟨seg, hseg, hs⟩ := IMUL_RMIb_step w d σ _ e _ _ hrm hR ho haw hasz _ _ _ hEA hup.symm _ hf
      refine ⟨seg, hseg, ?_⟩
      simp only [Sdm.runAtA, hform, FormName.run_IMUL_GPRv_MEMv_IMMb]
      rw [hs, imm_short w _ hse]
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
      obtain ⟨seg, hseg, hs⟩ := IMUL_RMIz_step w d σ _ e _ _ hrm hR ho haw hasz _ _ _ hEA (by rw [hz', hup]) _ _ hf
      refine ⟨seg, hseg, ?_⟩
      simp only [Sdm.runAtA, hform, FormName.run_IMUL_GPRv_MEMv_IMMz]
      rw [hs, hx]
  refine ⟨resetStep σ, w, seg, memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp, .Memory_Read,
    fun r => imulTail w d p.upper.toBitVec r ⟨w.bits, v.toBitVec.setWidth w.bits⟩,
    fun i f => imul2Step w d (BitVec.ofInt w.bits i) (v.toBitVec.setWidth w.bits) σ p.upper.toBitVec f,
    fun i f => imul2K w d (BitVec.ofInt w.bits i) (v.toBitVec.setWidth w.bits) s₀ p.upper f,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep, fun post => ?_, fun i _ => ⟨?_, fun f => ?_⟩⟩
  · rw [interp_imul_rmi aw w d m c s₀ p dp hd hv]
  · rw [imulTail_run w hw d σ hinv]
    exact choose4_picks fun f => ((), imul2Step w d (BitVec.ofInt w.bits i) (v.toBitVec.setWidth w.bits) σ p.upper.toBitVec f)
  · have hr := imul2_rel w hw d (BitVec.ofInt w.bits i) (v.toBitVec.setWidth w.bits) s₀ σ p.upper _ f hinv hrel
    exact ⟨hr.1, rfl, hr.2⟩

/-- `imul d, s, c` and `imul d, c` are placeable with their `69 /r iz` form, whose length does not
depend on the immediate's value; with a `67` exactly when `a`. -/
theorem imul_imm_placeableA (i : Instr) (w : Width) (hw : w ≠ .W8) (d : Reg w) (s : RegOrMem w) (c : ConstExpr)
    (a : Bool) (hrows : ∀ val, rows i val = (imulImmRows val w d s c).map (·.withAsz a)) : Placeable i := by
  let fz : FormName := if isMem s then .IMUL_GPRv_MEMv_IMMz else .IMUL_GPRv_GPRv_IMMz
  refine placeable_of_row _ ((row w fz [.ofReg d, .ofRm s, .imm (leBytes (min w.bytes 4) 0)]).withAsz a)
    fun val hp => ?_
  obtain ⟨r0, hr0, hs⟩ := exists_row i val hp
  rw [hrows] at hr0
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr0
  clear hr0
  rw [Row.encode_withAsz_isSome] at hs
  simp only [imulImmRows] at hr
  split at hr
  · exact absurd hr List.not_mem_nil
  rename_i short full hsf
  obtain ⟨v, -, hi⟩ := Option.bind_eq_some_iff.mp hsf
  have hfull : full = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat :=
    (immFields_spec w (by cases w <;> first | trivial | exact absurd rfl hw) v short full hi).2.1
  refine ⟨(row w fz [.ofReg d, .ofRm s, .imm full]).withAsz a,
    by rw [hrows]; exact List.mem_map.mpr ⟨_, by simp [imulImmRows, hsf, fz], rfl⟩,
    ⟨rfl, rfl, rfl, Places.Like.append_left
      (.cons (.inl rfl) (.cons (.inl rfl) (.cons (.inr ⟨_, _, rfl, rfl, by simp [hfull, leBytes]⟩) .nil))) _⟩, ?_⟩
  rw [Row.encode_withAsz_isSome, imul_imm_row_isSome val w hw]
  have hform : ∃ f bs, r = row w f [.ofReg d, .ofRm s, .imm bs] := by
    rcases List.mem_append.mp hr with hr' | hr'
    · obtain ⟨b, -, hb⟩ := List.mem_map.mp hr'
      exact ⟨_, _, hb.symm⟩
    · exact ⟨_, _, List.mem_singleton.mp hr'⟩
  obtain ⟨f, bs, rfl⟩ := hform
  rwa [imul_imm_row_isSome val w hw] at hs

/-- `imul d, s, c` and `imul d, c` are placeable with their `69 /r iz` form, whose length does not
depend on the immediate's value. -/
theorem imul_imm_placeable (i : Instr) (w : Width) (hw : w ≠ .W8) (d : Reg w) (s : RegOrMem w) (c : ConstExpr)
    (hrows : ∀ val, rows i val = imulImmRows val w d s c) : Placeable i :=
  imul_imm_placeableA i w hw d s c false fun val => by rw [hrows, imulImmRows_withAsz_false]

theorem imul_rr_placeable (w : Width) (hw : w ≠ .W8) (d : Reg w) (s : RegOrMem w) :
    Placeable (.regular .W64 w (.imul none (.reg d) (.regOrMem s))) :=
  placeable_of_one_row _ (row w (if isMem s then .IMUL_GPRv_MEMv else .IMUL_GPRv_GPRv) [.ofReg d, .ofRm s])
    fun _ => by cases w <;> first | exact absurd rfl hw | rfl

end KrakenSDM.Spec
