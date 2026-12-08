module

public import KrakenSDM.Proofs.Mulx
public import KrakenSDM.Proofs.Vpsrld
public import KrakenSDM.Proofs.SseImm
public import KrakenSDM.Proofs.EvexTern
import all Kraken.Mem

/-!
# `shlx`, `shrx`, `sarx`

Soundness and completeness of Kraken's BMI2 shifts by a register count, `shlx d, src, cnt`
(`VEX.LZ.66.0F38.W0/W1 F7 /r`), `shrx` (`F2`) and `sarx` (`F3`), at 32 and 64 bits, from every
register and every memory operand in scope, with any three registers (equal ones included). Both
sides shift `src` (`ModRM.r/m`) by the count register (`VEX.vvvv`) masked to 5 bits (6 at 64 bits),
write the result to `d` (`ModRM.reg`) and leave the flags alone. As for `mulx` (`Proofs/Mulx.lean`),
the forms raise #UD without `CPUID.BMI2`, which `Inv` provides under the instruction's feature
(`bmi2`), and check none of the AVX state.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The masked count of a BMI2 shift or rotate at width `w`: the low 6 bits of `y` at 64 bits, its
low 5 bits otherwise, as Kraken computes it. -/
def bmi2Count (w : Width) (y : Nat) : Nat := y &&& (match w with | .W64 => 0x3f | _ => 0x1f)

/-- What shift `op` does to `x`, by count `c`, as Kraken computes it. -/
def ShiftX.bv : ShiftX → (w : Width) → BitVec w.bits → Nat → BitVec w.bits
  | .shlx, _, x, c => x <<< c
  | .shrx, _, x, c => x.ushiftRight c
  | .sarx, _, x, c => x.sshiftRight c

/-- The spec's computation of shift `op` (`Instr_SHLX`, `Instr_SHRX`, `Instr_SARX`). -/
def ShiftX.instr : ShiftX → Int → Bits → Bits → Bits
  | .shlx => Instr_SHLX
  | .shrx => Instr_SHRX
  | .sarx => Instr_SARX

/-- Kraken's operation for shift `op`. -/
def ShiftX.op : ShiftX → {w : Width} → Reg w → RegOrMem w → Reg w → Operation w
  | .shlx, _, d, s, c => .shlx d s c
  | .shrx, _, d, s, c => .shrx d s c
  | .sarx, _, d, s, c => .sarx d s c

/-- The spec's masked count: the low 5 or 6 bits of the count register, as a number. -/
theorem bmi2Count_slice (w : Width) (hw : w = .W32 ∨ w = .W64) {n : Nat} (y : BitVec n) :
    (if IsaEq.eq (w.bits : Int) (64 : Int) then Isa.Unsigned (Sliceable.slice (⟨n, y⟩ : Bits) 0 6)
      else Isa.Unsigned (Sliceable.slice (⟨n, y⟩ : Bits) 0 5)) = (bmi2Count w y.toNat : Int) := by
  rcases hw with rfl | rfl <;>
    simp only [bmi2Count, IsaEq.eq, Isa.Unsigned, Sliceable.slice_mk]
  · rw [show (0x1f : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp
  · rw [show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp

theorem ShiftX.instr_eq (op : ShiftX) (w : Width) (hw : w = .W32 ∨ w = .W64) (x y : BitVec w.bits) :
    op.instr (w.bits : Int) ⟨w.bits, x⟩ ⟨w.bits, y⟩ = ⟨w.bits, op.bv w x (bmi2Count w y.toNat)⟩ := by
  have hc := bmi2Count_slice w hw y
  cases op <;>
    simp only [ShiftX.instr, ShiftX.bv, Instr_SHLX, Instr_SHRX, Instr_SARX, Id.run, hc, Isa.Shift_Left_Logical,
      Isa.Shift_Right_Logical, Isa.Shift_Right_Arithmetic, checked, Int.toNat_natCast] <;> rfl

/-- Kraken's state after shift `op` into `d` of source value `x` by the count register's value `y`. -/
def shiftxK (op : ShiftX) (w : Width) (d : Reg64) (x y : BitVec w.bits) (s : MachineData) (pc : Int64) :
    MachineState :=
  ⟨s.setReg (.low d w) (op.bv w x (bmi2Count w y.toNat)), pc⟩

theorem interp_shiftx_rr [Labels] (op : ShiftX) (w : Width) (d s c : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (op.op (.low d w) (.reg (.low s w)) (.low c w))) st p).All post ↔
      post (shiftxK op w d (st.regs.get (.low s w)) (st.regs.get (.low c w)) st p.upper) := by
  cases op <;> cases w <;>
    simp only [ShiftX.op, Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Effects.All] <;> rfl

theorem interp_shiftx_rm [Labels] (op : ShiftX) (a w : Width) (d c : Reg64) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.value p = some dp) (post : MachineState → Prop) :
    (Kraken.run (.regular a w (op.op (.low d w) (.mem m) (.low c w))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      post (shiftxK op w d (BitVec.ofInt w.bits i) (st.regs.get (.low c w)) st p.upper) := by
  cases op <;>
  · simp only [ShiftX.op, Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load, Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr]
    rw [Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) w.bytes with
    | none => simp [Effects.All]
    | some i =>
      simp only [Option.some.injEq, exists_eq_left']
      cases w <;> rfl

/-- The spec's `VEX.W` check of a BMI2 form at width `w`: #UD unless `VEX.W` is set exactly at 64 bits. -/
def bmi2WCheck (w : Width) (c : Instruction_Context) : M Bool :=
  if w == .W64 then cond_VEX_W_0 c else cond_VEX_W_1 c

/-- The checks of the BMI2 forms, for a decode with `VEX.L` clear, `VEX.W` set at 64 bits and clear at 32,
and no `lock`, on a processor with BMI2 (`mulx_conds`). -/
theorem bmi2_conds (w : Width) (hw : w = .W32 ∨ w = .W64) (σ : St) (h : Inv σ) (hb : σ.cpuidBmi2 = true)
    (c : Instruction_Context) (hLL : c.vex_LL = Isa.bv 2 0) (hW : c.rex_w = Isa.bv 1 (w == .W64).toNat) :
    (cond_ModeRealOrVirtual c).run σ = .ok (false, σ) ∧ («cond_CPUID(BMI2)» c).run σ = .ok (false, σ) ∧
      (cond_VEX_L_1 c).run σ = .ok (false, σ) ∧ (bmi2WCheck w c).run σ = .ok (false, σ) := by
  obtain ⟨hm, hbm, hl1, hw0, hw1⟩ := mulx_conds w σ h hb c hLL hW
  refine ⟨hm, hbm, hl1, ?_⟩
  rcases hw with rfl | rfl
  · exact hw1
  · exact hw0

/-- The body of the register forms of shift `op` at width `w`. -/
def shiftxRR (op : ShiftX) (w : Width) (d : Decode) : M Unit := do
  let src1 := (← Read_GPR ((d.context.rex_b4 ++ d.context.rex_b3) ++ d.rm) (w.bits : Int))
  let src2 := (← Read_GPR (d.context.evex_v4 ++ d.context.vvvv) (w.bits : Int))
  if (Logic.not (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x0))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← bmi2WCheck w d.context) then Isa.raise 6
  if (← «cond_CPUID(BMI2)» d.context) then Isa.raise 6
  if (← cond_VEX_L_1 d.context) then Isa.raise 6
  Next_IP_write d.ip
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (op.instr (w.bits : Int) src1 src2)

theorem shiftxForm_rr (op : ShiftX) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Decode) :
    FormName.run (shiftxForm op (w == .W64) false) d = shiftxRR op w d := by
  rcases hw with rfl | rfl <;> cases op <;> rfl

/-- What shift `op` does once its sources are read: the spec's form from `Next_IP` on, and the step's end. -/
def shiftxTail (op : ShiftX) (w : Width) (d : Reg64) (nip : BitVec 64) (src1 src2 : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Write_GPR (idx d) (op.instr (w.bits : Int) src1 src2)
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem shiftxTail_run (op : ShiftX) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg64) (σ : St) (h : Inv σ)
    (nip : BitVec 64) (x y : BitVec w.bits) :
    (shiftxTail op w d nip ⟨w.bits, x⟩ ⟨w.bits, y⟩).run (resetStep σ) =
      .ok ((), regPost w d (op.bv w x (bmi2Count w y.toNat)) σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ (r : Reg64) (v : BitVec w.bits),
      (Write_GPR (idx r) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr r.fin (wr w (τ.gpr r.fin) v) }) :=
    fun τ h1 h2 r v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) r w hw' v
  simp only [shiftxTail, run_bind, Outcome.bind, run_Next_IP_write, op.instr_eq w hw x y]
  rw [hW]
  · simp only [Outcome.bind, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind, run_Next_IP,
      run_RIP_write]
    rfl
  all_goals rfl

/-- The spec's shift `op` from a register, for a decode whose fields name `d`, `s` and the count `c`. -/
theorem SHIFTX_RR_run (op : ShiftX) (w : Width) (hw : w = .W32 ∨ w = .W64) (d s c : Reg64) (σ : St) (h : Inv σ)
    (hb : σ.cpuidBmi2 = true) (dc : Decode)
    (hsrc : (dc.context.rex_b4 ++ dc.context.rex_b3) ++ dc.rm = idx s)
    (hdst : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = idx d)
    (hv : dc.context.evex_v4 ++ dc.context.vvvv = idx c) (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 (w == .W64).toNat)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step ((shiftxForm op (w == .W64) false).run dc)).run σ =
      (shiftxTail op w d nip ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩ ⟨w.bits, (σ.gpr c.fin).setWidth w.bits⟩).run
        (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hm, hbm, hl1, hwc⟩ := bmi2_conds w hw (resetStep σ) (Inv_resetStep σ h) hb dc.context hLL hW
  have hck : (Logic.not (IsaEq.eq dc.context.vex_LL (Isa.bv 2 0x0))) = false := by rw [hLL]; decide
  rw [shiftxForm_rr op w hw]
  simp only [step, shiftxRR, hsrc, hdst, hv, hip, hck, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_GPR_run (resetStep σ) hlma hcs, Outcome.bind, slice_low, cond_LockPrefix_run, hlock, hm, hbm, hl1,
    hwc, Bool.false_eq_true, ite_false, shiftxTail, run_bind]
  (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
  simp only [Outcome.bind_assoc]
  rfl

/-- The `pp` field of shift `op`'s VEX prefix: `66`, `F2` or `F3`. -/
def ShiftX.pp : ShiftX → Nat | .shlx => 1 | .shrx => 3 | .sarx => 2

theorem shiftxForm_digits' (op : ShiftX) (q m : Bool) : (shiftxForm op q m).digits = [] := by
  cases op <;> cases q <;> cases m <;> rfl

theorem shiftxForm_vexOk (op : ShiftX) (q m : Bool) : (shiftxForm op q m).encoding.vexOk = true := by
  cases op <;> cases q <;> cases m <;> rfl

theorem shiftxForm_vex (op : ShiftX) (q m : Bool) :
    vexFieldsOf (shiftxForm op q m) = fun v => { mmmmm := 2, L := 0, pp := op.pp, vvvv := v } := by
  funext v; cases op <;> cases q <;> cases m <;> rfl

theorem rows_shiftx_op (op : ShiftX) (a w : Width) (d : Reg w) (src : RegOrMem w) (c : Reg w) (val : Val) :
    rows (.regular a w (op.op d src c)) val =
      if a == .W64 then shiftxRows op w d src c else if a == .W32 then rows32 src.mem? (shiftxRows op w d src c)
      else [] := by
  cases op <;> cases a <;> rfl

/-- What `encode` gives for shift `op` from a register: `VEX.LZ.pp.0F38.W0/W1 F7 /r`, laid out as
`decodeForm_run_vex` needs. -/
theorem encode_shiftx_rr (op : ShiftX) (w : Width) (d s c : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (op.op (.low d w) (.reg (.low s w)) (.low c w))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = shiftxForm op (w == .W64) false ∧ e.bytes.length = e.ipOffset ∧
      VexLayout e ∧ e.vexF = { mmmmm := 2, L := 0, pp := op.pp, vvvv := c.num } ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧
      e.fields.rexW = (w == .W64) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_shiftx_op] at hr
  simp only [show (Width.W64 == Width.W64) = true from rfl, ite_true] at hr
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | simp (config := {decide := true}) [shiftxRows] at hr
  refine ⟨hw, ?_⟩
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  rcases hw with rfl | rfl <;> cases op <;>
    simp (config := {decide := true}) only [shiftxRows, ite_true, List.mem_singleton, Place.ofReg, Place.ofRm, regNum,
      isMem, hb32, hb64] at hr <;>
    subst hr <;>
    have hl := vexRow_layout _ _ _ _ _ e hm (shiftxForm_vexOk _ _ _) (Reg64.num_lt c)
      (by simp [Place.ok, Reg64.num_lt]) rfl (by cases d <;> cases s <;> trivial) (fun _ => rfl) <;>
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM, shiftxForm] at hm <;>
    subst hm <;>
    refine ⟨rfl, ?_, hl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp [Fields.vexBytes]

/-- `CPUID.BMI2` holds wherever a BMI2 shift may run. -/
theorem shiftx_feature (op : ShiftX) {a : Width} (w : Width) (d : Reg w) (src : RegOrMem w) (c : Reg w) :
    ∀ F : Features, (Instr.regular a w (op.op d src c)).features ≤ F → ∀ σ, Inv σ F → σ.cpuidBmi2 = true :=
  fun _ hF _ h => h.bmi2 (hF.2.2.2.1 (by cases op <;> rfl))

theorem shiftx_rel (op : ShiftX) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg64) (x y : BitVec w.bits)
    (s : MachineData) (σ : St) (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (regPost w d (op.bv w x (bmi2Count w y.toNat)) σ pc.toBitVec) ∧
      Rel (shiftxK op w d x y s pc) (regPost w d (op.bv w x (bmi2Count w y.toNat)) σ pc.toBitVec) :=
  regPost_rel w (by rcases hw with rfl | rfl <;> trivial) d _ s σ pc pc' hinv hrel

/-- Kraken's shift `op` into `d` of `s` by `c` matches Intel's spec at 32 and 64 bits, any registers. -/
theorem shiftx_rr_matches (op : ShiftX) (w : Width) (d s c : Reg64) :
    MatchesSDM (.regular .W64 w (op.op (.low d w) (.reg (.low s w)) (.low c w))) := by
  refine matches_of_stepVex _ _ (shiftx_feature op w _ _ _)
    (fun p choice e he => (encode_shiftx_rr op w d s c choice _ e he).2.2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hb => ⟨?_⟩
  obtain ⟨hw, hf, hlen, -, hvf, hrm, hR, hB, hW⟩ := encode_shiftx_rr op w d s c choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hx : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, ← hrel.gpr]
  have hy : (σ.gpr c.fin).setWidth w.bits = s₀.regs.get (.low c w) := by rw [Reg64s.get_low, ← hrel.gpr]
  have hrun : Sdm.runAtV e p.lower.toBitVec σ =
      .ok ((), regPost w d (op.bv w (s₀.regs.get (.low s w)) (bmi2Count w (s₀.regs.get (.low c w)).toNat)) σ
        p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf]
    rw [SHIFTX_RR_run op w hw d s c σ hinv hb _
      (by simp only [Enc.decodeV, Enc.decode, ctxV, hrm, hB, Option.getD_some]; rfl)
      (by simp only [Enc.decodeV, Enc.decode, ctxV, hrm, hR, Option.getD_some]; rfl)
      (by simp only [Enc.decodeV, ctxV, ctx0, hvf]; exact idx_vvvv c)
      (by simp only [Enc.decodeV, ctxV, hvf]) rfl
      (by simp only [Enc.decodeV, ctxV, hW]) p.upper.toBitVec (by rw [← hu]; rfl),
      hx, hy, shiftxTail_run op w hw d σ hinv]
  have hr := shiftx_rel op w hw d (s₀.regs.get (.low s w)) (s₀.regs.get (.low c w)) s₀ σ p.upper _ hinv hrel
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_shiftx_rr op w d s c s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => _

/-! ### From memory -/

/-- The body of the memory forms of shift `op` at width `w`. -/
def shiftxRM (op : ShiftX) (w : Width) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) :=
    (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let src2 := (← Read_GPR (d.context.evex_v4 ++ d.context.vvvv) (w.bits : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x0))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← bmi2WCheck w d.context) then Isa.raise 6
  if (← «cond_CPUID(BMI2)» d.context) then Isa.raise 6
  if (← cond_VEX_L_1 d.context) then Isa.raise 6
  let src1 := (← Logical_Mem_Read segment effective_address (w.bits : Int))
  Next_IP_write next_ip0
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (op.instr (w.bits : Int) src1 src2)

theorem shiftxForm_rm (op : ShiftX) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Decode) :
    FormName.run (shiftxForm op (w == .W64) true) d = shiftxRM op w d := by
  rcases hw with rfl | rfl <;> cases op <;> rfl

/-- A shift encoding has `VEX.W` set exactly at 64 bits (`q`). -/
theorem shiftx_rexW (op : ShiftX) (e : Enc) (q m : Bool) (hf : e.form = shiftxForm op q m) (hl : VexLayoutA e) :
    e.fields.rexW = q := by
  obtain ⟨_, hfits, -⟩ := hl
  obtain ⟨vf, hvf, -, hWv, -⟩ := hfits.vform
  rw [hf] at hvf
  cases op <;> cases q <;> cases m <;> simp [shiftxForm, form_encoding] at hvf <;> exact hWv _ (by rw [← hvf])

/-- The rows of shift `op` from memory at address size `a`: those at 64 bits, with a `67` at 32 bits. -/
theorem shiftx_m_rowsA (op : ShiftX) {a : Width} (haw : AddrW a) (w : Width) (d : Reg w) (m : AddrExpr) (c : Reg w)
    (val : Val) (q : Row) (hq : q ∈ rows (.regular a w (op.op d (.mem m) c)) val) :
    q ∈ (shiftxRows op w d (.mem m) c).map (·.withAsz (a == .W32)) := by
  rw [rows_shiftx_op] at hq
  rcases haw with rfl | rfl
  · simp only [show (Width.W32 == Width.W64) = false from rfl, show (Width.W32 == Width.W32) = true from rfl,
      Bool.false_eq_true, ite_false, ite_true] at hq
    unfold rows32 at hq
    split at hq
    · exact hq
    · cases hq
  · simp only [show (Width.W64 == Width.W64) = true from rfl, ite_true] at hq
    have h : (shiftxRows op w d (.mem m) c).map (·.withAsz false) = shiftxRows op w d (.mem m) c := by
      unfold shiftxRows; split <;> rfl
    show q ∈ (shiftxRows op w d (.mem m) c).map (·.withAsz false)
    rw [h]; exact hq

theorem encode_shiftx_rmA (op : ShiftX) {a : Width} (haw : AddrW a) (w : Width) (d c : Reg64) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular a w (op.op (.low d w) (.mem m) (.low c w))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = shiftxForm op (w == .W64) true ∧ VexLayoutA e ∧ e.fields.asz = (a == .W32) ∧
      e.vexF = { mmmmm := 2, L := 0, pp := op.pp, vvvv := c.num } ∧ e.fields.rexW = (w == .W64) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := shiftx_m_rowsA op haw w _ m _ val r hr
  generalize (a == .W32) = a' at hr ⊢
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | simp (config := {decide := true}) [shiftxRows] at hr
  refine ⟨hw, ?_⟩
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  rcases hw with rfl | rfl <;>
    simp (config := {decide := true}) only [shiftxRows, ite_true, List.map_cons, List.map_nil, List.mem_singleton,
      Place.ofReg, Place.ofRm, regNum, isMem, hb32, hb64] at hr <;>
    subst hr <;>
    obtain ⟨hf, hl, ha, hv, rest⟩ := encode_vex_mem_row_vvvvA val wide _ d.num (Reg64.num_lt d) c.num
      (Reg64.num_lt c) m (shiftxForm_digits' _ _ _) (shiftxForm_vexOk _ _ _) (by cases op <;> rfl)
      (by cases op <;> rfl) a' e hm <;>
    exact ⟨hf, hl, ha, by rw [hv, shiftxForm_vex], shiftx_rexW op e _ _ hf hl, wide, rest⟩

/-- The spec's shift `op` from memory, up to the memory read, for a decode whose fields name `d` and the
count `c` and whose effective address is `addr`. -/
theorem SHIFTX_RM_step (op : ShiftX) (w : Width) (hw : w = .W32 ∨ w = .W64) (d c : Reg64) (σ : St) (h : Inv σ)
    (hb : σ.cpuidBmi2 = true) (dc : Decode) (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm)
    {a : Width} (has : dc.address_size = a.bits)
    (hdst : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = idx d)
    (hv : dc.context.evex_v4 ++ dc.context.vvvv = idx c) (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 (w == .W64).toNat)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((shiftxForm op (w == .W64) true).run dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (shiftxTail op w d nip r.1 ⟨w.bits, (σ.gpr c.fin).setWidth w.bits⟩).run r.2 := by
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hm, hbm, hl1, hwc⟩ := bmi2_conds w hw (resetStep σ) (Inv_resetStep σ h) hb dc.context hLL hW
  have hck : (Logic.not (IsaEq.eq dc.context.vex_LL (Isa.bv 2 0x0))) = false := by rw [hLL]; decide
  rw [shiftxForm_rm op w hw]
  simp only [step, shiftxRM, hmod, hrm, has, hip, hdst, hv, hck, run_bind, run_Branch_Taken_write, run_modify,
    Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_GPR_run (resetStep σ) hlma hcs, slice_low]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, hm, hbm, hl1, hwc, Bool.false_eq_true, ite_false, shiftxTail,
    run_bind]
  (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
  simp only [Outcome.bind_assoc]
  rfl

/-- Kraken's shift `op` into `d` of memory by `c` matches Intel's spec at 32 and 64 bits, for every memory
operand in scope, at either address size. -/
theorem shiftx_rm_matchesA (op : ShiftX) {a : Width} (haw : AddrW a) (w : Width) (d c : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular a w (op.op (.low d w) (.mem m) (.low c w))) := by
  refine matches_of_faultVexA _ _ (shiftx_feature op w _ _ _)
    (fun p choice e he => (encode_shiftx_rmA op haw w d c m choice _ e he).2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hb => ⟨?_⟩
  obtain ⟨hw, hf, -, hasz, hvf, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_shiftx_rmA op haw w d c m choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := SHIFTX_RM_step op w hw d c σ hinv hb (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, hrm, hR, Option.getD_some]; rfl)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvf]; exact idx_vvvv c)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvf]) rfl
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hW]) _ _ _ rfl hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hy : (σ.gpr c.fin).setWidth w.bits = s₀.regs.get (.low c w) := by rw [Reg64s.get_low, ← hrel.gpr]
  rw [hy] at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
        (shiftxTail op w d p.upper.toBitVec r.1 ⟨w.bits, s₀.regs.get (.low c w)⟩).run r.2 := by
    simp only [Sdm.runAtVA, hf]; exact hstep
  have hK := interp_shiftx_rm op a w d c m s₀ p dp hdp
  rw [hA] at hK
  have hfault : ∀ P, ¬ (∃ i, Mem.loadInt s₀.dmem A w.bytes = some i) →
      ¬ (Sdm.runAtVA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    cases hl : Mem.loadInt s₀.dmem A w.bytes with
    | some i => exact absurd ⟨i, hl⟩ hQ
    | none =>
      exact Logical_Mem_Read_fault_w w ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        .Memory_Read hl _
  cases hl : Mem.loadInt s₀.dmem A w.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.lower⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    have hr := shiftx_rel op w hw d (BitVec.ofInt w.bits i) (s₀.regs.get (.low c w)) s₀ σ p.upper _ hinv hrel
    refine ⟨True, false, fun _ => regPost w d (op.bv w (BitVec.ofInt w.bits i)
      (bmi2Count w (s₀.regs.get (.low c w)).toNat)) σ p.upper.toBitVec,
      fun _ => shiftxK op w d (BitVec.ofInt w.bits i) (s₀.regs.get (.low c w)) s₀ p.upper, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · have hdet := (Logical_Mem_Read_det_w w ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg
        hseg A .Memory_Read rfl i hl).bind_det
        (f := fun r => (shiftxTail op w d p.upper.toBitVec r.1 ⟨w.bits, s₀.regs.get (.low c w)⟩).run r.2)
        (b := ((), regPost w d (op.bv w (BitVec.ofInt w.bits i) (bmi2Count w (s₀.regs.get (.low c w)).toNat)) σ
          p.upper.toBitVec))
        (by rw [shiftxTail_run op w hw d σ hinv]; rfl)
      rw [hrun]
      exact hdet.all P

/-! ## `rorx` -/

/-- The spec's `rorx` (`Instr_RORX`) of `x` by the immediate byte `b`: a rotation by `b` masked to 5 or 6
bits. -/
theorem Instr_RORX_eq (w : Width) (hw : w = .W32 ∨ w = .W64) (x : BitVec w.bits) (b : BitVec 8) :
    Instr_RORX (w.bits : Int) ⟨w.bits, x⟩ ⟨8, b⟩ = ⟨w.bits, x.rotateRight (bmi2Count w b.toNat)⟩ := by
  simp only [Instr_RORX, Id.run, bmi2Count_slice w hw b, Isa.Rotate_Right, checked, Int.toNat_natCast]
  rfl

/-- Kraken's state after `rorx d, src, imm` with source value `x` and immediate value `v`. -/
def rorxK (w : Width) (d : Reg64) (x : BitVec w.bits) (v : Int64) (s : MachineData) (pc : Int64) : MachineState :=
  ⟨s.setReg (.low d w) (x.rotateRight (bmi2Count w (v.toBitVec.take 8).toNat)), pc⟩

theorem interp_rorx_rr [Labels] (w : Width) (d s : Reg64) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.rorx (.low d w) (.reg (.low s w)) c)) st p).All post ↔
      post (rorxK w d (st.regs.get (.low s w)) v st p.upper) := by
  rw [← interp!_of_value hv]
  cases w <;> simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Effects.All] <;> rfl

theorem interp_rorx_rm [Labels] (a w : Width) (d : Reg64) (m : AddrExpr) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.value p = some dp) {v : Int64} (hv : c.value p = some v)
    (post : MachineState → Prop) :
    (Kraken.run (.regular a w (.rorx (.low d w) (.mem m) c)) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      post (rorxK w d (BitVec.ofInt w.bits i) v st p.upper) := by
  rw [← interp!_of_value hv]
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load, Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left']
    cases w <;> rfl

/-- The spec's opcode check of the `rorx` forms: `VEX.pp` is `F2`, `VEX.L` clear and `VEX.vvvv` unused. -/
theorem rorx_check (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 3) (hLL : c.vex_LL = Isa.bv 2 0)
    (hvv : c.vvvv = Isa.bv 4 0) :
    (Logic.not (Logic.and (Logic.and (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x3)) (IsaEq.eq c.vex_LL (Isa.bv 2 0x0)))
      (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1)))
      (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7)))) = false := by
  rw [hpp, hLL, hvv]; decide

/-- The body of the register forms of `rorx` at width `w`. -/
def rorxRR (w : Width) (d : Decode) : M Unit := do
  let src := (← Read_GPR ((d.context.rex_b4 ++ d.context.rex_b3) ++ d.rm) (w.bits : Int))
  let imm8 := (← Mem_Fetch d.ip (8 : Int))
  if (Logic.not (Logic.and (Logic.and (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x3))
      (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x0)))
      (IsaEq.eq (Logic.not (Sliceable.slice d.context.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1)))
      (IsaEq.eq (Logic.not (Sliceable.slice d.context.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← bmi2WCheck w d.context) then Isa.raise 6
  if (← «cond_CPUID(BMI2)» d.context) then Isa.raise 6
  if (← cond_VEX_L_1 d.context) then Isa.raise 6
  Next_IP_write (d.ip + (1 : Int))
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Instr_RORX (w.bits : Int) src imm8)

theorem rorxForm_rr (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Decode) :
    FormName.run (rorxForm (w == .W64) false) d = rorxRR w d := by
  rcases hw with rfl | rfl <;> rfl

/-- What `rorx` does once its source and immediate are read. -/
def rorxTail (w : Width) (d : Reg64) (nip : BitVec 64) (src imm8 : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Write_GPR (idx d) (Instr_RORX (w.bits : Int) src imm8)
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem rorxTail_run (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (x : BitVec w.bits) (b : BitVec 8) :
    (rorxTail w d nip ⟨w.bits, x⟩ ⟨8, b⟩).run (resetStep σ) =
      .ok ((), regPost w d (x.rotateRight (bmi2Count w b.toNat)) σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ (r : Reg64) (v : BitVec w.bits),
      (Write_GPR (idx r) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr r.fin (wr w (τ.gpr r.fin) v) }) :=
    fun τ h1 h2 r v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) r w hw' v
  simp only [rorxTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_RORX_eq w hw x b]
  rw [hW]
  · simp only [Outcome.bind, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind, run_Next_IP,
      run_RIP_write]
    rfl
  all_goals rfl

/-- The spec's `rorx` from a register, for a decode whose fields name `d` and `s`, with immediate byte `b`. -/
theorem RORX_RR_run (w : Width) (hw : w = .W32 ∨ w = .W64) (d s : Reg64) (σ : St) (h : Inv σ)
    (hb : σ.cpuidBmi2 = true) (dc : Decode)
    (hsrc : (dc.context.rex_b4 ++ dc.context.rex_b3) ++ dc.rm = idx s)
    (hdst : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = idx d)
    (hvv : dc.context.vvvv = Isa.bv 4 0) (hpp : dc.context.vex_pp = Isa.bv 2 3) (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 (w == .W64).toNat)
    (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (b : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, b⟩, resetStep σ)) :
    (step ((rorxForm (w == .W64) false).run dc)).run σ =
      (rorxTail w d (ip + 1#64) ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩ ⟨8, b⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hm, hbm, hl1, hwc⟩ := bmi2_conds w hw (resetStep σ) (Inv_resetStep σ h) hb dc.context hLL hW
  rw [rorxForm_rr w hw]
  simp only [step, rorxRR, hsrc, hdst, hip, rorx_check _ hpp hLL hvv, run_bind, run_Branch_Taken_write, run_modify,
    Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_GPR_run (resetStep σ) hlma hcs, Outcome.bind, slice_low, hfetch, cond_LockPrefix_run, hlock, hm,
    hbm, hl1, hwc, Bool.false_eq_true, ite_false, rorxTail, run_bind]
  (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
  simp only [Outcome.bind_assoc]
  rfl

theorem rorxForm_vexOk (q m : Bool) : (rorxForm q m).encoding.vexOk = true := by
  cases q <;> cases m <;> rfl

theorem rorxForm_vex (q m : Bool) :
    vexFieldsOf (rorxForm q m) = fun v => { mmmmm := 3, L := 0, pp := 3, vvvv := v } := by
  funext v; cases q <;> cases m <;> rfl

/-- The rows of `rorx` at address size `a`. -/
theorem rows_rorx_A (a w : Width) (d : Reg w) (src : RegOrMem w) (c : ConstExpr) (val : Val) :
    rows (.regular a w (.rorx d src c)) val =
      if a == .W64 then rorxRows val w d src c else if a == .W32 then rows32 src.mem? (rorxRows val w d src c)
      else [] := by
  cases a <;> rfl

/-- What `encode` gives for `rorx d, s, imm8`: `VEX.LZ.F2.0F3A.W0/W1 F0 /r ib`. -/
theorem encode_rorx_rr (w : Width) (d s : Reg64) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.rorx (.low d w) (.reg (.low s w)) c)) choice val = some e) :
    ∃ v, val c = some v ∧ (w = .W32 ∨ w = .W64) ∧ e.form = rorxForm (w == .W64) false ∧ VexLayout e ∧
      e.vexF = { mmmmm := 3, L := 0, pp := 3, vvvv := 0 } ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧
      e.fields.rexW = (w == .W64) ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_rorx_A] at hr
  simp only [show (Width.W64 == Width.W64) = true from rfl, ite_true, rorxRows, imm8Place] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  simp only [hv] at hr
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | simp (config := {decide := true}) at hr
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  by_cases hr8 : -128 ≤ v.toInt ∧ v.toInt < 256
  · refine ⟨v, rfl, hw, ?_⟩
    rcases hw with rfl | rfl <;>
      simp (config := {decide := true}) only [hr8, and_self, ite_true, List.mem_singleton, Place.ofReg, Place.ofRm,
        regNum, isMem, hb32, hb64] at hr <;>
      subst hr <;>
      have hl := vexRow_layout _ _ _ _ _ e hm (rorxForm_vexOk _ _) (by decide)
        (by simp [Place.ok, Reg64.num_lt]) rfl
        (by simp [FormName.digits, form_encoding, rorxForm, Place.shape, Covers])
        (fun _ => by simp [Place.kind, form_encoding, rorxForm]) <;>
      simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
        List.foldlM, rorxForm] at hm <;>
      subst hm <;>
      refine ⟨rfl, hl, rfl, rfl, rfl, rfl, rfl, ?_⟩ <;>
      simp (config := {decide := true}) [leBytes, Fields.vexBytes] <;>
      split <;> simp
  · rcases hw with rfl | rfl <;> simp [hr8] at hr

/-- `CPUID.BMI2` holds wherever `rorx` may run. -/
theorem rorx_feature {a : Width} (w : Width) (d : Reg w) (src : RegOrMem w) (c : ConstExpr) :
    ∀ F : Features, (Instr.regular a w (.rorx d src c)).features ≤ F → ∀ σ, Inv σ F → σ.cpuidBmi2 = true :=
  fun _ hF _ h => h.bmi2 (hF.2.2.2.1 rfl)

/-- Kraken's `rorx d, s, imm8` matches Intel's spec at 32 and 64 bits, any registers and any immediate
that fits a byte. -/
theorem rorx_rr_matches (w : Width) (d s : Reg64) (c : ConstExpr) :
    MatchesSDM (.regular .W64 w (.rorx (.low d w) (.reg (.low s w)) c)) := by
  refine matches_of_stepVex _ _ (rorx_feature w _ _ _)
    (fun p choice e he => by obtain ⟨_, _, _, _, hl, _⟩ := encode_rorx_rr w d s c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hb => ⟨?_⟩
  obtain ⟨v, hvc, hw, hf, -, hvf, hrm, hR, hB, hW, hdrop, h15, hle⟩ := encode_rorx_rr w d s c choice _ e he
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  have hx : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, ← hrel.gpr]
  have hstep := RORX_RR_run w hw d s σ hinv hb (e.decodeV e.vexF p.lower.toBitVec σ.ds)
    (by simp only [Enc.decodeV, Enc.decode, ctxV, hrm, hB, Option.getD_some]; rfl)
    (by simp only [Enc.decodeV, Enc.decode, ctxV, hrm, hR, Option.getD_some]; rfl)
    (by simp only [Enc.decodeV, ctxV, ctx0, hvf]) (by simp only [Enc.decodeV, ctxV, hvf])
    (by simp only [Enc.decodeV, ctxV, hvf]) rfl (by simp only [Enc.decodeV, ctxV, hW]) _ rfl _ hfe
  rw [imm8_take, ← hup, hx, rorxTail_run w hw d σ hinv] at hstep
  have hr := regPost_rel w (by rcases hw with rfl | rfl <;> trivial) d
    ((s₀.regs.get (.low s w)).rotateRight (bmi2Count w (v.toBitVec.take 8).toNat)) s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), regPost w d
      ((s₀.regs.get (.low s w)).rotateRight (bmi2Count w (v.toBitVec.take 8).toNat)) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => _
  · rw [interp_rorx_rr (hv := hvc)]; exact Iff.rfl

/-- The body of the memory forms of `rorx` at width `w`. -/
def rorxRM (w : Width) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) :=
    (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let imm8 := (← Mem_Fetch next_ip0 (8 : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if (Logic.not (Logic.and (Logic.and (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x3))
      (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x0)))
      (IsaEq.eq (Logic.not (Sliceable.slice d.context.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1)))
      (IsaEq.eq (Logic.not (Sliceable.slice d.context.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← bmi2WCheck w d.context) then Isa.raise 6
  if (← «cond_CPUID(BMI2)» d.context) then Isa.raise 6
  if (← cond_VEX_L_1 d.context) then Isa.raise 6
  let src := (← Logical_Mem_Read segment effective_address (w.bits : Int))
  Next_IP_write (next_ip0 + (1 : Int))
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Instr_RORX (w.bits : Int) src imm8)

theorem rorxForm_rm (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Decode) :
    FormName.run (rorxForm (w == .W64) true) d = rorxRM w d := by
  rcases hw with rfl | rfl <;> rfl

/-- A `rorx` encoding has `VEX.W` set exactly at 64 bits (`q`). -/
theorem rorx_rexW (e : Enc) (q m : Bool) (hf : e.form = rorxForm q m) (hl : VexLayoutA e) : e.fields.rexW = q := by
  obtain ⟨_, hfits, -⟩ := hl
  obtain ⟨vf, hvf, -, hWv, -⟩ := hfits.vform
  rw [hf] at hvf
  cases q <;> cases m <;> simp [rorxForm, form_encoding] at hvf <;> exact hWv _ (by rw [← hvf])

/-- The rows of `rorx` at address size `a`: those at 64 bits, with a `67` at 32 bits. -/
theorem rorx_rowsA {a : Width} (haw : AddrW a) (w : Width) (d : Reg w) (src : RegOrMem w) (c : ConstExpr)
    (val : Val) (r : Row) (hr : r ∈ rows (.regular a w (.rorx d src c)) val) :
    r ∈ (rorxRows val w d src c).map (·.withAsz (a == .W32)) := by
  rw [rows_rorx_A] at hr
  rcases haw with rfl | rfl
  · simp only [show (Width.W32 == Width.W64) = false from rfl, show (Width.W32 == Width.W32) = true from rfl,
      Bool.false_eq_true, ite_false, ite_true] at hr
    unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · simp only [show (Width.W64 == Width.W64) = true from rfl, ite_true] at hr
    have h64 : (rorxRows val w d src c).map (·.withAsz false) = rorxRows val w d src c := by
      simp only [rorxRows]; split
      · split <;> rfl
      · rfl
    show r ∈ List.map (fun x : Row => x.withAsz false) _; rw [h64]; exact hr

/-- `encode_vex_mem_row_vvvvA` for a VEX row with an immediate byte after the memory operand. -/
theorem encode_vex_mem_imm_rowA (val : Val) (wide : Bool) (f : FormName) (n : Nat) (hn : n < 16) (vvvv : Nat)
    (hvv : vvvv < 16) (m : AddrExpr) (bs : List UInt8) (hbs : bs.length = 1) (hdig : f.digits = [])
    (hok : f.encoding.vexOk = true) (hmod : f.encoding.modrm = some none) (hmem : f.encoding.memory = true) (a : Bool)
    (e : Enc) (he : ((vexRow f vvvv [.reg n false false, .rmMem m, .imm bs]).withAsz a).encode val wide = some e) :
    e.form = f ∧ VexLayoutA e ∧ e.fields.asz = a ∧ e.vexF = vexFieldsOf f vvvv ∧
    ∃ md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, n % 8, rm) ∧ e.fields.rexR = n / 8 ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ bs ∧ e.bytes.length ≤ 15 := by
  obtain ⟨hl, ha⟩ := vexRow_layoutA _ _ _ _ _ a e he hok hvv (by simp [Place.ok, hn]) rfl
    (by simp [hdig, hmod, Place.shape, Covers]) (fun _ => by simp [Place.kind, hmem])
  simp only [Row.encode, Row.withAsz, vexRow, hdig, List.nil_append] at he
  cases hm : memFields val wide m with
  | none => simp [List.foldlM, Place.apply, hm] at he
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    have ht := (memFields_tail val wide m md rm b x tail hm).1
    simp only [List.foldlM, Place.apply, hm, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?] at he
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at he
    cases he
    refine ⟨rfl, hl, ha, rfl, md, rm, b, x, tail, rfl, rfl, rfl, rfl, rfl, _, rfl, by simp, ?_⟩
    unfold Fields.vexBytes Fields.aszBytes
    split <;> split <;> simp [hbs] <;> omega

/-- What `encode` gives for `rorx d, m, imm8` at address size `a`. -/
theorem encode_rorx_rmA {a : Width} (haw : AddrW a) (w : Width) (d : Reg64) (m : AddrExpr) (c : ConstExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular a w (.rorx (.low d w) (.mem m) c)) choice val = some e) :
    ∃ v, val c = some v ∧ (w = .W32 ∨ w = .W64) ∧ e.form = rorxForm (w == .W64) true ∧ VexLayoutA e ∧
      e.fields.asz = (a == .W32) ∧ e.vexF = { mmmmm := 3, L := 0, pp := 3, vvvv := 0 } ∧
      e.fields.rexW = (w == .W64) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
      e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  replace hr := rorx_rowsA haw w _ _ c val r hr
  generalize (a == .W32) = asz at hr hm ⊢
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | simp (config := {decide := true}) [rorxRows] at hr
  cases hi : imm8Place val c with
  | none => rcases hw with rfl | rfl <;> simp [rorxRows, hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  refine ⟨v, hv, hw, ?_⟩
  rcases hw with rfl | rfl <;>
    simp (config := {decide := true}) only [rorxRows, hi, ite_true, List.map_cons, List.map_nil, List.mem_singleton,
      Place.ofReg, Place.ofRm, regNum, isMem, hb32, hb64, Bool.true_or, Bool.or_true] at hr <;>
    subst hr <;>
    obtain ⟨hf, hl, ha, hvf, rest⟩ :=
      encode_vex_mem_imm_rowA val wide _ d.num (Reg64.num_lt d) 0 (by decide) m _ (by simp [leBytes])
        (rorxForm_digits _ _) (rorxForm_vexOk _ _) rfl rfl asz e hm <;>
    exact ⟨hf, hl, ha, by rw [hvf, rorxForm_vex], rorx_rexW e _ _ hf hl, wide, rest⟩


/-- The spec's `rorx` from memory, up to the memory read. -/
theorem RORX_RM_step (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg64) (σ : St) (h : Inv σ)
    (hb : σ.cpuidBmi2 = true) (dc : Decode) (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm)
    {a : Width} (has : dc.address_size = a.bits)
    (hdst : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = idx d)
    (hvv : dc.context.vvvv = Isa.bv 4 0) (hpp : dc.context.vex_pp = Isa.bv 2 3) (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 (w == .W64).toNat)
    (ip addr nip upper : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip upper addr u) (hup : nip + 1#64 = upper)
    (b : BitVec 8) (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, b⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step ((rorxForm (w == .W64) true).run dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (rorxTail w d upper r.1 ⟨8, b⟩).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hm, hbm, hl1, hwc⟩ := bmi2_conds w hw (resetStep σ) (Inv_resetStep σ h) hb dc.context hLL hW
  have hip1 : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  rw [rorxForm_rm w hw]
  simp only [step, rorxRM, hmod, hrm, has, hip, hdst, rorx_check _ hpp hLL hvv, run_bind, run_Branch_Taken_write,
    run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hip1, hH]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, hm, hbm, hl1, hwc, Bool.false_eq_true, ite_false, rorxTail,
    run_bind]
  (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
  simp only [Outcome.bind_assoc]

/-- Kraken's `rorx d, m, imm8` matches Intel's spec at 32 and 64 bits, for every memory operand in scope, at
either address size. -/
theorem rorx_rm_matchesA {a : Width} (haw : AddrW a) (w : Width) (d : Reg64) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.regular a w (.rorx (.low d w) (.mem m) c)) := by
  refine matches_of_faultVexA _ _ (rorx_feature w _ _ _)
    (fun p choice e he => by obtain ⟨_, _, _, _, hl, _⟩ := encode_rorx_rmA haw w d m c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hb => ⟨?_⟩
  obtain ⟨v, hvc, hw, hf, -, hasz, hvf, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_rorx_rmA haw w d m c choice _ e he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre _ hbytes h15
  rw [hpre] at hEA
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  obtain ⟨seg, hseg, hstep⟩ := RORX_RM_step w hw d σ hinv hb (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, hrm, hR, Option.getD_some]; rfl)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvf]) (by simp only [Enc.decodeVA, ctxVA, ctxV, hvf])
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvf]) rfl
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hW]) _ _ _ _ rfl hEA hup.symm _ hfe
  rw [imm8_take] at hstep
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
        (rorxTail w d p.upper.toBitVec r.1 ⟨8, v.toBitVec.take 8⟩).run r.2 := by
    simp only [Sdm.runAtVA, hf]; exact hstep
  have hK := interp_rorx_rm a w d m c s₀ p dp hdp hvc
  rw [hA] at hK
  have hfault : ∀ P, ¬ (∃ i, Mem.loadInt s₀.dmem A w.bytes = some i) →
      ¬ (Sdm.runAtVA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    cases hl : Mem.loadInt s₀.dmem A w.bytes with
    | some i => exact absurd ⟨i, hl⟩ hQ
    | none =>
      exact Logical_Mem_Read_fault_w w ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        .Memory_Read hl _
  cases hl : Mem.loadInt s₀.dmem A w.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.lower⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    have hr := regPost_rel w (by rcases hw with rfl | rfl <;> trivial) d
      ((BitVec.ofInt w.bits i).rotateRight (bmi2Count w (v.toBitVec.take 8).toNat)) s₀ σ p.upper _ hinv hrel
    refine ⟨True, false, fun _ => regPost w d ((BitVec.ofInt w.bits i).rotateRight
      (bmi2Count w (v.toBitVec.take 8).toNat)) σ p.upper.toBitVec,
      fun _ => rorxK w d (BitVec.ofInt w.bits i) v s₀ p.upper, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · have hdet := (Logical_Mem_Read_det_w w ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg
        hseg A .Memory_Read rfl i hl).bind_det
        (f := fun r => (rorxTail w d p.upper.toBitVec r.1 ⟨8, v.toBitVec.take 8⟩).run r.2)
        (b := ((), regPost w d ((BitVec.ofInt w.bits i).rotateRight (bmi2Count w (v.toBitVec.take 8).toNat)) σ
          p.upper.toBitVec))
        (by rw [rorxTail_run w hw d σ hinv]; rfl)
      rw [hrun]
      exact hdet.all P

/-- `rorx` has one row of a fixed length wherever it is encodable. -/
theorem rorx_placeable {a : Width} (haw : AddrW a) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg w)
    (src : RegOrMem w) (c : ConstExpr) :
    Placeable (.regular a w (.rorx d src c)) :=
  placeable_of_row _ ((vexRow (rorxForm (w == .W64) (isMem src)) 0 [.ofReg d, .ofRm src, .imm (leBytes 1 0)]).withAsz
      (a == .W32))
    fun val hp => by
      obtain ⟨r, hr, hs⟩ := exists_row _ val hp
      refine ⟨r, hr, ?_, hs⟩
      have hw2 : (w == .W32 || w == .W64) = true := by rcases hw with rfl | rfl <;> rfl
      replace hr := rorx_rowsA haw w d src c val r hr
      simp only [rorxRows, hw2, ite_true] at hr
      split at hr
      · rename_i i hi
        obtain ⟨v, -, rfl⟩ := imm8Place_some val c i hi
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr
        subst hr
        exact ⟨rfl, rfl, rfl, Places.Like.append_left (.cons (.inl rfl) (.cons (.inl rfl)
          (.cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil))) _⟩
      · cases hr

/-! ### Coverage -/

theorem shiftx_placeable (op : ShiftX) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg w) (src : RegOrMem w)
    (c : Reg w) : Placeable (.regular .W64 w (op.op d src c)) :=
  placeable_of_one_row _ (vexRow (shiftxForm op (w == .W64) (isMem src)) (regNum c).1 [.ofReg d, .ofRm src])
    fun val => by rw [rows_shiftx_op]; rcases hw with rfl | rfl <;> rfl

/-- Every shift `op` at 32 or 64 bits, from a register or an in-scope memory operand, has `MatchesSDM` and
`Placeable`. -/
theorem shiftx_proved (op : ShiftX) (w : Width) (d : Reg w) (src : RegOrMem w) (c : Reg w)
    (h : (w == .W32 || w == .W64) = true) :
    MatchesSDM (.regular .W64 w (op.op d src c)) ∧ Placeable (.regular .W64 w (op.op d src c)) := by
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | exact absurd h (by decide)
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  refine ⟨?_, shiftx_placeable op w hw d src c⟩
  cases d with
  | low d _ =>
    cases c with
    | low c _ =>
      rcases src with s | m
      · cases s with
        | low s _ => exact shiftx_rr_matches op w d s c
        | _ => exact absurd hw' id
      · exact shiftx_rm_matchesA op (.inr rfl) w d c m
    | _ => exact absurd hw' id
  | _ => exact absurd hw' id

/-- Every shift `op` at a 32-bit address size has `MatchesSDM` and `Placeable`: from a memory operand in
scope there (`memInScope32`), at 32 or 64 bits, it has the row at 64 bits with a `67` before the VEX
prefix, and otherwise none. -/
theorem shiftx32_proved (op : ShiftX) (w : Width) (d : Reg w) (src : RegOrMem w) (c : Reg w) :
    MatchesSDM (.regular .W32 w (op.op d src c)) ∧ Placeable (.regular .W32 w (op.op d src c)) := by
  have hrows : ∀ val, rows (.regular .W32 w (op.op d src c)) val = rows32 src.mem? (shiftxRows op w d src c) :=
    fun val => by rw [rows_shiftx_op]; rfl
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases src with s | m
    · cases h
    · by_cases hw : w = .W32 ∨ w = .W64
      · have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
        cases d with
        | low d _ =>
          cases c with
          | low c _ =>
            refine ⟨shiftx_rm_matchesA op (.inl rfl) w d c m, ?_⟩
            rcases hw with rfl | rfl <;>
              exact placeable_of_one_row _ _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
          | _ => exact absurd hw' id
        | _ => exact absurd hw' id
      · exact matches_of_no_rows _ fun val => by
          rw [hrows]; unfold rows32; rw [h]
          cases w <;> first | exact absurd (.inl rfl) hw | exact absurd (.inr rfl) hw | rfl

/-- Every `rorx` at 32 or 64 bits, from a register or an in-scope memory operand, has `MatchesSDM` and
`Placeable`. -/
theorem rorx_proved (w : Width) (d : Reg w) (src : RegOrMem w) (c : ConstExpr) (h : (w == .W32 || w == .W64) = true) :
    MatchesSDM (.regular .W64 w (.rorx d src c)) ∧ Placeable (.regular .W64 w (.rorx d src c)) := by
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | exact absurd h (by decide)
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  refine ⟨?_, rorx_placeable (.inr rfl) w hw d src c⟩
  cases d with
  | low d _ =>
    rcases src with s | m
    · cases s with
      | low s _ => exact rorx_rr_matches w d s c
      | _ => exact absurd hw' id
    · exact rorx_rm_matchesA (.inr rfl) w d m c
  | _ => exact absurd hw' id

/-- Every `rorx` at a 32-bit address size has `MatchesSDM` and `Placeable`. -/
theorem rorx32_proved (w : Width) (d : Reg w) (src : RegOrMem w) (c : ConstExpr) :
    MatchesSDM (.regular .W32 w (.rorx d src c)) ∧ Placeable (.regular .W32 w (.rorx d src c)) := by
  have hrows : ∀ val, rows (.regular .W32 w (.rorx d src c)) val = rows32 src.mem? (rorxRows val w d src c) :=
    fun _ => rfl
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases src with s | m
    · cases h
    · by_cases hw : w = .W32 ∨ w = .W64
      · have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
        cases d with
        | low d _ => exact ⟨rorx_rm_matchesA (.inl rfl) w d m c, rorx_placeable (.inl rfl) w hw _ _ c⟩
        | _ => exact absurd hw' id
      · exact matches_of_no_rows _ fun val => by
          rw [hrows]; unfold rows32; rw [h]
          cases w <;> first | exact absurd (.inl rfl) hw | exact absurd (.inr rfl) hw | rfl

end KrakenSDM.Spec
