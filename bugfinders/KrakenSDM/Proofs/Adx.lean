module

public import KrakenSDM.Proofs.Imul2
public import KrakenSDM.Proofs.Movx
public import KrakenSDM.Proofs.Flag
import all Kraken.Mem

open Kraken.X64

/-!
# `adcx` and `adox`

Soundness and completeness of Kraken's `adcx d, s` (`66 0F 38 F6 /r`) and `adox d, s`
(`F3 0F 38 F6 /r`) at 32 and 64 bits, from every register and every memory operand in scope. Both
add the source, the destination and one flag (CF for `adcx`, OF for `adox`, `adxBit`) into the
destination, and set that flag to the carry out; no other flag changes. The spec's forms raise #UD
without `CPUID.ADX`, which `Inv` provides when the instruction's features (`adx`) are assumed, so the
proofs use `matches_of_stepWith` and `matches_of_memWith`. The `F3` memory forms use
`encode_mem_row_rep`.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The flag `adcx` (`ox` false: CF, bit 0) or `adox` (OF, bit 11) reads and writes. -/
def adxBit (ox : Bool) : Nat := if ox then 11 else 0

/-- The spec's `Instr_ADCX` or `Instr_ADOX`. -/
def adxInstr (ox : Bool) : Int → Bits → Bits → M Bits := if ox then Instr_ADOX else Instr_ADCX

theorem flag_slice (r : BitVec 64) (i : Nat) :
    (Sliceable.slice (⟨64, r⟩ : Bits) (i : Int) 1 : Bits) = ⟨1, BitVec.ofBool (r.getLsbD i)⟩ := by
  simp [Sliceable.slice_mk]; simpa using BitVec.setWidth_one_ushiftRight r i

theorem setSlice_Bit (r : BitVec 64) (i : Nat) (b : Bool) :
    Isa.setSlice (⟨64, r⟩ : Bits) (i : Int) 1 (Isa.Bit b) = ⟨64, setFlag i b r⟩ := by
  cases b <;> exact setSlice_bit r i _

theorem adxInstr_run (ox : Bool) (n : Nat) (hn : 4 ≤ n) (a b : BitVec n) (σ : St) :
    (adxInstr ox (n : Int) ⟨n, a⟩ ⟨n, b⟩).run σ =
      let c := σ.rflags.getLsbD (adxBit ox)
      let f := (a + b + BitVec.ofNat n c.toNat).toNat != a.toNat + b.toNat + c.toNat
      .ok (⟨n, a + b + BitVec.ofNat n c.toNat⟩, { σ with rflags := setFlag (adxBit ox) f σ.rflags }) := by
  cases ox
  · have hcf : RFLAGS_Type.CF ⟨64, σ.rflags⟩ = ⟨1, BitVec.ofBool (σ.rflags.getLsbD 0)⟩ := flag_slice _ 0
    simp only [adxInstr, adxBit, Bool.false_eq_true, ite_false, Instr_ADCX, run_bind, run_RFLAGS, Outcome.bind, hcf,
      Add_eq_c n hn]
    simp only [RFLAGS_Type.set_CF, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_Bit, run_RFLAGS_write,
      Outcome.bind, run_pure]
  · have hof : RFLAGS_Type.OF ⟨64, σ.rflags⟩ = ⟨1, BitVec.ofBool (σ.rflags.getLsbD 11)⟩ := flag_slice _ 11
    simp only [adxInstr, adxBit, ite_true, Instr_ADOX, run_bind, run_RFLAGS, Outcome.bind, hof, Add_eq_c n hn]
    simp only [RFLAGS_Type.set_OF, show ((11 : Int)) = ((11 : Nat) : Int) from rfl, setSlice_Bit, run_RFLAGS_write,
      Outcome.bind, run_pure]


/-- `adcx` (`ox` false) or `adox` (`ox` true). -/
def adxOp {w : Width} : Bool → Reg w → RegOrMem w → Operation w
  | false => .adcx
  | true => .adox

@[op_legacy] theorem adxOp_vex (ox : Bool) {w : Width} (d : Reg w) (s : RegOrMem w) : (adxOp ox d s).vex = false := by
  cases ox <;> rfl

/-- Kraken's carry-in for `adcx` (`ox` false: CF) or `adox` (OF). -/
def adxKc (ox : Bool) (f : StatusFlags) : Bool := if ox then f.of else f.cf

/-- Kraken's status flags after `adcx`/`adox` sets its flag to `c`. -/
def adxKf (ox : Bool) (f : StatusFlags) (c : Bool) : StatusFlags :=
  if ox then { f with of := c } else { f with cf := c }

/-- Kraken's state after `adcx`/`adox` with source value `x` into `d` (holding `y`). -/
def adxK (ox : Bool) (w : Width) (d : Reg64) (x y : BitVec w.bits) (s : MachineData) (pc : Int64) : MachineState :=
  let c := adxKc ox s.status
  let v := x + y + c
  let r := { s with regs := s.regs.set (.low d w) v }
  ⟨{ r with status := adxKf ox s.status (v.unsigned != x.unsigned + y.unsigned + c) }, pc⟩

theorem interp_adx_rr [Labels] (ox : Bool) (w : Width) (d s : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (adxOp ox (.low d w) (.reg (.low s w)))) st p).All post ↔
      post (adxK ox w d (st.regs.get (.low s w)) (st.regs.get (.low d w)) st p.upper) := by
  cases ox <;>
  · simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All, adxOp]
    rfl

/-- What `adcx`/`adox` do once both operands are read. -/
def adxTail (ox : Bool) (w : Width) (d : Reg64) (nip : BitVec 64) (a b : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← adxInstr ox (w.bits : Int) a b
  Write_GPR (idx d) r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The state after Intel's `adcx`/`adox` of `x` into `d` (holding `y`), ending at `nip`. -/
def adxStep (ox : Bool) (w : Width) (d : Reg64) (y x : BitVec w.bits) (σ : St) (nip : BitVec 64) : St :=
  let c := σ.rflags.getLsbD (adxBit ox)
  let v := y + x + BitVec.ofNat w.bits c.toNat
  { regPost w d v σ nip with rflags := setFlag (adxBit ox) (v.toNat != y.toNat + x.toNat + c.toNat) σ.rflags }

theorem adxTail_run (ox : Bool) (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (y x : BitVec w.bits) :
    (adxTail ox w d nip ⟨w.bits, y⟩ ⟨w.bits, x⟩).run (resetStep σ) = .ok ((), adxStep ox w d y x σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [adxTail, run_bind, Outcome.bind, run_Next_IP_write, adxInstr_run ox w.bits (Wide.le w hw |> fun h => by omega)]
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ v : BitVec w.bits,
      (Write_GPR (idx d) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr d.fin (wr w (τ.gpr d.fin) v) }) :=
    fun τ h1 h2 v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) d w hw v
  rw [hW]
  simp only [Outcome.bind, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind, run_Next_IP,
    run_RIP_write]
  · rfl
  · rfl
  · rfl

theorem adx_flags (ox : Bool) (r : BitVec 64) (c : Bool) :
    flagsOf (setFlag (adxBit ox) c r) = adxKf ox (flagsOf r) c := by
  cases ox <;> simp only [adxBit, adxKf, Bool.false_eq_true, ite_false, ite_true] <;>
    simp only [flagsOf, setFlag_getLsbD _ _ _ _ (by decide : 0 < 64), setFlag_getLsbD _ _ _ _ (by decide : 11 < 64)] <;>
    simp

theorem adx_c (ox : Bool) (r : BitVec 64) : r.getLsbD (adxBit ox) = adxKc ox (flagsOf r) := by
  cases ox <;> rfl

theorem adx_rel (ox : Bool) (w : Width) (hw : Wide w) (d : Reg64) (x y : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (adxStep ox w d y x σ pc.toBitVec) ∧ Rel (adxK ox w d x y s pc) (adxStep ox w d y x σ pc.toBitVec) := by
  have hc : σ.rflags.getLsbD (adxBit ox) = adxKc ox s.status := by rw [adx_c, hrel.flags]
  refine ⟨hinv.congr rfl ?_, ?_⟩
  · simp only [adxStep]; rw [setFlag_getLsbD _ _ _ _ (by cases ox <;> decide)]; cases ox <;> simp [adxBit]
  have hr := (regPost_rel w hw d (y + x + BitVec.ofNat w.bits (σ.rflags.getLsbD (adxBit ox)).toNat) s σ pc pc' hinv hrel).2
  have hv : y + x + BitVec.ofNat w.bits (σ.rflags.getLsbD (adxBit ox)).toNat = x + y + adxKc ox s.status := by
    rw [hc, BitVec.add_comm y x]
  rw [hv] at hr
  refine { hr with gpr := fun r => ?_, flags := ?_, df := ?_ }
  · have := hr.gpr r; simp only [adxStep]; rw [hv]; exact this
  · simp only [adxStep, adx_flags, hrel.flags, adxK, hc]
    congr 1
    rw [BitVec.add_comm y x, Nat.add_comm y.toNat]
    simp only [BitVec.unsigned, ← Int.natCast_add, bne_natCast]
  · simp only [adxStep, adxK]; rw [setFlag_getLsbD _ _ _ _ (by cases ox <;> decide)]
    cases ox <;> exact hrel.df

/-- The spec's `adcx`/`adox` checks that pass in every setting: 64-bit mode, and `CPUID.ADX`. -/
theorem adx_checks (σ : St) (h : Inv σ) (hadx : σ.cpuidAdx = true) (c : Instruction_Context) :
    Data_Size_Of_Current_Mode.run σ = .ok (64, σ) ∧ («cond_CPUID(ADX)» c).run σ = .ok (false, σ) := by
  have hcs : (Is_64Bit_Code_Segment σ.cs).run σ = .ok (true, σ) := In64 σ h.longMode.2 h.cs64
  refine ⟨?_, ?_⟩
  · simp only [Data_Size_Of_Current_Mode, run_bind, CS, run_get, run_pure, Outcome.bind, hcs, ite_true]
  · simp [«cond_CPUID(ADX)», CPUID_ADX, hadx]

/-- The spec's `adcx`/`adox` (`66`/`F3 0F 38 F6 /r`), register form. -/
theorem ADX_RR_run (ox : Bool) (w : Width) (hw : w = .W32 ∨ w = .W64) (d s : Reg64) (σ : St) (h : Inv σ)
    (hadx : σ.cpuidAdx = true) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) (hW : e.fields.rexW = (w == .W64)) (hrep : ox = false → e.fields.rep = none) :
    (step ((adxForm ox (w == .W64) false).run (e.decode pc σ.ds))).run σ =
      (adxTail ox w d (pc + BitVec.ofNat 64 e.ipOffset) ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩
        ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  obtain ⟨hds, hx⟩ := adx_checks (resetStep σ) (Inv_resetStep σ h) hadx (e.decode pc σ.ds).context
  obtain ⟨hc0, hc1, -⟩ := cond_run e pc σ.ds
  have hr0 : ox = false → ∀ τ, (cond_REP_Not0 (e.decode pc σ.ds).context).run τ = .ok (false, τ) := fun hox τ => by
    have : (e.decode pc σ.ds).context.rep_prefix = 0 := by
      simp only [Enc.decode, Enc.context, Fields.repByte, hrep hox]
    simp only [cond_REP_Not0, this, bne_self_eq_false]; rfl
  rcases hw with rfl | rfl <;> cases ox <;>
    simp only [adxForm, FormName.run_ADCX_GPR32d_GPR32d, FormName.run_ADCX_GPR64q_GPR64q,
      FormName.run_ADOX_GPR32d_GPR32d, FormName.run_ADOX_GPR64q_GPR64q,
      Width.beq_eq, reduceCtorEq, decide_true, decide_false] <;>
    simp only [step, Form.ADCX_GPR32d_GPR32d, Form.ADCX_GPR64q_GPR64q, Form.ADOX_GPR32d_GPR32d,
      Form.ADOX_GPR64q_GPR64q, hdr, hsr, hip] <;>
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind] <;>
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl] <;>
    rw [Read_GPR_run (resetStep σ) hlma hcs] <;> simp only [Outcome.bind] <;>
    rw [Read_GPR_run (resetStep σ) hlma hcs] <;>
    simp (config := {decide := true}) only [Outcome.bind, show ((32 : Int)) = ((32 : Nat) : Int) from rfl,
      show ((64 : Int)) = ((64 : Nat) : Int) from rfl, slice_low, cond_LockPrefix_run, hlock, hc0, hc1, hW, hx, hds,
      Bool.false_eq_true, ite_false, adxTail, adxInstr, run_bind] <;>
    (try simp only [hr0 rfl, run_bind, hx, Outcome.bind, Bool.false_eq_true, ite_false]) <;>
    rfl

/-- `cond_run`'s `VEX.W` conditions for the context of `Enc.decodeA`. -/
theorem adx_condA (e : Enc) (pc : BitVec 64) (ds : Segment) :
    (∀ τ, (cond_VEX_W_0 (e.decodeA pc ds).context).run τ = .ok (!e.fields.rexW, τ)) ∧
    (∀ τ, (cond_VEX_W_1 (e.decodeA pc ds).context).run τ = .ok (e.fields.rexW, τ)) := by
  have h : (e.decodeA pc ds).context.rex_w = Isa.bv 1 e.fields.rexW.toNat := rfl
  refine ⟨fun τ => ?_, fun τ => ?_⟩ <;>
  · simp only [cond_VEX_W_0, cond_VEX_W_1]; rw [h]; cases e.fields.rexW <;> rfl

/-- The spec's `adcx`/`adox` from memory, up to the memory read. -/
theorem ADX_RM_step (ox : Bool) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg64) (σ : St) (h : Inv σ)
    (hadx : σ.cpuidAdx = true) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    (hW : e.fields.rexW = (w == .W64)) (hrep : ox = false → e.fields.rep = none) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((adxForm ox (w == .W64) true).run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (adxTail ox w d nip ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  obtain ⟨hds, hx⟩ := adx_checks (resetStep σ) (Inv_resetStep σ h) hadx (e.decodeA pc σ.ds).context
  obtain ⟨hc0, hc1⟩ := adx_condA e pc σ.ds
  have hr0 : ox = false → ∀ τ, (cond_REP_Not0 (e.decodeA pc σ.ds).context).run τ = .ok (false, τ) := fun hox τ => by
    have : (e.decodeA pc σ.ds).context.rep_prefix = 0 := by
      simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep hox]
    simp only [cond_REP_Not0, this, bne_self_eq_false]; rfl
  rcases hw with rfl | rfl <;> cases ox <;>
    simp only [adxForm, FormName.run_ADCX_GPR32d_MEMd, FormName.run_ADCX_GPR64q_MEMq,
      FormName.run_ADOX_GPR32d_MEMd, FormName.run_ADOX_GPR64q_MEMq,
      Width.beq_eq, reduceCtorEq, decide_true, decide_false] <;>
    simp only [step, Form.ADCX_GPR32d_MEMd, Form.ADCX_GPR64q_MEMq, Form.ADOX_GPR32d_MEMd,
      Form.ADOX_GPR64q_MEMq, hd_as, hd_mod, hd_rm, hd_ip, hd_reg] <;>
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind] <;>
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE] <;>
    simp only [Outcome.bind, hH] <;>
    rw [Read_GPR_run (resetStep σ) hlma hcs] <;>
    simp (config := {decide := true}) only [Outcome.bind, show ((32 : Int)) = ((32 : Nat) : Int) from rfl,
      show ((64 : Int)) = ((64 : Nat) : Int) from rfl, slice_low, cond_LockPrefix_run, hlock, hc0, hc1, hW, hx, hds,
      Bool.false_eq_true, ite_false, adxTail, adxInstr, run_bind, Outcome.bind_assoc] <;>
    (try simp only [hr0 rfl, run_bind, hx, Outcome.bind, Bool.false_eq_true, ite_false, Outcome.bind_assoc]) <;>
    rfl


theorem encode_adx_rr (ox : Bool) (w : Width) (d s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (adxOp ox (.low d w) (.reg (.low s w)))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = adxForm ox (w == .W64) false ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧
      e.fields.rexW = (w == .W64) ∧ (ox = false → e.fields.rep = none) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  cases ox <;> simp only [adxOp, instr_eqns, adxRows] at hr <;>
  cases w <;> simp (config := {decide := true}) only [ite_true, ite_false, List.not_mem_nil, List.mem_singleton,
    isMem] at hr
  all_goals
    subst hr
    simp only [hb32, hb64, adxForm] at hm
    simp [Row.encode, Row.withRep, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofReg, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, Fields.pre,
      List.foldlM] at hm
    subst hm
    simp (config := {decide := true}) [adxForm]
    try omega

/-- `adxRows` without a `67` is `adxRows`. -/
theorem adxRows_withAsz_false (ox : Bool) (w : Width) (d : Reg w) (src : RegOrMem w) :
    (adxRows ox w d src).map (·.withAsz false) = adxRows ox w d src := by
  cases ox <;> cases w <;> cases src <;> rfl

/-- The rows of `adcx`/`adox` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem adx_m_rows (ox : Bool) {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg w) (m : AddrExpr) (val : Val)
    (r : Row) (hr : r ∈ rows (.regular aw w (adxOp ox d (.mem m))) val) :
    r ∈ (adxRows ox w d (.mem m)).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [show rows (.regular .W32 w (adxOp ox d (.mem m))) val = rows32 (some m) (adxRows ox w d (.mem m)) by
      cases ox <;> rfl] at hr
    unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [show rows (.regular .W64 w (adxOp ox d (.mem m))) val = adxRows ox w d (.mem m) by cases ox <;> rfl,
      ← adxRows_withAsz_false] at hr
    exact hr

theorem encode_adx_rm (ox : Bool) {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg64) (m : AddrExpr) (choice : Nat)
    (val : Val) (e : Enc) (he : encode (.regular aw w (adxOp ox (.low d w) (.mem m))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = adxForm ox (w == .W64) true ∧ e.fields.rexW = (w == .W64) ∧
    (ox = false → e.fields.rep = none) ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := adx_m_rows ox haw w (.low d w) m val r hr
  generalize (aw == .W32) = a at hr ⊢
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  cases ox <;> simp only [adxRows] at hr <;>
  cases w <;> simp (config := {decide := true}) only [ite_true, ite_false, List.map_cons, List.map_nil,
    List.not_mem_nil, List.mem_singleton, isMem] at hr
  all_goals simp only [hb32, hb64] at hr
  · subst hr
    obtain ⟨hf, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low d .W32)) m
        [] (pre_len_le _ _)
        (Or.inl ⟨by simp [Row.withAsz, formRow, FormName.digits, form_encoding, adxForm, Place.ofRm], rfl⟩) e hm
    simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
    exact ⟨.inl rfl, hf, by simp [hfl]; rfl, fun _ => by simp [hfl], by simp [hfl], wide, md, rm, b, x, tail, hmf,
      by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  · subst hr
    obtain ⟨hf, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low d .W64)) m
        [] (pre_len_le _ _)
        (Or.inl ⟨by simp [Row.withAsz, formRow, FormName.digits, form_encoding, adxForm, Place.ofRm], rfl⟩) e hm
    simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
    exact ⟨.inr rfl, hf, by simp [hfl]; rfl, fun _ => by simp [hfl], by simp [hfl], wide, md, rm, b, x, tail, hmf,
      by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  · subst hr
    obtain ⟨hf, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_row_repA val wide _ _ _ _ a _ rfl (FormName.opcodeBytes_length _) _
        (Place.ofReg_inReg (Reg.low d .W32)) m [] (by cases a <;> exact Nat.le_of_ble_eq_true rfl)
        (Or.inl ⟨by simp [Row.withAsz, Row.withRep, row, formRow, FormName.digits, form_encoding, adxForm,
          Place.ofRm], rfl⟩) e hm
    simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
    exact ⟨.inl rfl, hf, by simp [hfl, Row.withRep, row, formRow], nofun, by simp [hfl], wide, md, rm, b, x, tail, hmf,
      by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  · subst hr
    obtain ⟨hf, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_row_repA val wide _ _ _ _ a _ rfl (FormName.opcodeBytes_length _) _
        (Place.ofReg_inReg (Reg.low d .W64)) m [] (by cases a <;> exact Nat.le_of_ble_eq_true rfl)
        (Or.inl ⟨by simp [Row.withAsz, Row.withRep, row, formRow, FormName.digits, form_encoding, adxForm,
          Place.ofRm], rfl⟩) e hm
    simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
    exact ⟨.inr rfl, hf, by simp [hfl, Row.withRep, row, formRow], nofun, by simp [hfl], wide, md, rm, b, x, tail, hmf,
      by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-- `CPUID.ADX` holds wherever `adcx`/`adox` may run. -/
theorem adx_feature (ox : Bool) {aw : Width} (w : Width) (d : Reg w) (src : RegOrMem w) :
    ∀ F : Features, (Instr.regular aw w (adxOp ox d src)).features ≤ F → ∀ σ, Inv σ F → σ.cpuidAdx = true :=
  fun _ hF _ h => h.adx (hF.2.2.1 (by cases ox <;> rfl))

/-- Kraken's `adcx r, r` and `adox r, r` match Intel's spec at 32 and 64 bits. -/
theorem adx_rr_matches (ox : Bool) (w : Width) (d s : Reg64) :
    MatchesSDM (.regular .W64 w (adxOp ox (.low d w) (.reg (.low s w)))) := by
  refine matches_of_stepWith _ _ (adx_feature ox w _ _) fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hadx => ⟨?_⟩
  obtain ⟨hw, hf, hlen, hrm, hR, hB, hW, hrep⟩ := encode_adx_rr ox w d s choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), adxStep ox w d (s₀.regs.get (.low d w))
      (s₀.regs.get (.low s w)) σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf, ← hu, Reg64s.get_low, ← hrel.gpr]
    rw [ADX_RR_run ox w hw d s σ hinv hadx _ e hrm hR hB hW hrep, adxTail_run ox w hw' d σ hinv]
  have hr := adx_rel ox w hw' d (s₀.regs.get (.low s w)) (s₀.regs.get (.low d w)) s₀ σ p.upper _ hinv hrel
  exact ⟨false, fun _ => _, fun _ => _, by rw [hrun]; exact Outcome.picks_ok false fun _ => ((), _),
    fun _ => ⟨hr.1, rfl, hr.2⟩, interp_adx_rr ox w d s s₀ p⟩

theorem interp_adx_rm [Labels] (ox : Bool) (aw : Width) (w : Width) (d : Reg64) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (adxOp ox (.low d w) (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      Pick.all false fun _ => post (adxK ox w d (BitVec.ofInt w.bits i) (st.regs.get (.low d w)) st p.upper) := by
  cases ox <;>
  · simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load_eq, Kraken.Effects.All, adxOp]
    simp only [interp_addrA hd, zeroExtend_memAddr]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
    | none => simp [Kraken.Effects.All]
    | some i =>
      simp only [Option.some.injEq, exists_eq_left']
      rfl

/-- Kraken's `adcx r, m` and `adox r, m` match Intel's spec at 32 and 64 bits, for every memory
operand in scope, at either address size. -/
theorem adx_rm_matches (ox : Bool) {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (adxOp ox (.low d w) (.mem m))) := by
  refine matches_of_memWithA _ _ (adx_feature ox w _ _) fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hadx =>
    MemStepG.ofPicks ?_
  obtain ⟨hw, hform, hW, hrep, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_adx_rm ox haw w d m choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ :=
    ADX_RM_step ox w hw d σ hinv hadx p.lower.toBitVec e md rm hrm hR hW hrep haw hasz _ _ hEA
  have hx : (σ.gpr d.fin).setWidth w.bits = s₀.regs.get (.low d w) := by rw [Reg64s.get_low, hrel.gpr]
  refine ⟨resetStep σ, w, seg, memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp, .Memory_Read,
    adxTail ox w d p.upper.toBitVec ⟨w.bits, s₀.regs.get (.low d w)⟩, false,
    fun v _ => adxStep ox w d (s₀.regs.get (.low d w)) (BitVec.ofInt w.bits v) σ p.upper.toBitVec,
    fun v _ => adxK ox w d (BitVec.ofInt w.bits v) (s₀.regs.get (.low d w)) s₀ p.upper,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform, ← hx]; exact hstep, interp_adx_rm ox aw w d m s₀ p dp hd,
    fun v _ => ⟨?_, fun _ => ?_⟩⟩
  · rw [adxTail_run ox w hw' d σ hinv]
    exact Outcome.picks_ok false fun _ => ((), _)
  · have hr := adx_rel ox w hw' d (BitVec.ofInt w.bits v) (s₀.regs.get (.low d w)) s₀ σ p.upper _ hinv hrel
    exact ⟨hr.1, rfl, hr.2⟩

theorem adx_placeable (ox : Bool) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg w) (src : RegOrMem w) :
    Placeable (.regular .W64 w (adxOp ox d src)) :=
  placeable_of_one_row _
    (if ox then (row w (adxForm true (w == .W64) (isMem src)) [.ofReg d, .ofRm src]).withRep .f3
     else formRow (adxForm false (w == .W64) (isMem src)) true (w == .W64) [.ofReg d, .ofRm src])
    fun _ => by rcases hw with rfl | rfl <;> cases ox <;> rfl

/-- Every `adcx`/`adox` at 32 or 64 bits, from a register or an in-scope memory operand, has
`MatchesSDM` and `Placeable`. -/
theorem adx_proved (ox : Bool) (w : Width) (d : Reg w) (src : RegOrMem w) (h : (w == .W32 || w == .W64) = true) :
    MatchesSDM (.regular .W64 w (adxOp ox d src)) ∧ Placeable (.regular .W64 w (adxOp ox d src)) := by
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | exact absurd h (by decide)
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  refine ⟨?_, adx_placeable ox w hw d src⟩
  cases d with
  | low d _ =>
    rcases src with s | m
    · cases s with
      | low s _ => exact adx_rr_matches ox w d s
      | _ => exact absurd hw' id
    · exact adx_rm_matches ox (.inr rfl) w d m
  | _ => exact absurd hw' id

/-- Every `adcx`/`adox` at a 32-bit address size has `MatchesSDM` and `Placeable`: from a memory
operand in scope there (`memInScope32`), at 32 or 64 bits, it has the row at 64 bits with a `67`,
and otherwise none. -/
theorem adx32_proved (ox : Bool) (w : Width) (d : Reg w) (src : RegOrMem w) :
    MatchesSDM (.regular .W32 w (adxOp ox d src)) ∧ Placeable (.regular .W32 w (adxOp ox d src)) := by
  have hrows : ∀ val, rows (.regular .W32 w (adxOp ox d src)) val = rows32 src.mem? (adxRows ox w d src) :=
    fun _ => by cases ox <;> rfl
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases src with s | m
    · cases h
    · by_cases hw : w = .W32 ∨ w = .W64
      · have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
        cases d with
        | low d _ =>
          refine ⟨adx_rm_matches ox (.inl rfl) w d m, ?_⟩
          rcases hw with rfl | rfl <;> cases ox <;>
            exact placeable_of_one_row _ _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
        | _ => exact absurd hw' id
      · exact matches_of_no_rows _ fun val => by
          rw [hrows]; unfold rows32; rw [h]
          cases w <;> first | exact absurd (.inl rfl) hw | exact absurd (.inr rfl) hw | cases ox <;> rfl

end KrakenSDM.Spec
