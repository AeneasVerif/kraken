module

public import KrakenSDM.Proofs.Adx
public import KrakenSDM.Proofs.Vmov
public import KrakenSDM.Proofs.Placeable
import all Kraken.Mem

open Kraken.X64

/-!
# `mulx`

Soundness and completeness of Kraken's `mulx hi, lo, src` (`VEX.LZ.F2.0F38.W0/W1 F6 /r`, BMI2) at 32
and 64 bits, from every register and every memory operand in scope, `hi = lo` included. Both multiply
`src` by the low `w` bits of `rdx` without touching the flags, write the low half of the product to
`lo` (`VEX.vvvv`) and then the high half to `hi` (`ModRM.reg`), so that when `hi = lo` the high half
is what remains, on both sides. The spec's forms raise #UD without `CPUID.BMI2`, which `Inv` provides
when the instruction's features (`bmi2`) are assumed. They check none of the AVX state (`CR4.OSXSAVE`,
`XCR0`), so `mulx` needs no `avx512`. The proofs use the VEX glue (`matches_of_stepVex`,
`matches_of_faultVex`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The low half of `mulx`'s product of `x` and `y`. -/
def mulxLo (w : Width) (x y : BitVec w.bits) : BitVec w.bits := BitVec.ofInt w.bits ((x.toNat : Int) * y.toNat)

/-- The high half of `mulx`'s product of `x` and `y`. -/
def mulxHi (w : Width) (x y : BitVec w.bits) : BitVec w.bits :=
  BitVec.ofInt w.bits (((x.toNat : Int) * y.toNat) >>> w.bits)

theorem Instr_MULX_run (w : Width) (x : BitVec w.bits) (σ : St) :
    (Instr_MULX (w.bits : Int) ⟨w.bits, x⟩).run σ =
      .ok ((⟨w.bits, mulxHi w x ((σ.gpr 2).setWidth w.bits)⟩, ⟨w.bits, mulxLo w x ((σ.gpr 2).setWidth w.bits)⟩), σ) := by
  simp [Instr_MULX, RDX, gprRead, Isa.Unsigned, mulxHi, mulxLo]

/-- Kraken's state after `mulx hi, lo, src` with source value `x`. -/
def mulxK (w : Width) (hi lo : Reg64) (x : BitVec w.bits) (s : MachineData) (pc : Int64) : MachineState :=
  ⟨(s.setReg (.low lo w) (mulxLo w x (s.regs.get (.low .rdx w)))).setReg (.low hi w)
    (mulxHi w x (s.regs.get (.low .rdx w))), pc⟩

theorem interp_mulx_rr [Labels] (w : Width) (hi lo s : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.mulx (.low hi w) (.low lo w) (.reg (.low s w)))) st p).All post ↔
      post (mulxK w hi lo (st.regs.get (.low s w)) st p.upper) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All]
  rfl

theorem interp_mulx_rm [Labels] (a w : Width) (hi lo : Reg64) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular a w (.mulx (.low hi w) (.low lo w) (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      post (mulxK w hi lo (BitVec.ofInt w.bits i) st p.upper) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load_eq, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left']
    rfl

/-- What `mulx` does once its source is read: the spec's form from `Next_IP` on, and the step's end. -/
def mulxTail (w : Width) (hi lo : Reg64) (nip : BitVec 64) (a : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let (r1, r2) := (← Instr_MULX (w.bits : Int) a)
  Write_GPR (idx lo) r2
  Write_GPR (idx hi) r1
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The state after Intel's `mulx` of `x` by `y` (the low bits of `rdx`), ending at `nip`. -/
def mulxStep (w : Width) (hi lo : Reg64) (x y : BitVec w.bits) (σ : St) (nip : BitVec 64) : St :=
  regPost w hi (mulxHi w x y) (regPost w lo (mulxLo w x y) σ nip) nip

theorem mulxTail_run (w : Width) (hw : Wide w) (hi lo : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (x : BitVec w.bits) :
    (mulxTail w hi lo nip ⟨w.bits, x⟩).run (resetStep σ) =
      .ok ((), mulxStep w hi lo x ((σ.gpr 2).setWidth w.bits) σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ (r : Reg64) (v : BitVec w.bits),
      (Write_GPR (idx r) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr r.fin (wr w (τ.gpr r.fin) v) }) :=
    fun τ h1 h2 r v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) r w hw v
  simp only [mulxTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_MULX_run]
  rw [hW]
  · simp only [Outcome.bind]
    rw [hW]
    · simp only [Outcome.bind, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind, run_Next_IP,
        run_RIP_write]
      rfl
    all_goals rfl
  all_goals rfl

theorem mulx_rel (w : Width) (hw : Wide w) (hi lo : Reg64) (x : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (mulxStep w hi lo x (s.regs.get (.low .rdx w)) σ pc.toBitVec) ∧
      Rel (mulxK w hi lo x s pc) (mulxStep w hi lo x (s.regs.get (.low .rdx w)) σ pc.toBitVec) := by
  have h1 := regPost_rel w hw lo (mulxLo w x (s.regs.get (.low .rdx w))) s σ pc pc' hinv hrel
  exact regPost_rel w hw hi _ _ _ pc pc h1.1 h1.2

/-- The register index `VEX.vvvv` gives (with `EVEX.V'` clear), for Kraken register `r`. -/
theorem idx_vvvv (r : Reg64) : Isa.bv 1 0 ++ Isa.bv 4 r.num = idx r := by
  cases r <;> rfl

/-- `ModeRealOrVirtual` is off in 64-bit mode. -/
theorem cond_ModeRealOrVirtual_run (σ : St) (h : Inv σ) (c : Instruction_Context) :
    (cond_ModeRealOrVirtual c).run σ = .ok (false, σ) := by
  have epe : CR0_Type.PE ⟨64, σ.cr0⟩ = Isa.bv 1 1 := by
    simp only [CR0_Type.PE, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, bit_eq_one]; exact h.paging.2.1
  have elma : IA32_EFER_Type.LMA ⟨64, σ.efer⟩ = Isa.bv 1 1 := by
    simp only [IA32_EFER_Type.LMA, show ((10 : Int)) = ((10 : Nat) : Int) from rfl, bit_eq_one]; exact h.longMode.2
  have z1 : Isa.Is_Zero (Isa.bv 1 1) = false := by decide
  have a1 : Isa.Is_All_Ones (Isa.bv 1 1) = true := by decide
  simp only [cond_ModeRealOrVirtual, run_bind, CR0, IA32_EFER, run_get, run_pure, Outcome.bind, epe, elma, z1, a1,
    Bool.false_eq_true, ite_false, ite_true]

/-- The checks of the `mulx` forms, for a decode with `VEX.L` clear, `VEX.W` set at 64 bits and clear at
32, and no `lock`, on a processor with BMI2. -/
theorem mulx_conds (w : Width) (σ : St) (h : Inv σ) (hb : σ.cpuidBmi2 = true) (c : Instruction_Context)
    (hLL : c.vex_LL = Isa.bv 2 0) (hW : c.rex_w = Isa.bv 1 (w == .W64).toNat) :
    (cond_ModeRealOrVirtual c).run σ = .ok (false, σ) ∧ («cond_CPUID(BMI2)» c).run σ = .ok (false, σ) ∧
      (cond_VEX_L_1 c).run σ = .ok (false, σ) ∧ (cond_VEX_W_0 c).run σ = .ok (w != .W64, σ) ∧
      (cond_VEX_W_1 c).run σ = .ok (w == .W64, σ) := by
  refine ⟨cond_ModeRealOrVirtual_run σ h c, by simp [«cond_CPUID(BMI2)», CPUID_BMI2, hb], ?_, ?_, ?_⟩
  · simp only [cond_VEX_L_1]; rw [hLL]; rfl
  · simp only [cond_VEX_W_0]; rw [hW]; cases w <;> rfl
  · simp only [cond_VEX_W_1]; rw [hW]; cases w <;> rfl

/-- The spec's `mulx` from a register, for a decode whose fields name `hi`, `lo` and `s`. -/
theorem MULX_RR_run (w : Width) (hw : w = .W32 ∨ w = .W64) (hi lo s : Reg64) (σ : St) (h : Inv σ)
    (hb : σ.cpuidBmi2 = true) (dc : Decode)
    (hsrc : (dc.context.rex_b4 ++ dc.context.rex_b3) ++ dc.rm = idx s)
    (hdst : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = idx hi)
    (hv : dc.context.evex_v4 ++ dc.context.vvvv = idx lo)
    (hpp : dc.context.vex_pp = Isa.bv 2 3) (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 (w == .W64).toNat)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step ((mulxForm (w == .W64) false).run dc)).run σ =
      (mulxTail w hi lo nip ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hm, hbm, hl1, hw0, hw1⟩ := mulx_conds w (resetStep σ) (Inv_resetStep σ h) hb dc.context hLL hW
  have hck : (Logic.not (Logic.and (IsaEq.eq dc.context.vex_pp (Isa.bv 2 0x3))
      (IsaEq.eq dc.context.vex_LL (Isa.bv 2 0x0)))) = false := by rw [hpp, hLL]; decide
  rcases hw with rfl | rfl
  · rw [show mulxForm (Width.W32 == .W64) false = .MULX_GPR32d_GPR32d_GPR32d_1 from rfl,
      FormName.run_MULX_GPR32d_GPR32d_GPR32d_1]
    simp only [step, Form.MULX_GPR32d_GPR32d_GPR32d_1, hsrc, hdst, hv, hip, hck, run_bind, run_Branch_Taken_write,
      run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl,
      Read_GPR_run (resetStep σ) hlma hcs]
    simp (config := {decide := true}) only [Outcome.bind, show ((32 : Int)) = ((32 : Nat) : Int) from rfl, slice_low, cond_LockPrefix_run, hlock,
      hm, hbm, hl1, hw1, Bool.false_eq_true, ite_false, mulxTail, run_bind]
    (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
    simp only [Outcome.bind_assoc]
    rfl
  · rw [show mulxForm (Width.W64 == .W64) false = .MULX_GPR64q_GPR64q_GPR64q from rfl,
      FormName.run_MULX_GPR64q_GPR64q_GPR64q]
    simp only [step, Form.MULX_GPR64q_GPR64q_GPR64q, hsrc, hdst, hv, hip, hck, run_bind, run_Branch_Taken_write,
      run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl,
      Read_GPR_run (resetStep σ) hlma hcs]
    simp (config := {decide := true}) only [Outcome.bind, show ((64 : Int)) = ((64 : Nat) : Int) from rfl, slice_low, cond_LockPrefix_run, hlock,
      hm, hbm, hl1, hw0, Bool.false_eq_true, ite_false, mulxTail, run_bind]
    (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
    simp only [Outcome.bind_assoc]
    rfl

theorem mulxForm_vexOk (q m : Bool) : (mulxForm q m).encoding.vexOk = true := by
  cases q <;> cases m <;> rfl

theorem mulxForm_vex (q m : Bool) : vexFieldsOf (mulxForm q m) = fun v => { mmmmm := 2, L := 0, pp := 3, vvvv := v } := by
  funext v; cases q <;> cases m <;> rfl

/-- What `encode` gives for `mulx hi, lo, s`: `VEX.LZ.F2.0F38.W0/W1 F6 /r`, laid out as
`decodeForm_run_vex` needs. -/
theorem encode_mulx_rr (w : Width) (hi lo s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.mulx (.low hi w) (.low lo w) (.reg (.low s w)))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = mulxForm (w == .W64) false ∧ e.bytes.length = e.ipOffset ∧ VexLayout e ∧
      e.vexF = { mmmmm := 2, L := 0, pp := 3, vvvv := lo.num } ∧ e.fields.modrm = some (3, hi.num % 8, s.num % 8) ∧
      e.fields.rexR = hi.num / 8 ∧ e.fields.rexB = s.num / 8 ∧ e.fields.rexW = (w == .W64) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_mulx] at hr
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | simp (config := {decide := true}) [mulxRows] at hr
  refine ⟨hw, ?_⟩
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  rcases hw with rfl | rfl <;>
    simp (config := {decide := true}) only [mulxRows, ite_true, List.mem_singleton, Place.ofReg, Place.ofRm, regNum,
      isMem, hb32, hb64] at hr <;>
    subst hr <;>
    have hl := vexRow_layout _ _ _ _ _ e hm (mulxForm_vexOk _ _) (Reg64.num_lt lo)
      (by simp [Place.ok, Reg64.num_lt]) rfl (by cases hi <;> cases s <;> trivial) (fun _ => rfl) <;>
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM, mulxForm] at hm <;>
    subst hm <;>
    refine ⟨rfl, ?_, hl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp [Fields.vexBytes]

/-- `CPUID.BMI2` holds wherever `mulx` may run. -/
theorem mulx_feature {a : Width} (w : Width) (hi lo : Reg w) (src : RegOrMem w) :
    ∀ F : Features, (Instr.regular a w (.mulx hi lo src)).features ≤ F → ∀ σ, Inv σ F → σ.cpuidBmi2 = true :=
  fun _ hF _ h => h.bmi2 (hF.2.2.2.1 rfl)

/-- Kraken's `mulx hi, lo, s` matches Intel's spec at 32 and 64 bits, `hi = lo` included. -/
theorem mulx_rr_matches (w : Width) (hi lo s : Reg64) :
    MatchesSDM (.regular .W64 w (.mulx (.low hi w) (.low lo w) (.reg (.low s w)))) := by
  refine matches_of_stepVex _ _ (mulx_feature w _ _ _)
    (fun p choice e he => (encode_mulx_rr w hi lo s choice _ e he).2.2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hb => ⟨?_⟩
  obtain ⟨hw, hf, hlen, -, hvf, hrm, hR, hB, hW⟩ := encode_mulx_rr w hi lo s choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hrun : Sdm.runAtV e p.lower.toBitVec σ =
      .ok ((), mulxStep w hi lo (s₀.regs.get (.low s w)) (s₀.regs.get (.low .rdx w)) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf]
    rw [MULX_RR_run w hw hi lo s σ hinv hb _
      (by simp only [Enc.decodeV, Enc.decode, ctxV, hrm, hB, Option.getD_some]; rfl)
      (by simp only [Enc.decodeV, Enc.decode, ctxV, hrm, hR, Option.getD_some]; rfl)
      (by simp only [Enc.decodeV, ctxV, ctx0, hvf]; exact idx_vvvv lo)
      (by simp only [Enc.decodeV, ctxV, hvf]) (by simp only [Enc.decodeV, ctxV, hvf]) rfl
      (by simp only [Enc.decodeV, ctxV, hW]) p.upper.toBitVec (by rw [← hu]; rfl),
      mulxTail_run w hw' hi lo σ hinv]
    simp only [Reg64s.get_low, ← hrel.gpr]
    rfl
  have hr := mulx_rel w hw' hi lo (s₀.regs.get (.low s w)) s₀ σ p.upper _ hinv hrel
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_mulx_rr w hi lo s s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), mulxStep w hi lo (s₀.regs.get (.low s w)) (s₀.regs.get (.low .rdx w)) σ
    p.upper.toBitVec)

/-- `encode_vex_mem_row` with register number `vvvv` in `VEX.vvvv`, with a `67` if `a`. -/
theorem encode_vex_mem_row_vvvvA (val : Val) (wide : Bool) (f : FormName) (n : Nat) (hn : n < 16) (vvvv : Nat)
    (hvv : vvvv < 16) (m : AddrExpr) (hdig : f.digits = []) (hok : f.encoding.vexOk = true)
    (hmod : f.encoding.modrm = some none) (hmem : f.encoding.memory = true) (a : Bool) (e : Enc)
    (he : ((vexRow f vvvv [.reg n false false, .rmMem m]).withAsz a).encode val wide = some e) :
    e.form = f ∧ VexLayoutA e ∧ e.fields.asz = a ∧ e.vexF = vexFieldsOf f vvvv ∧
    ∃ md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, n % 8, rm) ∧ e.fields.rexR = n / 8 ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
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
    split <;> split <;> simp <;> omega

/-- A `mulx` encoding has `VEX.W` set exactly at 64 bits (`q`). -/
theorem mulx_rexW (e : Enc) (q m : Bool) (hf : e.form = mulxForm q m) (hl : VexLayoutA e) : e.fields.rexW = q := by
  obtain ⟨_, hfits, -⟩ := hl
  obtain ⟨vf, hvf, -, hWv, -⟩ := hfits.vform
  rw [hf] at hvf
  cases q <;> cases m <;> simp [mulxForm, form_encoding] at hvf <;> exact hWv _ (by rw [← hvf])

/-- The rows of `mulx` at a 32-bit address size: those at 64 bits with a `67` (`rows32`). -/
theorem mulx_rows32 (w : Width) (hi lo : Reg w) (src : RegOrMem w) (val : Val) :
    rows (.regular .W32 w (.mulx hi lo src)) val = rows32 src.mem? (mulxRows w hi lo src) := rfl

/-- The rows of `mulx` from memory at address size `a`: those at 64 bits, with a `67` at 32 bits. -/
theorem mulx_m_rowsA {a : Width} (haw : AddrW a) (w : Width) (hi lo : Reg w) (m : AddrExpr) (val : Val) (q : Row)
    (hq : q ∈ rows (.regular a w (.mulx hi lo (.mem m))) val) :
    q ∈ (mulxRows w hi lo (.mem m)).map (·.withAsz (a == .W32)) := by
  rcases haw with rfl | rfl
  · rw [mulx_rows32] at hq; unfold rows32 at hq
    split at hq
    · exact hq
    · cases hq
  · rw [rows_mulx] at hq
    have h : (mulxRows w hi lo (.mem m)).map (·.withAsz false) = mulxRows w hi lo (.mem m) := by
      unfold mulxRows; split <;> rfl
    show q ∈ (mulxRows w hi lo (.mem m)).map (·.withAsz false)
    rw [h]; exact hq

theorem encode_mulx_rmA {a : Width} (haw : AddrW a) (w : Width) (hi lo : Reg64) (m : AddrExpr) (choice : Nat)
    (val : Val) (e : Enc)
    (he : encode (.regular a w (.mulx (.low hi w) (.low lo w) (.mem m))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = mulxForm (w == .W64) true ∧ VexLayoutA e ∧ e.fields.asz = (a == .W32) ∧
      e.vexF = { mmmmm := 2, L := 0, pp := 3, vvvv := lo.num } ∧ e.fields.rexW = (w == .W64) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, hi.num % 8, rm) ∧ e.fields.rexR = hi.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := mulx_m_rowsA haw w _ _ m val r hr
  generalize (a == .W32) = a' at hr ⊢
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | simp (config := {decide := true}) [mulxRows] at hr
  refine ⟨hw, ?_⟩
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  rcases hw with rfl | rfl <;>
    simp (config := {decide := true}) only [mulxRows, ite_true, List.map_cons, List.map_nil, List.mem_singleton,
      Place.ofReg, Place.ofRm, regNum, isMem, hb32, hb64] at hr <;>
    subst hr <;>
    obtain ⟨hf, hl, ha, hv, rest⟩ := encode_vex_mem_row_vvvvA val wide _ hi.num (Reg64.num_lt hi) lo.num
      (Reg64.num_lt lo) m (mulxForm_digits _ _) (mulxForm_vexOk _ _) (by rfl) (by rfl) a' e hm <;>
    exact ⟨hf, hl, ha, by rw [hv, mulxForm_vex], mulx_rexW e _ _ hf hl, wide, rest⟩

/-- The spec's `mulx` from memory, up to the memory read, for a decode whose fields name `hi` and `lo`
and whose effective address is `addr`. -/
theorem MULX_RM_step (w : Width) (hw : w = .W32 ∨ w = .W64) (hi lo : Reg64) (σ : St) (h : Inv σ)
    (hb : σ.cpuidBmi2 = true) (dc : Decode) (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm)
    {a : Width} (has : dc.address_size = a.bits)
    (hdst : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = idx hi)
    (hv : dc.context.evex_v4 ++ dc.context.vvvv = idx lo)
    (hpp : dc.context.vex_pp = Isa.bv 2 3) (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 (w == .W64).toNat)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((mulxForm (w == .W64) true).run dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (mulxTail w hi lo nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hm, hbm, hl1, hw0, hw1⟩ := mulx_conds w (resetStep σ) (Inv_resetStep σ h) hb dc.context hLL hW
  have hck : (Logic.not (Logic.and (IsaEq.eq dc.context.vex_pp (Isa.bv 2 0x3))
      (IsaEq.eq dc.context.vex_LL (Isa.bv 2 0x0)))) = false := by rw [hpp, hLL]; decide
  rcases hw with rfl | rfl
  · rw [show mulxForm (Width.W32 == .W64) true = .MULX_GPR32d_GPR32d_MEMd_1 from rfl,
      FormName.run_MULX_GPR32d_GPR32d_MEMd_1]
    simp only [step, Form.MULX_GPR32d_GPR32d_MEMd_1, hmod, hrm, has, hip, hdst, hv, hck, run_bind,
      run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH]
    simp (config := {decide := true}) only [Outcome.bind, show ((32 : Int)) = ((32 : Nat) : Int) from rfl,
      cond_LockPrefix_run, hlock, hm, hbm, hl1, hw1, Bool.false_eq_true, ite_false, mulxTail, run_bind]
    (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
    simp only [Outcome.bind_assoc]
  · rw [show mulxForm (Width.W64 == .W64) true = .MULX_GPR64q_GPR64q_MEMq from rfl,
      FormName.run_MULX_GPR64q_GPR64q_MEMq]
    simp only [step, Form.MULX_GPR64q_GPR64q_MEMq, hmod, hrm, has, hip, hdst, hv, hck, run_bind,
      run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH]
    simp (config := {decide := true}) only [Outcome.bind, show ((64 : Int)) = ((64 : Nat) : Int) from rfl,
      cond_LockPrefix_run, hlock, hm, hbm, hl1, hw0, Bool.false_eq_true, ite_false, mulxTail, run_bind]
    (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
    simp only [Outcome.bind_assoc]

/-- Kraken's `mulx hi, lo, m` matches Intel's spec at 32 and 64 bits, for every memory operand in scope,
`hi = lo` included. -/
theorem mulx_rm_matchesA {a : Width} (haw : AddrW a) (w : Width) (hi lo : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular a w (.mulx (.low hi w) (.low lo w) (.mem m))) := by
  refine matches_of_faultVexA _ _ (mulx_feature w _ _ _)
    (fun p choice e he => (encode_mulx_rmA haw w hi lo m choice _ e he).2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hb => ⟨?_⟩
  obtain ⟨hw, hf, -, hasz, hvf, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_mulx_rmA haw w hi lo m choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MULX_RM_step w hw hi lo σ hinv hb (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, hrm, hR, Option.getD_some]; rfl)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvf]; exact idx_vvvv lo)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvf]) (by simp only [Enc.decodeVA, ctxVA, ctxV, hvf]) rfl
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hW]) _ _ _ rfl hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
        (mulxTail w hi lo p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtVA, hf]; exact hstep
  have hK := interp_mulx_rm a w hi lo m s₀ p dp hdp
  rw [hA] at hK
  have hfault : ∀ P, ¬ (∃ i, Mem.loadInt s₀.dmem A w.bytes = some i) →
      ¬ (Sdm.runAtVA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    cases hl : Mem.loadInt s₀.dmem A w.bytes with
    | some i => exact absurd ⟨i, hl⟩ hQ
    | none =>
      exact Logical_Mem_Read_fault_w w ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        .Memory_Read hl _
  have hrdx : (σ.gpr 2).setWidth w.bits = s₀.regs.get (.low .rdx w) := by
    rw [Reg64s.get_low, ← hrel.gpr]; rfl
  cases hl : Mem.loadInt s₀.dmem A w.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    have hr := mulx_rel w hw' hi lo (BitVec.ofInt w.bits i) s₀ σ p.upper _ hinv hrel
    refine ⟨True, false, fun _ => mulxStep w hi lo (BitVec.ofInt w.bits i) (s₀.regs.get (.low .rdx w)) σ
      p.upper.toBitVec, fun _ => mulxK w hi lo (BitVec.ofInt w.bits i) s₀ p.upper, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · have hdet := (Logical_Mem_Read_det_w w ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg
        hseg A .Memory_Read rfl i hl).bind_det
        (f := fun r => (mulxTail w hi lo p.upper.toBitVec r.1).run r.2)
        (b := ((), mulxStep w hi lo (BitVec.ofInt w.bits i) (s₀.regs.get (.low .rdx w)) σ p.upper.toBitVec))
        (by rw [mulxTail_run w hw' hi lo σ hinv, hrdx]; rfl)
      rw [hrun]
      exact hdet.all P

theorem mulx_placeable (w : Width) (hw : w = .W32 ∨ w = .W64) (hi lo : Reg w) (src : RegOrMem w) :
    Placeable (.regular .W64 w (.mulx hi lo src)) :=
  placeable_of_one_row _ (vexRow (mulxForm (w == .W64) (isMem src)) (regNum lo).1 [.ofReg hi, .ofRm src])
    fun _ => by rcases hw with rfl | rfl <;> rfl

/-- Every `mulx` at 32 or 64 bits, from a register or an in-scope memory operand, has `MatchesSDM` and
`Placeable`. -/
theorem mulx_proved (w : Width) (hi lo : Reg w) (src : RegOrMem w) (h : (w == .W32 || w == .W64) = true) :
    MatchesSDM (.regular .W64 w (.mulx hi lo src)) ∧ Placeable (.regular .W64 w (.mulx hi lo src)) := by
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | exact absurd h (by decide)
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  refine ⟨?_, mulx_placeable w hw hi lo src⟩
  cases hi with
  | low hi _ =>
    cases lo with
    | low lo _ =>
      rcases src with s | m
      · cases s with
        | low s _ => exact mulx_rr_matches w hi lo s
        | _ => exact absurd hw' id
      · exact mulx_rm_matchesA (.inr rfl) w hi lo m
    | _ => exact absurd hw' id
  | _ => exact absurd hw' id

/-- Every `mulx` at a 32-bit address size has `MatchesSDM` and `Placeable`: from a memory operand in
scope there (`memInScope32`), at 32 or 64 bits, it has the row at 64 bits with a `67` before the VEX
prefix, and otherwise none. -/
theorem mulx32_proved (w : Width) (hi lo : Reg w) (src : RegOrMem w) :
    MatchesSDM (.regular .W32 w (.mulx hi lo src)) ∧ Placeable (.regular .W32 w (.mulx hi lo src)) := by
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [mulx_rows32]; unfold rows32; rw [h]; rfl
  · rcases src with s | m
    · cases h
    · by_cases hw : w = .W32 ∨ w = .W64
      · have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
        cases hi with
        | low hi _ =>
          cases lo with
          | low lo _ =>
            refine ⟨mulx_rm_matchesA (.inl rfl) w hi lo m, ?_⟩
            rcases hw with rfl | rfl <;>
              exact placeable_of_one_row _ _ fun val => by rw [mulx_rows32]; unfold rows32; rw [h]; rfl
          | _ => exact absurd hw' id
        | _ => exact absurd hw' id
      · exact matches_of_no_rows _ fun val => by
          rw [mulx_rows32]; unfold rows32; rw [h]
          cases w <;> first | exact absurd (.inl rfl) hw | exact absurd (.inr rfl) hw | rfl

end KrakenSDM.Spec
