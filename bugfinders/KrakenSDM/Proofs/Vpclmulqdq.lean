module

public import KrakenSDM.Proofs.Clmul
public import KrakenSDM.Proofs.Vshufps

open Kraken.X64

/-!
# AVX `vpclmulqdq`

Kraken's `vpclmulqdq dst, src1, src2, imm8` against the spec's VEX forms
(`VEX.128/256.66.0F3A.WIG 44 /r ib`) for `xmm0`–`xmm15` and `ymm0`–`ymm15`, and its EVEX forms
(`EVEX.128/256/512.66.0F3A.WIG 44 /r ib`) in the shapes VEX does not reach (zmm, or a register from
16 to 31; `avx3Rows`): `src1` in `VEX.vvvv` or `EVEX.vvvv`, `src2` a register or any memory operand
in scope, at both address sizes. Every form runs the spec's `PCLMULQDQ` loop, which is Kraken's
`clmulQwords` (`Instr_PCLMULQDQ_aw`, `Proofs/Clmul.lean`). The EVEX forms have no masking (they
require `EVEX.aaa = 0` and `EVEX.b = 0`, which the encoder emits). Every form reads the whole memory
operand with `Logical_Mem_Read`, with no alignment check, as Kraken does; both sides clear the
destination above the vector length.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Whether `vpclmulqdq` has a VEX form at vector length `aw` (`Avx3Forms.vpclmulqdq`). -/
def clmulVex : AvxWidth → Bool
  | .W512 => false
  | _ => true

/-! ## EVEX forms -/

/-- The opcode check of the EVEX forms: `66`, no broadcast and no masking. -/
def clmulChkE (c : Instruction_Context) : Bool :=
  Logic.not (Logic.and (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0)))
    (IsaEq.eq c.evex_aaa (Isa.bv 3 0x0)))

/-- The register-to-register EVEX `vpclmulqdq` forms. -/
def clmulRR (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let s1 := (← rdW aw src1)
  let s2 := (← rdW aw src2)
  let imm8 := (← Mem_Fetch d.ip (8 : Int))
  if clmulChkE d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write (d.ip + (1 : Int))
  let result := (← Instr_PCLMULQDQ 64 (aw.bits : Int) s1 s2 imm8)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VPCLMULQDQ_XMM_XMM (d : Decode) : Form.VPCLMULQDQ_XMMu128_XMMu64_XMMu64_IMM8_AVX512 d =
    clmulRR .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VPCLMULQDQ_YMM_YMM (d : Decode) : Form.VPCLMULQDQ_YMMu128_YMMu64_YMMu64_IMM8_AVX512 d =
    clmulRR .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VPCLMULQDQ_ZMM_ZMM (d : Decode) : Form.VPCLMULQDQ_ZMMu128_ZMMu64_ZMMu64_IMM8_AVX512 d =
    clmulRR .W512 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl

theorem clmul_checkE (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) (hb : c.evex_b = Isa.bv 1 0)
    (haaa : c.evex_aaa = Isa.bv 3 0) : clmulChkE c = false := by
  simp only [clmulChkE]; rw [hpp, hb, haaa]; decide

/-- The spec's register-to-register EVEX `vpclmulqdq`. -/
theorem clmulRR_run (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (hb2 : Isa.Unsigned src2 = (b.num : Int)) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false)
    (he : dc.context.evex_prefix_present = true) (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (clmulRR aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm a.fin).setWidth aw.bits).clmulQwords ((σ.zmm b.fin).setWidth aw.bits)
        x).setWidth 512) σ (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [step, clmulRR, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb2, Outcome.bind,
    hfetch, clmul_checkE _ hpp hb haaa]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [Instr_PCLMULQDQ_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vpclmulqdq`'s EVEX register form at vector length `aw`. -/
def clmulFormRR (aw : AvxWidth) : FormName := Avx3Forms.vpclmulqdq.evexRR aw

theorem clmulFormRR_ok (aw : AvxWidth) : EvexMovForm (clmulFormRR aw) false := by
  cases aw <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩

theorem clmulFormRR_run (aw : AvxWidth) (dc : Decode) : FormName.run (clmulFormRR aw) dc =
    clmulRR aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases aw
  · exact (congrFun FormName.run_VPCLMULQDQ_XMMu128_XMMu64_XMMu64_IMM8_AVX512 dc).trans
      (form_VPCLMULQDQ_XMM_XMM dc)
  · exact (congrFun FormName.run_VPCLMULQDQ_YMMu128_YMMu64_YMMu64_IMM8_AVX512 dc).trans
      (form_VPCLMULQDQ_YMM_YMM dc)
  · exact (congrFun FormName.run_VPCLMULQDQ_ZMMu128_ZMMu64_ZMMu64_IMM8_AVX512 dc).trans
      (form_VPCLMULQDQ_ZMM_ZMM dc)

/-- The rows of an EVEX register `vpclmulqdq` (where VEX does not reach). -/
theorem rows_clmul_rrE (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hE : ¬ (clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) (val : Val) :
    rows (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.avx b) c)) val = match imm8Place val c with
      | some q => [evexRow (clmulFormRR aw) a.base.num ([.reg d.base.num false false, .rmReg b.base.num false false] ++ [q])]
      | none => [] := by
  show vpclmulqdqRows val aw (.avx d) (.avx a) (.avx b) c = _
  simp only [vpclmulqdqRows]
  cases imm8Place val c with
  | none => rfl
  | some q =>
    cases aw <;> simp only [clmulVex, true_and] at hE <;>
      simp only [avx3Rows, Avx3Forms.vpclmulqdq, clmulFormRR, hE, ↓reduceIte]

/-- What `encode` gives for an EVEX register `vpclmulqdq`: `src1` in `EVEX.vvvv`, the immediate byte last. -/
theorem encode_clmul_rrE (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hE : ¬ (clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.avx b) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = clmulFormRR aw ∧ EvexLayout e ∧ e.evexF.vvvv = a.base.num ∧
      e.fields.rexW = false ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_clmul_rrE aw d a b c hE] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.mem_singleton] at hr
  subst hr
  have hf := clmulFormRR_ok aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok ha (by simp [Place.okE, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, List.cons_append, List.foldlM, Place.apply,
    Option.getD_none, Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  refine ⟨v, hv, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, ?_, by simp, by cases aw <;> rfl⟩
  simp [Fields.evexBytes, leBytes]

/-- Kraken's `vpclmulqdq` on registers. -/
theorem interp_clmul_rr [Labels] {aw : AvxWidth} (d a b : AvxReg aw) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.avx b) c)) st p).All post ↔
      post ⟨st.setAvxReg d ((st.zmms.get a).clmulQwords (st.zmms.get b) (v.toBitVec.take 8)), p.upper⟩ := by
  rw [← hv]; exact Iff.rfl

/-- Kraken's `vpclmulqdq` on registers matches Intel's spec's EVEX form, in the shapes VEX does not reach
(every vector length, all 32 registers) and for any constant that fits a byte. -/
theorem clmul_rr_matchesE (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hE : ¬ (clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) :
    MatchesSDM (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.avx b) c)) := by
  refine matches_of_stepEvex _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_clmul_rrE aw d a b c hE choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hf, -, hvv, -, hX, hrm, hR, hB, hdrop, h15, hle, hpp⟩ := encode_clmul_rrE aw d a b c hE choice _ e he
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := clmulRR_run aw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context) (by subst hdc; simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ ha)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hb (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; rfl) _ (by subst hdc; rfl) _ hfe
  rw [imm8_take, ← hup, hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw : (s₀.zmms.get a).clmulQwords (s₀.zmms.get b) (v.toBitVec.take 8) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, clmulFormRR_run, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_clmul_rr (hv := hval), hw] <;> exact Iff.rfl

theorem clmul_rr_placeableE (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hE : ¬ (clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) :
    Placeable (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.avx b) c)) :=
  evexImm_placeable _ c (clmulFormRR aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]
    (rows_clmul_rrE aw d a b c hE)

/-- The EVEX `vpclmulqdq` forms with a memory source. -/
def clmulMem (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let disp8n := (aw.bytes : Int)
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm disp8n d.ip)
  let s1 := (← rdW aw src1)
  let imm8 := (← Mem_Fetch next_ip0 (8 : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if clmulChkE d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Logical_Mem_Read segment effective_address (aw.bits : Int))
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← Instr_PCLMULQDQ 64 (aw.bits : Int) s1 s2 imm8)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VPCLMULQDQ_XMM_MEM (d : Decode) : Form.VPCLMULQDQ_XMMu128_XMMu64_MEMu64_IMM8_AVX512 d =
    clmulMem .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VPCLMULQDQ_YMM_MEM (d : Decode) : Form.VPCLMULQDQ_YMMu128_YMMu64_MEMu64_IMM8_AVX512 d =
    clmulMem .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VPCLMULQDQ_ZMM_MEM (d : Decode) : Form.VPCLMULQDQ_ZMMu128_ZMMu64_MEMu64_IMM8_AVX512 d =
    clmulMem .W512 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl

/-- What EVEX `vpclmulqdq` with a memory source does after the read of `v`. -/
def clmulMemTail (aw : AvxWidth) (dst a imm : Bits) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PCLMULQDQ 64 (aw.bits : Int) a v imm
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's EVEX `vpclmulqdq` with a memory source, up to the memory read. -/
theorem clmulMem_step (aw : AvxWidth) (a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 : Bits) (ha : Isa.Unsigned src1 = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (he : dc.context.evex_prefix_present = true)
    (ip addr nip upper : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip upper addr u) (hup : nip + 1#64 = upper)
    (x : BitVec 8) (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (clmulMem aw dst src1 dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (aw.bits : Int)).run (resetStep σ)).bind
          fun r => (clmulMemTail aw dst ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ ⟨8, x⟩ upper r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, clmulMem, has, hmod, hrm, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hip1, hH, rdW_run aw _ hτ a src1 ha, hfetch, clmul_checkE _ hpp hb haaa]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, clmulMemTail]
  rfl

theorem clmulMemTail_run (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (nip : BitVec 64) (x v : BitVec aw.bits) (imm : BitVec 8) :
    (clmulMemTail aw dst ⟨aw.bits, x⟩ ⟨8, imm⟩ nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((x.clmulQwords v imm).setWidth 512) σ nip) := by
  simp only [clmulMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_PCLMULQDQ_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vpclmulqdq`'s EVEX memory form at vector length `aw`. -/
def clmulFormM (aw : AvxWidth) : FormName := Avx3Forms.vpclmulqdq.evexRM aw

theorem clmulFormM_ok (aw : AvxWidth) : EvexMovForm (clmulFormM aw) true ∧ (clmulFormM aw).encoding.disp8n = aw.bytes := by
  cases aw <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem clmulFormM_run (aw : AvxWidth) (dc : Decode) : FormName.run (clmulFormM aw) dc =
    clmulMem aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases aw
  · exact (congrFun FormName.run_VPCLMULQDQ_XMMu128_XMMu64_MEMu64_IMM8_AVX512 dc).trans
      (form_VPCLMULQDQ_XMM_MEM dc)
  · exact (congrFun FormName.run_VPCLMULQDQ_YMMu128_YMMu64_MEMu64_IMM8_AVX512 dc).trans
      (form_VPCLMULQDQ_YMM_MEM dc)
  · exact (congrFun FormName.run_VPCLMULQDQ_ZMMu128_ZMMu64_MEMu64_IMM8_AVX512 dc).trans
      (form_VPCLMULQDQ_ZMM_MEM dc)

/-- The rows of an EVEX `vpclmulqdq` with a memory source (where VEX does not reach). -/
theorem rows_clmul_memE (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (hE : ¬ (clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16)) (val : Val) :
    rows (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) val = match imm8Place val c with
      | some q => [evexRow (clmulFormM aw) a.base.num ([.reg d.base.num false false, .evexMem (clmulFormM aw) m] ++ [q])]
      | none => [] := by
  show vpclmulqdqRows val aw (.avx d) (.avx a) (.mem m) c = _
  simp only [vpclmulqdqRows]
  cases imm8Place val c with
  | none => rfl
  | some q =>
    cases aw <;> simp only [clmulVex, true_and] at hE <;>
      simp only [avx3Rows, Avx3Forms.vpclmulqdq, clmulFormM, hE, ↓reduceIte]

/-- What `encode` gives for EVEX `vpclmulqdq` with a memory source, at either address size. -/
theorem encode_clmul_memA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (hE : ¬ (clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16)) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx ad aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = clmulFormM aw ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧
      e.evexF.vvvv = a.base.num ∧ e.evexF.pp = 1 ∧ e.fields.rexW = false ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  replace hr : r ∈ (rows (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) val).map (·.withAsz (ad == .W32)) := by
    rcases had with rfl | rfl
    · have h32 : rows (.avx .W32 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) val =
          rows32 (some m) (rows (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) val) := rfl
      rw [h32] at hr; unfold rows32 at hr
      split at hr
      · exact hr
      · cases hr
    · have h64 : (rows (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) val).map (·.withAsz false) =
          rows (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) val := by
        rw [rows_clmul_memE aw d a m c hE]; split <;> rfl
      show r ∈ List.map (fun x : Row => x.withAsz false) _; rw [h64]; exact hr
  rw [rows_clmul_memE aw d a m c hE] at hr
  generalize (ad == .W32) = asz at hr ⊢
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  obtain ⟨hf, hn⟩ := clmulFormM_ok aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  change ((evexRow (clmulFormM aw) a.base.num [.reg d.base.num false false, .evexMem (clmulFormM aw) m,
    .imm (leBytes 1 (v.toInt % 256).toNat)]).withAsz asz).encode val wide = some e at hm
  obtain ⟨hl, hasz⟩ := evexRow_layoutA _ _ _ _ _ asz e true hm hf.ok ha (by simp [Place.okE, Place.evexMem, hd]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Place.evexMem, Covers])
    (fun _ => by simp [Place.kind, Place.evexMem, hf.memory])
  simp only [Row.encode, Row.withAsz, evexRow, hf.digits, List.nil_append, Place.evexMem, hn] at hm
  cases hmf : memFieldsN val wide aw.bytes m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    obtain ⟨mod', t', hmf', -, ht⟩ := memFieldsN_some val wide _ m md rm b x tail hmf
    obtain ⟨-, -, hb, -⟩ := memFields_bounds val wide m mod' rm b x t' hmf'
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?, hf.w0] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨v, hv, rfl, hl, hasz, rfl, by cases aw <;> rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, hb, _,
      rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes, leBytes] <;> omega

/-- Kraken's `vpclmulqdq` with a memory source: the load must succeed. -/
theorem interp_clmul_mem [Labels] (ad : Width) {aw : AvxWidth} (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) {v : Int64}
    (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d ((st.zmms.get a).clmulQwords (BitVec.ofInt aw.bits i) (v.toBitVec.take 8)),
          p.upper⟩ := by
  rw [← hv]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

/-- Kraken's `vpclmulqdq` with a memory source matches Intel's spec's EVEX form, in the shapes VEX does
not reach, for every memory operand in scope and any constant that fits a byte: both fault when the
vector is not mapped, with no alignment check; otherwise both shuffle. -/
theorem clmul_mem_matchesEA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (c : ConstExpr) (hE : ¬ (clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16)) :
    MatchesSDM (.avx ad aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) := by
  refine matches_of_faultEvexA _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_clmul_memA had aw d a m c hE choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hform, -, hasz, hvv, hpp, -, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_clmul_memA had aw d a m c hE choice _ e he
  have hd32 := RegMm.num_lt32 d.base
  have ha32 := RegMm.num_lt32 a.base
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) ad had pre _
    hbytes h15
  rw [hpre] at hEA
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  generalize hdc : e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc at hEA
  obtain ⟨seg, hseg, hstep⟩ := clmulMem_step aw a.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ ha32) md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; rfl) _ _ _ _ (by subst hdc; rfl) hEA
    hup.symm _ hfe
  rw [imm8_take, hrel.zmm, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, clmulFormM_run, hdc, hstep] at hrun
  have hK := interp_clmul_mem ad d a m c s₀ p dp hdp hval
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_fault_aw aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A hl _
  | some i =>
    generalize hw : (s₀.zmms.get a).clmulQwords (BitVec.ofInt aw.bits i) (v.toBitVec.take 8) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all, Bool.false_eq_true, ite_false, true_and]
      rw [hw]
    · rw [hrun]
      have hm' := Logical_Mem_Read_det_aw aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg A i hl
      have ht := clmulMemTail_run aw d.base σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
        (by subst hdc; simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
        p.upper.toBitVec (s₀.zmms.get a) (BitVec.ofInt aw.bits i) (v.toBitVec.take 8)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

theorem clmul_mem_placeableE (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (hE : ¬ (clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16)) :
    Placeable (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) :=
  evexImm_placeable _ c (clmulFormM aw) a.base.num [.reg d.base.num false false, .evexMem (clmulFormM aw) m]
    (rows_clmul_memE aw d a m c hE)

/-! ## VEX forms -/

theorem clmul_pp (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) :
    Logic.not (IsaEq.eq c.vex_pp (Isa.bv 2 1)) = false := by
  rw [hpp]; decide

/-- The register-to-register VEX `vpclmulqdq` forms. -/
def clmulVexRR (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let s1 := (← rdW aw src1)
  let s2 := (← rdW aw src2)
  let imm8 := (← Mem_Fetch d.ip (8 : Int))
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write (d.ip + (1 : Int))
  let result := (← Instr_PCLMULQDQ 64 (aw.bits : Int) s1 s2 imm8)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VPCLMULQDQ_XMM_XMM_VEX (d : Decode) : Form.VPCLMULQDQ_XMMdq_XMMdq_XMMdq_IMMb d =
    clmulVexRR .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VPCLMULQDQ_YMM_YMM_VEX (d : Decode) : Form.VPCLMULQDQ_YMMu128_YMMu64_YMMu64_IMM8 d =
    clmulVexRR .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl

/-- `vpclmulqdq`'s VEX register form at vector length `aw` (xmm or ymm). -/
def clmulVexFormRR (aw : AvxWidth) : FormName :=
  byWidth .VPCLMULQDQ_XMMdq_XMMdq_XMMdq_IMMb .VPCLMULQDQ_YMMu128_YMMu64_YMMu64_IMM8 .VPCLMULQDQ_YMMu128_YMMu64_YMMu64_IMM8 aw

theorem clmulVexFormRR_ok (aw : AvxWidth) : VexImmForm (clmulVexFormRR aw) false := by
  cases aw <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem clmulVexFormRR_run (aw : AvxWidth) (hvw : clmulVex aw = true) (dc : Decode) :
    FormName.run (clmulVexFormRR aw) dc =
      clmulVexRR aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases aw
  · exact (congrFun FormName.run_VPCLMULQDQ_XMMdq_XMMdq_XMMdq_IMMb dc).trans (form_VPCLMULQDQ_XMM_XMM_VEX dc)
  · exact (congrFun FormName.run_VPCLMULQDQ_YMMu128_YMMu64_YMMu64_IMM8 dc).trans (form_VPCLMULQDQ_YMM_YMM_VEX dc)
  · cases hvw

/-- The spec's register-to-register VEX `vpclmulqdq`, for registers 0 to 15. -/
theorem clmulVexRR_run (aw : AvxWidth) (d a b : RegMm) (hd : d.num < 16) (ha : a.num < 16) (hb : b.num < 16)
    (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (h1 : dc.context.evex_v4 ++ dc.context.vvvv = xidx a.num) (h2 : Calculate_RM dc.mod dc.rm dc.context = xidx b.num)
    (hreg : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (clmulVexRR aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        (Calculate_RM dc.mod dc.rm dc.context) dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm a.fin).setWidth aw.bits).clmulQwords ((σ.zmm b.fin).setWidth aw.bits)
        x).setWidth 512) σ (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [step, clmulVexRR, hip, hip1, h1, h2, hreg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ a _ (xidx_unsigned_nat _ ha), rdW_run aw _ hτ b _ (xidx_unsigned_nat _ hb), Outcome.bind, hfetch,
    clmul_pp _ hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, hvex, Logic.or_bool, Bool.true_or]
  rw [Instr_PCLMULQDQ_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d _ (xidx_unsigned_nat _ hd)]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The rows of a VEX register `vpclmulqdq` (xmm or ymm, registers 0 to 15). -/
theorem rows_clmul_rrV (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hV : clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) (val : Val) :
    rows (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.avx b) c)) val = match imm8Place val c with
      | some q => [vexRow (clmulVexFormRR aw) a.base.num ([.reg d.base.num false false, .rmReg b.base.num false false] ++ [q])]
      | none => [] := by
  show vpclmulqdqRows val aw (.avx d) (.avx a) (.avx b) c = _
  simp only [vpclmulqdqRows]
  obtain ⟨hvw, h16⟩ := hV
  cases imm8Place val c with
  | none => rfl
  | some q =>
    cases aw
    · simp only [avx3Rows, Avx3Forms.vpclmulqdq, clmulVexFormRR, byWidth, h16, and_self, ↓reduceIte]
    · simp only [avx3Rows, Avx3Forms.vpclmulqdq, clmulVexFormRR, byWidth, h16, and_self, ↓reduceIte]
    · cases hvw

/-- What `encode` gives for a VEX register `vpclmulqdq`: `src1` in `VEX.vvvv`, the immediate byte last. -/
theorem encode_clmul_rrV (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hV : clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.avx b) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = clmulVexFormRR aw ∧ VexLayout e ∧ e.vexF.vvvv = a.base.num ∧
      e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length ∧ e.vexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_clmul_rrV aw d a b c hV] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.mem_singleton] at hr
  subst hr
  have hf := clmulVexFormRR_ok aw
  obtain ⟨-, hd, ha, hb⟩ := hV
  have hl := vexRow_layout _ _ _ _ _ e hm hf.ok ha (by simp [Place.ok, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, vexRow, hf.digits, List.nil_append, List.cons_append, List.foldlM, Place.apply,
    Option.getD_none, Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  refine ⟨v, hv, rfl, hl, rfl, rfl, rfl, rfl, by simp, ?_, by simp, by cases aw <;> rfl⟩
  simp (config := {decide := true}) [leBytes, Fields.vexBytes]
  split <;> simp

/-- Kraken's `vpclmulqdq` on registers matches Intel's spec's VEX form, for xmm and ymm registers 0 to 15
and any constant that fits a byte: within each 128-bit lane both pick two dwords of `src1` and two of
`src2` by the immediate, and clear the destination above the vector length. -/
theorem clmul_rr_matchesV (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hV : clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) :
    MatchesSDM (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.avx b) c)) := by
  refine matches_of_stepVex _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_clmul_rrV aw d a b c hV choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hf, -, hvv, hrm, hR, hB, hdrop, h15, hle, hpp⟩ := encode_clmul_rrV aw d a b c hV choice _ e he
  obtain ⟨hvw, hd, ha, hb⟩ := hV
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  have hstep := clmulVexRR_run aw d.base a.base b.base hd ha hb σ hinv hv (e.decodeV e.vexF p.lower.toBitVec σ.ds)
    (by simp only [Enc.decodeV, ctxV, ctx0, hvv]; exact vvvv_xidx _ ha)
    (by simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        exact Calculate_RM_reg _ _ hb (by simp only [ctxV, hB]) rfl rfl)
    (by simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeV, ctxV, hpp]) rfl rfl _ rfl _ hfe
  rw [imm8_take, ← hup, hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw : (s₀.zmms.get a).clmulQwords (s₀.zmms.get b) (v.toBitVec.take 8) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, clmulVexFormRR_run aw hvw]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_clmul_rr (hv := hval), hw] <;> exact Iff.rfl

/-- The VEX `vpclmulqdq` forms with a memory source. -/
def clmulVexMem (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let s1 := (← rdW aw src1)
  let imm8 := (← Mem_Fetch next_ip0 (8 : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Logical_Mem_Read segment effective_address (aw.bits : Int))
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← Instr_PCLMULQDQ 64 (aw.bits : Int) s1 s2 imm8)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VPCLMULQDQ_XMM_MEM_VEX (d : Decode) : Form.VPCLMULQDQ_XMMdq_XMMdq_MEMdq_IMMb d =
    clmulVexMem .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VPCLMULQDQ_YMM_MEM_VEX (d : Decode) : Form.VPCLMULQDQ_YMMu128_YMMu64_MEMu64_IMM8 d =
    clmulVexMem .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl

/-- `vpclmulqdq`'s VEX memory form at vector length `aw` (xmm or ymm). -/
def clmulVexFormM (aw : AvxWidth) : FormName :=
  byWidth .VPCLMULQDQ_XMMdq_XMMdq_MEMdq_IMMb .VPCLMULQDQ_YMMu128_YMMu64_MEMu64_IMM8 .VPCLMULQDQ_YMMu128_YMMu64_MEMu64_IMM8 aw

theorem clmulVexFormM_ok (aw : AvxWidth) : VexImmForm (clmulVexFormM aw) true := by
  cases aw <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem clmulVexFormM_run (aw : AvxWidth) (hvw : clmulVex aw = true) (dc : Decode) :
    FormName.run (clmulVexFormM aw) dc =
      clmulVexMem aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases aw
  · exact (congrFun FormName.run_VPCLMULQDQ_XMMdq_XMMdq_MEMdq_IMMb dc).trans (form_VPCLMULQDQ_XMM_MEM_VEX dc)
  · exact (congrFun FormName.run_VPCLMULQDQ_YMMu128_YMMu64_MEMu64_IMM8 dc).trans (form_VPCLMULQDQ_YMM_MEM_VEX dc)
  · cases hvw

/-- What VEX `vpclmulqdq` with a memory source does after the read of `v`. -/
def clmulVexMemTail (aw : AvxWidth) (dst a imm : Bits) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PCLMULQDQ 64 (aw.bits : Int) a v imm
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's VEX `vpclmulqdq` with a memory source, up to the memory read. -/
theorem clmulVexMem_step (aw : AvxWidth) (a : RegMm) (ha : a.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits) (h1 : dc.context.evex_v4 ++ dc.context.vvvv = xidx a.num)
    (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (ip addr nip upper : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 ad dc.context md rm ip nip upper addr u) (hup : nip + 1#64 = upper)
    (x : BitVec 8) (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (clmulVexMem aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (aw.bits : Int)).run (resetStep σ)).bind fun r =>
          (clmulVexMemTail aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ ⟨8, x⟩ upper r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, clmulVexMem, has, hmod, hrm, hip, h1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hip1, hH, rdW_run aw _ hτ a _ (xidx_unsigned_nat _ ha), hfetch, clmul_pp _ hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, hvex, Logic.or_bool, Bool.true_or, Outcome.bind_assoc, clmulVexMemTail]
  rfl

theorem clmulVexMemTail_run (aw : AvxWidth) (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dst : Bits) (hdst : dst = xidx d.num) (nip : BitVec 64) (x v : BitVec aw.bits) (imm : BitVec 8) :
    (clmulVexMemTail aw dst ⟨aw.bits, x⟩ ⟨8, imm⟩ nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((x.clmulQwords v imm).setWidth 512) σ nip) := by
  simp only [clmulVexMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_PCLMULQDQ_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst (by rw [hdst]; exact xidx_unsigned_nat _ hd)]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The rows of a VEX `vpclmulqdq` with a memory source (xmm or ymm, registers 0 to 15). -/
theorem rows_clmul_memV (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (hV : clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16) (val : Val) :
    rows (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) val = match imm8Place val c with
      | some q => [vexRow (clmulVexFormM aw) a.base.num ([.reg d.base.num false false, .rmMem m] ++ [q])]
      | none => [] := by
  show vpclmulqdqRows val aw (.avx d) (.avx a) (.mem m) c = _
  simp only [vpclmulqdqRows]
  obtain ⟨hvw, h16⟩ := hV
  cases imm8Place val c with
  | none => rfl
  | some q =>
    cases aw
    · simp only [avx3Rows, Avx3Forms.vpclmulqdq, clmulVexFormM, byWidth, h16, and_self, ↓reduceIte]
    · simp only [avx3Rows, Avx3Forms.vpclmulqdq, clmulVexFormM, byWidth, h16, and_self, ↓reduceIte]
    · cases hvw

/-- What `encode` gives for VEX `vpclmulqdq` with a memory source, at either address size. -/
theorem encode_clmul_memVA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (c : ConstExpr) (hV : clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx ad aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = clmulVexFormM aw ∧ VexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧
      e.vexF.vvvv = a.base.num ∧ e.vexF.pp = 1 ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  replace hr : r ∈ (rows (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) val).map (·.withAsz (ad == .W32)) := by
    rcases had with rfl | rfl
    · have h32 : rows (.avx .W32 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) val =
          rows32 (some m) (rows (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) val) := rfl
      rw [h32] at hr; unfold rows32 at hr
      split at hr
      · exact hr
      · cases hr
    · have h64 : (rows (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) val).map (·.withAsz false) =
          rows (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) val := by
        rw [rows_clmul_memV aw d a m c hV]; split <;> rfl
      show r ∈ List.map (fun x : Row => x.withAsz false) _; rw [h64]; exact hr
  rw [rows_clmul_memV aw d a m c hV] at hr
  generalize (ad == .W32) = asz at hr ⊢
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  have hf := clmulVexFormM_ok aw
  obtain ⟨-, hd, ha⟩ := hV
  change ((vexRow (clmulVexFormM aw) a.base.num [.reg d.base.num false false, .rmMem m,
    .imm (leBytes 1 (v.toInt % 256).toNat)]).withAsz asz).encode val wide = some e at hm
  obtain ⟨hl, hasz⟩ := vexRow_layoutA _ _ _ _ _ asz e hm hf.ok ha (by simp [Place.ok, hd]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, Row.withAsz, vexRow, hf.digits, List.nil_append] at hm
  cases hmf : memFields val wide m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?, hf.w0] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨v, hv, rfl, hl, hasz, rfl, by cases aw <;> rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, _, rfl,
      by simp, ?_⟩
    have ht := (memFields_tail val wide m md rm b x tail hmf).1
    unfold Fields.vexBytes Fields.aszBytes
    split <;> split <;> simp [leBytes] <;> omega

/-- Kraken's `vpclmulqdq` with a memory source matches Intel's spec's VEX form, for xmm and ymm registers 0
to 15, every memory operand in scope and any constant that fits a byte: neither checks alignment, both
fault when the address is unmapped, and otherwise both shuffle and clear the destination above the
vector length. -/
theorem clmul_mem_matchesVA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (c : ConstExpr) (hV : clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16) :
    MatchesSDM (.avx ad aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) := by
  refine matches_of_faultVexA _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_clmul_memVA had aw d a m c hV choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hform, -, hasz, hvv, hpp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_clmul_memVA had aw d a m c hV choice _ e he
  obtain ⟨hvw, hd, ha⟩ := hV
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) ad had
    pre _ hbytes h15
  rw [hpre] at hEA
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  obtain ⟨seg, hseg, hstep⟩ := clmulVexMem_step aw a.base ha σ hinv hv
    (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some]) (Enc.addressSize_eq e had hasz)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvv]; exact vvvv_xidx _ ha)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hpp]) rfl rfl _ _ _ _ rfl hEA hup.symm _ hfe
  rw [imm8_take, hrel.zmm, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeVA e.vexF p.lower.toBitVec σ.ds))).run σ := rfl
  rw [hform, clmulVexFormM_run aw hvw, hstep] at hrun
  have hK := interp_clmul_mem ad d a m c s₀ p dp hdp hval
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_fault_aw aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A hl _
  | some i =>
    generalize hw : (s₀.zmms.get a).clmulQwords (BitVec.ofInt aw.bits i) (v.toBitVec.take 8) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all, Bool.false_eq_true, ite_false, true_and]
      rw [hw]
    · rw [hrun]
      have hm' := Logical_Mem_Read_det_aw aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg
        A i hl
      have ht := clmulVexMemTail_run aw d.base hd σ hinv hv
        (((e.decodeVA e.vexF p.lower.toBitVec σ.ds).context.rex_r4 ++
          (e.decodeVA e.vexF p.lower.toBitVec σ.ds).context.rex_r3) ++ (e.decodeVA e.vexF p.lower.toBitVec σ.ds).reg)
        (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
        p.upper.toBitVec (s₀.zmms.get a) (BitVec.ofInt aw.bits i) (v.toBitVec.take 8)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-! ## Placement -/

theorem clmul_rr_placeableV (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hV : clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) :
    Placeable (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.avx b) c)) :=
  placeable_of_row _ _ (vexImm_row _ c (clmulVexFormRR aw) a.base.num
    [.reg d.base.num false false, .rmReg b.base.num false false] (rows_clmul_rrV aw d a b c hV))

theorem clmul_mem_placeableV (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (hV : clmulVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16) :
    Placeable (.avx .W64 aw (.vpclmulqdq (.avx d) (.avx a) (.mem m) c)) :=
  placeable_of_row _ _ (vexImm_row _ c (clmulVexFormM aw) a.base.num [.reg d.base.num false false, .rmMem m]
    (rows_clmul_memV aw d a m c hV))

/-! ## Every shape -/

/-- Every `vpclmulqdq` shape `ternProved` admits, at every vector length: VEX where it reaches (xmm and
ymm registers 0 to 15), EVEX elsewhere. -/
theorem vpclmulqdq_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (c : ConstExpr)
    (h : ternProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (.vpclmulqdq dst a b c)) ∧ Placeable (.avx .W64 w (.vpclmulqdq dst a b c)) := by
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
    simp only [ternProved, Bool.false_eq_true] at h
  · by_cases hV : clmulVex w = true ∧ d.base.num < 16 ∧ x.base.num < 16 ∧ y.base.num < 16
    · exact ⟨clmul_rr_matchesV w d x y c hV, clmul_rr_placeableV w d x y c hV⟩
    · exact ⟨clmul_rr_matchesE w d x y c hV, clmul_rr_placeableE w d x y c hV⟩
  · by_cases hV : clmulVex w = true ∧ d.base.num < 16 ∧ x.base.num < 16
    · exact ⟨clmul_mem_matchesVA (.inr rfl) w d x mb c hV, clmul_mem_placeableV w d x mb c hV⟩
    · exact ⟨clmul_mem_matchesEA (.inr rfl) w d x mb c hV, clmul_mem_placeableE w d x mb c hV⟩

/-- `vpclmulqdq` at a 32-bit address size: with a memory source in scope there (`avxMem3?`), the row at
64 bits with a `67`, VEX where it reaches and EVEX elsewhere; otherwise none. -/
theorem vpclmulqdq32_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (c : ConstExpr) :
    MatchesSDM (.avx .W32 w (.vpclmulqdq dst a b c)) ∧ Placeable (.avx .W32 w (.vpclmulqdq dst a b c)) := by
  refine avx32_of_mem _ (avxMem3? dst a b) (fun _ => rfl) fun m hm hs => ?_
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> cases hm
  by_cases hV : clmulVex w = true ∧ d.base.num < 16 ∧ x.base.num < 16
  · exact ⟨clmul_mem_matchesVA (.inl rfl) w d x m c hV,
      placeable_of_row32 _ (.avx .W64 w (.vpclmulqdq (.avx d) (.avx x) (.mem m) c)) (some m) _ (fun _ => rfl) rfl
        (fun _ => by cases w <;> rfl) (inScope_of_avxMem3 (.avx d) (.avx x) (.mem m))
        (vexImm_row _ c (clmulVexFormM w) x.base.num [.reg d.base.num false false, .rmMem m]
          (rows_clmul_memV w d x m c hV))⟩
  · exact ⟨clmul_mem_matchesEA (.inl rfl) w d x m c hV,
      placeable_of_row32 _ (.avx .W64 w (.vpclmulqdq (.avx d) (.avx x) (.mem m) c)) (some m) _ (fun _ => rfl) rfl
        (fun _ => by cases w <;> rfl) (inScope_of_avxMem3 (.avx d) (.avx x) (.mem m))
        (evexImm_row _ c (clmulFormM w) x.base.num [.reg d.base.num false false, .evexMem (clmulFormM w) m]
          (rows_clmul_memE w d x m c hV))⟩

end KrakenSDM.Spec
