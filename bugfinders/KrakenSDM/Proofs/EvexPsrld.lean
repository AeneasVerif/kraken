module

public import KrakenSDM.Proofs.EvexTern
public import KrakenSDM.Proofs.Vpsrld

open Kraken.X64

/-!
# AVX-512 `vpsrld` by an immediate (EVEX)

Kraken's `vpsrld dst, src, imm8` against the spec's EVEX forms (`EVEX.128/256/512.66.0F.W0 72 /2 ib`)
in the shapes VEX does not reach (`vpsrldRows`): zmm, a register from 16 to 31, or a memory source.
The destination is in `EVEX.vvvv`, the source a register or any memory operand in scope (compressed
displacement, `disp8*N`), and any constant that fits a byte is the immediate. The forms run with
`k0`, for which the spec's masked loop (`Instr_PSRL_m`) is the unmasked one (`Instr_PSRL_m_ones`),
which is Kraken's lane-wise shift (`Instr_PSRL_run_k`, `psrlLane`: to zero from 32 up). Both clear
the destination above the vector length; the memory forms fault only on an unmapped operand.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- With `k0` (all lanes selected) the spec's masked `PSRL` loop is the unmasked one. -/
theorem Instr_PSRL_m_ones (σ : St) (k : Nat) (hk : k ≤ 64) (old x y : Bits) (c : Instruction_Context) (md : Bits) :
    (Instr_PSRL_m 32 ((k * 32 : Nat) : Int) 8 old (Isa.All_Ones 64) x y c md).run σ =
      (Instr_PSRL 32 ((k * 32 : Nat) : Int) 8 x y).run σ := by
  have hd : Isa.div ((k * 32 : Nat) : Int) 32 = .ok (k : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hm : ∀ i ∈ List.range k, IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) ((0 : Int) + (i : Int)) 1)
      (Isa.bv 1 1) = true := fun i hi => by
    simp only [List.mem_range] at hi
    rw [show (0 : Int) + (i : Int) = ((i : Nat) : Int) by omega, show ((1 : Int)) = ((1 : Nat) : Int) from rfl,
      slice_allOnes i 1 (by omega)]
    decide
  simp only [Instr_PSRL_m, Instr_PSRL, run_bind, hd, run_lift_ok, Outcome.bind, hr, forIn_pure_yield_M]
  simp only [forIn_ite_yield_M (fun i : Nat => (0 : Int) + (i : Int))
    (fun i => IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 1)) _ _ _ _ hm]

theorem Instr_PSRL_m_aw (aw : AvxWidth) (σ : St) (old : Bits) (x : BitVec aw.bits) (imm : BitVec 8)
    (c : Instruction_Context) (md : Bits) :
    (Instr_PSRL_m 32 (aw.bits : Int) 8 old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨8, imm⟩ c md).run σ =
      .ok (⟨aw.bits, x.lanesMap 32 (psrlLane imm.toNat)⟩, σ) := by
  cases aw
  · exact (Instr_PSRL_m_ones σ 4 (by decide) old _ _ c md).trans (Instr_PSRL_run_k σ 4 x imm)
  · exact (Instr_PSRL_m_ones σ 8 (by decide) old _ _ c md).trans (Instr_PSRL_run_k σ 8 x imm)
  · exact (Instr_PSRL_m_ones σ 16 (by decide) old _ _ c md).trans (Instr_PSRL_run_k σ 16 x imm)

/-- The shapes `vpsrld` encodes with EVEX are those VEX does not reach. -/
theorem rows_psrld_evex (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (c : ConstExpr) (val : Val)
    (h : vpsrldVexShape aw dst src = false) :
    rows (.avx .W64 aw (.vpsrl .W32 dst src (.imm8 c))) val = vpsrldEvexRows val aw dst src c := by
  show vpsrldRows val aw dst src c = _
  simp only [vpsrldRows, h, Bool.false_eq_true, ite_false]

theorem psrld_mem_shape (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) : vpsrldVexShape aw (.avx d) (.mem m) = false := by
  cases aw <;> cases d <;> rfl

/-- The register-to-register `vpsrld` forms. -/
def psrldRR (aw : AvxWidth) (dst src : Bits) (d : Decode) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let src1 := (← rdW aw src)
  let shift_distance := (Isa.Sign_Extend (← Mem_Fetch d.ip (8 : Int)) (8 : Int))
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_1 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write (d.ip + (1 : Int))
  let result := (← Instr_PSRL_m 32 (aw.bits : Int) 8 old k src1 shift_distance d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VPSRLD_XMM (d : Decode) : Form.VPSRLD_XMMu32_MASKmskw_XMMu32_IMM8_AVX512_MASK d =
    psrldRR .W128 (d.context.evex_v4 ++ d.context.vvvv) (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VPSRLD_YMM (d : Decode) : Form.VPSRLD_YMMu32_MASKmskw_YMMu32_IMM8_AVX512_MASK d =
    psrldRR .W256 (d.context.evex_v4 ++ d.context.vvvv) (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VPSRLD_ZMM (d : Decode) : Form.VPSRLD_ZMMu32_MASKmskw_ZMMu32_IMM8_AVX512_MASK d =
    psrldRR .W512 (d.context.evex_v4 ++ d.context.vvvv) (Calculate_RM d.mod d.rm d.context) d := rfl

/-- The spec's register-to-register `vpsrld`. -/
theorem psrldRR_run (aw : AvxWidth) (d s : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (hs : Isa.Unsigned src = (s.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (hw : dc.context.rex_w = Isa.bv 1 0)
    (he : dc.context.evex_prefix_present = true) (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (psrldRR aw dst src dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth aw.bits).lanesMap 32 (psrlLane x.toNat)).setWidth 512)
        σ (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [step, psrldRR, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ s src hs, Outcome.bind, haaa,
    Read_Mask_zero, hfetch, vpsrld_imm_bits, tern_check _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_1_run _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [Instr_PSRL_m_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vpsrld`'s register form at vector length `aw`. -/
def psrldFormRR (aw : AvxWidth) : FormName :=
  byWidth .VPSRLD_XMMu32_MASKmskw_XMMu32_IMM8_AVX512_MASK
    .VPSRLD_YMMu32_MASKmskw_YMMu32_IMM8_AVX512_MASK .VPSRLD_ZMMu32_MASKmskw_ZMMu32_IMM8_AVX512_MASK aw

theorem psrldFormRR_run (aw : AvxWidth) (dc : Decode) : FormName.run (psrldFormRR aw) dc =
    psrldRR aw (dc.context.evex_v4 ++ dc.context.vvvv) (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases aw
  · exact (congrFun FormName.run_VPSRLD_XMMu32_MASKmskw_XMMu32_IMM8_AVX512_MASK dc).trans (form_VPSRLD_XMM dc)
  · exact (congrFun FormName.run_VPSRLD_YMMu32_MASKmskw_YMMu32_IMM8_AVX512_MASK dc).trans (form_VPSRLD_YMM dc)
  · exact (congrFun FormName.run_VPSRLD_ZMMu32_MASKmskw_ZMMu32_IMM8_AVX512_MASK dc).trans (form_VPSRLD_ZMM dc)

/-- The facts about a `vpsrld` form (`/0`, `W0`) the encoder lemmas use. -/
structure PsrlForm (f : FormName) (mem : Bool) : Prop where
  ok : f.encoding.evexOk = true
  digits : f.digits = [.digit 2]
  modrm : f.encoding.modrm = some (some 2)
  memory : f.encoding.memory = mem
  w0 : (f.encoding.vex.getD { L := none, W := none, z := none }).W.getD false = false

theorem psrldFormRR_ok (aw : AvxWidth) : PsrlForm (psrldFormRR aw) false := by
  cases aw <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩

/-- What `encode` gives for `vpsrld` on registers: the destination in `EVEX.vvvv`, `/0`, the
immediate byte last. -/
theorem encode_psrld_rrE (aw : AvxWidth) (d s : AvxReg aw) (c : ConstExpr)
    (hE : vpsrldVexShape aw (.avx d) (.avx s) = false) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (.vpsrl .W32 (.avx d) (.avx s) (.imm8 c))) choice val = some e) :
    ∃ v, val c = v ∧ e.form = psrldFormRR aw ∧ EvexLayout e ∧ e.evexF.vvvv = d.base.num ∧
      e.fields.rexW = false ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, 2, s.base.num % 8) ∧
      e.fields.rexB = s.base.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_psrld_evex _ _ _ _ _ hE] at hr
  simp only [vpsrldEvexRows] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.mem_singleton] at hr
  subst hr
  have hf := psrldFormRR_ok aw
  have hd := RegMm.num_lt32 d.base
  have hs := RegMm.num_lt32 s.base
  change (evexRow (psrldFormRR aw) d.base.num _).encode val wide = some e at hm
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok hd (by simp [Place.okE, hs]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.cons_append, List.nil_append, List.foldlM, Place.apply,
    Option.getD_none, Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  refine ⟨v, hv, rfl, hl, rfl, rfl, rfl, rfl, rfl, by simp, ?_, by simp, by cases aw <;> rfl⟩
  simp [Fields.evexBytes, leBytes]

/-- Kraken's `vpsrld` on registers. -/
theorem interp_psrld_rrE [Labels] {aw : AvxWidth} (d s : AvxReg aw) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (.vpsrl .W32 (.avx d) (.avx s) (.imm8 c))) st p).All post ↔
      post ⟨st.setAvxReg d ((st.zmms.get s).lanesMap 32
        (psrlLane (v.toBitVec.take 8).toNat)), p.upper⟩ := by
  rw [← hv, lanesMap_eq_mapLanes32]; exact Iff.rfl

/-- Kraken's `vpsrld` on registers matches Intel's spec in the shapes it encodes with EVEX (zmm, or a
register from 16 to 31), for any constant that fits a byte: each dword shifts right by the
immediate's low byte (to zero from 32 up), and both clear the destination above the vector length. -/
theorem psrld_rr_matchesE (aw : AvxWidth) (d s : AvxReg aw) (c : ConstExpr)
    (hE : vpsrldVexShape aw (.avx d) (.avx s) = false) :
    MatchesSDM (.avx .W64 aw (.vpsrl .W32 (.avx d) (.avx s) (.imm8 c))) := by
  refine matches_of_stepEvex _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_psrld_rrE aw d s c hE choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hf, -, hvv, hW, hX, hrm, hB, hdrop, h15, hle, hpp⟩ := encode_psrld_rrE aw d s c hE choice _ e he
  have hd := RegMm.num_lt32 d.base
  have hs := RegMm.num_lt32 s.base
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := psrldRR_run aw d.base s.base σ hinv hv dc
    (dc.context.evex_v4 ++ dc.context.vvvv) (Calculate_RM dc.mod dc.rm dc.context)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ hd)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hs (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]; rfl) (by subst hdc; rfl) _ (by subst hdc; rfl) _ hfe
  rw [imm8_take, ← hup, hrel.zmm, zmms_get] at hstep
  generalize hw : (s₀.zmms.get s).lanesMap 32 (psrlLane (v.toBitVec.take 8).toNat) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, psrldFormRR_run, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_psrld_rrE (hv := hval), hw] <;> exact Iff.rfl

theorem psrld_rr_placeableE (aw : AvxWidth) (d s : AvxReg aw) (c : ConstExpr)
    (hE : vpsrldVexShape aw (.avx d) (.avx s) = false) :
    Placeable (.avx .W64 aw (.vpsrl .W32 (.avx d) (.avx s) (.imm8 c))) :=
  evexImm_placeable _ c (psrldFormRR aw) d.base.num [.rmReg s.base.num false false] fun val =>
    (rows_psrld_evex _ _ _ _ val hE).trans rfl

/-- The memory `vpsrld` forms. -/
def psrldMem (aw : AvxWidth) (dst : Bits) (d : Decode) : M Unit := do
  let disp8n := (← if (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) then (do pure (← Isa.div (32 : Int) (8 : Int))) else (do pure (aw.bytes : Int)))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm disp8n d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let shift_distance := (Isa.Sign_Extend (← Mem_Fetch next_ip0 (8 : Int)) (8 : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_1 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let src1 := (← Masked_Vector_Mem_Read (aw.bits : Int) 32 (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) k segment effective_address (fault_suppression := true))
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← Instr_PSRL_m 32 (aw.bits : Int) 8 old k src1 shift_distance d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VPSRLD_XMM_MEM (d : Decode) : Form.VPSRLD_XMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK d =
    psrldMem .W128 (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VPSRLD_YMM_MEM (d : Decode) : Form.VPSRLD_YMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK d =
    psrldMem .W256 (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VPSRLD_ZMM_MEM (d : Decode) : Form.VPSRLD_ZMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK d =
    psrldMem .W512 (d.context.evex_v4 ++ d.context.vvvv) d := rfl

/-- What `vpsrld` with a memory source does after the read of `v`. -/
def psrldMemTail (aw : AvxWidth) (dst old imm : Bits) (dc : Decode) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PSRL_m 32 (aw.bits : Int) 8 old (Isa.All_Ones 64) v imm dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `vpsrld` with a memory source, up to the memory read. -/
theorem psrldMem_step (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width} (has : dc.address_size = a.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 0) (he : dc.context.evex_prefix_present = true)
    (ip addr nip upper : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) a dc.context md rm ip nip upper addr u) (hup : nip + 1#64 = upper)
    (x : BitVec 8) (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (psrldMem aw dst dc)).run σ =
        ((Masked_Vector_Mem_Read (aw.bits : Int) 32 false (Isa.All_Ones 64) seg ⟨64, addr⟩ true).run (resetStep σ)).bind
          fun r => (psrldMemTail aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩ ⟨8, x⟩ dc upper r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hb1 : IsaEq.eq dc.context.evex_b (Isa.bv 1 1) = false := by rw [hb]; decide
  have hp1 : Logic.not (IsaEq.eq dc.context.vex_pp (Isa.bv 2 1)) = false := by rw [hpp]; decide
  have hip1 : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, psrldMem, has, hmod, hrm, hip, hb1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Bool.false_eq_true, ite_false, run_pure]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hip1, hH, rdW_run aw _ hτ d dst hd, haaa, Read_Mask_zero, hfetch, vpsrld_imm_bits, hp1]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_1_run _ _ hw,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, psrldMemTail]
  rfl

theorem psrldMemTail_run (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (x v : BitVec aw.bits) (imm : BitVec 8) :
    (psrldMemTail aw dst ⟨aw.bits, x⟩ ⟨8, imm⟩ dc nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((v.lanesMap 32 (psrlLane imm.toNat)).setWidth 512) σ nip) := by
  simp only [psrldMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_PSRL_m_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vpsrld`'s memory form at vector length `aw`. -/
def psrldFormM (aw : AvxWidth) : FormName :=
  byWidth .VPSRLD_XMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK
    .VPSRLD_YMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK .VPSRLD_ZMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK aw

theorem psrldFormM_ok (aw : AvxWidth) : PsrlForm (psrldFormM aw) true ∧ (psrldFormM aw).encoding.disp8n = aw.bytes := by
  cases aw <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem psrldFormM_run (aw : AvxWidth) (dc : Decode) : FormName.run (psrldFormM aw) dc =
    psrldMem aw (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases aw
  · exact (congrFun FormName.run_VPSRLD_XMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK dc).trans (form_VPSRLD_XMM_MEM dc)
  · exact (congrFun FormName.run_VPSRLD_YMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK dc).trans (form_VPSRLD_YMM_MEM dc)
  · exact (congrFun FormName.run_VPSRLD_ZMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK dc).trans (form_VPSRLD_ZMM_MEM dc)

/-- The rows of `vpsrld` with a memory source at address size `a`: its EVEX row, with a `67` at 32. -/
theorem rows_psrld_memA {a : Width} (haw : AddrW a) (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (val : Val) (q : Row) (hq : q ∈ rows (.avx a aw (.vpsrl .W32 (.avx d) (.mem m) (.imm8 c))) val) :
    ∃ i, imm8Place val c = some i ∧
      q = (evexRow (psrldFormM aw) d.base.num [.evexMem (psrldFormM aw) m, i]).withAsz (a == .W32) := by
  have h64 := rows_psrld_evex _ _ _ c val (psrld_mem_shape aw d m)
  rcases haw with rfl | rfl
  · rw [show rows (.avx .W32 aw (.vpsrl .W32 (.avx d) (.mem m) (.imm8 c))) val =
      rows32 (some m) (rows (.avx .W64 aw (.vpsrl .W32 (.avx d) (.mem m) (.imm8 c))) val) from rfl, h64] at hq
    unfold rows32 at hq
    split at hq
    · simp only [vpsrldEvexRows] at hq
      cases hi : imm8Place val c with
      | none => simp [hi] at hq
      | some i =>
        simp only [hi, List.map_cons, List.map_nil, List.mem_singleton] at hq
        exact ⟨i, rfl, hq⟩
    · cases hq
  · rw [h64] at hq
    simp only [vpsrldEvexRows] at hq
    cases hi : imm8Place val c with
    | none => simp [hi] at hq
    | some i =>
      simp only [hi, List.mem_singleton] at hq
      exact ⟨i, rfl, hq⟩

/-- What `encode` gives for `vpsrld` with a memory source, at address size `a`. -/
theorem encode_psrld_memEA {a : Width} (haw : AddrW a) (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (choice : Nat) (val : Val) (e : Enc) (he : encode (.avx a aw (.vpsrl .W32 (.avx d) (.mem m) (.imm8 c))) choice val = some e) :
    ∃ v, val c = v ∧ e.form = psrldFormM aw ∧ EvexLayoutA e ∧ e.fields.asz = (a == .W32) ∧
      e.evexF.vvvv = d.base.num ∧ e.evexF.pp = 1 ∧ e.fields.rexW = false ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, 2, rm) ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨i, hi, rfl⟩ := rows_psrld_memA haw aw d m c val r hr
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  generalize (a == .W32) = as at hm ⊢
  obtain ⟨hf, hn⟩ := psrldFormM_ok aw
  have hd := RegMm.num_lt32 d.base
  obtain ⟨hl, ha⟩ := evexRow_layoutA _ _ _ _ _ as e true hm hf.ok hd (by simp [Place.okE, Place.evexMem]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Place.evexMem, Covers])
    (fun _ => by simp [Place.kind, Place.evexMem, hf.memory])
  simp only [Row.encode, Row.withAsz, evexRow, hf.digits, List.cons_append, List.nil_append, Place.evexMem, hn] at hm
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
    refine ⟨v, hv, rfl, hl, ha, rfl, by cases aw <;> rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, hb, _,
      rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes, leBytes] <;> omega

/-- Kraken's `vpsrld` with a memory source: the load must succeed. -/
theorem interp_psrld_memE [Labels] (a : Width) {aw : AvxWidth} (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx a aw (.vpsrl .W32 (.avx d) (.mem m) (.imm8 c))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d ((BitVec.ofInt aw.bits i).lanesMap 32
          (psrlLane (v.toBitVec.take 8).toNat)), p.upper⟩ := by
  rw [← hv]
  simp only [lanesMap_eq_mapLanes32]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp,
    MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

/-- Kraken's `vpsrld` with a memory source matches Intel's spec, for all 32 registers, every vector
length, every memory operand in scope and any constant that fits a byte: both fault when the vector
is not mapped, with no alignment check; otherwise both shift each dword right. -/
theorem psrld_mem_matchesEA {a : Width} (haw : AddrW a) (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.avx a aw (.vpsrl .W32 (.avx d) (.mem m) (.imm8 c))) := by
  refine matches_of_faultEvexA _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_psrld_memEA haw aw d m c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hform, -, hasz, hvv, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hB, hX, hb1, pre, hpre, hbytes,
    h15⟩ := encode_psrld_memEA haw aw d m c choice _ e he
  have hd32 := RegMm.num_lt32 d.base
  obtain ⟨dp, hdp, hEA'⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) a haw pre _
    hbytes h15
  rw [hpre] at hEA'
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  generalize hdc : e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc at hEA'
  have hdst : Isa.Unsigned (dc.context.evex_v4 ++ dc.context.vvvv) = (d.base.num : Int) := by
    subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ hd32
  obtain ⟨seg, hseg, hstep⟩ := psrldMem_step aw d.base σ hinv hv dc
    (dc.context.evex_v4 ++ dc.context.vvvv) hdst md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e haw hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hW]; rfl) (by subst hdc; rfl) _ _ _ _ (by subst hdc; rfl) hEA'
    hup.symm _ hfe
  rw [imm8_take] at hstep
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, psrldFormM_run, hdc, hstep] at hrun
  have hK := interp_psrld_memE a d m c s₀ p dp hdp hval
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun]
      have := Masked_Vector_Mem_Read_fault_rel ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg
        A aw.elems aw.elems_cases (by rw [← aw.bytes_elems]; exact hl)
      rw [← aw.bits_int] at this
      rw [Outcome.All_bind]
      exact this _
  | some i =>
    generalize hw : (BitVec.ofInt aw.bits i).lanesMap 32 (psrlLane (v.toBitVec.take 8).toNat) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all, Bool.false_eq_true, ite_false, true_and]
      rw [hw]
    · rw [hrun]
      have hm' : ((Masked_Vector_Mem_Read (aw.bits : Int) 32 false (Isa.All_Ones 64) seg ⟨64, A⟩ true).run
          (resetStep σ)).Det (⟨aw.bits, BitVec.ofInt aw.bits i⟩, resetStep σ) := by
        have hm := Masked_Vector_Mem_Read_det_rel ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg
          hseg A aw.elems aw.elems_cases i (by rw [← aw.bytes_elems]; exact hl)
        rw [← aw.bits_int] at hm
        cases aw <;> exact hm
      have ht := psrldMemTail_run aw d.base σ hinv hv _ hdst dc p.upper.toBitVec
        ((σ.zmm d.base.fin).setWidth aw.bits) (BitVec.ofInt aw.bits i) (v.toBitVec.take 8)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

theorem psrld_mem_matchesE (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.avx .W64 aw (.vpsrl .W32 (.avx d) (.mem m) (.imm8 c))) :=
  psrld_mem_matchesEA (.inr rfl) aw d m c

theorem psrld_mem_placeableE (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr) :
    Placeable (.avx .W64 aw (.vpsrl .W32 (.avx d) (.mem m) (.imm8 c))) :=
  evexImm_placeable _ c (psrldFormM aw) d.base.num [.evexMem (psrldFormM aw) m] fun val =>
    (rows_psrld_evex _ _ _ _ val (psrld_mem_shape aw d m)).trans rfl

/-- `evexImm_placeable` for rows with a `67` if `a`. -/
theorem evexImm_placeableA (i : Instr) (c : ConstExpr) (F : FormName) (n : Nat) (ps : List Place) (a : Bool)
    (hrows : ∀ val, rows i val = (match imm8Place val c with
      | some q => [evexRow F n (ps ++ [q])] | none => []).map (fun r : Row => r.withAsz a)) : Placeable i :=
  placeable_of_row i ((evexRow F n (ps ++ [.imm (leBytes 1 0)])).withAsz a) fun val hp => by
    obtain ⟨r, hr, hs⟩ := exists_row i val hp
    refine ⟨r, hr, ?_, hs⟩
    rw [hrows] at hr
    cases h : imm8Place val c with
    | none => rw [h] at hr; exact absurd hr List.not_mem_nil
    | some q =>
      rw [h, List.map_cons, List.map_nil, List.mem_singleton] at hr
      subst hr
      obtain ⟨v, -, rfl⟩ := imm8Place_some _ _ _ h
      exact ⟨rfl, rfl, rfl, Places.Like.append_left (Places.Like.append_left
        (.cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil) _) _⟩

/-- `vpsrld` with a memory operand in scope at a 32-bit address size is placeable: its EVEX row
with a `67`. -/
theorem psrld_mem_placeable32 (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr) (hm : m.inScope32 = true) :
    Placeable (.avx .W32 aw (.vpsrl .W32 (.avx d) (.mem m) (.imm8 c))) :=
  evexImm_placeableA _ c (psrldFormM aw) d.base.num [.evexMem (psrldFormM aw) m] true fun val => by
    rw [show rows (.avx .W32 aw (.vpsrl .W32 (.avx d) (.mem m) (.imm8 c))) val =
      rows32 (some m) (rows (.avx .W64 aw (.vpsrl .W32 (.avx d) (.mem m) (.imm8 c))) val) from rfl,
      rows_psrld_evex _ _ _ _ val (psrld_mem_shape aw d m)]
    unfold rows32
    rw [if_pos (by simpa [memInScope32] using hm)]
    rfl

end KrakenSDM.Spec
