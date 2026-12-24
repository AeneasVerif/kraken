module

public import KrakenSDM.Proofs.EvexPrord
public import KrakenSDM.Proofs.MaskedMemN
public import KrakenSDM.Proofs.Placeable
public import KrakenSDM.Coverage

open Kraken.X64

/-!
# AVX-512 `vprorq` (EVEX)

Kraken's `vpror .W64 dst, src, imm8` (`vprorq`) against the spec's EVEX forms
(`EVEX.128/256/512.66.0F.W1 72 /0 ib`, from the interim `interim/VPRORQ.xml`), at every
vector length and for all 32 vector registers: the destination in `EVEX.vvvv`, the source a register
or any memory operand in scope (compressed displacement, `disp8*N`), and any constant that fits a
byte as the immediate. The forms run with `k0`, for which the spec's masked loop (`Instr_PRORQ_m`)
rotates every qword (`Instr_PRORQ_m_ones`): `(src >> c) | (src << (64 - c))` with `c` the immediate
modulo 64, which is Kraken's `rotateRight` (`prorq_lane`). Both clear the destination above the
vector length; the memory forms fault only on an unmapped operand. This follows `EvexPrord.lean`
(`vprorq`), at 64-bit lanes and `EVEX.W1`.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The spec's `EVEX.W0` check (`#UD`) passes on `W1`. -/
theorem prorq_condW0_run (σ : St) (c : Instruction_Context) (hw : c.rex_w = Isa.bv 1 1) :
    (cond_VEX_W_0 c).run σ = .ok (false, σ) := by
  simp only [cond_VEX_W_0, run_pure]; rw [hw]; rfl

/-- Kraken's `vprorq` lane function. -/
theorem prorq_lane (x : BitVec 64) (c : Nat) (hc : c < 64) :
    x.rotateRight c = x >>> c ||| x <<< (64 - c) := by
  simp [BitVec.rotateRight, BitVec.rotateRightAux, Nat.mod_eq_of_lt hc]

theorem Instr_PRORQ_m_ones (σ : St) (k : Nat) (hk : k ≤ 64) (old : Bits) (x : BitVec (k * 64)) (imm : BitVec 8) :
    (Instr_PRORQ_m 64 ((k * 64 : Nat) : Int) old (Isa.All_Ones 64) ⟨k * 64, x⟩ ⟨8, imm⟩).run σ =
      .ok (⟨k * 64, x.lanesMap 64 (·.rotateRight (imm.toNat % 64))⟩, σ) := by
  have hd : Isa.div ((k * 64 : Nat) : Int) 64 = .ok (k : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((k * 64 : Nat) : Int) = ⟨k * 64, 0#(k * 64)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  have hmod : Isa.mod (Isa.Unsigned (⟨8, imm⟩ : Bits)) 64 = .ok (((imm.toNat % 64 : Nat) : Int)) := by
    rw [show Isa.Unsigned (⟨8, imm⟩ : Bits) = ((imm.toNat : Nat) : Int) from rfl]
    simp only [Isa.mod]; split
    · congr 1
    · rename_i hn; exact absurd (⟨by omega, by decide⟩ : 0 ≤ ((imm.toNat : Nat) : Int) ∧ (0 : Int) < 64) hn
  have hm : ∀ i ∈ List.range k, IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) ((0 : Int) + (i : Int)) 1)
      (Isa.bv 1 1) = true := fun i hi => by
    simp only [List.mem_range] at hi
    rw [show (0 : Int) + (i : Int) = ((i : Nat) : Int) by omega, show ((1 : Int)) = ((1 : Nat) : Int) from rfl,
      slice_allOnes i 1 (by omega)]
    decide
  simp only [Instr_PRORQ_m, run_bind, hd, hr, hz, hmod, lift_ok_bind_M]
  simp only [forIn_ite_yield_M (fun i : Nat => (0 : Int) + (i : Int))
    (fun i => IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 1)) _ _ _ _ hm, run_pure, Outcome.bind]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (k * 64) 64 (by decide) 64 rfl
    (fun i => Logic.or (Isa.Shift_Right_Logical (Sliceable.slice (⟨k * 64, x⟩ : Bits) (i * 64) 64) ((imm.toNat % 64 : Nat) : Int))
      (Isa.Shift_Left_Logical (Sliceable.slice (⟨k * 64, x⟩ : Bits) (i * 64) 64) (64 - ((imm.toNat % 64 : Nat) : Int)))) k
  have hs : ∀ (q : Nat),
      Sliceable.slice (⟨k * 64, x⟩ : Bits) ((q : Int) * 64) 64 = ⟨64, x.extractLsb' (64 * q) 64⟩ := by
    intro q
    rw [Sliceable.slice_mk, show ((q : Int) * 64).toNat = 64 * q by omega]
    congr 1
    ext i hi; simp [Nat.add_comm]
  rw [hv]
  congr 3
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hb, BitVec.lanesMap, BitVec.ofLaneFn, getLsbD_laneFold (k * 64) 64 (by decide)]
  simp only [hj, decide_true, Bool.true_and, show j < 64 * k by omega, show j < 64 * (k * 64 / 64) by omega]
  rw [hs, prorq_lane _ _ (Nat.mod_lt _ (by decide))]
  simp only [Isa.Shift_Right_Logical, Isa.Shift_Left_Logical, checked_eq, Logic.or, Bits.or, Bits.same, BitVec.lane,
    Int.toNat_natCast, BitVec.setWidth_eq]
  congr 3; omega

theorem Instr_PRORQ_m_aw (aw : AvxWidth) (σ : St) (old : Bits) (x : BitVec aw.bits) (imm : BitVec 8) :
    (Instr_PRORQ_m 64 (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨8, imm⟩).run σ =
      .ok (⟨aw.bits, x.lanesMap 64 (·.rotateRight (imm.toNat % 64))⟩, σ) := by
  cases aw
  · exact Instr_PRORQ_m_ones σ 2 (by decide) old x imm
  · exact Instr_PRORQ_m_ones σ 4 (by decide) old x imm
  · exact Instr_PRORQ_m_ones σ 8 (by decide) old x imm

/-- The register-to-register `vprorq` forms. -/
def prorqRR (aw : AvxWidth) (dst src : Bits) (d : Decode) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let src1 := (← rdW aw src)
  let imm8 := (← Mem_Fetch d.ip (8 : Int))
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_0 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write (d.ip + (1 : Int))
  let result := (← Instr_PRORQ_m 64 (aw.bits : Int) old k src1 imm8)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VPRORQ_XMM (d : Decode) : Form.VPRORQ_XMMu64_MASKmskw_XMMu64_IMM8_AVX512_MASK d =
    prorqRR .W128 (d.context.evex_v4 ++ d.context.vvvv) (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VPRORQ_YMM (d : Decode) : Form.VPRORQ_YMMu64_MASKmskw_YMMu64_IMM8_AVX512_MASK d =
    prorqRR .W256 (d.context.evex_v4 ++ d.context.vvvv) (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VPRORQ_ZMM (d : Decode) : Form.VPRORQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512_MASK d =
    prorqRR .W512 (d.context.evex_v4 ++ d.context.vvvv) (Calculate_RM d.mod d.rm d.context) d := rfl

/-- The spec's register-to-register `vprorq`. -/
theorem prorqRR_run (aw : AvxWidth) (d s : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (hs : Isa.Unsigned src = (s.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (hw : dc.context.rex_w = Isa.bv 1 1)
    (he : dc.context.evex_prefix_present = true) (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (prorqRR aw dst src dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth aw.bits).lanesMap 64 (·.rotateRight (x.toNat % 64))).setWidth 512)
        σ (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [step, prorqRR, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ s src hs, Outcome.bind, haaa,
    Read_Mask_zero, hfetch, tern_check _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, prorq_condW0_run _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [Instr_PRORQ_m_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vprorq`'s register form at vector length `aw`. -/
def prorqFormRR (aw : AvxWidth) : FormName :=
  byWidth .VPRORQ_XMMu64_MASKmskw_XMMu64_IMM8_AVX512_MASK
    .VPRORQ_YMMu64_MASKmskw_YMMu64_IMM8_AVX512_MASK .VPRORQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512_MASK aw

theorem prorqFormRR_run (aw : AvxWidth) (dc : Decode) : FormName.run (prorqFormRR aw) dc =
    prorqRR aw (dc.context.evex_v4 ++ dc.context.vvvv) (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases aw
  · exact (congrFun FormName.run_VPRORQ_XMMu64_MASKmskw_XMMu64_IMM8_AVX512_MASK dc).trans (form_VPRORQ_XMM dc)
  · exact (congrFun FormName.run_VPRORQ_YMMu64_MASKmskw_YMMu64_IMM8_AVX512_MASK dc).trans (form_VPRORQ_YMM dc)
  · exact (congrFun FormName.run_VPRORQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512_MASK dc).trans (form_VPRORQ_ZMM dc)

/-- The facts about a `vprorq` form (`/0`, `W1`) the encoder lemmas use. -/
structure ProrqForm (f : FormName) (mem : Bool) : Prop where
  ok : f.encoding.evexOk = true
  digits : f.digits = [.digit 0]
  modrm : f.encoding.modrm = some (some 0)
  memory : f.encoding.memory = mem
  w0 : (f.encoding.vex.getD { L := none, W := none, z := none }).W.getD false = true

theorem prorqFormRR_ok (aw : AvxWidth) : ProrqForm (prorqFormRR aw) false := by
  cases aw <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩

/-- What `encode` gives for `vprorq` on registers: the destination in `EVEX.vvvv`, `/0`, the
immediate byte last. -/
theorem encode_prorq_rr (aw : AvxWidth) (d s : AvxReg aw) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (.vpror .W64 (.avx d) (.avx s) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = prorqFormRR aw ∧ EvexLayout e ∧ e.evexF.vvvv = d.base.num ∧
      e.fields.rexW = true ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, 0, s.base.num % 8) ∧
      e.fields.rexB = s.base.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hrows : rows (.avx .W64 aw (.vpror .W64 (.avx d) (.avx s) c)) val =
      vprorqRows val aw (.avx d) (.avx s) c := rfl
  rw [hrows] at hr
  simp only [vprorqRows] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.mem_singleton] at hr
  subst hr
  have hf := prorqFormRR_ok aw
  have hd := RegMm.num_lt32 d.base
  have hs := RegMm.num_lt32 s.base
  change (evexRow (prorqFormRR aw) d.base.num _).encode val wide = some e at hm
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok hd (by simp [Place.okE, hs]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.cons_append, List.nil_append, List.foldlM, Place.apply,
    Option.getD_none, Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  refine ⟨v, hv, rfl, hl, rfl, rfl, rfl, rfl, rfl, by simp, ?_, by simp, by cases aw <;> rfl⟩
  simp [Fields.evexBytes, leBytes]

/-- Kraken's `vprorq` on registers. -/
theorem interp_prorq_rr [Labels] {aw : AvxWidth} (d s : AvxReg aw) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (.vpror .W64 (.avx d) (.avx s) c)) st p).All post ↔
      post ⟨st.setAvxReg d ((st.zmms.get s).lanesMap 64
        (·.rotateRight ((v.toBitVec.take 8).toNat % 64))), p.upper⟩ := by
  rw [← hv, lanesMap_eq_mapLanes .W64 _ _ (by cases aw <;> decide)]; exact Iff.rfl

/-- Kraken's `vprorq` on registers matches Intel's spec, for all 32 registers at every vector length
and any constant that fits a byte: each qword rotates right by the immediate's low byte modulo 64,
and both clear the destination above the vector length. -/
theorem prorq_rr_matches (aw : AvxWidth) (d s : AvxReg aw) (c : ConstExpr) :
    MatchesSDM (.avx .W64 aw (.vpror .W64 (.avx d) (.avx s) c)) := by
  refine matches_of_stepEvex _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_prorq_rr aw d s c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hf, -, hvv, hW, hX, hrm, hB, hdrop, h15, hle, hpp⟩ := encode_prorq_rr aw d s c choice _ e he
  have hd := RegMm.num_lt32 d.base
  have hs := RegMm.num_lt32 s.base
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := prorqRR_run aw d.base s.base σ hinv hv dc
    (dc.context.evex_v4 ++ dc.context.vvvv) (Calculate_RM dc.mod dc.rm dc.context)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ hd)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hs (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]; rfl) (by subst hdc; rfl) _ (by subst hdc; rfl) _ hfe
  rw [imm8_take, ← hup, hrel.zmm, zmms_get] at hstep
  generalize hw : (s₀.zmms.get s).lanesMap 64 (·.rotateRight ((v.toBitVec.take 8).toNat % 64)) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, prorqFormRR_run, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_prorq_rr (hv := hval), hw] <;> exact Iff.rfl

theorem prorq_rr_placeable (aw : AvxWidth) (d s : AvxReg aw) (c : ConstExpr) :
    Placeable (.avx .W64 aw (.vpror .W64 (.avx d) (.avx s) c)) :=
  evexImm_placeable _ c (prorqFormRR aw) d.base.num [.rmReg s.base.num false false] fun _ => rfl

/-- The memory `vprorq` forms. -/
def prorqMem (aw : AvxWidth) (dst : Bits) (d : Decode) : M Unit := do
  let disp8n := (← if (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) then (do pure (← Isa.div (64 : Int) (8 : Int))) else (do pure (aw.bytes : Int)))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm disp8n d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let imm8 := (← Mem_Fetch next_ip0 (8 : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_0 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let src1 := (← Masked_Vector_Mem_Read (aw.bits : Int) 64 (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) k segment effective_address (fault_suppression := true))
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← Instr_PRORQ_m 64 (aw.bits : Int) old k src1 imm8)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VPRORQ_XMM_MEM (d : Decode) : Form.VPRORQ_XMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK d =
    prorqMem .W128 (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VPRORQ_YMM_MEM (d : Decode) : Form.VPRORQ_YMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK d =
    prorqMem .W256 (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VPRORQ_ZMM_MEM (d : Decode) : Form.VPRORQ_ZMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK d =
    prorqMem .W512 (d.context.evex_v4 ++ d.context.vvvv) d := rfl

/-- What `vprorq` with a memory source does after the read of `v`. -/
def prorqMemTail (aw : AvxWidth) (dst old imm : Bits) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PRORQ_m 64 (aw.bits : Int) old (Isa.All_Ones 64) v imm
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `vprorq` with a memory source, up to the memory read. -/
theorem prorqMem_step (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 1) (he : dc.context.evex_prefix_present = true)
    (ip addr nip upper : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip upper addr u) (hup : nip + 1#64 = upper)
    (x : BitVec 8) (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (prorqMem aw dst dc)).run σ =
        ((Masked_Vector_Mem_Read (aw.bits : Int) 64 false (Isa.All_Ones 64) seg ⟨64, addr⟩ true).run (resetStep σ)).bind
          fun r => (prorqMemTail aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩ ⟨8, x⟩ upper r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hb1 : IsaEq.eq dc.context.evex_b (Isa.bv 1 1) = false := by rw [hb]; decide
  have hp1 : Logic.not (IsaEq.eq dc.context.vex_pp (Isa.bv 2 1)) = false := by rw [hpp]; decide
  have hip1 : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, prorqMem, has, hmod, hrm, hip, hb1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Bool.false_eq_true, ite_false, run_pure]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hip1, hH, rdW_run aw _ hτ d dst hd, haaa, Read_Mask_zero, hfetch, hp1]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, prorq_condW0_run _ _ hw,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, prorqMemTail]
  rfl

theorem prorqMemTail_run (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (nip : BitVec 64) (x v : BitVec aw.bits) (imm : BitVec 8) :
    (prorqMemTail aw dst ⟨aw.bits, x⟩ ⟨8, imm⟩ nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((v.lanesMap 64 (·.rotateRight (imm.toNat % 64))).setWidth 512) σ nip) := by
  simp only [prorqMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_PRORQ_m_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vprorq`'s memory form at vector length `aw`. -/
def prorqFormM (aw : AvxWidth) : FormName :=
  byWidth .VPRORQ_XMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK
    .VPRORQ_YMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK .VPRORQ_ZMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK aw

theorem prorqFormM_ok (aw : AvxWidth) : ProrqForm (prorqFormM aw) true ∧ (prorqFormM aw).encoding.disp8n = aw.bytes := by
  cases aw <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem prorqFormM_run (aw : AvxWidth) (dc : Decode) : FormName.run (prorqFormM aw) dc =
    prorqMem aw (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases aw
  · exact (congrFun FormName.run_VPRORQ_XMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK dc).trans (form_VPRORQ_XMM_MEM dc)
  · exact (congrFun FormName.run_VPRORQ_YMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK dc).trans (form_VPRORQ_YMM_MEM dc)
  · exact (congrFun FormName.run_VPRORQ_ZMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK dc).trans (form_VPRORQ_ZMM_MEM dc)

/-- What `encode` gives for `vprorq` with a memory source. -/
theorem encode_prorq_memA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx ad aw (.vpror .W64 (.avx d) (.mem m) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = prorqFormM aw ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧ e.evexF.vvvv = d.base.num ∧ e.evexF.pp = 1 ∧
      e.fields.rexW = true ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, 0, rm) ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  replace hr : r ∈ (vprorqRows val aw (.avx d) (.mem m) c).map (·.withAsz (ad == .W32)) := by
    rcases had with rfl | rfl
    · have h32 : rows (.avx .W32 aw (.vpror .W64 (.avx d) (.mem m) c)) val = rows32 (some m) (vprorqRows val aw (.avx d) (.mem m) c) := rfl
      rw [h32] at hr; unfold rows32 at hr
      split at hr
      · exact hr
      · cases hr
    · have h64 : (vprorqRows val aw (.avx d) (.mem m) c).map (·.withAsz false) = vprorqRows val aw (.avx d) (.mem m) c := by
        simp only [vprorqRows]; split <;> rfl
      show r ∈ List.map (fun x : Row => x.withAsz false) _; rw [h64]; exact hr
  generalize (ad == .W32) = asz at hr ⊢
  simp only [vprorqRows] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  obtain ⟨hf, hn⟩ := prorqFormM_ok aw
  have hd := RegMm.num_lt32 d.base
  change ((evexRow (prorqFormM aw) d.base.num [.evexMem (prorqFormM aw) m,
    .imm (leBytes 1 (v.toInt % 256).toNat)]).withAsz asz).encode val wide = some e at hm
  obtain ⟨hl, hasz⟩ := evexRow_layoutA _ _ _ _ _ asz e true hm hf.ok hd (by simp [Place.okE, Place.evexMem]) rfl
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
    refine ⟨v, hv, rfl, hl, hasz, rfl, by cases aw <;> rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, hb, _,
      rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes, leBytes] <;> omega

/-- Kraken's `vprorq` with a memory source: the load must succeed. -/
theorem interp_prorq_mem [Labels] (ad : Width) {aw : AvxWidth} (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (.vpror .W64 (.avx d) (.mem m) c)) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d ((BitVec.ofInt aw.bits i).lanesMap 64
          (·.rotateRight ((v.toBitVec.take 8).toNat % 64))), p.upper⟩ := by
  rw [← hv]
  simp only [lanesMap_eq_mapLanes64]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

/-- Kraken's `vprorq` with a memory source matches Intel's spec, for all 32 registers, every vector
length, every memory operand in scope and any constant that fits a byte: both fault when the vector
is not mapped, with no alignment check; otherwise both rotate each qword right. -/
theorem prorq_mem_matchesA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.avx ad aw (.vpror .W64 (.avx d) (.mem m) c)) := by
  refine matches_of_faultEvexA _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_prorq_memA had aw d m c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hform, -, hasz, hvv, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_prorq_memA had aw d m c choice _ e he
  have hd32 := RegMm.num_lt32 d.base
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) ad had pre _
    hbytes h15
  rw [hpre] at hEA
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  generalize hdc : e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc at hEA
  have hdst : Isa.Unsigned (dc.context.evex_v4 ++ dc.context.vvvv) = (d.base.num : Int) := by
    subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ hd32
  obtain ⟨seg, hseg, hstep⟩ := prorqMem_step aw d.base σ hinv hv dc
    (dc.context.evex_v4 ++ dc.context.vvvv) hdst md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hW]; rfl) (by subst hdc; rfl) _ _ _ _ (by subst hdc; rfl) hEA
    hup.symm _ hfe
  rw [imm8_take] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, prorqFormM_run, hdc, hstep] at hrun
  have hK := interp_prorq_mem ad d m c s₀ p dp hdp hval
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun]
      have := Masked_Vector_Mem_ReadN_fault_rel aw 64 (by decide) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv)
        (Rel_resetStep _ σ hrel) seg hseg A hl
      rw [Outcome.All_bind]
      exact this _
  | some i =>
    generalize hw : (BitVec.ofInt aw.bits i).lanesMap 64 (·.rotateRight ((v.toBitVec.take 8).toNat % 64)) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all, Bool.false_eq_true, ite_false, true_and]
      rw [hw]
    · rw [hrun]
      have hm' : ((Masked_Vector_Mem_Read (aw.bits : Int) 64 false (Isa.All_Ones 64) seg ⟨64, A⟩ true).run
          (resetStep σ)).Det (⟨aw.bits, BitVec.ofInt aw.bits i⟩, resetStep σ) := by
        exact Masked_Vector_Mem_ReadN_det_rel aw 64 (by decide) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv)
          (Rel_resetStep _ _ hrel) seg hseg A i hl
      have ht := prorqMemTail_run aw d.base σ hinv hv _ hdst p.upper.toBitVec
        ((σ.zmm d.base.fin).setWidth aw.bits) (BitVec.ofInt aw.bits i) (v.toBitVec.take 8)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

theorem prorq_mem_matches (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.avx .W64 aw (.vpror .W64 (.avx d) (.mem m) c)) :=
  prorq_mem_matchesA (.inr rfl) aw d m c


theorem prorq_mem_placeable (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr) :
    Placeable (.avx .W64 aw (.vpror .W64 (.avx d) (.mem m) c)) :=
  evexImm_placeable _ c (prorqFormM aw) d.base.num [.evexMem (prorqFormM aw) m] fun _ => rfl

/-- Every EVEX `vprorq` shape `prordProved` admits, at every vector length. -/
theorem prorq_proved (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : ConstExpr)
    (h : prordProved w dst src = true) :
    MatchesSDM (.avx .W64 w (.vpror .W64 dst src c)) ∧ Placeable (.avx .W64 w (.vpror .W64 dst src c)) := by
  rcases dst with d | md <;> rcases src with s | ms <;> simp only [prordProved, Bool.false_eq_true] at h
  · exact ⟨prorq_rr_matches w d s c, prorq_rr_placeable w d s c⟩
  · exact ⟨prorq_mem_matches w d ms c, prorq_mem_placeable w d ms c⟩

/-- `vprorq` at a 32-bit address size: from a memory source in scope there, the EVEX row at 64 bits
with a `67`; otherwise none. -/
theorem prorq32_proved (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) (c : ConstExpr) :
    MatchesSDM (.avx .W32 w (.vpror .W64 dst src c)) ∧ Placeable (.avx .W32 w (.vpror .W64 dst src c)) := by
  refine avx32_of_mem _ (avxMem? dst src) (fun _ => rfl) fun m hm hs => ?_
  rcases dst with d | md <;> rcases src with s | ms <;> cases hm
  · exact ⟨prorq_mem_matchesA (.inl rfl) w d m c,
      placeable_of_row32 _ (.avx .W64 w (.vpror .W64 (.avx d) (.mem m) c)) (some m) _ (fun _ => rfl) rfl
        (fun _ => by cases w <;> rfl) (inScope_of_avxMem32 (.avx d) (.mem m))
        (evexImm_row _ c (prorqFormM w) d.base.num [.evexMem (prorqFormM w) m] fun _ => rfl)⟩
  · exact avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl

end KrakenSDM.Spec
