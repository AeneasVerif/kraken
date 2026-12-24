module

public import KrakenSDM.Proofs.EvexTern
public import KrakenSDM.Proofs.Vpaddd
public import KrakenSDM.Proofs.Vpshufb
public import KrakenSDM.Proofs.Vpermi2

open Kraken.X64

/-!
# AVX-512 `vinserti64x4` (EVEX)

Kraken's `vinserti64x4 zmm, zmm, ymm/m256, imm8` against the spec's EVEX forms
(`EVEX.512.66.0F3A.W1 3A /r ib`), for all 32 vector registers, a register or any memory operand in
scope as the 256-bit source (compressed displacement, `disp8*32`), at either address size, and any
constant that fits a byte as the immediate. Kraken never masks: the forms run with `k0`, for which the
spec's masked loop (`Instr_INSERTP_m`) computes every qword (`Instr_INSERTP_m_ones`): qwords `4·sel`
to `4·sel + 3` from the 256-bit source and the others from the first source, with `sel` bit 0 of the
immediate, as Kraken's two 256-bit lanes (`insLanes`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Kraken's `vinserti64x4` result: 256-bit lane `imm mod 2` of `a` replaced by `b`. -/
def insLanes (a : BitVec 512) (b : BitVec 256) (imm : BitVec 8) : BitVec 512 :=
  BitVec.ofLaneFn 512 256 fun i => if i == imm.toNat % 2 then b else a.lane 256 i

/-- `insLanes` is Kraken's term (`ofLanes`). -/
theorem insLanes_eq (a : BitVec 512) (b : BitVec 256) (imm : BitVec 8) :
    insLanes a b imm = BitVec.ofLanes .W512 .W256 fun ⟨i, _⟩ => if i == imm.toNat % 2 then b else a.lane 256 i :=
  (ofLanes_eq_ofLaneFn .W512 .W256 (fun ⟨i, _⟩ => if i == imm.toNat % 2 then b else a.lane 256 i) (by decide)
    (fun i => if i == imm.toNat % 2 then b else a.lane 256 i) fun ⟨_, _⟩ => rfl).symm

/-- A loop whose every iteration returns `.yield (g i b)` and leaves the state alone. -/
theorem forIn_ok {β} (σ : St) (g : Int → β → β) :
    ∀ (l : List Int) (b : β) (f : Int → β → M (ForInStep β)),
      (∀ i ∈ l, ∀ b, (f i b).run σ = .ok (.yield (g i b), σ)) →
      (forIn l b f).run σ = .ok (l.foldl (fun b i => g i b) b, σ)
  | [], b, f, _ => rfl
  | i :: l, b, f, hf => by
    rw [List.forIn_cons, run_bind, hf i (by simp) b, Outcome.bind_ok]
    exact forIn_ok σ g l (g i b) f fun j hj b => hf j (by simp [hj]) b

/-- The spec's `INSERTP` loop for `vinserti64x4` with `k0` is Kraken's `insLanes`. -/
theorem Instr_INSERTP_m_ones (σ : St) (old : Bits) (a : BitVec 512) (b : BitVec 256) (imm : BitVec 8)
    (c : Instruction_Context) (md : Bits) :
    (Instr_INSERTP_m 64 512 256 old (Isa.All_Ones 64) ⟨512, a⟩ ⟨256, b⟩ ⟨8, imm⟩ c md).run σ =
      .ok (⟨512, insLanes a b imm⟩, σ) := by
  have hd1 : Isa.div 512 64 = .ok 8 := rfl
  have hd2 : Isa.div 512 256 = .ok 2 := rfl
  have hd3 : Isa.div 256 64 = .ok 4 := rfl
  have hlog : Isa.Log2 2 = 1 := by simp [Isa.Log2]
  have hr : Isa.intRange 0 ((8 : Int) - 1) = (List.range 8).map (fun i : Nat => (0 : Int) + (i : Int)) := rfl
  simp only [Instr_INSERTP_m, run_bind, hd1, hd2, hd3, hlog, run_lift_ok, Outcome.bind_ok, hr]
  have hsel : Isa.Unsigned (Sliceable.slice (⟨8, imm⟩ : Bits) 0 1) = ((imm.toNat % 2 : Nat) : Int) := by
    simp [Isa.Unsigned, BitVec.toNat_setWidth]
  rw [hsel]
  let r : Int → Bits := fun i => if IsaEq.eq (i / 4) ((imm.toNat % 2 : Nat) : Int) then
    Sliceable.slice (⟨256, b⟩ : Bits) ((i % 4) * 64) 64 else Sliceable.slice (⟨512, a⟩ : Bits) (i * 64) 64
  have hiff : ∀ x y : Int, IsaEq.eq x y = decide (x = y) := fun _ _ => rfl
  have hrw : ∀ i, r i = ⟨64, if IsaEq.eq (i / 4) ((imm.toNat % 2 : Nat) : Int) = true then
      (b >>> (i % 4 * 64).toNat).setWidth 64 else (a >>> (i * 64).toNat).setWidth 64⟩ := by
    intro i
    by_cases hc : IsaEq.eq (i / 4) ((imm.toNat % 2 : Nat) : Int) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact (ite_eq_left_of_eq_true _ _ (eq_true hc) : r i = _)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact (ite_eq_right_of_eq_false _ _ (eq_false hc) : r i = _)
  rw [forIn_ok σ (fun i s => Isa.setSlice s (i * 64) 64 (r i))]
  · rw [List.foldl_map]
    obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold 512 64 (by decide) 64 rfl r 8
    rw [show Isa.Zero 512 = (⟨512, 0#512⟩ : Bits) from rfl, hv]
    simp only [Outcome.bind_ok, run_pure]
    congr 3
    unfold insLanes
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [hb, BitVec.ofLaneFn, getLsbD_laneFold 512 256 (by decide), hrw]
    have hm64 : j % 64 < 64 := Nat.mod_lt _ (by decide)
    have hm256 : j % 256 < 256 := Nat.mod_lt _ (by decide)
    have hc : (IsaEq.eq (((j / 64 : Nat) : Int) / 4) ((imm.toNat % 2 : Nat) : Int) = true) =
        (j / 256 = imm.toNat % 2) := by
      simp only [hiff, decide_eq_true_eq]; exact propext ⟨fun h => by omega, fun h => by omega⟩
    simp only [hc, hj, decide_true, Bool.true_and, beq_iff_eq]
    by_cases h : j / 256 = imm.toNat % 2
    · simp only [h, ite_true, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hm64, decide_true,
        Bool.true_and]
      congr 1; omega
    · simp only [h, ite_false, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.lane,
        BitVec.getLsbD_extractLsb', hm64, hm256, decide_true, Bool.true_and]
      congr 1; omega
  · intro i hi s
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hn
    have h0 : (0 : Int) + (n : Int) = ((n : Nat) : Int) := by omega
    have hk : IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) ((n : Nat) : Int) 1) (Isa.bv 1 1) = true := by
      rw [show ((1 : Int)) = ((1 : Nat) : Int) from rfl, slice_allOnes n 1 (by omega)]
      decide
    have hdv : Isa.div ((n : Nat) : Int) 4 = .ok (((n : Nat) : Int) / 4) := by
      simp only [Isa.div]; rw [ite_eq_left (by omega)]
    have hmd : Isa.mod ((n : Nat) : Int) 4 = .ok (((n : Nat) : Int) % 4) := by
      simp only [Isa.mod]; rw [ite_eq_left (by omega)]
    rw [h0]
    simp only [hk, ite_true, hdv, hmd, run_bind, run_lift_ok, Outcome.bind_ok, r]
    split <;> simp

/-- `Instr_INSERTP_m_ones` with the widths as the spec's register reads give them. -/
theorem Instr_INSERTP_m_aw (σ : St) (old : Bits) (a : BitVec AvxWidth.W512.bits) (b : BitVec AvxWidth.W256.bits)
    (imm : BitVec 8) (c : Instruction_Context) (md : Bits) :
    (Instr_INSERTP_m 64 512 256 old (Isa.All_Ones 64) ⟨AvxWidth.W512.bits, a⟩ ⟨AvxWidth.W256.bits, b⟩ ⟨8, imm⟩ c
      md).run σ = .ok (⟨AvxWidth.W512.bits, insLanes a b imm⟩, σ) :=
  Instr_INSERTP_m_ones σ old a b imm c md

/-- The spec's `EVEX.W0` check passes on `W1`. -/
theorem cond_VEX_W_0_run (σ : St) (c : Instruction_Context) (hw : c.rex_w = Isa.bv 1 1) :
    (cond_VEX_W_0 c).run σ = .ok (false, σ) :=
  condW_run true σ c hw

/-- The spec's opcode check of the `vinserti64x4` forms passes on `66`, no broadcast and `EVEX.L'L = 2`. -/
theorem ins_check (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) (hb : c.evex_b = Isa.bv 1 0)
    (hL : c.vex_LL = Isa.bv 2 2) :
    (Logic.not (Logic.and (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0)))
      (IsaEq.eq c.vex_LL (Isa.bv 2 0x2)))) = false := by
  rw [hpp, hb, hL]; decide

/-- Kraken's `vinserti64x4` on registers. -/
theorem interp_ins_rr [Labels] (d a : AvxReg .W512) (b : AvxReg .W256) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W512 (.vinserti64x4 (.avx d) (.avx a) (.avx b) c)) st p).All post ↔
      post ⟨st.setAvxReg d (insLanes (st.zmms.get a) (st.zmms.get b) (v.toBitVec.take 8)), p.upper⟩ := by
  rw [← hv, insLanes_eq]; exact Iff.rfl

/-! ## Between registers -/

/-- The register form `VINSERTI64X4_ZMMu64_MASKmskw_ZMMu64_YMMu64_IMM8_AVX512_MASK`. -/
def insFormRR : FormName := .VINSERTI64X4_ZMMu64_MASKmskw_ZMMu64_YMMu64_IMM8_AVX512_MASK

/-- The spec's register form of `vinserti64x4`. -/
def insRR (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let old := (← rdW .W512 dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW .W512 src1)
  let s2 := (← rdW .W256 src2)
  let imm8 := (← Mem_Fetch d.ip (8 : Int))
  if (Logic.not (Logic.and (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0))) (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x2)))) then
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
  let result := (← Instr_INSERTP_m 64 512 256 old k s1 s2 imm8 d.context d.mod)
  wrW .W512 dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem insFormRR_run (dc : Decode) : FormName.run insFormRR dc =
    insRR ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc :=
  (congrFun FormName.run_VINSERTI64X4_ZMMu64_MASKmskw_ZMMu64_YMMu64_IMM8_AVX512_MASK dc).trans rfl

/-- The spec's register-to-register `vinserti64x4`. -/
theorem insRR_run (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (hb2 : Isa.Unsigned src2 = (b.num : Int)) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (hL : dc.context.vex_LL = Isa.bv 2 2)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (hw : dc.context.rex_w = Isa.bv 1 1)
    (he : dc.context.evex_prefix_present = true) (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (insRR dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((insLanes ((σ.zmm a.fin).setWidth AvxWidth.W512.bits)
        ((σ.zmm b.fin).setWidth AvxWidth.W256.bits) x).setWidth 512) σ (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [step, insRR, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run .W512 _ hτ d dst hd, rdW_run .W512 _ hτ a src1 ha, rdW_run .W256 _ hτ b src2 hb2,
    Outcome.bind, haaa, Read_Mask_zero, hfetch, ins_check _ hpp hb hL]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_0_run _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [Instr_INSERTP_m_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    wrW_run .W512 _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem insFormRR_ok : PermForm insFormRR false true := ⟨by decide, rfl, rfl, rfl, rfl⟩

/-- The rows of a register `vinserti64x4`. -/
theorem rows_ins_rr (d a : AvxReg .W512) (b : AvxReg .W256) (c : ConstExpr) (val : Val) :
    rows (.avx .W64 .W512 (.vinserti64x4 (.avx d) (.avx a) (.avx b) c)) val = match imm8Place val c with
      | some q => [evexRow insFormRR a.base.num ([.reg d.base.num false false, .rmReg b.base.num false false] ++ [q])]
      | none => [] := by
  show vinserti64x4Rows val .W512 (.avx d) (.avx a) (.avx b) c = _
  simp only [vinserti64x4Rows]
  cases imm8Place val c <;> rfl

/-- What `encode` gives for a register `vinserti64x4`: `src1` in `EVEX.vvvv`, the immediate byte last. -/
theorem encode_ins_rr (d a : AvxReg .W512) (b : AvxReg .W256) (c : ConstExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx .W64 .W512 (.vinserti64x4 (.avx d) (.avx a) (.avx b) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = insFormRR ∧ EvexLayout e ∧ e.evexF.vvvv = a.base.num ∧
      e.fields.rexW = true ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length ∧ e.evexF.pp = 1 ∧ e.evexF.L = 2 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_ins_rr d a b c] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.mem_singleton] at hr
  subst hr
  have hf := insFormRR_ok
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok ha (by simp [Place.okE, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, List.cons_append, List.foldlM, Place.apply,
    Option.getD_none, Fields.finish, Fields.rex?, hf.w] at hm
  simp at hm
  subst hm
  refine ⟨v, hv, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, ?_, by simp, rfl, rfl⟩
  simp [Fields.evexBytes, leBytes]

/-- Kraken's `vinserti64x4` on registers matches Intel's spec, for all 32 registers and any constant
that fits a byte. -/
theorem ins_rr_matches (d a : AvxReg .W512) (b : AvxReg .W256) (c : ConstExpr) :
    MatchesSDM (.avx .W64 .W512 (.vinserti64x4 (.avx d) (.avx a) (.avx b) c)) := by
  refine matches_of_stepEvex _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_ins_rr d a b c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hf, -, hvv, hW, hX, hrm, hR, hB, hdrop, h15, hle, hpp, hL⟩ := encode_ins_rr d a b c choice _ e he
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := insRR_run d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context) (by subst hdc; simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ ha)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hb (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hL]) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]; rfl) (by subst hdc; rfl) _ (by subst hdc; rfl) _ hfe
  rw [imm8_take, ← hup, hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw : insLanes (s₀.zmms.get a) (s₀.zmms.get b) (v.toBitVec.take 8) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set .W512 d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, insFormRR_run, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_ins_rr (hv := hval), hw] <;> exact Iff.rfl

theorem ins_rr_placeable (d a : AvxReg .W512) (b : AvxReg .W256) (c : ConstExpr) :
    Placeable (.avx .W64 .W512 (.vinserti64x4 (.avx d) (.avx a) (.avx b) c)) :=
  evexImm_placeable _ c insFormRR a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]
    (rows_ins_rr d a b c)

/-! ## With a memory source -/

/-- The memory form `VINSERTI64X4_ZMMu64_MASKmskw_ZMMu64_MEMu64_IMM8_AVX512_MASK`. -/
def insFormM : FormName := .VINSERTI64X4_ZMMu64_MASKmskw_ZMMu64_MEMu64_IMM8_AVX512_MASK

/-- The spec's memory form of `vinserti64x4`. -/
def insMem (dst src1 : Bits) (d : Decode) : M Unit := do
  let disp8n := (← Isa.div (64 : Int) (2 : Int))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm disp8n d.ip)
  let old := (← rdW .W512 dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW .W512 src1)
  let imm8 := (← Mem_Fetch next_ip0 (8 : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if (Logic.not (Logic.and (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0))) (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x2)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_0 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Logical_Mem_Read segment effective_address ((AvxWidth.W256.bits : Nat) : Int))
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← Instr_INSERTP_m 64 512 256 old k s1 s2 imm8 d.context d.mod)
  wrW .W512 dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem insFormM_run (dc : Decode) : FormName.run insFormM dc =
    insMem ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc :=
  (congrFun FormName.run_VINSERTI64X4_ZMMu64_MASKmskw_ZMMu64_MEMu64_IMM8_AVX512_MASK dc).trans rfl

/-- What `vinserti64x4` with a memory source does after the read of `v`. -/
def insMemTail (dst old a imm : Bits) (dc : Decode) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_INSERTP_m 64 512 256 old (Isa.All_Ones 64) a v imm dc.context dc.mod
  wrW .W512 dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `vinserti64x4` with a memory source, up to the memory read. -/
theorem insMem_step (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (hL : dc.context.vex_LL = Isa.bv 2 2)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 1) (he : dc.context.evex_prefix_present = true)
    (ip addr nip upper : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) ((32 : Nat) : Int) ad dc.context md rm ip nip upper addr u)
    (hup : nip + 1#64 = upper)
    (x : BitVec 8) (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (insMem dst src1 dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((AvxWidth.W256.bits : Nat) : Int)).run (resetStep σ)).bind
          fun r => (insMemTail dst ⟨AvxWidth.W512.bits, (σ.zmm d.fin).setWidth AvxWidth.W512.bits⟩
            ⟨AvxWidth.W512.bits, (σ.zmm a.fin).setWidth AvxWidth.W512.bits⟩ ⟨8, x⟩ dc upper r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hdiv : Isa.div (64 : Int) 2 = .ok ((32 : Nat) : Int) := rfl
  have hip1 : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, insMem, has, hmod, hrm, hip, hdiv]
  simp only [run_bind, run_Branch_Taken_write, run_modify, run_lift_ok, Outcome.bind_ok]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hip1, hH, rdW_run .W512 _ hτ d dst hd, rdW_run .W512 _ hτ a src1 ha, haaa,
    Read_Mask_zero, hfetch, ins_check _ hpp hb hL]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_0_run _ _ hw,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, insMemTail]
  rfl

theorem insMemTail_run (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (o x : BitVec AvxWidth.W512.bits)
    (v : BitVec AvxWidth.W256.bits) (imm : BitVec 8) :
    (insMemTail dst ⟨AvxWidth.W512.bits, o⟩ ⟨AvxWidth.W512.bits, x⟩ ⟨8, imm⟩ dc nip ⟨AvxWidth.W256.bits, v⟩).run
      (resetStep σ) = .ok ((), vexPost d ((insLanes x v imm).setWidth 512) σ nip) := by
  simp only [insMemTail, run_bind, Outcome.bind, run_Next_IP_write]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl, Instr_INSERTP_m_aw]
  simp only [Outcome.bind]
  rw [wrW_run .W512 _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem insFormM_ok : PermForm insFormM true true ∧ insFormM.encoding.disp8n = 32 :=
  ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The rows of `vinserti64x4` with a memory source. -/
theorem rows_ins_mem (d a : AvxReg .W512) (m : AddrExpr) (c : ConstExpr) (val : Val) :
    rows (.avx .W64 .W512 (.vinserti64x4 (.avx d) (.avx a) (.mem m) c)) val = match imm8Place val c with
      | some q => [evexRow insFormM a.base.num ([.reg d.base.num false false, .evexMem insFormM m] ++ [q])]
      | none => [] := by
  show vinserti64x4Rows val .W512 (.avx d) (.avx a) (.mem m) c = _
  simp only [vinserti64x4Rows]
  cases imm8Place val c <;> rfl

/-- What `encode` gives for `vinserti64x4` with a memory source, at either address size. -/
theorem encode_ins_memA {ad : Width} (had : AddrW ad) (d a : AvxReg .W512) (m : AddrExpr) (c : ConstExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx ad .W512 (.vinserti64x4 (.avx d) (.avx a) (.mem m) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = insFormM ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧
      e.evexF.vvvv = a.base.num ∧ e.evexF.pp = 1 ∧ e.evexF.L = 2 ∧ e.fields.rexW = true ∧
    ∃ wide md rm b x tail, memFieldsN val wide 32 m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  replace hr : r ∈ (rows (.avx .W64 .W512 (.vinserti64x4 (.avx d) (.avx a) (.mem m) c)) val).map
      (·.withAsz (ad == .W32)) := by
    rcases had with rfl | rfl
    · have h32 : rows (.avx .W32 .W512 (.vinserti64x4 (.avx d) (.avx a) (.mem m) c)) val =
          rows32 (some m) (rows (.avx .W64 .W512 (.vinserti64x4 (.avx d) (.avx a) (.mem m) c)) val) := rfl
      rw [h32] at hr; unfold rows32 at hr
      split at hr
      · exact hr
      · cases hr
    · have h64 : (rows (.avx .W64 .W512 (.vinserti64x4 (.avx d) (.avx a) (.mem m) c)) val).map (·.withAsz false) =
          rows (.avx .W64 .W512 (.vinserti64x4 (.avx d) (.avx a) (.mem m) c)) val := by
        rw [rows_ins_mem d a m c]; split <;> rfl
      show r ∈ List.map (fun x : Row => x.withAsz false) _; rw [h64]; exact hr
  rw [rows_ins_mem d a m c] at hr
  generalize (ad == .W32) = asz at hr ⊢
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  obtain ⟨hf, hn⟩ := insFormM_ok
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  change ((evexRow insFormM a.base.num [.reg d.base.num false false, .evexMem insFormM m,
    .imm (leBytes 1 (v.toInt % 256).toNat)]).withAsz asz).encode val wide = some e at hm
  obtain ⟨hl, hasz⟩ := evexRow_layoutA _ _ _ _ _ asz e true hm hf.ok ha (by simp [Place.okE, Place.evexMem, hd]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Place.evexMem, Covers])
    (fun _ => by simp [Place.kind, Place.evexMem, hf.memory])
  simp only [Row.encode, Row.withAsz, evexRow, hf.digits, List.nil_append, Place.evexMem, hn] at hm
  cases hmf : memFieldsN val wide 32 m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    obtain ⟨mod', t', hmf', -, ht⟩ := memFieldsN_some val wide _ m md rm b x tail hmf
    obtain ⟨-, -, hb, -⟩ := memFields_bounds val wide m mod' rm b x t' hmf'
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?, hf.w] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨v, hv, rfl, hl, hasz, rfl, rfl, rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, hb, _,
      rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes, leBytes] <;> omega

/-- Kraken's `vinserti64x4` with a memory source: the load must succeed. -/
theorem interp_ins_mem [Labels] (ad : Width) (d a : AvxReg .W512) (m : AddrExpr) (c : ConstExpr)
    (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) {v : Int64}
    (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx ad .W512 (.vinserti64x4 (.avx d) (.avx a) (.mem m) c)) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) AvxWidth.W256.bytes = some i ∧
        post ⟨st.setAvxReg d (insLanes (st.zmms.get a) (BitVec.ofInt AvxWidth.W256.bits i) (v.toBitVec.take 8)),
          p.upper⟩ := by
  rw [← hv]
  simp only [insLanes_eq]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) AvxWidth.W256.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

/-- Kraken's `vinserti64x4` with a memory source matches Intel's spec, for all 32 registers, every
memory operand in scope and any constant that fits a byte, at either address size: both fault when
the 256 bits are not mapped, with no alignment check; otherwise both insert. -/
theorem ins_mem_matchesA {ad : Width} (had : AddrW ad) (d a : AvxReg .W512) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.avx ad .W512 (.vinserti64x4 (.avx d) (.avx a) (.mem m) c)) := by
  refine matches_of_faultEvexA _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_ins_memA had d a m c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hform, -, hasz, hvv, hpp, hL, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre,
    hbytes, h15⟩ := encode_ins_memA had d a m c choice _ e he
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
  have hdst : Isa.Unsigned ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) = (d.base.num : Int) := by
    subst hdc; simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]
  obtain ⟨seg, hseg, hstep⟩ := insMem_step d.base a.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) hdst
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ ha32) md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hL]) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hW]; rfl) (by subst hdc; rfl) _ _ _ _ (by subst hdc; rfl) hEA
    hup.symm _ hfe
  rw [imm8_take, hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, insFormM_run, hdc, hstep] at hrun
  have hK := interp_ins_mem ad d a m c s₀ p dp hdp hval
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A AvxWidth.W256.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_faultW .W256 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg
        A _ (by simp [hl])
  | some i =>
    generalize hw : insLanes (s₀.zmms.get a) (BitVec.ofInt AvxWidth.W256.bits i) (v.toBitVec.take 8) = w
    obtain ⟨hV, hk⟩ := zmms_set .W512 d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all, Bool.false_eq_true, ite_false, true_and]
      rw [hw]
    · rw [hrun]
      have hm' := Logical_Mem_Read_detW .W256 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg
        hseg A i hl
      have ht := insMemTail_run d.base σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) hdst
        dc p.upper.toBitVec (s₀.zmms.get d) (s₀.zmms.get a) (BitVec.ofInt AvxWidth.W256.bits i) (v.toBitVec.take 8)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

theorem ins_mem_placeable (d a : AvxReg .W512) (m : AddrExpr) (c : ConstExpr) :
    Placeable (.avx .W64 .W512 (.vinserti64x4 (.avx d) (.avx a) (.mem m) c)) :=
  evexImm_placeable _ c insFormM a.base.num [.reg d.base.num false false, .evexMem insFormM m]
    (rows_ins_mem d a m c)

/-! ## Every shape -/

/-- Every `vinserti64x4` shape `insProved` admits: zmm registers, and a ymm register or a memory
operand in scope as the 256-bit source. -/
theorem vinserti64x4_proved (w : AvxWidth) (dst : AvxDst .W512) (a : AvxRegOrMem .W512) (b : AvxRegOrMem .W256)
    (c : ConstExpr) (h : insProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (.vinserti64x4 dst a b c)) ∧ Placeable (.avx .W64 w (.vinserti64x4 dst a b c)) := by
  cases w <;> rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
    simp only [insProved, Bool.false_eq_true] at h
  · exact ⟨ins_rr_matches d x y c, ins_rr_placeable d x y c⟩
  · exact ⟨ins_mem_matchesA (.inr rfl) d x mb c, ins_mem_placeable d x mb c⟩

/-- `vinserti64x4` at a 32-bit address size: with a memory source in scope there (`avxMemIns?`), the
zmm row at 64 bits with a `67`; every other shape has no rows. -/
theorem vinserti64x4_32_proved (w : AvxWidth) (dst : AvxDst .W512) (a : AvxRegOrMem .W512) (b : AvxRegOrMem .W256)
    (c : ConstExpr) :
    MatchesSDM (.avx .W32 w (.vinserti64x4 dst a b c)) ∧ Placeable (.avx .W32 w (.vinserti64x4 dst a b c)) := by
  refine avx32_of_mem _ (avxMemIns? dst a b) (fun _ => rfl) fun m hm hs => ?_
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> cases hm
  cases w
  case W512 =>
    exact ⟨ins_mem_matchesA (.inl rfl) d x m c,
      placeable_of_row32 _ (.avx .W64 .W512 (.vinserti64x4 (.avx d) (.avx x) (.mem m) c)) (some m) _ (fun _ => rfl)
        rfl (fun _ => rfl) (inScope_of_avxMemIns (.avx d) (.avx x) (.mem m))
        (evexImm_row _ c insFormM x.base.num [.reg d.base.num false false, .evexMem insFormM m]
          (rows_ins_mem d x m c))⟩
  all_goals exact matches_of_no_rows _ fun val => (show rows32 (some m) [] = [] by unfold rows32; split <;> rfl)

end KrakenSDM.Spec
