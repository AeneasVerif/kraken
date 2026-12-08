module

public import KrakenSDM.Proofs.Vpaddd
import all Kraken.Mem

/-!
# `vpsrld` by an immediate

Soundness and completeness of Kraken's AVX `vpsrld dst, src, imm8` (`VEX.128/256.66.0F 72 /2 ib`) for
`xmm0` to `xmm15` and `ymm0` to `ymm15` with a register source (zmm, registers 16 to 31 and the
memory source use EVEX: `Proofs/EvexPsrld.lean`), for every constant that fits a byte. The destination is in `VEX.vvvv`.
The spec's `PSRL` loop is Kraken's `mapLanes` at any multiple of 32 bits (`Instr_PSRL_run_k`): each
dword shifts right by the immediate's low byte, to zero from 32 up (`psrlLane`). Both sides clear the
destination's bits above the vector length.
-/

@[expose] public section

namespace KrakenSDM.Spec


/-- Kraken's `vpsrld` lane function. -/
def psrlLane (c : Nat) (y : BitVec 32) : BitVec 32 := if c < 32 then y >>> c else 0#32

/-- The spec's `PSRLD` loop by an 8-bit count is Kraken's `mapLanes`, at any multiple of 32 bits. -/
theorem Instr_PSRL_run_k (σ : St) (k : Nat) (x : BitVec (k * 32)) (c : BitVec 8) :
    (Instr_PSRL 32 ((k * 32 : Nat) : Int) 8 ⟨k * 32, x⟩ ⟨8, c⟩).run σ =
      .ok (⟨k * 32, x.mapLanes 32 (psrlLane c.toNat)⟩, σ) := by
  have hk : Isa.div ((k * 32 : Nat) : Int) 32 = .ok (k : Int) := by
    simp only [Isa.div, show (0 ≤ ((k * 32 : Nat) : Int) ∧ (0 : Int) < 32) from ⟨by omega, by decide⟩]
    congr 1; push_cast; simp
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((k * 32 : Nat) : Int) = ⟨k * 32, 0#(k * 32)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  simp only [Instr_PSRL, run_bind, hk, run_lift_ok, Outcome.bind, hr, hz]
  simp only [forIn_pure_yield_M, run_pure, Outcome.bind]
  have hu : (if decide ((8 : Int) > 64) = true then Isa.Unsigned (Sliceable.slice (⟨8, c⟩ : Bits) 0 64)
      else Isa.Unsigned (⟨8, c⟩ : Bits)) = (c.toNat : Int) := rfl
  simp only [hu]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (k * 32) 32 (by decide) 32 rfl
    (fun i => Isa.Shift_Right_Logical (Sliceable.slice (⟨k * 32, x⟩ : Bits) (i * 32) 32) (c.toNat : Int)) k
  have hs : ∀ (q : Nat),
      Sliceable.slice (⟨k * 32, x⟩ : Bits) ((q : Int) * 32) 32 = ⟨32, x.extractLsb' (32 * q) 32⟩ := by
    intro q
    rw [Sliceable.slice_mk, show ((q : Int) * 32).toNat = 32 * q by omega]
    congr 1
    ext i hi; simp [Nat.add_comm]
  rw [hv]
  congr 3
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hb, BitVec.mapLanes, BitVec.ofLanes, getLsbD_laneFold (k * 32) 32 (by decide)]
  simp only [hj, decide_true, Bool.true_and, show j < 32 * k by omega, show j < 32 * (k * 32 / 32) by omega]
  rw [hs]
  simp only [Isa.Shift_Right_Logical, checked_eq, Int.toNat_natCast, BitVec.lane, psrlLane]
  split
  · rfl
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    rename_i hc
    rw [BitVec.getLsbD_of_ge _ _ (by omega), Bool.and_false]

theorem Instr_PSRL_run_128 (σ : St) (x : BitVec 128) (c : BitVec 8) :
    (Instr_PSRL 32 128 8 ⟨128, x⟩ ⟨8, c⟩).run σ = .ok (⟨128, x.mapLanes 32 (psrlLane c.toNat)⟩, σ) :=
  Instr_PSRL_run_k σ 4 x c

theorem Instr_PSRL_run_256 (σ : St) (x : BitVec 256) (c : BitVec 8) :
    (Instr_PSRL 32 256 8 ⟨256, x⟩ ⟨8, c⟩).run σ = .ok (⟨256, x.mapLanes 32 (psrlLane c.toNat)⟩, σ) :=
  Instr_PSRL_run_k σ 8 x c

theorem bits64_add_one (ip : BitVec 64) : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl

theorem vpsrld_imm_bits (x : BitVec 8) : Isa.Sign_Extend (⟨8, x⟩ : Bits) 8 = ⟨8, x⟩ := by
  simp [Isa.Sign_Extend]

theorem encode_vpsrld128 (d s : RegMm) (hd16 : d.num < 16) (hs16 : s.num < 16) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.vpsrld (.avx (.xmm d)) (.avx (.xmm s)) c)) choice val = some e) :
    ∃ v, val c = some v ∧ d.num < 16 ∧ s.num < 16 ∧ VexLayout e ∧ e.vexF.vvvv = d.num ∧ e.vexF.pp = 1 ∧
      e.form = .VPSRLD_XMMdq_XMMdq_IMMb ∧ e.fields.modrm = some (3, 2, s.num % 8) ∧ e.fields.rexB = s.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 .W128 (.vpsrld (.avx (.xmm d)) (.avx (.xmm s)) c)) val =
    vpsrldVexRows val .W128 (.avx (.xmm d)) (.avx (.xmm s)) c by
      show vpsrldRows _ _ _ _ _ = _
      simp only [vpsrldRows, vpsrldVexShape, hd16, hs16, decide_true, Bool.and_self, ite_true]] at hr
  simp only [vpsrldVexRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  simp only [hv] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;> by_cases hr8 : -128 ≤ v.toInt ∧ v.toInt < 256 <;>
    simp only [hd, hs, hr8, and_self, and_false, false_and, ite_true, ite_false, List.mem_cons, List.not_mem_nil,
      or_false] at hr
  subst hr
  have hl := vexRow_layout _ _ _ _ _ e hm rfl hd (by simp [Place.ok, hs]) rfl
    (by simp [FormName.digits, form_encoding, Place.shape, Covers]) (fun _ => by simp [Place.kind, form_encoding])
  refine ⟨v, rfl, hd, hs, hl, ?_⟩
  simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
    List.foldlM] at hm
  subst hm
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp (config := {decide := true}) [leBytes, Fields.vexBytes]
  split <;> simp

theorem vpsrld128_run (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (hsrc : Calculate_RM dc.mod dc.rm dc.context = xidx s.num)
    (hdst : dc.context.evex_v4 ++ dc.context.vvvv = xidx d.num) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (Form.VPSRLD_XMMdq_XMMdq_IMMb dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth 128).mapLanes 32 (psrlLane x.toNat)).setWidth 512) σ
        (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VPSRLD_XMMdq_XMMdq_IMMb, hip, hsrc, hdst, run_bind, run_Branch_Taken_write, run_modify,
    Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ s hs, Outcome.bind, hfetch, vpsrld_imm_bits, hpp, vpaddd_pp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, bits64_add_one, run_Next_IP_write, hvex, Logic.or_bool, Bool.true_or,
    Instr_PSRL_run_128]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    Write_XMM_run_vex _ (popStart_inv σ _ h) hv d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's `vpsrld xmm, xmm, imm8`. -/
theorem interp_vpsrld128 [Labels] (d s : RegMm) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.vpsrld (.avx (.xmm d)) (.avx (.xmm s)) c)) st p).All post ↔
      post ⟨st.setAvxReg (.xmm d)
        ((st.zmms.get (.xmm s)).mapLanes 32 (psrlLane (v.toBitVec.take 8).toNat)), p.upper⟩ := by
  rw [← interp!_of_value hv]; exact Iff.rfl

/-- Kraken's `vpsrld xmm, xmm, imm8` matches Intel's spec, for `xmm0` to `xmm15` and every constant that
fits a byte: both shift each dword right by the immediate's low byte (to zero from 32 up), and clear
bits 128 and up of the destination. -/
theorem vpsrld128_matches (d s : RegMm) (hd16 : d.num < 16) (hs16 : s.num < 16) (c : ConstExpr) :
    MatchesSDM (.avx .W64 .W128 (.vpsrld (.avx (.xmm d)) (.avx (.xmm s)) c)) := by
  refine matches_of_stepVex _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨_, _, _, _, hl, _⟩ := encode_vpsrld128 d s hd16 hs16 c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hvc, hd, hs, -, hvv, hpp, hf, hrm, hB, hdrop, h15, hle⟩ := encode_vpsrld128 d s hd16 hs16 c choice _ e he
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  have hstep := vpsrld128_run d s hd hs σ hinv hv (e.decodeV e.vexF p.lower.toBitVec σ.ds)
    (by simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        exact Calculate_RM_reg _ _ hs (by simp only [ctxV, hB]) rfl rfl)
    (by simp only [Enc.decodeV, ctxV, ctx0, hvv]; exact vvvv_xidx _ hd)
    (by simp only [Enc.decodeV, ctxV, hpp]) rfl rfl _ rfl _ hfe
  have hxs : (σ.zmm s.fin).setWidth 128 = s₀.zmms.get (.xmm s) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [imm8_take, ← hup, hxs] at hstep
  generalize hw : (s₀.zmms.get (.xmm s)).mapLanes 32 (psrlLane (v.toBitVec.take 8).toNat) = w at hstep
  have hr := vex_rel (.xmm d) w s₀ σ p.upper _ hinv hrel (w.setWidth 512)
    (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512])
    (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), vexPost d (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, FormName.run_VPSRLD_XMMdq_XMMdq_IMMb]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_vpsrld128 (hv := hvc), hw] <;> exact Iff.rfl

theorem encode_vpsrld256 (d s : RegMm) (hd16 : d.num < 16) (hs16 : s.num < 16) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W256 (.vpsrld (.avx (.ymm d)) (.avx (.ymm s)) c)) choice val = some e) :
    ∃ v, val c = some v ∧ d.num < 16 ∧ s.num < 16 ∧ VexLayout e ∧ e.vexF.vvvv = d.num ∧ e.vexF.pp = 1 ∧
      e.form = .VPSRLD_YMMqq_YMMqq_IMMb ∧ e.fields.modrm = some (3, 2, s.num % 8) ∧ e.fields.rexB = s.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 .W256 (.vpsrld (.avx (.ymm d)) (.avx (.ymm s)) c)) val =
    vpsrldVexRows val .W256 (.avx (.ymm d)) (.avx (.ymm s)) c by
      show vpsrldRows _ _ _ _ _ = _
      simp only [vpsrldRows, vpsrldVexShape, hd16, hs16, decide_true, Bool.and_self, ite_true]] at hr
  simp only [vpsrldVexRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  simp only [hv] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;> by_cases hr8 : -128 ≤ v.toInt ∧ v.toInt < 256 <;>
    simp only [hd, hs, hr8, and_self, and_false, false_and, ite_true, ite_false, List.mem_cons, List.not_mem_nil,
      or_false] at hr
  subst hr
  have hl := vexRow_layout _ _ _ _ _ e hm rfl hd (by simp [Place.ok, hs]) rfl
    (by simp [FormName.digits, form_encoding, Place.shape, Covers]) (fun _ => by simp [Place.kind, form_encoding])
  refine ⟨v, rfl, hd, hs, hl, ?_⟩
  simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
    List.foldlM] at hm
  subst hm
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp (config := {decide := true}) [leBytes, Fields.vexBytes]
  split <;> simp

theorem vpsrld256_run (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (hsrc : Calculate_RM dc.mod dc.rm dc.context = xidx s.num)
    (hdst : dc.context.evex_v4 ++ dc.context.vvvv = xidx d.num) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hl : dc.context.lock_prefix_present = false)
    (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (Form.VPSRLD_YMMqq_YMMqq_IMMb dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth 256).mapLanes 32 (psrlLane x.toNat)).setWidth 512) σ
        (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VPSRLD_YMMqq_YMMqq_IMMb, hip, hsrc, hdst, run_bind, run_Branch_Taken_write, run_modify,
    Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_YMM_run _ hτ s hs, Outcome.bind, hfetch, vpsrld_imm_bits, hpp, vpaddd_pp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, bits64_add_one, run_Next_IP_write,
    Instr_PSRL_run_256]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    Write_YMM_run _ (popStart_inv σ _ h) hv d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's `vpsrld ymm, ymm, imm8`. -/
theorem interp_vpsrld256 [Labels] (d s : RegMm) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W256 (.vpsrld (.avx (.ymm d)) (.avx (.ymm s)) c)) st p).All post ↔
      post ⟨st.setAvxReg (.ymm d)
        ((st.zmms.get (.ymm s)).mapLanes 32 (psrlLane (v.toBitVec.take 8).toNat)), p.upper⟩ := by
  rw [← interp!_of_value hv]; exact Iff.rfl

/-- Kraken's `vpsrld ymm, ymm, imm8` matches Intel's spec, for `ymm0` to `ymm15` and every constant that
fits a byte: both shift each dword right by the immediate's low byte (to zero from 32 up), and clear
bits 256 and up of the destination. -/
theorem vpsrld256_matches (d s : RegMm) (hd16 : d.num < 16) (hs16 : s.num < 16) (c : ConstExpr) :
    MatchesSDM (.avx .W64 .W256 (.vpsrld (.avx (.ymm d)) (.avx (.ymm s)) c)) := by
  refine matches_of_stepVex _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨_, _, _, _, hl, _⟩ := encode_vpsrld256 d s hd16 hs16 c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hvc, hd, hs, -, hvv, hpp, hf, hrm, hB, hdrop, h15, hle⟩ := encode_vpsrld256 d s hd16 hs16 c choice _ e he
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  have hstep := vpsrld256_run d s hd hs σ hinv hv (e.decodeV e.vexF p.lower.toBitVec σ.ds)
    (by simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        exact Calculate_RM_reg _ _ hs (by simp only [ctxV, hB]) rfl rfl)
    (by simp only [Enc.decodeV, ctxV, ctx0, hvv]; exact vvvv_xidx _ hd)
    (by simp only [Enc.decodeV, ctxV, hpp]) rfl _ rfl _ hfe
  have hxs : (σ.zmm s.fin).setWidth 256 = s₀.zmms.get (.ymm s) := by rw [RegZmms.get_ymm, hrel.zmm]
  rw [imm8_take, ← hup, hxs] at hstep
  generalize hw : (s₀.zmms.get (.ymm s)).mapLanes 32 (psrlLane (v.toBitVec.take 8).toNat) = w at hstep
  have hr := vex_rel (.ymm d) w s₀ σ p.upper _ hinv hrel (w.setWidth 512)
    (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512])
    (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), vexPost d (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, FormName.run_VPSRLD_YMMqq_YMMqq_IMMb]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_vpsrld256 (hv := hvc), hw] <;> exact Iff.rfl


/-! ## Placement -/

theorem vpsrld128_placeable (d s : RegMm) (hd16 : d.num < 16) (hs16 : s.num < 16) (c : ConstExpr) :
    Placeable (.avx .W64 .W128 (.vpsrld (.avx (.xmm d)) (.avx (.xmm s)) c)) :=
  placeable_of_row _ (vexRow .VPSRLD_XMMdq_XMMdq_IMMb d.num [.rmReg s.num false false, .imm (leBytes 1 0)])
    fun val hp => by
      obtain ⟨r, hr, hs⟩ := exists_row _ val hp
      refine ⟨r, hr, ?_, hs⟩
      rw [show rows (.avx .W64 .W128 (.vpsrld (.avx (.xmm d)) (.avx (.xmm s)) c)) val =
        vpsrldVexRows val .W128 (.avx (.xmm d)) (.avx (.xmm s)) c by
          show vpsrldRows _ _ _ _ _ = _
          simp only [vpsrldRows, vpsrldVexShape, hd16, hs16, decide_true, Bool.and_self, ite_true]] at hr
      simp only [vpsrldVexRows] at hr
      split at hr
      · split at hr
        · simp only [List.mem_singleton] at hr
          subst hr
          exact ⟨rfl, rfl, rfl, Places.Like.append_left (.cons (.inl rfl)
            (.cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil)) _⟩
        · exact absurd hr List.not_mem_nil
      · exact absurd hr List.not_mem_nil


theorem vpsrld256_placeable (d s : RegMm) (hd16 : d.num < 16) (hs16 : s.num < 16) (c : ConstExpr) :
    Placeable (.avx .W64 .W256 (.vpsrld (.avx (.ymm d)) (.avx (.ymm s)) c)) :=
  placeable_of_row _ (vexRow .VPSRLD_YMMqq_YMMqq_IMMb d.num [.rmReg s.num false false, .imm (leBytes 1 0)])
    fun val hp => by
      obtain ⟨r, hr, hs⟩ := exists_row _ val hp
      refine ⟨r, hr, ?_, hs⟩
      rw [show rows (.avx .W64 .W256 (.vpsrld (.avx (.ymm d)) (.avx (.ymm s)) c)) val =
        vpsrldVexRows val .W256 (.avx (.ymm d)) (.avx (.ymm s)) c by
          show vpsrldRows _ _ _ _ _ = _
          simp only [vpsrldRows, vpsrldVexShape, hd16, hs16, decide_true, Bool.and_self, ite_true]] at hr
      simp only [vpsrldVexRows] at hr
      split at hr
      · split at hr
        · simp only [List.mem_singleton] at hr
          subst hr
          exact ⟨rfl, rfl, rfl, Places.Like.append_left (.cons (.inl rfl)
            (.cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil)) _⟩
        · exact absurd hr List.not_mem_nil
      · exact absurd hr List.not_mem_nil

end KrakenSDM.Spec
