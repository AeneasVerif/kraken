module

public import KrakenSDM.Proofs.Vmovd
public import KrakenSDM.Proofs.Sse
import all Kraken.Mem

/-!
# `vpaddd`

Soundness and completeness of Kraken's AVX `vpaddd` (`VEX.128/256.66.0F FE /r`) for `xmm0` to `xmm15`
and `ymm0` to `ymm15`: the first source in `VEX.vvvv`, the second a register or any memory operand in
scope. The spec's `PADD` loop is Kraken's `packedBinOp` at any multiple of 32 bits (`Instr_PADD_run_k`,
through `getLsbD_packedBinOp` and `getLsbD_sliceFold`). Both sides clear the destination's bits above
the vector length; neither checks alignment, both fault on an unmapped memory operand.
The shapes VEX does not reach (zmm, registers 16 to 31) use EVEX: `Proofs/EvexPaddd.lean`.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Kraken's `packedBinOp` on a width that is a multiple of the lane width, bit by bit: lane `j / c`
of the result is `op` on lane `j / c` of the operands. -/
theorem getLsbD_packedBinOp (c : Nat) (hc : 0 < c) (op : BitVec c → BitVec c → BitVec c) :
    ∀ (k w : Nat) (_ : w = c * k) (a b : BitVec w) (j : Nat),
      (BitVec.packedBinOp c op a b).getLsbD j =
        (decide (j < w) && (op (a.extractLsb' (c * (j / c)) c) (b.extractLsb' (c * (j / c)) c)).getLsbD (j % c))
  | 0, w, hw, a, b, j => by
    subst hw
    simp only [Nat.mul_zero, Nat.not_lt_zero, decide_false, Bool.false_and]
    exact BitVec.getLsbD_of_ge _ _ (Nat.zero_le _)
  | k + 1, w, hw, a, b, j => by
    rw [BitVec.packedBinOp]
    simp only [show ¬ (c = 0 ∨ w < c) by subst hw; rw [Nat.mul_succ]; omega, dite_false]
    have ih := getLsbD_packedBinOp c hc op k (w - c) (by subst hw; rw [Nat.mul_succ]; omega)
      (a.drop c) (b.drop c)
    have hap : ∀ {m n} (u : BitVec m) (v : BitVec n), u.append v = u ++ v := fun _ _ => rfl
    simp only [hap, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, ih]
    by_cases hj : j < c
    · simp [hj, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, BitVec.take, show j < w by subst hw; rw [Nat.mul_succ]; omega]
    · obtain ⟨q, r, hr, rfl, hq, hm⟩ := divmod_split c hc j
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h; omega
        · exact h
      have e1 : (c * q + r - c) / c = q - 1 := by
        rw [show c * q + r - c = c * (q - 1) + r by rw [Nat.mul_sub, Nat.mul_one]; have := Nat.mul_le_mul_left c hq0; omega]
        rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hr, Nat.add_zero]
      have e2 : (c * q + r - c) % c = r := by
        rw [show c * q + r - c = c * (q - 1) + r by rw [Nat.mul_sub, Nat.mul_one]; have := Nat.mul_le_mul_left c hq0; omega]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simp only [hj, ite_false, e1, e2, hq, hm]
      by_cases hw' : c * q + r < w
      · have h1 : c * q + r - c < w - c := by omega
        simp only [h1, hw', decide_true, Bool.true_and]
        have e3 : c + c * (q - 1) = c * q := by
          rw [Nat.mul_sub, Nat.mul_one]; have := Nat.mul_le_mul_left c hq0; omega
        have e4 : c * q + c ≤ w := by
          have hqk : q < k + 1 := Nat.lt_of_mul_lt_mul_left (a := c) (by subst hw; omega)
          have := Nat.mul_le_mul_left c (show q + 1 ≤ k + 1 by omega)
          subst hw; rw [Nat.mul_add, Nat.mul_one] at this; exact this
        congr 2 <;> ext i hi <;> simp [BitVec.drop, BitVec.getLsbD_extractLsb', ← Nat.add_assoc, e3] <;> omega
      · simp [hw', show ¬ c * q + r - c < w - c by omega]

/-- The spec's `PADDD` loop is Kraken's `packedBinOp`, at any width that is a multiple of 32. -/
theorem Instr_PADD_run_k (σ : St) (k : Nat) (x y : BitVec (k * 32)) :
    (Instr_PADD 32 ((k * 32 : Nat) : Int) ⟨k * 32, x⟩ ⟨k * 32, y⟩).run σ =
      .ok (⟨k * 32, BitVec.packedBinOp 32 (· + ·) x y⟩, σ) := by
  have hk : Isa.div ((k * 32 : Nat) : Int) 32 = .ok (k : Int) := by
    simp only [Isa.div, show (0 ≤ ((k * 32 : Nat) : Int) ∧ (0 : Int) < 32) from ⟨by omega, by decide⟩]
    congr 1; push_cast; simp
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((k * 32 : Nat) : Int) = ⟨k * 32, 0#(k * 32)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  simp only [Instr_PADD, run_bind, hk, run_lift_ok, Outcome.bind, hr, hz]
  simp only [forIn_pure_yield_M, run_pure, Outcome.bind]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (k * 32) 32 (by decide) 32 rfl
    (fun i => Sliceable.slice (⟨k * 32, x⟩ : Bits) (i * 32) 32 + Sliceable.slice (⟨k * 32, y⟩ : Bits) (i * 32) 32) k
  have hs : ∀ (z : BitVec (k * 32)) (q : Nat),
      Sliceable.slice (⟨k * 32, z⟩ : Bits) ((q : Int) * 32) 32 = ⟨32, z.extractLsb' (32 * q) 32⟩ := by
    intro z q
    rw [Sliceable.slice_mk, show ((q : Int) * 32).toNat = 32 * q by omega]
    congr 1
    ext i hi; simp [Nat.add_comm]
  rw [hv]
  congr 3
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hb, getLsbD_packedBinOp 32 (by decide) _ k _ (Nat.mul_comm _ _)]
  simp only [hj, decide_true, Bool.true_and, show j < 32 * k by omega]
  rw [hs x, hs y, Bits.add_mk]
  rfl

/-- The register `VEX.vvvv` names, as the spec forms read it (`EVEX.V'` is 0 under VEX). -/
theorem vvvv_xidx (n : Nat) (hn : n < 16) : Isa.bv 1 0 ++ Isa.bv 4 n = xidx n := by
  revert n; decide

theorem vpaddd_pp : Logic.not (IsaEq.eq (Isa.bv 2 1) (Isa.bv 2 0x1)) = false := by decide

/-! ## `vpaddd xmm, xmm, xmm` -/

theorem encode_vpaddd_rr128 (d a b : RegMm) (h16 : d.num < 16 ∧ a.num < 16 ∧ b.num < 16) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.vpaddd (.avx (.xmm d)) (.avx (.xmm a)) (.avx (.xmm b)))) choice val = some e) :
    d.num < 16 ∧ a.num < 16 ∧ b.num < 16 ∧ e.bytes.length = e.ipOffset ∧ VexLayout e ∧ e.vexF.vvvv = a.num ∧
      e.vexF.pp = 1 ∧ e.form = .VPADDD_XMMdq_XMMdq_XMMdq ∧ e.fields.modrm = some (3, d.num % 8, b.num % 8) ∧
      e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b.num / 8 := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 .W128 (.vpaddd (.avx (.xmm d)) (.avx (.xmm a)) (.avx (.xmm b)))) val =
    vpadddVexRows .W128 (.avx (.xmm d)) (.avx (.xmm a)) (.avx (.xmm b)) by
      show vpadddRows _ _ _ _ = _; simp only [vpadddRows, vpadddVexRows, h16, and_self, ite_true]] at hr
  by_cases hd : d.num < 16 <;> by_cases ha : a.num < 16 <;> by_cases hb : b.num < 16 <;>
    simp only [vpadddVexRows, hd, ha, hb, and_self, and_true, and_false, ite_true, ite_false,
      List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  have hl := vexRow_layout _ _ _ _ _ e hm rfl ha (by simp [Place.ok, hd, hb]) rfl trivial (fun _ => rfl)
  simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
    List.foldlM] at hm
  subst hm
  refine ⟨hd, ha, hb, ?_, hl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [Fields.vexBytes]

theorem vpaddd_rr128_run (d a b : RegMm) (hd : d.num < 16) (ha : a.num < 16) (hb : b.num < 16) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (dc : Decode)
    (h1 : dc.context.evex_v4 ++ dc.context.vvvv = xidx a.num) (h2 : Calculate_RM dc.mod dc.rm dc.context = xidx b.num)
    (hreg : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (Form.VPADDD_XMMdq_XMMdq_XMMdq dc)).run σ =
      .ok ((), vexPost d ((BitVec.packedBinOp 32 (· + ·) ((σ.zmm a.fin).setWidth 128)
        ((σ.zmm b.fin).setWidth 128)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VPADDD_XMMdq_XMMdq_XMMdq, hip, h1, h2, hreg, run_bind, run_Branch_Taken_write, run_modify,
    Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ a ha, Read_XMM_run _ hτ b hb, Outcome.bind, hpp, vpaddd_pp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, hvex, Logic.or_bool, Bool.true_or, Instr_PADD_run]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Write_XMM_run_vex _ (popStart_inv σ _ h) hv d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem interp_vpaddd_rr128 [Labels] (d a b : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.vpaddd (.avx (.xmm d)) (.avx (.xmm a)) (.avx (.xmm b)))) st p).All post ↔
      post ⟨st.setAvxReg (.xmm d)
        (BitVec.packedBinOp 32 (· + ·) (st.zmms.get (.xmm a)) (st.zmms.get (.xmm b))), p.upper⟩ :=
  Iff.rfl

/-- Kraken's `vpaddd xmm, xmm, xmm` matches Intel's spec, for `xmm0` to `xmm15`: both add the four
dword lanes, and clear bits 128 and up of the destination. -/
theorem vpaddd_rr128_matches (d a b : RegMm) (h16 : d.num < 16 ∧ a.num < 16 ∧ b.num < 16) :
    MatchesSDM (.avx .W64 .W128 (.vpaddd (.avx (.xmm d)) (.avx (.xmm a)) (.avx (.xmm b)))) := by
  refine matches_of_stepVex _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_vpaddd_rr128 d a b h16 choice _ e he).2.2.2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hd, ha, hb, hlen, -, hvv, hpp, hf, hrm, hR, hB⟩ := encode_vpaddd_rr128 d a b h16 choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := vex_rel (.xmm d) (BitVec.packedBinOp 32 (· + ·) (s₀.zmms.get (.xmm a)) (s₀.zmms.get (.xmm b)))
    s₀ σ p.upper _ hinv hrel
    ((BitVec.packedBinOp 32 (· + ·) ((σ.zmm a.fin).setWidth 128) ((σ.zmm b.fin).setWidth 128)).setWidth 512)
    (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512, RegZmms.get_xmm, hrel.zmm])
    (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
  have hrun : Sdm.runAtV e p.lower.toBitVec σ =
      .ok ((), vexPost d ((BitVec.packedBinOp 32 (· + ·) ((σ.zmm a.fin).setWidth 128)
        ((σ.zmm b.fin).setWidth 128)).setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, FormName.run_VPADDD_XMMdq_XMMdq_XMMdq]
    refine vpaddd_rr128_run d a b hd ha hb σ hinv hv _ ?_ ?_ ?_ (by simp only [Enc.decodeV, ctxV, hpp]) rfl rfl _
      (by rw [← hu]; rfl)
    · simp only [Enc.decodeV, ctxV, ctx0, hvv]; exact vvvv_xidx _ ha
    · simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
      exact Calculate_RM_reg _ _ hb (by simp only [ctxV, hB]) rfl rfl
    · simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_vpaddd_rr128 d a b s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), _)

/-! ## `vpaddd ymm, ymm, ymm` -/

theorem encode_vpaddd_rr256 (d a b : RegMm) (h16 : d.num < 16 ∧ a.num < 16 ∧ b.num < 16) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W256 (.vpaddd (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)))) choice val = some e) :
    d.num < 16 ∧ a.num < 16 ∧ b.num < 16 ∧ e.bytes.length = e.ipOffset ∧ VexLayout e ∧ e.vexF.vvvv = a.num ∧
      e.vexF.pp = 1 ∧ e.form = .VPADDD_YMMqq_YMMqq_YMMqq ∧ e.fields.modrm = some (3, d.num % 8, b.num % 8) ∧
      e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b.num / 8 := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 .W256 (.vpaddd (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)))) val =
    vpadddVexRows .W256 (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)) by
      show vpadddRows _ _ _ _ = _; simp only [vpadddRows, vpadddVexRows, h16, and_self, ite_true]] at hr
  by_cases hd : d.num < 16 <;> by_cases ha : a.num < 16 <;> by_cases hb : b.num < 16 <;>
    simp only [vpadddVexRows, hd, ha, hb, and_self, and_true, and_false, ite_true, ite_false,
      List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  have hl := vexRow_layout _ _ _ _ _ e hm rfl ha (by simp [Place.ok, hd, hb]) rfl trivial (fun _ => rfl)
  simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
    List.foldlM] at hm
  subst hm
  refine ⟨hd, ha, hb, ?_, hl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [Fields.vexBytes]

theorem vpaddd_rr256_run (d a b : RegMm) (hd : d.num < 16) (ha : a.num < 16) (hb : b.num < 16) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (dc : Decode)
    (h1 : dc.context.evex_v4 ++ dc.context.vvvv = xidx a.num) (h2 : Calculate_RM dc.mod dc.rm dc.context = xidx b.num)
    (hreg : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hl : dc.context.lock_prefix_present = false)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (Form.VPADDD_YMMqq_YMMqq_YMMqq dc)).run σ =
      .ok ((), vexPost d ((BitVec.packedBinOp 32 (· + ·) ((σ.zmm a.fin).setWidth 256)
        ((σ.zmm b.fin).setWidth 256)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VPADDD_YMMqq_YMMqq_YMMqq, hip, h1, h2, hreg, run_bind, run_Branch_Taken_write, run_modify,
    Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_YMM_run _ hτ a ha, Read_YMM_run _ hτ b hb, Outcome.bind, hpp, vpaddd_pp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [show (256 : Int) = ((8 * 32 : Nat) : Int) from rfl, Instr_PADD_run_k _ 8]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Write_YMM_run _ (popStart_inv σ _ h) hv d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem interp_vpaddd_rr256 [Labels] (d a b : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W256 (.vpaddd (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)))) st p).All post ↔
      post ⟨st.setAvxReg (.ymm d)
        (BitVec.packedBinOp 32 (· + ·) (st.zmms.get (.ymm a)) (st.zmms.get (.ymm b))), p.upper⟩ :=
  Iff.rfl

/-- Kraken's `vpaddd ymm, ymm, ymm` matches Intel's spec, for `ymm0` to `ymm15`: both add the eight
dword lanes, and clear bits 256 and up of the destination. -/
theorem vpaddd_rr256_matches (d a b : RegMm) (h16 : d.num < 16 ∧ a.num < 16 ∧ b.num < 16) :
    MatchesSDM (.avx .W64 .W256 (.vpaddd (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)))) := by
  refine matches_of_stepVex _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_vpaddd_rr256 d a b h16 choice _ e he).2.2.2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hd, ha, hb, hlen, -, hvv, hpp, hf, hrm, hR, hB⟩ := encode_vpaddd_rr256 d a b h16 choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := vex_rel (.ymm d) (BitVec.packedBinOp 32 (· + ·) (s₀.zmms.get (.ymm a)) (s₀.zmms.get (.ymm b)))
    s₀ σ p.upper _ hinv hrel
    ((BitVec.packedBinOp 32 (· + ·) ((σ.zmm a.fin).setWidth 256) ((σ.zmm b.fin).setWidth 256)).setWidth 512)
    (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512, RegZmms.get_ymm, hrel.zmm])
    (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
  have hrun : Sdm.runAtV e p.lower.toBitVec σ =
      .ok ((), vexPost d ((BitVec.packedBinOp 32 (· + ·) ((σ.zmm a.fin).setWidth 256)
        ((σ.zmm b.fin).setWidth 256)).setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, FormName.run_VPADDD_YMMqq_YMMqq_YMMqq]
    refine vpaddd_rr256_run d a b hd ha hb σ hinv hv _ ?_ ?_ ?_ (by simp only [Enc.decodeV, ctxV, hpp]) rfl _
      (by rw [← hu]; rfl)
    · simp only [Enc.decodeV, ctxV, ctx0, hvv]; exact vvvv_xidx _ ha
    · simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
      exact Calculate_RM_reg _ _ hb (by simp only [ctxV, hB]) rfl rfl
    · simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_vpaddd_rr256 d a b s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), _)

/-! ## `vpaddd xmm, xmm, m128` -/

/-- An `n`-byte read with the spec's default alignment, for the sizes of the VEX operands (16 and 32
bytes), where Kraken's load succeeds. -/
theorem Logical_Mem_Read_detN (n : Nat) (hn : n = 16 ∨ n = 32) (st : MachineState) (σ : St) (h : Inv σ)
    (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (i : Int)
    (hload : Mem.loadInt st.data.dmem a n = some i) :
    ((Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8)).run σ).Det (⟨8 * n, BitVec.ofInt (8 * n) i⟩, σ) := by
  have hn0 : 0 < n := by omega
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a n hn0 i hload
  rw [← hr.mem] at hload
  exact Logical_Mem_Read_det_sz σ h seg hseg a n hn0 (by rcases hn with rfl | rfl <;> decide) .Memory_Read
    (by decide) i hload hl0 hln

theorem Logical_Mem_Read_faultN (n : Nat) (hn0 : 0 < n) (st : MachineState) (σ : St) (h : Inv σ)
    (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (P : Bits × St → Prop)
    (hQ : ¬ ∃ i, Mem.loadInt st.data.dmem a n = some i) :
    ¬ ((Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8)).run σ).All P := by
  cases hl : Mem.loadInt st.data.dmem a n with
  | some i => exact absurd ⟨i, hl⟩ hQ
  | none => exact Logical_Mem_Read_fault σ h seg hseg a n hn0 _ (hr.mem ▸ hl) P

theorem rows_vpaddd_m128 (d a : RegMm) (hd : d.num < 16) (ha : a.num < 16) (m : AddrExpr) (val : Val) :
    rows (.avx .W64 .W128 (.vpaddd (.avx (.xmm d)) (.avx (.xmm a)) (.mem m))) val =
      if d.num < 16 ∧ a.num < 16 then [vexRow .VPADDD_XMMdq_XMMdq_MEMdq a.num [.reg d.num false false, .rmMem m]]
      else [] := by
  rw [if_pos ⟨hd, ha⟩]; show vpadddRows _ _ _ _ = _; simp only [vpadddRows, vpadddVexRows, hd, ha, and_self, ite_true]

/-- What the encoder gives for `vpaddd` with a memory operand: `d` in `ModRM.reg`, `a` in `VEX.vvvv`. -/
theorem encode_vpaddd_m (i : Instr) (f : FormName) (d a : RegMm) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (hrows : rows i val = if d.num < 16 ∧ a.num < 16 then [vexRow f a.num [.reg d.num false false, .rmMem m]] else [])
    (hdig : f.digits = []) (hok : f.encoding.vexOk = true) (hmod : f.encoding.modrm = some none)
    (hmem : f.encoding.memory = true) (hpf : ppOf f.encoding.mandatoryPrefix = 1) (he : encode i choice val = some e) :
    d.num < 16 ∧ a.num < 16 ∧ e.form = f ∧ VexLayout e ∧ e.vexF.vvvv = a.num ∧ e.vexF.pp = 1 ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨rw', hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [hrows] at hr
  by_cases hd : d.num < 16 <;> by_cases ha : a.num < 16 <;>
    simp only [hd, ha, and_self, and_false, false_and, ite_true, ite_false, List.mem_cons, List.not_mem_nil,
      or_false] at hr
  subst hr
  have hl := vexRow_layout _ _ _ _ _ e hm hok ha (by simp [Place.ok, hd]) rfl
    (by simp [hdig, hmod, Place.shape, Covers]) (fun _ => by simp [Place.kind, hmem])
  simp only [Row.encode, vexRow, hdig, List.nil_append] at hm
  cases hmf : memFields val wide m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    have ht := (memFields_tail val wide m md rm b x tail hmf).1
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨hd, ha, rfl, hl, rfl, hpf, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, _, rfl, by simp, ?_⟩
    unfold Fields.vexBytes
    split <;> simp <;> omega

/-- `encode_vpaddd_m` for an instruction whose rows are the one VEX row with a `67` if `asz`. -/
theorem encode_vpaddd_mA (i : Instr) (f : FormName) (d a : RegMm) (hd : d.num < 16) (ha : a.num < 16) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc) (asz : Bool)
    (hrows : ∀ q ∈ rows i val, q = (vexRow f a.num [.reg d.num false false, .rmMem m]).withAsz asz)
    (hdig : f.digits = []) (hok : f.encoding.vexOk = true) (hmod : f.encoding.modrm = some none)
    (hmem : f.encoding.memory = true) (hpf : ppOf f.encoding.mandatoryPrefix = 1) (he : encode i choice val = some e) :
    e.form = f ∧ VexLayoutA e ∧ e.fields.asz = asz ∧ e.vexF.vvvv = a.num ∧ e.vexF.pp = 1 ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨rw', hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain rfl := hrows rw' hr
  obtain ⟨hl, hasz⟩ := vexRow_layoutA _ _ _ _ _ asz e hm hok ha (by simp [Place.ok, hd]) rfl
    (by simp [hdig, hmod, Place.shape, Covers]) (fun _ => by simp [Place.kind, hmem])
  simp only [Row.encode, Row.withAsz, vexRow, hdig, List.nil_append] at hm
  cases hmf : memFields val wide m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    have ht := (memFields_tail val wide m md rm b x tail hmf).1
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨rfl, hl, hasz, rfl, hpf, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, _, rfl, by simp, ?_⟩
    unfold Fields.vexBytes Fields.aszBytes
    split <;> split <;> simp <;> omega

/-- What `vpaddd xmm, xmm, m128` does after the read. -/
def vpadddTail128 (d : RegMm) (nip : BitVec 64) (x v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PADD 32 128 x v
  Write_XMM (xidx d.num) r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem vpadddTail128_run (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ) (nip : BitVec 64)
    (x : BitVec 128) (v : BitVec (8 * 16)) :
    (vpadddTail128 d nip ⟨128, x⟩ ⟨8 * 16, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((BitVec.packedBinOp 32 (· + ·) x v).setWidth 512) σ nip) := by
  simp only [vpadddTail128, run_bind, Outcome.bind, run_Next_IP_write]
  rw [Instr_PADD_run]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Write_XMM_run_vex _ (popStart_inv σ _ h) hv d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's `vpaddd xmm, xmm, m128`, up to the memory read. -/
theorem VPADDD_M128_step (d a : RegMm) (ha : a.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {aw : Width}
    (has : dc.address_size = aw.bits) (h1 : dc.context.evex_v4 ++ dc.context.vvvv = xidx a.num)
    (hdr : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.VPADDD_XMMdq_XMMdq_MEMdq dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128).run (resetStep σ)).bind fun r =>
          (vpadddTail128 d nip ⟨128, (σ.zmm a.fin).setWidth 128⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VPADDD_XMMdq_XMMdq_MEMdq, has, hmod, hrm, hip, hdr, h1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ a ha, hpp, vpaddd_pp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, hvex, Logic.or_bool, Bool.true_or, Outcome.bind_assoc, vpadddTail128]
  rfl

/-- Kraken's `vpaddd xmm, xmm, m128`: the load must succeed, at any alignment. -/
theorem interp_vpaddd_m128 [Labels] (aw : Width) (d a : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.value p = some dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.vpaddd (.avx (.xmm d)) (.avx (.xmm a)) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxReg (.xmm d) (BitVec.packedBinOp 32 (· + ·) (st.zmms.get (.xmm a)) (BitVec.ofInt 128 i)),
          p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
  | none => simp [Effects.All]
  | some i => simp; rfl

/-- The rows of `vpaddd xmm, xmm, m` at address size `aw`: its VEX row, with a `67` at 32 bits. -/
theorem vpaddd_m128_rowsA {aw : Width} (haw : AddrW aw) (d a : RegMm) (hd : d.num < 16) (ha : a.num < 16) (m : AddrExpr)
    (val : Val) : ∀ q ∈ rows (.avx aw .W128 (.vpaddd (.avx (.xmm d)) (.avx (.xmm a)) (.mem m))) val,
      q = (vexRow .VPADDD_XMMdq_XMMdq_MEMdq a.num [.reg d.num false false, .rmMem m]).withAsz (aw == .W32) := by
  intro q hq
  rcases haw with rfl | rfl
  · have hr : rows (.avx .W32 .W128 (.vpaddd (.avx (.xmm d)) (.avx (.xmm a)) (.mem m))) val =
        rows32 (some m) [vexRow .VPADDD_XMMdq_XMMdq_MEMdq a.num [.reg d.num false false, .rmMem m]] := by
      show rows32 (some m) (vpadddRows _ _ _ _) = _
      simp only [vpadddRows, vpadddVexRows, hd, ha, and_self, ite_true]
    rw [hr] at hq; unfold rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [rows_vpaddd_m128 d a hd ha m, if_pos ⟨hd, ha⟩, List.mem_singleton] at hq
    rw [hq]; rfl

/-- Kraken's `vpaddd xmm, xmm, m128` matches Intel's spec, for `xmm0` to `xmm15` and every memory operand
in scope: neither checks alignment, both fault when the address is unmapped, and both add the four
dword lanes and clear bits 128 and up of the destination. -/
theorem vpaddd_m128_matchesA {aw : Width} (haw : AddrW aw) (d a : RegMm) (hd : d.num < 16) (ha : a.num < 16)
    (m : AddrExpr) : MatchesSDM (.avx aw .W128 (.vpaddd (.avx (.xmm d)) (.avx (.xmm a)) (.mem m))) := by
  refine matches_of_faultVexA _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_vpaddd_mA _ _ d a hd ha m choice _ e _ (vpaddd_m128_rowsA haw d a hd ha m _) rfl rfl rfl
      rfl rfl he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vpaddd_mA _ _ d a hd ha m choice _ e _ (vpaddd_m128_rowsA haw d a hd ha m _) rfl rfl rfl rfl rfl he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) aw haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := VPADDD_M128_step d a ha σ hinv hv (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some]) (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvv]; exact vvvv_xidx _ ha)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hpp]) rfl rfl _ _ _ rfl hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm a.fin).setWidth 128 = s₀.zmms.get (.xmm a) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128).run (resetStep σ)).bind fun r =>
        (vpadddTail128 d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm a)⟩ r.1).run r.2 := by
    simp only [Sdm.runAtVA, hform, FormName.run_VPADDD_XMMdq_XMMdq_MEMdq]; exact hstep
  have hK := interp_vpaddd_m128 aw d a m s₀ p dp hdp
  rw [hA] at hK
  have hfault : ∀ P, ¬ (∃ i, Mem.loadInt s₀.dmem A 16 = some i) →
      ¬ (Sdm.runAtVA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Read_faultN 16 (by decide) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel)
      seg hseg A _ hQ
  cases hl : Mem.loadInt s₀.dmem A 16 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    have hr := vex_rel (.xmm d) (BitVec.packedBinOp 32 (· + ·) (s₀.zmms.get (.xmm a)) (BitVec.ofInt 128 i)) s₀ σ
      p.upper _ hinv hrel ((BitVec.packedBinOp 32 (· + ·) (s₀.zmms.get (.xmm a)) (BitVec.ofInt 128 i)).setWidth 512)
      (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512])
      (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
    refine ⟨True, false, fun _ => vexPost d ((BitVec.packedBinOp 32 (· + ·) (s₀.zmms.get (.xmm a))
        (BitVec.ofInt 128 i)).setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg (.xmm d) (BitVec.packedBinOp 32 (· + ·) (s₀.zmms.get (.xmm a)) (BitVec.ofInt 128 i)),
        p.upper⟩, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · have hdet := (Logical_Mem_Read_detN 16 (by decide) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv)
        (Rel_resetStep _ σ hrel) seg hseg A i hl).bind_det
        (f := fun r => (vpadddTail128 d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm a)⟩ r.1).run r.2)
        (b := ((), vexPost d ((BitVec.packedBinOp 32 (· + ·) (s₀.zmms.get (.xmm a))
          (BitVec.ofInt 128 i)).setWidth 512) σ p.upper.toBitVec))
        (by rw [vpadddTail128_run d hd σ hinv hv _ _ _]; rfl)
      rw [hrun]
      exact hdet.all P

theorem vpaddd_m128_matches (d a : RegMm) (hd : d.num < 16) (ha : a.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx .W64 .W128 (.vpaddd (.avx (.xmm d)) (.avx (.xmm a)) (.mem m))) :=
  vpaddd_m128_matchesA (.inr rfl) d a hd ha m

theorem rows_vpaddd_m256 (d a : RegMm) (hd : d.num < 16) (ha : a.num < 16) (m : AddrExpr) (val : Val) :
    rows (.avx .W64 .W256 (.vpaddd (.avx (.ymm d)) (.avx (.ymm a)) (.mem m))) val =
      if d.num < 16 ∧ a.num < 16 then [vexRow .VPADDD_YMMqq_YMMqq_MEMqq a.num [.reg d.num false false, .rmMem m]]
      else [] := by
  rw [if_pos ⟨hd, ha⟩]; show vpadddRows _ _ _ _ = _; simp only [vpadddRows, vpadddVexRows, hd, ha, and_self, ite_true]

/-- What `vpaddd xmm, xmm, m256` does after the read. -/
def vpadddTail256 (d : RegMm) (nip : BitVec 64) (x v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PADD 32 256 x v
  Write_YMM (xidx d.num) r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem vpadddTail256_run (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ) (nip : BitVec 64)
    (x : BitVec 256) (v : BitVec (8 * 32)) :
    (vpadddTail256 d nip ⟨256, x⟩ ⟨8 * 32, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((BitVec.packedBinOp 32 (· + ·) x v).setWidth 512) σ nip) := by
  simp only [vpadddTail256, run_bind, Outcome.bind, run_Next_IP_write]
  rw [show (256 : Int) = ((8 * 32 : Nat) : Int) from rfl, Instr_PADD_run_k _ 8]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Write_YMM_run _ (popStart_inv σ _ h) hv d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's `vpaddd xmm, xmm, m256`, up to the memory read. -/
theorem VPADDD_M256_step (d a : RegMm) (ha : a.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {aw : Width}
    (has : dc.address_size = aw.bits) (h1 : dc.context.evex_v4 ++ dc.context.vvvv = xidx a.num)
    (hdr : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hl : dc.context.lock_prefix_present = false)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.VPADDD_YMMqq_YMMqq_MEMqq dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 256).run (resetStep σ)).bind fun r =>
          (vpadddTail256 d nip ⟨256, (σ.zmm a.fin).setWidth 256⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VPADDD_YMMqq_YMMqq_MEMqq, has, hmod, hrm, hip, hdr, h1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_YMM_run _ hτ a ha, hpp, vpaddd_pp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, Outcome.bind_assoc, vpadddTail256]
  rfl

/-- Kraken's `vpaddd xmm, xmm, m256`: the load must succeed, at any alignment. -/
theorem interp_vpaddd_m256 [Labels] (aw : Width) (d a : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.value p = some dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W256 (.vpaddd (.avx (.ymm d)) (.avx (.ymm a)) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 32 = some i ∧
        post ⟨st.setAvxReg (.ymm d) (BitVec.packedBinOp 32 (· + ·) (st.zmms.get (.ymm a)) (BitVec.ofInt 256 i)),
          p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 32 with
  | none => simp [Effects.All]
  | some i => simp; rfl

/-- The rows of `vpaddd ymm, ymm, m` at address size `aw`: its VEX row, with a `67` at 32 bits. -/
theorem vpaddd_m256_rowsA {aw : Width} (haw : AddrW aw) (d a : RegMm) (hd : d.num < 16) (ha : a.num < 16) (m : AddrExpr)
    (val : Val) : ∀ q ∈ rows (.avx aw .W256 (.vpaddd (.avx (.ymm d)) (.avx (.ymm a)) (.mem m))) val,
      q = (vexRow .VPADDD_YMMqq_YMMqq_MEMqq a.num [.reg d.num false false, .rmMem m]).withAsz (aw == .W32) := by
  intro q hq
  rcases haw with rfl | rfl
  · have hr : rows (.avx .W32 .W256 (.vpaddd (.avx (.ymm d)) (.avx (.ymm a)) (.mem m))) val =
        rows32 (some m) [vexRow .VPADDD_YMMqq_YMMqq_MEMqq a.num [.reg d.num false false, .rmMem m]] := by
      show rows32 (some m) (vpadddRows _ _ _ _) = _
      simp only [vpadddRows, vpadddVexRows, hd, ha, and_self, ite_true]
    rw [hr] at hq; unfold rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [rows_vpaddd_m256 d a hd ha m, if_pos ⟨hd, ha⟩, List.mem_singleton] at hq
    rw [hq]; rfl

/-- Kraken's `vpaddd xmm, xmm, m256` matches Intel's spec, for `ymm0` to `ymm15` and every memory operand
in scope: neither checks alignment, both fault when the address is unmapped, and both add the eight
dword lanes and clear bits 256 and up of the destination. -/
theorem vpaddd_m256_matchesA {aw : Width} (haw : AddrW aw) (d a : RegMm) (hd : d.num < 16) (ha : a.num < 16)
    (m : AddrExpr) : MatchesSDM (.avx aw .W256 (.vpaddd (.avx (.ymm d)) (.avx (.ymm a)) (.mem m))) := by
  refine matches_of_faultVexA _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_vpaddd_mA _ _ d a hd ha m choice _ e _ (vpaddd_m256_rowsA haw d a hd ha m _) rfl rfl rfl
      rfl rfl he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vpaddd_mA _ _ d a hd ha m choice _ e _ (vpaddd_m256_rowsA haw d a hd ha m _) rfl rfl rfl rfl rfl he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) aw haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := VPADDD_M256_step d a ha σ hinv hv (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some]) (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvv]; exact vvvv_xidx _ ha)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hpp]) rfl _ _ _ rfl hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm a.fin).setWidth 256 = s₀.zmms.get (.ymm a) := by rw [RegZmms.get_ymm, hrel.zmm]
  rw [hx] at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 256).run (resetStep σ)).bind fun r =>
        (vpadddTail256 d p.upper.toBitVec ⟨256, s₀.zmms.get (.ymm a)⟩ r.1).run r.2 := by
    simp only [Sdm.runAtVA, hform, FormName.run_VPADDD_YMMqq_YMMqq_MEMqq]; exact hstep
  have hK := interp_vpaddd_m256 aw d a m s₀ p dp hdp
  rw [hA] at hK
  have hfault : ∀ P, ¬ (∃ i, Mem.loadInt s₀.dmem A 32 = some i) →
      ¬ (Sdm.runAtVA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Read_faultN 32 (by decide) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel)
      seg hseg A _ hQ
  cases hl : Mem.loadInt s₀.dmem A 32 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    have hr := vex_rel (.ymm d) (BitVec.packedBinOp 32 (· + ·) (s₀.zmms.get (.ymm a)) (BitVec.ofInt 256 i)) s₀ σ
      p.upper _ hinv hrel ((BitVec.packedBinOp 32 (· + ·) (s₀.zmms.get (.ymm a)) (BitVec.ofInt 256 i)).setWidth 512)
      (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512])
      (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
    refine ⟨True, false, fun _ => vexPost d ((BitVec.packedBinOp 32 (· + ·) (s₀.zmms.get (.ymm a))
        (BitVec.ofInt 256 i)).setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg (.ymm d) (BitVec.packedBinOp 32 (· + ·) (s₀.zmms.get (.ymm a)) (BitVec.ofInt 256 i)),
        p.upper⟩, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · have hdet := (Logical_Mem_Read_detN 32 (by decide) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv)
        (Rel_resetStep _ σ hrel) seg hseg A i hl).bind_det
        (f := fun r => (vpadddTail256 d p.upper.toBitVec ⟨256, s₀.zmms.get (.ymm a)⟩ r.1).run r.2)
        (b := ((), vexPost d ((BitVec.packedBinOp 32 (· + ·) (s₀.zmms.get (.ymm a))
          (BitVec.ofInt 256 i)).setWidth 512) σ p.upper.toBitVec))
        (by rw [vpadddTail256_run d hd σ hinv hv _ _ _]; rfl)
      rw [hrun]
      exact hdet.all P

theorem vpaddd_m256_matches (d a : RegMm) (hd : d.num < 16) (ha : a.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx .W64 .W256 (.vpaddd (.avx (.ymm d)) (.avx (.ymm a)) (.mem m))) :=
  vpaddd_m256_matchesA (.inr rfl) d a hd ha m

/-! ## Placement -/

theorem vpaddd_rr128_placeable (d a b : RegMm) (hd : d.num < 16) (ha : a.num < 16) (hb : b.num < 16) :
    Placeable (.avx .W64 .W128 (.vpaddd (.avx (.xmm d)) (.avx (.xmm a)) (.avx (.xmm b)))) :=
  placeable_of_one_row _ (vexRow .VPADDD_XMMdq_XMMdq_XMMdq a.num [.reg d.num false false, .rmReg b.num false false])
    fun _ => by
      show vpadddRows .W128 (.avx (.xmm d)) (.avx (.xmm a)) (.avx (.xmm b)) = _
      simp [vpadddRows, vpadddVexRows, hd, ha, hb]

theorem vpaddd_rr256_placeable (d a b : RegMm) (hd : d.num < 16) (ha : a.num < 16) (hb : b.num < 16) :
    Placeable (.avx .W64 .W256 (.vpaddd (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)))) :=
  placeable_of_one_row _ (vexRow .VPADDD_YMMqq_YMMqq_YMMqq a.num [.reg d.num false false, .rmReg b.num false false])
    fun _ => by
      show vpadddRows .W256 (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)) = _
      simp [vpadddRows, vpadddVexRows, hd, ha, hb]

theorem vpaddd_m128_placeable (d a : RegMm) (hd : d.num < 16) (ha : a.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (.vpaddd (.avx (.xmm d)) (.avx (.xmm a)) (.mem m))) :=
  placeable_of_one_row _ (vexRow .VPADDD_XMMdq_XMMdq_MEMdq a.num [.reg d.num false false, .rmMem m]) fun _ => by
    simp [rows_vpaddd_m128 d a hd ha, hd, ha]

theorem vpaddd_m256_placeable (d a : RegMm) (hd : d.num < 16) (ha : a.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W256 (.vpaddd (.avx (.ymm d)) (.avx (.ymm a)) (.mem m))) :=
  placeable_of_one_row _ (vexRow .VPADDD_YMMqq_YMMqq_MEMqq a.num [.reg d.num false false, .rmMem m]) fun _ => by
    simp [rows_vpaddd_m256 d a hd ha, hd, ha]

end KrakenSDM.Spec
