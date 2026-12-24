module

public import KrakenSDM.Proofs.EvexTern
public import KrakenSDM.Proofs.Vpaddd

open Kraken.X64

/-!
# AVX-512 `vpaddd` (EVEX)

Kraken's `vpaddd dst, src1, src2` against the spec's EVEX forms (`EVEX.128/256/512.66.0F.W0 FE /r`)
in the shapes VEX does not reach (zmm, or a register from 16 to 31; `vpadddRows`): `src1` in
`EVEX.vvvv`, `src2` a register or any memory operand in scope (compressed displacement, `disp8*N`).
Kraken never masks: the forms run with `k0`, for which the spec's masked loop (`Instr_PADD_m`) is
the unmasked one (`Instr_PADD_m_ones`), which is Kraken's `lanesBinOp` (`Instr_PADD_run_k`), and
the masked memory read behaves like Kraken's single read of the whole vector
(`Proofs/MaskedMem.lean`). Both clear the destination above the vector length.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- With `k0` (all lanes selected) the spec's masked `PADD` loop is the unmasked one. -/
theorem Instr_PADD_m_ones (σ : St) (k : Nat) (hk : k ≤ 64) (old x y : Bits) (c : Instruction_Context) (md : Bits) :
    (Instr_PADD_m 32 ((k * 32 : Nat) : Int) old (Isa.All_Ones 64) x y c md).run σ =
      (Instr_PADD 32 ((k * 32 : Nat) : Int) x y).run σ := by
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
  simp only [Instr_PADD_m, Instr_PADD, run_bind, hd, run_lift_ok, Outcome.bind, hr, forIn_pure_yield_M]
  simp only [forIn_ite_yield_M (fun i : Nat => (0 : Int) + (i : Int))
    (fun i => IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 1)) _ _ _ _ hm]

theorem Instr_PADD_m_aw (aw : AvxWidth) (σ : St) (old : Bits) (x y : BitVec aw.bits) (c : Instruction_Context)
    (md : Bits) :
    (Instr_PADD_m 32 (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ c md).run σ =
      .ok (⟨aw.bits, BitVec.lanesBinOp 32 (· + ·) x y⟩, σ) := by
  cases aw
  · exact (Instr_PADD_m_ones σ 4 (by decide) old _ _ c md).trans (Instr_PADD_run_k σ 4 x y)
  · exact (Instr_PADD_m_ones σ 8 (by decide) old _ _ c md).trans (Instr_PADD_run_k σ 8 x y)
  · exact (Instr_PADD_m_ones σ 16 (by decide) old _ _ c md).trans (Instr_PADD_run_k σ 16 x y)

/-- The EVEX `vpaddd` shapes are those without a VEX row. -/
theorem vpaddd_rows_evex (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val)
    (h : vpadddVexRows aw dst a b = []) : rows (.avx .W64 aw (.vpadd .W32 dst a b)) val = vpadddEvexRows aw dst a b := by
  show vpadddRows aw dst a b = _
  rw [vpadddRows, h]
  try rfl

/-- The EVEX `vpaddd` memory shapes at address size `ad`: the EVEX row, with a `67` at 32 bits. -/
theorem vpaddd_rows_evexA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (val : Val)
    (h : vpadddVexRows aw (.avx d) (.avx a) (.mem m) = []) (q : Row)
    (hq : q ∈ rows (.avx ad aw (.vpadd .W32 (.avx d) (.avx a) (.mem m))) val) :
    q ∈ (vpadddEvexRows aw (.avx d) (.avx a) (.mem m)).map (·.withAsz (ad == .W32)) := by
  rcases had with rfl | rfl
  · have hr : rows (.avx .W32 aw (.vpadd .W32 (.avx d) (.avx a) (.mem m))) val =
        rows32 (some m) (vpadddEvexRows aw (.avx d) (.avx a) (.mem m)) := by
      show rows32 (some m) (vpadddRows aw _ _ _) = _
      rw [vpadddRows, h]
      try rfl
    rw [hr] at hq; unfold rows32 at hq
    split at hq
    · exact hq
    · cases hq
  · rw [vpaddd_rows_evex _ _ _ _ _ h] at hq
    simp only [vpadddEvexRows, List.mem_singleton, List.map_cons, List.map_nil] at hq ⊢
    rw [hq]; rfl

/-! ## Between registers -/

/-- The register-to-register EVEX `vpaddd` forms. -/
def evexPaddRR (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let s2 := (← rdW aw src2)
  if (Logic.not (Logic.and (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0))) (IsaEq.eq d.context.rex_w (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_1 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_PADD_m 32 (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem paddd_check (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) (hb : c.evex_b = Isa.bv 1 0)
    (hw : c.rex_w = Isa.bv 1 0) :
    (Logic.not (Logic.and (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0)))
      (IsaEq.eq c.rex_w (Isa.bv 1 0x0)))) = false := by
  rw [hpp, hb, hw]; decide

/-- The spec's register-to-register EVEX `vpaddd`. -/
theorem evexPaddRR_run (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (hb2 : Isa.Unsigned src2 = (b.num : Int)) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (hw : dc.context.rex_w = Isa.bv 1 0)
    (he : dc.context.evex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (evexPaddRR aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((BitVec.lanesBinOp 32 (· + ·) ((σ.zmm a.fin).setWidth aw.bits)
        ((σ.zmm b.fin).setWidth aw.bits)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, evexPaddRR, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb2, Outcome.bind, haaa,
    Read_Mask_zero, paddd_check _ hpp hb hw]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_1_run _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [Instr_PADD_m_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vpaddd`'s EVEX register form at vector length `aw`. -/
def padddFormRR (aw : AvxWidth) : FormName :=
  byWidth .VPADDD_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK .VPADDD_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK
    .VPADDD_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK aw

theorem padddFormRR_ok (aw : AvxWidth) : EvexMovForm (padddFormRR aw) false := by
  cases aw <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩

theorem padddFormRR_run (aw : AvxWidth) (dc : Decode) : FormName.run (padddFormRR aw) dc =
    evexPaddRR aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases aw
  · exact (congrFun FormName.run_VPADDD_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDD_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDD_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK dc).trans rfl

/-- What `encode` gives for an EVEX `vpaddd` on registers: `src1` in `EVEX.vvvv`. -/
theorem encode_paddd_rrE (aw : AvxWidth) (d a b : AvxReg aw)
    (hE : vpadddVexRows aw (.avx d) (.avx a) (.avx b) = []) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (.vpadd .W32 (.avx d) (.avx a) (.avx b))) choice val = some e) :
    e.form = padddFormRR aw ∧ EvexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.evexF.vvvv = a.base.num ∧
      e.fields.rexW = false ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [vpaddd_rows_evex _ _ _ _ _ hE] at hr
  simp only [vpadddEvexRows, List.mem_singleton] at hr
  subst hr
  have hf := padddFormRR_ok aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  change (evexRow (padddFormRR aw) a.base.num _).encode val wide = some e at hm
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok ha (by simp [Place.okE, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, by cases aw <;> rfl⟩

/-- Kraken's `vpaddd` on registers. -/
theorem interp_vpaddd_rrE [Labels] {aw : AvxWidth} (d a b : AvxReg aw) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (.vpadd .W32 (.avx d) (.avx a) (.avx b))) st p).All post ↔
      post ⟨st.setAvxReg d (BitVec.lanesBinOp 32 (· + ·) (st.zmms.get a) (st.zmms.get b)), p.upper⟩ := by
  rw [lanesBinOp_eq_packedBinOp32]; exact Iff.rfl

/-- Kraken's `vpaddd` on registers matches Intel's spec in the shapes it encodes with EVEX (zmm, or a
register from 16 to 31): both add the dword lanes and clear the destination above the vector length. -/
theorem paddd_rr_matchesE (aw : AvxWidth) (d a b : AvxReg aw) (hE : vpadddVexRows aw (.avx d) (.avx a) (.avx b) = []) :
    MatchesSDM (.avx .W64 aw (.vpadd .W32 (.avx d) (.avx a) (.avx b))) := by
  refine matches_of_stepEvex _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_paddd_rrE aw d a b hE choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hW, hX, hrm, hR, hB, hpp⟩ := encode_paddd_rrE aw d a b hE choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := evexPaddRR_run aw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context) (by subst hdc; simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ ha)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hb (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]; rfl) (by subst hdc; rfl) p.upper.toBitVec
    (by subst hdc; rw [← hu]; rfl)
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw : BitVec.lanesBinOp 32 (· + ·) (s₀.zmms.get a) (s₀.zmms.get b) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, padddFormRR_run, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_vpaddd_rrE, hw]; try exact Iff.rfl

/-! ## With a memory source -/

/-- The EVEX `vpaddd` forms with the second source from memory. -/
def evexPaddMem (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let disp8n := (← if (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) then (do pure (← Isa.div (32 : Int) (8 : Int))) else (do pure (aw.bytes : Int)))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm disp8n d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.rex_w (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_1 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Masked_Vector_Mem_Read (aw.bits : Int) 32 (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) k segment effective_address (fault_suppression := true))
  Next_IP_write next_ip0
  let result := (← Instr_PADD_m 32 (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- What EVEX `vpaddd` with a memory source does after the read of `v`. -/
def evexPaddMemTail (aw : AvxWidth) (dst old a : Bits) (dc : Decode) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PADD_m 32 (aw.bits : Int) old (Isa.All_Ones 64) a v dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's EVEX `vpaddd` with a memory source, up to the memory read. -/
theorem evexPaddMem_step (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width} (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 0) (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (evexPaddMem aw dst src1 dc)).run σ =
        ((Masked_Vector_Mem_Read (aw.bits : Int) 32 false (Isa.All_Ones 64) seg ⟨64, addr⟩ true).run (resetStep σ)).bind
          fun r => (evexPaddMemTail aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hb1 : IsaEq.eq dc.context.evex_b (Isa.bv 1 1) = false := by rw [hb]; decide
  have hp1 : Logic.not (Logic.and (IsaEq.eq dc.context.vex_pp (Isa.bv 2 1)) (IsaEq.eq dc.context.rex_w (Isa.bv 1 0)))
      = false := by rw [hpp, hw]; decide
  simp only [step, evexPaddMem, has, hmod, hrm, hip, hb1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Bool.false_eq_true, ite_false, run_pure]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, haaa, Read_Mask_zero, hp1]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_1_run _ _ hw,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, evexPaddMemTail]
  rfl

theorem evexPaddMemTail_run (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (old : Bits) (x v : BitVec aw.bits) :
    (evexPaddMemTail aw dst old ⟨aw.bits, x⟩ dc nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((BitVec.lanesBinOp 32 (· + ·) x v).setWidth 512) σ nip) := by
  simp only [evexPaddMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_PADD_m_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vpaddd`'s EVEX memory form at vector length `aw`. -/
def padddFormM (aw : AvxWidth) : FormName :=
  byWidth .VPADDD_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK .VPADDD_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK
    .VPADDD_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK aw

theorem padddFormM_ok (aw : AvxWidth) : EvexMovForm (padddFormM aw) true ∧ (padddFormM aw).encoding.disp8n = aw.bytes := by
  cases aw <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem padddFormM_run (aw : AvxWidth) (dc : Decode) : FormName.run (padddFormM aw) dc =
    evexPaddMem aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases aw
  · exact (congrFun FormName.run_VPADDD_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDD_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDD_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK dc).trans rfl

/-- What `encode` gives for an EVEX `vpaddd` with a memory source, at address size `ad` (a `67` at 32
bits). -/
theorem encode_paddd_memEA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (hE : vpadddVexRows aw (.avx d) (.avx a) (.mem m) = []) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx ad aw (.vpadd .W32 (.avx d) (.avx a) (.mem m))) choice val = some e) :
    e.form = padddFormM aw ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧ e.evexF.vvvv = a.base.num ∧
    e.evexF.pp = 1 ∧ e.fields.rexW = false ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr' := vpaddd_rows_evexA had aw d a m val hE r hr
  generalize (ad == .W32) = asz at hr' ⊢
  simp only [vpadddEvexRows, List.map_cons, List.map_nil, List.mem_singleton] at hr'
  subst hr'
  obtain ⟨hf, hn⟩ := padddFormM_ok aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  change ((evexRow (padddFormM aw) a.base.num [.reg d.base.num false false, .evexMem (padddFormM aw) m]).withAsz
    asz).encode val wide = some e at hm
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
    refine ⟨rfl, hl, hasz, rfl, by cases aw <;> rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, hb, _,
      rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes] <;> omega

/-- Kraken's `vpaddd` with a memory source: the load must succeed. -/
theorem interp_vpaddd_memE [Labels] (ad : Width) {aw : AvxWidth} (d a : AvxReg aw) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (.vpadd .W32 (.avx d) (.avx a) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d (BitVec.lanesBinOp 32 (· + ·) (st.zmms.get a) (BitVec.ofInt aw.bits i)), p.upper⟩ := by
  simp only [lanesBinOp_eq_packedBinOp32]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp; rfl

/-- Kraken's `vpaddd` with a memory source matches Intel's spec in the shapes it encodes with EVEX
(zmm, or a register from 16 to 31), for every memory operand in scope: both fault when the vector is
not mapped, with no alignment check; otherwise both add the dword lanes. -/
theorem paddd_mem_matchesEA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (hE : vpadddVexRows aw (.avx d) (.avx a) (.mem m) = []) :
    MatchesSDM (.avx ad aw (.vpadd .W32 (.avx d) (.avx a) (.mem m))) := by
  refine matches_of_faultEvexA _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_paddd_memEA had aw d a m hE choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_paddd_memEA had aw d a m hE choice _ e he
  have ha32 := RegMm.num_lt32 a.base
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) ad had pre []
    hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  generalize hdc : e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc at hEA
  have hdst : Isa.Unsigned ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) = (d.base.num : Int) := by
    subst hdc; simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]
  obtain ⟨seg, hseg, hstep⟩ := evexPaddMem_step aw d.base a.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) hdst
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ ha32) md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hW]; rfl) (by subst hdc; rfl) _ _ _ (by subst hdc; rfl) hEA
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, padddFormM_run, hdc, hstep] at hrun
  have hK := interp_vpaddd_memE ad d a m s₀ p dp hdp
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
    generalize hw : BitVec.lanesBinOp 32 (· + ·) (s₀.zmms.get a) (BitVec.ofInt aw.bits i) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw]
    · rw [hrun]
      have hm' : ((Masked_Vector_Mem_Read (aw.bits : Int) 32 false (Isa.All_Ones 64) seg ⟨64, A⟩ true).run
          (resetStep σ)).Det (⟨aw.bits, BitVec.ofInt aw.bits i⟩, resetStep σ) := by
        have hm := Masked_Vector_Mem_Read_det_rel ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg
          hseg A aw.elems aw.elems_cases i (by rw [← aw.bytes_elems]; exact hl)
        rw [← aw.bits_int] at hm
        cases aw <;> exact hm
      have ht := evexPaddMemTail_run aw d.base σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) hdst
        dc p.upper.toBitVec ⟨aw.bits, s₀.zmms.get d⟩ (s₀.zmms.get a) (BitVec.ofInt aw.bits i)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

theorem paddd_mem_matchesE (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (hE : vpadddVexRows aw (.avx d) (.avx a) (.mem m) = []) :
    MatchesSDM (.avx .W64 aw (.vpadd .W32 (.avx d) (.avx a) (.mem m))) :=
  paddd_mem_matchesEA (.inr rfl) aw d a m hE

/-! ## Placement -/

theorem paddd_rr_placeableE (aw : AvxWidth) (d a b : AvxReg aw)
    (hE : vpadddVexRows aw (.avx d) (.avx a) (.avx b) = []) :
    Placeable (.avx .W64 aw (.vpadd .W32 (.avx d) (.avx a) (.avx b))) :=
  placeable_of_one_row _ (evexRow (padddFormRR aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false])
    fun val => vpaddd_rows_evex _ _ _ _ val hE

theorem paddd_mem_placeableE (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (hE : vpadddVexRows aw (.avx d) (.avx a) (.mem m) = []) :
    Placeable (.avx .W64 aw (.vpadd .W32 (.avx d) (.avx a) (.mem m))) :=
  placeable_of_one_row _ (evexRow (padddFormM aw) a.base.num [.reg d.base.num false false, .evexMem (padddFormM aw) m])
    fun val => vpaddd_rows_evex _ _ _ _ val hE

end KrakenSDM.Spec
