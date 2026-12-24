module

public import KrakenSDM.Coverage
public import KrakenSDM.Proofs.Vpermi2
public import KrakenSDM.Proofs.Vpshufb

open Kraken.X64

/-!
# AVX-512 `vpermi2b` and `vpermi2w` (EVEX)

Kraken's `vpermi2b/w dst, src1, src2` against the spec's EVEX forms
(`EVEX.128/256/512.66.0F38.W0/W1 75 /r`, AVX512_VBMI and AVX512BW), at every vector length and for
all 32 vector registers: `src1` in `EVEX.vvvv`, `src2` a register or any memory operand in scope
(compressed displacement, `disp8*N` with `N` the vector size). As for `vpermi2d/q`
(`Proofs/Vpermi2.lean`), the spec's masked loop with `k0` is Kraken's `permute2`
(`Instr_PERMI2_m_run`). Unlike `vpermi2d/q`, the memory forms have no broadcast (`EVEX.b` is `#UD`)
and read the whole vector with `Logical_Mem_Read`.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## `vpermi2b` and `vpermi2w` together

`q` picks the element size: bytes (`vpermi2b`, `EVEX.W0`) or words (`vpermi2w`, `EVEX.W1`). -/

/-- The element size of `vpermi2w` (`q`) or `vpermi2b`. -/
def bwC (q : Bool) : Nat := if q then 16 else 8

/-- Kraken's `permute2` at the element size `bwC q`. -/
theorem permute2N_bwC (q : Bool) {aw : AvxWidth} (idx a b : BitVec aw.bits) :
    BitVec.permute2N (bwC q) idx a b =
      BitVec.permute2 (if q then .W16 else .W8) idx a b (by cases q <;> cases aw <;> decide) := by
  rw [permute2_eq_N]; cases q <;> rfl

/-- Kraken's `vpermi2w` (`q`) or `vpermi2b`. -/
def bwOp (q : Bool) {aw : AvxWidth} (d : AvxDst aw) (a b : AvxRegOrMem aw) : AvxOperation aw :=
  match q with
  | true => .vpermi2 .W16 d a b
  | false => .vpermi2 .W8 d a b

/-- The encoder's forms of `vpermi2w` (`q`) or `vpermi2b`. -/
def bwForms (q : Bool) : Avx3Forms := if q then .vpermi2w else .vpermi2b

/-- The register form at vector length `aw`. -/
def bwFormRR (q : Bool) (aw : AvxWidth) : FormName := (bwForms q).evexRR aw

/-- The memory form at vector length `aw`. -/
def bwFormM (q : Bool) (aw : AvxWidth) : FormName := (bwForms q).evexRM aw

theorem Instr_PERMI2_m_bw (q : Bool) (aw : AvxWidth) (σ : St) (idx a b : BitVec aw.bits) (c : Instruction_Context)
    (md : Bits) :
    (Instr_PERMI2_m (bwC q : Int) (aw.bits : Int) ⟨aw.bits, idx⟩ (Isa.All_Ones 64) ⟨aw.bits, a⟩ ⟨aw.bits, b⟩ c md).run σ =
      .ok (⟨aw.bits, BitVec.permute2N (bwC q) idx a b⟩, σ) := by
  cases q <;> cases aw
  · exact Instr_PERMI2_m_run σ 8 16 4 (by decide) rfl (by decide) idx a b c md
  · exact Instr_PERMI2_m_run σ 8 32 5 (by decide) rfl (by decide) idx a b c md
  · exact Instr_PERMI2_m_run σ 8 64 6 (by decide) rfl (by decide) idx a b c md
  · exact Instr_PERMI2_m_run σ 16 8 3 (by decide) rfl (by decide) idx a b c md
  · exact Instr_PERMI2_m_run σ 16 16 4 (by decide) rfl (by decide) idx a b c md
  · exact Instr_PERMI2_m_run σ 16 32 5 (by decide) rfl (by decide) idx a b c md

/-! ## Between registers -/

/-- The register-to-register EVEX `vpermi2b`/`vpermi2w` forms: `dst` holds the indices. -/
def evexBwRR (q : Bool) (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let s1 := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s2 := (← rdW aw src1)
  let s3 := (← rdW aw src2)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← condW q d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_PERMI2_m (bwC q : Int) (aw.bits : Int) s1 k s2 s3 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The spec's register-to-register EVEX `vpermi2b`/`vpermi2w`. -/
theorem evexBwRR_run (q : Bool) (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (hb2 : Isa.Unsigned src2 = (b.num : Int)) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (hw : dc.context.rex_w = Isa.bv 1 q.toNat)
    (he : dc.context.evex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (evexBwRR q aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((BitVec.permute2N (bwC q) ((σ.zmm d.fin).setWidth aw.bits) ((σ.zmm a.fin).setWidth aw.bits)
        ((σ.zmm b.fin).setWidth aw.bits)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, evexBwRR, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb2, Outcome.bind, haaa,
    Read_Mask_zero, perm_check _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run q _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [Instr_PERMI2_m_bw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem bwFormRR_run (q : Bool) (aw : AvxWidth) (dc : Decode) : FormName.run (bwFormRR q aw) dc =
    evexBwRR q aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases q <;> cases aw
  · exact (congrFun FormName.run_VPERMI2B_XMMu8_MASKmskw_XMMu8_XMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2B_YMMu8_MASKmskw_YMMu8_YMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2B_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2W_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2W_YMMu16_MASKmskw_YMMu16_YMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2W_ZMMu16_MASKmskw_ZMMu16_ZMMu16_AVX512_MASK dc).trans rfl

/-- What an EVEX `vpermi2b`/`vpermi2w` form needs of its encoding string to be encoded by `evexRow`:
`EvexMovForm` with `EVEX.W` set for `vpermi2w`. -/
theorem bwFormRR_ok (q : Bool) (aw : AvxWidth) : PermForm (bwFormRR q aw) false q := by
  cases q <;> cases aw <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩

theorem rows_bw_rr (q : Bool) (aw : AvxWidth) (d a b : AvxReg aw) (val : Val) :
    rows (.avx .W64 aw (bwOp q (.avx d) (.avx a) (.avx b))) val =
      [evexRow (bwFormRR q aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]] := by
  cases q
  · exact (show rows (.avx .W64 aw (.vpermi2 .W8 (.avx d) (.avx a) (.avx b))) val = _ from rfl)
  · exact (show rows (.avx .W64 aw (.vpermi2 .W16 (.avx d) (.avx a) (.avx b))) val = _ from rfl)

theorem bw_feature (q : Bool) {ad : Width} {aw : AvxWidth} (d : AvxDst aw) (a b : AvxRegOrMem aw) :
    ∀ F : Features, (Instr.avx ad aw (bwOp q d a b)).features ≤ F → ∀ σ, Inv σ F → VexOn σ := by
  cases q
  · exact vex_feature (.vpermi2 .W8 d a b) rfl
  · exact vex_feature (.vpermi2 .W16 d a b) rfl

/-- What `encode` gives for an EVEX `vpermi2b`/`vpermi2w` on registers: `src1` in `EVEX.vvvv`. -/
theorem encode_bw_rr (q : Bool) (aw : AvxWidth) (d a b : AvxReg aw) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (bwOp q (.avx d) (.avx a) (.avx b))) choice val = some e) :
    e.form = bwFormRR q aw ∧ EvexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.evexF.vvvv = a.base.num ∧
      e.fields.rexW = q ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_bw_rr] at hr
  simp only [List.mem_singleton] at hr
  subst hr
  have hf := bwFormRR_ok q aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok ha (by simp [Place.okE, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, by cases q <;> cases aw <;> rfl⟩

/-- Kraken's `vpermi2b`/`vpermi2w` on registers. -/
theorem interp_bw_rr [Labels] (q : Bool) {aw : AvxWidth} (d a b : AvxReg aw) (st : MachineData)
    (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (bwOp q (.avx d) (.avx a) (.avx b))) st p).All post ↔
      post ⟨st.setAvxReg d (BitVec.permute2N (bwC q) (st.zmms.get d) (st.zmms.get a) (st.zmms.get b)), p.upper⟩ := by
  rw [permute2N_bwC]; cases q <;> exact Iff.rfl

/-- Kraken's `vpermi2b`/`vpermi2w` on registers matches Intel's spec, for all 32 registers at every
vector length: each lane of the result is the lane of `src2 ++ src1` its index names, and both clear
the destination above the vector length. -/
theorem bw_rr_matches (q : Bool) (aw : AvxWidth) (d a b : AvxReg aw) :
    MatchesSDM (.avx .W64 aw (bwOp q (.avx d) (.avx a) (.avx b))) := by
  refine matches_of_stepEvex _ _ (bw_feature q _ _ _)
    (fun p choice e he => (encode_bw_rr q aw d a b choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hW, hX, hrm, hR, hB, hpp⟩ := encode_bw_rr q aw d a b choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := evexBwRR_run q aw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context) (by subst hdc; simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ ha)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hb (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]) (by subst hdc; rfl) p.upper.toBitVec
    (by subst hdc; rw [← hu]; rfl)
  rw [hrel.zmm, hrel.zmm, hrel.zmm, zmms_get, zmms_get, zmms_get] at hstep
  generalize hw : BitVec.permute2N (bwC q) (s₀.zmms.get d) (s₀.zmms.get a) (s₀.zmms.get b) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, bwFormRR_run, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_bw_rr, hw]; try exact Iff.rfl

theorem bw_rr_placeable (q : Bool) (aw : AvxWidth) (d a b : AvxReg aw) :
    Placeable (.avx .W64 aw (bwOp q (.avx d) (.avx a) (.avx b))) :=
  placeable_of_one_row _ _ fun val => rows_bw_rr q aw d a b val

/-! ## With a memory source -/

/-- The EVEX `vpermi2b`/`vpermi2w` forms with the second source from memory (no broadcast). -/
def evexBwMem (q : Bool) (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (aw.bytes : Int) d.ip)
  let s1 := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s2 := (← rdW aw src1)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← condW q d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s3 := (← Logical_Mem_Read segment effective_address (aw.bits : Int))
  Next_IP_write next_ip0
  let result := (← Instr_PERMI2_m (bwC q : Int) (aw.bits : Int) s1 k s2 s3 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- What EVEX `vpermi2b`/`vpermi2w` with a memory source does after the read of `v`. -/
def evexBwMemTail (q : Bool) (aw : AvxWidth) (dst idx a : Bits) (dc : Decode) (nip : BitVec 64) (v : Bits) :
    M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PERMI2_m (bwC q : Int) (aw.bits : Int) idx (Isa.All_Ones 64) a v dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's EVEX `vpermi2b`/`vpermi2w` with a memory source, up to the memory read. -/
theorem evexBwMem_step (q : Bool) (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width} (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 q.toNat) (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (evexBwMem q aw dst src1 dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (aw.bits : Int)).run (resetStep σ)).bind
          fun r => (evexBwMemTail q aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, evexBwMem, has, hmod, hrm, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, haaa, Read_Mask_zero, perm_check _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run q _ _ hw,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, evexBwMemTail]
  rfl

theorem evexBwMemTail_run (q : Bool) (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (x y v : BitVec aw.bits) :
    (evexBwMemTail q aw dst ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ dc nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((BitVec.permute2N (bwC q) x y v).setWidth 512) σ nip) := by
  simp only [evexBwMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_PERMI2_m_bw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem bwFormM_ok (q : Bool) (aw : AvxWidth) :
    PermForm (bwFormM q aw) true q ∧ (bwFormM q aw).encoding.disp8n = aw.bytes := by
  cases q <;> cases aw <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem bwFormM_run (q : Bool) (aw : AvxWidth) (dc : Decode) : FormName.run (bwFormM q aw) dc =
    evexBwMem q aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases q <;> cases aw
  · exact (congrFun FormName.run_VPERMI2B_XMMu8_MASKmskw_XMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2B_YMMu8_MASKmskw_YMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2B_ZMMu8_MASKmskw_ZMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2W_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2W_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2W_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK dc).trans rfl

theorem rows_bw_mem (q : Bool) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (val : Val) :
    rows (.avx .W64 aw (bwOp q (.avx d) (.avx a) (.mem m))) val =
      [evexRow (bwFormM q aw) a.base.num [.reg d.base.num false false, .evexMem (bwFormM q aw) m]] := by
  cases q
  · exact (show rows (.avx .W64 aw (.vpermi2 .W8 (.avx d) (.avx a) (.mem m))) val = _ from rfl)
  · exact (show rows (.avx .W64 aw (.vpermi2 .W16 (.avx d) (.avx a) (.mem m))) val = _ from rfl)

theorem rows_bw32 (q : Bool) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    rows (.avx .W32 aw (bwOp q dst a b)) val = rows32 (avxMem3? dst a b) (rows (.avx .W64 aw (bwOp q dst a b)) val) := by
  cases q
  · exact (show rows (.avx .W32 aw (.vpermi2 .W8 dst a b)) val = _ from rfl)
  · exact (show rows (.avx .W32 aw (.vpermi2 .W16 dst a b)) val = _ from rfl)

/-- The memory shapes at address size `ad`: the EVEX row, with a `67` at 32 bits. -/
theorem bw_rows_memA {ad : Width} (had : AddrW ad) (q : Bool) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (val : Val) (r : Row) (hq : r ∈ rows (.avx ad aw (bwOp q (.avx d) (.avx a) (.mem m))) val) :
    r ∈ [evexRow (bwFormM q aw) a.base.num [.reg d.base.num false false, .evexMem (bwFormM q aw) m]].map
      (·.withAsz (ad == .W32)) := by
  rcases had with rfl | rfl
  · rw [rows_bw32, rows_bw_mem] at hq
    unfold rows32 at hq
    split at hq
    · exact hq
    · cases hq
  · rw [rows_bw_mem] at hq
    simp only [List.mem_singleton, List.map_cons, List.map_nil] at hq ⊢
    rw [hq]; rfl

/-- What `encode` gives for an EVEX `vpermi2b`/`vpermi2w` with a memory source, at address size `ad`
(a `67` at 32 bits). -/
theorem encode_bw_memA {ad : Width} (had : AddrW ad) (q : Bool) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx ad aw (bwOp q (.avx d) (.avx a) (.mem m))) choice val = some e) :
    e.form = bwFormM q aw ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧ e.evexF.vvvv = a.base.num ∧
    e.evexF.pp = 1 ∧ e.fields.rexW = q ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr' := bw_rows_memA had q aw d a m val r hr
  generalize (ad == .W32) = asz at hr' ⊢
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr'
  subst hr'
  obtain ⟨hf, hn⟩ := bwFormM_ok q aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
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
      Fields.finish, Fields.rex?, hf.w] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨rfl, hl, hasz, rfl, by cases q <;> cases aw <;> rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl,
      rfl, hb, _, rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes] <;> omega

/-- Kraken's `vpermi2b`/`vpermi2w` with a memory source: the load must succeed. -/
theorem interp_bw_mem [Labels] (q : Bool) (ad : Width) {aw : AvxWidth} (d a : AvxReg aw) (m : AddrExpr)
    (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (bwOp q (.avx d) (.avx a) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d (BitVec.permute2N (bwC q) (st.zmms.get d) (st.zmms.get a) (BitVec.ofInt aw.bits i)),
          p.upper⟩ := by
  simp only [permute2N_bwC]
  cases q <;>
  · simp only [bwOp, Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvx, Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
      Bool.false_eq_true, ite_false]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
    | none => simp [Kraken.Effects.All]
    | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

/-- Kraken's `vpermi2b`/`vpermi2w` with a memory source matches Intel's spec, for all 32 registers,
every vector length and every memory operand in scope, at either address size: both fault when the
vector is not mapped, with no alignment check; otherwise both permute. -/
theorem bw_mem_matchesA {ad : Width} (had : AddrW ad) (q : Bool) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) :
    MatchesSDM (.avx ad aw (bwOp q (.avx d) (.avx a) (.mem m))) := by
  refine matches_of_faultEvexA _ _ (bw_feature q _ _ _)
    (fun p choice e he => (encode_bw_memA had q aw d a m choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_bw_memA had q aw d a m choice _ e he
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
  obtain ⟨seg, hseg, hstep⟩ := evexBwMem_step q aw d.base a.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) hdst
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ ha32) md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hW]) (by subst hdc; rfl) _ _ _ (by subst hdc; rfl) hEA
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, bwFormM_run, hdc, hstep] at hrun
  have hK := interp_bw_mem q ad d a m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_faultW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg
        A _ (by simp [hl])
  | some i =>
    generalize hw : BitVec.permute2N (bwC q) (s₀.zmms.get d) (s₀.zmms.get a) (BitVec.ofInt aw.bits i) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw]
    · rw [hrun]
      have hm' := Logical_Mem_Read_detW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg
        hseg A i hl
      have ht := evexBwMemTail_run q aw d.base σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) hdst
        dc p.upper.toBitVec (s₀.zmms.get d) (s₀.zmms.get a) (BitVec.ofInt aw.bits i)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

theorem bw_mem_placeable (q : Bool) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) :
    Placeable (.avx .W64 aw (bwOp q (.avx d) (.avx a) (.mem m))) :=
  placeable_of_one_row _ _ fun val => rows_bw_mem q aw d a m val

/-! ## Every shape -/

/-- Every `vpermi2b`/`vpermi2w` shape the encoder accepts at 64-bit addresses. -/
theorem bw_proved (q : Bool) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w)
    (h : vpadddProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (bwOp q dst a b)) ∧ Placeable (.avx .W64 w (bwOp q dst a b)) := by
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
    simp only [vpadddProved, Bool.false_eq_true] at h
  · exact ⟨bw_rr_matches q w d x y, bw_rr_placeable q w d x y⟩
  · exact ⟨bw_mem_matchesA (.inr rfl) q w d x mb, bw_mem_placeable q w d x mb⟩

/-- Every `vpermi2b`/`vpermi2w` at a 32-bit address size: from a memory operand in scope there, the
EVEX row at 64 bits with a `67`; every other shape has no rows. -/
theorem bw32_proved (q : Bool) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (bwOp q dst a b)) ∧ Placeable (.avx .W32 w (bwOp q dst a b)) := by
  refine avx32_of_mem _ (avxMem3? dst a b) (rows_bw32 q w dst a b) fun m hm hs => ?_
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> cases hm
  exact ⟨bw_mem_matchesA (.inl rfl) q w d x m,
    placeable32_of_one_row _ m hs _ (rows_bw32 q w _ _ _) (rows_bw_mem q w d x m)⟩

theorem vpermi2b_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (h : vpadddProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (.vpermi2 .W8 dst a b)) ∧ Placeable (.avx .W64 w (.vpermi2 .W8 dst a b)) :=
  bw_proved false w dst a b h

theorem vpermi2w_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (h : vpadddProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (.vpermi2 .W16 dst a b)) ∧ Placeable (.avx .W64 w (.vpermi2 .W16 dst a b)) :=
  bw_proved true w dst a b h

theorem vpermi2b32_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (.vpermi2 .W8 dst a b)) ∧ Placeable (.avx .W32 w (.vpermi2 .W8 dst a b)) :=
  bw32_proved false w dst a b

theorem vpermi2w32_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (.vpermi2 .W16 dst a b)) ∧ Placeable (.avx .W32 w (.vpermi2 .W16 dst a b)) :=
  bw32_proved true w dst a b

end KrakenSDM.Spec
