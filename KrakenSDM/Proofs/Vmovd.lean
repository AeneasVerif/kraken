module

public import KrakenSDM.Proofs.Vmov
public import KrakenSDM.Proofs.Bswap
public import KrakenSDM.Proofs.Mov
public import KrakenSDM.Proofs.Mulx
import all Kraken.Mem

/-!
# `vmovd` and `vmovq`

Soundness and completeness of Kraken's AVX `vmovd` and `vmovq` (VEX) for `xmm0` to `xmm15`, in every
shape the encoder emits:

- `vmovq xmm, xmm` (`vmovq`): `VEX.128.F3.0F 7E /r` or `VEX.128.66.0F D6 /r` (the assembler picks the
  one that allows a two-byte `C5` prefix);
- into `xmm` (`vmovIn`) from a 32- or 64-bit register (`VEX.128.66.0F.W0/W1 6E /r`) or memory operand
  (`VEX.128.66.0F.W0 6E /r`, and `VEX.128.F3.0F 7E /r` for 64 bits, as assemblers emit);
- out of `xmm` (`vmovOut`) into a 32- or 64-bit register (`VEX.128.66.0F.W0/W1 7E /r`) or memory operand
  (`VEX.128.66.0F.W0 7E /r`, and `VEX.128.66.0F D6 /r` for 64 bits).

The spec's `MOV_WDQ` is a zero-extension of the low bits; a VEX write of `xmm` clears bits 128 and up
(`Write_XMM_run_vex`), as Kraken's `setAvxReg` does, and a 32-bit register write clears bits 32 and up
on both sides. Neither side checks alignment; both fault on an unmapped memory operand. The checks of
`VEX.L`, `VEX.pp` and `VEX.W` that the forms make pass on the encoder's fields (`VexLayout.fields`).
Registers 16 to 31 need EVEX, which the encoder does not emit.
-/

@[expose] public section

namespace KrakenSDM.Spec


/-- The body both `vmovq xmm, xmm` forms share, reading `src` and writing `dst`. -/
def vmovqRR (src dst : Bits) (d : Decode) : M Unit := do
  let v := (← Read_XMM src 128)
  if (Logic.not (Logic.and (Logic.and (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x0))
      (IsaEq.eq (Logic.not (Sliceable.slice d.context.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1)))
      (IsaEq.eq (Logic.not (Sliceable.slice d.context.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (Instr_MOV_WDQ 64 128 128 v)
  Write_XMM dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem vmovq_form_7E (d : Decode) : Form.VMOVQ_XMMdq_XMMq_7E d =
    vmovqRR (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

/-- The `vmovq` `D6` form: the same body, with also `VEX.pp = 66`. -/
def vmovqRRpp (src dst : Bits) (d : Decode) : M Unit := do
  let v := (← Read_XMM src 128)
  if (Logic.not (Logic.and (Logic.and (Logic.and (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x0))
      (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)))
      (IsaEq.eq (Logic.not (Sliceable.slice d.context.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1)))
      (IsaEq.eq (Logic.not (Sliceable.slice d.context.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (Instr_MOV_WDQ 64 128 128 v)
  Write_XMM dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem vmovq_form_D6 (d : Decode) : Form.VMOVQ_XMMdq_XMMq_D6 d =
    vmovqRRpp ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl

theorem vqchk (L pp : Nat) (hL : L = 0) (hpp : pp = 1) :
    (Logic.not (Logic.and (Logic.and (IsaEq.eq (Isa.bv 2 L) (Isa.bv 2 0x0))
      (IsaEq.eq (Logic.not (Sliceable.slice (Isa.bv 4 0) (3 : Int) (1 : Int))) (Isa.bv 1 0x1)))
      (IsaEq.eq (Logic.not (Sliceable.slice (Isa.bv 4 0) (0 : Int) (3 : Int))) (Isa.bv 3 0x7)))) = false ∧
    (Logic.not (Logic.and (Logic.and (Logic.and (IsaEq.eq (Isa.bv 2 L) (Isa.bv 2 0x0))
      (IsaEq.eq (Isa.bv 2 pp) (Isa.bv 2 0x1)))
      (IsaEq.eq (Logic.not (Sliceable.slice (Isa.bv 4 0) (3 : Int) (1 : Int))) (Isa.bv 1 0x1)))
      (IsaEq.eq (Logic.not (Sliceable.slice (Isa.bv 4 0) (0 : Int) (3 : Int))) (Isa.bv 3 0x7)))) = false := by
  subst hL hpp; decide

theorem Instr_MOV_WDQ_q (x : BitVec 128) :
    Instr_MOV_WDQ 64 128 128 ⟨128, x⟩ = ⟨128, (x.setWidth 64).setWidth 128⟩ := by
  simp only [Instr_MOV_WDQ, Id.run, Isa.Zero_Extend, Sliceable.slice_mk]
  simp
  rfl

/-- The spec's `vmovq xmm, xmm`, either form. -/
theorem vmovqRR_run (pp : Bool) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (hc : dc.context.vvvv = Isa.bv 4 0) (hL : dc.context.vex_LL = Isa.bv 2 0)
    (hpp : pp = true → dc.context.vex_pp = Isa.bv 2 1) (hl : dc.context.lock_prefix_present = false)
    (hvex : dc.context.vex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step ((if pp then vmovqRRpp else vmovqRR) (xidx s.num) (xidx d.num) dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth 128).setWidth 64).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hq := vqchk 0 1 rfl rfl
  cases pp <;>
  · simp only [Bool.false_eq_true, ite_false, ite_true, step, vmovqRR, vmovqRRpp, hip, run_bind,
      run_Branch_Taken_write, run_modify, Outcome.bind] at hpp ⊢
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [Read_XMM_run _ hτ s hs, Outcome.bind, hc, hL, hq.1]
    try simp only [hpp trivial, hq.2]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
      Bool.false_eq_true, ite_false, run_Next_IP_write, hvex, Logic.or_bool, Bool.true_or, Instr_MOV_WDQ_q]
    rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
      Write_XMM_run_vex _ (popStart_inv σ _ h) hv d hd]
    simp only [Outcome.bind, run_Branch_Taken]
    rfl

theorem encode_vmovq_rr (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.vmovq (.xmm d) (.xmm s))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.bytes.length = e.ipOffset ∧ VexLayout e ∧ e.vexF.vvvv = 0 ∧ e.vexF.L = 0 ∧
      ((e.form = .VMOVQ_XMMdq_XMMq_7E ∧ e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧
          e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8) ∨
        (e.form = .VMOVQ_XMMdq_XMMq_D6 ∧ e.vexF.pp = 1 ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧
          e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 .W128 (.vmovq (.xmm d) (.xmm s))) val = vmovqRows .W128 (.xmm d) (.xmm s) from rfl] at hr
  simp only [vmovqRows] at hr
  simp only [hd, hs, and_self, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨hd, hs, ?_⟩
  rcases hr with rfl | rfl
  · have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, hs]) rfl trivial (fun _ => rfl)
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨?_, hl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    simp [Fields.vexBytes]
  · have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, hs]) rfl trivial (fun _ => rfl)
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨?_, hl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    simp [Fields.vexBytes]

/-- Kraken's `vmovq xmm, xmm`. -/
theorem interp_vmovq_rr [Labels] (d s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.vmovq (.xmm d) (.xmm s))) st p).All post ↔
      post ⟨st.setAvxReg (.xmm d) (((st.zmms.get (.xmm s)).take 64).zeroExtend 128), p.upper⟩ :=
  Iff.rfl

/-- Kraken's `vmovq xmm, xmm` matches Intel's spec in both encodings, for `xmm0` to `xmm15`: both copy
the low 64 bits and clear bits 64 and up of the destination. -/
theorem vmovq_rr_matches (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    MatchesSDM (.avx .W64 .W128 (.vmovq (.xmm d) (.xmm s))) := by
  refine matches_of_stepVex _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_vmovq_rr d s hd hs choice _ e he).2.2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hd, hs, hlen, -, hvv, hL, hf⟩ := encode_vmovq_rr d s hd hs choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := vex_rel (.xmm d) (((s₀.zmms.get (.xmm s)).take 64).zeroExtend 128) s₀ σ p.upper _ hinv hrel
    ((((σ.zmm s.fin).setWidth 128).setWidth 64).setWidth 512)
    (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512, RegZmms.get_xmm, hrel.zmm, BitVec.take]
        ext i hi; by_cases h64 : i < 64 <;> simp [h64]; omega)
    (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
  have hc : (e.decodeV e.vexF p.lower.toBitVec σ.ds).context.vvvv = Isa.bv 4 0 := by
    simp only [Enc.decodeV, ctxV, hvv]
  have hcL : (e.decodeV e.vexF p.lower.toBitVec σ.ds).context.vex_LL = Isa.bv 2 0 := by
    simp only [Enc.decodeV, ctxV, hL]
  have hrun : Sdm.runAtV e p.lower.toBitVec σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth 128).setWidth 64).setWidth 512) σ p.upper.toBitVec) := by
    rcases hf with ⟨hf, hrm, hR, hB⟩ | ⟨hf, hpp, hrm, hR, hB⟩
    · rw [← vmovqRR_run false d s hd hs σ hinv hv (e.decodeV e.vexF p.lower.toBitVec σ.ds) hc hcL nofun rfl rfl _
        (by rw [← hu]; rfl)]
      simp only [Sdm.runAtV, hf, FormName.run_VMOVQ_XMMdq_XMMq_7E, vmovq_form_7E, Bool.false_eq_true, ite_false]
      congr 3
      · simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        exact Calculate_RM_reg _ _ hs (by simp only [ctxV, hB]) rfl rfl
      · simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx]
    · rw [← vmovqRR_run true d s hd hs σ hinv hv (e.decodeV e.vexF p.lower.toBitVec σ.ds) hc hcL
        (fun _ => by simp only [Enc.decodeV, ctxV, hpp]) rfl rfl _ (by rw [← hu]; rfl)]
      simp only [Sdm.runAtV, hf, FormName.run_VMOVQ_XMMdq_XMMq_D6, vmovq_form_D6, ite_true]
      congr 3
      · simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx]
      · simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        exact Calculate_RM_reg _ _ hd (by simp only [ctxV, hB]) rfl rfl
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_vmovq_rr d s s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), _)

theorem vmovq_rr_placeable (d s : RegMm) : Placeable (.avx .W64 .W128 (.vmovq (.xmm d) (.xmm s))) :=
  placeable_of_fixed _ literals fun _ _ => by
    simp only [encodings, show ∀ val, rows (.avx .W64 .W128 (.vmovq (.xmm d) (.xmm s))) val =
      vmovqRows .W128 (.xmm d) (.xmm s) from fun _ => rfl, vmovqRows]
    split <;> rfl


/-! ## Shared facts -/

/-- The VEX fields a form's checks read, from a layout: `pp` from the mandatory prefix, and `L` and
`W` where the form fixes them. -/
theorem VexLayout.fields {e : Enc} (hl : VexLayout e) :
    e.vexF.pp = ppOf e.form.encoding.mandatoryPrefix ∧ ∃ vf, e.form.encoding.vex = some vf ∧
      (∀ l, vf.L = some l → e.vexF.L = l) ∧ (∀ w, vf.W = some w → e.fields.rexW = w) := by
  obtain ⟨_, hf, -, -⟩ := hl
  obtain ⟨vf, h1, h2, h3, -⟩ := hf.vform
  exact ⟨hf.pp, vf, h1, h2, h3⟩

/-- `VexLayout.fields` with or without a `67`. -/
theorem VexLayoutA.fields {e : Enc} (hl : VexLayoutA e) :
    e.vexF.pp = ppOf e.form.encoding.mandatoryPrefix ∧ ∃ vf, e.form.encoding.vex = some vf ∧
      (∀ l, vf.L = some l → e.vexF.L = l) ∧ (∀ w, vf.W = some w → e.fields.rexW = w) := by
  obtain ⟨_, hf, -, -⟩ := hl
  obtain ⟨vf, h1, h2, h3, -⟩ := hf.vform
  exact ⟨hf.pp, vf, h1, h2, h3⟩

theorem cond_VEX_W_ctxVA (ds : Segment) (asz : Bool) (rr xx bb : Nat) (ww : Bool) (vv ll pp : Nat) (τ : St) :
    (cond_VEX_W_0 (ctxVA ds asz rr xx bb ww vv ll pp)).run τ = .ok (!ww, τ) ∧
      (cond_VEX_W_1 (ctxVA ds asz rr xx bb ww vv ll pp)).run τ = .ok (ww, τ) := by
  cases ww <;> exact ⟨rfl, rfl⟩

theorem cond_VEX_W_ctxV (ds : Segment) (rr xx bb : Nat) (ww : Bool) (vv ll pp : Nat) (τ : St) :
    (cond_VEX_W_0 (ctxV ds rr xx bb ww vv ll pp)).run τ = .ok (!ww, τ) ∧
      (cond_VEX_W_1 (ctxV ds rr xx bb ww vv ll pp)).run τ = .ok (ww, τ) := by
  cases ww <;> exact ⟨rfl, rfl⟩

theorem Instr_MOV_WDQ_128 (es rs : Int) (b : Bits) :
    Instr_MOV_WDQ es rs 128 b = ⟨128, (Sliceable.slice b 0 es).v.setWidth 128⟩ := rfl

/-- The `vmovd`/`vmovq` form from a general-purpose register into `xmm`. -/
def vmovInGprForm : Width → FormName
  | .W32 => .VMOVD_XMMdq_GPR32d_1
  | _ => .VMOVQ_XMMdq_GPR64q

/-! ## `vmovd`/`vmovq xmm, r32/r64` -/

theorem encode_vmovIn_gpr (n : Width) (d : RegMm) (hd : d.num < 16) (r : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.vmovIn n (.xmm d) (.reg (.low r n)))) choice val = some e) :
    (n = .W32 ∨ n = .W64) ∧ d.num < 16 ∧ e.bytes.length = e.ipOffset ∧ VexLayout e ∧ e.vexF.vvvv = 0 ∧
      e.vexF.L = 0 ∧ e.vexF.pp = 1 ∧ e.fields.rexW = (n == .W64) ∧ e.form = vmovInGprForm n ∧
      e.fields.modrm = some (3, d.num % 8, r.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = r.num / 8 := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 .W128 (.vmovIn n (.xmm d) (.reg (.low r n)))) val =
    vmovInRows .W128 n (.xmm d) (.reg (.low r n)) from rfl] at hr
  cases n <;>
    simp only [vmovInRows, hd, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals
    subst hr
    have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, Reg64.num_lt]) rfl trivial
      (fun _ => rfl)
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨by simp, hd, ?_, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [Fields.vexBytes]

theorem vmovIn_gpr_run (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (r : Reg64) (hd : d.num < 16)
    (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (hrm : dc.context.rex_b4 ++ dc.context.rex_b3 ++ dc.rm = idx r)
    (hreg : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num)
    (hc : dc.context.vvvv = Isa.bv 4 0) (hL : dc.context.vex_LL = Isa.bv 2 0) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hW0 : ∀ τ, (cond_VEX_W_0 dc.context).run τ = .ok (!(n == .W64), τ))
    (hW1 : ∀ τ, (cond_VEX_W_1 dc.context).run τ = .ok (n == .W64, τ))
    (hl : dc.context.lock_prefix_present = false)
    (hvex : dc.context.vex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step ((vmovInGprForm n).run dc)).run σ =
      .ok ((), vexPost d ((((σ.gpr r.fin).setWidth n.bits).setWidth 128).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  have hlma := hτ.longMode.2; have hcs := hτ.cs64
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  rcases hn with rfl | rfl <;>
  first
    | rw [show (vmovInGprForm .W32).run = Form.VMOVD_XMMdq_GPR32d_1 from FormName.run_VMOVD_XMMdq_GPR32d_1]
    | rw [show (vmovInGprForm .W64).run = Form.VMOVQ_XMMdq_GPR64q from FormName.run_VMOVQ_XMMdq_GPR64q]
  all_goals
    simp only [step, Form.VMOVD_XMMdq_GPR32d_1, Form.VMOVQ_XMMdq_GPR64q, hip, hrm, hreg, run_bind,
      run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl,
      Read_GPR_run _ hlma hcs]
    simp only [Outcome.bind, hc, hL, hpp, (vqchk 0 1 rfl rfl).2, cond_LockPrefix_run, hl, m1, m2, m3, c3, hW0, hW1,
      run_bind, Bool.false_eq_true, ite_false, run_Next_IP_write, hvex, Logic.or_bool, Bool.true_or,
      (by decide : (Width.W32 == Width.W64) = false), (by decide : (Width.W64 == Width.W64) = true), Bool.not_true,
      Instr_MOV_WDQ_128]
    rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
      Write_XMM_run_vex _ (popStart_inv σ _ h) hv d hd]
    simp only [Outcome.bind, run_Branch_Taken]
    rfl

/-- Kraken's `vmovd`/`vmovq xmm, r`. -/
theorem interp_vmovIn_gpr [Labels] (n : Width) (d : RegMm) (r : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.vmovIn n (.xmm d) (.reg (.low r n)))) st p).All post ↔
      post ⟨st.setAvxReg (.xmm d) ((st.regs.get (.low r n)).zeroExtend 128), p.upper⟩ :=
  Iff.rfl

/-- Kraken's `vmovd xmm, r32` and `vmovq xmm, r64` match Intel's spec, for `xmm0` to `xmm15` and every
register: both zero-extend the register into the destination, up to bit 511. -/
theorem vmovIn_gpr_matches (n : Width) (d : RegMm) (hd : d.num < 16) (r : Reg64) :
    MatchesSDM (.avx .W64 .W128 (.vmovIn n (.xmm d) (.reg (.low r n)))) := by
  refine matches_of_stepVex _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_vmovIn_gpr n d hd r choice _ e he).2.2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hn, hd, hlen, -, hvv, hL, hpp, hW, hf, hrm, hR, hB⟩ := encode_vmovIn_gpr n d hd r choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := vex_rel (.xmm d) ((s₀.regs.get (.low r n)).zeroExtend 128) s₀ σ p.upper _ hinv hrel
    ((((σ.gpr r.fin).setWidth n.bits).setWidth 128).setWidth 512)
    (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512, Reg64s.get_low, hrel.gpr])
    (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
  have hrun : Sdm.runAtV e p.lower.toBitVec σ =
      .ok ((), vexPost d ((((σ.gpr r.fin).setWidth n.bits).setWidth 128).setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf]
    refine vmovIn_gpr_run n hn d r hd σ hinv hv _ ?_ ?_ (by simp only [Enc.decodeV, ctxV, hvv])
      (by simp only [Enc.decodeV, ctxV, hL]) (by simp only [Enc.decodeV, ctxV, hpp])
      (fun τ => by simp only [Enc.decodeV, ← hW]; exact (cond_VEX_W_ctxV ..).1)
      (fun τ => by simp only [Enc.decodeV, ← hW]; exact (cond_VEX_W_ctxV ..).2) rfl rfl _ (by rw [← hu]; rfl)
    · simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hB, Option.getD_some, idx]
    · simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_vmovIn_gpr n d r s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), _)

/-! ## `vmovd`/`vmovq r32/r64, xmm` -/

theorem Instr_MOV_WDQ_32 (es rs : Int) (b : Bits) :
    Instr_MOV_WDQ es rs 32 b = ⟨Width.W32.bits, (Sliceable.slice b 0 es).v.setWidth 32⟩ := rfl
theorem Instr_MOV_WDQ_64 (es rs : Int) (b : Bits) :
    Instr_MOV_WDQ es rs 64 b = ⟨Width.W64.bits, (Sliceable.slice b 0 es).v.setWidth 64⟩ := rfl

theorem slice_xmm_32 (z : BitVec 512) :
    BitVec.setWidth 32 (Sliceable.slice (⟨128, z.setWidth 128⟩ : Bits) 0 32).v = z.setWidth 32 := by
  simp only [Sliceable.slice_mk]; ext i hi; simp
theorem slice_xmm_64 (z : BitVec 512) :
    BitVec.setWidth 64 (Sliceable.slice (⟨128, z.setWidth 128⟩ : Bits) 0 64).v = z.setWidth 64 := by
  simp only [Sliceable.slice_mk]; ext i hi; simp

/-- The `vmovd`/`vmovq` form from `xmm` into a general-purpose register. -/
def vmovOutGprForm : Width → FormName
  | .W32 => .VMOVD_GPR32d_XMMd_1
  | _ => .VMOVQ_GPR64q_XMMq

theorem encode_vmovOut_gpr (n : Width) (r : Reg64) (s : RegMm) (hs : s.num < 16) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.vmovOut n (.reg (.low r n)) (.xmm s))) choice val = some e) :
    (n = .W32 ∨ n = .W64) ∧ s.num < 16 ∧ e.bytes.length = e.ipOffset ∧ VexLayout e ∧ e.vexF.vvvv = 0 ∧
      e.vexF.L = 0 ∧ e.fields.rexW = (n == .W64) ∧ e.form = vmovOutGprForm n ∧
      e.fields.modrm = some (3, s.num % 8, r.num % 8) ∧ e.fields.rexR = s.num / 8 ∧ e.fields.rexB = r.num / 8 := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 .W128 (.vmovOut n (.reg (.low r n)) (.xmm s))) val =
    vmovOutRows .W128 n (.reg (.low r n)) (.xmm s) from rfl] at hr
  cases n <;>
    simp only [vmovOutRows, hs, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals
    subst hr
    have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hs, Reg64.num_lt]) rfl trivial
      (fun _ => rfl)
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨by simp, hs, ?_, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [Fields.vexBytes]

theorem vmovOut_gpr_run (n : Width) (hn : n = .W32 ∨ n = .W64) (r : Reg64) (s : RegMm) (hs : s.num < 16)
    (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (hrm : dc.context.rex_b4 ++ dc.context.rex_b3 ++ dc.rm = idx r)
    (hreg : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx s.num)
    (hc : dc.context.vvvv = Isa.bv 4 0) (hL : dc.context.vex_LL = Isa.bv 2 0)
    (hW0 : ∀ τ, (cond_VEX_W_0 dc.context).run τ = .ok (!(n == .W64), τ))
    (hW1 : ∀ τ, (cond_VEX_W_1 dc.context).run τ = .ok (n == .W64, τ))
    (hl : dc.context.lock_prefix_present = false) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step ((vmovOutGprForm n).run dc)).run σ =
      .ok ((), regPost n r ((σ.zmm s.fin).setWidth n.bits) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  have hlma := hτ.longMode.2; have hcs := hτ.cs64
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  rcases hn with rfl | rfl <;>
  first
    | rw [show (vmovOutGprForm .W32).run = Form.VMOVD_GPR32d_XMMd_1 from FormName.run_VMOVD_GPR32d_XMMd_1]
    | rw [show (vmovOutGprForm .W64).run = Form.VMOVQ_GPR64q_XMMq from FormName.run_VMOVQ_GPR64q_XMMq]
  all_goals
    simp only [step, Form.VMOVD_GPR32d_XMMd_1, Form.VMOVQ_GPR64q_XMMq, hip, hrm, hreg, run_bind,
      run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [Read_XMM_run _ hτ s hs, Outcome.bind, hc, hL, (vqchk 0 1 rfl rfl).1, cond_LockPrefix_run, hl,
      m1, m2, m3, c3, hW0, hW1, run_bind, Bool.false_eq_true, ite_false, run_Next_IP_write,
      (by decide : (Width.W32 == Width.W64) = false), (by decide : (Width.W64 == Width.W64) = true), Bool.not_true,
      Instr_MOV_WDQ_32, Instr_MOV_WDQ_64]
    first
      | rw [Write_GPR_run_w32 _ (by exact hlma) (by exact hcs) r]
      | rw [Write_GPR_run_w64 _ (by exact hlma) (by exact hcs) r]
    simp only [Outcome.bind, run_Branch_Taken, resetStep, slice_xmm_32, slice_xmm_64]
    rfl

/-- Kraken's `vmovd`/`vmovq r, xmm`. -/
theorem interp_vmovOut_gpr [Labels] (n : Width) (r : Reg64) (s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.vmovOut n (.reg (.low r n)) (.xmm s))) st p).All post ↔
      post ⟨st.setReg (.low r n) ((st.zmms.get (.xmm s)).take n.bits), p.upper⟩ :=
  Iff.rfl

theorem xmm_take (n : Width) (hn : n = .W32 ∨ n = .W64) (z : RegZmms) (s : RegMm) :
    (z.get (.xmm s)).take n.bits = (z.get512 s).setWidth n.bits := by
  rcases hn with rfl | rfl <;> simp only [RegZmms.get_xmm, BitVec.take] <;> ext i hi <;> simp [Width.bits] at hi ⊢ <;> omega

/-- Kraken's `vmovd r32, xmm` and `vmovq r64, xmm` match Intel's spec, for `xmm0` to `xmm15` and every
register: both write the low 32 or 64 bits of the source, `vmovd` zero-extending them to 64. -/
theorem vmovOut_gpr_matches (n : Width) (r : Reg64) (s : RegMm) (hs : s.num < 16) :
    MatchesSDM (.avx .W64 .W128 (.vmovOut n (.reg (.low r n)) (.xmm s))) := by
  refine matches_of_stepVex _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_vmovOut_gpr n r s hs choice _ e he).2.2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hn, hs, hlen, -, hvv, hL, hW, hf, hrm, hR, hB⟩ := encode_vmovOut_gpr n r s hs choice _ e he
  have hw : Wide n := by rcases hn with rfl | rfl <;> trivial
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hx : (σ.zmm s.fin).setWidth n.bits = (s₀.zmms.get (.xmm s)).take n.bits := by
    rw [xmm_take n hn, hrel.zmm]
  have hr := regPost_rel n hw r ((s₀.zmms.get (.xmm s)).take n.bits) s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAtV e p.lower.toBitVec σ =
      .ok ((), regPost n r ((s₀.zmms.get (.xmm s)).take n.bits) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, ← hx]
    refine vmovOut_gpr_run n hn r s hs σ hinv hv _ ?_ ?_ (by simp only [Enc.decodeV, ctxV, hvv])
      (by simp only [Enc.decodeV, ctxV, hL])
      (fun τ => by simp only [Enc.decodeV, ← hW]; exact (cond_VEX_W_ctxV ..).1)
      (fun τ => by simp only [Enc.decodeV, ← hW]; exact (cond_VEX_W_ctxV ..).2) rfl _ (by rw [← hu]; rfl)
    · simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hB, Option.getD_some, idx]
    · simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_vmovOut_gpr n r s s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), _)

/-! ## `vmovd`/`vmovq xmm, m32/m64` -/

/-- The `vmovd`/`vmovq` form from memory into `xmm` (for `vmovq`, `VEX.128.F3.0F 7E`, as assemblers emit). -/
def vmovInMemForm : Width → FormName
  | .W32 => .VMOVD_XMMdq_MEMd_1
  | _ => .VMOVQ_XMMdq_MEMq_7E_1

theorem rows_vmovIn_mem (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (m : AddrExpr) (val : Val)
    (hd : d.num < 16) :
    rows (.avx .W64 .W128 (.vmovIn n (.xmm d) (.mem m))) val =
      if d.num < 16 then [vexRow (vmovInMemForm n) 0 [.reg d.num false false, .rmMem m]] else [] := by
  rw [if_pos hd]; rcases hn with rfl | rfl <;> exact if_pos hd

/-- The rows of `vmovd`/`vmovq xmm, mem` at a 32-bit address size: those at 64 bits with a `67`. -/
theorem vmovIn_rows32 {aw : AvxWidth} (n : Width) (d : AvxReg aw) (src : RegOrMem n) (val : Val) :
    rows (.avx .W32 aw (.vmovIn n d src)) val = rows32 src.mem? (vmovInRows aw n d src) := rfl

/-- The rows of `vmovd`/`vmovq xmm, mem` at address size `a`, for `xmm0`..`xmm15`: the VEX row, with a
`67` at 32 bits. -/
theorem vmovIn_mem_rowsA {a : Width} (haw : AddrW a) (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm)
    (m : AddrExpr) (val : Val) (hd : d.num < 16) :
    ∀ q ∈ rows (.avx a .W128 (.vmovIn n (.xmm d) (.mem m))) val,
      q = (vexRow (vmovInMemForm n) 0 [.reg d.num false false, .rmMem m]).withAsz (a == .W32) ∧ d.num < 16 :=
  fun q hq => by
  refine ⟨?_, hd⟩
  rcases haw with rfl | rfl
  · rw [vmovIn_rows32] at hq; unfold rows32 at hq
    split at hq
    · show _ = Row.withAsz _ true
      rcases hn with rfl | rfl <;> simpa [vmovInRows, vmovInMemForm, hd] using hq
    · cases hq
  · rw [rows_vmovIn_mem n hn d m val hd, if_pos hd, List.mem_singleton] at hq
    exact hq

theorem encode_vmovIn_memA {a : Width} (haw : AddrW a) (n : Width) (d : RegMm) (hd : d.num < 16) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx a .W128 (.vmovIn n (.xmm d) (.mem m))) choice val = some e) :
    (n = .W32 ∨ n = .W64) ∧ d.num < 16 ∧ e.form = vmovInMemForm n ∧ VexLayoutA e ∧ e.fields.asz = (a == .W32) ∧
    e.vexF.vvvv = 0 ∧ e.vexF.L = 0 ∧ (n = .W32 → e.vexF.pp = 1 ∧ e.fields.rexW = false) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hn : n = .W32 ∨ n = .W64 := by
    rcases haw with rfl | rfl
    · rw [vmovIn_rows32] at hr; unfold rows32 at hr
      split at hr
      · cases n <;> simp_all [vmovInRows]
      · cases hr
    · rw [show rows (.avx .W64 .W128 (.vmovIn n (.xmm d) (.mem m))) val =
        vmovInRows .W128 n (.xmm d) (.mem m) from rfl] at hr
      cases n <;> simp_all [vmovInRows]
  obtain ⟨rfl, -⟩ := vmovIn_mem_rowsA haw n hn d m val hd row hr
  obtain ⟨hform, hl, hasz, hvf, rest⟩ := encode_vex_mem_row_vvvvA val wide (vmovInMemForm n) d.num hd 0 (by decide) m
    (by rcases hn with rfl | rfl <;> rfl) (by rcases hn with rfl | rfl <;> decide)
    (by rcases hn with rfl | rfl <;> rfl) (by rcases hn with rfl | rfl <;> rfl) _ e hm
  obtain ⟨hpp, vf, hvf', hLf, hWf⟩ := hl.fields
  rw [hform] at hpp hvf'
  refine ⟨hn, hd, hform, hl, hasz, by rw [hvf]; rcases hn with rfl | rfl <;> rfl, ?_, fun h => ?_, wide, rest⟩
  · rcases hn with rfl | rfl <;> simp only [vmovInMemForm, form_encoding, Option.some.injEq] at hvf' <;>
      subst hvf' <;> exact hLf 0 rfl
  · subst h
    simp only [vmovInMemForm, form_encoding, Option.some.injEq] at hvf' hpp
    subst hvf'
    exact ⟨hpp, hWf false rfl⟩

theorem encode_vmovIn_mem (n : Width) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.vmovIn n (.xmm d) (.mem m))) choice val = some e) :
    (n = .W32 ∨ n = .W64) ∧ d.num < 16 ∧ e.form = vmovInMemForm n ∧ VexLayout e ∧ e.vexF.vvvv = 0 ∧
    e.vexF.L = 0 ∧ (n = .W32 → e.vexF.pp = 1 ∧ e.fields.rexW = false) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  have hn : n = .W32 ∨ n = .W64 := by
    obtain ⟨row, hr, -⟩ := mem_encodings (mem_of_encode he)
    rw [show rows (.avx .W64 .W128 (.vmovIn n (.xmm d) (.mem m))) val =
      vmovInRows .W128 n (.xmm d) (.mem m) from rfl] at hr
    cases n <;> simp_all [vmovInRows]
  obtain ⟨hd, hform, hl, hvv, rest⟩ := encode_vex_mem (vmovInMemForm n) d m choice val e _
    (rows_vmovIn_mem n hn d m val hd) (by rcases hn with rfl | rfl <;> rfl) (by rcases hn with rfl | rfl <;> decide)
    (by rcases hn with rfl | rfl <;> rfl) (by rcases hn with rfl | rfl <;> rfl) he
  obtain ⟨hpp, vf, hvf, hLf, hWf⟩ := hl.fields
  rw [hform] at hpp hvf
  refine ⟨hn, hd, hform, hl, hvv, ?_, fun h => ?_, rest⟩
  · rcases hn with rfl | rfl <;> simp only [vmovInMemForm, form_encoding, Option.some.injEq] at hvf <;>
      subst hvf <;> exact hLf 0 rfl
  · subst h
    simp only [vmovInMemForm, form_encoding, Option.some.injEq] at hvf hpp
    subst hvf
    exact ⟨hpp, hWf false rfl⟩

/-- What `vmovd`/`vmovq xmm, mem` does after the read. -/
def vmovInTail (d : RegMm) (n : Int) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Write_XMM (xidx d.num) (Instr_MOV_WDQ n n 128 v) true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem vmovInTail_run (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (nip : BitVec 64) (v : BitVec n.bits) :
    (vmovInTail d n.bits nip ⟨n.bits, v⟩).run (resetStep σ) = .ok ((), vexPost d ((v.setWidth 128).setWidth 512) σ nip) := by
  simp only [vmovInTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_MOV_WDQ_128]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Write_XMM_run_vex _ (popStart_inv σ _ h) hv d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rcases hn with rfl | rfl <;> simp only [Sliceable.slice_mk] <;> congr <;> ext i hi <;> simp [Width.bits] at hi ⊢ <;> omega

/-- The spec's `vmovd`/`vmovq xmm, mem`, up to the memory read. -/
theorem vmovIn_mem_step (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width} (has : dc.address_size = a.bits)
    (hdr : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num) (hc : dc.context.vvvv = Isa.bv 4 0)
    (hL : dc.context.vex_LL = Isa.bv 2 0) (hpp : n = .W32 → dc.context.vex_pp = Isa.bv 2 1)
    (hW1 : n = .W32 → ∀ τ, (cond_VEX_W_1 dc.context).run τ = .ok (false, τ))
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((vmovInMemForm n).run dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (n.bits : Int)).run (resetStep σ)).bind fun r =>
          (vmovInTail d n.bits nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  rcases hn with rfl | rfl
  · rw [show (vmovInMemForm .W32).run = Form.VMOVD_XMMdq_MEMd_1 from FormName.run_VMOVD_XMMdq_MEMd_1]
    simp only [step, Form.VMOVD_XMMdq_MEMd_1, has, hmod, hrm, hip, hdr]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, hc, hL, hpp rfl, (vqchk 0 1 rfl rfl).2]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, hW1 rfl,
      Bool.false_eq_true, ite_false, hvex, Logic.or_bool, Bool.true_or, Outcome.bind_assoc, vmovInTail]
    rfl
  · rw [show (vmovInMemForm .W64).run = Form.VMOVQ_XMMdq_MEMq_7E_1 from FormName.run_VMOVQ_XMMdq_MEMq_7E_1]
    simp only [step, Form.VMOVQ_XMMdq_MEMq_7E_1, has, hmod, hrm, hip, hdr]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, hc, hL, (vqchk 0 1 rfl rfl).1]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
      Bool.false_eq_true, ite_false, hvex, Logic.or_bool, Bool.true_or, Outcome.bind_assoc, vmovInTail]
    rfl

/-- Kraken's `vmovd`/`vmovq xmm, mem`: the load must succeed. -/
theorem interp_vmovIn_mem [Labels] (a n : Width) (d : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.value p = some dp) (post : MachineState → Prop) :
    (Kraken.run (.avx a .W128 (.vmovIn n (.xmm d) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) n.bytes = some i ∧
        post ⟨st.setAvxReg (.xmm d) ((BitVec.ofInt n.bits i).zeroExtend 128), p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, RegOrMem.interp, MachineData.load, Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) n.bytes with
  | none => simp [Effects.All]
  | some i => simp [Effects.All]

/-- Kraken's `vmovd xmm, m32` and `vmovq xmm, m64` match Intel's spec, for `xmm0` to `xmm15` and every
memory operand in scope: both fault when the address is unmapped, and both zero-extend the value into
the destination, up to bit 511. -/
theorem vmovIn_mem_matchesA {a : Width} (haw : AddrW a) (n : Width) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx a .W128 (.vmovIn n (.xmm d) (.mem m))) := by
  refine matches_of_faultVexA _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_vmovIn_memA haw n d hd m choice _ e he).2.2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hn, hd, hform, -, hasz, hvv, hL, hpw, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes,
    h15⟩ := encode_vmovIn_memA haw n d hd m choice _ e he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := vmovIn_mem_step n hn d σ hinv hv (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvv]) (by simp only [Enc.decodeVA, ctxVA, ctxV, hL])
    (fun h => by simp only [Enc.decodeVA, ctxVA, ctxV, (hpw h).1])
    (fun h τ => by simp only [Enc.decodeVA, ← (hpw h).2]; exact (cond_VEX_W_ctxVA ..).2) rfl rfl _ _ _ rfl hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ (n.bits : Int)).run (resetStep σ)).bind fun r =>
        (vmovInTail d n.bits p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtVA, hform]; exact hstep
  have hK := interp_vmovIn_mem a n d m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A n.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_fault_w n ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        _ hl _
  | some i =>
    have hr := vex_rel (.xmm d) ((BitVec.ofInt n.bits i).zeroExtend 128) s₀ σ p.upper _ hinv hrel
      (((BitVec.ofInt n.bits i).setWidth 128).setWidth 512)
      (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512])
      (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
    refine ⟨True, false, fun _ => vexPost d (((BitVec.ofInt n.bits i).setWidth 128).setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg (.xmm d) ((BitVec.ofInt n.bits i).zeroExtend 128), p.upper⟩, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · have hdet := (Logical_Mem_Read_det_w n ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg
        A .Memory_Read (by decide) i hl).bind_det
        (f := fun r => (vmovInTail d n.bits p.upper.toBitVec r.1).run r.2)
        (b := ((), vexPost d (((BitVec.ofInt n.bits i).setWidth 128).setWidth 512) σ p.upper.toBitVec))
        (by rw [vmovInTail_run n hn d hd σ hinv hv _ _]; rfl)
      rw [hrun]
      exact hdet.all P

theorem vmovIn_mem_matches (n : Width) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx .W64 .W128 (.vmovIn n (.xmm d) (.mem m))) :=
  vmovIn_mem_matchesA (.inr rfl) n d hd m

/-! ## `vmovd`/`vmovq m32/m64, xmm` -/

/-- The `vmovd`/`vmovq` form from `xmm` into memory (for `vmovq`, `VEX.128.66.0F D6`, as assemblers emit). -/
def vmovOutMemForm : Width → FormName
  | .W32 => .VMOVD_MEMd_XMMd_1
  | _ => .VMOVQ_MEMq_XMMq_D6_1

theorem rows_vmovOut_mem (n : Width) (hn : n = .W32 ∨ n = .W64) (m : AddrExpr) (s : RegMm) (val : Val)
    (hs : s.num < 16) :
    rows (.avx .W64 .W128 (.vmovOut n (.mem m) (.xmm s))) val =
      if s.num < 16 then [vexRow (vmovOutMemForm n) 0 [.reg s.num false false, .rmMem m]] else [] := by
  rw [if_pos hs]; rcases hn with rfl | rfl <;> exact if_pos hs

/-- The rows of `vmovd`/`vmovq mem, xmm` at a 32-bit address size: those at 64 bits with a `67`. -/
theorem vmovOut_rows32 {aw : AvxWidth} (n : Width) (dst : Dst n) (s : AvxReg aw) (val : Val) :
    rows (.avx .W32 aw (.vmovOut n dst s)) val = rows32 dst.mem? (vmovOutRows aw n dst s) := rfl

/-- The rows of `vmovd`/`vmovq mem, xmm` at address size `a`, for `xmm0`..`xmm15`: the VEX row, with a
`67` at 32 bits. -/
theorem vmovOut_mem_rowsA {a : Width} (haw : AddrW a) (n : Width) (hn : n = .W32 ∨ n = .W64) (m : AddrExpr)
    (s : RegMm) (val : Val) (hs : s.num < 16) :
    ∀ q ∈ rows (.avx a .W128 (.vmovOut n (.mem m) (.xmm s))) val,
      q = (vexRow (vmovOutMemForm n) 0 [.reg s.num false false, .rmMem m]).withAsz (a == .W32) ∧ s.num < 16 :=
  fun q hq => by
  refine ⟨?_, hs⟩
  rcases haw with rfl | rfl
  · rw [vmovOut_rows32] at hq; unfold rows32 at hq
    split at hq
    · show _ = Row.withAsz _ true
      rcases hn with rfl | rfl <;> simpa [vmovOutRows, vmovOutMemForm, hs] using hq
    · cases hq
  · rw [rows_vmovOut_mem n hn m s val hs, if_pos hs, List.mem_singleton] at hq
    exact hq

theorem encode_vmovOut_memA {a : Width} (haw : AddrW a) (n : Width) (m : AddrExpr) (s : RegMm) (hs : s.num < 16)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx a .W128 (.vmovOut n (.mem m) (.xmm s))) choice val = some e) :
    (n = .W32 ∨ n = .W64) ∧ s.num < 16 ∧ e.form = vmovOutMemForm n ∧ VexLayoutA e ∧ e.fields.asz = (a == .W32) ∧
    e.vexF.vvvv = 0 ∧ e.vexF.L = 0 ∧ (n = .W32 → e.fields.rexW = false) ∧ (n = .W64 → e.vexF.pp = 1) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, s.num % 8, rm) ∧ e.fields.rexR = s.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hn : n = .W32 ∨ n = .W64 := by
    rcases haw with rfl | rfl
    · rw [vmovOut_rows32] at hr; unfold rows32 at hr
      split at hr
      · cases n <;> simp_all [vmovOutRows]
      · cases hr
    · rw [show rows (.avx .W64 .W128 (.vmovOut n (.mem m) (.xmm s))) val =
        vmovOutRows .W128 n (.mem m) (.xmm s) from rfl] at hr
      cases n <;> simp_all [vmovOutRows]
  obtain ⟨rfl, -⟩ := vmovOut_mem_rowsA haw n hn m s val hs row hr
  obtain ⟨hform, hl, hasz, hvf, rest⟩ := encode_vex_mem_row_vvvvA val wide (vmovOutMemForm n) s.num hs 0 (by decide) m
    (by rcases hn with rfl | rfl <;> rfl) (by rcases hn with rfl | rfl <;> decide)
    (by rcases hn with rfl | rfl <;> rfl) (by rcases hn with rfl | rfl <;> rfl) _ e hm
  obtain ⟨hpp, vf, hvf', hLf, hWf⟩ := hl.fields
  rw [hform] at hpp hvf'
  refine ⟨hn, hs, hform, hl, hasz, by rw [hvf]; rcases hn with rfl | rfl <;> rfl, ?_, fun h => ?_, fun h => ?_,
    wide, rest⟩
  · rcases hn with rfl | rfl <;> simp only [vmovOutMemForm, form_encoding, Option.some.injEq] at hvf' <;>
      subst hvf' <;> exact hLf 0 rfl
  · subst h
    simp only [vmovOutMemForm, form_encoding, Option.some.injEq] at hvf'
    subst hvf'
    exact hWf false rfl
  · subst h
    simpa [vmovOutMemForm, form_encoding, ppOf] using hpp

theorem encode_vmovOut_mem (n : Width) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.vmovOut n (.mem m) (.xmm s))) choice val = some e) :
    (n = .W32 ∨ n = .W64) ∧ s.num < 16 ∧ e.form = vmovOutMemForm n ∧ VexLayout e ∧ e.vexF.vvvv = 0 ∧
    e.vexF.L = 0 ∧ (n = .W32 → e.fields.rexW = false) ∧ (n = .W64 → e.vexF.pp = 1) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, s.num % 8, rm) ∧ e.fields.rexR = s.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  have hn : n = .W32 ∨ n = .W64 := by
    obtain ⟨row, hr, -⟩ := mem_encodings (mem_of_encode he)
    rw [show rows (.avx .W64 .W128 (.vmovOut n (.mem m) (.xmm s))) val =
      vmovOutRows .W128 n (.mem m) (.xmm s) from rfl] at hr
    cases n <;> simp_all [vmovOutRows]
  obtain ⟨hs, hform, hl, hvv, rest⟩ := encode_vex_mem (vmovOutMemForm n) s m choice val e _
    (rows_vmovOut_mem n hn m s val hs) (by rcases hn with rfl | rfl <;> rfl) (by rcases hn with rfl | rfl <;> decide)
    (by rcases hn with rfl | rfl <;> rfl) (by rcases hn with rfl | rfl <;> rfl) he
  obtain ⟨hpp, vf, hvf, hLf, hWf⟩ := hl.fields
  rw [hform] at hpp hvf
  refine ⟨hn, hs, hform, hl, hvv, ?_, fun h => ?_, fun h => ?_, rest⟩
  · rcases hn with rfl | rfl <;> simp only [vmovOutMemForm, form_encoding, Option.some.injEq] at hvf <;>
      subst hvf <;> exact hLf 0 rfl
  · subst h
    simp only [vmovOutMemForm, form_encoding, Option.some.injEq] at hvf
    subst hvf
    exact hWf false rfl
  · subst h
    simpa [vmovOutMemForm, form_encoding, ppOf] using hpp

/-- The spec's `vmovd`/`vmovq mem, xmm`, up to the store. -/
theorem vmovOut_mem_step (n : Width) (hn : n = .W32 ∨ n = .W64) (s : RegMm) (hs : s.num < 16) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (dc : Decode) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width} (has : dc.address_size = a.bits)
    (hdr : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx s.num) (hc : dc.context.vvvv = Isa.bv 4 0)
    (hL : dc.context.vex_LL = Isa.bv 2 0) (hpp : n = .W64 → dc.context.vex_pp = Isa.bv 2 1)
    (hW1 : n = .W32 → ∀ τ, (cond_VEX_W_1 dc.context).run τ = .ok (false, τ))
    (hl : dc.context.lock_prefix_present = false)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((vmovOutMemForm n).run dc)).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨n.bits, (σ.zmm s.fin).setWidth n.bits⟩).run (popStart σ nip)).bind
          fun r => setMemTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  rcases hn with rfl | rfl
  · rw [show (vmovOutMemForm .W32).run = Form.VMOVD_MEMd_XMMd_1 from FormName.run_VMOVD_MEMd_XMMd_1]
    simp only [step, Form.VMOVD_MEMd_XMMd_1, has, hmod, hrm, hip, hdr]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, Read_XMM_run _ hτ s hs, hc, hL, (vqchk 0 1 rfl rfl).1]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, hW1 rfl,
      Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOV_WDQ_32, slice_xmm_32]
    rfl
  · rw [show (vmovOutMemForm .W64).run = Form.VMOVQ_MEMq_XMMq_D6_1 from FormName.run_VMOVQ_MEMq_XMMq_D6_1]
    simp only [step, Form.VMOVQ_MEMq_XMMq_D6_1, has, hmod, hrm, hip, hdr]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, Read_XMM_run _ hτ s hs, hc, hL, hpp rfl, (vqchk 0 1 rfl rfl).2]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
      Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOV_WDQ_64, slice_xmm_64]
    rfl

/-- Kraken's `vmovd`/`vmovq mem, xmm`: the store must succeed. -/
theorem interp_vmovOut_mem [Labels] (a n : Width) (m : AddrExpr) (s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.value p = some dp) (post : MachineState → Prop) :
    (Kraken.run (.avx a .W128 (.vmovOut n (.mem m) (.xmm s))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) n.bytes = some j) ∧
      post (movMemK n (memAddrA a st.regs.get64 p.upper.toBitVec m dp) ((st.zmms.get (.xmm s)).take n.bits) st p.upper) := by
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, MachineData.set, Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.store,
    Effects.All_require_write_access]
  split
  · rename_i j hj; simp only [Effects.All, hj]; exact ⟨fun h => ⟨⟨j, rfl⟩, h⟩, fun h => h.2⟩
  · rename_i hj; simp [Effects.All, hj]

/-- Kraken's `vmovd m32, xmm` and `vmovq m64, xmm` match Intel's spec, for `xmm0` to `xmm15` and every
memory operand in scope: both store the low 32 or 64 bits, and fault when the address is unmapped. -/
theorem vmovOut_mem_matchesA {a : Width} (haw : AddrW a) (n : Width) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    MatchesSDM (.avx a .W128 (.vmovOut n (.mem m) (.xmm s))) := by
  refine matches_of_faultVexA _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_vmovOut_memA haw n m s hs choice _ e he).2.2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hn, hs, hform, -, hasz, hvv, hL, hw32, hp64, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre,
    hbytes, h15⟩ := encode_vmovOut_memA haw n m s hs choice _ e he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := vmovOut_mem_step n hn s hs σ hinv hv (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvv]) (by simp only [Enc.decodeVA, ctxVA, ctxV, hL])
    (fun h => by simp only [Enc.decodeVA, ctxVA, ctxV, hp64 h])
    (fun h τ => by simp only [Enc.decodeVA, ← hw32 h]; exact (cond_VEX_W_ctxVA ..).2) rfl _ _ _ rfl hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm s.fin).setWidth n.bits = (s₀.zmms.get (.xmm s)).take n.bits := by
    rw [xmm_take n hn, hrel.zmm]
  rw [hx] at hstep
  generalize hv' : (s₀.zmms.get (.xmm s)).take n.bits = v at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨n.bits, v⟩).run (popStart σ p.upper.toBitVec)).bind
        fun r => setMemTail.run r.2 := by
    simp only [Sdm.runAtVA, hform]; exact hstep
  refine ⟨∃ j, Mem.loadInt s₀.dmem A n.bytes = some j, false,
    fun _ => movMemPost n A v σ p.upper.toBitVec, fun _ => movMemK n A v s₀ p.upper, fun post => ?_,
    fun hQ P => ?_, fun ⟨j, hj⟩ => ?_⟩
  · rw [interp_vmovOut_mem a n m s s₀ p dp hdp post, hA, hv']; simp [Pick.all]
  · cases hl : Mem.loadInt s₀.dmem A n.bytes with
    | some j => exact absurd ⟨j, hl⟩ hQ
    | none =>
      rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Write_fault_w n _ (popStart_inv σ _ hinv) s₀.dmem hrel.mem seg hseg A hl v _
  · have hr := movMem_rel n A v s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    have hdet := (Logical_Mem_Write_det_w n _ (popStart_inv σ p.upper.toBitVec hinv) s₀.dmem hrel.mem hrel.memLow
      seg hseg A j hj v).bind_det (f := fun r => setMemTail.run r.2) (b := ((), movMemPost n A v σ p.upper.toBitVec))
      (by simp only [setMemTail, run_bind, run_Branch_Taken, Outcome.bind]; rfl)
    rw [hrun]
    exact hdet.all P

theorem vmovOut_mem_matches (n : Width) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    MatchesSDM (.avx .W64 .W128 (.vmovOut n (.mem m) (.xmm s))) :=
  vmovOut_mem_matchesA (.inr rfl) n m s hs

/-! ## Placement -/

theorem vmovIn_gpr_placeable (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (hd : d.num < 16) (r : Reg64) :
    Placeable (.avx .W64 .W128 (.vmovIn n (.xmm d) (.reg (.low r n)))) :=
  placeable_of_one_row _ (vexRow (vmovInGprForm n) 0 [.reg d.num false false, .rmReg r.num false false]) fun _ => by
    show vmovInRows .W128 n (.xmm d) (.reg (.low r n)) = _
    rcases hn with rfl | rfl <;> simp [vmovInRows, vmovInGprForm, hd]

theorem vmovOut_gpr_placeable (n : Width) (hn : n = .W32 ∨ n = .W64) (r : Reg64) (s : RegMm) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (.vmovOut n (.reg (.low r n)) (.xmm s))) :=
  placeable_of_one_row _ (vexRow (vmovOutGprForm n) 0 [.reg s.num false false, .rmReg r.num false false]) fun _ => by
    show vmovOutRows .W128 n (.reg (.low r n)) (.xmm s) = _
    rcases hn with rfl | rfl <;> simp [vmovOutRows, vmovOutGprForm, hs]

theorem vmovIn_mem_placeable (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (.vmovIn n (.xmm d) (.mem m))) :=
  placeable_of_one_row _ (vexRow (vmovInMemForm n) 0 [.reg d.num false false, .rmMem m]) fun _ => by
    simp [rows_vmovIn_mem n hn d m _ hd, hd]

theorem vmovOut_mem_placeable (n : Width) (hn : n = .W32 ∨ n = .W64) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (.vmovOut n (.mem m) (.xmm s))) :=
  placeable_of_one_row _ (vexRow (vmovOutMemForm n) 0 [.reg s.num false false, .rmMem m]) fun _ => by
    simp [rows_vmovOut_mem n hn m s _ hs, hs]

end KrakenSDM.Spec
