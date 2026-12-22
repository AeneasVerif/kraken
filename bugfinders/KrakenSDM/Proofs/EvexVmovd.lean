module

public import KrakenSDM.Proofs.EvexMov
public import KrakenSDM.Proofs.Vmovd

open Kraken.X64

/-!
# `vmovd` and `vmovq` with EVEX (`xmm16` to `xmm31`)

Kraken's `vmovd`/`vmovq` on `xmm16` to `xmm31`, which only EVEX encodes, against the spec's EVEX
forms, in every shape `Proofs/Vmovd.lean` proves for VEX:

- into `xmm` from a 32- or 64-bit register (`EVEX.128.66.0F.W0/W1 6E /r`) or memory operand
  (`EVEX.128.66.0F.W0/W1 6E /r`, as the GNU assembler emits for both sizes);
- out of `xmm` into a 32- or 64-bit register or memory operand (`EVEX.128.66.0F.W0/W1 7E /r`);
- `vmovq xmm, xmm` with either register above `xmm15`: `EVEX.128.F3.0F.W1 7E /r` (as the GNU
  assembler emits) or `EVEX.128.66.0F.W1 D6 /r`.

The forms' bodies are those of the VEX forms, with the EVEX register indices (`EVEX.R'`, and for an
`r/m` vector register `EVEX.X`) and EVEX's checks of `EVEX.b`, `EVEX.V'`, `EVEX.aaa` and `EVEX.L'L`,
which pass on the encoder's fields (`evmov_chk`); the memory forms use the compressed displacement
(`disp8*N` with `N` the element size, `ea_memN`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The checks of the EVEX `vmovd`/`vmovq` forms, with and without `EVEX.pp = 66`. -/
theorem evmov_chk (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) (hb : c.evex_b = Isa.bv 1 0)
    (hL : c.vex_LL = Isa.bv 2 0) (hvv : c.vvvv = Isa.bv 4 0) (hv4 : c.evex_v4 = Isa.bv 1 0)
    (haaa : c.evex_aaa = Isa.bv 3 0) :
    (Logic.not (Logic.and (Logic.and (Logic.and (Logic.and (Logic.and (IsaEq.eq c.evex_b (Isa.bv 1 0x0)) (IsaEq.eq c.vex_LL (Isa.bv 2 0x0))) (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1))) (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7))) (IsaEq.eq c.evex_v4 (Isa.bv 1 0x0))) (IsaEq.eq c.evex_aaa (Isa.bv 3 0x0)))) = false ∧
    (Logic.not (Logic.and (Logic.and (Logic.and (Logic.and (Logic.and (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0))) (IsaEq.eq c.vex_LL (Isa.bv 2 0x0))) (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1))) (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7))) (IsaEq.eq c.evex_v4 (Isa.bv 1 0x0))) (IsaEq.eq c.evex_aaa (Isa.bv 3 0x0)))) = false := by
  rw [hpp, hb, hL, hvv, hv4, haaa]; decide

theorem evmov_chkA (c : Instruction_Context) (hb : c.evex_b = Isa.bv 1 0)
    (hL : c.vex_LL = Isa.bv 2 0) (hvv : c.vvvv = Isa.bv 4 0) (hv4 : c.evex_v4 = Isa.bv 1 0)
    (haaa : c.evex_aaa = Isa.bv 3 0) :
    (Logic.not (Logic.and (Logic.and (Logic.and (Logic.and (Logic.and (IsaEq.eq c.evex_b (Isa.bv 1 0x0)) (IsaEq.eq c.vex_LL (Isa.bv 2 0x0))) (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1))) (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7))) (IsaEq.eq c.evex_v4 (Isa.bv 1 0x0))) (IsaEq.eq c.evex_aaa (Isa.bv 3 0x0)))) = false := by
  rw [hb, hL, hvv, hv4, haaa]; decide

theorem cond_VEX_W_ctxE (ds : Segment) (R X B : Nat) (W : Bool) (V L pp : Nat) (apx : Bool) (τ : St) :
    (cond_VEX_W_0 (ctxE ds R X B W V L pp apx)).run τ = .ok (!W, τ) ∧
      (cond_VEX_W_1 (ctxE ds R X B W V L pp apx)).run τ = .ok (W, τ) := by
  cases W <;> exact ⟨rfl, rfl⟩

theorem cond_VEX_W_ctxEA (ds : Segment) (asz : Bool) (R X B : Nat) (W : Bool) (V L pp : Nat) (apx : Bool) (τ : St) :
    (cond_VEX_W_0 (ctxEA ds asz R X B W V L pp apx)).run τ = .ok (!W, τ) ∧
      (cond_VEX_W_1 (ctxEA ds asz R X B W V L pp apx)).run τ = .ok (W, τ) := by
  cases W <;> exact ⟨rfl, rfl⟩

/-- The EVEX `vmovd`/`vmovq` form from a general-purpose register into `xmm`. -/
def vmovInGprFormE : Width → FormName
  | .W32 => .VMOVD_XMMu32_GPR32u32_AVX512_1
  | _ => .VMOVQ_XMMu64_GPR64u64_AVX512

theorem encode_vmovIn_gprE (n : Width) (d : RegMm) (hd : ¬ d.num < 16) (r : Reg64) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx .W64 .W128 (.vmovIn n (.xmm d) (.reg (.low r n)))) choice val = some e) :
    (n = .W32 ∨ n = .W64) ∧ e.bytes.length = e.ipOffset ∧ EvexLayout e ∧ e.evexF.vvvv = 0 ∧
      e.evexF.L = 0 ∧ e.evexF.pp = 1 ∧ e.fields.rexW = (n == .W64) ∧ e.form = vmovInGprFormE n ∧
      e.fields.modrm = some (3, d.num % 8, r.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = r.num / 8 ∧
      e.fields.rexX = 0 := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 .W128 (.vmovIn n (.xmm d) (.reg (.low r n)))) val =
    vmovInRows .W128 n (.xmm d) (.reg (.low r n)) from rfl] at hr
  have hd32 := RegMm.num_lt32 d
  have hr16 := Reg64.num_lt r
  cases n <;>
    simp only [vmovInRows, hd, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals
    subst hr
    have hl := evexRow_layout _ _ _ _ _ e false hm (by decide) (by decide) (by simp [Place.okE]; omega) rfl
      (by simp [FormName.digits, form_encoding, Place.shape, Covers]) (fun _ => by simp [Place.kind, form_encoding])
    simp only [Row.encode, evexRow, FormName.digits, form_encoding, List.nil_append, List.foldlM, Place.apply,
      Option.getD_none, Fields.finish, Fields.rex?] at hm
    simp at hm
    subst hm
    refine ⟨by simp, by simp, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem vmovIn_gpr_runE (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (r : Reg64)
    (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (hrm : dc.context.rex_b4 ++ dc.context.rex_b3 ++ dc.rm = idx r)
    (hreg : Isa.Unsigned (dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg) = (d.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (hL : dc.context.vex_LL = Isa.bv 2 0) (hvv : dc.context.vvvv = Isa.bv 4 0) (hv4 : dc.context.evex_v4 = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hW0 : ∀ τ, (cond_VEX_W_0 dc.context).run τ = .ok (!(n == .W64), τ))
    (hW1 : ∀ τ, (cond_VEX_W_1 dc.context).run τ = .ok (n == .W64, τ))
    (hl : dc.context.lock_prefix_present = false)
    (he : dc.context.evex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step ((vmovInGprFormE n).run dc)).run σ =
      .ok ((), vexPost d ((((σ.gpr r.fin).setWidth n.bits).setWidth 128).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  have hlma := hτ.longMode.2; have hcs := hτ.cs64
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hc := evmov_chk dc.context hpp hb hL hvv hv4 haaa
  rcases hn with rfl | rfl <;>
  first
    | rw [show (vmovInGprFormE .W32).run = Form.VMOVD_XMMu32_GPR32u32_AVX512_1 from
        FormName.run_VMOVD_XMMu32_GPR32u32_AVX512_1]
    | rw [show (vmovInGprFormE .W64).run = Form.VMOVQ_XMMu64_GPR64u64_AVX512 from
        FormName.run_VMOVQ_XMMu64_GPR64u64_AVX512]
  all_goals
    simp only [step, Form.VMOVD_XMMu32_GPR32u32_AVX512_1, Form.VMOVQ_XMMu64_GPR64u64_AVX512, hip, hrm, run_bind,
      run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl,
      Read_GPR_run _ hlma hcs]
    simp only [Outcome.bind, hc.1, hc.2, cond_LockPrefix_run, hl, m1, m2, m3, c3, hW0, hW1,
      run_bind, Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true,
      (by decide : (Width.W32 == Width.W64) = false), (by decide : (Width.W64 == Width.W64) = true), Bool.not_true,
      Instr_MOV_WDQ_128]
    rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
      Write_XMM_idx _ (popStart_inv σ _ h) hv d _ hreg]
    simp only [Outcome.bind, run_Branch_Taken]
    rfl

/-- Kraken's `vmovd xmm, r32` and `vmovq xmm, r64` match Intel's spec for `xmm16` to `xmm31` (EVEX). -/
theorem vmovIn_gpr_matchesE (n : Width) (d : RegMm) (hd : ¬ d.num < 16) (r : Reg64) :
    MatchesSDM (.avx .W64 .W128 (.vmovIn n (.xmm d) (.reg (.low r n)))) := by
  refine matches_of_stepEvex _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, hl, -⟩ := encode_vmovIn_gprE n d hd r choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hn, hlen, -, hvv, hL, hpp, hW, hf, hrm, hR, hB, hX⟩ := encode_vmovIn_gprE n d hd r choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr16 := Reg64.num_lt r
  have hr := vex_rel (.xmm d) ((s₀.regs.get (.low r n)).zeroExtend 128) s₀ σ p.upper _ hinv hrel
    ((((σ.gpr r.fin).setWidth n.bits).setWidth 128).setWidth 512)
    (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512, Reg64s.get_low, hrel.gpr])
    (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
  have hrun : Sdm.runAtE e p.lower.toBitVec σ =
      .ok ((), vexPost d ((((σ.gpr r.fin).setWidth n.bits).setWidth 128).setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf]
    refine vmovIn_gpr_runE n hn d r σ hinv hv _ ?_ ?_ (by simp only [Enc.decodeE, ctxE, hpp]) rfl
      (by simp only [Enc.decodeE, ctxE, hL]) (by simp only [Enc.decodeE, ctxE, hvv])
      (by simp only [Enc.decodeE, ctxE, hvv]) rfl
      (fun τ => by simp only [Enc.decodeE, ← hW]; exact (cond_VEX_W_ctxE ..).1)
      (fun τ => by simp only [Enc.decodeE, ← hW]; exact (cond_VEX_W_ctxE ..).2) rfl rfl _ (by rw [← hu]; rfl)
    · simp only [Enc.decodeE, Enc.decode, ctxE, ctx0, hrm, hB, Option.getD_some, idx]
      rw [Nat.mod_eq_of_lt (by omega : r.num / 8 < 2)]
    · simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_vmovIn_gpr n d r s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), _)

/-- The EVEX `vmovd`/`vmovq` form from `xmm` into a general-purpose register. -/
def vmovOutGprFormE : Width → FormName
  | .W32 => .VMOVD_GPR32u32_XMMu32_AVX512_1
  | _ => .VMOVQ_GPR64u64_XMMu64_AVX512

theorem encode_vmovOut_gprE (n : Width) (r : Reg64) (s : RegMm) (hs : ¬ s.num < 16) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx .W64 .W128 (.vmovOut n (.reg (.low r n)) (.xmm s))) choice val = some e) :
    (n = .W32 ∨ n = .W64) ∧ e.bytes.length = e.ipOffset ∧ EvexLayout e ∧ e.evexF.vvvv = 0 ∧
      e.evexF.L = 0 ∧ e.evexF.pp = 1 ∧ e.fields.rexW = (n == .W64) ∧ e.form = vmovOutGprFormE n ∧
      e.fields.modrm = some (3, s.num % 8, r.num % 8) ∧ e.fields.rexR = s.num / 8 ∧ e.fields.rexB = r.num / 8 ∧
      e.fields.rexX = 0 := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 .W128 (.vmovOut n (.reg (.low r n)) (.xmm s))) val =
    vmovOutRows .W128 n (.reg (.low r n)) (.xmm s) from rfl] at hr
  have hs32 := RegMm.num_lt32 s
  have hr16 := Reg64.num_lt r
  cases n <;>
    simp only [vmovOutRows, hs, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals
    subst hr
    have hl := evexRow_layout _ _ _ _ _ e false hm (by decide) (by decide) (by simp [Place.okE]; omega) rfl
      (by simp [FormName.digits, form_encoding, Place.shape, Covers]) (fun _ => by simp [Place.kind, form_encoding])
    simp only [Row.encode, evexRow, FormName.digits, form_encoding, List.nil_append, List.foldlM, Place.apply,
      Option.getD_none, Fields.finish, Fields.rex?] at hm
    simp at hm
    subst hm
    refine ⟨by simp, by simp, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem vmovOut_gpr_runE (n : Width) (hn : n = .W32 ∨ n = .W64) (r : Reg64) (s : RegMm)
    (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (hrm : dc.context.rex_b4 ++ dc.context.rex_b3 ++ dc.rm = idx r)
    (hreg : Isa.Unsigned (dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg) = (s.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (hL : dc.context.vex_LL = Isa.bv 2 0) (hvv : dc.context.vvvv = Isa.bv 4 0) (hv4 : dc.context.evex_v4 = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hW0 : ∀ τ, (cond_VEX_W_0 dc.context).run τ = .ok (!(n == .W64), τ))
    (hW1 : ∀ τ, (cond_VEX_W_1 dc.context).run τ = .ok (n == .W64, τ))
    (hl : dc.context.lock_prefix_present = false) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step ((vmovOutGprFormE n).run dc)).run σ =
      .ok ((), regPost n r ((σ.zmm s.fin).setWidth n.bits) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  have hlma := hτ.longMode.2; have hcs := hτ.cs64
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hc := evmov_chk dc.context hpp hb hL hvv hv4 haaa
  rcases hn with rfl | rfl <;>
  first
    | rw [show (vmovOutGprFormE .W32).run = Form.VMOVD_GPR32u32_XMMu32_AVX512_1 from
        FormName.run_VMOVD_GPR32u32_XMMu32_AVX512_1]
    | rw [show (vmovOutGprFormE .W64).run = Form.VMOVQ_GPR64u64_XMMu64_AVX512 from
        FormName.run_VMOVQ_GPR64u64_XMMu64_AVX512]
  all_goals
    simp only [step, Form.VMOVD_GPR32u32_XMMu32_AVX512_1, Form.VMOVQ_GPR64u64_XMMu64_AVX512, hip, hrm, run_bind,
      run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [Read_XMM_idx _ hτ s _ hreg, Outcome.bind, hc.1, hc.2, cond_LockPrefix_run, hl,
      m1, m2, m3, c3, hW0, hW1, run_bind, Bool.false_eq_true, ite_false, run_Next_IP_write,
      (by decide : (Width.W32 == Width.W64) = false), (by decide : (Width.W64 == Width.W64) = true), Bool.not_true,
      Instr_MOV_WDQ_32, Instr_MOV_WDQ_64]
    first
      | rw [Write_GPR_run_w32 _ (by exact hlma) (by exact hcs) r]
      | rw [Write_GPR_run_w64 _ (by exact hlma) (by exact hcs) r]
    simp only [Outcome.bind, run_Branch_Taken, resetStep, slice_xmm_32, slice_xmm_64]
    rfl

/-- Kraken's `vmovd r32, xmm` and `vmovq r64, xmm` match Intel's spec for `xmm16` to `xmm31` (EVEX). -/
theorem vmovOut_gpr_matchesE (n : Width) (r : Reg64) (s : RegMm) (hs : ¬ s.num < 16) :
    MatchesSDM (.avx .W64 .W128 (.vmovOut n (.reg (.low r n)) (.xmm s))) := by
  refine matches_of_stepEvex _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, hl, -⟩ := encode_vmovOut_gprE n r s hs choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hn, hlen, -, hvv, hL, hpp, hW, hf, hrm, hR, hB, hX⟩ := encode_vmovOut_gprE n r s hs choice _ e he
  have hw : Wide n := by rcases hn with rfl | rfl <;> trivial
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr16 := Reg64.num_lt r
  have hx : (σ.zmm s.fin).setWidth n.bits = (s₀.zmms.get (.xmm s)).take n.bits := by
    rw [xmm_take n hn, hrel.zmm]
  have hr := regPost_rel n hw r ((s₀.zmms.get (.xmm s)).take n.bits) s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAtE e p.lower.toBitVec σ =
      .ok ((), regPost n r ((s₀.zmms.get (.xmm s)).take n.bits) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, ← hx]
    refine vmovOut_gpr_runE n hn r s σ hinv hv _ ?_ ?_ (by simp only [Enc.decodeE, ctxE, hpp]) rfl
      (by simp only [Enc.decodeE, ctxE, hL]) (by simp only [Enc.decodeE, ctxE, hvv])
      (by simp only [Enc.decodeE, ctxE, hvv]) rfl
      (fun τ => by simp only [Enc.decodeE, ← hW]; exact (cond_VEX_W_ctxE ..).1)
      (fun τ => by simp only [Enc.decodeE, ← hW]; exact (cond_VEX_W_ctxE ..).2) rfl _ (by rw [← hu]; rfl)
    · simp only [Enc.decodeE, Enc.decode, ctxE, ctx0, hrm, hB, Option.getD_some, idx]
      rw [Nat.mod_eq_of_lt (by omega : r.num / 8 < 2)]
    · simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_vmovOut_gpr n r s s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), _)

/-- What `evexRow` needs of a form with a register in `ModRM.reg` and memory in `ModRM.r/m`, `EVEX.W`
being `W`. -/
structure EvexMemFormW (f : FormName) (W : Bool) : Prop where
  ok : f.encoding.evexOk = true
  digits : f.digits = []
  modrm : f.encoding.modrm = some none
  memory : f.encoding.memory = true
  w : (f.encoding.vex.getD { L := none, W := none, z := none }).W.getD false = W

/-- `encode_evex_mem` at either `EVEX.W`. -/
theorem encode_evex_memW (f : FormName) (W : Bool) (r : Nat) (hr : r < 32) (m : AddrExpr) (choice : Nat) (val : Val)
    (e : Enc) (i : Instr) (hrows : rows i val = [evexRow f 0 [.reg r false false, .evexMem f m]])
    (hf : EvexMemFormW f W) (he : encode i choice val = some e) :
    e.form = f ∧ EvexLayout e ∧ e.evexF.vvvv = 0 ∧ e.evexF = evexFieldsOf f 0 ∧ e.fields.rexW = W ∧
    ∃ wide md rm b x tail, memFieldsN val wide f.encoding.disp8n m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, r % 8, rm) ∧ e.fields.rexR = r / 8 ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨rw', hrw, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [hrows, List.mem_singleton] at hrw
  subst hrw
  have hl := evexRow_layout _ _ _ _ _ e true hm hf.ok (by decide) (by simp [Place.okE, Place.evexMem, hr]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Place.evexMem, Covers])
    (fun _ => by simp [Place.kind, Place.evexMem, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, Place.evexMem] at hm
  cases hmf : memFieldsN val wide f.encoding.disp8n m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    obtain ⟨mod', t', hmf', -, ht⟩ := memFieldsN_some val wide _ m md rm b x tail hmf
    obtain ⟨-, -, hb, -⟩ := memFields_bounds val wide m mod' rm b x t' hmf'
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?, hf.w] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨rfl, hl, rfl, rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, hb, _, rfl, by simp, ?_⟩
    simp [Fields.evexBytes]; omega

/-- `encode_evex_memW` for an instruction whose rows are the one EVEX row with a `67` if `a`. -/
theorem encode_evex_memWA (f : FormName) (W : Bool) (r : Nat) (hr : r < 32) (m : AddrExpr) (choice : Nat)
    (val : Val) (e : Enc) (i : Instr) (a : Bool)
    (hrows : ∀ q ∈ rows i val, q = (evexRow f 0 [.reg r false false, .evexMem f m]).withAsz a)
    (hf : EvexMemFormW f W) (he : encode i choice val = some e) :
    e.form = f ∧ EvexLayoutA e ∧ e.fields.asz = a ∧ e.evexF.vvvv = 0 ∧ e.evexF = evexFieldsOf f 0 ∧
    e.fields.rexW = W ∧
    ∃ wide md rm b x tail, memFieldsN val wide f.encoding.disp8n m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, r % 8, rm) ∧ e.fields.rexR = r / 8 ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨rw', hrw, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain rfl := hrows rw' hrw
  obtain ⟨hl, ha⟩ := evexRow_layoutA _ _ _ _ _ a e true hm hf.ok (by decide)
    (by simp [Place.okE, Place.evexMem, hr]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Place.evexMem, Covers])
    (fun _ => by simp [Place.kind, Place.evexMem, hf.memory])
  simp only [Row.encode, Row.withAsz, evexRow, hf.digits, List.nil_append, Place.evexMem] at hm
  cases hmf : memFieldsN val wide f.encoding.disp8n m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    obtain ⟨mod', t', hmf', -, ht⟩ := memFieldsN_some val wide _ m md rm b x tail hmf
    obtain ⟨-, -, hb, -⟩ := memFields_bounds val wide m mod' rm b x t' hmf'
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?, hf.w] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨rfl, hl, ha, rfl, rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, hb, _, rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes] <;> omega

/-- The EVEX `vmovd`/`vmovq` form from memory into `xmm` (`66.0F 6E`, as the GNU assembler emits). -/
def vmovInMemFormE : Width → FormName
  | .W32 => .VMOVD_XMMu32_MEMu32_AVX512_1
  | _ => .VMOVQ_XMMu64_MEMu64_AVX512_0

theorem vmovInMemFormE_ok (n : Width) (hn : n = .W32 ∨ n = .W64) :
    EvexMemFormW (vmovInMemFormE n) (n == .W64) ∧ (vmovInMemFormE n).encoding.disp8n = n.bytes ∧
      evexFieldsOf (vmovInMemFormE n) 0 = { mmm := 1, L := 0, pp := 1, vvvv := 0 } := by
  rcases hn with rfl | rfl <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem rows_vmovIn_memE (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (hd : ¬ d.num < 16) (m : AddrExpr)
    (val : Val) :
    rows (.avx .W64 .W128 (.vmovIn n (.xmm d) (.mem m))) val =
      [evexRow (vmovInMemFormE n) 0 [.reg d.num false false, .evexMem (vmovInMemFormE n) m]] := by
  rcases hn with rfl | rfl <;> exact if_neg hd

theorem rows_vmovIn_memEA {a : Width} (haw : AddrW a) (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm)
    (hd : ¬ d.num < 16) (m : AddrExpr) (val : Val) :
    ∀ q ∈ rows (.avx a .W128 (.vmovIn n (.xmm d) (.mem m))) val,
      q = (evexRow (vmovInMemFormE n) 0 [.reg d.num false false, .evexMem (vmovInMemFormE n) m]).withAsz (a == .W32) := by
  intro q hq
  rcases haw with rfl | rfl
  · rw [vmovIn_rows32, show vmovInRows .W128 n (.xmm d) (.mem m) = rows (.avx .W64 .W128 (.vmovIn n (.xmm d) (.mem m))) val
      from rfl, rows_vmovIn_memE n hn d hd m val] at hq
    unfold rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [rows_vmovIn_memE n hn d hd m val, List.mem_singleton] at hq; exact hq

/-- What EVEX `vmovd`/`vmovq xmm, mem` does after the read. -/
def vmovInTailE (dst : Bits) (n : Int) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Write_XMM dst (Instr_MOV_WDQ n n 128 v) true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem vmovInTailE_run (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (dst : Bits)
    (hdst : Isa.Unsigned dst = (d.num : Int)) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (nip : BitVec 64) (v : BitVec n.bits) :
    (vmovInTailE dst n.bits nip ⟨n.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((v.setWidth 128).setWidth 512) σ nip) := by
  simp only [vmovInTailE, run_bind, Outcome.bind, run_Next_IP_write, Instr_MOV_WDQ_128]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Write_XMM_idx _ (popStart_inv σ _ h) hv d _ hdst]
  simp only [Outcome.bind, run_Branch_Taken]
  rcases hn with rfl | rfl <;> simp only [Sliceable.slice_mk] <;> congr <;> ext i hi <;> simp [Width.bits] at hi ⊢ <;> omega

/-- The spec's EVEX `vmovd`/`vmovq xmm, mem`, up to the memory read. -/
theorem vmovIn_mem_stepE (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width} (has : dc.address_size = a.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (hL : dc.context.vex_LL = Isa.bv 2 0) (hvv : dc.context.vvvv = Isa.bv 4 0) (hv4 : dc.context.evex_v4 = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hW0 : ∀ τ, (cond_VEX_W_0 dc.context).run τ = .ok (!(n == .W64), τ))
    (hW1 : ∀ τ, (cond_VEX_W_1 dc.context).run τ = .ok (n == .W64, τ))
    (hl : dc.context.lock_prefix_present = false) (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (n.bytes : Int) a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((vmovInMemFormE n).run dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (n.bits : Int)).run (resetStep σ)).bind fun r =>
          (vmovInTailE (dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg) n.bits nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hc := evmov_chk dc.context hpp hb hL hvv hv4 haaa
  rcases hn with rfl | rfl
  · rw [show (vmovInMemFormE .W32).run = Form.VMOVD_XMMu32_MEMu32_AVX512_1 from
      FormName.run_VMOVD_XMMu32_MEMu32_AVX512_1]
    simp only [step, Form.VMOVD_XMMu32_MEMu32_AVX512_1, has, hmod, hrm, hip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [show Isa.div (32 : Int) 8 = .ok ((Width.W32.bytes : Nat) : Int) from rfl, run_lift_ok, Outcome.bind]
    rw [hE]
    simp only [Outcome.bind, hH, hc.1, hc.2]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, hW0, hW1,
      Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, vmovInTailE,
      (by decide : (Width.W32 == Width.W64) = false), Bool.not_false, Bool.not_true]
    rfl
  · rw [show (vmovInMemFormE .W64).run = Form.VMOVQ_XMMu64_MEMu64_AVX512_0 from
      FormName.run_VMOVQ_XMMu64_MEMu64_AVX512_0]
    simp only [step, Form.VMOVQ_XMMu64_MEMu64_AVX512_0, has, hmod, hrm, hip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [show Isa.div (64 : Int) 8 = .ok ((Width.W64.bytes : Nat) : Int) from rfl, run_lift_ok, Outcome.bind]
    rw [hE]
    simp only [Outcome.bind, hH, hc.1, hc.2]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, hW0, hW1,
      Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, vmovInTailE,
      (by decide : (Width.W64 == Width.W64) = true), Bool.not_false, Bool.not_true]
    rfl

/-- Kraken's `vmovd xmm, m32` and `vmovq xmm, m64` match Intel's spec for `xmm16` to `xmm31` (EVEX),
for every memory operand in scope (compressed displacement). -/
theorem vmovIn_mem_matchesEA {a : Width} (haw : AddrW a) (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm)
    (hd : ¬ d.num < 16) (m : AddrExpr) : MatchesSDM (.avx a .W128 (.vmovIn n (.xmm d) (.mem m))) := by
  have hd32 := RegMm.num_lt32 d
  obtain ⟨hfw, hn8, hev⟩ := vmovInMemFormE_ok n hn
  refine matches_of_faultEvexA _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_evex_memWA _ _ _ hd32 m choice _ e _ (a == .W32) (rows_vmovIn_memEA haw n hn d hd m _) hfw he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hF, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_evex_memWA _ _ _ hd32 m choice _ e _ (a == .W32) (rows_vmovIn_memEA haw n hn d hd m _) hfw he
  rw [hn8] at hm
  rw [hev] at hF
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) a haw pre []
    hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  generalize hdc : e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc at hEA
  have hdst : Isa.Unsigned (dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg) = (d.num : Int) := by
    subst hdc; simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]
  obtain ⟨seg, hseg, hstep⟩ := vmovIn_mem_stepE n hn d σ hinv hv dc md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e haw hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hF]) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hF]) (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hF])
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hF]) (by subst hdc; rfl)
    (fun τ => by subst hdc; simp only [Enc.decodeEA, ← hW]; exact (cond_VEX_W_ctxEA ..).1)
    (fun τ => by subst hdc; simp only [Enc.decodeEA, ← hW]; exact (cond_VEX_W_ctxEA ..).2)
    (by subst hdc; rfl) (by subst hdc; rfl) _ _ _ (by subst hdc; rfl) hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ (n.bits : Int)).run (resetStep σ)).bind fun r =>
        (vmovInTailE (dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg) n.bits p.upper.toBitVec r.1).run r.2 := by
    have : Sdm.runAtEA e p.lower.toBitVec σ =
        (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
    rw [this, hform, hdc]; exact hstep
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
        (f := fun r => (vmovInTailE (dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg) n.bits
          p.upper.toBitVec r.1).run r.2)
        (b := ((), vexPost d (((BitVec.ofInt n.bits i).setWidth 128).setWidth 512) σ p.upper.toBitVec))
        (by rw [vmovInTailE_run n hn d _ hdst σ hinv hv _ _]; rfl)
      rw [hrun]
      exact hdet.all P

theorem vmovIn_mem_matchesE (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (hd : ¬ d.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx .W64 .W128 (.vmovIn n (.xmm d) (.mem m))) :=
  vmovIn_mem_matchesEA (.inr rfl) n hn d hd m

/-- The EVEX `vmovd`/`vmovq` form from `xmm` into memory (`66.0F 7E`, as the GNU assembler emits). -/
def vmovOutMemFormE : Width → FormName
  | .W32 => .VMOVD_MEMu32_XMMu32_AVX512_1
  | _ => .VMOVQ_MEMu64_XMMu64_AVX512_0

theorem vmovOutMemFormE_ok (n : Width) (hn : n = .W32 ∨ n = .W64) :
    EvexMemFormW (vmovOutMemFormE n) (n == .W64) ∧ (vmovOutMemFormE n).encoding.disp8n = n.bytes ∧
      evexFieldsOf (vmovOutMemFormE n) 0 = { mmm := 1, L := 0, pp := 1, vvvv := 0 } := by
  rcases hn with rfl | rfl <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem rows_vmovOut_memE (n : Width) (hn : n = .W32 ∨ n = .W64) (m : AddrExpr) (s : RegMm) (hs : ¬ s.num < 16)
    (val : Val) :
    rows (.avx .W64 .W128 (.vmovOut n (.mem m) (.xmm s))) val =
      [evexRow (vmovOutMemFormE n) 0 [.reg s.num false false, .evexMem (vmovOutMemFormE n) m]] := by
  rcases hn with rfl | rfl <;> exact if_neg hs

theorem rows_vmovOut_memEA {a : Width} (haw : AddrW a) (n : Width) (hn : n = .W32 ∨ n = .W64) (m : AddrExpr)
    (s : RegMm) (hs : ¬ s.num < 16) (val : Val) :
    ∀ q ∈ rows (.avx a .W128 (.vmovOut n (.mem m) (.xmm s))) val,
      q = (evexRow (vmovOutMemFormE n) 0 [.reg s.num false false, .evexMem (vmovOutMemFormE n) m]).withAsz (a == .W32) := by
  intro q hq
  rcases haw with rfl | rfl
  · rw [vmovOut_rows32, show vmovOutRows .W128 n (.mem m) (.xmm s) = rows (.avx .W64 .W128 (.vmovOut n (.mem m) (.xmm s))) val
      from rfl, rows_vmovOut_memE n hn m s hs val] at hq
    unfold rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [rows_vmovOut_memE n hn m s hs val, List.mem_singleton] at hq; exact hq

/-- The spec's EVEX `vmovd`/`vmovq mem, xmm`, up to the memory write. -/
theorem vmovOut_mem_stepE (n : Width) (hn : n = .W32 ∨ n = .W64) (s : RegMm) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (dc : Decode) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width} (has : dc.address_size = a.bits)
    (hdr : Isa.Unsigned (dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg) = (s.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (hL : dc.context.vex_LL = Isa.bv 2 0) (hvv : dc.context.vvvv = Isa.bv 4 0) (hv4 : dc.context.evex_v4 = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hW0 : ∀ τ, (cond_VEX_W_0 dc.context).run τ = .ok (!(n == .W64), τ))
    (hW1 : ∀ τ, (cond_VEX_W_1 dc.context).run τ = .ok (n == .W64, τ))
    (hl : dc.context.lock_prefix_present = false)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (n.bytes : Int) a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((vmovOutMemFormE n).run dc)).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨n.bits, (σ.zmm s.fin).setWidth n.bits⟩).run (popStart σ nip)).bind
          fun r => setMemTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hc := evmov_chk dc.context hpp hb hL hvv hv4 haaa
  rcases hn with rfl | rfl
  · rw [show (vmovOutMemFormE .W32).run = Form.VMOVD_MEMu32_XMMu32_AVX512_1 from
      FormName.run_VMOVD_MEMu32_XMMu32_AVX512_1]
    simp only [step, Form.VMOVD_MEMu32_XMMu32_AVX512_1, has, hmod, hrm, hip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [show Isa.div (32 : Int) 8 = .ok ((Width.W32.bytes : Nat) : Int) from rfl, run_lift_ok, Outcome.bind]
    rw [hE]
    simp only [Outcome.bind, hH, Read_XMM_idx _ hτ s _ hdr, hc.1, hc.2]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, hW0, hW1,
      Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOV_WDQ_32, slice_xmm_32,
      (by decide : (Width.W32 == Width.W64) = false), Bool.not_false, Bool.not_true]
    rfl
  · rw [show (vmovOutMemFormE .W64).run = Form.VMOVQ_MEMu64_XMMu64_AVX512_0 from
      FormName.run_VMOVQ_MEMu64_XMMu64_AVX512_0]
    simp only [step, Form.VMOVQ_MEMu64_XMMu64_AVX512_0, has, hmod, hrm, hip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [show Isa.div (64 : Int) 8 = .ok ((Width.W64.bytes : Nat) : Int) from rfl, run_lift_ok, Outcome.bind]
    rw [hE]
    simp only [Outcome.bind, hH, Read_XMM_idx _ hτ s _ hdr, hc.1, hc.2]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, hW0, hW1,
      Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOV_WDQ_64, slice_xmm_64,
      (by decide : (Width.W64 == Width.W64) = true), Bool.not_false, Bool.not_true]
    rfl

/-- Kraken's `vmovd m32, xmm` and `vmovq m64, xmm` match Intel's spec for `xmm16` to `xmm31` (EVEX),
for every memory operand in scope (compressed displacement). -/
theorem vmovOut_mem_matchesEA {a : Width} (haw : AddrW a) (n : Width) (hn : n = .W32 ∨ n = .W64) (m : AddrExpr)
    (s : RegMm) (hs : ¬ s.num < 16) : MatchesSDM (.avx a .W128 (.vmovOut n (.mem m) (.xmm s))) := by
  have hs32 := RegMm.num_lt32 s
  obtain ⟨hfw, hn8, hev⟩ := vmovOutMemFormE_ok n hn
  refine matches_of_faultEvexA _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_evex_memWA _ _ _ hs32 m choice _ e _ (a == .W32) (rows_vmovOut_memEA haw n hn m s hs _) hfw he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hF, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_evex_memWA _ _ _ hs32 m choice _ e _ (a == .W32) (rows_vmovOut_memEA haw n hn m s hs _) hfw he
  rw [hn8] at hm
  rw [hev] at hF
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) a haw pre []
    hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  generalize hdc : e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc at hEA
  obtain ⟨seg, hseg, hstep⟩ := vmovOut_mem_stepE n hn s σ hinv hv dc md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e haw hasz)
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hF]) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hF]) (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hF])
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hF]) (by subst hdc; rfl)
    (fun τ => by subst hdc; simp only [Enc.decodeEA, ← hW]; exact (cond_VEX_W_ctxEA ..).1)
    (fun τ => by subst hdc; simp only [Enc.decodeEA, ← hW]; exact (cond_VEX_W_ctxEA ..).2)
    (by subst hdc; rfl) _ _ _ (by subst hdc; rfl) hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm s.fin).setWidth n.bits = (s₀.zmms.get (.xmm s)).take n.bits := by
    rw [xmm_take n hn, hrel.zmm]
  rw [hx] at hstep
  generalize hv' : (s₀.zmms.get (.xmm s)).take n.bits = v at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨n.bits, v⟩).run (popStart σ p.upper.toBitVec)).bind
        fun r => setMemTail.run r.2 := by
    have : Sdm.runAtEA e p.lower.toBitVec σ =
        (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
    rw [this, hform, hdc]; exact hstep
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

theorem vmovOut_mem_matchesE (n : Width) (hn : n = .W32 ∨ n = .W64) (m : AddrExpr) (s : RegMm)
    (hs : ¬ s.num < 16) : MatchesSDM (.avx .W64 .W128 (.vmovOut n (.mem m) (.xmm s))) :=
  vmovOut_mem_matchesEA (.inr rfl) n hn m s hs

theorem encode_vmovq_rrE (d s : RegMm) (hds : ¬ (d.num < 16 ∧ s.num < 16)) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.vmovq (.xmm d) (.xmm s))) choice val = some e) :
    e.bytes.length = e.ipOffset ∧ EvexLayout e ∧ e.evexF.vvvv = 0 ∧ e.evexF.L = 0 ∧ e.fields.rexW = true ∧
      e.fields.rexX = 0 ∧
      ((e.form = .VMOVQ_XMMu64_XMMu64_AVX512_0 ∧ e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧
          e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8) ∨
        (e.form = .VMOVQ_XMMu64_XMMu64_AVX512_1 ∧ e.evexF.pp = 1 ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧
          e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 .W128 (.vmovq (.xmm d) (.xmm s))) val = vmovqRows .W128 (.xmm d) (.xmm s) from rfl] at hr
  simp only [vmovqRows, hds, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hd := RegMm.num_lt32 d
  have hs := RegMm.num_lt32 s
  rcases hr with rfl | rfl
  · have hl := evexRow_layout _ _ _ _ _ e false hm (by decide) (by decide) (by simp [Place.okE, hd, hs]) rfl
      (by simp [FormName.digits, form_encoding, Place.shape, Covers]) (fun _ => by simp [Place.kind, form_encoding])
    simp only [Row.encode, evexRow, FormName.digits, form_encoding, List.nil_append, List.foldlM, Place.apply,
      Option.getD_none, Fields.finish, Fields.rex?] at hm
    simp at hm
    subst hm
    exact ⟨by simp, hl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hl := evexRow_layout _ _ _ _ _ e false hm (by decide) (by decide) (by simp [Place.okE, hd, hs]) rfl
      (by simp [FormName.digits, form_encoding, Place.shape, Covers]) (fun _ => by simp [Place.kind, form_encoding])
    simp only [Row.encode, evexRow, FormName.digits, form_encoding, List.nil_append, List.foldlM, Place.apply,
      Option.getD_none, Fields.finish, Fields.rex?] at hm
    simp at hm
    subst hm
    exact ⟨by simp, hl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The spec's EVEX `vmovq xmm, xmm`, either form (`src` read, `dst` written). -/
theorem vmovqRR_runE (form : FormName) (hform : form = .VMOVQ_XMMu64_XMMu64_AVX512_0 ∨
      form = .VMOVQ_XMMu64_XMMu64_AVX512_1) (d s : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (src dst : Bits)
    (hsd : (form = .VMOVQ_XMMu64_XMMu64_AVX512_0 →
        src = Calculate_RM dc.mod dc.rm dc.context ∧ dst = dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg) ∧
      (form = .VMOVQ_XMMu64_XMMu64_AVX512_1 →
        dst = Calculate_RM dc.mod dc.rm dc.context ∧ src = dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg))
    (hs : Isa.Unsigned src = (s.num : Int)) (hd : Isa.Unsigned dst = (d.num : Int))
    (hpp : form = .VMOVQ_XMMu64_XMMu64_AVX512_1 → dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (hL : dc.context.vex_LL = Isa.bv 2 0) (hvv : dc.context.vvvv = Isa.bv 4 0) (hv4 : dc.context.evex_v4 = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hW0 : ∀ τ, (cond_VEX_W_0 dc.context).run τ = .ok (false, τ))
    (hl : dc.context.lock_prefix_present = false) (he : dc.context.evex_prefix_present = true)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (form.run dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth 128).setWidth 64).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hcA := evmov_chkA dc.context hb hL hvv hv4 haaa
  rcases hform with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := hsd.1 rfl
    rw [FormName.run_VMOVQ_XMMu64_XMMu64_AVX512_0]
    simp only [step, Form.VMOVQ_XMMu64_XMMu64_AVX512_0, hip, run_bind, run_Branch_Taken_write, run_modify,
      Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [Read_XMM_idx _ hτ s _ hs, Outcome.bind, hcA, cond_LockPrefix_run, hl, m1, m2, m3, c3, hW0,
      run_bind, Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true, Instr_MOV_WDQ_q]
    rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
      Write_XMM_idx _ (popStart_inv σ _ h) hv d _ hd]
    simp only [Outcome.bind, run_Branch_Taken]
    rfl
  · obtain ⟨rfl, rfl⟩ := hsd.2 rfl
    have hc := evmov_chk dc.context (hpp rfl) hb hL hvv hv4 haaa
    rw [FormName.run_VMOVQ_XMMu64_XMMu64_AVX512_1]
    simp only [step, Form.VMOVQ_XMMu64_XMMu64_AVX512_1, hip, run_bind, run_Branch_Taken_write, run_modify,
      Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [Read_XMM_idx _ hτ s _ hs, Outcome.bind, hc.2, cond_LockPrefix_run, hl, m1, m2, m3, c3, hW0,
      run_bind, Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true, Instr_MOV_WDQ_q]
    rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
      Write_XMM_idx _ (popStart_inv σ _ h) hv d _ hd]
    simp only [Outcome.bind, run_Branch_Taken]
    rfl

/-- Kraken's `vmovq xmm, xmm` matches Intel's spec in both EVEX encodings, when either register is
`xmm16` to `xmm31`. -/
theorem vmovq_rr_matchesE (d s : RegMm) (hds : ¬ (d.num < 16 ∧ s.num < 16)) :
    MatchesSDM (.avx .W64 .W128 (.vmovq (.xmm d) (.xmm s))) := by
  refine matches_of_stepEvex _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_vmovq_rrE d s hds choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hlen, -, hvv, hL, hW, hX, hf⟩ := encode_vmovq_rrE d s hds choice _ e he
  have hd := RegMm.num_lt32 d
  have hs := RegMm.num_lt32 s
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := vex_rel (.xmm d) (((s₀.zmms.get (.xmm s)).take 64).zeroExtend 128) s₀ σ p.upper _ hinv hrel
    ((((σ.zmm s.fin).setWidth 128).setWidth 64).setWidth 512)
    (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512, RegZmms.get_xmm, hrel.zmm, BitVec.take]
        ext i hi; by_cases h64 : i < 64 <;> simp [h64]; omega)
    (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
  have hW0 : ∀ τ, (cond_VEX_W_0 (e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF).context).run τ =
      .ok (false, τ) := fun τ => by simp only [Enc.decodeE, hW]; exact (cond_VEX_W_ctxE ..).1
  have hv16 : e.evexF.vvvv % 16 = 0 := by rw [hvv]
  have hv1 : e.evexF.vvvv / 16 = 0 := by rw [hvv]
  have hrun : Sdm.runAtE e p.lower.toBitVec σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth 128).setWidth 64).setWidth 512) σ p.upper.toBitVec) := by
    rcases hf with ⟨hf, hrm, hR, hB⟩ | ⟨hf, hpp, hrm, hR, hB⟩ <;> simp only [Sdm.runAtE, hf]
    · refine vmovqRR_runE _ (.inl rfl) d s σ hinv hv _ _ _ ⟨fun _ => ⟨rfl, rfl⟩, nofun⟩ ?_ ?_ nofun rfl
        (by simp only [Enc.decodeE, ctxE, hL]) (by simp only [Enc.decodeE, ctxE, hv16])
        (by simp only [Enc.decodeE, ctxE, hv1]) rfl hW0 rfl rfl _ (by rw [← hu]; rfl)
      · simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hs (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned]
      · simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]
    · refine vmovqRR_runE _ (.inr rfl) d s σ hinv hv _ _ _ ⟨nofun, fun _ => ⟨rfl, rfl⟩⟩ ?_ ?_
        (fun _ => by simp only [Enc.decodeE, ctxE, hpp]) rfl
        (by simp only [Enc.decodeE, ctxE, hL]) (by simp only [Enc.decodeE, ctxE, hv16])
        (by simp only [Enc.decodeE, ctxE, hv1]) rfl hW0 rfl rfl _ (by rw [← hu]; rfl)
      · simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]
      · simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hd (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_vmovq_rr d s s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), _)

/-! ## Placement -/

theorem vmovIn_gpr_placeableE (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (hd : ¬ d.num < 16) (r : Reg64) :
    Placeable (.avx .W64 .W128 (.vmovIn n (.xmm d) (.reg (.low r n)))) :=
  placeable_of_one_row _ (evexRow (vmovInGprFormE n) 0 [.reg d.num false false, .rmReg r.num false false])
    fun _ => by
      show vmovInRows .W128 n (.xmm d) (.reg (.low r n)) = _
      rcases hn with rfl | rfl <;> simp [vmovInRows, vmovInGprFormE, hd]

theorem vmovOut_gpr_placeableE (n : Width) (hn : n = .W32 ∨ n = .W64) (r : Reg64) (s : RegMm) (hs : ¬ s.num < 16) :
    Placeable (.avx .W64 .W128 (.vmovOut n (.reg (.low r n)) (.xmm s))) :=
  placeable_of_one_row _ (evexRow (vmovOutGprFormE n) 0 [.reg s.num false false, .rmReg r.num false false])
    fun _ => by
      show vmovOutRows .W128 n (.reg (.low r n)) (.xmm s) = _
      rcases hn with rfl | rfl <;> simp [vmovOutRows, vmovOutGprFormE, hs]

theorem vmovIn_mem_placeableE (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (hd : ¬ d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (.vmovIn n (.xmm d) (.mem m))) :=
  placeable_of_one_row _ _ fun val => rows_vmovIn_memE n hn d hd m val

theorem vmovOut_mem_placeableE (n : Width) (hn : n = .W32 ∨ n = .W64) (m : AddrExpr) (s : RegMm) (hs : ¬ s.num < 16) :
    Placeable (.avx .W64 .W128 (.vmovOut n (.mem m) (.xmm s))) :=
  placeable_of_one_row _ _ fun val => rows_vmovOut_memE n hn m s hs val

/-! ## At a 32-bit address size -/

/-- Every `vmovd`/`vmovq` into an xmm register at a 32-bit address size: from a memory operand in
scope there (`memInScope32`), at 32 or 64 bits, the row at 64 bits (VEX for `xmm0`..`xmm15`, EVEX
above) with a `67` before the prefix; every other shape has no rows. -/
theorem vmovIn32_proved {aw : AvxWidth} (n : Width) (d : AvxReg aw) (src : RegOrMem n) :
    MatchesSDM (.avx .W32 aw (.vmovIn n d src)) ∧ Placeable (.avx .W32 aw (.vmovIn n d src)) := by
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [vmovIn_rows32]; unfold rows32; rw [h]; rfl
  · rcases src with r | m
    · cases h
    · rcases d with d | d | d
      · by_cases hn : n = .W32 ∨ n = .W64
        · by_cases hd : d.num < 16
          · refine ⟨vmovIn_mem_matchesA (.inl rfl) n d hd m, placeable_of_one_row _
              ((vexRow (vmovInMemForm n) 0 [.reg d.num false false, .rmMem m]).withAsz true) fun val => ?_⟩
            rw [vmovIn_rows32]; unfold rows32; rw [h]
            rcases hn with rfl | rfl <;> simp [vmovInRows, vmovInMemForm, hd]
          · refine ⟨vmovIn_mem_matchesEA (.inl rfl) n hn d hd m, placeable_of_one_row _
              ((evexRow (vmovInMemFormE n) 0 [.reg d.num false false, .evexMem (vmovInMemFormE n) m]).withAsz true)
              fun val => ?_⟩
            rw [vmovIn_rows32]; unfold rows32; rw [h]
            rcases hn with rfl | rfl <;> simp [vmovInRows, vmovInMemFormE, hd]
        · exact matches_of_no_rows _ fun val => by
            rw [vmovIn_rows32]; unfold rows32; rw [h]
            cases n <;> first | exact absurd (.inl rfl) hn | exact absurd (.inr rfl) hn | rfl
      all_goals exact matches_of_no_rows _ fun val => by rw [vmovIn_rows32]; unfold rows32; rw [h]; cases n <;> rfl

/-- Every `vmovd`/`vmovq` out of an xmm register at a 32-bit address size, likewise. -/
theorem vmovOut32_proved {aw : AvxWidth} (n : Width) (dst : Dst n) (s : AvxReg aw) :
    MatchesSDM (.avx .W32 aw (.vmovOut n dst s)) ∧ Placeable (.avx .W32 aw (.vmovOut n dst s)) := by
  cases h : memInScope32 dst.mem?
  · exact matches_of_no_rows _ fun val => by rw [vmovOut_rows32]; unfold rows32; rw [h]; rfl
  · rcases dst with r | m
    · cases h
    · rcases s with s | s | s
      · by_cases hn : n = .W32 ∨ n = .W64
        · by_cases hs : s.num < 16
          · refine ⟨vmovOut_mem_matchesA (.inl rfl) n m s hs, placeable_of_one_row _
              ((vexRow (vmovOutMemForm n) 0 [.reg s.num false false, .rmMem m]).withAsz true) fun val => ?_⟩
            rw [vmovOut_rows32]; unfold rows32; rw [h]
            rcases hn with rfl | rfl <;> simp [vmovOutRows, vmovOutMemForm, hs]
          · refine ⟨vmovOut_mem_matchesEA (.inl rfl) n hn m s hs, placeable_of_one_row _
              ((evexRow (vmovOutMemFormE n) 0 [.reg s.num false false, .evexMem (vmovOutMemFormE n) m]).withAsz true)
              fun val => ?_⟩
            rw [vmovOut_rows32]; unfold rows32; rw [h]
            rcases hn with rfl | rfl <;> simp [vmovOutRows, vmovOutMemFormE, hs]
        · exact matches_of_no_rows _ fun val => by
            rw [vmovOut_rows32]; unfold rows32; rw [h]
            cases n <;> first | exact absurd (.inl rfl) hn | exact absurd (.inr rfl) hn | rfl
      all_goals exact matches_of_no_rows _ fun val => by rw [vmovOut_rows32]; unfold rows32; rw [h]; cases n <;> rfl

end KrakenSDM.Spec
