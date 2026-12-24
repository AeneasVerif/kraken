module

public import KrakenSDM.Proofs.Vmovd
public import KrakenSDM.Proofs.SseInt
public import KrakenSDM.Proofs.Adx
public import KrakenSDM.Proofs.Setcc
import all Kraken.Mem

open Kraken.X64

/-!
# SSE2 `movd` and `movq` between an xmm register and a general-purpose register or memory

Soundness and completeness of Kraken's legacy `movToAvx n` and `movFromAvx n` (kraken#395), for
`xmm0` to `xmm15` (the registers the legacy encoding reaches), in every shape the encoder emits:

- into `xmm` (`movToAvx`) from a 32- or 64-bit register (`66 0F 6E /r`, `66 REX.W 0F 6E /r`) or
  memory operand (`66 0F 6E /r`, and `F3 0F 7E /r` for 64 bits, as assemblers emit);
- out of `xmm` (`movFromAvx`) into a 32- or 64-bit register (`66 0F 7E /r`, `66 REX.W 0F 7E /r`)
  or memory operand (`66 0F 7E /r`, and `66 0F D6 /r` for 64 bits).

The spec's `MOV_WDQ` is a zero-extension of the low bits. Into `xmm`, both sides zero bits 32 or 64
to 127 and keep bits 128 and up (a legacy SSE write, `Write_XMM_run`, Kraken's `setAvxLegacyReg`); a
32-bit register write clears bits 32 and up on both sides. The memory operands are scalar: neither
side checks alignment, and both fault on an unmapped one. The forms' checks of `REX.W` (the 32-bit
forms #UD with it set, the 64-bit register forms without it) pass on the encoder's fields.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem decode_rex_w (e : Enc) (pc : BitVec 64) (ds : Segment) :
    (∀ τ, (cond_VEX_W_0 (e.decode pc ds).context).run τ = .ok (!e.fields.rexW, τ)) ∧
    (∀ τ, (cond_VEX_W_1 (e.decode pc ds).context).run τ = .ok (e.fields.rexW, τ)) := by
  have h : (e.decode pc ds).context.rex_w = Isa.bv 1 e.fields.rexW.toNat := rfl
  refine ⟨fun τ => ?_, fun τ => ?_⟩ <;>
  · simp only [cond_VEX_W_0, cond_VEX_W_1]; rw [h]; cases e.fields.rexW <;> rfl

/-! ## `movd`/`movq xmm, r32/r64` -/

/-- The `movd`/`movq` form from a general-purpose register into `xmm`. -/
def movToAvxGprForm : Width → FormName
  | .W32 => .MOVD_XMMdq_GPR32_0
  | _ => .MOVQ_XMMdq_GPR64

theorem encode_movToAvx_gpr (n : Width) (d : RegMm) (r : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.movToAvx n (.xmm d) (.reg (.low r n)))) choice val = some e) :
    (n = .W32 ∨ n = .W64) ∧ d.num < 16 ∧ e.form = movToAvxGprForm n ∧ e.bytes.length = e.ipOffset ∧
      e.fields.rep = none ∧ e.fields.rexW = (n == .W64) ∧ e.fields.modrm = some (3, d.num % 8, r.num % 8) ∧
      e.fields.rexR = d.num / 8 ∧ e.fields.rexB = r.num / 8 := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 .W128 (.movToAvx n (.xmm d) (.reg (.low r n)))) val =
    movToAvxRows .W128 n (.xmm d) (.reg (.low r n)) from rfl] at hr
  by_cases hd : d.num < 16
  · cases n <;> simp only [movToAvxRows, hd, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hr
    all_goals
      subst hr
      simp [Row.encode, row0, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      refine ⟨by simp, hd, rfl, ?_⟩
      first | simp (config := {decide := true}) | (simp (config := {decide := true}) <;> omega)
  · cases n <;> simp [movToAvxRows, hd] at hr

theorem movToAvx_gpr_run (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (r : Reg64) (hd : d.num < 16)
    (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none)
    (hW : e.fields.rexW = (n == .W64)) (hrm : e.fields.modrm = some (3, d.num % 8, r.num % 8))
    (hR : e.fields.rexR = d.num / 8) (hB : e.fields.rexB = r.num / 8) :
    (step ((movToAvxGprForm n).run (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d (((σ.gpr r.fin).setWidth n.bits).setWidth 128) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      xidx d.num := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, xidx]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      idx r := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx]
  have hrep : (e.decode pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decode pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decode pc σ.ds).context.evex_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  obtain ⟨hW0, hW1⟩ := decode_rex_w e pc σ.ds
  have hτ := Inv_resetStep σ h
  have hlma := hτ.longMode.2; have hcs := hτ.cs64
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  rcases hn with rfl | rfl <;>
  first
    | rw [show (movToAvxGprForm .W32).run = Form.MOVD_XMMdq_GPR32_0 from FormName.run_MOVD_XMMdq_GPR32_0]
    | rw [show (movToAvxGprForm .W64).run = Form.MOVQ_XMMdq_GPR64 from FormName.run_MOVQ_XMMdq_GPR64]
  all_goals
    simp only [step, Form.MOVD_XMMdq_GPR32_0, Form.MOVQ_XMMdq_GPR64, hip, hsr, hdr, run_bind,
      run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl,
      Read_GPR_run _ hlma hcs]
    simp only [Outcome.bind, hrep, IsaEq.eq_decide, decide_true, Logic.not_bool, Bool.not_true, Bool.false_eq_true,
      ite_false, cond_REP_Not0, bne_self_eq_false, run_bind, run_pure, cond_LockPrefix_run, hlock, c9, c2, c3,
      hW0, hW1, hW, (by decide : (Width.W32 == Width.W64) = false), (by decide : (Width.W64 == Width.W64) = true),
      Bool.not_true, Bool.not_false, run_Next_IP_write, hvex, hevex, Logic.or_bool, Bool.or_false,
      Instr_MOV_WDQ_128]
    rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
      popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl,
      Write_XMM_run _ (popStart_inv σ _ h) d hd]
    simp only [Outcome.bind, run_Branch_Taken]
    rfl

/-- Kraken's `movd`/`movq xmm, r`. -/
theorem interp_movToAvx_gpr [Labels] (n : Width) (d : RegMm) (r : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.movToAvx n (.xmm d) (.reg (.low r n)))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d) ((st.regs.get (.low r n)).zeroExtend 128), p.upper⟩ :=
  Iff.rfl

/-- Kraken's `movd xmm, r32` and `movq xmm, r64` match Intel's spec, for `xmm0` to `xmm15` and every
register: both zero-extend the register to 128 bits and keep bits 128 and up of the destination. -/
theorem movToAvx_gpr_matches (n : Width) (d : RegMm) (r : Reg64) :
    MatchesSDM (.avx .W64 .W128 (.movToAvx n (.xmm d) (.reg (.low r n)))) := by
  refine matches_of_step _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩)
  obtain ⟨hn, hd, hf, hlen, hrep0, hW, hrm, hR, hB⟩ := encode_movToAvx_gpr n d r choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hv : ((σ.gpr r.fin).setWidth n.bits).setWidth 128 = (s₀.regs.get (.low r n)).zeroExtend 128 := by
    simp [Reg64s.get_low, hrel.gpr]
  have hr := xmm_rel d ((s₀.regs.get (.low r n)).zeroExtend 128) s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ =
      .ok ((), xmmPost d ((s₀.regs.get (.low r n)).zeroExtend 128) σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf, ← hu, ← hv]
    exact movToAvx_gpr_run n hn d r hd σ hinv _ e hrep0 hW hrm hR hB
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_movToAvx_gpr n d r s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), _)

theorem movToAvx_gpr_placeable (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (hd : d.num < 16) (r : Reg64) :
    Placeable (.avx .W64 .W128 (.movToAvx n (.xmm d) (.reg (.low r n)))) := by
  rcases hn with rfl | rfl
  · exact placeable_of_one_row _ (row0 .MOVD_XMMdq_GPR32_0 [.reg d.num false false, .rmReg r.num false false])
      fun _ => by show movToAvxRows .W128 .W32 (.xmm d) (.reg (.low r .W32)) = _; simp [movToAvxRows, hd]
  · exact placeable_of_one_row _ (row .W64 .MOVQ_XMMdq_GPR64 [.reg d.num false false, .rmReg r.num false false])
      fun _ => by show movToAvxRows .W128 .W64 (.xmm d) (.reg (.low r .W64)) = _; simp [movToAvxRows, hd]

/-! ## `movd`/`movq r32/r64, xmm` -/

/-- The `movd`/`movq` form from `xmm` into a general-purpose register. -/
def movFromAvxGprForm : Width → FormName
  | .W32 => .MOVD_GPR32_XMMd_0
  | _ => .MOVQ_GPR64_XMMq

theorem encode_movFromAvx_gpr (n : Width) (r : Reg64) (s : RegMm) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.movFromAvx n (.reg (.low r n)) (.xmm s))) choice val = some e) :
    (n = .W32 ∨ n = .W64) ∧ s.num < 16 ∧ e.form = movFromAvxGprForm n ∧ e.bytes.length = e.ipOffset ∧
      e.fields.rep = none ∧ e.fields.rexW = (n == .W64) ∧ e.fields.modrm = some (3, s.num % 8, r.num % 8) ∧
      e.fields.rexR = s.num / 8 ∧ e.fields.rexB = r.num / 8 := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 .W128 (.movFromAvx n (.reg (.low r n)) (.xmm s))) val =
    movFromAvxRows .W128 n (.reg (.low r n)) (.xmm s) from rfl] at hr
  by_cases hs : s.num < 16
  · cases n <;> simp only [movFromAvxRows, hs, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hr
    all_goals
      subst hr
      simp [Row.encode, row0, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      refine ⟨by simp, hs, rfl, ?_⟩
      first | simp (config := {decide := true}) | (simp (config := {decide := true}) <;> omega)
  · cases n <;> simp [movFromAvxRows, hs] at hr

theorem movFromAvx_gpr_run (n : Width) (hn : n = .W32 ∨ n = .W64) (r : Reg64) (s : RegMm) (hs : s.num < 16)
    (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none)
    (hW : e.fields.rexW = (n == .W64)) (hrm : e.fields.modrm = some (3, s.num % 8, r.num % 8))
    (hR : e.fields.rexR = s.num / 8) (hB : e.fields.rexB = r.num / 8) :
    (step ((movFromAvxGprForm n).run (e.decode pc σ.ds))).run σ =
      .ok ((), regPost n r ((σ.zmm s.fin).setWidth n.bits) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      xidx s.num := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, xidx]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      idx r := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx]
  have hrep : (e.decode pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  obtain ⟨hW0, hW1⟩ := decode_rex_w e pc σ.ds
  have hτ := Inv_resetStep σ h
  have hlma := hτ.longMode.2; have hcs := hτ.cs64
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  rcases hn with rfl | rfl <;>
  first
    | rw [show (movFromAvxGprForm .W32).run = Form.MOVD_GPR32_XMMd_0 from FormName.run_MOVD_GPR32_XMMd_0]
    | rw [show (movFromAvxGprForm .W64).run = Form.MOVQ_GPR64_XMMq from FormName.run_MOVQ_GPR64_XMMq]
  all_goals
    simp only [step, Form.MOVD_GPR32_XMMd_0, Form.MOVQ_GPR64_XMMq, hip, hsr, hdr, run_bind,
      run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [Read_XMM_run _ hτ s hs, Outcome.bind, hrep, cond_REP_Not0, bne_self_eq_false, run_bind, run_pure,
      cond_LockPrefix_run, hlock, c9, c2, c3, hW0, hW1, hW, (by decide : (Width.W32 == Width.W64) = false),
      (by decide : (Width.W64 == Width.W64) = true), Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
      run_Next_IP_write, Instr_MOV_WDQ_32, Instr_MOV_WDQ_64]
    first
      | rw [Write_GPR_run_w32 _ (by exact hlma) (by exact hcs) r]
      | rw [Write_GPR_run_w64 _ (by exact hlma) (by exact hcs) r]
    simp only [Outcome.bind, run_Branch_Taken, resetStep, slice_xmm_32, slice_xmm_64]
    rfl

/-- Kraken's `movd`/`movq r, xmm`. -/
theorem interp_movFromAvx_gpr [Labels] (n : Width) (r : Reg64) (s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.movFromAvx n (.reg (.low r n)) (.xmm s))) st p).All post ↔
      post ⟨st.setReg (.low r n) ((st.zmms.get (.xmm s)).take n.bits), p.upper⟩ :=
  Iff.rfl

/-- Kraken's `movd r32, xmm` and `movq r64, xmm` match Intel's spec, for `xmm0` to `xmm15` and every
register: both write the low 32 or 64 bits of the source, `movd` zero-extending them to 64. -/
theorem movFromAvx_gpr_matches (n : Width) (r : Reg64) (s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (.movFromAvx n (.reg (.low r n)) (.xmm s))) := by
  refine matches_of_step _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩)
  obtain ⟨hn, hs, hf, hlen, hrep0, hW, hrm, hR, hB⟩ := encode_movFromAvx_gpr n r s choice _ e he
  have hw : Wide n := by rcases hn with rfl | rfl <;> trivial
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hx : (σ.zmm s.fin).setWidth n.bits = (s₀.zmms.get (.xmm s)).take n.bits := by
    rw [xmm_take n hn, hrel.zmm]
  have hr := regPost_rel n hw r ((s₀.zmms.get (.xmm s)).take n.bits) s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ =
      .ok ((), regPost n r ((s₀.zmms.get (.xmm s)).take n.bits) σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf, ← hu, ← hx]
    exact movFromAvx_gpr_run n hn r s hs σ hinv _ e hrep0 hW hrm hR hB
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_movFromAvx_gpr n r s s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), _)

theorem movFromAvx_gpr_placeable (n : Width) (hn : n = .W32 ∨ n = .W64) (r : Reg64) (s : RegMm) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (.movFromAvx n (.reg (.low r n)) (.xmm s))) := by
  rcases hn with rfl | rfl
  · exact placeable_of_one_row _ (row0 .MOVD_GPR32_XMMd_0 [.reg s.num false false, .rmReg r.num false false])
      fun _ => by show movFromAvxRows .W128 .W32 (.reg (.low r .W32)) (.xmm s) = _; simp [movFromAvxRows, hs]
  · exact placeable_of_one_row _ (row .W64 .MOVQ_GPR64_XMMq [.reg s.num false false, .rmReg r.num false false])
      fun _ => by show movFromAvxRows .W128 .W64 (.reg (.low r .W64)) (.xmm s) = _; simp [movFromAvxRows, hs]

/-! ## `movd`/`movq xmm, m32/m64` -/

/-- The `movd`/`movq` form from memory into `xmm` (for `movq`, `F3 0F 7E`, as assemblers emit). -/
def movToAvxMemForm : Width → FormName
  | .W32 => .MOVD_XMMdq_MEMd_1
  | _ => .MOVQ_XMMdq_MEMq_0F7E_1

theorem movToAvx_rows32 {aw : AvxWidth} (n : Width) (d : AvxReg aw) (src : RegOrMem n) (val : Val) :
    rows (.avx .W32 aw (.movToAvx n d src)) val = rows32 src.mem? (movToAvxRows aw n d src) := rfl

theorem encode_movToAvx_memA {aw : Width} (haw : AddrW aw) (n : Width) (d : RegMm) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx aw .W128 (.movToAvx n (.xmm d) (.mem m))) choice val = some e) :
    (n = .W32 ∨ n = .W64) ∧ d.num < 16 ∧ e.form = movToAvxMemForm n ∧ e.fields.asz = (aw == .W32) ∧
    e.fields.rexW = false ∧ (n = .W32 → e.fields.rep = none) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r₁, hr₁, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨r₀, hr₀, rfl⟩ := avx_rowsA haw _ rfl (some m) val rfl r₁ hr₁
  generalize (aw == .W32) = a at hm ⊢
  rw [show rows (.avx .W64 .W128 (.movToAvx n (.xmm d) (.mem m))) val =
    movToAvxRows .W128 n (.xmm d) (.mem m) from rfl] at hr₀
  by_cases hd : d.num < 16
  case neg => cases n <;> simp [movToAvxRows, hd] at hr₀
  cases n <;> simp only [movToAvxRows, hd, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hr₀
  · subst hr₀
    obtain ⟨hform, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.reg d.num false false) trivial m []
        (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row0, formRow, FormName.digits, form_encoding], rfl⟩) e hm
    exact ⟨.inl rfl, hd, hform, by simp [hfl], by simp [hfl, row0, formRow], fun _ => by simp [hfl], wide, md, rm,
      b, x, tail, hmf, by simp [hfl, Place.regBits], by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre,
      hpre, hb, h15⟩
  · subst hr₀
    obtain ⟨hform, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_row_repA val wide _ _ _ _ a .f3 rfl (FormName.opcodeBytes_length _) (.reg d.num false false) trivial
        m [] (by
          have h1 := Bool.toNat_le a
          have h2 := Bool.toNat_le ((row0 .MOVQ_XMMdq_MEMq_0F7E_1 [.reg d.num false false, .rmMem m]).withRep .f3).base.osz
          simp only [List.length_nil]; omega)
        (Or.inl ⟨by simp [Row.withAsz, Row.withRep, row0, formRow, FormName.digits, form_encoding], rfl⟩) e hm
    exact ⟨.inr rfl, hd, hform, by simp [hfl], by simp [hfl, row0, formRow, Row.withRep], fun h => absurd h (by decide), wide, md, rm,
      b, x, tail, hmf, by simp [hfl, Place.regBits], by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre,
      hpre, hb, h15⟩

/-- What `movd`/`movq xmm, mem` does after the read. -/
def movToAvxTail (d : RegMm) (n : Int) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Write_XMM (xidx d.num) (Instr_MOV_WDQ n n 128 v) false
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem movToAvxTail_run (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ)
    (nip : BitVec 64) (v : BitVec n.bits) :
    (movToAvxTail d n.bits nip ⟨n.bits, v⟩).run (resetStep σ) = .ok ((), xmmPost d (v.setWidth 128) σ nip) := by
  simp only [movToAvxTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_MOV_WDQ_128]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl]
  rcases hn with rfl | rfl <;>
  · rw [show (Sliceable.slice (⟨_, v⟩ : Bits) 0 _).v.setWidth 128 = v.setWidth 128 by
      simp only [Sliceable.slice_mk]; ext i hi; simp [Width.bits] at hi ⊢ <;> omega,
      Write_XMM_run _ (popStart_inv σ _ h) d hd] <;> simp only [Outcome.bind, run_Branch_Taken] <;> rfl

/-- The spec's `movd`/`movq xmm, mem`, up to the memory read. -/
theorem movToAvx_mem_step (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (σ : St) (h : Inv σ)
    (pc : BitVec 64) (e : Enc) (hrep0 : n = .W32 → e.fields.rep = none) (hW : e.fields.rexW = false) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((movToAvxMemForm n).run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (n.bits : Int)).run (resetStep σ)).bind fun r =>
          (movToAvxTail d n.bits nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hdr : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      xidx d.num := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hR, Option.getD_some, xidx]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hW1 : ∀ τ, (cond_VEX_W_1 (e.decodeA pc σ.ds).context).run τ = .ok (false, τ) := fun τ => by
    rw [(adx_condA e pc σ.ds).2, hW]
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  rcases hn with rfl | rfl
  · have hrep : (e.decodeA pc σ.ds).context.rep_prefix = 0 := by
      simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep0 rfl]
    rw [show (movToAvxMemForm .W32).run = Form.MOVD_XMMdq_MEMd_1 from FormName.run_MOVD_XMMdq_MEMd_1]
    simp only [step, Form.MOVD_XMMdq_MEMd_1, hd_as, hd_mod, hd_rm, hd_ip, hdr]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, hrep, IsaEq.eq_decide, decide_true, Logic.not_bool, Bool.not_true,
      Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
    simp only [Outcome.bind, run_bind, run_pure, cond_LockPrefix_run, hlock, hW1, c9, c2, c3,
      Bool.false_eq_true, ite_false, Outcome.bind_assoc, movToAvxTail]
    rfl
  · rw [show (movToAvxMemForm .W64).run = Form.MOVQ_XMMdq_MEMq_0F7E_1 from FormName.run_MOVQ_XMMdq_MEMq_0F7E_1]
    simp only [step, Form.MOVQ_XMMdq_MEMq_0F7E_1, hd_as, hd_mod, hd_rm, hd_ip, hdr]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, run_bind, run_pure, cond_LockPrefix_run, hlock, c9, c2, c3,
      Bool.false_eq_true, ite_false, Outcome.bind_assoc, movToAvxTail]
    rfl

/-- Kraken's `movd`/`movq xmm, mem`: the load must succeed. -/
theorem interp_movToAvx_mem [Labels] (a n : Width) (d : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx a .W128 (.movToAvx n (.xmm d) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) n.bytes = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d) ((BitVec.ofInt n.bits i).zeroExtend 128), p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, RegOrMem.interp, MachineData.load_eq, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) n.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp [Kraken.Effects.All]

/-- Kraken's `movd xmm, m32` and `movq xmm, m64` match Intel's spec, for `xmm0` to `xmm15` and every
memory operand in scope: both fault when the address is unmapped (at any alignment), and both
zero-extend the value to 128 bits, keeping bits 128 and up of the destination. -/
theorem movToAvx_mem_matchesA {a : Width} (haw : AddrW a) (n : Width) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx a .W128 (.movToAvx n (.xmm d) (.mem m))) := by
  have hl : (Instr.avx a .W128 (.movToAvx n (.xmm d) (.mem m))).legacy = true := rfl
  refine matches_of_faultA _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩) hl
  obtain ⟨hn, hd, hform, hasz, hW, hrep0, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_movToAvx_memA haw n d m choice _ e he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX a haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := movToAvx_mem_step n hn d σ hinv p.lower.toBitVec e hrep0 hW md rm hrm hR haw hasz
    _ _ hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ (n.bits : Int)).run (resetStep σ)).bind fun r =>
        (movToAvxTail d n.bits p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_movToAvx_mem a n d m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A n.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_fault_w n ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        _ hl _
  | some i =>
    have hr := xmm_rel d ((BitVec.ofInt n.bits i).zeroExtend 128) s₀ σ p.upper _ hinv hrel
    refine ⟨True, false, fun _ => xmmPost d ((BitVec.ofInt n.bits i).zeroExtend 128) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) ((BitVec.ofInt n.bits i).zeroExtend 128), p.upper⟩, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · have hdet := (Logical_Mem_Read_det_w n ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg
        A .Memory_Read (by decide) i hl).bind_det
        (f := fun r => (movToAvxTail d n.bits p.upper.toBitVec r.1).run r.2)
        (b := ((), xmmPost d ((BitVec.ofInt n.bits i).zeroExtend 128) σ p.upper.toBitVec))
        (by rw [movToAvxTail_run n hn d hd σ hinv _ _]; rfl)
      rw [hrun]
      exact hdet.all P

theorem movToAvx_mem_placeable (n : Width) (hn : n = .W32 ∨ n = .W64) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (.movToAvx n (.xmm d) (.mem m))) := by
  rcases hn with rfl | rfl
  · exact placeable_of_one_row _ (row0 .MOVD_XMMdq_MEMd_1 [.reg d.num false false, .rmMem m])
      fun _ => by show movToAvxRows .W128 .W32 (.xmm d) (.mem m) = _; simp [movToAvxRows, hd]
  · exact placeable_of_one_row _ ((row0 .MOVQ_XMMdq_MEMq_0F7E_1 [.reg d.num false false, .rmMem m]).withRep .f3)
      fun _ => by show movToAvxRows .W128 .W64 (.xmm d) (.mem m) = _; simp [movToAvxRows, hd]

/-! ## `movd`/`movq m32/m64, xmm` -/

/-- The `movd`/`movq` form from `xmm` into memory (for `movq`, `66 0F D6`, as assemblers emit). -/
def movFromAvxMemForm : Width → FormName
  | .W32 => .MOVD_MEMd_XMMd_1
  | _ => .MOVQ_MEMq_XMMq_0FD6_1

theorem movFromAvx_rows32 {aw : AvxWidth} (n : Width) (dst : Dst n) (s : AvxReg aw) (val : Val) :
    rows (.avx .W32 aw (.movFromAvx n dst s)) val = rows32 dst.mem? (movFromAvxRows aw n dst s) := rfl

theorem encode_movFromAvx_memA {aw : Width} (haw : AddrW aw) (n : Width) (m : AddrExpr) (s : RegMm)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx aw .W128 (.movFromAvx n (.mem m) (.xmm s))) choice val = some e) :
    (n = .W32 ∨ n = .W64) ∧ s.num < 16 ∧ e.form = movFromAvxMemForm n ∧ e.fields.asz = (aw == .W32) ∧
    e.fields.rexW = false ∧ e.fields.rep = none ∧ e.fields.osz = true ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, s.num % 8, rm) ∧ e.fields.rexR = s.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r₁, hr₁, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨r₀, hr₀, rfl⟩ := avx_rowsA haw _ rfl (some m) val rfl r₁ hr₁
  generalize (aw == .W32) = a at hm ⊢
  rw [show rows (.avx .W64 .W128 (.movFromAvx n (.mem m) (.xmm s))) val =
    movFromAvxRows .W128 n (.mem m) (.xmm s) from rfl] at hr₀
  by_cases hs : s.num < 16
  case neg => cases n <;> simp [movFromAvxRows, hs] at hr₀
  cases n <;> simp only [movFromAvxRows, hs, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hr₀
  all_goals
    subst hr₀
    obtain ⟨hform, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.reg s.num false false) trivial m []
        (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row0, formRow, FormName.digits, form_encoding], rfl⟩) e hm
    exact ⟨by simp, hs, hform, by simp [hfl], by simp [hfl, row0, formRow], by simp [hfl],
      by simp [hfl, row0, formRow, form_encoding], wide, md, rm,
      b, x, tail, hmf, by simp [hfl, Place.regBits], by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre,
      hpre, hb, h15⟩

/-- The spec's `movd`/`movq mem, xmm`, up to the store. -/
theorem movFromAvx_mem_step (n : Width) (hn : n = .W32 ∨ n = .W64) (s : RegMm) (hs : s.num < 16) (σ : St)
    (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (hW : e.fields.rexW = false)
    (hosz : e.fields.osz = true) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hR : e.fields.rexR = s.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((movFromAvxMemForm n).run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨n.bits, (σ.zmm s.fin).setWidth n.bits⟩).run (popStart σ nip)).bind
          fun r => setMemTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hdr : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      xidx s.num := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hR, Option.getD_some, xidx]
  have hrep : (e.decodeA pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep0]
  have ho : (e.decodeA pc σ.ds).context.osz_prefix_present = true := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hosz]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hW1 : ∀ τ, (cond_VEX_W_1 (e.decodeA pc σ.ds).context).run τ = .ok (false, τ) := fun τ => by
    rw [(adx_condA e pc σ.ds).2, hW]
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  rcases hn with rfl | rfl
  · rw [show (movFromAvxMemForm .W32).run = Form.MOVD_MEMd_XMMd_1 from FormName.run_MOVD_MEMd_XMMd_1]
    simp only [step, Form.MOVD_MEMd_XMMd_1, hd_as, hd_mod, hd_rm, hd_ip, hdr]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, Read_XMM_run _ hτ s hs]
    simp only [Outcome.bind, run_bind, run_pure, cond_LockPrefix_run, hlock, hW1, hrep, cond_REP_Not0,
      bne_self_eq_false, c9, c2, c3, Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOV_WDQ_32,
      slice_xmm_32]
    rfl
  · rw [show (movFromAvxMemForm .W64).run = Form.MOVQ_MEMq_XMMq_0FD6_1 from FormName.run_MOVQ_MEMq_XMMq_0FD6_1]
    simp only [step, Form.MOVQ_MEMq_XMMq_0FD6_1, hd_as, hd_mod, hd_rm, hd_ip, hdr]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, Read_XMM_run _ hτ s hs, ho, Logic.not_bool, Bool.not_true, Bool.false_eq_true,
      ite_false]
    simp only [Outcome.bind, run_bind, run_pure, cond_LockPrefix_run, hlock, hrep, cond_REP_Not0,
      bne_self_eq_false, c9, c2, c3, Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOV_WDQ_64,
      slice_xmm_64]
    rfl

/-- Kraken's `movd`/`movq mem, xmm`: the store must succeed. -/
theorem interp_movFromAvx_mem [Labels] (a n : Width) (m : AddrExpr) (s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx a .W128 (.movFromAvx n (.mem m) (.xmm s))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) n.bytes = some j) ∧
      post (movMemK n (memAddrA a st.regs.get64 p.upper.toBitVec m dp) ((st.zmms.get (.xmm s)).take n.bits) st
        p.upper) := by
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, MachineData.set, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.store_eq,
    Kraken.Effects.All_require_write_access]
  split
  · rename_i j hj; simp only [Kraken.Effects.All, hj]; exact ⟨fun h => ⟨⟨j, rfl⟩, h⟩, fun h => h.2⟩
  · rename_i hj; simp [Kraken.Effects.All, hj]

/-- Kraken's `movd m32, xmm` and `movq m64, xmm` match Intel's spec, for `xmm0` to `xmm15` and every
memory operand in scope: both store the low 32 or 64 bits, and fault when the address is unmapped
(at any alignment). -/
theorem movFromAvx_mem_matchesA {a : Width} (haw : AddrW a) (n : Width) (m : AddrExpr) (s : RegMm) :
    MatchesSDM (.avx a .W128 (.movFromAvx n (.mem m) (.xmm s))) := by
  have hl : (Instr.avx a .W128 (.movFromAvx n (.mem m) (.xmm s))).legacy = true := rfl
  refine matches_of_faultA _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_) hl
  obtain ⟨hn, hs, hform, hasz, hW, hrep0, hosz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes,
    h15⟩ := encode_movFromAvx_memA haw n m s choice _ e he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX a haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := movFromAvx_mem_step n hn s hs σ hinv p.lower.toBitVec e hrep0 hW hosz md rm hrm hR
    haw hasz _ _ hEA
  have hx : (σ.zmm s.fin).setWidth n.bits = (s₀.zmms.get (.xmm s)).take n.bits := by
    rw [xmm_take n hn, hrel.zmm]
  rw [hx] at hstep
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨n.bits, (s₀.zmms.get (.xmm s)).take n.bits⟩).run
        (popStart σ p.upper.toBitVec)).bind fun r => setMemTail.run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  exact movStore_step _ e s₀ p σ hinv hrel n seg hseg A _ hrun
    (fun post => by rw [← hA]; exact interp_movFromAvx_mem a n m s s₀ p dp hdp post)

theorem movFromAvx_mem_placeable (n : Width) (hn : n = .W32 ∨ n = .W64) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (.movFromAvx n (.mem m) (.xmm s))) := by
  rcases hn with rfl | rfl
  · exact placeable_of_one_row _ (row0 .MOVD_MEMd_XMMd_1 [.reg s.num false false, .rmMem m])
      fun _ => by show movFromAvxRows .W128 .W32 (.mem m) (.xmm s) = _; simp [movFromAvxRows, hs]
  · exact placeable_of_one_row _ (row0 .MOVQ_MEMq_XMMq_0FD6_1 [.reg s.num false false, .rmMem m])
      fun _ => by show movFromAvxRows .W128 .W64 (.mem m) (.xmm s) = _; simp [movFromAvxRows, hs]

/-! ## At a 32-bit address size -/

/-- Every `movd`/`movq` into an xmm register at a 32-bit address size: from a memory operand in
scope there (`AddrExpr.inScope32`) into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no
rows. -/
theorem movToAvx32_proved {aw : AvxWidth} (n : Width) (d : AvxReg aw) (src : RegOrMem n) :
    MatchesSDM (.avx .W32 aw (.movToAvx n d src)) ∧ Placeable (.avx .W32 aw (.movToAvx n d src)) := by
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [movToAvx_rows32]; unfold rows32; rw [h]; rfl
  · rcases src with r | m
    · cases h
    · rcases d with d | d | d
      · by_cases hn : n = .W32 ∨ n = .W64
        · by_cases hd : d.num < 16
          · refine ⟨movToAvx_mem_matchesA (.inl rfl) n d m, ?_⟩
            rcases hn with rfl | rfl
            · exact placeable_of_one_row _
                ((row0 .MOVD_XMMdq_MEMd_1 [.reg d.num false false, .rmMem m]).withAsz true) fun val => by
                  rw [movToAvx_rows32]; unfold rows32; rw [h]; simp [movToAvxRows, hd]
            · exact placeable_of_one_row _
                (((row0 .MOVQ_XMMdq_MEMq_0F7E_1 [.reg d.num false false, .rmMem m]).withRep .f3).withAsz true)
                fun val => by rw [movToAvx_rows32]; unfold rows32; rw [h]; simp [movToAvxRows, hd]
          · exact matches_of_no_rows _ fun val => by
              rw [movToAvx_rows32]; unfold rows32; rw [h]; cases n <;> simp [movToAvxRows, hd]
        · exact matches_of_no_rows _ fun val => by
            rw [movToAvx_rows32]; unfold rows32; rw [h]
            cases n <;> first | exact absurd (.inl rfl) hn | exact absurd (.inr rfl) hn | rfl
      all_goals exact matches_of_no_rows _ fun val => by rw [movToAvx_rows32]; unfold rows32; rw [h]; cases n <;> rfl

/-- Every `movd`/`movq` out of an xmm register at a 32-bit address size, likewise. -/
theorem movFromAvx32_proved {aw : AvxWidth} (n : Width) (dst : Dst n) (s : AvxReg aw) :
    MatchesSDM (.avx .W32 aw (.movFromAvx n dst s)) ∧ Placeable (.avx .W32 aw (.movFromAvx n dst s)) := by
  cases h : memInScope32 dst.mem?
  · exact matches_of_no_rows _ fun val => by rw [movFromAvx_rows32]; unfold rows32; rw [h]; rfl
  · rcases dst with r | m
    · cases h
    · rcases s with s | s | s
      · by_cases hn : n = .W32 ∨ n = .W64
        · by_cases hs : s.num < 16
          · refine ⟨movFromAvx_mem_matchesA (.inl rfl) n m s, ?_⟩
            rcases hn with rfl | rfl
            · exact placeable_of_one_row _
                ((row0 .MOVD_MEMd_XMMd_1 [.reg s.num false false, .rmMem m]).withAsz true) fun val => by
                  rw [movFromAvx_rows32]; unfold rows32; rw [h]; simp [movFromAvxRows, hs]
            · exact placeable_of_one_row _
                ((row0 .MOVQ_MEMq_XMMq_0FD6_1 [.reg s.num false false, .rmMem m]).withAsz true) fun val => by
                  rw [movFromAvx_rows32]; unfold rows32; rw [h]; simp [movFromAvxRows, hs]
          · exact matches_of_no_rows _ fun val => by
              rw [movFromAvx_rows32]; unfold rows32; rw [h]; cases n <;> simp [movFromAvxRows, hs]
        · exact matches_of_no_rows _ fun val => by
            rw [movFromAvx_rows32]; unfold rows32; rw [h]
            cases n <;> first | exact absurd (.inl rfl) hn | exact absurd (.inr rfl) hn | rfl
      all_goals exact matches_of_no_rows _ fun val => by rw [movFromAvx_rows32]; unfold rows32; rw [h]; cases n <;> rfl

end KrakenSDM.Spec
