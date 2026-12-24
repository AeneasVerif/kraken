module

public import KrakenSDM.Proofs.Unpack
public import KrakenSDM.Proofs.Vpshufb
public import KrakenSDM.Proofs.Vpermi2
public import KrakenSDM.Coverage
import all Kraken.Mem

open Kraken.X64

/-!
# AVX `vpunpckl` and `vpunpckh`

Soundness and completeness of Kraken's `vpunpckl n dst, src1, src2` and `vpunpckh n` at every lane
width (`bw`, `wd`, `dq`, `qdq`), in every shape the encoder accepts (`vpunpckRows`, which is
`avx3Rows`): `src1` in `VEX.vvvv` or `EVEX.vvvv`, `src2` a register or any memory operand in scope,
VEX (`VEX.128/256.66.0F.WIG`) for xmm and ymm registers 0 to 15 and EVEX elsewhere (zmm, or a
register from 16 to 31), at both address sizes.

The proofs are stated once for `high : Bool` and `n : Width`. The spec's interleave loops
(`Instr_UNPCKL_lanes`, `Instr_UNPCKH_lanes`, and with `k0` the masked loops of the EVEX forms) are
Kraken's `BitVec.unpack` (`Proofs/Unpack.lean`). The VEX forms and the EVEX `bw`/`wd` forms (`WIG`,
no broadcast, `#UD` on `EVEX.b`) read the memory operand with `Logical_Mem_Read`; the EVEX `dq`
(`W0`) and `qdq` (`W1`) forms read it with `Vector_Mem_Read`, which without broadcast is the same
read of the whole vector. None checks alignment, as Kraken does not; both sides clear the
destination above the vector length.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## Instructions, forms and loops -/

/-- Kraken's `vpunpckh n` (`high`) or `vpunpckl n`. -/
def unpOp (high : Bool) (n : Width) {aw : AvxWidth} (d : AvxDst aw) (a b : AvxRegOrMem aw) : AvxOperation aw :=
  match high with
  | true => .vpunpckh n d a b
  | false => .vpunpckl n d a b

/-- `EVEX.W` of the EVEX forms: `W1` for `qdq`, `W0` (or `WIG`, which the encoder sets to 0)
otherwise. -/
def unpW : Width → Bool
  | .W64 => true
  | _ => false

/-- The spec's unmasked interleave loop. -/
def unpL (high : Bool) : Int → Int → Bits → Bits → M Bits :=
  match high with
  | true => Instr_UNPCKH_lanes
  | false => Instr_UNPCKL_lanes

/-- The spec's masked interleave loop. -/
def unpLm (high : Bool) : Int → Int → Bits → Bits → Bits → Bits → Instruction_Context → Bits → M Bits :=
  match high with
  | true => Instr_UNPCKH_lanes_m
  | false => Instr_UNPCKL_lanes_m

theorem unpL_aw (high : Bool) (n : Width) (aw : AvxWidth) (σ : St) (x y : BitVec aw.bits) :
    (unpL high (n.bits : Int) (aw.bits : Int) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩).run σ =
      .ok (⟨aw.bits, BitVec.unpack n.toLaneWidth high x y⟩, σ) := by
  cases high
  · exact Instr_UNPCKL_lanes_aw n aw σ x y
  · exact Instr_UNPCKH_lanes_aw n aw σ x y

theorem unpLm_aw (high : Bool) (n : Width) (aw : AvxWidth) (σ : St) (old : Bits) (x y : BitVec aw.bits)
    (c : Instruction_Context) (md : Bits) :
    (unpLm high (n.bits : Int) (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ c md).run σ =
      .ok (⟨aw.bits, BitVec.unpack n.toLaneWidth high x y⟩, σ) := by
  cases high
  · exact Instr_UNPCKL_lanes_m_aw n aw σ old x y c md
  · exact Instr_UNPCKH_lanes_m_aw n aw σ old x y c md

/-- The VEX register form at vector length `aw` (xmm or ymm). -/
def unpVexRRForm (high : Bool) (n : Width) (aw : AvxWidth) : FormName :=
  (((vpunpckForms high n).vex aw).map Prod.fst).getD .VPUNPCKLBW_XMMdq_XMMdq_XMMdq

/-- The VEX memory form at vector length `aw` (xmm or ymm). -/
def unpVexMForm (high : Bool) (n : Width) (aw : AvxWidth) : FormName :=
  (((vpunpckForms high n).vex aw).map Prod.snd).getD .VPUNPCKLBW_XMMdq_XMMdq_MEMdq

/-- The EVEX register form at vector length `aw`. -/
def unpFormRR (high : Bool) (n : Width) (aw : AvxWidth) : FormName := (vpunpckForms high n).evexRR aw

/-- The EVEX memory form at vector length `aw`. -/
def unpFormM (high : Bool) (n : Width) (aw : AvxWidth) : FormName := (vpunpckForms high n).evexRM aw

theorem unp_vex (high : Bool) (n : Width) (aw : AvxWidth) (hw : aw ≠ .W512) :
    (vpunpckForms high n).vex aw = some (unpVexRRForm high n aw, unpVexMForm high n aw) := by
  cases high <;> cases n <;> cases aw <;> first | rfl | exact absurd rfl hw

theorem unp_vex512 (high : Bool) (n : Width) : (vpunpckForms high n).vex .W512 = none := by
  cases high <;> cases n <;> rfl

theorem unpVexRRForm_ok (high : Bool) (n : Width) (aw : AvxWidth) (hw : aw ≠ .W512) :
    VexShufForm (unpVexRRForm high n aw) false := by
  cases high <;> cases n <;> cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩

theorem unpVexMForm_ok (high : Bool) (n : Width) (aw : AvxWidth) (hw : aw ≠ .W512) :
    VexShufForm (unpVexMForm high n aw) true := by
  cases high <;> cases n <;> cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩

theorem unpFormRR_ok (high : Bool) (n : Width) (aw : AvxWidth) : PermForm (unpFormRR high n aw) false (unpW n) := by
  cases high <;> cases n <;> cases aw <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩

theorem unpFormM_ok (high : Bool) (n : Width) (aw : AvxWidth) :
    PermForm (unpFormM high n aw) true (unpW n) ∧ (unpFormM high n aw).encoding.disp8n = aw.bytes := by
  cases high <;> cases n <;> cases aw <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem unpFormRR_pp (high : Bool) (n : Width) (aw : AvxWidth) :
    ppOf (unpFormRR high n aw).encoding.mandatoryPrefix = 1 := by
  cases high <;> cases n <;> cases aw <;> rfl

theorem unpFormM_pp (high : Bool) (n : Width) (aw : AvxWidth) :
    ppOf (unpFormM high n aw).encoding.mandatoryPrefix = 1 := by
  cases high <;> cases n <;> cases aw <;> rfl

theorem unp_feature (high : Bool) (n : Width) {ad : Width} {aw : AvxWidth} (d : AvxDst aw) (a b : AvxRegOrMem aw) :
    ∀ F : Features, (Instr.avx ad aw (unpOp high n d a b)).features ≤ F → ∀ σ, Inv σ F → VexOn σ := by
  cases high
  · exact vex_feature (.vpunpckl n d a b) rfl
  · exact vex_feature (.vpunpckh n d a b) rfl

/-! ## Rows -/

theorem avx3_rrV (F : Avx3Forms) {aw : AvxWidth} (d a b : AvxReg aw) {rr rm : FormName}
    (hF : F.vex aw = some (rr, rm)) (h16 : d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) :
    avx3Rows F [] aw (.avx d) (.avx a) (.avx b) =
      [vexRow rr a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]] := by
  simp only [avx3Rows, hF, h16.1, h16.2.1, h16.2.2, and_self, ite_true, List.append_nil]

theorem avx3_rrE (F : Avx3Forms) {aw : AvxWidth} (d a b : AvxReg aw)
    (hE : ∀ rr rm, F.vex aw = some (rr, rm) → ¬ (d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) :
    avx3Rows F [] aw (.avx d) (.avx a) (.avx b) =
      [evexRow (F.evexRR aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]] := by
  simp only [avx3Rows, List.append_nil]
  split
  next rr rm hp => rw [ite_eq_right (hE rr rm hp)]
  next => rfl

theorem avx3_mV (F : Avx3Forms) {aw : AvxWidth} (d a : AvxReg aw) (m : AddrExpr) {rr rm : FormName}
    (hF : F.vex aw = some (rr, rm)) (h16 : d.base.num < 16 ∧ a.base.num < 16) :
    avx3Rows F [] aw (.avx d) (.avx a) (.mem m) =
      [vexRow rm a.base.num [.reg d.base.num false false, .rmMem m]] := by
  simp only [avx3Rows, hF, h16.1, h16.2, and_self, ite_true, List.append_nil]

theorem avx3_mE (F : Avx3Forms) {aw : AvxWidth} (d a : AvxReg aw) (m : AddrExpr)
    (hE : ∀ rr rm, F.vex aw = some (rr, rm) → ¬ (d.base.num < 16 ∧ a.base.num < 16)) :
    avx3Rows F [] aw (.avx d) (.avx a) (.mem m) =
      [evexRow (F.evexRM aw) a.base.num [.reg d.base.num false false, .evexMem (F.evexRM aw) m]] := by
  simp only [avx3Rows, List.append_nil]
  split
  next rr rm hp => rw [ite_eq_right (hE rr rm hp)]
  next => rfl

theorem unp_rows (high : Bool) (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    rows (.avx .W64 aw (unpOp high n dst a b)) val = avx3Rows (vpunpckForms high n) [] aw dst a b := by
  cases high <;> rfl

theorem rows_unp32 (high : Bool) (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    rows (.avx .W32 aw (unpOp high n dst a b)) val =
      rows32 (avxMem3? dst a b) (rows (.avx .W64 aw (unpOp high n dst a b)) val) := by
  cases high <;> rfl

/-- The VEX register shapes: xmm or ymm, registers 0 to 15. -/
theorem unp_rows_rrV (high : Bool) (n : Width) (aw : AvxWidth) (hw : aw ≠ .W512) (d a b : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) (val : Val) :
    rows (.avx .W64 aw (unpOp high n (.avx d) (.avx a) (.avx b))) val =
      [vexRow (unpVexRRForm high n aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]] := by
  rw [unp_rows]; exact avx3_rrV _ d a b (unp_vex high n aw hw) h16

/-- The EVEX register shapes: those VEX does not reach. -/
theorem unp_rows_rrE (high : Bool) (n : Width) (aw : AvxWidth) (d a b : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) (val : Val) :
    rows (.avx .W64 aw (unpOp high n (.avx d) (.avx a) (.avx b))) val =
      [evexRow (unpFormRR high n aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]] := by
  rw [unp_rows]
  refine avx3_rrE _ d a b fun rr rm hp h => hE ⟨fun h5 => ?_, h⟩
  subst h5; rw [unp_vex512] at hp; cases hp

/-- The VEX memory shapes at 64 bits: xmm or ymm, registers 0 to 15. -/
theorem unp_rows_mV (high : Bool) (n : Width) (aw : AvxWidth) (hw : aw ≠ .W512) (d a : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16) (m : AddrExpr) (val : Val) :
    rows (.avx .W64 aw (unpOp high n (.avx d) (.avx a) (.mem m))) val =
      [vexRow (unpVexMForm high n aw) a.base.num [.reg d.base.num false false, .rmMem m]] := by
  rw [unp_rows]; exact avx3_mV _ d a m (unp_vex high n aw hw) h16

/-- The EVEX memory shapes at 64 bits: those VEX does not reach. -/
theorem unp_rows_mE (high : Bool) (n : Width) (aw : AvxWidth) (d a : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16)) (m : AddrExpr) (val : Val) :
    rows (.avx .W64 aw (unpOp high n (.avx d) (.avx a) (.mem m))) val =
      [evexRow (unpFormM high n aw) a.base.num [.reg d.base.num false false, .evexMem (unpFormM high n aw) m]] := by
  rw [unp_rows]
  refine avx3_mE _ d a m fun rr rm hp h => hE ⟨fun h5 => ?_, h⟩
  subst h5; rw [unp_vex512] at hp; cases hp

/-- The VEX memory shapes at address size `ad`: the VEX row, with a `67` at 32 bits. -/
theorem unp_rows_mVA {ad : Width} (had : AddrW ad) (high : Bool) (n : Width) (aw : AvxWidth) (hw : aw ≠ .W512)
    (d a : AvxReg aw) (h16 : d.base.num < 16 ∧ a.base.num < 16) (m : AddrExpr) (val : Val) :
    ∀ q ∈ rows (.avx ad aw (unpOp high n (.avx d) (.avx a) (.mem m))) val,
      q = (vexRow (unpVexMForm high n aw) a.base.num [.reg d.base.num false false, .rmMem m]).withAsz (ad == .W32) := by
  intro q hq
  rcases had with rfl | rfl
  · rw [rows_unp32, unp_rows_mV high n aw hw d a h16 m] at hq
    unfold rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [unp_rows_mV high n aw hw d a h16 m, List.mem_singleton] at hq
    rw [hq]; rfl

/-- The EVEX memory shapes at address size `ad`: the EVEX row, with a `67` at 32 bits. -/
theorem unp_rows_mEA {ad : Width} (had : AddrW ad) (high : Bool) (n : Width) (aw : AvxWidth) (d a : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16)) (m : AddrExpr) (val : Val) :
    ∀ q ∈ rows (.avx ad aw (unpOp high n (.avx d) (.avx a) (.mem m))) val,
      q = (evexRow (unpFormM high n aw) a.base.num [.reg d.base.num false false, .evexMem (unpFormM high n aw) m]).withAsz
        (ad == .W32) := by
  intro q hq
  rcases had with rfl | rfl
  · rw [rows_unp32, unp_rows_mE high n aw d a hE m] at hq
    unfold rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [unp_rows_mE high n aw d a hE m, List.mem_singleton] at hq
    rw [hq]; rfl

/-! ## Between registers -/

/-- Kraken's `vpunpckl`/`vpunpckh` on registers. -/
theorem interp_unp_rr [Labels] (high : Bool) (n : Width) {aw : AvxWidth} (d a b : AvxReg aw) (st : MachineData)
    (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (unpOp high n (.avx d) (.avx a) (.avx b))) st p).All post ↔
      post ⟨st.setAvxReg d (BitVec.unpack n.toLaneWidth high (st.zmms.get a) (st.zmms.get b)), p.upper⟩ := by
  cases high <;> exact Iff.rfl

/-! ### VEX -/

/-- The VEX register forms at vector length `aw`. -/
def unpVexRR (high : Bool) (n : Width) (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let s1 := (← rdW aw src1)
  let s2 := (← rdW aw src2)
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← unpL high (n.bits : Int) (aw.bits : Int) s1 s2)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The spec's VEX `vpunpckl`/`vpunpckh` on registers. -/
theorem unpVexRR_run (high : Bool) (n : Width) (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int))
    (ha : Isa.Unsigned src1 = (a.num : Int)) (hb : Isa.Unsigned src2 = (b.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hl : dc.context.lock_prefix_present = false)
    (hvex : dc.context.vex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (unpVexRR high n aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((BitVec.unpack n.toLaneWidth high ((σ.zmm a.fin).setWidth aw.bits)
        ((σ.zmm b.fin).setWidth aw.bits)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, unpVexRR, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb, Outcome.bind, shufb_pp _ hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, hvex, Logic.or_bool, Bool.true_or]
  rw [unpL_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem unpVexRRForm_run (high : Bool) (n : Width) (aw : AvxWidth) (hw : aw ≠ .W512) (dc : Decode) :
    FormName.run (unpVexRRForm high n aw) dc =
      unpVexRR high n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases high <;> cases n <;> cases aw
  · exact (congrFun FormName.run_VPUNPCKLBW_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLBW_YMMqq_YMMqq_YMMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKLWD_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLWD_YMMqq_YMMqq_YMMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKLDQ_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLDQ_YMMqq_YMMqq_YMMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKLQDQ_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLQDQ_YMMqq_YMMqq_YMMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKHBW_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHBW_YMMqq_YMMqq_YMMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKHWD_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHWD_YMMqq_YMMqq_YMMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKHDQ_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHDQ_YMMqq_YMMqq_YMMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKHQDQ_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHQDQ_YMMqq_YMMqq_YMMqq dc).trans rfl
  · exact absurd rfl hw

/-- What `encode` gives for a VEX `vpunpckl`/`vpunpckh` on registers: `src1` in `VEX.vvvv`. -/
theorem encode_unp_rrV (high : Bool) (n : Width) (aw : AvxWidth) (hw : aw ≠ .W512) (d a b : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (unpOp high n (.avx d) (.avx a) (.avx b))) choice val = some e) :
    e.form = unpVexRRForm high n aw ∧ VexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.vexF.vvvv = a.base.num ∧
      e.vexF.pp = 1 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [unp_rows_rrV high n aw hw d a b h16, List.mem_singleton] at hr
  subst hr
  have hf := unpVexRRForm_ok high n aw hw
  have hl := vexRow_layout _ _ _ _ _ e hm hf.ok h16.2.1 (by simp [Place.ok, h16.1, h16.2.2]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, vexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp [Fields.vexBytes], rfl, hf.pp, rfl, rfl, rfl⟩

/-- Kraken's `vpunpckl`/`vpunpckh` on registers matches Intel's spec in the shapes it encodes with
VEX (xmm or ymm, registers 0 to 15): both interleave the lanes of each 16-byte block and clear the
destination above the vector length. -/
theorem unp_rr_matchesV (high : Bool) (n : Width) (aw : AvxWidth) (hw : aw ≠ .W512) (d a b : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) :
    MatchesSDM (.avx .W64 aw (unpOp high n (.avx d) (.avx a) (.avx b))) := by
  refine matches_of_stepVex _ _ (unp_feature high n _ _ _)
    (fun p choice e he => (encode_unp_rrV high n aw hw d a b h16 choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hpp, hrm, hR, hB⟩ := encode_unp_rrV high n aw hw d a b h16 choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  generalize hdc : e.decodeV e.vexF p.lower.toBitVec σ.ds = dc
  have hstep := unpVexRR_run high n aw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context)
    (by subst hdc; simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some]
        exact xidx_unsigned _ h16.1)
    (by subst hdc; simp only [Enc.decodeV, ctxV, ctx0, hvv]; rw [vvvv_xidx _ h16.2.1]; exact xidx_unsigned _ h16.2.1)
    (by subst hdc; simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_reg _ _ h16.2.2 (by simp only [ctxV, hB]) rfl rfl]; exact xidx_unsigned _ h16.2.2)
    (by subst hdc; simp only [Enc.decodeV, ctxV, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) p.upper.toBitVec
    (by subst hdc; rw [← hu]; rfl)
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw' : BitVec.unpack n.toLaneWidth high (s₀.zmms.get a) (s₀.zmms.get b) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, unpVexRRForm_run high n aw hw, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_unp_rr, hw']; exact Iff.rfl

/-! ### EVEX -/

/-- The EVEX register forms of `bw` and `wd` (`WIG`) at vector length `aw`. -/
def unpEvexRRB (high : Bool) (n : Width) (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let s2 := (← rdW aw src2)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← unpLm high (n.bits : Int) (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The EVEX register forms of `dq` (`W0`) and `qdq` (`W1`) at vector length `aw`. -/
def unpEvexRRD (high : Bool) (n : Width) (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let s2 := (← rdW aw src2)
  if (Logic.not (Logic.and (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0))) (IsaEq.eq d.context.rex_w (Isa.bv 1 (unpW n).toNat)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← condW (unpW n) d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← unpLm high (n.bits : Int) (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The EVEX register forms at vector length `aw`. -/
def unpEvexRR (high : Bool) : Width → AvxWidth → Bits → Bits → Bits → Decode → M Unit
  | .W8 => unpEvexRRB high .W8
  | .W16 => unpEvexRRB high .W16
  | .W32 => unpEvexRRD high .W32
  | .W64 => unpEvexRRD high .W64

theorem unp_checkD (c : Instruction_Context) (q : Bool) (hpp : c.vex_pp = Isa.bv 2 1) (hb : c.evex_b = Isa.bv 1 0)
    (hw : c.rex_w = Isa.bv 1 q.toNat) :
    Logic.not (Logic.and (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 1)) (IsaEq.eq c.evex_b (Isa.bv 1 0)))
      (IsaEq.eq c.rex_w (Isa.bv 1 q.toNat))) = false := by
  rw [hpp, hb, hw]; cases q <;> decide

theorem unpEvexRRB_run (high : Bool) (n : Width) (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int))
    (ha : Isa.Unsigned src1 = (a.num : Int)) (hb2 : Isa.Unsigned src2 = (b.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (he : dc.context.evex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (unpEvexRRB high n aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((BitVec.unpack n.toLaneWidth high ((σ.zmm a.fin).setWidth aw.bits)
        ((σ.zmm b.fin).setWidth aw.bits)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, unpEvexRRB, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb2, Outcome.bind, haaa,
    Read_Mask_zero, shufb_checkE _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [unpLm_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem unpEvexRRD_run (high : Bool) (n : Width) (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int))
    (ha : Isa.Unsigned src1 = (a.num : Int)) (hb2 : Isa.Unsigned src2 = (b.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (unpW n).toNat)
    (he : dc.context.evex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (unpEvexRRD high n aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((BitVec.unpack n.toLaneWidth high ((σ.zmm a.fin).setWidth aw.bits)
        ((σ.zmm b.fin).setWidth aw.bits)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, unpEvexRRD, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb2, Outcome.bind, haaa,
    Read_Mask_zero, unp_checkD _ _ hpp hb hw]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run _ _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [unpLm_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's EVEX `vpunpckl`/`vpunpckh` on registers, at every lane width. -/
theorem unpEvexRR_run (high : Bool) (n : Width) (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int))
    (ha : Isa.Unsigned src1 = (a.num : Int)) (hb2 : Isa.Unsigned src2 = (b.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (unpW n).toNat)
    (he : dc.context.evex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (unpEvexRR high n aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((BitVec.unpack n.toLaneWidth high ((σ.zmm a.fin).setWidth aw.bits)
        ((σ.zmm b.fin).setWidth aw.bits)).setWidth 512) σ nip) := by
  cases n
  · exact unpEvexRRB_run high .W8 aw d a b σ h hv dc dst src1 src2 hd ha hb2 hpp hb haaa hl he nip hip
  · exact unpEvexRRB_run high .W16 aw d a b σ h hv dc dst src1 src2 hd ha hb2 hpp hb haaa hl he nip hip
  · exact unpEvexRRD_run high .W32 aw d a b σ h hv dc dst src1 src2 hd ha hb2 hpp hb haaa hl hw he nip hip
  · exact unpEvexRRD_run high .W64 aw d a b σ h hv dc dst src1 src2 hd ha hb2 hpp hb haaa hl hw he nip hip

theorem unpFormRR_run (high : Bool) (n : Width) (aw : AvxWidth) (dc : Decode) : FormName.run (unpFormRR high n aw) dc =
    unpEvexRR high n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases high <;> cases n <;> cases aw
  · exact (congrFun FormName.run_VPUNPCKLBW_XMMu8_MASKmskw_XMMu8_XMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLBW_YMMu8_MASKmskw_YMMu8_YMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLBW_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLWD_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLWD_YMMu16_MASKmskw_YMMu16_YMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLWD_ZMMu16_MASKmskw_ZMMu16_ZMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLDQ_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLDQ_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLDQ_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLQDQ_XMMu64_MASKmskw_XMMu64_XMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLQDQ_YMMu64_MASKmskw_YMMu64_YMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLQDQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHBW_XMMu8_MASKmskw_XMMu8_XMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHBW_YMMu8_MASKmskw_YMMu8_YMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHBW_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHWD_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHWD_YMMu16_MASKmskw_YMMu16_YMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHWD_ZMMu16_MASKmskw_ZMMu16_ZMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHDQ_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHDQ_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHDQ_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHQDQ_XMMu64_MASKmskw_XMMu64_XMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHQDQ_YMMu64_MASKmskw_YMMu64_YMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHQDQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK dc).trans rfl

/-- What `encode` gives for an EVEX `vpunpckl`/`vpunpckh` on registers: `src1` in `EVEX.vvvv`. -/
theorem encode_unp_rrE (high : Bool) (n : Width) (aw : AvxWidth) (d a b : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (unpOp high n (.avx d) (.avx a) (.avx b))) choice val = some e) :
    e.form = unpFormRR high n aw ∧ EvexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.evexF.vvvv = a.base.num ∧
      e.fields.rexW = unpW n ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [unp_rows_rrE high n aw d a b hE, List.mem_singleton] at hr
  subst hr
  have hf := unpFormRR_ok high n aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok ha (by simp [Place.okE, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, unpFormRR_pp high n aw⟩

/-- Kraken's `vpunpckl`/`vpunpckh` on registers matches Intel's spec in the shapes it encodes with
EVEX (zmm, or a register from 16 to 31): both interleave the lanes of each 16-byte block and clear
the destination above the vector length. -/
theorem unp_rr_matchesE (high : Bool) (n : Width) (aw : AvxWidth) (d a b : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) :
    MatchesSDM (.avx .W64 aw (unpOp high n (.avx d) (.avx a) (.avx b))) := by
  refine matches_of_stepEvex _ _ (unp_feature high n _ _ _)
    (fun p choice e he => (encode_unp_rrE high n aw d a b hE choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hW, hX, hrm, hR, hB, hpp⟩ := encode_unp_rrE high n aw d a b hE choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := unpEvexRR_run high n aw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ ha)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hb (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]) (by subst hdc; rfl) p.upper.toBitVec
    (by subst hdc; rw [← hu]; rfl)
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw : BitVec.unpack n.toLaneWidth high (s₀.zmms.get a) (s₀.zmms.get b) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, unpFormRR_run, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_unp_rr, hw]; exact Iff.rfl

/-! ## With a memory source -/

/-- Kraken's `vpunpckl`/`vpunpckh` with a memory source: the load must succeed, at any alignment. -/
theorem interp_unp_mem [Labels] (high : Bool) (n : Width) (ad : Width) {aw : AvxWidth} (d a : AvxReg aw)
    (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp)
    (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (unpOp high n (.avx d) (.avx a) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d (BitVec.unpack n.toLaneWidth high (st.zmms.get a) (BitVec.ofInt aw.bits i)), p.upper⟩ := by
  cases high <;>
  · simp only [unpOp, Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvx, Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
      Bool.false_eq_true, ite_false]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
    | none => simp [Kraken.Effects.All]
    | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

/-! ### VEX -/

/-- The VEX memory forms at vector length `aw`. -/
def unpVexMem (high : Bool) (n : Width) (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let s1 := (← rdW aw src1)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Logical_Mem_Read segment effective_address (aw.bits : Int))
  Next_IP_write next_ip0
  let result := (← unpL high (n.bits : Int) (aw.bits : Int) s1 s2)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- What VEX `vpunpckl`/`vpunpckh` with a memory source does after the read of `v`. -/
def unpVexMemTail (high : Bool) (n : Width) (aw : AvxWidth) (dst : Bits) (nip : BitVec 64) (x v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← unpL high (n.bits : Int) (aw.bits : Int) x v
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem unpVexMForm_run (high : Bool) (n : Width) (aw : AvxWidth) (hw : aw ≠ .W512) (dc : Decode) :
    FormName.run (unpVexMForm high n aw) dc =
      unpVexMem high n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        dc := by
  cases high <;> cases n <;> cases aw
  · exact (congrFun FormName.run_VPUNPCKLBW_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLBW_YMMqq_YMMqq_MEMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKLWD_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLWD_YMMqq_YMMqq_MEMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKLDQ_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLDQ_YMMqq_YMMqq_MEMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKLQDQ_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLQDQ_YMMqq_YMMqq_MEMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKHBW_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHBW_YMMqq_YMMqq_MEMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKHWD_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHWD_YMMqq_YMMqq_MEMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKHDQ_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHDQ_YMMqq_YMMqq_MEMqq dc).trans rfl
  · exact absurd rfl hw
  · exact (congrFun FormName.run_VPUNPCKHQDQ_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHQDQ_YMMqq_YMMqq_MEMqq dc).trans rfl
  · exact absurd rfl hw

/-- The spec's VEX `vpunpckl`/`vpunpckh` with a memory source, up to the memory read. -/
theorem unpVexMem_step (high : Bool) (n : Width) (aw : AvxWidth) (a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src1 : Bits) (ha : Isa.Unsigned src1 = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width} (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hl : dc.context.lock_prefix_present = false)
    (hvex : dc.context.vex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (unpVexMem high n aw dst src1 dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (aw.bits : Int)).run (resetStep σ)).bind
          fun r => (unpVexMemTail high n aw dst nip ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, unpVexMem, has, hmod, hrm, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ a src1 ha, shufb_pp _ hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, hvex, Logic.or_bool, Bool.true_or, Outcome.bind_assoc, unpVexMemTail]
  rfl

theorem unpVexMemTail_run (high : Bool) (n : Width) (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dst : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (nip : BitVec 64) (x v : BitVec aw.bits) :
    (unpVexMemTail high n aw dst nip ⟨aw.bits, x⟩ ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((BitVec.unpack n.toLaneWidth high x v).setWidth 512) σ nip) := by
  simp only [unpVexMemTail, run_bind, Outcome.bind, run_Next_IP_write, unpL_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's `vpunpckl`/`vpunpckh` with a memory source matches Intel's spec in the shapes it encodes
with VEX (xmm or ymm, registers 0 to 15), for every memory operand in scope: both fault when the
vector is not mapped, with no alignment check; otherwise both interleave. -/
theorem unp_mem_matchesVA {ad : Width} (had : AddrW ad) (high : Bool) (n : Width) (aw : AvxWidth) (hw : aw ≠ .W512)
    (d a : AvxReg aw) (h16 : d.base.num < 16 ∧ a.base.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx ad aw (unpOp high n (.avx d) (.avx a) (.mem m))) := by
  have hf := unpVexMForm_ok high n aw hw
  refine matches_of_faultVexA _ _ (unp_feature high n _ _ _)
    (fun p choice e he => (encode_vpaddd_mA _ _ d.base a.base h16.1 h16.2 m choice _ e _
      (unp_rows_mVA had high n aw hw d a h16 m _) hf.digits hf.ok hf.modrm hf.memory hf.pp he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vpaddd_mA _ _ d.base a.base h16.1 h16.2 m choice _ e _ (unp_rows_mVA had high n aw hw d a h16 m _)
      hf.digits hf.ok hf.modrm hf.memory hf.pp he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) ad had
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  generalize hdc : e.decodeVA e.vexF p.lower.toBitVec σ.ds = dc at hEA
  have hdst : Isa.Unsigned ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) = (d.base.num : Int) := by
    subst hdc; simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some]
    exact xidx_unsigned _ h16.1
  obtain ⟨seg, hseg, hstep⟩ := unpVexMem_step high n aw a.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (by subst hdc; simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvv]; rw [vvvv_xidx _ h16.2]
        exact xidx_unsigned _ h16.2) md rm
    (by subst hdc; simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeVA, ctxVA, ctxV, hpp]) (by subst hdc; rfl) (by subst hdc; rfl)
    _ _ _ (by subst hdc; rfl) hEA
  rw [hrel.zmm, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeVA e.vexF p.lower.toBitVec σ.ds))).run σ := rfl
  rw [hform, unpVexMForm_run high n aw hw, hdc, hstep] at hrun
  have hK := interp_unp_mem high n ad d a m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_faultW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _
        (by simp [hl])
  | some i =>
    generalize hw' : BitVec.unpack n.toLaneWidth high (s₀.zmms.get a) (BitVec.ofInt aw.bits i) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw']
    · rw [hrun]
      have hm' := Logical_Mem_Read_detW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg
        A i hl
      have ht := unpVexMemTail_run high n aw d.base σ hinv hv _ hdst p.upper.toBitVec (s₀.zmms.get a)
        (BitVec.ofInt aw.bits i)
      rw [hw'] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-! ### EVEX -/

/-- The EVEX memory forms of `bw` and `wd` (`WIG`, `Logical_Mem_Read`) at vector length `aw`. -/
def unpEvexMemB (high : Bool) (n : Width) (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (aw.bytes : Int) d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Logical_Mem_Read segment effective_address (aw.bits : Int))
  Next_IP_write next_ip0
  let result := (← unpLm high (n.bits : Int) (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The EVEX memory forms of `dq` (`W0`) and `qdq` (`W1`) (`Vector_Mem_Read`, broadcast with
`EVEX.b`) at vector length `aw`. -/
def unpEvexMemD (high : Bool) (n : Width) (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let disp8n := (← if (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) then (do pure (← Isa.div (n.bits : Int) (8 : Int))) else (do pure (aw.bytes : Int)))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm disp8n d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.rex_w (Isa.bv 1 (unpW n).toNat)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← condW (unpW n) d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Vector_Mem_Read (aw.bits : Int) (n.bits : Int) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) segment effective_address)
  Next_IP_write next_ip0
  let result := (← unpLm high (n.bits : Int) (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The EVEX memory forms at vector length `aw`. -/
def unpEvexMem (high : Bool) : Width → AvxWidth → Bits → Bits → Decode → M Unit
  | .W8 => unpEvexMemB high .W8
  | .W16 => unpEvexMemB high .W16
  | .W32 => unpEvexMemD high .W32
  | .W64 => unpEvexMemD high .W64

/-- What EVEX `vpunpckl`/`vpunpckh` with a memory source does after the read of `v`. -/
def unpEvexMemTail (high : Bool) (n : Width) (aw : AvxWidth) (dst old a : Bits) (dc : Decode) (nip : BitVec 64)
    (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← unpLm high (n.bits : Int) (aw.bits : Int) old (Isa.All_Ones 64) a v dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem unpEvexMemB_step (high : Bool) (n : Width) (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits) (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (unpEvexMemB high n aw dst src1 dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (aw.bits : Int)).run (resetStep σ)).bind
          fun r => (unpEvexMemTail high n aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, unpEvexMemB, has, hmod, hrm, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, haaa, Read_Mask_zero,
    shufb_checkE _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, unpEvexMemTail]
  rw [hmod]
  rfl

theorem unpEvexMemD_step (high : Bool) (n : Width) (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits) (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (unpW n).toNat) (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (unpEvexMemD high n aw dst src1 dc)).run σ =
        ((Vector_Mem_Read (aw.bits : Int) (n.bits : Int) false seg ⟨64, addr⟩).run (resetStep σ)).bind
          fun r => (unpEvexMemTail high n aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hb1 : IsaEq.eq dc.context.evex_b (Isa.bv 1 1) = false := by rw [hb]; decide
  have hp1 : Logic.not (Logic.and (IsaEq.eq dc.context.vex_pp (Isa.bv 2 1))
      (IsaEq.eq dc.context.rex_w (Isa.bv 1 (unpW n).toNat))) = false := by
    rw [hpp, hw]; cases unpW n <;> decide
  simp only [step, unpEvexMemD, has, hmod, hrm, hip, hb1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Bool.false_eq_true, ite_false, run_pure]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, haaa, Read_Mask_zero, hp1]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run _ _ _ hw,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, unpEvexMemTail]
  rw [hmod]
  rfl

/-- Without broadcast the `dq`/`qdq` forms' vector read is one read of the whole vector. -/
theorem unp_vmr (n : Width) (hn : n = .W32 ∨ n = .W64) (aw : AvxWidth) (seg : Segment) (ea : Bits) (σ : St) :
    (Vector_Mem_Read (aw.bits : Int) (n.bits : Int) false seg ea).run σ =
      (Logical_Mem_Read seg ea (aw.bits : Int)).run σ := by
  rcases hn with rfl | rfl
  · have := Vector_Mem_Read_aw false aw seg ea σ
    rw [← aw.bits_int'] at this; exact this
  · have := Vector_Mem_Read_aw true aw seg ea σ
    rw [← aw.bits_int'] at this; exact this

/-- The spec's EVEX `vpunpckl`/`vpunpckh` with a memory source, up to the memory read, at every lane
width. -/
theorem unpEvexMem_step (high : Bool) (n : Width) (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits) (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (unpW n).toNat) (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (unpEvexMem high n aw dst src1 dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (aw.bits : Int)).run (resetStep σ)).bind
          fun r => (unpEvexMemTail high n aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  cases n
  · exact unpEvexMemB_step high .W8 aw d a σ h hv dc dst src1 hd ha md rm hmod hrm has hpp hb haaa hl he ip addr nip
      hip hEA
  · exact unpEvexMemB_step high .W16 aw d a σ h hv dc dst src1 hd ha md rm hmod hrm has hpp hb haaa hl he ip addr nip
      hip hEA
  · obtain ⟨seg, hs, hst⟩ := unpEvexMemD_step high .W32 aw d a σ h hv dc dst src1 hd ha md rm hmod hrm has hpp hb haaa
      hl hw he ip addr nip hip hEA
    refine ⟨seg, hs, ?_⟩
    rw [show unpEvexMem high .W32 = unpEvexMemD high .W32 from rfl, hst, unp_vmr .W32 (.inl rfl)]
  · obtain ⟨seg, hs, hst⟩ := unpEvexMemD_step high .W64 aw d a σ h hv dc dst src1 hd ha md rm hmod hrm has hpp hb haaa
      hl hw he ip addr nip hip hEA
    refine ⟨seg, hs, ?_⟩
    rw [show unpEvexMem high .W64 = unpEvexMemD high .W64 from rfl, hst, unp_vmr .W64 (.inr rfl)]

theorem unpEvexMemTail_run (high : Bool) (n : Width) (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dst : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (old : Bits)
    (x v : BitVec aw.bits) :
    (unpEvexMemTail high n aw dst old ⟨aw.bits, x⟩ dc nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((BitVec.unpack n.toLaneWidth high x v).setWidth 512) σ nip) := by
  simp only [unpEvexMemTail, run_bind, Outcome.bind, run_Next_IP_write, unpLm_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem unpFormM_run (high : Bool) (n : Width) (aw : AvxWidth) (dc : Decode) : FormName.run (unpFormM high n aw) dc =
    unpEvexMem high n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      dc := by
  cases high <;> cases n <;> cases aw
  · exact (congrFun FormName.run_VPUNPCKLBW_XMMu8_MASKmskw_XMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLBW_YMMu8_MASKmskw_YMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLBW_ZMMu8_MASKmskw_ZMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLWD_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLWD_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLWD_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLDQ_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLDQ_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLDQ_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLQDQ_XMMu64_MASKmskw_XMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLQDQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKLQDQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHBW_XMMu8_MASKmskw_XMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHBW_YMMu8_MASKmskw_YMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHBW_ZMMu8_MASKmskw_ZMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHWD_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHWD_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHWD_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHDQ_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHDQ_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHDQ_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHQDQ_XMMu64_MASKmskw_XMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHQDQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPUNPCKHQDQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK dc).trans rfl

/-- What `encode` gives for an EVEX `vpunpckl`/`vpunpckh` with a memory source, at address size `ad`
(a `67` at 32 bits). -/
theorem encode_unp_memEA {ad : Width} (had : AddrW ad) (high : Bool) (n : Width) (aw : AvxWidth) (d a : AvxReg aw)
    (m : AddrExpr) (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16)) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx ad aw (unpOp high n (.avx d) (.avx a) (.mem m))) choice val = some e) :
    e.form = unpFormM high n aw ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧ e.evexF.vvvv = a.base.num ∧
    e.evexF.pp = 1 ∧ e.fields.rexW = unpW n ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr' := unp_rows_mEA had high n aw d a hE m val r hr
  generalize (ad == .W32) = asz at hr' ⊢
  subst hr'
  obtain ⟨hf, hn⟩ := unpFormM_ok high n aw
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
    refine ⟨rfl, hl, hasz, rfl, unpFormM_pp high n aw, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, hb, _,
      rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes] <;> omega

/-- Kraken's `vpunpckl`/`vpunpckh` with a memory source matches Intel's spec in the shapes it encodes
with EVEX (zmm, or a register from 16 to 31), for every memory operand in scope: both fault when the
vector is not mapped, with no alignment check; otherwise both interleave. -/
theorem unp_mem_matchesEA {ad : Width} (had : AddrW ad) (high : Bool) (n : Width) (aw : AvxWidth) (d a : AvxReg aw)
    (m : AddrExpr) (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16)) :
    MatchesSDM (.avx ad aw (unpOp high n (.avx d) (.avx a) (.mem m))) := by
  refine matches_of_faultEvexA _ _ (unp_feature high n _ _ _)
    (fun p choice e he => (encode_unp_memEA had high n aw d a m hE choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_unp_memEA had high n aw d a m hE choice _ e he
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
  obtain ⟨seg, hseg, hstep⟩ := unpEvexMem_step high n aw d.base a.base σ hinv hv dc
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
  rw [hform, unpFormM_run, hdc, hstep] at hrun
  have hK := interp_unp_mem high n ad d a m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_faultW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _
        (by simp [hl])
  | some i =>
    generalize hw : BitVec.unpack n.toLaneWidth high (s₀.zmms.get a) (BitVec.ofInt aw.bits i) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw]
    · rw [hrun]
      have hm' := Logical_Mem_Read_detW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg
        A i hl
      have ht := unpEvexMemTail_run high n aw d.base σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
        hdst dc p.upper.toBitVec ⟨aw.bits, s₀.zmms.get d⟩ (s₀.zmms.get a) (BitVec.ofInt aw.bits i)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-! ## Every shape -/

/-- Every `vpunpckl`/`vpunpckh` that `vpadddProved` admits, at a 64-bit address size: VEX where it
reaches, EVEX elsewhere. -/
theorem unp_proved (high : Bool) (n : Width) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w)
    (h : vpadddProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (unpOp high n dst a b)) ∧ Placeable (.avx .W64 w (unpOp high n dst a b)) := by
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
    simp only [vpadddProved, Bool.false_eq_true] at h
  · by_cases hV : w ≠ .W512 ∧ d.base.num < 16 ∧ x.base.num < 16 ∧ y.base.num < 16
    · exact ⟨unp_rr_matchesV high n w hV.1 d x y hV.2,
        placeable_of_one_row _ _ (unp_rows_rrV high n w hV.1 d x y hV.2)⟩
    · exact ⟨unp_rr_matchesE high n w d x y hV, placeable_of_one_row _ _ (unp_rows_rrE high n w d x y hV)⟩
  · by_cases hV : w ≠ .W512 ∧ d.base.num < 16 ∧ x.base.num < 16
    · exact ⟨unp_mem_matchesVA (.inr rfl) high n w hV.1 d x hV.2 mb,
        placeable_of_one_row _ _ (unp_rows_mV high n w hV.1 d x hV.2 mb)⟩
    · exact ⟨unp_mem_matchesEA (.inr rfl) high n w d x mb hV,
        placeable_of_one_row _ _ (unp_rows_mE high n w d x hV mb)⟩

/-- `vpunpckl`/`vpunpckh` at a 32-bit address size: with a memory source in scope there
(`avxMem3?`), the rows at 64 bits with a `67`, VEX where it reaches and EVEX elsewhere; otherwise
none. -/
theorem unp32_proved (high : Bool) (n : Width) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (unpOp high n dst a b)) ∧ Placeable (.avx .W32 w (unpOp high n dst a b)) := by
  refine avx32_of_mem _ (avxMem3? dst a b) (rows_unp32 high n w dst a b) fun m hm hs => ?_
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> cases hm
  by_cases hV : w ≠ .W512 ∧ d.base.num < 16 ∧ x.base.num < 16
  · exact ⟨unp_mem_matchesVA (.inl rfl) high n w hV.1 d x hV.2 m,
      placeable32_of_one_row _ m hs _ (rows_unp32 high n w _ _ _) (unp_rows_mV high n w hV.1 d x hV.2 m)⟩
  · exact ⟨unp_mem_matchesEA (.inl rfl) high n w d x m hV,
      placeable32_of_one_row _ m hs _ (rows_unp32 high n w _ _ _) (unp_rows_mE high n w d x hV m)⟩

theorem vpunpckl_proved (n : Width) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w)
    (h : vpadddProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (.vpunpckl n dst a b)) ∧ Placeable (.avx .W64 w (.vpunpckl n dst a b)) :=
  unp_proved false n w dst a b h

theorem vpunpckh_proved (n : Width) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w)
    (h : vpadddProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (.vpunpckh n dst a b)) ∧ Placeable (.avx .W64 w (.vpunpckh n dst a b)) :=
  unp_proved true n w dst a b h

theorem vpunpckl32_proved (n : Width) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (.vpunpckl n dst a b)) ∧ Placeable (.avx .W32 w (.vpunpckl n dst a b)) :=
  unp32_proved false n w dst a b

theorem vpunpckh32_proved (n : Width) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (.vpunpckh n dst a b)) ∧ Placeable (.avx .W32 w (.vpunpckh n dst a b)) :=
  unp32_proved true n w dst a b

end KrakenSDM.Spec


