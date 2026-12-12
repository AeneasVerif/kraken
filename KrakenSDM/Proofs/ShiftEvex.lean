module

public import KrakenSDM.Proofs.ShiftSpec
public import KrakenSDM.Proofs.Vpermi2
public import KrakenSDM.Proofs.Vpshufb
public import KrakenSDM.Coverage
public import KrakenSDM.Proofs.MaskedMemN
import all Kraken.Mem

/-!
# AVX-512 `vpsll` and `vpsrl` (EVEX)

Kraken's `vpsll n dst, src, count` and `vpsrl n` at word, doubleword and quadword lanes against the
spec's EVEX forms, in the shapes VEX does not reach (`vshiftVexShape = false`: zmm, a register from
16 to 31, or a memory source), at both address sizes (`evexShiftRows`):

- by an immediate byte, with the destination in `EVEX.vvvv` and the source a register (`/6` for
  `vpsll`, `/2` for `vpsrl`) or any memory operand in scope (compressed displacement);
- by the low quadword of an xmm register or of a 16-byte memory operand (`disp8*16`), with the
  destination in `ModRM.reg` and the source in `EVEX.vvvv`.

The word forms are `WIG`; the doubleword forms `W0` and the quadword forms `W1`. All run with `k0`,
for which the spec's masked loops are Kraken's lane-wise shift (`instrPSm_aw`). Both sides clear the
destination above the vector length; the memory forms fault only on an unmapped operand.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## Forms -/

/-- The forms of `vpsll n` (`left`) or `vpsrl n` (the word forms for bytes, which have none). -/
def shEF (left : Bool) (n : Width) : PShift :=
  match pshiftForms left n with
  | some f => f
  | none => (pshiftForms left .W16).get (by cases left <;> rfl)

theorem shEF_eq (left : Bool) (n : Width) (hn : shiftLane n = true) : pshiftForms left n = some (shEF left n) := by
  cases left <;> cases n <;> first | rfl | exact absurd hn (by decide)

/-- The `ModRM.reg` digit of the immediate forms: `/6` for `vpsll`, `/2` for `vpsrl`. -/
def shEDig (left : Bool) : Nat := if left then 6 else 2

/-- The facts about an immediate shift form the encoder lemmas use. -/
structure ShEImmForm (f : FormName) (mem q : Bool) (k : Nat) : Prop where
  ok : f.encoding.evexOk = true
  digits : f.digits = [.digit k]
  modrm : f.encoding.modrm = some (some k)
  memory : f.encoding.memory = mem
  w : (f.encoding.vex.getD { L := none, W := none, z := none }).W.getD false = q
  pp : ppOf f.encoding.mandatoryPrefix = 1

theorem shEImm_ok (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) :
    ShEImmForm ((shEF left n).evexImm aw) false (unpW n) (shEDig left) := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw <;>
    exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩

theorem shEImmMem_ok (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) :
    ShEImmForm ((shEF left n).evexImmMem aw) true (unpW n) (shEDig left) ∧
      ((shEF left n).evexImmMem aw).encoding.disp8n = aw.bytes := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw <;>
    exact ⟨⟨by decide, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem shEReg_ok (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) :
    PermForm ((shEF left n).evexReg aw) false (unpW n) ∧ ppOf ((shEF left n).evexReg aw).encoding.mandatoryPrefix = 1 := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw <;>
    exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem shEMem_ok (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) :
    PermForm ((shEF left n).evexMem aw) true (unpW n) ∧ ((shEF left n).evexMem aw).encoding.disp8n = 16 ∧
      ppOf ((shEF left n).evexMem aw).encoding.mandatoryPrefix = 1 := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw <;>
    exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem vshE_feature (left : Bool) (n : Width) {ad : Width} {aw : AvxWidth} (d : AvxDst aw) (s : AvxRegOrMem aw)
    (c : AvxShiftCount) :
    ∀ F : Features, (Instr.avx ad aw (vshOp left n d s c)).features ≤ F → ∀ σ, Inv σ F → VexOn σ := by
  cases left
  · exact vex_feature (.vpsrl n d s c) rfl
  · exact vex_feature (.vpsll n d s c) rfl

/-- The rows of the shapes VEX does not reach. -/
theorem vshE_rows (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (dst : AvxDst aw)
    (src : AvxRegOrMem aw) (c : AvxShiftCount) (val : Val) (hE : vshiftVexShape aw dst src c = false) :
    rows (.avx .W64 aw (vshOp left n dst src c)) val = evexShiftRows (shEF left n) val aw dst src c := by
  rw [rows_vsh left n (shEF_eq left n hn), vshiftRows, hE]; rfl

theorem shECount8 (y : BitVec 8) : shCount 8 y = y.toNat := rfl

theorem shE_instrPSm8 (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (σ : St)
    (old : Bits) (x : BitVec aw.bits) (y : BitVec 8) (c : Instruction_Context) (md : Bits) :
    (instrPSm left (n.bits : Int) (aw.bits : Int) 8 old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨8, y⟩ c md).run σ =
      .ok (⟨aw.bits, x.lanesMap n.bits (shLane left n.bits y.toNat)⟩, σ) :=
  instrPSm_aw left n hn aw σ 8 old x y c md

/-- The opcode check of the forms by an immediate between registers: no broadcast, and `W1` for
the quadword forms (the doubleword forms check `W0` only in `cond_VEX_W_1`). -/
def shEImmChk : Width → Instruction_Context → Bool
  | .W64 => fun c => Logic.not (Logic.and (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0))) (IsaEq.eq c.rex_w (Isa.bv 1 0x1)))
  | _ => fun c => Logic.not (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0)))

theorem shEImmChk_false (n : Width) (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) (hb : c.evex_b = Isa.bv 1 0)
    (hw : c.rex_w = Isa.bv 1 (unpW n).toNat) : shEImmChk n c = false := by
  cases n <;> simp only [shEImmChk, unpW] at hw ⊢ <;> rw [hpp, hb] <;> (try rw [hw]) <;> decide

theorem shECount128 (y : BitVec 128) : shCount 128 y = (y.take 64).toNat := by
  simp only [shCount, show (128 : Nat) > 64 by decide, ite_true]
  congr 1

/-! ## By an immediate, between registers -/

/-- The word forms by an immediate between registers (`WIG`). -/
def shEImmB (left : Bool) (n : Width) (aw : AvxWidth) (dst src : Bits) (d : Decode) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let src1 := (← rdW aw src)
  let shift_distance := (Isa.Sign_Extend (← Mem_Fetch d.ip (8 : Int)) (8 : Int))
  if shEImmChk n d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write (d.ip + (1 : Int))
  let result := (← instrPSm left (n.bits : Int) (aw.bits : Int) 8 old k src1 shift_distance d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The doubleword (`W0`) and quadword (`W1`) forms by an immediate between registers. -/
def shEImmD (left : Bool) (n : Width) (aw : AvxWidth) (dst src : Bits) (d : Decode) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let src1 := (← rdW aw src)
  let shift_distance := (Isa.Sign_Extend (← Mem_Fetch d.ip (8 : Int)) (8 : Int))
  if shEImmChk n d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← condW (unpW n) d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write (d.ip + (1 : Int))
  let result := (← instrPSm left (n.bits : Int) (aw.bits : Int) 8 old k src1 shift_distance d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The forms by an immediate between registers. -/
def shEImm (left : Bool) : Width → AvxWidth → Bits → Bits → Decode → M Unit
  | .W8 => shEImmB left .W8
  | .W16 => shEImmB left .W16
  | .W32 => shEImmD left .W32
  | .W64 => shEImmD left .W64

theorem shEImm_form (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (dc : Decode) :
    FormName.run ((shEF left n).evexImm aw) dc =
      shEImm left n aw (dc.context.evex_v4 ++ dc.context.vvvv) (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw
  · exact (congrFun FormName.run_VPSRLW_XMMu16_MASKmskw_XMMu16_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLW_YMMu16_MASKmskw_YMMu16_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLW_ZMMu16_MASKmskw_ZMMu16_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_XMMu32_MASKmskw_XMMu32_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_YMMu32_MASKmskw_YMMu32_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_ZMMu32_MASKmskw_ZMMu32_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_XMMu64_MASKmskw_XMMu64_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_YMMu64_MASKmskw_YMMu64_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_XMMu16_MASKmskw_XMMu16_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_YMMu16_MASKmskw_YMMu16_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_ZMMu16_MASKmskw_ZMMu16_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_XMMu32_MASKmskw_XMMu32_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_YMMu32_MASKmskw_YMMu32_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_ZMMu32_MASKmskw_ZMMu32_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_XMMu64_MASKmskw_XMMu64_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_YMMu64_MASKmskw_YMMu64_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512_MASK dc).trans rfl

theorem shEImmB_run (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s : RegMm) (σ : St)
    (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (hs : Isa.Unsigned src = (s.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (hw : dc.context.rex_w = Isa.bv 1 (unpW n).toNat)
    (he : dc.context.evex_prefix_present = true) (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (shEImmB left n aw dst src dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth aw.bits).lanesMap n.bits (shLane left n.bits x.toNat)).setWidth 512)
        σ (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [step, shEImmB, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ s src hs, Outcome.bind, haaa,
    Read_Mask_zero, hfetch, vpsrld_imm_bits, shEImmChk_false n _ hpp hb hw]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [shE_instrPSm8 left n hn]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem shEImmD_run (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s : RegMm) (σ : St)
    (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (hs : Isa.Unsigned src = (s.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (hw : dc.context.rex_w = Isa.bv 1 (unpW n).toNat)
    (he : dc.context.evex_prefix_present = true) (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (shEImmD left n aw dst src dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth aw.bits).lanesMap n.bits (shLane left n.bits x.toNat)).setWidth 512)
        σ (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [step, shEImmD, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ s src hs, Outcome.bind, haaa,
    Read_Mask_zero, hfetch, vpsrld_imm_bits, shEImmChk_false n _ hpp hb hw]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run _ _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [shE_instrPSm8 left n hn]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem shEImm_run (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s : RegMm) (σ : St)
    (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (hs : Isa.Unsigned src = (s.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (hw : dc.context.rex_w = Isa.bv 1 (unpW n).toNat)
    (he : dc.context.evex_prefix_present = true) (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (shEImm left n aw dst src dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth aw.bits).lanesMap n.bits (shLane left n.bits x.toNat)).setWidth 512)
        σ (ip + 1#64)) := by
  cases n
  · exact absurd hn (by decide)
  · exact shEImmB_run left .W16 hn aw d s σ h hv dc dst src hd hs hpp hb haaa hl hw he ip hip x hfetch
  · exact shEImmD_run left .W32 hn aw d s σ h hv dc dst src hd hs hpp hb haaa hl hw he ip hip x hfetch
  · exact shEImmD_run left .W64 hn aw d s σ h hv dc dst src hd hs hpp hb haaa hl hw he ip hip x hfetch

/-- What `encode` gives for `vpsll`/`vpsrl` by an immediate on registers: the destination in
`EVEX.vvvv`, the digit in `ModRM.reg`, the immediate byte last. -/
theorem encode_vshE_imm (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s : AvxReg aw)
    (c : ConstExpr) (hE : vshiftVexShape aw (.avx d) (.avx s) (.imm8 c) = false) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.imm8 c))) choice val = some e) :
    ∃ v, val c = v ∧ e.form = (shEF left n).evexImm aw ∧ EvexLayout e ∧ e.evexF.vvvv = d.base.num ∧
      e.fields.rexW = unpW n ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, shEDig left, s.base.num % 8) ∧
      e.fields.rexB = s.base.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [vshE_rows left n hn _ _ _ _ _ hE] at hr
  simp only [evexShiftRows] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.mem_singleton] at hr
  subst hr
  have hf := shEImm_ok left n hn aw
  have hd := RegMm.num_lt32 d.base
  have hs := RegMm.num_lt32 s.base
  change (evexRow ((shEF left n).evexImm aw) d.base.num _).encode val wide = some e at hm
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok hd (by simp [Place.okE, hs]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.cons_append, List.nil_append, List.foldlM, Place.apply,
    Option.getD_none, Fields.finish, Fields.rex?, hf.w] at hm
  simp at hm
  subst hm
  refine ⟨v, hv, rfl, hl, rfl, rfl, rfl, rfl, rfl, by simp, ?_, by simp, hf.pp⟩
  simp [Fields.evexBytes, leBytes]

/-- Kraken's `vpsll`/`vpsrl` by an immediate on registers. -/
theorem interp_vshE_imm [Labels] (left : Bool) (n : Width) {aw : AvxWidth} (d s : AvxReg aw) (c : ConstExpr)
    (st : MachineData) (p : Std.Rco Int64) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.imm8 c))) st p).All post ↔
      post ⟨st.setAvxReg d ((st.zmms.get s).lanesMap n.bits (shLane left n.bits (v.toBitVec.take 8).toNat)),
        p.upper⟩ := by
  subst hv; cases left <;> (simp only [lanesMap_shLane_true, lanesMap_shLane_false]; exact Iff.rfl)

/-- Kraken's `vpsll`/`vpsrl` by an immediate on registers matches Intel's spec in the shapes it
encodes with EVEX, for any constant that fits a byte. -/
theorem vshE_imm_matches (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s : AvxReg aw)
    (c : ConstExpr) (hE : vshiftVexShape aw (.avx d) (.avx s) (.imm8 c) = false) :
    MatchesSDM (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.imm8 c))) := by
  refine matches_of_stepEvex _ _ (vshE_feature left n _ _ _)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_vshE_imm left n hn aw d s c hE choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hf, -, hvv, hW, hX, hrm, hB, hdrop, h15, hle, hpp⟩ := encode_vshE_imm left n hn aw d s c hE choice _ e he
  have hd := RegMm.num_lt32 d.base
  have hs := RegMm.num_lt32 s.base
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := shEImm_run left n hn aw d.base s.base σ hinv hv dc
    (dc.context.evex_v4 ++ dc.context.vvvv) (Calculate_RM dc.mod dc.rm dc.context)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ hd)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hs (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]) (by subst hdc; rfl) _ (by subst hdc; rfl) _ hfe
  rw [imm8_take, ← hup, hrel.zmm, zmms_get] at hstep
  generalize hw : (s₀.zmms.get s).lanesMap n.bits (shLane left n.bits (v.toBitVec.take 8).toNat) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, shEImm_form left n hn, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_vshE_imm (hv := hval), hw] <;> exact Iff.rfl

theorem vshE_imm_placeable (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s : AvxReg aw)
    (c : ConstExpr) (hE : vshiftVexShape aw (.avx d) (.avx s) (.imm8 c) = false) :
    Placeable (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.imm8 c))) :=
  evexImm_placeable _ c ((shEF left n).evexImm aw) d.base.num [.rmReg s.base.num false false] fun val =>
    (vshE_rows left n hn _ _ _ _ val hE).trans rfl

/-! ## By an xmm register -/

/-- The opcode check of the forms by an xmm register or a 16-byte memory operand: no broadcast,
and for the doubleword (`W0`) and quadword (`W1`) forms `EVEX.pp = 01` and `EVEX.W`. -/
def shERegChk : Width → Instruction_Context → Bool
  | .W32 => fun c => Logic.not (Logic.and (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0))) (IsaEq.eq c.rex_w (Isa.bv 1 0x0)))
  | .W64 => fun c => Logic.not (Logic.and (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0))) (IsaEq.eq c.rex_w (Isa.bv 1 0x1)))
  | _ => fun c => Logic.not (IsaEq.eq c.evex_b (Isa.bv 1 0x0))

theorem shERegChk_false (n : Width) (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) (hb : c.evex_b = Isa.bv 1 0)
    (hw : c.rex_w = Isa.bv 1 (unpW n).toNat) : shERegChk n c = false := by
  cases n <;> simp only [shERegChk, unpW] at hw ⊢ <;> rw [hb] <;> (try rw [hpp]) <;> (try rw [hw]) <;> decide

theorem shE_instrPSm128 (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (σ : St)
    (old : Bits) (x : BitVec aw.bits) (y : BitVec 128) (c : Instruction_Context) (md : Bits) :
    (instrPSm left (n.bits : Int) (aw.bits : Int) 128 old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨128, y⟩ c md).run σ =
      .ok (⟨aw.bits, x.lanesMap n.bits (shLane left n.bits (y.take 64).toNat)⟩, σ) := by
  rw [← shECount128]; exact instrPSm_aw left n hn aw σ 128 old x y c md

/-- The word forms by an xmm register (`WIG`). -/
def shERegB (left : Bool) (n : Width) (aw : AvxWidth) (dst src cnt : Bits) (d : Decode) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let src1 := (← rdW aw src)
  let shift_distance := (← Read_XMM cnt (128 : Int))
  if shERegChk n d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← instrPSm left (n.bits : Int) (aw.bits : Int) 128 old k src1 shift_distance d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The doubleword (`W0`) and quadword (`W1`) forms by an xmm register. -/
def shERegD (left : Bool) (n : Width) (aw : AvxWidth) (dst src cnt : Bits) (d : Decode) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let src1 := (← rdW aw src)
  let shift_distance := (← Read_XMM cnt (128 : Int))
  if shERegChk n d.context then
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
  let result := (← instrPSm left (n.bits : Int) (aw.bits : Int) 128 old k src1 shift_distance d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The forms by an xmm register. -/
def shEReg (left : Bool) : Width → AvxWidth → Bits → Bits → Bits → Decode → M Unit
  | .W8 => shERegB left .W8
  | .W16 => shERegB left .W16
  | .W32 => shERegD left .W32
  | .W64 => shERegD left .W64

theorem shEReg_form (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (dc : Decode) :
    FormName.run ((shEF left n).evexReg aw) dc =
      shEReg left n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw
  · exact (congrFun FormName.run_VPSRLW_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLW_YMMu16_MASKmskw_YMMu16_XMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLW_ZMMu16_MASKmskw_ZMMu16_XMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_YMMu32_MASKmskw_YMMu32_XMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_ZMMu32_MASKmskw_ZMMu32_XMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_XMMu64_MASKmskw_XMMu64_XMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_YMMu64_MASKmskw_YMMu64_XMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_ZMMu64_MASKmskw_ZMMu64_XMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_YMMu16_MASKmskw_YMMu16_XMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_ZMMu16_MASKmskw_ZMMu16_XMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_YMMu32_MASKmskw_YMMu32_XMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_ZMMu32_MASKmskw_ZMMu32_XMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_XMMu64_MASKmskw_XMMu64_XMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_YMMu64_MASKmskw_YMMu64_XMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_ZMMu64_MASKmskw_ZMMu64_XMMu64_AVX512_MASK dc).trans rfl

theorem shEReg_run (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s x : RegMm) (σ : St)
    (h : Inv σ) (hv : VexOn σ) (dc : Decode) (dst src cnt : Bits) (hd : Isa.Unsigned dst = (d.num : Int))
    (hs : Isa.Unsigned src = (s.num : Int)) (hx : Isa.Unsigned cnt = (x.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (unpW n).toNat)
    (he : dc.context.evex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (shEReg left n aw dst src cnt dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth aw.bits).lanesMap n.bits
        (shLane left n.bits (((σ.zmm x.fin).setWidth 128).take 64).toNat)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  cases n
  · exact absurd hn (by decide)
  all_goals
    simp only [step, shEReg, shERegB, shERegD, hip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ s src hs, Read_XMM_idx _ hτ x cnt hx, Outcome.bind, haaa,
      Read_Mask_zero, shERegChk_false _ _ hpp hb hw]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run _ _ _ hw,
      Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
    rw [shE_instrPSm128 _ _ hn]
    simp only [Outcome.bind]
    rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
      wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
    simp only [Outcome.bind, run_Branch_Taken]
    rfl

theorem vshE_rows_reg (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s : AvxReg aw)
    (x : AvxReg .W128) (hE : vshiftVexShape aw (.avx d) (.avx s) (.regOrMem (.avx x)) = false) (val : Val) :
    rows (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.avx x)))) val =
      [evexRow ((shEF left n).evexReg aw) s.base.num [.reg d.base.num false false, .rmReg x.base.num false false]] :=
  vshE_rows left n hn _ _ _ _ val hE

/-- What `encode` gives for `vpsll`/`vpsrl` by an xmm register: the source in `EVEX.vvvv`. -/
theorem encode_vshE_reg (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s : AvxReg aw)
    (x : AvxReg .W128) (hE : vshiftVexShape aw (.avx d) (.avx s) (.regOrMem (.avx x)) = false) (choice : Nat)
    (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.avx x)))) choice val = some e) :
    e.form = (shEF left n).evexReg aw ∧ EvexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.evexF.vvvv = s.base.num ∧
      e.fields.rexW = unpW n ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, d.base.num % 8, x.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = x.base.num / 8 ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [vshE_rows_reg left n hn aw d s x hE, List.mem_singleton] at hr
  subst hr
  obtain ⟨hf, hpp⟩ := shEReg_ok left n hn aw
  have hd := RegMm.num_lt32 d.base
  have hs := RegMm.num_lt32 s.base
  have hx := RegMm.num_lt32 x.base
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok hs (by simp [Place.okE, hd, hx]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, hpp⟩

/-- Kraken's `vpsll`/`vpsrl` by an xmm register. -/
theorem interp_vshE_reg [Labels] (left : Bool) (n : Width) {aw : AvxWidth} (d s : AvxReg aw) (x : AvxReg .W128)
    (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.avx x)))) st p).All post ↔
      post ⟨st.setAvxReg d ((st.zmms.get s).lanesMap n.bits (shLane left n.bits ((st.zmms.get x).take 64).toNat)),
        p.upper⟩ := by
  cases left <;> (simp only [lanesMap_shLane_true, lanesMap_shLane_false]; exact Iff.rfl)

theorem shE_zmms_get128 (x : AvxReg .W128) (z : RegZmms) : (z.get512 x.base).setWidth 128 = z.get x := zmms_get .W128 x z

/-- Kraken's `vpsll`/`vpsrl` by an xmm register matches Intel's spec in the shapes it encodes with
EVEX: both shift each lane by the count's low quadword, to zero from the lane width up. -/
theorem vshE_reg_matches (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s : AvxReg aw)
    (x : AvxReg .W128) (hE : vshiftVexShape aw (.avx d) (.avx s) (.regOrMem (.avx x)) = false) :
    MatchesSDM (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.avx x)))) := by
  refine matches_of_stepEvex _ _ (vshE_feature left n _ _ _)
    (fun p choice e he => (encode_vshE_reg left n hn aw d s x hE choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hW, hX, hrm, hR, hB, hpp⟩ := encode_vshE_reg left n hn aw d s x hE choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hs := RegMm.num_lt32 s.base
  have hx := RegMm.num_lt32 x.base
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := shEReg_run left n hn aw d.base s.base x.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ hs)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hx (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]) (by subst hdc; rfl) p.upper.toBitVec
    (by subst hdc; rw [← hu]; rfl)
  rw [hrel.zmm, hrel.zmm, zmms_get, shE_zmms_get128] at hstep
  generalize hw : (s₀.zmms.get s).lanesMap n.bits (shLane left n.bits ((s₀.zmms.get x).take 64).toNat) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, shEReg_form left n hn, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_vshE_reg, hw]; exact Iff.rfl

/-! ## By a 16-byte memory operand -/

/-- The word forms by a 16-byte memory operand (`WIG`). -/
def shEMemB (left : Bool) (n : Width) (aw : AvxWidth) (dst src : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm ((16 : Nat) : Int) d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let src1 := (← rdW aw src)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if shERegChk n d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let shift_distance := (← Logical_Mem_Read segment effective_address (AvxWidth.W128.bits : Int))
  Next_IP_write next_ip0
  let result := (← instrPSm left (n.bits : Int) (aw.bits : Int) 128 old k src1 shift_distance d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The doubleword (`W0`) and quadword (`W1`) forms by a 16-byte memory operand. -/
def shEMemD (left : Bool) (n : Width) (aw : AvxWidth) (dst src : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm ((16 : Nat) : Int) d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let src1 := (← rdW aw src)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if shERegChk n d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← condW (unpW n) d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let shift_distance := (← Logical_Mem_Read segment effective_address (AvxWidth.W128.bits : Int))
  Next_IP_write next_ip0
  let result := (← instrPSm left (n.bits : Int) (aw.bits : Int) 128 old k src1 shift_distance d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The forms by a 16-byte memory operand. -/
def shEMem (left : Bool) : Width → AvxWidth → Bits → Bits → Decode → M Unit
  | .W8 => shEMemB left .W8
  | .W16 => shEMemB left .W16
  | .W32 => shEMemD left .W32
  | .W64 => shEMemD left .W64

theorem shEMem_form (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (dc : Decode) :
    FormName.run ((shEF left n).evexMem aw) dc =
      shEMem left n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        dc := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw
  · exact (congrFun FormName.run_VPSRLW_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLW_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLW_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_XMMu64_MASKmskw_XMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_XMMu64_MASKmskw_XMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK dc).trans rfl

/-- What `vpsll`/`vpsrl` by a memory operand does after the read of the count `v`. -/
def shEMemTail (left : Bool) (n : Width) (aw : AvxWidth) (dst old a : Bits) (dc : Decode) (nip : BitVec 64)
    (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← instrPSm left (n.bits : Int) (aw.bits : Int) 128 old (Isa.All_Ones 64) a v dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `vpsll`/`vpsrl` by a memory operand, up to the read of the count. -/
theorem shEMem_step (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s : RegMm) (σ : St)
    (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (hs : Isa.Unsigned src = (s.num : Int))
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits) (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (unpW n).toNat) (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) ((16 : Nat) : Int) ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (shEMem left n aw dst src dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (AvxWidth.W128.bits : Int)).run (resetStep σ)).bind
          fun r => (shEMemTail left n aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm s.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  cases n
  · exact absurd hn (by decide)
  all_goals
    simp only [step, shEMem, shEMemB, shEMemD, has, hmod, hrm, hip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ s src hs, haaa, Read_Mask_zero,
      shERegChk_false _ _ hpp hb hw]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run _ _ _ hw,
      Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, shEMemTail]
    rw [hmod]
    rfl

theorem shEMemTail_run (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d : RegMm) (σ : St)
    (h : Inv σ) (hv : VexOn σ)
    (dst : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (old : Bits)
    (x : BitVec aw.bits) (v : BitVec 128) :
    (shEMemTail left n aw dst old ⟨aw.bits, x⟩ dc nip ⟨128, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((x.lanesMap n.bits (shLane left n.bits (v.take 64).toNat)).setWidth 512) σ nip) := by
  simp only [shEMemTail, run_bind, Outcome.bind, run_Next_IP_write, shE_instrPSm128 left n hn]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The rows of `vpsll`/`vpsrl` by a memory operand at address size `ad`: the EVEX row, with a `67`
at 32 bits. -/
theorem vshE_rows_memA {ad : Width} (had : AddrW ad) (left : Bool) (n : Width) (hn : shiftLane n = true)
    (aw : AvxWidth) (d s : AvxReg aw) (m : AddrExpr)
    (hE : vshiftVexShape aw (.avx d) (.avx s) (.regOrMem (.mem m)) = false) (val : Val) :
    ∀ q ∈ rows (.avx ad aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.mem m)))) val,
      q = (evexRow ((shEF left n).evexMem aw) s.base.num
        [.reg d.base.num false false, .evexMem ((shEF left n).evexMem aw) m]).withAsz (ad == .W32) := by
  have h64 := vshE_rows left n hn aw (.avx d) (.avx s) (.regOrMem (.mem m)) val hE
  intro q hq
  rcases had with rfl | rfl
  · rw [rows_vsh32, h64] at hq
    unfold rows32 at hq
    split at hq
    · simp only [evexShiftRows, List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [h64] at hq
    simp only [evexShiftRows, List.mem_singleton] at hq
    rw [hq]; rfl

/-- What `encode` gives for `vpsll`/`vpsrl` by a memory operand, at address size `ad`. -/
theorem encode_vshE_memA {ad : Width} (had : AddrW ad) (left : Bool) (n : Width) (hn : shiftLane n = true)
    (aw : AvxWidth) (d s : AvxReg aw) (m : AddrExpr)
    (hE : vshiftVexShape aw (.avx d) (.avx s) (.regOrMem (.mem m)) = false) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx ad aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.mem m)))) choice val = some e) :
    e.form = (shEF left n).evexMem aw ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧ e.evexF.vvvv = s.base.num ∧
    e.evexF.pp = 1 ∧ e.fields.rexW = unpW n ∧
    ∃ wide md rm b x tail, memFieldsN val wide 16 m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr' := vshE_rows_memA had left n hn aw d s m hE val r hr
  generalize (ad == .W32) = asz at hr' ⊢
  subst hr'
  obtain ⟨hf, hn16, hpp⟩ := shEMem_ok left n hn aw
  have hd := RegMm.num_lt32 d.base
  have hs := RegMm.num_lt32 s.base
  obtain ⟨hl, hasz⟩ := evexRow_layoutA _ _ _ _ _ asz e true hm hf.ok hs (by simp [Place.okE, Place.evexMem, hd]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Place.evexMem, Covers])
    (fun _ => by simp [Place.kind, Place.evexMem, hf.memory])
  simp only [Row.encode, Row.withAsz, evexRow, hf.digits, List.nil_append, Place.evexMem, hn16] at hm
  cases hmf : memFieldsN val wide 16 m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    obtain ⟨mod', t', hmf', -, ht⟩ := memFieldsN_some val wide _ m md rm b x tail hmf
    obtain ⟨-, -, hb, -⟩ := memFields_bounds val wide m mod' rm b x t' hmf'
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?, hf.w] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨rfl, hl, hasz, rfl, hpp, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, hb, _,
      rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes] <;> omega

/-- Kraken's `vpsll`/`vpsrl` by a memory operand: the load of the count must succeed. -/
theorem interp_vshE_mem [Labels] (left : Bool) (n : Width) (ad : Width) {aw : AvxWidth} (d s : AvxReg aw)
    (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp)
    (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.mem m)))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) AvxWidth.W128.bytes = some i ∧
        post ⟨st.setAvxReg d ((st.zmms.get s).lanesMap n.bits
          (shLane left n.bits ((BitVec.ofInt AvxWidth.W128.bits i).take 64).toNat)), p.upper⟩ := by
  cases left <;>
  · simp only [lanesMap_shLane_true, lanesMap_shLane_false]
    simp only [vshOp, ite_true, Bool.false_eq_true, ite_false, Kraken.run, Instr.interp, AvxOperation.interp,
      AvxShiftCount.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx, Bool.false_and,
      Bool.false_eq_true, ite_false]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) AvxWidth.W128.bytes with
    | none => simp [Kraken.Effects.All]
    | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

/-- Kraken's `vpsll`/`vpsrl` by a memory operand matches Intel's spec in the shapes it encodes with
EVEX, for every memory operand in scope: both fault when the count is not mapped, with no alignment
check; otherwise both shift each lane by its low quadword. -/
theorem vshE_mem_matchesA {ad : Width} (had : AddrW ad) (left : Bool) (n : Width) (hn : shiftLane n = true)
    (aw : AvxWidth) (d s : AvxReg aw) (m : AddrExpr)
    (hE : vshiftVexShape aw (.avx d) (.avx s) (.regOrMem (.mem m)) = false) :
    MatchesSDM (.avx ad aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.mem m)))) := by
  refine matches_of_faultEvexA _ _ (vshE_feature left n _ _ _)
    (fun p choice e he => (encode_vshE_memA had left n hn aw d s m hE choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_vshE_memA had left n hn aw d s m hE choice _ e he
  have hs32 := RegMm.num_lt32 s.base
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) ad had pre []
    hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  generalize hdc : e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc at hEA
  have hdst : Isa.Unsigned ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) = (d.base.num : Int) := by
    subst hdc; simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]
  obtain ⟨seg, hseg, hstep⟩ := shEMem_step left n hn aw d.base s.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) hdst
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ hs32) md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hW]) (by subst hdc; rfl) _ _ _ (by subst hdc; rfl) hEA
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, shEMem_form left n hn, hdc, hstep] at hrun
  have hK := interp_vshE_mem left n ad d s m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A AvxWidth.W128.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_faultW .W128 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _
        (by simp [hl])
  | some i =>
    generalize hw : (s₀.zmms.get s).lanesMap n.bits
      (shLane left n.bits ((BitVec.ofInt AvxWidth.W128.bits i).take 64).toNat) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw]
    · rw [hrun]
      have hm' := Logical_Mem_Read_detW .W128 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg
        A i hl
      have ht := shEMemTail_run left n hn aw d.base σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
        hdst dc p.upper.toBitVec ⟨aw.bits, s₀.zmms.get d⟩ (s₀.zmms.get s) (BitVec.ofInt AvxWidth.W128.bits i)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-! ## By an immediate, from memory -/

/-- The opcode check of the forms by an immediate from memory: the word forms (`WIG`) check
`EVEX.pp` and no broadcast, the doubleword forms `EVEX.pp` (and `W0` in `cond_VEX_W_1`), the
quadword forms `EVEX.pp` and `W1`. -/
def shEImmMemChk : Width → Instruction_Context → Bool
  | .W32 => fun c => Logic.not (IsaEq.eq c.vex_pp (Isa.bv 2 0x1))
  | .W64 => fun c => Logic.not (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.rex_w (Isa.bv 1 0x1)))
  | _ => fun c => Logic.not (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0)))

theorem shEImmMemChk_false (n : Width) (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1)
    (hb : c.evex_b = Isa.bv 1 0) (hw : c.rex_w = Isa.bv 1 (unpW n).toNat) : shEImmMemChk n c = false := by
  cases n <;> simp only [shEImmMemChk, unpW] at hw ⊢ <;> rw [hpp] <;> (try rw [hb]) <;> (try rw [hw]) <;> decide

/-- The word forms by an immediate from memory (`WIG`, no broadcast). -/
def shEImmMemB (left : Bool) (n : Width) (aw : AvxWidth) (dst : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (aw.bytes : Int) d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let shift_distance := (Isa.Sign_Extend (← Mem_Fetch next_ip0 (8 : Int)) (8 : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if shEImmMemChk n d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let src1 := (← Masked_Vector_Mem_Read (aw.bits : Int) (n.bits : Int) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) k segment effective_address (fault_suppression := true))
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← instrPSm left (n.bits : Int) (aw.bits : Int) 8 old k src1 shift_distance d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The doubleword (`W0`) and quadword (`W1`) forms by an immediate from memory (broadcast with
`EVEX.b`). -/
def shEImmMemD (left : Bool) (n : Width) (aw : AvxWidth) (dst : Bits) (d : Decode) : M Unit := do
  let disp8n := (← if (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) then (do pure (← Isa.div (n.bits : Int) (8 : Int))) else (do pure (aw.bytes : Int)))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm disp8n d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let shift_distance := (Isa.Sign_Extend (← Mem_Fetch next_ip0 (8 : Int)) (8 : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if shEImmMemChk n d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← condW (unpW n) d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let src1 := (← Masked_Vector_Mem_Read (aw.bits : Int) (n.bits : Int) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) k segment effective_address (fault_suppression := true))
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← instrPSm left (n.bits : Int) (aw.bits : Int) 8 old k src1 shift_distance d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The forms by an immediate from memory. -/
def shEImmMem (left : Bool) : Width → AvxWidth → Bits → Decode → M Unit
  | .W8 => shEImmMemB left .W8
  | .W16 => shEImmMemB left .W16
  | .W32 => shEImmMemD left .W32
  | .W64 => shEImmMemD left .W64

theorem shEImmMem_form (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (dc : Decode) :
    FormName.run ((shEF left n).evexImmMem aw) dc = shEImmMem left n aw (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw
  · exact (congrFun FormName.run_VPSRLW_XMMu16_MASKmskw_MEMu16_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLW_YMMu16_MASKmskw_MEMu16_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLW_ZMMu16_MASKmskw_MEMu16_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_XMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_YMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_ZMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_XMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_YMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_ZMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_XMMu16_MASKmskw_MEMu16_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_YMMu16_MASKmskw_MEMu16_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_ZMMu16_MASKmskw_MEMu16_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_XMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_YMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_ZMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_XMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_YMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_ZMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK dc).trans rfl

/-- What `vpsll`/`vpsrl` by an immediate from memory does after the read of `v`. -/
def shEImmMemTail (left : Bool) (n : Width) (aw : AvxWidth) (dst old imm : Bits) (dc : Decode) (nip : BitVec 64)
    (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← instrPSm left (n.bits : Int) (aw.bits : Int) 8 old (Isa.All_Ones 64) v imm dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `vpsll`/`vpsrl` by an immediate from memory, up to the memory read. -/
theorem shEImmMem_step (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d : RegMm) (σ : St)
    (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width} (has : dc.address_size = a.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (unpW n).toNat) (he : dc.context.evex_prefix_present = true)
    (ip addr nip upper : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) a dc.context md rm ip nip upper addr u) (hup : nip + 1#64 = upper)
    (x : BitVec 8) (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (shEImmMem left n aw dst dc)).run σ =
        ((Masked_Vector_Mem_Read (aw.bits : Int) (n.bits : Int) false (Isa.All_Ones 64) seg ⟨64, addr⟩ true).run
          (resetStep σ)).bind
          fun r => (shEImmMemTail left n aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩ ⟨8, x⟩ dc upper r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hb1 : IsaEq.eq dc.context.evex_b (Isa.bv 1 1) = false := by rw [hb]; decide
  have hip1 : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  cases n
  · exact absurd hn (by decide)
  all_goals
    simp only [step, shEImmMem, shEImmMemB, shEImmMemD, has, hmod, hrm, hip, hb1]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Bool.false_eq_true, ite_false, run_pure]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hip1, hH, rdW_run aw _ hτ d dst hd, haaa, Read_Mask_zero, hfetch, vpsrld_imm_bits,
      shEImmMemChk_false _ _ hpp hb hw]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run _ _ _ hw,
      Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, shEImmMemTail]
    rw [hmod]
    rfl

theorem shEImmMemTail_run (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d : RegMm) (σ : St)
    (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (x v : BitVec aw.bits) (imm : BitVec 8) :
    (shEImmMemTail left n aw dst ⟨aw.bits, x⟩ ⟨8, imm⟩ dc nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((v.lanesMap n.bits (shLane left n.bits imm.toNat)).setWidth 512) σ nip) := by
  simp only [shEImmMemTail, run_bind, Outcome.bind, run_Next_IP_write, shE_instrPSm8 left n hn]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem vshE_immMem_shape (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr) :
    vshiftVexShape aw (.avx d) (.mem m) (.imm8 c) = false := by
  cases aw <;> cases d <;> rfl

/-- The rows of `vpsll`/`vpsrl` by an immediate from memory at address size `a`: its EVEX row, with a
`67` at 32. -/
theorem vshE_rows_immMemA {a : Width} (haw : AddrW a) (left : Bool) (n : Width) (hn : shiftLane n = true)
    (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (val : Val) (q : Row) (hq : q ∈ rows (.avx a aw (vshOp left n (.avx d) (.mem m) (.imm8 c))) val) :
    ∃ i, imm8Place val c = some i ∧
      q = (evexRow ((shEF left n).evexImmMem aw) d.base.num [.evexMem ((shEF left n).evexImmMem aw) m, i]).withAsz
        (a == .W32) := by
  have h64 := vshE_rows left n hn aw _ _ _ val (vshE_immMem_shape aw d m c)
  rcases haw with rfl | rfl
  · rw [rows_vsh32, h64] at hq
    unfold rows32 at hq
    split at hq
    · simp only [evexShiftRows] at hq
      cases hi : imm8Place val c with
      | none => simp [hi] at hq
      | some i =>
        simp only [hi, List.map_cons, List.map_nil, List.mem_singleton] at hq
        exact ⟨i, rfl, hq⟩
    · cases hq
  · rw [h64] at hq
    simp only [evexShiftRows] at hq
    cases hi : imm8Place val c with
    | none => simp [hi] at hq
    | some i =>
      simp only [hi, List.mem_singleton] at hq
      exact ⟨i, rfl, hq⟩

/-- What `encode` gives for `vpsll`/`vpsrl` by an immediate from memory, at address size `a`. -/
theorem encode_vshE_immMemA {a : Width} (haw : AddrW a) (left : Bool) (n : Width) (hn : shiftLane n = true)
    (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx a aw (vshOp left n (.avx d) (.mem m) (.imm8 c))) choice val = some e) :
    ∃ v, val c = v ∧ e.form = (shEF left n).evexImmMem aw ∧ EvexLayoutA e ∧ e.fields.asz = (a == .W32) ∧
      e.evexF.vvvv = d.base.num ∧ e.evexF.pp = 1 ∧ e.fields.rexW = unpW n ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, shEDig left, rm) ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨i, hi, rfl⟩ := vshE_rows_immMemA haw left n hn aw d m c val r hr
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  generalize (a == .W32) = as at hm ⊢
  obtain ⟨hf, hn'⟩ := shEImmMem_ok left n hn aw
  have hd := RegMm.num_lt32 d.base
  obtain ⟨hl, ha⟩ := evexRow_layoutA _ _ _ _ _ as e true hm hf.ok hd (by simp [Place.okE, Place.evexMem]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Place.evexMem, Covers])
    (fun _ => by simp [Place.kind, Place.evexMem, hf.memory])
  simp only [Row.encode, Row.withAsz, evexRow, hf.digits, List.cons_append, List.nil_append, Place.evexMem, hn'] at hm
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
    refine ⟨v, hv, rfl, hl, ha, rfl, hf.pp, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, hb, _,
      rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes, leBytes] <;> omega

/-- Kraken's `vpsll`/`vpsrl` by an immediate from memory: the load must succeed. -/
theorem interp_vshE_immMem [Labels] (left : Bool) (n : Width) (a : Width) {aw : AvxWidth} (d : AvxReg aw)
    (m : AddrExpr) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) {v : Int64} (hv : c.interp! p = v)
    (post : MachineState → Prop) :
    (Kraken.run (.avx a aw (vshOp left n (.avx d) (.mem m) (.imm8 c))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d ((BitVec.ofInt aw.bits i).lanesMap n.bits
          (shLane left n.bits (v.toBitVec.take 8).toNat)), p.upper⟩ := by
  rw [← hv]
  cases left <;>
  · simp only [lanesMap_shLane_true, lanesMap_shLane_false]
    simp only [vshOp, ite_true, Bool.false_eq_true, ite_false, Kraken.run, Instr.interp, AvxOperation.interp,
      AvxShiftCount.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx, Bool.false_and,
      Bool.false_eq_true, ite_false]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
    | none => simp [Kraken.Effects.All]
    | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

theorem shE_elem (n : Width) (hn : shiftLane n = true) : (n.bits : Int) = 16 ∨ (n.bits : Int) = 32 ∨ (n.bits : Int) = 64 := by
  cases n <;> first | exact absurd hn (by decide) | decide

/-- Kraken's `vpsll`/`vpsrl` by an immediate from memory matches Intel's spec, for all 32 registers,
every vector length, every memory operand in scope and any constant that fits a byte: both fault
when the vector is not mapped, with no alignment check; otherwise both shift each lane. -/
theorem vshE_immMem_matchesA {a : Width} (haw : AddrW a) (left : Bool) (n : Width) (hn : shiftLane n = true)
    (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.avx a aw (vshOp left n (.avx d) (.mem m) (.imm8 c))) := by
  refine matches_of_faultEvexA _ _ (vshE_feature left n _ _ _)
    (fun p choice e he => by
      obtain ⟨-, -, -, hl, -⟩ := encode_vshE_immMemA haw left n hn aw d m c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hform, -, hasz, hvv, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hB, hX, hb1, pre, hpre, hbytes,
    h15⟩ := encode_vshE_immMemA haw left n hn aw d m c choice _ e he
  have hd32 := RegMm.num_lt32 d.base
  obtain ⟨dp, hdp, hEA'⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) a haw pre _
    hbytes h15
  rw [hpre] at hEA'
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  generalize hdc : e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc at hEA'
  have hdst : Isa.Unsigned (dc.context.evex_v4 ++ dc.context.vvvv) = (d.base.num : Int) := by
    subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ hd32
  obtain ⟨seg, hseg, hstep⟩ := shEImmMem_step left n hn aw d.base σ hinv hv dc
    (dc.context.evex_v4 ++ dc.context.vvvv) hdst md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e haw hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hW]) (by subst hdc; rfl) _ _ _ _ (by subst hdc; rfl) hEA'
    hup.symm _ hfe
  rw [imm8_take] at hstep
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, shEImmMem_form left n hn, hdc, hstep] at hrun
  have hK := interp_vshE_immMem left n a d m c s₀ p dp hdp hval
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Masked_Vector_Mem_ReadN_fault_rel aw _ (shE_elem n hn) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv)
        (Rel_resetStep _ σ hrel) seg hseg A hl _
  | some i =>
    generalize hw : (BitVec.ofInt aw.bits i).lanesMap n.bits (shLane left n.bits (v.toBitVec.take 8).toNat) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all, Bool.false_eq_true, ite_false, true_and]
      rw [hw]
    · rw [hrun]
      have hm' := Masked_Vector_Mem_ReadN_det_rel aw _ (shE_elem n hn) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv)
        (Rel_resetStep _ _ hrel) seg hseg A i hl
      have ht := shEImmMemTail_run left n hn aw d.base σ hinv hv _ hdst dc p.upper.toBitVec
        ((σ.zmm d.base.fin).setWidth aw.bits) (BitVec.ofInt aw.bits i) (v.toBitVec.take 8)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

theorem vshE_immMem_placeable (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d : AvxReg aw)
    (m : AddrExpr) (c : ConstExpr) : Placeable (.avx .W64 aw (vshOp left n (.avx d) (.mem m) (.imm8 c))) :=
  evexImm_placeable _ c ((shEF left n).evexImmMem aw) d.base.num [.evexMem ((shEF left n).evexImmMem aw) m]
    fun val => (vshE_rows left n hn _ _ _ _ val (vshE_immMem_shape aw d m c)).trans rfl

theorem vshE_immMem_placeable32 (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d : AvxReg aw)
    (m : AddrExpr) (c : ConstExpr) (hm : m.inScope32 = true) :
    Placeable (.avx .W32 aw (vshOp left n (.avx d) (.mem m) (.imm8 c))) :=
  evexImm_placeableA _ c ((shEF left n).evexImmMem aw) d.base.num [.evexMem ((shEF left n).evexImmMem aw) m] true
    fun val => by
      rw [rows_vsh32, vshE_rows left n hn _ _ _ _ val (vshE_immMem_shape aw d m c)]
      unfold rows32
      rw [show memInScope32 (vshiftMem? (.avx d) (.mem m) (.imm8 c)) = true by
        simpa [vshiftMem?, avxMem?, memInScope32] using hm]
      rfl

/-! ## Every EVEX shape -/

/-- Every `vpsll n`/`vpsrl n` (`n` a word, doubleword or quadword) that `vshiftProved` admits, in the
shapes encoded with EVEX, at a 64-bit address size. -/
theorem vshE_proved (left : Bool) (n : Width) (hn : shiftLane n = true) (w : AvxWidth) (dst : AvxDst w)
    (src : AvxRegOrMem w) (c : AvxShiftCount) (h : vshiftProved w dst src c = true)
    (hE : vshiftVexShape w dst src c = false) :
    MatchesSDM (.avx .W64 w (vshOp left n dst src c)) ∧ Placeable (.avx .W64 w (vshOp left n dst src c)) := by
  rcases dst with d | md <;> rcases src with s | ms <;> rcases c with (x | mx) | c <;>
    simp only [vshiftProved, Bool.false_eq_true] at h
  · exact ⟨vshE_reg_matches left n hn w d s x hE, placeable_of_one_row _ _ (vshE_rows_reg left n hn w d s x hE)⟩
  · exact ⟨vshE_mem_matchesA (.inr rfl) left n hn w d s mx hE,
      placeable_of_one_row _ _ fun val => (vshE_rows left n hn _ _ _ _ val hE).trans rfl⟩
  · exact ⟨vshE_imm_matches left n hn w d s c hE, vshE_imm_placeable left n hn w d s c hE⟩
  · exact ⟨vshE_immMem_matchesA (.inr rfl) left n hn w d ms c, vshE_immMem_placeable left n hn w d ms c⟩

/-- `vpsll n`/`vpsrl n` at a 32-bit address size, with a memory operand in scope there
(`vshiftMem?`), in the shapes encoded with EVEX: the rows at 64 bits with a `67`. -/
theorem vshE32_proved (left : Bool) (n : Width) (hn : shiftLane n = true) (w : AvxWidth) (dst : AvxDst w)
    (src : AvxRegOrMem w) (c : AvxShiftCount) (hm : memInScope32 (vshiftMem? dst src c) = true)
    (hE : vshiftVexShape w dst src c = false) :
    MatchesSDM (.avx .W32 w (vshOp left n dst src c)) ∧ Placeable (.avx .W32 w (vshOp left n dst src c)) := by
  rcases dst with d | md <;> rcases src with s | ms <;> rcases c with (x | mx) | c
  all_goals first
    | exact avx32_no_rows _ _ (rows_vsh32 left n w _ _ _) fun val => (vshE_rows left n hn _ _ _ _ val hE).trans rfl
    | (simp [vshiftMem?, avxMem?, memInScope32, AvxRegOrMem.mem?] at hm; done)
    | skip
  · have hs : mx.inScope32 = true := by simpa [vshiftMem?, memInScope32, AvxRegOrMem.mem?] using hm
    exact ⟨vshE_mem_matchesA (.inl rfl) left n hn w d s mx hE,
      placeable32_of_one_row _ mx hs _ (rows_vsh32 left n w _ _ _)
        fun val => (vshE_rows left n hn _ _ _ _ val hE).trans rfl⟩
  · have hs : ms.inScope32 = true := by simpa [vshiftMem?, avxMem?, memInScope32] using hm
    exact ⟨vshE_immMem_matchesA (.inl rfl) left n hn w d ms c, vshE_immMem_placeable32 left n hn w d ms c hs⟩

end KrakenSDM.Spec
