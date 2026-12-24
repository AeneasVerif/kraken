module

public import KrakenSDM.Proofs.VexBin
public import KrakenSDM.Proofs.Vpermi2
public import KrakenSDM.Proofs.MaskedMemE
import all Kraken.Mem

open Kraken.X64

/-!
# AVX-512 `vpaddb`, `vpaddw` and `vpaddq` (EVEX)

Kraken's `vpadd n dst, src1, src2` at byte, word and qword lanes against the spec's EVEX forms
(`EVEX.128/256/512.66.0F.WIG FC`/`FD /r`, `EVEX.128/256/512.66.0F.W1 D4 /r`) in the shapes VEX does
not reach (zmm, or a register from 16 to 31; `avx3Rows`): `src1` in `EVEX.vvvv`, `src2` a register or
any memory operand in scope (compressed displacement), at both address sizes. Kraken never masks: with
`k0` the spec's masked loop (`Instr_PADD_m`) is the unmasked one (`Instr_PADD_m_ones_c`), Kraken's
`lanesBinOp`, and the masked memory read of the whole vector (`Proofs/MaskedMemE.lean`) is Kraken's
single read. The byte and word forms check no `EVEX.W`; the qword forms require `W1` (`EVEX.W` is
`n = .W64`). Both clear the destination above the vector length.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- With `k0` (all lanes selected) the spec's masked `PADD` loop is the unmasked one, for any lane
width `c` and up to 64 lanes. -/
theorem Instr_PADD_m_ones_c (σ : St) (c k : Nat) (hc : 0 < c) (hk : k ≤ 64) (old x y : Bits)
    (ctx : Instruction_Context) (md : Bits) :
    (Instr_PADD_m (c : Int) ((k * c : Nat) : Int) old (Isa.All_Ones 64) x y ctx md).run σ =
      (Instr_PADD (c : Int) ((k * c : Nat) : Int) x y).run σ := by
  have hd : Isa.div ((k * c : Nat) : Int) (c : Int) = .ok (k : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1
    rw [Int.natCast_mul, Int.mul_ediv_cancel _ (by omega)]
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

/-- The lane widths of this file: byte, word and qword. -/
def PaddN (n : Width) : Prop := n = .W8 ∨ n = .W16 ∨ n = .W64

/-- The encoder's forms of `vpadd n`. -/
def paddForms : Width → Avx3Forms
  | .W8 => .vpaddb
  | .W16 => .vpaddw
  | _ => .vpaddq

theorem Instr_PADD_m_n (n : Width) (hn : PaddN n) (aw : AvxWidth) (σ : St) (old : Bits) (x y : BitVec aw.bits)
    (c : Instruction_Context) (md : Bits) :
    (Instr_PADD_m (n.bits : Int) (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ c md).run σ =
      .ok (⟨aw.bits, BitVec.lanesBinOp n.bits (· + ·) x y⟩, σ) := by
  rcases hn with rfl | rfl | rfl <;> cases aw
  · exact (Instr_PADD_m_ones_c σ 8 16 (by decide) (by decide) old _ _ c md).trans (Instr_PADD_run_c σ 8 16 (by decide) x y)
  · exact (Instr_PADD_m_ones_c σ 8 32 (by decide) (by decide) old _ _ c md).trans (Instr_PADD_run_c σ 8 32 (by decide) x y)
  · exact (Instr_PADD_m_ones_c σ 8 64 (by decide) (by decide) old _ _ c md).trans (Instr_PADD_run_c σ 8 64 (by decide) x y)
  · exact (Instr_PADD_m_ones_c σ 16 8 (by decide) (by decide) old _ _ c md).trans (Instr_PADD_run_c σ 16 8 (by decide) x y)
  · exact (Instr_PADD_m_ones_c σ 16 16 (by decide) (by decide) old _ _ c md).trans (Instr_PADD_run_c σ 16 16 (by decide) x y)
  · exact (Instr_PADD_m_ones_c σ 16 32 (by decide) (by decide) old _ _ c md).trans (Instr_PADD_run_c σ 16 32 (by decide) x y)
  · exact (Instr_PADD_m_ones_c σ 64 2 (by decide) (by decide) old _ _ c md).trans (Instr_PADD_run_c σ 64 2 (by decide) x y)
  · exact (Instr_PADD_m_ones_c σ 64 4 (by decide) (by decide) old _ _ c md).trans (Instr_PADD_run_c σ 64 4 (by decide) x y)
  · exact (Instr_PADD_m_ones_c σ 64 8 (by decide) (by decide) old _ _ c md).trans (Instr_PADD_run_c σ 64 8 (by decide) x y)

/-- The unmasked read of a whole vector of `n`-bit elements, where Kraken's load succeeds. -/
theorem mvmr_det_n (n : Width) (hn : PaddN n) (aw : AvxWidth) (st : MachineState) (σ : St) (h : Inv σ)
    (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (i : Int)
    (hload : Mem.loadInt st.data.dmem a aw.bytes = some i) :
    ((Masked_Vector_Mem_Read (aw.bits : Int) (n.bits : Int) false (Isa.All_Ones 64) seg ⟨64, a⟩ true).run σ).Det
      (⟨aw.bits, BitVec.ofInt aw.bits i⟩, σ) := by
  rcases hn with rfl | rfl | rfl <;> cases aw
  · exact Masked_Vector_Mem_Read_det_relE st σ h hr seg hseg a 1 16 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ i hload
  · exact Masked_Vector_Mem_Read_det_relE st σ h hr seg hseg a 1 32 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ i hload
  · exact Masked_Vector_Mem_Read_det_relE st σ h hr seg hseg a 1 64 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ i hload
  · exact Masked_Vector_Mem_Read_det_relE st σ h hr seg hseg a 2 8 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ i hload
  · exact Masked_Vector_Mem_Read_det_relE st σ h hr seg hseg a 2 16 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ i hload
  · exact Masked_Vector_Mem_Read_det_relE st σ h hr seg hseg a 2 32 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ i hload
  · exact Masked_Vector_Mem_Read_det_relE st σ h hr seg hseg a 8 2 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ i hload
  · exact Masked_Vector_Mem_Read_det_relE st σ h hr seg hseg a 8 4 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ i hload
  · exact Masked_Vector_Mem_Read_det_relE st σ h hr seg hseg a 8 8 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ i hload

/-- The unmasked read faults where Kraken's load of the whole vector fails. -/
theorem mvmr_fault_n (n : Width) (hn : PaddN n) (aw : AvxWidth) (st : MachineState) (σ : St) (h : Inv σ)
    (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (hload : Mem.loadInt st.data.dmem a aw.bytes = none) (P : Bits × St → Prop) :
    ¬ ((Masked_Vector_Mem_Read (aw.bits : Int) (n.bits : Int) false (Isa.All_Ones 64) seg ⟨64, a⟩ true).run σ).All P := by
  rcases hn with rfl | rfl | rfl <;> cases aw
  · exact Masked_Vector_Mem_Read_fault_relE st σ h hr seg hseg a 1 16 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ hload P
  · exact Masked_Vector_Mem_Read_fault_relE st σ h hr seg hseg a 1 32 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ hload P
  · exact Masked_Vector_Mem_Read_fault_relE st σ h hr seg hseg a 1 64 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ hload P
  · exact Masked_Vector_Mem_Read_fault_relE st σ h hr seg hseg a 2 8 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ hload P
  · exact Masked_Vector_Mem_Read_fault_relE st σ h hr seg hseg a 2 16 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ hload P
  · exact Masked_Vector_Mem_Read_fault_relE st σ h hr seg hseg a 2 32 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ hload P
  · exact Masked_Vector_Mem_Read_fault_relE st σ h hr seg hseg a 8 2 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ hload P
  · exact Masked_Vector_Mem_Read_fault_relE st σ h hr seg hseg a 8 4 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ hload P
  · exact Masked_Vector_Mem_Read_fault_relE st σ h hr seg hseg a 8 8 ⟨by decide, by decide, by decide, rfl⟩
      ⟨by decide, by decide, by decide, rfl, rfl⟩ hload P

/-! ## The forms -/

/-- `EVEX.W` of the `vpadd n` forms: `W1` for qwords. -/
def paddQ : Width → Bool
  | .W64 => true
  | _ => false

/-- The EVEX register forms of `vpaddb` and `vpaddw`, at element size `es`: no `EVEX.W` check. -/
def evexPaddBW (es : Int) (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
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
  let result := (← Instr_PADD_m es (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The EVEX register forms of `vpaddq`: `EVEX.W1`. -/
def evexPaddQ (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let s2 := (← rdW aw src2)
  if (Logic.not (Logic.and (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0))) (IsaEq.eq d.context.rex_w (Isa.bv 1 0x1)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_0 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_PADD_m 64 (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The EVEX register forms of `vpadd n`. -/
def evexPaddRRN : Width → AvxWidth → Bits → Bits → Bits → Decode → M Unit
  | .W64 => evexPaddQ
  | n => evexPaddBW (n.bits : Int)

/-- The EVEX memory forms of `vpaddb` and `vpaddw`: no broadcast, so the displacement is scaled by
the vector size. -/
def evexPaddBWMem (es : Int) (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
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
  let s2 := (← Masked_Vector_Mem_Read (aw.bits : Int) es (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) k segment effective_address (fault_suppression := true))
  Next_IP_write next_ip0
  let result := (← Instr_PADD_m es (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The EVEX memory forms of `vpaddq`. -/
def evexPaddQMem (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let disp8n := (← if (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) then (do pure (← Isa.div (64 : Int) (8 : Int))) else (do pure (aw.bytes : Int)))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm disp8n d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.rex_w (Isa.bv 1 0x1)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_0 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Masked_Vector_Mem_Read (aw.bits : Int) 64 (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) k segment effective_address (fault_suppression := true))
  Next_IP_write next_ip0
  let result := (← Instr_PADD_m 64 (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The EVEX memory forms of `vpadd n`. -/
def evexPaddMemN : Width → AvxWidth → Bits → Bits → Decode → M Unit
  | .W64 => evexPaddQMem
  | n => evexPaddBWMem (n.bits : Int)

/-- `vpadd n`'s EVEX forms at vector length `aw`. -/
def paddFormRR (n : Width) (aw : AvxWidth) : FormName := (paddForms n).evexRR aw
def paddFormM (n : Width) (aw : AvxWidth) : FormName := (paddForms n).evexRM aw

theorem paddFormRR_run (n : Width) (hn : PaddN n) (aw : AvxWidth) (dc : Decode) : FormName.run (paddFormRR n aw) dc =
    evexPaddRRN n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc := by
  rcases hn with rfl | rfl | rfl <;> cases aw
  · exact (congrFun FormName.run_VPADDB_XMMu8_MASKmskw_XMMu8_XMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDB_YMMu8_MASKmskw_YMMu8_YMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDB_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDW_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDW_YMMu16_MASKmskw_YMMu16_YMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDW_ZMMu16_MASKmskw_ZMMu16_ZMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDQ_XMMu64_MASKmskw_XMMu64_XMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDQ_YMMu64_MASKmskw_YMMu64_YMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK dc).trans rfl

theorem paddFormM_run (n : Width) (hn : PaddN n) (aw : AvxWidth) (dc : Decode) : FormName.run (paddFormM n aw) dc =
    evexPaddMemN n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  rcases hn with rfl | rfl | rfl <;> cases aw
  · exact (congrFun FormName.run_VPADDB_XMMu8_MASKmskw_XMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDB_YMMu8_MASKmskw_YMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDB_ZMMu8_MASKmskw_ZMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDW_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDW_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDW_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDQ_XMMu64_MASKmskw_XMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPADDQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK dc).trans rfl

theorem paddFormRR_ok (n : Width) (hn : PaddN n) (aw : AvxWidth) : PermForm (paddFormRR n aw) false (paddQ n) := by
  rcases hn with rfl | rfl | rfl <;> cases aw <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩

theorem paddFormM_ok (n : Width) (hn : PaddN n) (aw : AvxWidth) :
    PermForm (paddFormM n aw) true (paddQ n) ∧ (paddFormM n aw).encoding.disp8n = aw.bytes := by
  rcases hn with rfl | rfl | rfl <;> cases aw <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem paddq_check (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) (hb : c.evex_b = Isa.bv 1 0)
    (hw : c.rex_w = Isa.bv 1 1) :
    (Logic.not (Logic.and (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0)))
      (IsaEq.eq c.rex_w (Isa.bv 1 0x1)))) = false := by
  rw [hpp, hb, hw]; decide

theorem cond_VEX_W_0_run (σ : St) (c : Instruction_Context) (hw : c.rex_w = Isa.bv 1 1) :
    (cond_VEX_W_0 c).run σ = .ok (false, σ) := by
  simp only [cond_VEX_W_0, run_pure]; rw [hw]; rfl

/-- The spec's register-to-register EVEX `vpadd n`. -/
theorem evexPaddRRN_run (n : Width) (hn : PaddN n) (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (hb2 : Isa.Unsigned src2 = (b.num : Int)) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (hw : dc.context.rex_w = Isa.bv 1 (paddQ n).toNat)
    (he : dc.context.evex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (evexPaddRRN n aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((BitVec.lanesBinOp n.bits (· + ·) ((σ.zmm a.fin).setWidth aw.bits)
        ((σ.zmm b.fin).setWidth aw.bits)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  rcases hn with rfl | rfl | rfl
  case inr.inr =>
    simp only [step, evexPaddRRN, evexPaddQ, hip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb2, Outcome.bind, haaa,
      Read_Mask_zero, paddq_check _ hpp hb hw]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_0_run _ _ hw,
      Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
    have h64 : ∀ (σ : St) (old : Bits) (x y : BitVec aw.bits) (c : Instruction_Context) (md : Bits),
        (Instr_PADD_m 64 (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ c md).run σ =
          .ok (⟨aw.bits, BitVec.lanesBinOp 64 (· + ·) x y⟩, σ) := Instr_PADD_m_n .W64 (.inr (.inr rfl)) aw
    rw [h64]
    simp only [Outcome.bind]
    rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
      wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
    simp only [Outcome.bind, run_Branch_Taken]
    rfl
  all_goals
    simp only [step, evexPaddRRN, evexPaddBW, hip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb2, Outcome.bind, haaa,
      Read_Mask_zero, shufb_checkE _ hpp hb]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
      Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
    have h8 : ∀ (σ : St) (old : Bits) (x y : BitVec aw.bits) (c : Instruction_Context) (md : Bits),
        (Instr_PADD_m 8 (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ c md).run σ =
          .ok (⟨aw.bits, BitVec.lanesBinOp 8 (· + ·) x y⟩, σ) := Instr_PADD_m_n .W8 (.inl rfl) aw
    have h16 : ∀ (σ : St) (old : Bits) (x y : BitVec aw.bits) (c : Instruction_Context) (md : Bits),
        (Instr_PADD_m 16 (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ c md).run σ =
          .ok (⟨aw.bits, BitVec.lanesBinOp 16 (· + ·) x y⟩, σ) := Instr_PADD_m_n .W16 (.inr (.inl rfl)) aw
    first | rw [h8] | rw [h16] | rw [Instr_PADD_m_n .W8 (.inl rfl)] | rw [Instr_PADD_m_n .W16 (.inr (.inl rfl))]
    simp only [Outcome.bind]
    rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
      wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
    simp only [Outcome.bind, run_Branch_Taken]
    rfl

/-- What the EVEX memory forms of `vpadd n` do after the read of `v`. -/
def evexPaddMemTailN (n : Width) (aw : AvxWidth) (dst old a : Bits) (dc : Decode) (nip : BitVec 64) (v : Bits) :
    M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PADD_m (n.bits : Int) (aw.bits : Int) old (Isa.All_Ones 64) a v dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's EVEX `vpadd n` with a memory source, up to the memory read. -/
theorem evexPaddMemN_step (n : Width) (hn : PaddN n) (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (dc : Decode)
    (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width} (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (paddQ n).toNat) (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (evexPaddMemN n aw dst src1 dc)).run σ =
        ((Masked_Vector_Mem_Read (aw.bits : Int) (n.bits : Int) false (Isa.All_Ones 64) seg ⟨64, addr⟩ true).run
          (resetStep σ)).bind
          fun r => (evexPaddMemTailN n aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hb1 : IsaEq.eq dc.context.evex_b (Isa.bv 1 1) = false := by rw [hb]; decide
  rcases hn with rfl | rfl | rfl
  case inr.inr =>
    have hp1 : Logic.not (Logic.and (IsaEq.eq dc.context.vex_pp (Isa.bv 2 1)) (IsaEq.eq dc.context.rex_w (Isa.bv 1 1)))
        = false := by rw [hpp, hw]; decide
    simp only [step, evexPaddMemN, evexPaddQMem, has, hmod, hrm, hip, hb1]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Bool.false_eq_true, ite_false, run_pure]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, haaa, Read_Mask_zero, hp1]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_0_run _ _ hw,
      Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, evexPaddMemTailN]
    rfl
  all_goals
    simp only [step, evexPaddMemN, evexPaddBWMem, has, hmod, hrm, hip, hb1]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, haaa, Read_Mask_zero,
      shufb_checkE _ hpp hb]
    simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
      Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, evexPaddMemTailN]
    rfl

theorem evexPaddMemTailN_run (n : Width) (hn : PaddN n) (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (dst : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (old : Bits)
    (x v : BitVec aw.bits) :
    (evexPaddMemTailN n aw dst old ⟨aw.bits, x⟩ dc nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((BitVec.lanesBinOp n.bits (· + ·) x v).setWidth 512) σ nip) := by
  simp only [evexPaddMemTailN, run_bind, Outcome.bind, run_Next_IP_write, Instr_PADD_m_n n hn]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-! ## Rows and encodings -/

theorem rows_vpaddN (n : Width) (hn : PaddN n) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    rows (.avx .W64 aw (.vpadd n dst a b)) val = avx3Rows (paddForms n) [] aw dst a b := by
  rcases hn with rfl | rfl | rfl <;> rfl

theorem rows_vpaddN32 (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    rows (.avx .W32 aw (.vpadd n dst a b)) val = rows32 (avxMem3? dst a b) (rows (.avx .W64 aw (.vpadd n dst a b)) val) :=
  rfl

/-- The EVEX register shapes of `vpadd n`: those VEX does not reach. -/
theorem padd_rows_rrE (n : Width) (hn : PaddN n) (aw : AvxWidth) (d a b : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) (val : Val) :
    rows (.avx .W64 aw (.vpadd n (.avx d) (.avx a) (.avx b))) val =
      [evexRow (paddFormRR n aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]] := by
  rw [rows_vpaddN n hn]
  have hE' : ¬ (d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) ∨ aw = .W512 := by
    by_cases h : aw = .W512
    · exact .inr h
    · exact .inl fun h' => hE ⟨h, h'⟩
  rcases hn with rfl | rfl | rfl <;> cases aw <;>
    simp only [avx3Rows, paddForms, Avx3Forms.vpaddb, Avx3Forms.vpaddw, Avx3Forms.vpaddq, List.append_nil] <;>
    first | rfl | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hE'))]; rfl)

/-- The EVEX memory shapes of `vpadd n` at 64 bits: those VEX does not reach. -/
theorem padd_rows_mE (n : Width) (hn : PaddN n) (aw : AvxWidth) (d a : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16)) (m : AddrExpr) (val : Val) :
    rows (.avx .W64 aw (.vpadd n (.avx d) (.avx a) (.mem m))) val =
      [evexRow (paddFormM n aw) a.base.num [.reg d.base.num false false, .evexMem (paddFormM n aw) m]] := by
  rw [rows_vpaddN n hn]
  have hE' : ¬ (d.base.num < 16 ∧ a.base.num < 16) ∨ aw = .W512 := by
    by_cases h : aw = .W512
    · exact .inr h
    · exact .inl fun h' => hE ⟨h, h'⟩
  rcases hn with rfl | rfl | rfl <;> cases aw <;>
    simp only [avx3Rows, paddForms, Avx3Forms.vpaddb, Avx3Forms.vpaddw, Avx3Forms.vpaddq, List.append_nil] <;>
    first | rfl | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hE'))]; rfl)

/-- The EVEX memory shapes at address size `ad`: the EVEX row, with a `67` at 32 bits. -/
theorem padd_rows_mEA (n : Width) (hn : PaddN n) {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16)) (m : AddrExpr) (val : Val) :
    ∀ q ∈ rows (.avx ad aw (.vpadd n (.avx d) (.avx a) (.mem m))) val,
      q = (evexRow (paddFormM n aw) a.base.num [.reg d.base.num false false, .evexMem (paddFormM n aw) m]).withAsz
        (ad == .W32) := by
  intro q hq
  rcases had with rfl | rfl
  · rw [rows_vpaddN32, padd_rows_mE n hn aw d a hE m val] at hq
    unfold rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [padd_rows_mE n hn aw d a hE m, List.mem_singleton] at hq
    rw [hq]; rfl

/-- What `encode` gives for an EVEX `vpadd n` on registers: `src1` in `EVEX.vvvv`. -/
theorem encode_padd_rrE (n : Width) (hn : PaddN n) (aw : AvxWidth) (d a b : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (.vpadd n (.avx d) (.avx a) (.avx b))) choice val = some e) :
    e.form = paddFormRR n aw ∧ EvexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.evexF.vvvv = a.base.num ∧
      e.fields.rexW = paddQ n ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [padd_rows_rrE n hn aw d a b hE, List.mem_singleton] at hr
  subst hr
  have hf := paddFormRR_ok n hn aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok ha (by simp [Place.okE, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, by rcases hn with rfl | rfl | rfl <;> cases aw <;> rfl⟩

/-- What `encode` gives for an EVEX `vpadd n` with a memory source, at address size `ad`. -/
theorem encode_padd_memEA (n : Width) (hn : PaddN n) {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw)
    (m : AddrExpr) (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16)) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx ad aw (.vpadd n (.avx d) (.avx a) (.mem m))) choice val = some e) :
    e.form = paddFormM n aw ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧ e.evexF.vvvv = a.base.num ∧
    e.evexF.pp = 1 ∧ e.fields.rexW = paddQ n ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr' := padd_rows_mEA n hn had aw d a hE m val r hr
  generalize (ad == .W32) = asz at hr' ⊢
  subst hr'
  obtain ⟨hf, hn'⟩ := paddFormM_ok n hn aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  obtain ⟨hl, hasz⟩ := evexRow_layoutA _ _ _ _ _ asz e true hm hf.ok ha (by simp [Place.okE, Place.evexMem, hd]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Place.evexMem, Covers])
    (fun _ => by simp [Place.kind, Place.evexMem, hf.memory])
  simp only [Row.encode, Row.withAsz, evexRow, hf.digits, List.nil_append, Place.evexMem, hn'] at hm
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
    refine ⟨rfl, hl, hasz, rfl, by rcases hn with rfl | rfl | rfl <;> cases aw <;> rfl, rfl, wide, md, rm, b, x, tail,
      hmf, rfl, rfl, rfl, rfl, hb, _, rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes] <;> omega

/-! ## Soundness and completeness -/

/-- Kraken's `vpadd n` with a memory source: the load must succeed. -/
theorem interp_vpaddN_mem [Labels] (n : Width) (ad : Width) {aw : AvxWidth} (d a : AvxReg aw) (m : AddrExpr)
    (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (.vpadd n (.avx d) (.avx a) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d (BitVec.lanesBinOp n.bits (· + ·) (st.zmms.get a) (BitVec.ofInt aw.bits i)), p.upper⟩ := by
  simp only [lanesBinOp_add_eq]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp; rfl

/-- Kraken's `vpadd n` on registers matches Intel's spec in the shapes it encodes with EVEX. -/
theorem padd_rr_matchesE (n : Width) (hn : PaddN n) (aw : AvxWidth) (d a b : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) :
    MatchesSDM (.avx .W64 aw (.vpadd n (.avx d) (.avx a) (.avx b))) := by
  refine matches_of_stepEvex _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_padd_rrE n hn aw d a b hE choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hW, hX, hrm, hR, hB, hpp⟩ := encode_padd_rrE n hn aw d a b hE choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := evexPaddRRN_run n hn aw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context) (by subst hdc; simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ ha)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hb (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]) (by subst hdc; rfl) p.upper.toBitVec
    (by subst hdc; rw [← hu]; rfl)
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw : BitVec.lanesBinOp n.bits (· + ·) (s₀.zmms.get a) (s₀.zmms.get b) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, paddFormRR_run n hn, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · show post _ ↔ _
    rw [← hw, lanesBinOp_add_eq]; exact Iff.rfl

/-- Kraken's `vpadd n` with a memory source matches Intel's spec in the shapes it encodes with EVEX, for
every memory operand in scope: both fault when the vector is not mapped, with no alignment check. -/
theorem padd_mem_matchesEA (n : Width) (hn : PaddN n) {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw)
    (m : AddrExpr) (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16)) :
    MatchesSDM (.avx ad aw (.vpadd n (.avx d) (.avx a) (.mem m))) := by
  refine matches_of_faultEvexA _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_padd_memEA n hn had aw d a m hE choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_padd_memEA n hn had aw d a m hE choice _ e he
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
  obtain ⟨seg, hseg, hstep⟩ := evexPaddMemN_step n hn aw d.base a.base σ hinv hv dc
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
  rw [hform, paddFormM_run n hn, hdc, hstep] at hrun
  have hK := interp_vpaddN_mem n ad d a m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact mvmr_fault_n n hn aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A hl _
  | some i =>
    generalize hw : BitVec.lanesBinOp n.bits (· + ·) (s₀.zmms.get a) (BitVec.ofInt aw.bits i) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw]
    · rw [hrun]
      have hm' := mvmr_det_n n hn aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg A i hl
      have ht := evexPaddMemTailN_run n hn aw d.base σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
        hdst dc p.upper.toBitVec ⟨aw.bits, s₀.zmms.get d⟩ (s₀.zmms.get a) (BitVec.ofInt aw.bits i)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-! ## Every shape -/

/-- `vpadd n`'s VEX forms (`Proofs/VexBin.lean`). -/
def vexPaddOp : Width → VexBin
  | .W8 => .vpaddb
  | .W16 => .vpaddw
  | _ => .vpaddq

theorem vexPaddOp_ok (n : Width) (hn : PaddN n) : (vexPaddOp n).Ok := by
  rcases hn with rfl | rfl | rfl
  · exact VexBin.vpaddb_ok
  · exact VexBin.vpaddw_ok
  · exact VexBin.vpaddq_ok

theorem vexPaddOp_k (n : Width) (hn : PaddN n) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) :
    (vexPaddOp n).k aw dst a b = .vpadd n dst a b := by
  rcases hn with rfl | rfl | rfl <;> rfl

/-- Every `vpadd n` (byte, word or qword lanes) that `vpadddProved` admits, at a 64-bit address size: VEX
where it reaches, EVEX elsewhere. -/
theorem vpaddN_proved (n : Width) (hn : PaddN n) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w)
    (h : vpadddProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (.vpadd n dst a b)) ∧ Placeable (.avx .W64 w (.vpadd n dst a b)) := by
  have hO := vexPaddOp_ok n hn
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
    simp only [vpadddProved, Bool.false_eq_true] at h
  · by_cases hV : w ≠ .W512 ∧ d.base.num < 16 ∧ x.base.num < 16 ∧ y.base.num < 16
    · have := vexBin_proved hO w hV.1 d x (.avx y) hV.2
      rwa [vexPaddOp_k n hn] at this
    · exact ⟨padd_rr_matchesE n hn w d x y hV, placeable_of_one_row _ _ (padd_rows_rrE n hn w d x y hV)⟩
  · by_cases hV : w ≠ .W512 ∧ d.base.num < 16 ∧ x.base.num < 16
    · have := vexBin_proved hO w hV.1 d x (.mem mb) ⟨hV.2.1, hV.2.2, trivial⟩
      rwa [vexPaddOp_k n hn] at this
    · exact ⟨padd_mem_matchesEA n hn (.inr rfl) w d x mb hV, placeable_of_one_row _ _ (padd_rows_mE n hn w d x hV mb)⟩

/-- `vpadd n` at a 32-bit address size: with a memory source in scope there (`avxMem3?`), the rows at 64
bits with a `67`, VEX where it reaches and EVEX elsewhere; otherwise none. -/
theorem vpaddN32_proved (n : Width) (hn : PaddN n) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (.vpadd n dst a b)) ∧ Placeable (.avx .W32 w (.vpadd n dst a b)) := by
  have hO := vexPaddOp_ok n hn
  refine avx32_of_mem _ (avxMem3? dst a b) (fun _ => rfl) fun m hm hs => ?_
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> cases hm
  by_cases hV : w ≠ .W512 ∧ d.base.num < 16 ∧ x.base.num < 16
  · have := vexBin32_mem hO w hV.1 d x hV.2 m hs
    rwa [vexPaddOp_k n hn] at this
  · exact ⟨padd_mem_matchesEA n hn (.inl rfl) w d x m hV,
      placeable32_of_one_row _ m hs _ (fun _ => rfl) (padd_rows_mE n hn w d x hV m)⟩

end KrakenSDM.Spec
