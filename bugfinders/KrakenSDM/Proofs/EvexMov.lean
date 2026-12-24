module

public import KrakenSDM.Proofs.Vmov
public import KrakenSDM.Proofs.DecodeEvex
public import KrakenSDM.Proofs.MaskedMem
import all Kraken.Mem

open Kraken.X64

/-!
# AVX-512 `vmovdqu32` and `vmovdqa32` (EVEX)

Kraken's `vmovdqu32` and `vmovdqa32` against the spec's EVEX forms, at every vector length (128,
256 and 512 bits), for all 32 vector registers, in every shape the encoder accepts: between two
registers (both encodings, `6F` and `7F`), from memory and to memory, with any memory operand in
scope and its compressed 8-bit displacement (`disp8*N`, `EAIsN`). Kraken never masks: the forms run
with `k0`, for which `Read_Mask` gives all ones and the masked copy loop (`Instr_MOVU_m`, and
`Instr_MOVA_m`, the same code) returns its source (`Instr_MOVU_m_ones`), and the masked memory
accesses behave like Kraken's single access of the whole vector (`Proofs/MaskedMem.lean`).
`vmovdqa32` additionally checks alignment on a memory operand: Kraken's `gp_unaligned` and the
spec's `Is_Linear_Aligned` #GP (`evexAlign`) agree on misaligned addresses.

The forms' bodies are stated once per shape, generically in the vector length (`evexMovRR`,
`evexMovLoad`, `evexMovStore`, with `rdW`/`wrW` for the register reads and writes); each of the 24
forms is one of them by `rfl` (`form_*`). The two moves are `ECopy`.
-/

@[expose] public section

namespace KrakenSDM.Spec


/-- The register index an EVEX form builds from `R'`, `R` (or `X`, `B`) and a ModRM field, for vector
register number `n` (0 to 31). -/
def eidx (n : Nat) : Bits := (Isa.bv 1 (n / 16) ++ Isa.bv 1 (n / 8 % 2)) ++ Isa.bv 3 (n % 8)

theorem eidx_eq8 : ∀ a, a < 4 → ∀ b, b < 8 → eidx (8 * a + b) = ⟨5, BitVec.ofNat 5 (8 * a + b)⟩ := by
  decide

theorem eidx_eq (n : Nat) (h : n < 32) : eidx n = ⟨5, BitVec.ofNat 5 n⟩ := by
  have := eidx_eq8 (n / 8) (by omega) (n % 8) (by omega)
  rwa [Nat.div_add_mod] at this

theorem eidx_unsigned (r : RegMm) : Isa.Unsigned (eidx r.num) = (r.num : Int) := by
  have hr : r.num < 32 := by cases r <;> decide
  rw [eidx_eq _ hr]; simp; omega

theorem Read_XMM_idx (σ : St) (h : Inv σ) (r : RegMm) (idx : Bits) (hu : Isa.Unsigned idx = (r.num : Int)) :
    (Read_XMM idx 128).run σ = .ok (⟨128, (σ.zmm r.fin).setWidth 128⟩, σ) := by
  have h64 := In64 σ h.longMode.2 h.cs64
  simp only [Read_XMM, XMM, ZMM, run_bind, h64, Outcome.bind, ite_true, run_pure, hu, regIndex_fin, run_lift_ok,
    run_get, Sliceable.slice_mk]
  simp

theorem Read_YMM_idx (σ : St) (h : Inv σ) (r : RegMm) (idx : Bits) (hu : Isa.Unsigned idx = (r.num : Int)) :
    (Read_YMM idx).run σ = .ok (⟨256, (σ.zmm r.fin).setWidth 256⟩, σ) := by
  have h64 := In64 σ h.longMode.2 h.cs64
  simp only [Read_YMM, YMM, ZMM, run_bind, h64, Outcome.bind, ite_true, run_pure, hu, regIndex_fin, run_lift_ok,
    run_get, Sliceable.slice_mk]
  simp

theorem Read_ZMM_idx (σ : St) (h : Inv σ) (r : RegMm) (idx : Bits) (hu : Isa.Unsigned idx = (r.num : Int)) :
    (Read_ZMM idx).run σ = .ok (⟨512, σ.zmm r.fin⟩, σ) := by
  have h64 := In64 σ h.longMode.2 h.cs64
  simp only [Read_ZMM, ZMM, run_bind, h64, Outcome.bind, ite_true, run_pure, hu, regIndex_fin, run_lift_ok,
    run_get]

theorem Write_ZMM_idx (σ : St) (h : Inv σ) (r : RegMm) (idx : Bits) (hu : Isa.Unsigned idx = (r.num : Int))
    (v : BitVec 512) :
    (Write_ZMM idx ⟨512, v⟩).run σ = .ok ((), { σ with zmm := update σ.zmm r.fin v }) := by
  have h64 := In64 σ h.longMode.2 h.cs64
  simp only [Write_ZMM, ZMM_write, run_bind, h64, Outcome.bind, ite_true, hu, regIndex_fin, run_lift_ok,
    run_modify, Bits.as_mk]

theorem Write_XMM_idx (σ : St) (h : Inv σ) (hv : VexOn σ) (r : RegMm) (idx : Bits) (hu : Isa.Unsigned idx = (r.num : Int)) (v : BitVec 128) :
    (Write_XMM idx ⟨128, v⟩ true).run σ =
      .ok ((), { σ with zmm := update σ.zmm r.fin (v.setWidth 512) }) := by
  have h64 := In64 σ h.longMode.2 h.cs64
  have eavx : XCR0_Type.AVX ⟨64, σ.xcr0⟩ = Isa.bv 1 1 := by
    simp only [XCR0_Type.AVX, show ((2 : Int)) = ((2 : Nat) : Int) from rfl, bit_eq_one]
    exact xcr0_bit _ hv.2 2 (by simp)
  have ehi : XCR0_Type.ZMM_Hi256 ⟨64, σ.xcr0⟩ ++ XCR0_Type.Hi16_ZMM ⟨64, σ.xcr0⟩ = Isa.bv 2 3 := by
    have e6 : XCR0_Type.ZMM_Hi256 ⟨64, σ.xcr0⟩ = Isa.bv 1 1 := by
      simp only [XCR0_Type.ZMM_Hi256, show ((6 : Int)) = ((6 : Nat) : Int) from rfl, bit_eq_one]
      exact xcr0_bit _ hv.2 6 (by simp)
    have e7 : XCR0_Type.Hi16_ZMM ⟨64, σ.xcr0⟩ = Isa.bv 1 1 := by
      simp only [XCR0_Type.Hi16_ZMM, show ((7 : Int)) = ((7 : Nat) : Int) from rfl, bit_eq_one]
      exact xcr0_bit _ hv.2 7 (by simp)
    rw [e6, e7]; decide
  have qa : IsaEq.eq (XCR0_Type.AVX ⟨64, σ.xcr0⟩) (Isa.bv 1 1) = true := by rw [eavx]; decide
  have qh : IsaEq.eq (XCR0_Type.ZMM_Hi256 ⟨64, σ.xcr0⟩ ++ XCR0_Type.Hi16_ZMM ⟨64, σ.xcr0⟩) (Isa.bv 2 3) = true := by
    rw [ehi]; decide
  simp only [Write_XMM, XMM_write, ZMM, ZMM_write, XCR0, Isa.assert, run_bind, Outcome.bind, Isa.Zero_Extend, run_pure,
    run_get, run_modify]
  simp only [show decide (((128 : Nat) : Int) ≤ (128 : Int)) = true from rfl, ite_true, Outcome.pure_eq,
    run_lift_ok, Outcome.bind, h64, hu, regIndex_fin, run_bind, run_get, run_pure, run_modify, qa, qh,
    Isa.setSlice_mk, Bits.as_mk, Isa.Zero]
  simp only [update_self, update_update, Outcome.ok.injEq, Prod.mk.injEq, true_and]
  congr 2
  exact setSlice_zero_upper (σ.zmm r.fin) v

theorem Write_YMM_idx (σ : St) (h : Inv σ) (hv : VexOn σ) (r : RegMm) (idx : Bits) (hu : Isa.Unsigned idx = (r.num : Int)) (v : BitVec 256) :
    (Write_YMM idx ⟨256, v⟩).run σ =
      .ok ((), { σ with zmm := update σ.zmm r.fin (v.setWidth 512) }) := by
  have h64 := In64 σ h.longMode.2 h.cs64
  have e6 : XCR0_Type.ZMM_Hi256 ⟨64, σ.xcr0⟩ = Isa.bv 1 1 := by
    simp only [XCR0_Type.ZMM_Hi256, show ((6 : Int)) = ((6 : Nat) : Int) from rfl, bit_eq_one]
    exact xcr0_bit _ hv.2 6 (by simp)
  have e7 : XCR0_Type.Hi16_ZMM ⟨64, σ.xcr0⟩ = Isa.bv 1 1 := by
    simp only [XCR0_Type.Hi16_ZMM, show ((7 : Int)) = ((7 : Nat) : Int) from rfl, bit_eq_one]
    exact xcr0_bit _ hv.2 7 (by simp)
  have qh : IsaEq.eq (XCR0_Type.ZMM_Hi256 ⟨64, σ.xcr0⟩ ++ XCR0_Type.Hi16_ZMM ⟨64, σ.xcr0⟩) (Isa.bv 2 3) = true := by
    rw [e6, e7]; decide
  simp only [Write_YMM, YMM_write, ZMM, ZMM_write, XCR0, run_bind, Outcome.bind, run_pure, run_get, run_modify]
  simp only [run_lift_ok, Outcome.bind, h64, hu, regIndex_fin, run_bind, run_get, run_pure, run_modify, qh, ite_true,
    Isa.setSlice_mk, Bits.as_mk, Isa.Zero]
  simp only [update_self, update_update, Outcome.ok.injEq, Prod.mk.injEq, true_and]
  congr 2
  exact setSlice_ymm_zero_upper (σ.zmm r.fin) v

theorem forIn_ite_yield_M {α β : Type} (h : Nat → α) (c : α → Bool) (F G : α → β → β) :
    ∀ (l : List Nat) (b : β), (∀ i ∈ l, c (h i) = true) →
      forIn (m := M) (l.map h) b (fun a s => if c a = true then pure (ForInStep.yield (F a s))
        else pure (ForInStep.yield (G a s))) = pure (l.foldl (fun s i => F (h i) s) b)
  | [], b, _ => rfl
  | i :: l, b, hc => by
    simp only [List.map_cons, List.forIn_cons, List.foldl_cons, hc i (by simp), ↓reduceIte]
    rw [← forIn_ite_yield_M h c F G l (F (h i) b) (fun j hj => hc j (by simp [hj]))]
    rfl

theorem Instr_MOVU_m_ones (σ : St) (k : Nat) (hk : k ≤ 64) (old : Bits) (x : BitVec (k * 32))
    (c : Instruction_Context) (md : Bits) :
    (Instr_MOVU_m 32 ((k * 32 : Nat) : Int) old (Isa.All_Ones 64) ⟨k * 32, x⟩ c md).run σ = .ok (⟨k * 32, x⟩, σ) := by
  have hd : Isa.div ((k * 32 : Nat) : Int) 32 = .ok (k : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((k * 32 : Nat) : Int) = ⟨k * 32, 0#(k * 32)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  simp only [Instr_MOVU_m, run_bind, hd, run_lift_ok, Outcome.bind, hr, hz]
  have hm : ∀ i ∈ List.range k, IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) ((0 : Int) + (i : Int)) 1)
      (Isa.bv 1 1) = true := fun i hi => by
    simp only [List.mem_range] at hi
    rw [show (0 : Int) + (i : Int) = ((i : Nat) : Int) by omega, show ((1 : Int)) = ((1 : Nat) : Int) from rfl,
      slice_allOnes i 1 (by omega)]
    decide
  simp only [forIn_ite_yield_M (fun i : Nat => (0 : Int) + (i : Int))
    (fun i => IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 1)) _ _ _ _ hm]
  simp only [run_pure, Outcome.bind]
  rw [foldl_setSlice_movu]
  congr 3
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [foldl_movuStep x k j hj]; simp [hj]


/-- The spec's read of an `aw`-bit vector register (`Read_XMM`, `Read_YMM`, `Read_ZMM`). -/
def rdW : AvxWidth → Bits → M Bits
  | .W128 => fun i => Read_XMM i 128
  | .W256 => Read_YMM
  | .W512 => Read_ZMM

/-- The spec's write of an `aw`-bit vector register (`Write_XMM` with `zero_upper`, `Write_YMM`, `Write_ZMM`). -/
def wrW : AvxWidth → Bits → Bits → Bool → M Unit
  | .W128 => Write_XMM
  | .W256 => fun i v _ => Write_YMM i v
  | .W512 => fun i v _ => Write_ZMM i v

/-- The opcode check of the EVEX move forms: no broadcast and no `vvvv` operand, and with `np` (the
`vmovaps` forms) also no mandatory prefix (`EVEX.pp = 00`). -/
def evexMovChk (np : Bool) (c : Instruction_Context) : Bool :=
  match np with
  | false => Logic.not (Logic.and (Logic.and (Logic.and (IsaEq.eq c.evex_b (Isa.bv 1 0x0)) (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1))) (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7))) (IsaEq.eq c.evex_v4 (Isa.bv 1 0x0)))
  | true => Logic.not (Logic.and (Logic.and (Logic.and (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x0)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0))) (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1))) (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7))) (IsaEq.eq c.evex_v4 (Isa.bv 1 0x0)))

/-- The register-to-register EVEX move forms (`vmovdqu32`, `vmovdqa32`, `vmovaps` with `np`, both
directions), reading `src` and writing `dst`. -/
def evexMovRR (aw : AvxWidth) (dst src : Bits) (d : Decode) (np : Bool := false) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s := (← rdW aw src)
  if evexMovChk np d.context then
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
  let result := (← Instr_MOVU_m 32 (aw.bits : Int) old k s d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VMOVDQU32_XMM_XMM_0 (d : Decode) : Form.VMOVDQU32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_0 d =
    evexMovRR .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VMOVDQU32_XMM_XMM_1 (d : Decode) : Form.VMOVDQU32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_1 d =
    evexMovRR .W128 (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem form_VMOVDQU32_YMM_YMM_0 (d : Decode) : Form.VMOVDQU32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_0 d =
    evexMovRR .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VMOVDQU32_YMM_YMM_1 (d : Decode) : Form.VMOVDQU32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_1 d =
    evexMovRR .W256 (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem form_VMOVDQU32_ZMM_ZMM_0 (d : Decode) : Form.VMOVDQU32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_0 d =
    evexMovRR .W512 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VMOVDQU32_ZMM_ZMM_1 (d : Decode) : Form.VMOVDQU32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_1 d =
    evexMovRR .W512 (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem form_VMOVDQA32_XMM_XMM_0 (d : Decode) : Form.VMOVDQA32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_0 d =
    evexMovRR .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VMOVDQA32_XMM_XMM_1 (d : Decode) : Form.VMOVDQA32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_1 d =
    evexMovRR .W128 (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem form_VMOVDQA32_YMM_YMM_0 (d : Decode) : Form.VMOVDQA32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_0 d =
    evexMovRR .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VMOVDQA32_YMM_YMM_1 (d : Decode) : Form.VMOVDQA32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_1 d =
    evexMovRR .W256 (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem form_VMOVDQA32_ZMM_ZMM_0 (d : Decode) : Form.VMOVDQA32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_0 d =
    evexMovRR .W512 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VMOVDQA32_ZMM_ZMM_1 (d : Decode) : Form.VMOVDQA32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_1 d =
    evexMovRR .W512 (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem rdW_run (aw : AvxWidth) (σ : St) (h : Inv σ) (r : RegMm) (idx : Bits) (hu : Isa.Unsigned idx = (r.num : Int)) :
    (rdW aw idx).run σ = .ok (⟨aw.bits, (σ.zmm r.fin).setWidth aw.bits⟩, σ) := by
  cases aw
  · exact Read_XMM_idx σ h r idx hu
  · exact Read_YMM_idx σ h r idx hu
  · rw [rdW, Read_ZMM_idx σ h r idx hu]; simp

theorem wrW_run (aw : AvxWidth) (σ : St) (h : Inv σ) (hv : VexOn σ) (r : RegMm) (idx : Bits)
    (hu : Isa.Unsigned idx = (r.num : Int)) (v : BitVec aw.bits) :
    (wrW aw idx ⟨aw.bits, v⟩ true).run σ = .ok ((), { σ with zmm := update σ.zmm r.fin (v.setWidth 512) }) := by
  cases aw
  · exact Write_XMM_idx σ h hv r idx hu v
  · exact Write_YMM_idx σ h hv r idx hu v
  · rw [wrW, Write_ZMM_idx σ h r idx hu]; simp

theorem Instr_MOVU_m_aw (aw : AvxWidth) (σ : St) (old : Bits) (x : BitVec aw.bits) (c : Instruction_Context)
    (md : Bits) :
    (Instr_MOVU_m 32 (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ c md).run σ = .ok (⟨aw.bits, x⟩, σ) := by
  cases aw
  · exact Instr_MOVU_m_ones σ 4 (by decide) old x c md
  · exact Instr_MOVU_m_ones σ 8 (by decide) old x c md
  · exact Instr_MOVU_m_ones σ 16 (by decide) old x c md

/-- The EVEX context with no masking, broadcast, `vvvv` operand or `W` passes the move forms' checks. -/
theorem evex_check (c : Instruction_Context) (hb : c.evex_b = Isa.bv 1 0) (hvv : c.vvvv = Isa.bv 4 0)
    (hv4 : c.evex_v4 = Isa.bv 1 0) :
    (Logic.not (Logic.and (Logic.and (Logic.and (IsaEq.eq c.evex_b (Isa.bv 1 0x0)) (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1))) (IsaEq.eq (Logic.not (Sliceable.slice c.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7))) (IsaEq.eq c.evex_v4 (Isa.bv 1 0x0)))) = false := by
  rw [hb, hvv, hv4]; decide

/-- `evex_check` for `evexMovChk`: with `np`, `EVEX.pp` must also be `00`. -/
theorem evexMovChk_false (np : Bool) (c : Instruction_Context) (hb : c.evex_b = Isa.bv 1 0) (hvv : c.vvvv = Isa.bv 4 0)
    (hv4 : c.evex_v4 = Isa.bv 1 0) (hpp : np = true → c.vex_pp = Isa.bv 2 0) : evexMovChk np c = false := by
  cases np
  · exact evex_check c hb hvv hv4
  · simp only [evexMovChk]; rw [hpp rfl, hb, hvv, hv4]; decide

theorem cond_VEX_W_1_run (σ : St) (c : Instruction_Context) (hw : c.rex_w = Isa.bv 1 0) :
    (cond_VEX_W_1 c).run σ = .ok (false, σ) := by
  simp only [cond_VEX_W_1, run_pure]; rw [hw]; rfl

/-- The spec's register-to-register EVEX move from register `s` to register `d` (any of the 32). -/
theorem evexMovRR_run (aw : AvxWidth) (d s : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (hs : Isa.Unsigned src = (s.num : Int))
    (hb : dc.context.evex_b = Isa.bv 1 0) (hvv : dc.context.vvvv = Isa.bv 4 0) (hv4 : dc.context.evex_v4 = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 0) (he : dc.context.evex_prefix_present = true) (nip : BitVec 64)
    (hip : dc.ip = ⟨64, nip⟩) (np : Bool) (hpp : np = true → dc.context.vex_pp = Isa.bv 2 0) :
    (step (evexMovRR aw dst src dc np)).run σ =
      .ok ((), vexPost d (((σ.zmm s.fin).setWidth aw.bits).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  unfold step evexMovRR
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [hip]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ s src hs, Outcome.bind, haaa, Read_Mask_zero,
    evexMovChk_false np _ hb hvv hv4 hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_1_run _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [Instr_MOVU_m_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The register a register-form ModRM `rm` field names in an EVEX context, with `B` and `X`. -/
theorem Calculate_RM_evex (c : Instruction_Context) (n : Nat) (hn : n < 32) (hb : c.rex_b3 = Isa.bv 1 (n / 8 % 2))
    (hx : c.rex_x3 = Isa.bv 1 (n / 16)) (he : c.evex_prefix_present = true) :
    Calculate_RM (Isa.bv 2 3) (Isa.bv 3 (n % 8)) c = eidx n := by
  have e3 : IsaEq.eq (Isa.bv 2 3) (Isa.bv 2 3) = true := by decide
  simp only [Calculate_RM, hb, hx, he, Id.run, Logic.and_bool, Logic.not_bool, Bool.and_true, e3, Bool.not_true,
    Bool.false_and, Bool.not_false, ite_true]
  clear hb hx
  have key : ∀ a, a < 4 → ∀ b, b < 8 →
      Isa.setSlice (Isa.setSlice (Isa.bv 2 0 ++ Isa.bv 3 ((8 * a + b) % 8)) 3 1 (Isa.bv 1 ((8 * a + b) / 8 % 2))) 4 1
        (Isa.bv 1 ((8 * a + b) / 16)) = eidx (8 * a + b) := by decide
  have := key (n / 8) (by omega) (n % 8) (by omega)
  rwa [Nat.div_add_mod] at this

theorem reg_eidx (n : Nat) : (Isa.bv 1 (n / 8 / 2) ++ Isa.bv 1 (n / 8 % 2)) ++ Isa.bv 3 (n % 8) = eidx n := by
  rw [Nat.div_div_eq_div_mul]; rfl

/-- What an EVEX move form needs of its encoding string to be encoded by `evexRow` with operands in
`ModRM.reg` and `ModRM.r/m` and decoded by `decodeForm_run_evex`. -/
structure EvexMovForm (f : FormName) (mem : Bool) : Prop where
  ok : f.encoding.evexOk = true
  digits : f.digits = []
  modrm : f.encoding.modrm = some none
  memory : f.encoding.memory = mem
  w0 : (f.encoding.vex.getD { L := none, W := none, z := none }).W.getD false = false

theorem _root_.Kraken.X64.RegMm.num_lt32 (r : RegMm) : r.num < 32 := by cases r <;> decide

/-- What `encode` gives for an EVEX move between registers (`EvexMov.rows`): the destination in
`ModRM.reg` (`rrLoad`) or in `ModRM.r/m` (`rrStore`), laid out as `decodeForm_run_evex` needs. -/
theorem encode_evex_rr (f : AvxWidth → EvexMov) (aw : AvxWidth) (d s : AvxReg aw) (i : Instr) (choice : Nat)
    (val : Val) (e : Enc) (hrows : rows i val = EvexMov.rows f aw (.avx d) (.avx s))
    (h0 : EvexMovForm (f aw).rrLoad false) (h1 : EvexMovForm (f aw).rrStore false)
    (he : encode i choice val = some e) :
    e.bytes.length = e.ipOffset ∧ EvexLayout e ∧ e.evexF.vvvv = 0 ∧ e.fields.rexW = false ∧ e.fields.rexX = 0 ∧
      ((e.form = (f aw).rrLoad ∧ e.fields.modrm = some (3, d.base.num % 8, s.base.num % 8) ∧
          e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = s.base.num / 8) ∨
        (e.form = (f aw).rrStore ∧ e.fields.modrm = some (3, s.base.num % 8, d.base.num % 8) ∧
          e.fields.rexR = s.base.num / 8 ∧ e.fields.rexB = d.base.num / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [hrows] at hr
  simp only [EvexMov.rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hd := RegMm.num_lt32 d.base
  have hs := RegMm.num_lt32 s.base
  rcases hr with rfl | rfl
  · have hl := evexRow_layout _ _ _ _ _ e false hm h0.ok (by decide) (by simp [Place.okE, hd, hs]) rfl
      (by simp [h0.digits, h0.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, h0.memory])
    simp only [Row.encode, evexRow, h0.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
      Fields.finish, Fields.rex?, h0.w0] at hm
    simp at hm
    subst hm
    exact ⟨by simp, hl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hl := evexRow_layout _ _ _ _ _ e false hm h1.ok (by decide) (by simp [Place.okE, hd, hs]) rfl
      (by simp [h1.digits, h1.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, h1.memory])
    simp only [Row.encode, evexRow, h1.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
      Fields.finish, Fields.rex?, h1.w0] at hm
    simp at hm
    subst hm
    exact ⟨by simp, hl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The EVEX moves proved here: `vmovdqu32` and `vmovdqa32`, which differ only in `vmovdqa32`'s
alignment check on a memory operand, and `vmovups` in the shapes it encodes with EVEX (`ECopy.Evex`),
whose forms run the same code as `vmovdqu32`'s. -/
inductive ECopy | dqu | dqa | ups | aps | dqA | dqV

def ECopy.op : ECopy → {w : AvxWidth} → AvxDst w → AvxRegOrMem w → AvxOperation w
  | .dqu, _, d, s => .vmovdqu32 d s
  | .dqa, _, d, s => .vmovdqa32 d s
  | .ups, _, d, s => .vmovups d s
  | .aps, _, d, s => .vmovaps d s
  | .dqA, _, d, s => .vmovdqa d s
  | .dqV, _, d, s => .vmovdqu d s
def ECopy.f : ECopy → AvxWidth → EvexMov
  | .dqu => .vmovdqu32 | .dqa => .vmovdqa32 | .ups => .vmovups | .aps => .vmovaps | .dqA => .vmovdqa32
  | .dqV => .vmovdqu32

/-- Whether the move's forms also check `EVEX.pp = 00` (`vmovaps`). -/
def ECopy.np : ECopy → Bool | .aps => true | _ => false

/-- The shapes a move encodes with EVEX: every shape of `vmovdqu32` and `vmovdqa32`, and the shapes
of `vmovups` VEX does not reach (zmm, or a register from 16 to 31; `vmovupsRows`). -/
def ECopy.Evex : ECopy → {w : AvxWidth} → AvxDst w → AvxRegOrMem w → Prop
  | .ups, w, d, s => VexMov.rows .vmovups128 .vmovups256 w d s = []
  | .aps, w, d, s => VexMov.rows .vmovaps128 .vmovaps256 w d s = []
  | .dqA, w, d, s => VexMov.rows .vmovdqa128 .vmovdqa256 w d s = []
  | .dqV, w, d, s => VexMov.rows .vmovdqu128 .vmovdqu256 w d s = []
  | .dqu, _, _, _ | .dqa, _, _, _ => True

theorem ECopy.rows_eq (c : ECopy) {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w) (val : Val)
    (h : c.Evex dst src) : rows (.avx .W64 w (c.op dst src)) val = EvexMov.rows c.f w dst src := by
  cases c
  · rfl
  · rfl
  · change vmovupsRows w dst src = _
    simp only [ECopy.Evex] at h
    rw [vmovupsRows, h]; rfl
  · change vmovapsRows w dst src = _
    simp only [ECopy.Evex] at h
    rw [vmovapsRows, h]; rfl
  · change vmovdqaRows w dst src = _
    simp only [ECopy.Evex] at h
    rw [vmovdqaRows, h]; rfl
  · change vmovdquRows w dst src = _
    simp only [ECopy.Evex] at h
    rw [vmovdquRows, h]; rfl

theorem ECopy.forms_rr (c : ECopy) (aw : AvxWidth) :
    EvexMovForm (c.f aw).rrLoad false ∧ EvexMovForm (c.f aw).rrStore false := by
  cases c <;> cases aw <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, ⟨by decide, rfl, rfl, rfl, rfl⟩⟩

theorem ECopy.run_rrLoad (c : ECopy) (aw : AvxWidth) (dc : Decode) : FormName.run (c.f aw).rrLoad dc =
    evexMovRR aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (Calculate_RM dc.mod dc.rm dc.context) dc c.np := by
  cases c <;> cases aw
  · exact (congrFun FormName.run_VMOVDQU32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_0 dc).trans (form_VMOVDQU32_XMM_XMM_0 dc)
  · exact (congrFun FormName.run_VMOVDQU32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_0 dc).trans (form_VMOVDQU32_YMM_YMM_0 dc)
  · exact (congrFun FormName.run_VMOVDQU32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_0 dc).trans (form_VMOVDQU32_ZMM_ZMM_0 dc)
  · exact (congrFun FormName.run_VMOVDQA32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_0 dc).trans (form_VMOVDQA32_XMM_XMM_0 dc)
  · exact (congrFun FormName.run_VMOVDQA32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_0 dc).trans (form_VMOVDQA32_YMM_YMM_0 dc)
  · exact (congrFun FormName.run_VMOVDQA32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_0 dc).trans (form_VMOVDQA32_ZMM_ZMM_0 dc)
  · exact congrFun FormName.run_VMOVUPS_XMMf32_MASKmskw_XMMf32_AVX512_MASK_0 dc
  · exact congrFun FormName.run_VMOVUPS_YMMf32_MASKmskw_YMMf32_AVX512_MASK_0 dc
  · exact congrFun FormName.run_VMOVUPS_ZMMf32_MASKmskw_ZMMf32_AVX512_MASK_0 dc
  · exact congrFun FormName.run_VMOVAPS_XMMf32_MASKmskw_XMMf32_AVX512_MASK_0 dc
  · exact congrFun FormName.run_VMOVAPS_YMMf32_MASKmskw_YMMf32_AVX512_MASK_0 dc
  · exact congrFun FormName.run_VMOVAPS_ZMMf32_MASKmskw_ZMMf32_AVX512_MASK_0 dc
  · exact (congrFun FormName.run_VMOVDQA32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_0 dc).trans (form_VMOVDQA32_XMM_XMM_0 dc)
  · exact (congrFun FormName.run_VMOVDQA32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_0 dc).trans (form_VMOVDQA32_YMM_YMM_0 dc)
  · exact (congrFun FormName.run_VMOVDQA32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_0 dc).trans (form_VMOVDQA32_ZMM_ZMM_0 dc)
  · exact (congrFun FormName.run_VMOVDQU32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_0 dc).trans (form_VMOVDQU32_XMM_XMM_0 dc)
  · exact (congrFun FormName.run_VMOVDQU32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_0 dc).trans (form_VMOVDQU32_YMM_YMM_0 dc)
  · exact (congrFun FormName.run_VMOVDQU32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_0 dc).trans (form_VMOVDQU32_ZMM_ZMM_0 dc)

theorem ECopy.run_rrStore (c : ECopy) (aw : AvxWidth) (dc : Decode) : FormName.run (c.f aw).rrStore dc =
    evexMovRR aw (Calculate_RM dc.mod dc.rm dc.context) ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) dc c.np := by
  cases c <;> cases aw
  · exact (congrFun FormName.run_VMOVDQU32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_1 dc).trans (form_VMOVDQU32_XMM_XMM_1 dc)
  · exact (congrFun FormName.run_VMOVDQU32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_1 dc).trans (form_VMOVDQU32_YMM_YMM_1 dc)
  · exact (congrFun FormName.run_VMOVDQU32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_1 dc).trans (form_VMOVDQU32_ZMM_ZMM_1 dc)
  · exact (congrFun FormName.run_VMOVDQA32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_1 dc).trans (form_VMOVDQA32_XMM_XMM_1 dc)
  · exact (congrFun FormName.run_VMOVDQA32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_1 dc).trans (form_VMOVDQA32_YMM_YMM_1 dc)
  · exact (congrFun FormName.run_VMOVDQA32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_1 dc).trans (form_VMOVDQA32_ZMM_ZMM_1 dc)
  · exact congrFun FormName.run_VMOVUPS_XMMf32_MASKmskw_XMMf32_AVX512_MASK_1 dc
  · exact congrFun FormName.run_VMOVUPS_YMMf32_MASKmskw_YMMf32_AVX512_MASK_1 dc
  · exact congrFun FormName.run_VMOVUPS_ZMMf32_MASKmskw_ZMMf32_AVX512_MASK_1 dc
  · exact congrFun FormName.run_VMOVAPS_XMMf32_MASKmskw_XMMf32_AVX512_MASK_1 dc
  · exact congrFun FormName.run_VMOVAPS_YMMf32_MASKmskw_YMMf32_AVX512_MASK_1 dc
  · exact congrFun FormName.run_VMOVAPS_ZMMf32_MASKmskw_ZMMf32_AVX512_MASK_1 dc
  · exact (congrFun FormName.run_VMOVDQA32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_1 dc).trans (form_VMOVDQA32_XMM_XMM_1 dc)
  · exact (congrFun FormName.run_VMOVDQA32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_1 dc).trans (form_VMOVDQA32_YMM_YMM_1 dc)
  · exact (congrFun FormName.run_VMOVDQA32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_1 dc).trans (form_VMOVDQA32_ZMM_ZMM_1 dc)
  · exact (congrFun FormName.run_VMOVDQU32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_1 dc).trans (form_VMOVDQU32_XMM_XMM_1 dc)
  · exact (congrFun FormName.run_VMOVDQU32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_1 dc).trans (form_VMOVDQU32_YMM_YMM_1 dc)
  · exact (congrFun FormName.run_VMOVDQU32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_1 dc).trans (form_VMOVDQU32_ZMM_ZMM_1 dc)

/-- The `vmovaps` forms (`np`) have no mandatory prefix: `EVEX.pp = 00`. -/
theorem ECopy.pp_np (c : ECopy) (aw : AvxWidth) (hn : c.np = true) :
    ppOf (c.f aw).rrLoad.encoding.mandatoryPrefix = 0 ∧ ppOf (c.f aw).rrStore.encoding.mandatoryPrefix = 0 ∧
      ppOf (c.f aw).load.encoding.mandatoryPrefix = 0 ∧ ppOf (c.f aw).store.encoding.mandatoryPrefix = 0 := by
  cases c <;> simp only [ECopy.np, Bool.false_eq_true] at hn <;> cases aw <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem ecopy_feature (c : ECopy) {a : Width} {aw : AvxWidth} (dst : AvxDst aw) (src : AvxRegOrMem aw) :
    ∀ F : Features, (Instr.avx a aw (c.op dst src)).features ≤ F → ∀ σ, Inv σ F → VexOn σ :=
  vex_feature _ (by cases c <;> rfl)

/-- Kraken's EVEX move between registers. -/
theorem interp_ecopy_rr [Labels] (c : ECopy) {aw : AvxWidth} (d s : AvxReg aw) (st : MachineData)
    (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (c.op (.avx d) (.avx s))) st p).All post ↔
      post ⟨st.setAvxReg d (st.zmms.get s), p.upper⟩ := by
  cases c <;> exact Iff.rfl

/-- Kraken's register write of a register's value, at any width: the low `aw` bits, zero-extended. -/
theorem zmms_set_get (aw : AvxWidth) (d s : AvxReg aw) (z : RegZmms) :
    (z.set d (z.get s)).get512 d.base = ((z.get512 s.base).setWidth aw.bits).setWidth 512 ∧
      ∀ q, q ≠ d.base → (z.set d (z.get s)).get512 q = z.get512 q := by
  cases aw <;> cases d <;> cases s <;> refine ⟨?_, fun q hq => ?_⟩
  all_goals first
    | (simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
    | (simp only [RegZmms.set, RegZmms.get, AvxReg.base, RegZmms.get512_set512, BitVec.take, ite_true]
       apply BitVec.eq_of_getLsbD_eq; intro i hi; simp)

/-- Kraken's `vmovdqu32`/`vmovdqa32` between registers matches Intel's spec in both encodings, for
all 32 registers at every vector length: both copy the source and clear the destination above the
vector length. -/
theorem ecopy_rr_matches (c : ECopy) (aw : AvxWidth) (d s : AvxReg aw) (h : c.Evex (.avx d) (.avx s)) :
    MatchesSDM (.avx .W64 aw (c.op (.avx d) (.avx s))) := by
  obtain ⟨f0, f1⟩ := c.forms_rr aw
  refine matches_of_stepEvex _ _ (ecopy_feature c _ _)
    (fun p choice e he => (encode_evex_rr c.f aw d s _ choice _ e (c.rows_eq _ _ _ h) f0 f1 he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hlen, hl, hvv, hW, hX, hf⟩ := encode_evex_rr c.f aw d s _ choice _ e (c.rows_eq _ _ _ h) f0 f1 he
  obtain ⟨_, hfits, -⟩ := hl
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hd := RegMm.num_lt32 d.base
  have hs := RegMm.num_lt32 s.base
  obtain ⟨hV, hk⟩ := zmms_set_get aw d s s₀.zmms
  rw [← hrel.zmm] at hV
  have hr := vex_rel d (s₀.zmms.get s) s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ =
      .ok ((), vexPost d.base (((σ.zmm s.base.fin).setWidth aw.bits).setWidth 512) σ p.upper.toBitVec) := by
    have hv16 : e.evexF.vvvv % 16 = 0 := by rw [hvv]
    have hv1 : e.evexF.vvvv / 16 = 0 := by rw [hvv]
    rcases hf with ⟨hf, hrm, hR, hB⟩ | ⟨hf, hrm, hR, hB⟩ <;>
      simp only [Sdm.runAtE, hf, ECopy.run_rrLoad, ECopy.run_rrStore]
    · refine evexMovRR_run aw d.base s.base σ hinv hv _ _ _ ?_ ?_ rfl ?_ ?_ rfl rfl ?_ rfl _ (by rw [← hu]; rfl) c.np
        (fun hn => by simp only [Enc.decodeE, ctxE, hfits.pp, hf]; rw [(c.pp_np aw hn).1])
      · simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]
      · simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hs (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned]
      · simp only [Enc.decodeE, ctxE, hv16]
      · simp only [Enc.decodeE, ctxE, hv1]
      · simp only [Enc.decodeE, ctxE, hW]; rfl
    · refine evexMovRR_run aw d.base s.base σ hinv hv _ _ _ ?_ ?_ rfl ?_ ?_ rfl rfl ?_ rfl _ (by rw [← hu]; rfl) c.np
        (fun hn => by simp only [Enc.decodeE, ctxE, hfits.pp, hf]; rw [(c.pp_np aw hn).2.1])
      · simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hd (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned]
      · simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]
      · simp only [Enc.decodeE, ctxE, hv16]
      · simp only [Enc.decodeE, ctxE, hv1]
      · simp only [Enc.decodeE, ctxE, hW]; rfl
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_ecopy_rr c d s s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ =>
    ((), vexPost d.base (((σ.zmm s.base.fin).setWidth aw.bits).setWidth 512) σ p.upper.toBitVec)

/-- The EVEX move forms from memory (`vmovdqu32`, and with `align` `vmovdqa32`'s alignment check),
writing register `dst`. -/
def evexMovLoad (aw : AvxWidth) (align : Bool) (dst : Bits) (d : Decode) (np : Bool := false) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (aw.bytes : Int) d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if evexMovChk np d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_1 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  if align then
    if (Logic.not (Isa.Is_Zero k)) then
      if (Logic.not (← Is_Linear_Aligned segment effective_address (aw.bits : Int))) then
        Report_General_Protection_Exception (Isa.Zero (32 : Int))
      else
        pure ()
    else
      pure ()
  let src := (← Masked_Vector_Mem_Read (aw.bits : Int) 32 (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) k segment effective_address (fault_suppression := true))
  Next_IP_write next_ip0
  let result := (← Instr_MOVU_m 32 (aw.bits : Int) old k src d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The EVEX move forms to memory, reading register `srcR`. -/
def evexMovStore (aw : AvxWidth) (align : Bool) (srcR : Bits) (d : Decode) (np : Bool := false) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (aw.bytes : Int) d.ip)
  let old := (Isa.Zero (aw.bits : Int))
  let k := (← Read_Mask d.context.evex_aaa)
  let src := (← rdW aw srcR)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if evexMovChk np d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_1 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write next_ip0
  let result := (← Instr_MOVU_m 32 (aw.bits : Int) old k src d.context d.mod)
  if align then
    if (Logic.not (Isa.Is_Zero k)) then
      if (Logic.not (← Is_Linear_Aligned segment effective_address (aw.bits : Int))) then
        Report_General_Protection_Exception (Isa.Zero (32 : Int))
      else
        pure ()
    else
      pure ()
  Masked_Vector_Mem_Write (aw.bits : Int) 32 k segment effective_address result (fault_suppression := true)

theorem form_VMOVDQU32_XMM_MEM (d : Decode) : Form.VMOVDQU32_XMMu32_MASKmskw_MEMu32_AVX512_MASK d =
    evexMovLoad .W128 false ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl
theorem form_VMOVDQU32_MEM_XMM (d : Decode) : Form.VMOVDQU32_MEMu32_MASKmskw_XMMu32_AVX512_MASK d =
    evexMovStore .W128 false ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem form_VMOVDQU32_YMM_MEM (d : Decode) : Form.VMOVDQU32_YMMu32_MASKmskw_MEMu32_AVX512_MASK d =
    evexMovLoad .W256 false ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl
theorem form_VMOVDQU32_MEM_YMM (d : Decode) : Form.VMOVDQU32_MEMu32_MASKmskw_YMMu32_AVX512_MASK d =
    evexMovStore .W256 false ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem form_VMOVDQU32_ZMM_MEM (d : Decode) : Form.VMOVDQU32_ZMMu32_MASKmskw_MEMu32_AVX512_MASK d =
    evexMovLoad .W512 false ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl
theorem form_VMOVDQU32_MEM_ZMM (d : Decode) : Form.VMOVDQU32_MEMu32_MASKmskw_ZMMu32_AVX512_MASK d =
    evexMovStore .W512 false ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem form_VMOVDQA32_XMM_MEM (d : Decode) : Form.VMOVDQA32_XMMu32_MASKmskw_MEMu32_AVX512_MASK d =
    evexMovLoad .W128 true ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl
theorem form_VMOVDQA32_MEM_XMM (d : Decode) : Form.VMOVDQA32_MEMu32_MASKmskw_XMMu32_AVX512_MASK d =
    evexMovStore .W128 true ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem form_VMOVDQA32_YMM_MEM (d : Decode) : Form.VMOVDQA32_YMMu32_MASKmskw_MEMu32_AVX512_MASK d =
    evexMovLoad .W256 true ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl
theorem form_VMOVDQA32_MEM_YMM (d : Decode) : Form.VMOVDQA32_MEMu32_MASKmskw_YMMu32_AVX512_MASK d =
    evexMovStore .W256 true ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem form_VMOVDQA32_ZMM_MEM (d : Decode) : Form.VMOVDQA32_ZMMu32_MASKmskw_MEMu32_AVX512_MASK d =
    evexMovLoad .W512 true ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl
theorem form_VMOVDQA32_MEM_ZMM (d : Decode) : Form.VMOVDQA32_MEMu32_MASKmskw_ZMMu32_AVX512_MASK d =
    evexMovStore .W512 true ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

/-- `vmovdqa32`'s alignment check under the all-ones mask (nothing for `vmovdqu32`). -/
def evexAlign (align : Bool) (aw : AvxWidth) (seg : Segment) (addr : BitVec 64) : M Unit :=
  if align then do
    if (Logic.not (← Is_Linear_Aligned seg ⟨64, addr⟩ (aw.bits : Int))) then
      Report_General_Protection_Exception (Isa.Zero (32 : Int))
    else
      pure ()
  else
    pure ()

/-- What an EVEX load does after the memory read of `v`. -/
def evexLoadTail (aw : AvxWidth) (dst old : Bits) (dc : Decode) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_MOVU_m 32 (aw.bits : Int) old (Isa.All_Ones 64) v dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem is_zero_ones : Isa.Is_Zero (Isa.All_Ones 64) = false := by decide

/-- The spec's EVEX load, up to the alignment check and the memory read. -/
theorem evexMovLoad_step (aw : AvxWidth) (align : Bool) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width}
    (has : dc.address_size = a.bits)
    (hb : dc.context.evex_b = Isa.bv 1 0) (hvv : dc.context.vvvv = Isa.bv 4 0) (hv4 : dc.context.evex_v4 = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 0) (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) a dc.context md rm ip nip nip addr u)
    (np : Bool) (hpp : np = true → dc.context.vex_pp = Isa.bv 2 0) :
    ∃ seg : Segment, NullData seg ∧
      (step (evexMovLoad aw align dst dc np)).run σ =
        ((evexAlign align aw seg addr).run (resetStep σ)).bind fun r =>
          ((Masked_Vector_Mem_Read (aw.bits : Int) 32 false (Isa.All_Ones 64) seg ⟨64, addr⟩ true).run r.2).bind
            fun r => (evexLoadTail aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hb1 : IsaEq.eq dc.context.evex_b (Isa.bv 1 1) = false := by rw [hb]; decide
  simp only [step, evexMovLoad, has, hmod, hrm, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ d dst hd, haaa, Read_Mask_zero, evexMovChk_false np _ hb hvv hv4 hpp,
    hb1]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_1_run _ _ hw,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, evexLoadTail, evexAlign,
    is_zero_ones, Logic.not_bool, Bool.not_false, ite_true]
  cases align
  · simp only [Bool.false_eq_true, ite_false, run_pure, Outcome.bind, run_bind, Outcome.bind_assoc]
    rfl
  · simp only [ite_true, run_bind, Outcome.bind_assoc]
    congr 1; funext r
    rcases r with ⟨b, τ⟩
    cases b <;> simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, run_bind,
      run_pure, Outcome.bind, Outcome.bind_assoc] <;> rfl

/-- The number of 32-bit elements of an `aw`-bit vector. -/
def _root_.Kraken.X64.AvxWidth.elems : AvxWidth → Nat | .W128 => 4 | .W256 => 8 | .W512 => 16

theorem _root_.Kraken.X64.AvxWidth.elems_cases (aw : AvxWidth) : aw.elems = 4 ∨ aw.elems = 8 ∨ aw.elems = 16 := by
  cases aw <;> simp [AvxWidth.elems]

theorem _root_.Kraken.X64.AvxWidth.bits_elems (aw : AvxWidth) : aw.bits = 8 * (4 * aw.elems) := by cases aw <;> rfl
theorem _root_.Kraken.X64.AvxWidth.bytes_elems (aw : AvxWidth) : aw.bytes = 4 * aw.elems := by cases aw <;> rfl
theorem _root_.Kraken.X64.AvxWidth.bits_int (aw : AvxWidth) : (aw.bits : Int) = ((4 * aw.elems : Nat) : Int) * 8 := by cases aw <;> rfl
theorem _root_.Kraken.X64.AvxWidth.bits_int' (aw : AvxWidth) : (aw.bits : Int) = ((aw.bytes : Nat) : Int) * 8 := by cases aw <;> rfl

/-- `vmovdqa32`'s alignment check passes on an aligned address (and `vmovdqu32` has none). -/
theorem evexAlign_det (align : Bool) (aw : AvxWidth) (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg)
    (addr : BitVec 64) (hal : align = true → addr.toNat % aw.bytes = 0) :
    ((evexAlign align aw seg addr).run σ).Det ((), σ) := by
  cases align
  · exact Outcome.det_of_eq rfl
  · simp only [evexAlign, ite_true, run_bind, aw.bits_int']
    refine (Is_Linear_Aligned_run σ h seg hseg addr aw.bytes (by cases aw <;> simp)).bind_det ?_
    simp only [hal rfl, decide_true, Bool.not_true, Logic.not_bool, Bool.false_eq_true, ite_false]
    exact Outcome.det_of_eq rfl

/-- `vmovdqa32`'s alignment check faults on a misaligned address. -/
theorem evexAlign_fault (aw : AvxWidth) (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg)
    (addr : BitVec 64) (hal : ¬ addr.toNat % aw.bytes = 0) (P : Unit × St → Prop) :
    ¬ ((evexAlign true aw seg addr).run σ).All P := by
  simp only [evexAlign, ite_true, run_bind, aw.bits_int']
  rw [(Is_Linear_Aligned_run σ h seg hseg addr aw.bytes (by cases aw <;> simp)).bind]
  simp only [hal, decide_false, Bool.not_false, Logic.not_bool, ite_true]
  exact id

/-- The rest of an EVEX load after reading `v`: the destination gets `v`, cleared above. -/
theorem evexLoadTail_run (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (old : Bits) (dc : Decode) (nip : BitVec 64) (v : BitVec aw.bits) :
    (evexLoadTail aw dst old dc nip ⟨aw.bits, v⟩).run (resetStep σ) = .ok ((), vexPost d (v.setWidth 512) σ nip) := by
  simp only [evexLoadTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_MOVU_m_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- An EVEX load where Kraken's load succeeds (and, for `vmovdqa32`, the address is aligned). -/
theorem evexMovLoad_det (aw : AvxWidth) (align : Bool) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (st : MachineState) (hrel : Rel st σ) (dc : Decode) (dst : Bits) (hd : Isa.Unsigned dst = (d.num : Int))
    (seg : Segment) (hseg : NullData seg) (addr nip : BitVec 64) (i : Int)
    (hi : Mem.loadInt st.data.dmem addr aw.bytes = some i) (hal : align = true → addr.toNat % aw.bytes = 0) :
    (((evexAlign align aw seg addr).run (resetStep σ)).bind fun r =>
      ((Masked_Vector_Mem_Read (aw.bits : Int) 32 false (Isa.All_Ones 64) seg ⟨64, addr⟩ true).run r.2).bind
        fun r => (evexLoadTail aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩ dc nip r.1).run r.2).Det
      ((), vexPost d ((BitVec.ofInt aw.bits i).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  refine (evexAlign_det align aw _ hτ seg hseg addr hal).bind_det ?_
  have hm : ((Masked_Vector_Mem_Read (aw.bits : Int) 32 false (Isa.All_Ones 64) seg ⟨64, addr⟩ true).run
      (resetStep σ)).Det (⟨aw.bits, BitVec.ofInt aw.bits i⟩, resetStep σ) := by
    have hm := Masked_Vector_Mem_Read_det_rel st _ hτ (Rel_resetStep _ _ hrel) seg hseg addr aw.elems
      aw.elems_cases i (by rw [← aw.bytes_elems]; exact hi)
    rw [← aw.bits_int] at hm
    cases aw <;> exact hm
  exact hm.bind_det (Outcome.det_of_eq (evexLoadTail_run aw d σ h hv dst hd _ dc nip (BitVec.ofInt aw.bits i)))

/-- An EVEX load faults where Kraken's load fails or, for `vmovdqa32`, the address is misaligned. -/
theorem evexMovLoad_fault (aw : AvxWidth) (align : Bool) (σ : St) (h : Inv σ) (st : MachineState)
    (hrel : Rel st σ) (seg : Segment) (hseg : NullData seg) (addr : BitVec 64)
    (hq : ¬ ((align = true → addr.toNat % aw.bytes = 0) ∧ ∃ i, Mem.loadInt st.data.dmem addr aw.bytes = some i))
    (f : Bits × St → Outcome (Unit × St)) (P : Unit × St → Prop) :
    ¬ (((evexAlign align aw seg addr).run (resetStep σ)).bind fun r =>
      ((Masked_Vector_Mem_Read (aw.bits : Int) 32 false (Isa.All_Ones 64) seg ⟨64, addr⟩ true).run r.2).bind f).All P := by
  have hτ := Inv_resetStep σ h
  by_cases hal : align = true → addr.toNat % aw.bytes = 0
  · rw [(evexAlign_det align aw _ hτ seg hseg addr hal).bind, Outcome.All_bind]
    have hl : Mem.loadInt st.data.dmem addr (4 * aw.elems) = none := by
      rw [← aw.bytes_elems]
      cases hh : Mem.loadInt st.data.dmem addr aw.bytes with
      | none => rfl
      | some i => exact absurd ⟨hal, i, hh⟩ hq
    have := Masked_Vector_Mem_Read_fault_rel st _ hτ (Rel_resetStep _ _ hrel) seg hseg addr aw.elems aw.elems_cases hl
    rw [← aw.bits_int] at this
    exact this _
  · have ha : align = true := by cases align <;> simp_all
    have hn : ¬ addr.toNat % aw.bytes = 0 := fun h0 => hal fun _ => h0
    subst ha
    rw [Outcome.All_bind]
    exact evexAlign_fault aw _ hτ seg hseg addr hn _

/-- The spec's EVEX store, up to the alignment check and the memory write. -/
theorem evexMovStore_step (aw : AvxWidth) (align : Bool) (sr : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (srcR : Bits) (hs : Isa.Unsigned srcR = (sr.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width}
    (has : dc.address_size = a.bits)
    (hb : dc.context.evex_b = Isa.bv 1 0) (hvv : dc.context.vvvv = Isa.bv 4 0) (hv4 : dc.context.evex_v4 = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 0)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) a dc.context md rm ip nip nip addr u)
    (np : Bool) (hpp : np = true → dc.context.vex_pp = Isa.bv 2 0) :
    ∃ seg : Segment, NullData seg ∧
      (step (evexMovStore aw align srcR dc np)).run σ =
        ((evexAlign align aw seg addr).run (popStart σ nip)).bind fun r =>
          ((Masked_Vector_Mem_Write (aw.bits : Int) 32 (Isa.All_Ones 64) seg ⟨64, addr⟩
            ⟨aw.bits, (σ.zmm sr.fin).setWidth aw.bits⟩ true).run r.2).bind
            fun r => (do unless (← Branch_Taken) do RIP_write (← Next_IP) : M Unit).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, evexMovStore, has, hmod, hrm, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ sr srcR hs, haaa, Read_Mask_zero, evexMovChk_false np _ hb hvv hv4 hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_1_run _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOVU_m_aw,
    is_zero_ones, Logic.not_bool, Bool.not_false, ite_true]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl]
  cases align
  · simp only [evexAlign, Bool.false_eq_true, ite_false, run_pure, Outcome.bind]
    rfl
  · simp only [evexAlign, ite_true, run_bind, Outcome.bind_assoc]
    congr 1; funext r
    rcases r with ⟨b, τ⟩
    cases b <;> simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, run_bind,
      Outcome.bind_assoc] <;> rfl

/-- The spec's state after an EVEX store of `v` at `A`, ending at `nip`. -/
def evexStorePost (aw : AvxWidth) (A : BitVec 64) (v : BitVec aw.bits) (σ : St) (nip : BitVec 64) : St :=
  { σ with
    mem := σ.mem.storeBytes A (wbytes aw.bytes v)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- An EVEX store where Kraken's load succeeds (and, for `vmovdqa32`, the address is aligned). -/
theorem evexMovStore_det (aw : AvxWidth) (align : Bool) (σ : St) (h : Inv σ) (st : MachineState) (hrel : Rel st σ)
    (seg : Segment) (hseg : NullData seg) (addr nip : BitVec 64) (j : Int)
    (hj : Mem.loadInt st.data.dmem addr aw.bytes = some j) (hal : align = true → addr.toNat % aw.bytes = 0)
    (v : BitVec aw.bits) :
    (((evexAlign align aw seg addr).run (popStart σ nip)).bind fun r =>
      ((Masked_Vector_Mem_Write (aw.bits : Int) 32 (Isa.All_Ones 64) seg ⟨64, addr⟩ ⟨aw.bits, v⟩ true).run r.2).bind
        fun r => (do unless (← Branch_Taken) do RIP_write (← Next_IP) : M Unit).run r.2).Det
      ((), evexStorePost aw addr v σ nip) := by
  have hτ := popStart_inv σ nip h
  refine (evexAlign_det align aw _ hτ seg hseg addr hal).bind_det ?_
  have hr : Rel st (popStart σ nip) := { hrel with }
  cases aw
  · exact (Masked_Vector_Mem_Write_det_rel st _ hτ hr seg hseg addr 4 (by decide) j hj v).bind_det
      (Outcome.det_of_eq rfl)
  · exact (Masked_Vector_Mem_Write_det_rel st _ hτ hr seg hseg addr 8 (by decide) j hj v).bind_det
      (Outcome.det_of_eq rfl)
  · exact (Masked_Vector_Mem_Write_det_rel st _ hτ hr seg hseg addr 16 (by decide) j hj v).bind_det
      (Outcome.det_of_eq rfl)

/-- An EVEX store faults where Kraken's load fails or, for `vmovdqa32`, the address is misaligned. -/
theorem evexMovStore_fault (aw : AvxWidth) (align : Bool) (σ : St) (h : Inv σ) (st : MachineState)
    (hrel : Rel st σ) (seg : Segment) (hseg : NullData seg) (addr nip : BitVec 64)
    (hq : ¬ ((align = true → addr.toNat % aw.bytes = 0) ∧ ∃ j, Mem.loadInt st.data.dmem addr aw.bytes = some j))
    (v : BitVec aw.bits) (f : Unit × St → Outcome (Unit × St)) (P : Unit × St → Prop) :
    ¬ (((evexAlign align aw seg addr).run (popStart σ nip)).bind fun r =>
      ((Masked_Vector_Mem_Write (aw.bits : Int) 32 (Isa.All_Ones 64) seg ⟨64, addr⟩ ⟨aw.bits, v⟩ true).run r.2).bind
        f).All P := by
  have hτ := popStart_inv σ nip h
  have hr : Rel st (popStart σ nip) := { hrel with }
  by_cases hal : align = true → addr.toNat % aw.bytes = 0
  · rw [(evexAlign_det align aw _ hτ seg hseg addr hal).bind, Outcome.All_bind]
    have hl : Mem.loadInt st.data.dmem addr aw.bytes = none := by
      cases hh : Mem.loadInt st.data.dmem addr aw.bytes with
      | none => rfl
      | some j => exact absurd ⟨hal, j, hh⟩ hq
    cases aw
    · exact Masked_Vector_Mem_Write_fault_rel st _ hτ hr seg hseg addr 4 (by decide) hl v _
    · exact Masked_Vector_Mem_Write_fault_rel st _ hτ hr seg hseg addr 8 (by decide) hl v _
    · exact Masked_Vector_Mem_Write_fault_rel st _ hτ hr seg hseg addr 16 (by decide) hl v _
  · have ha : align = true := by cases align <;> simp_all
    have hn : ¬ addr.toNat % aw.bytes = 0 := fun h0 => hal fun _ => h0
    subst ha
    rw [Outcome.All_bind]
    exact evexAlign_fault aw _ hτ seg hseg addr hn _

/-- What `encode` gives for an instruction whose only row is EVEX form `f` with register `r` (any of
the 32) in `ModRM.reg` and memory operand `m`, with compressed displacement `f.encoding.disp8n`, in
`ModRM.r/m`. -/
theorem encode_evex_mem (f : FormName) (r : Nat) (hr : r < 32) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (i : Instr) (hrows : rows i val = [evexRow f 0 [.reg r false false, .evexMem f m]]) (hf : EvexMovForm f true)
    (he : encode i choice val = some e) :
    e.form = f ∧ EvexLayout e ∧ e.evexF.vvvv = 0 ∧ e.fields.rexW = false ∧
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
      Fields.finish, Fields.rex?, hf.w0] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨rfl, hl, rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, hb, _, rfl, by simp, ?_⟩
    simp [Fields.evexBytes]; omega


/-- `encode_evex_mem` for an instruction whose rows are the one EVEX row with a `67` if `a`. -/
theorem encode_evex_memA (f : FormName) (r : Nat) (hr : r < 32) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (i : Instr) (a : Bool)
    (hrows : ∀ q ∈ rows i val, q = (evexRow f 0 [.reg r false false, .evexMem f m]).withAsz a) (hf : EvexMovForm f true)
    (he : encode i choice val = some e) :
    e.form = f ∧ EvexLayoutA e ∧ e.fields.asz = a ∧ e.evexF.vvvv = 0 ∧ e.fields.rexW = false ∧
    ∃ wide md rm b x tail, memFieldsN val wide f.encoding.disp8n m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, r % 8, rm) ∧ e.fields.rexR = r / 8 ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨rw', hrw, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain rfl := hrows rw' hrw
  obtain ⟨hl, ha⟩ := evexRow_layoutA _ _ _ _ _ a e true hm hf.ok (by decide) (by simp [Place.okE, Place.evexMem, hr]) rfl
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
      Fields.finish, Fields.rex?, hf.w0] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨rfl, hl, ha, rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, hb, _, rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes] <;> omega

/-- `Effective_Address` reads none of the context fields an EVEX prefix sets besides `B` and `X`. -/
theorem Effective_Address_evexctx (c : Instruction_Context) (a rx o : Bool) (r3 r4 w v u pp z llrc ll b v4 aaa dfv scc : Bits)
    (os rp N : Int) (md rm : Bits) (ip : Bits) :
    Effective_Address 64 { c with
        evex_prefix_present := a, rex_r3 := r3, rex_r4 := r4, rex_w := w, vvvv := v, evex_u := u, vex_pp := pp,
        evex_z := z, evex_LLRC := llrc, vex_LL := ll, evex_b := b, evex_v4 := v4, evex_aaa := aaa,
        evex_dfv := dfv, evex_scc := scc, operand_size := os, osz_prefix_present := o, rep_prefix := rp,
        rex_prefix_present := rx } md rm N ip =
      Effective_Address 64 c md rm N ip := rfl

/-- The effective address of an EVEX encoding with a memory operand (`B` and `X` from the base and
index, so `rexB ≤ 1`) is the one `ea_mem_atN` computes with the legacy context. -/
theorem EAIs_evex (σ : St) (e : Enc) (v : EvexFields) (pc : BitVec 64) (ds : Segment) (apx : Bool) (N : Int)
    (md rm : Nat) (hb : e.fields.rexB ≤ 1) (ip nip upper addr : BitVec 64) (u : Bool)
    (h : EAIsN σ N (e.decode pc ds).context md rm ip nip upper addr u) :
    EAIsN σ N (e.decodeE v pc ds apx).context md rm ip nip upper addr u := by
  obtain ⟨ea, seg, r, hE, hs, hH⟩ := h
  refine ⟨ea, seg, r, ?_, hs, hH⟩
  have hX : e.fields.rexX + e.fields.rexB / 2 = e.fields.rexX := by omega
  have hB : e.fields.rexB % 2 = e.fields.rexB := by omega
  have hc : (e.decodeE v pc ds apx).context = { (e.decode pc ds).context with
      evex_prefix_present := true, rex_r3 := Isa.bv 1 (e.fields.rexR % 2), rex_r4 := Isa.bv 1 (e.fields.rexR / 2),
      rex_w := Isa.bv 1 e.fields.rexW.toNat, vvvv := Isa.bv 4 (v.vvvv % 16), evex_u := Isa.bv 1 1,
      vex_pp := Isa.bv 2 v.pp, evex_z := Isa.bv 1 0, evex_LLRC := Isa.bv 2 v.L, vex_LL := Isa.bv 2 v.L,
      evex_b := Isa.bv 1 0, evex_v4 := Isa.bv 1 (v.vvvv / 16), evex_aaa := Isa.bv 3 0,
      evex_dfv := if apx then Isa.bv 4 (15 - v.vvvv % 16) else Isa.bv 4 0,
      evex_scc := if apx then Isa.bv 4 (8 * (1 - v.vvvv / 16)) else Isa.bv 4 0,
      operand_size := (if e.fields.rexW then 64 else if v.pp = 1 then 16 else 32), osz_prefix_present := false,
      rep_prefix := 0, rex_prefix_present := false } := by
    simp only [Enc.decodeE, Enc.decode, ctxE, Enc.context, ctx0, hX, hB]
  rw [hc, Effective_Address_evexctx]
  exact hE

/-- Whether the move checks alignment (`vmovdqa32`). -/
def ECopy.align : ECopy → Bool | .dqu | .ups | .dqV => false | .dqa | .aps | .dqA => true

theorem ECopy.forms_mem (c : ECopy) (aw : AvxWidth) :
    EvexMovForm (c.f aw).load true ∧ EvexMovForm (c.f aw).store true ∧
      (c.f aw).load.encoding.disp8n = aw.bytes ∧ (c.f aw).store.encoding.disp8n = aw.bytes := by
  cases c <;> cases aw <;>
    exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, ⟨by decide, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem ECopy.run_load (c : ECopy) (aw : AvxWidth) (dc : Decode) : FormName.run (c.f aw).load dc =
    evexMovLoad aw c.align ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) dc c.np := by
  cases c <;> cases aw
  · exact (congrFun FormName.run_VMOVDQU32_XMMu32_MASKmskw_MEMu32_AVX512_MASK dc).trans (form_VMOVDQU32_XMM_MEM dc)
  · exact (congrFun FormName.run_VMOVDQU32_YMMu32_MASKmskw_MEMu32_AVX512_MASK dc).trans (form_VMOVDQU32_YMM_MEM dc)
  · exact (congrFun FormName.run_VMOVDQU32_ZMMu32_MASKmskw_MEMu32_AVX512_MASK dc).trans (form_VMOVDQU32_ZMM_MEM dc)
  · exact (congrFun FormName.run_VMOVDQA32_XMMu32_MASKmskw_MEMu32_AVX512_MASK dc).trans (form_VMOVDQA32_XMM_MEM dc)
  · exact (congrFun FormName.run_VMOVDQA32_YMMu32_MASKmskw_MEMu32_AVX512_MASK dc).trans (form_VMOVDQA32_YMM_MEM dc)
  · exact (congrFun FormName.run_VMOVDQA32_ZMMu32_MASKmskw_MEMu32_AVX512_MASK dc).trans (form_VMOVDQA32_ZMM_MEM dc)
  · exact congrFun FormName.run_VMOVUPS_XMMf32_MASKmskw_MEMf32_AVX512_MASK dc
  · exact congrFun FormName.run_VMOVUPS_YMMf32_MASKmskw_MEMf32_AVX512_MASK dc
  · exact congrFun FormName.run_VMOVUPS_ZMMf32_MASKmskw_MEMf32_AVX512_MASK dc
  · exact congrFun FormName.run_VMOVAPS_XMMf32_MASKmskw_MEMf32_AVX512_MASK dc
  · exact congrFun FormName.run_VMOVAPS_YMMf32_MASKmskw_MEMf32_AVX512_MASK dc
  · exact congrFun FormName.run_VMOVAPS_ZMMf32_MASKmskw_MEMf32_AVX512_MASK dc
  · exact (congrFun FormName.run_VMOVDQA32_XMMu32_MASKmskw_MEMu32_AVX512_MASK dc).trans (form_VMOVDQA32_XMM_MEM dc)
  · exact (congrFun FormName.run_VMOVDQA32_YMMu32_MASKmskw_MEMu32_AVX512_MASK dc).trans (form_VMOVDQA32_YMM_MEM dc)
  · exact (congrFun FormName.run_VMOVDQA32_ZMMu32_MASKmskw_MEMu32_AVX512_MASK dc).trans (form_VMOVDQA32_ZMM_MEM dc)
  · exact (congrFun FormName.run_VMOVDQU32_XMMu32_MASKmskw_MEMu32_AVX512_MASK dc).trans (form_VMOVDQU32_XMM_MEM dc)
  · exact (congrFun FormName.run_VMOVDQU32_YMMu32_MASKmskw_MEMu32_AVX512_MASK dc).trans (form_VMOVDQU32_YMM_MEM dc)
  · exact (congrFun FormName.run_VMOVDQU32_ZMMu32_MASKmskw_MEMu32_AVX512_MASK dc).trans (form_VMOVDQU32_ZMM_MEM dc)

theorem ECopy.run_store (c : ECopy) (aw : AvxWidth) (dc : Decode) : FormName.run (c.f aw).store dc =
    evexMovStore aw c.align ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) dc c.np := by
  cases c <;> cases aw
  · exact (congrFun FormName.run_VMOVDQU32_MEMu32_MASKmskw_XMMu32_AVX512_MASK dc).trans (form_VMOVDQU32_MEM_XMM dc)
  · exact (congrFun FormName.run_VMOVDQU32_MEMu32_MASKmskw_YMMu32_AVX512_MASK dc).trans (form_VMOVDQU32_MEM_YMM dc)
  · exact (congrFun FormName.run_VMOVDQU32_MEMu32_MASKmskw_ZMMu32_AVX512_MASK dc).trans (form_VMOVDQU32_MEM_ZMM dc)
  · exact (congrFun FormName.run_VMOVDQA32_MEMu32_MASKmskw_XMMu32_AVX512_MASK dc).trans (form_VMOVDQA32_MEM_XMM dc)
  · exact (congrFun FormName.run_VMOVDQA32_MEMu32_MASKmskw_YMMu32_AVX512_MASK dc).trans (form_VMOVDQA32_MEM_YMM dc)
  · exact (congrFun FormName.run_VMOVDQA32_MEMu32_MASKmskw_ZMMu32_AVX512_MASK dc).trans (form_VMOVDQA32_MEM_ZMM dc)
  · exact congrFun FormName.run_VMOVUPS_MEMf32_MASKmskw_XMMf32_AVX512_MASK dc
  · exact congrFun FormName.run_VMOVUPS_MEMf32_MASKmskw_YMMf32_AVX512_MASK dc
  · exact congrFun FormName.run_VMOVUPS_MEMf32_MASKmskw_ZMMf32_AVX512_MASK dc
  · exact congrFun FormName.run_VMOVAPS_MEMf32_MASKmskw_XMMf32_AVX512_MASK dc
  · exact congrFun FormName.run_VMOVAPS_MEMf32_MASKmskw_YMMf32_AVX512_MASK dc
  · exact congrFun FormName.run_VMOVAPS_MEMf32_MASKmskw_ZMMf32_AVX512_MASK dc
  · exact (congrFun FormName.run_VMOVDQA32_MEMu32_MASKmskw_XMMu32_AVX512_MASK dc).trans (form_VMOVDQA32_MEM_XMM dc)
  · exact (congrFun FormName.run_VMOVDQA32_MEMu32_MASKmskw_YMMu32_AVX512_MASK dc).trans (form_VMOVDQA32_MEM_YMM dc)
  · exact (congrFun FormName.run_VMOVDQA32_MEMu32_MASKmskw_ZMMu32_AVX512_MASK dc).trans (form_VMOVDQA32_MEM_ZMM dc)
  · exact (congrFun FormName.run_VMOVDQU32_MEMu32_MASKmskw_XMMu32_AVX512_MASK dc).trans (form_VMOVDQU32_MEM_XMM dc)
  · exact (congrFun FormName.run_VMOVDQU32_MEMu32_MASKmskw_YMMu32_AVX512_MASK dc).trans (form_VMOVDQU32_MEM_YMM dc)
  · exact (congrFun FormName.run_VMOVDQU32_MEMu32_MASKmskw_ZMMu32_AVX512_MASK dc).trans (form_VMOVDQU32_MEM_ZMM dc)

/-- Kraken's EVEX move from memory: the load must succeed, and for `vmovdqa32` the address must be
aligned to the vector size. -/
theorem interp_ecopy_load [Labels] (c : ECopy) (a : Width) {aw : AvxWidth} (d : AvxReg aw) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx a aw (c.op (.avx d) (.mem m))) st p).All post ↔
      (c.align = true → (memAddrA a st.regs.get64 p.upper.toBitVec m dp).toNat % aw.bytes = 0) ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d (BitVec.ofInt aw.bits i), p.upper⟩ := by
  cases c <;>
  simp only [ECopy.op, ECopy.align, Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, Kraken.Effects.All] <;>
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.true_and, Bool.false_eq_true, ite_false, isAligned]
  · rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
    | none => simp [Kraken.Effects.All]
    | some i => simp; rfl
  · by_cases hal : (memAddrA a st.regs.get64 p.upper.toBitVec m dp).toNat % aw.bytes = 0
    · simp only [hal, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [Kraken.Effects.All_require_read_access]
      cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
      | none => simp [Kraken.Effects.All]
      | some i => simp; rfl
    · simp [hal, Kraken.Effects.All]
  · rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
    | none => simp [Kraken.Effects.All]
    | some i => simp; rfl
  · by_cases hal : (memAddrA a st.regs.get64 p.upper.toBitVec m dp).toNat % aw.bytes = 0
    · simp only [hal, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [Kraken.Effects.All_require_read_access]
      cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
      | none => simp [Kraken.Effects.All]
      | some i => simp; rfl
    · simp [hal, Kraken.Effects.All]
  · by_cases hal : (memAddrA a st.regs.get64 p.upper.toBitVec m dp).toNat % aw.bytes = 0
    · simp only [hal, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [Kraken.Effects.All_require_read_access]
      cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
      | none => simp [Kraken.Effects.All]
      | some i => simp; rfl
    · simp [hal, Kraken.Effects.All]
  · rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
    | none => simp [Kraken.Effects.All]
    | some i => simp; rfl

/-- Kraken's EVEX move to memory: the store's address must be loadable, and for `vmovdqa32`
aligned to the vector size. -/
theorem interp_ecopy_store [Labels] (c : ECopy) (a : Width) {aw : AvxWidth} (m : AddrExpr) (s : AvxReg aw) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx a aw (c.op (.mem m) (.avx s))) st p).All post ↔
      ((c.align = true → (memAddrA a st.regs.get64 p.upper.toBitVec m dp).toNat % aw.bytes = 0) ∧
        ∃ j, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some j) ∧
        post ⟨{ st with
          dmem := Mem.storeInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes (st.zmms.get s).toInt },
          p.upper⟩ := by
  cases c <;>
  simp only [ECopy.op, ECopy.align, Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, Kraken.Effects.All] <;>
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.storeAvx_eq, Bool.false_and,
    Bool.true_and, Bool.false_eq_true, ite_false, isAligned]
  · rw [Kraken.Effects.All_require_write_access]
    cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
    | none => simp [Kraken.Effects.All]
    | some i => simp; rfl
  · by_cases hal : (memAddrA a st.regs.get64 p.upper.toBitVec m dp).toNat % aw.bytes = 0
    · simp only [hal, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [Kraken.Effects.All_require_write_access]
      cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
      | none => simp [Kraken.Effects.All]
      | some i => simp; rfl
    · simp [hal, Kraken.Effects.All]
  · rw [Kraken.Effects.All_require_write_access]
    cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
    | none => simp [Kraken.Effects.All]
    | some i => simp; rfl
  · by_cases hal : (memAddrA a st.regs.get64 p.upper.toBitVec m dp).toNat % aw.bytes = 0
    · simp only [hal, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [Kraken.Effects.All_require_write_access]
      cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
      | none => simp [Kraken.Effects.All]
      | some i => simp; rfl
    · simp [hal, Kraken.Effects.All]
  · by_cases hal : (memAddrA a st.regs.get64 p.upper.toBitVec m dp).toNat % aw.bytes = 0
    · simp only [hal, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [Kraken.Effects.All_require_write_access]
      cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
      | none => simp [Kraken.Effects.All]
      | some i => simp; rfl
    · simp [hal, Kraken.Effects.All]
  · rw [Kraken.Effects.All_require_write_access]
    cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
    | none => simp [Kraken.Effects.All]
    | some i => simp; rfl

theorem ECopy.rows_load (c : ECopy) (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (val : Val)
    (h : c.Evex (.avx d) (.mem m)) :
    rows (.avx .W64 aw (c.op (.avx d) (.mem m))) val =
      [evexRow (c.f aw).load 0 [.reg d.base.num false false, .evexMem (c.f aw).load m]] := by
  rw [c.rows_eq _ _ _ h]; rfl

theorem ECopy.rows_store (c : ECopy) (aw : AvxWidth) (m : AddrExpr) (s : AvxReg aw) (val : Val)
    (h : c.Evex (.mem m) (.avx s)) :
    rows (.avx .W64 aw (c.op (.mem m) (.avx s))) val =
      [evexRow (c.f aw).store 0 [.reg s.base.num false false, .evexMem (c.f aw).store m]] := by
  rw [c.rows_eq _ _ _ h]; rfl


/-- The rows of the EVEX moves at a 32-bit address size: those at 64 bits with a `67` (`rows32`). -/
theorem ECopy.rows32 (c : ECopy) {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w) (val : Val) :
    rows (.avx .W32 w (c.op dst src)) val =
      KrakenSDM.Spec.rows32 (avxMem? dst src) (rows (.avx .W64 w (c.op dst src)) val) := by
  cases c <;> rfl

theorem ECopy.rows_loadA (c : ECopy) {a : Width} (haw : AddrW a) (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr)
    (val : Val) (h : c.Evex (.avx d) (.mem m)) :
    ∀ q ∈ rows (.avx a aw (c.op (.avx d) (.mem m))) val,
      q = (evexRow (c.f aw).load 0 [.reg d.base.num false false, .evexMem (c.f aw).load m]).withAsz (a == .W32) := by
  intro q hq
  rcases haw with rfl | rfl
  · rw [ECopy.rows32, c.rows_load aw d m val h] at hq; unfold KrakenSDM.Spec.rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [c.rows_load aw d m val h, List.mem_singleton] at hq; exact hq

theorem ECopy.rows_storeA (c : ECopy) {a : Width} (haw : AddrW a) (aw : AvxWidth) (m : AddrExpr) (s : AvxReg aw)
    (val : Val) (h : c.Evex (.mem m) (.avx s)) :
    ∀ q ∈ rows (.avx a aw (c.op (.mem m) (.avx s))) val,
      q = (evexRow (c.f aw).store 0 [.reg s.base.num false false, .evexMem (c.f aw).store m]).withAsz (a == .W32) := by
  intro q hq
  rcases haw with rfl | rfl
  · rw [ECopy.rows32, c.rows_store aw m s val h] at hq; unfold KrakenSDM.Spec.rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [c.rows_store aw m s val h, List.mem_singleton] at hq; exact hq

/-- Kraken's register write of `v` at any width: zero-extended. -/
theorem zmms_set (aw : AvxWidth) (d : AvxReg aw) (v : BitVec aw.bits) (z : RegZmms) :
    (z.set d v).get512 d.base = v.setWidth 512 ∧ ∀ q, q ≠ d.base → (z.set d v).get512 q = z.get512 q := by
  cases aw <;> cases d <;> refine ⟨?_, fun q hq => ?_⟩
  all_goals first
    | (simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
    | simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512]

/-- Kraken's `vmovdqu32`/`vmovdqa32` from memory matches Intel's spec, for all 32 registers, every
vector length and every memory operand in scope: both fault when the vector is not mapped, and
`vmovdqa32` also when the address is misaligned (#GP); otherwise both load the vector and clear the
destination above it. -/
theorem ecopy_load_matchesA (c : ECopy) {a : Width} (haw : AddrW a) (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (h : c.Evex (.avx d) (.mem m)) :
    MatchesSDM (.avx a aw (c.op (.avx d) (.mem m))) := by
  obtain ⟨fl, -, hnl, -⟩ := c.forms_mem aw
  have hd32 := RegMm.num_lt32 d.base
  refine matches_of_faultEvexA _ _ (ecopy_feature c _ _)
    (fun p choice e he => (encode_evex_memA _ _ hd32 m choice _ e _ (a == .W32) (c.rows_loadA haw aw d m _ h) fl he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, hl, hasz, hvv, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_evex_memA _ _ hd32 m choice _ e _ (a == .W32) (c.rows_loadA haw aw d m _ h) fl he
  obtain ⟨_, hfits, -⟩ := hl
  rw [hnl] at hm
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) a haw pre []
    hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  have hv16 : e.evexF.vvvv % 16 = 0 := by rw [hvv]
  have hv1 : e.evexF.vvvv / 16 = 0 := by rw [hvv]
  obtain ⟨seg, hseg, hstep⟩ := evexMovLoad_step aw c.align d.base σ hinv hv
    (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF)
    (((e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF).context.rex_r4 ++
      (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF).context.rex_r3) ++
      (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF).reg)
    (by simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]) md rm
    (by simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz) rfl
    (by simp only [Enc.decodeEA, ctxEA, ctxE, hv16]) (by simp only [Enc.decodeEA, ctxEA, ctxE, hv1]) rfl rfl
    (by simp only [Enc.decodeEA, ctxEA, ctxE, hW]; rfl) rfl _ _ _ rfl hEA c.np
    (fun hn => by simp only [Enc.decodeEA, ctxEA, ctxE, hfits.pp, hform]; rw [(c.pp_np aw hn).2.2.1])
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, ECopy.run_load, hstep] at hrun
  have hK := interp_ecopy_load c a d m s₀ p dp hdp
  rw [hA] at hK
  by_cases hQ : (c.align = true → A.toNat % aw.bytes = 0) ∧ ∃ i, Mem.loadInt s₀.dmem A aw.bytes = some i
  · obtain ⟨hal, i, hi⟩ := hQ
    obtain ⟨hV, hk⟩ := zmms_set aw d (BitVec.ofInt aw.bits i) s₀.zmms
    have hr := vex_rel d (BitVec.ofInt aw.bits i) s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base ((BitVec.ofInt aw.bits i).setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d (BitVec.ofInt aw.bits i), p.upper⟩, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp only [hi, Pick.all, Option.some.injEq, exists_eq_left', true_and, Bool.false_eq_true, ite_false]
      exact ⟨fun h => h.2, fun h => ⟨hal, h⟩⟩
    · rw [hrun]
      exact (evexMovLoad_det aw c.align d.base σ hinv hv ⟨s₀, p.lower⟩ hrel _ _
        (by simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
        seg hseg A _ i hi hal).all P
  · refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]
      simp only [false_and, iff_false, not_and, not_exists]
      intro hal i hi _
      exact hQ ⟨hal, i, hi⟩
    · rw [hrun]
      exact evexMovLoad_fault aw c.align σ hinv ⟨s₀, p.lower⟩ hrel seg hseg A hQ _ P

theorem wbytes_eq_aw (aw : AvxWidth) (v : BitVec aw.bits) : wbytes aw.bytes v = Int.toBytes aw.bytes v.toInt := by
  cases aw
  · exact wbytes_eq 16 v
  · exact wbytes_eq 32 v
  · exact wbytes_eq 64 v

theorem ecopy_load_matches (c : ECopy) (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (h : c.Evex (.avx d) (.mem m)) :
    MatchesSDM (.avx .W64 aw (c.op (.avx d) (.mem m))) :=
  ecopy_load_matchesA c (.inr rfl) aw d m h

/-- Kraken's EVEX store matches the spec's final state. -/
theorem evexStore_rel (aw : AvxWidth) (A : BitVec 64) (v : BitVec aw.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (j : Int) (hload : Mem.loadInt s.dmem A aw.bytes = some j) :
    Inv (evexStorePost aw A v σ pc.toBitVec) ∧
      Rel ⟨{ s with dmem := Mem.storeInt s.dmem A aw.bytes v.toInt }, pc⟩ (evexStorePost aw A v σ pc.toBitVec) := by
  refine ⟨hinv.congr rfl rfl, { hrel with pc := rfl, mem := ?_, memLow := ?_ }⟩
  · simp only [evexStorePost, Mem.storeInt, hrel.mem]; exact congrArg _ (wbytes_eq_aw aw v)
  · simp only [Mem.storeInt]
    exact low_storeBytes s.dmem hrel.memLow A aw.bytes j hload _ (Int.toBytes_length _ _)

/-- Kraken's `vmovdqu32`/`vmovdqa32` to memory matches Intel's spec, for all 32 registers, every
vector length and every memory operand in scope: both fault when the vector is not mapped, and
`vmovdqa32` also when the address is misaligned (#GP); otherwise both store the vector. -/
theorem ecopy_store_matchesA (c : ECopy) {a : Width} (haw : AddrW a) (aw : AvxWidth) (m : AddrExpr) (s : AvxReg aw) (h : c.Evex (.mem m) (.avx s)) :
    MatchesSDM (.avx a aw (c.op (.mem m) (.avx s))) := by
  obtain ⟨-, fs, -, hns⟩ := c.forms_mem aw
  have hs32 := RegMm.num_lt32 s.base
  refine matches_of_faultEvexA _ _ (ecopy_feature c _ _)
    (fun p choice e he => (encode_evex_memA _ _ hs32 m choice _ e _ (a == .W32) (c.rows_storeA haw aw m s _ h) fs he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, hl, hasz, hvv, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_evex_memA _ _ hs32 m choice _ e _ (a == .W32) (c.rows_storeA haw aw m s _ h) fs he
  obtain ⟨_, hfits, -⟩ := hl
  rw [hns] at hm
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) a haw pre []
    hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  have hv16 : e.evexF.vvvv % 16 = 0 := by rw [hvv]
  have hv1 : e.evexF.vvvv / 16 = 0 := by rw [hvv]
  obtain ⟨seg, hseg, hstep⟩ := evexMovStore_step aw c.align s.base σ hinv hv
    (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF)
    (((e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF).context.rex_r4 ++
      (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF).context.rex_r3) ++
      (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF).reg)
    (by simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]) md rm
    (by simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz) rfl
    (by simp only [Enc.decodeEA, ctxEA, ctxE, hv16]) (by simp only [Enc.decodeEA, ctxEA, ctxE, hv1]) rfl rfl
    (by simp only [Enc.decodeEA, ctxEA, ctxE, hW]; rfl) _ _ _ rfl hEA c.np
    (fun hn => by simp only [Enc.decodeEA, ctxEA, ctxE, hfits.pp, hform]; rw [(c.pp_np aw hn).2.2.2])
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm s.base.fin).setWidth aw.bits = s₀.zmms.get s := by
    rw [hrel.zmm, RegZmms.get]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.take, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add]
  rw [hx] at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, ECopy.run_store, hstep] at hrun
  have hK := interp_ecopy_store c a m s s₀ p dp hdp
  rw [hA] at hK
  refine ⟨(c.align = true → A.toNat % aw.bytes = 0) ∧ ∃ j, Mem.loadInt s₀.dmem A aw.bytes = some j, false,
    fun _ => evexStorePost aw A (s₀.zmms.get s) σ p.upper.toBitVec,
    fun _ => ⟨{ s₀ with dmem := Mem.storeInt s₀.dmem A aw.bytes (s₀.zmms.get s).toInt }, p.upper⟩,
    fun post => ?_, fun hQ P => ?_, fun ⟨hal, j, hj⟩ => ?_⟩
  · rw [hK]; simp [Pick.all]
  · rw [hrun]
    exact evexMovStore_fault aw c.align σ hinv ⟨s₀, p.lower⟩ hrel seg hseg A _ hQ _ _ P
  · have hr := evexStore_rel aw A (s₀.zmms.get s) s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    rw [hrun]
    exact (evexMovStore_det aw c.align σ hinv ⟨s₀, p.lower⟩ hrel seg hseg A _ j hj hal _).all P

theorem ecopy_store_matches (c : ECopy) (aw : AvxWidth) (m : AddrExpr) (s : AvxReg aw) (h : c.Evex (.mem m) (.avx s)) :
    MatchesSDM (.avx .W64 aw (c.op (.mem m) (.avx s))) :=
  ecopy_store_matchesA c (.inr rfl) aw m s h



theorem ecopy_rr_placeable (c : ECopy) (aw : AvxWidth) (d s : AvxReg aw) (h : c.Evex (.avx d) (.avx s)) :
    Placeable (.avx .W64 aw (c.op (.avx d) (.avx s))) :=
  placeable_of_noMem _ (EvexMov.rows c.f aw (.avx d) (.avx s)) (fun val => c.rows_eq _ _ val h)
    (by rows_noMem [EvexMov.rows])

theorem ecopy_load_placeable (c : ECopy) (aw : AvxWidth) (d : AvxReg aw) (m : AddrExpr) (h : c.Evex (.avx d) (.mem m)) :
    Placeable (.avx .W64 aw (c.op (.avx d) (.mem m))) :=
  placeable_of_one_row _ _ fun val => c.rows_load aw d m val h

theorem ecopy_store_placeable (c : ECopy) (aw : AvxWidth) (m : AddrExpr) (s : AvxReg aw) (h : c.Evex (.mem m) (.avx s)) :
    Placeable (.avx .W64 aw (c.op (.mem m) (.avx s))) :=
  placeable_of_one_row _ _ fun val => c.rows_store aw m s val h

/-! ## At a 32-bit address size -/

/-- Every `vmovdqu32` or `vmovdqa32` (`hc`: a move every shape of which is EVEX) at a 32-bit address
size: between any of the 32 registers and a memory operand in scope there (`AddrExpr.inScope32`),
the row at 64 bits with a `67` before the EVEX prefix; every other shape has no rows. -/
theorem ecopy32_proved (c : ECopy) (hc : ∀ {w : AvxWidth} (d : AvxDst w) (s : AvxRegOrMem w), c.Evex d s)
    (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (c.op dst src)) ∧ Placeable (.avx .W32 w (c.op dst src)) := by
  refine avx32_of_mem _ (avxMem? dst src) (fun val => ECopy.rows32 c dst src val) fun a ha hs => ?_
  rcases dst with dr | m <;> rcases src with sr | m'
  · simp [avxMem?] at ha
  · obtain rfl : a = m' := by simpa [avxMem?] using ha.symm
    exact ⟨ecopy_load_matchesA c (.inl rfl) w dr a (hc _ _), placeable32_of_one_row _ a hs _
      (ECopy.rows32 c _ _) fun val => c.rows_load w dr a val (hc _ _)⟩
  · obtain rfl : a = m := by simpa [avxMem?] using ha.symm
    exact ⟨ecopy_store_matchesA c (.inl rfl) w a sr (hc _ _), placeable32_of_one_row _ a hs _
      (ECopy.rows32 c _ _) fun val => c.rows_store w a sr val (hc _ _)⟩
  · simp [avxMem?] at ha

end KrakenSDM.Spec
