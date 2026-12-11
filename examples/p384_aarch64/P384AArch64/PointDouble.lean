import P384AArch64.PointCommon

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64
open P384.FragTactics
open P384.InstrRules
open P384.CommonFrags
open P384.FieldAddSub (slice_getElem? slice_of_slice callSpec_eq_of_getElem?)
open P384.PointCommon

namespace P384.PointDouble

/-! ### Coordinate slot abstraction supporting both disjoint (`r ≠ a`) and in-place (`r = a`) -/

abbrev CoordSlot (inPlace : Bool) (dst src : BitVec 64) (a old : Limbs6) : DataMem → Prop :=
  if inPlace then Limbs6At dst a else Limbs6At src a ⋆ Limbs6At dst old

abbrev JacOut (inPlace : Bool) (dst src : BitVec 64) (raw1 raw3 : RawJacobianPoint) : DataMem → Prop :=
  if inPlace then JacAt dst raw3 else JacAt src raw1 ⋆ JacAt dst raw3

abbrev JacIn (inPlace : Bool) (dst src : BitVec 64) (raw1 old : RawJacobianPoint) : DataMem → Prop :=
  if inPlace then JacAt dst raw1 else JacAt src raw1 ⋆ JacAt dst old

theorem jacIn_split (inPlace : Bool) (dst src : BitVec 64) (raw1 old : RawJacobianPoint) :
    JacIn inPlace dst src raw1 old =
      CoordSlot inPlace dst src raw1.X old.X ⋆
      CoordSlot inPlace (dst + 48#64) (src + 48#64) raw1.Y old.Y ⋆
      CoordSlot inPlace (dst + 96#64) (src + 96#64) raw1.Z old.Z := by
  cases inPlace <;> simp only [JacIn, CoordSlot, JacAt, Bool.false_eq_true, ↓reduceIte] <;> ac_rfl

theorem jacOut_split (inPlace : Bool) (dst src : BitVec 64) (raw1 raw3 : RawJacobianPoint) :
    JacOut inPlace dst src raw1 raw3 =
      (if inPlace then Limbs6At dst raw3.X else Limbs6At src raw1.X ⋆ Limbs6At dst raw3.X) ⋆
      (if inPlace then Limbs6At (dst + 48#64) raw3.Y else Limbs6At (src + 48#64) raw1.Y ⋆ Limbs6At (dst + 48#64) raw3.Y) ⋆
      (if inPlace then Limbs6At (dst + 96#64) raw3.Z else Limbs6At (src + 96#64) raw1.Z ⋆ Limbs6At (dst + 96#64) raw3.Z) := by
  cases inPlace <;> simp only [JacOut, JacAt, Bool.false_eq_true, ↓reduceIte] <;> ac_rfl

theorem coordSlot_read {inPlace : Bool} {dst src : BitVec 64} {a old : Limbs6}
    {m : DataMem} {R : DataMem → Prop} (heq : inPlace = true → dst = src)
    (h : m =⋆ CoordSlot inPlace dst src a old ⋆ R) :
    m =⋆ Limbs6At src a ⋆ ((if inPlace then emp else Limbs6At dst old) ⋆ R) := by
  cases inPlace
  · simp only [CoordSlot, Bool.false_eq_true, ↓reduceIte] at h ⊢; ecancel using h
  · simp only [CoordSlot, ↓reduceIte] at h ⊢; rw [← heq rfl]; ecancel using h

theorem coordSlot_write_ready {inPlace : Bool} {dst src : BitVec 64} {a old : Limbs6}
    {m : DataMem} {R : DataMem → Prop}
    (h : m =⋆ CoordSlot inPlace dst src a old ⋆ R) :
    m =⋆ Limbs6At dst (if inPlace then a else old) ⋆ ((if inPlace then emp else Limbs6At src a) ⋆ R) := by
  cases inPlace <;> simp only [CoordSlot, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> ecancel using h

theorem limbs6_word0 {a : BitVec 64} {x : Limbs6} {m : DataMem} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At a x.l0 ⋆ (Word64At (a + 8#64) x.l1 ⋆ Word64At (a + 16#64) x.l2 ⋆
      Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R) := by
  dsimp only [Limbs6At] at h; ecancel using h

/-! ### `.Ldouble_shortcut` specification (shared by `point_double` and `point_add`) -/

set_option maxHeartbeats 800000 in
/-- Specification starting at `.Ldouble_shortcut` (offset 9 of `Asm.ecp_nistz384_point_double`).
    Assumes the 96-byte callee-saved register frame lives at `x29` (`Save96At x29 ...`) and
    240 bytes of stack scratch live at `sp` (`Owned 240 sp`), with `x0 = dst`, `x1 = src`.
    Handles both disjoint (`inPlace = false`) and in-place (`inPlace = true`) execution, and
    returns directly via `restore96EpiloguePoint` to `ra`! -/
theorem double_shortcut_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_point_double.length = Asm.ecp_nistz384_point_double)
    (ops : FieldOps (L := L) (prog := prog))
    [Fact p.Prime]
    (inPlace : Bool) (raw1 old : RawJacobianPoint) (P : JacobianPoint)
    (ra : Int64) (r29 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 : BitVec 64)
    (R : DataMem → Prop)
    (s : MachineData)
    (hrep1 : JacobianRep raw1 P)
    (heq_in : inPlace = true → s.regs.X0.toBitVec = s.regs.X1.toBitVec)
    (hsp : EntryAligned s)
    (hfp : s.regs.X29.toBitVec.toNat % 16 = 0)
    (hmem : s.dmem =⋆
      Owned 240 s.regs.SP.toBitVec ⋆
      Save96At s.regs.X29.toBitVec r29 ra.toBitVec
        r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 ⋆
      JacIn inPlace s.regs.X0.toBitVec s.regs.X1.toBitVec raw1 old ⋆ R) :
    Eventually (step1 prog.toExecutable L)
      (fun st => st.pc = ra ∧
        ∃ raw3 : RawJacobianPoint,
          JacobianRep raw3 (P + P) ∧
          st.data.regs.SP.toBitVec = s.regs.X29.toBitVec + 96#64 ∧
          st.data.regs.X19.toBitVec = r19 ∧ st.data.regs.X20.toBitVec = r20 ∧
          st.data.regs.X21.toBitVec = r21 ∧ st.data.regs.X22.toBitVec = r22 ∧
          st.data.regs.X23.toBitVec = r23 ∧ st.data.regs.X24.toBitVec = r24 ∧
          st.data.regs.X25.toBitVec = r25 ∧ st.data.regs.X26.toBitVec = r26 ∧
          st.data.regs.X27.toBitVec = r27 ∧ st.data.regs.X28.toBitVec = r28 ∧
          st.data.regs.X29.toBitVec = r29 ∧
          st.data.vregs = s.vregs ∧
          st.data.dmem =⋆
            Owned 240 s.regs.SP.toBitVec ⋆
            Owned 96 s.regs.X29.toBitVec ⋆
            JacOut inPlace s.regs.X0.toBitVec s.regs.X1.toBitVec raw1 raw3 ⋆ R)
      ⟨s, prog.toExecutable.addrOf (k + 9)⟩ := by
  have hX1c : raw1.X.Canonical := hrep1.1
  have hY1c : raw1.Y.Canonical := hrep1.2.1
  have hZ1c : raw1.Z.Canonical := hrep1.2.2.1
  let sp := s.regs.SP.toBitVec
  let fp := s.regs.X29.toBitVec
  let dst := s.regs.X0.toBitVec
  let src := s.regs.X1.toBitVec
  let Ssave := Save96At fp r29 ra.toBitVec r19 r20 r21 r22 r23 r24 r25 r26 r27 r28
  let CX := CoordSlot inPlace dst src raw1.X old.X
  let CY := CoordSlot inPlace (dst + 48#64) (src + 48#64) raw1.Y old.Y
  let CZ := CoordSlot inPlace (dst + 96#64) (src + 96#64) raw1.Z old.Z
  have heqY : inPlace = true → dst + 48#64 = src + 48#64 := fun h => congrArg (· + 48#64) (heq_in h)
  have heqZ : inPlace = true → dst + 96#64 = src + 96#64 := fun h => congrArg (· + 96#64) (heq_in h)
  -- Split the 240B scratch area into five 48B slots: sp+0 (mul scratch), sp+48, sp+96, sp+144, sp+192
  change s.dmem =⋆ Owned 240 sp ⋆ Ssave ⋆ JacIn inPlace dst src raw1 old ⋆ R at hmem
  rw [owned_240_split, jacIn_split] at hmem
  rcases owned48_to_limbs6 (a := sp + 48#64) (by ecancel using hmem) with ⟨sc48, hm0⟩
  rcases owned48_to_limbs6 (a := sp + 96#64) (by ecancel using hm0) with ⟨sc96, hm1⟩
  rcases owned48_to_limbs6 (a := sp + 144#64) (by ecancel using hm1) with ⟨sc144, hm2⟩
  rcases owned48_to_limbs6 (a := sp + 192#64) (by ecancel using hm2) with ⟨sc192, hmem0⟩
  -- Offset 9: .Ldouble_shortcut:
  refine step_label (slice_getElem? hk (i := 9) rfl) ?_
  -- Offsets 10..14: load a.Y into x16..x22, set x24 := x0 (dst), x25 := x1 (src)
  have hmemY : s.dmem =⋆ Limbs6At (src + 48#64) raw1.Y ⋆ _ :=
    coordSlot_read (old := old.Y) heqY (by ecancel using hmem0)
  dsimp only [Limbs6At, src] at hmemY
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmemY
  refine step_ldp_reg (k := k + 10) (slice_getElem? hk (i := 10) rfl) (v1 := raw1.Y.l0) (v2 := raw1.Y.l1)
    (by dsimp only [Reg64s.getXReg]
        simp only [show (48 : Int64).toBitVec = 48#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hmemY) ?_
  refine step_orr_rr (k := k + 11) (slice_getElem? hk (i := 11) rfl) ?_
  refine step_ldp_reg (k := k + 12) (slice_getElem? hk (i := 12) rfl) (v1 := raw1.Y.l2) (v2 := raw1.Y.l3)
    (by simp_xreg_fast; dsimp only [Reg64s.getXReg]
        simp only [show (64 : Int64).toBitVec = 64#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hmemY) ?_
  refine step_orr_rr (k := k + 13) (slice_getElem? hk (i := 13) rfl) ?_
  refine step_ldp_reg (k := k + 14) (slice_getElem? hk (i := 14) rfl) (v1 := raw1.Y.l4) (v2 := raw1.Y.l5)
    (by simp_xreg_fast; dsimp only [Reg64s.getXReg]
        simp only [show (80 : Int64).toBitVec = 80#64 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
        ecancel using hmemY) ?_
  -- Offsets 15..20: x10..x15 := x16..x22 (= a.Y)
  refine step_mov6_reg_to_alt (k := k + 15)
    (slice_getElem? hk (i := 15) rfl) (slice_getElem? hk (i := 16) rfl)
    (slice_getElem? hk (i := 17) rfl) (slice_getElem? hk (i := 18) rfl)
    (slice_getElem? hk (i := 19) rfl) (slice_getElem? hk (i := 20) rfl) fun g1 hg1_alt hg1_reg hg1_sp hg1_o => ?_
  have hg1_24 : g1.X24.toBitVec = dst := by
    have := hg1_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; rw [this]; simp [dst]
  have hg1_25 : g1.X25.toBitVec = src := by
    have := hg1_o .X25 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; rw [this]; simp [src]
  have hg1_29 : g1.X29.toBitVec = fp := by
    have := hg1_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; rw [this]
  have hg1_sp' : g1.SP.toBitVec = sp := by
    rw [hg1_sp]; simp only [setRegOrZr64_reg, setXReg_SP]; rfl
  have hg1_reg' : RegLimbs g1 = raw1.Y := by
    rw [hg1_reg]; dsimp only [RegLimbs]; simp_xreg_fast
  have hg1_alt' : AltLimbs g1 = raw1.Y := by rw [hg1_alt, ← hg1_reg, hg1_reg']
  -- Offsets 21..23: load a.Z into x4..x9 from [x25, #96]
  have hmemZ : s.dmem =⋆ Limbs6At (src + 96#64) raw1.Z ⋆ _ :=
    coordSlot_read (old := old.Z) heqZ (by ecancel using hmem0)
  refine step_ldp6_reg (k := k + 21)
    (slice_getElem? hk (i := 21) rfl) (slice_getElem? hk (i := 22) rfl) (slice_getElem? hk (i := 23) rfl)
    (by decide) (by decide) (by decide) (by decide) (x := raw1.Z)
    (by dsimp only [Reg64s.getXReg]; rw [hg1_25, show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hmemZ) ?_
  -- Offset 24: add x0, sp, #48
  refine step_add_imm (k := k + 24) (slice_getElem? hk (i := 24) rfl) ?_
  -- Offset 25: bl __ecp_nistz384_add_to => Y2 = a.Y + a.Y at [sp+48]
  refine ops.call_add_to (k := k + 25) (slice_getElem? hk (i := 25) rfl) hY1c hY1c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hg1_reg')
    (by dsimp only [AltLimbs]; simp_xreg_fast; exact hg1_alt')
    (old := sc48)
    (by simp_xreg_fast; rw [hg1_sp']
        simp only [show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hmem0)
    fun Y2 s2 hY2c hY2m hY2reg hY2sav hmem2 => ?_
  rcases hY2sav with ⟨⟨_, hsp2, h24_2, h25_2, _, _, _, h29_2, _, hv2⟩, _, h4_2, h5_2, h6_2, h7_2, h8_2, h9_2⟩
  (try dsimp only at hsp2 h24_2 h25_2 h29_2 hv2 h4_2 h5_2 h6_2 h7_2 h8_2 h9_2 hmem2); simp_xreg_fast at hsp2 h24_2 h25_2 h29_2 hv2 h4_2 h5_2 h6_2 h7_2 h8_2 h9_2 hmem2
  have hsp2' : s2.regs.SP.toBitVec = sp := by rw [hsp2, hg1_sp']
  have h24_2' : s2.regs.X24.toBitVec = dst := by rw [h24_2, hg1_24]
  have h25_2' : s2.regs.X25.toBitVec = src := by rw [h25_2, hg1_25]
  have h29_2' : s2.regs.X29.toBitVec = fp := by rw [h29_2, hg1_29]
  have harg2 : ArgLimbs s2.regs = raw1.Z := by
    dsimp only [ArgLimbs]; rw [h4_2, h5_2, h6_2, h7_2, h8_2, h9_2]
  rw [hg1_sp', show (48 : Int64).toBitVec = 48#64 from rfl] at hmem2
  -- Offset 26: add x0, sp, #144
  refine step_add_imm (k := k + 26) (slice_getElem? hk (i := 26) rfl) ?_
  -- Offset 27: bl __ecp_nistz384_sqr_mont => Z2 = a.Z * a.Z at [sp+144]
  refine ops.call_sqr_mont (k := k + 27) (slice_getElem? hk (i := 27) rfl) hZ1c
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg2)
    (old := sc144)
    (by simp_xreg_fast; rw [hsp2']
        simp only [show (144 : Int64).toBitVec = 144#64 from rfl]; ecancel using hmem2)
    fun Z2 s3 hZ2c hZ2m hZ2reg hZ2sav hmem3 => ?_
  rcases hZ2sav with ⟨_, hsp3, h24_3, h25_3, _, _, _, h29_3, _, hv3⟩
  (try dsimp only at hsp3 h24_3 h25_3 h29_3 hv3 hmem3); simp_xreg_fast at hsp3 h24_3 h25_3 h29_3 hv3 hmem3
  have hsp3' : s3.regs.SP.toBitVec = sp := by rw [hsp3, hsp2']
  have h24_3' : s3.regs.X24.toBitVec = dst := by rw [h24_3, h24_2']
  have h25_3' : s3.regs.X25.toBitVec = src := by rw [h25_3, h25_2']
  have h29_3' : s3.regs.X29.toBitVec = fp := by rw [h29_3, h29_2']
  rw [hsp2', show (144 : Int64).toBitVec = 144#64 from rfl] at hmem3
  -- Offsets 28..30: load a.X into x10..x15 from [x25, #0]
  have hmemX3 : s3.dmem =⋆ Limbs6At src raw1.X ⋆ _ :=
    coordSlot_read (old := old.X) heq_in (by (try dsimp only [CX] at hmem3); ecancel using hmem3)
  refine step_ldp6_reg (k := k + 28)
    (slice_getElem? hk (i := 28) rfl) (slice_getElem? hk (i := 29) rfl) (slice_getElem? hk (i := 30) rfl)
    (by decide) (by decide) (by decide) (by decide) (x := raw1.X)
    (by dsimp only [Reg64s.getXReg]; rw [h25_3', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        ecancel using hmemX3) ?_
  -- Offsets 31..36: copy Z2 (x16..x22) into x4..x9
  refine step_mov6_reg_to_arg (k := k + 31)
    (slice_getElem? hk (i := 31) rfl) (slice_getElem? hk (i := 32) rfl)
    (slice_getElem? hk (i := 33) rfl) (slice_getElem? hk (i := 34) rfl)
    (slice_getElem? hk (i := 35) rfl) (slice_getElem? hk (i := 36) rfl) fun g4 hg4_arg hg4_reg hg4_sp hg4_o => ?_
  have hg4_sp' : g4.SP.toBitVec = sp := by rw [hg4_sp]; simp_xreg_fast; exact hsp3'
  have hg4_24 : g4.X24.toBitVec = dst := by
    have := hg4_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h24_3']
  have hg4_25 : g4.X25.toBitVec = src := by
    have := hg4_o .X25 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h25_3']
  have hg4_29 : g4.X29.toBitVec = fp := by
    have := hg4_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h29_3']
  have hg4_reg' : RegLimbs g4 = Z2 := by rw [hg4_reg]; dsimp only [RegLimbs]; simp_xreg_fast; exact hZ2reg
  have hg4_arg' : ArgLimbs g4 = Z2 := by rw [hg4_arg, ← hg4_reg, hg4_reg']
  have hg4_alt' : AltLimbs g4 = raw1.X := by
    dsimp only [AltLimbs]
    have h10 := hg4_o .X10 (by simp); have h11 := hg4_o .X11 (by simp)
    have h12 := hg4_o .X12 (by simp); have h13 := hg4_o .X13 (by simp)
    have h14 := hg4_o .X14 (by simp); have h15 := hg4_o .X15 (by simp)
    dsimp only [Reg64s.getXReg] at h10 h11 h12 h13 h14 h15
    simp_xreg_fast at h10 h11 h12 h13 h14 h15
    rw [h10, h11, h12, h13, h14, h15]
  -- Offset 37: add x0, sp, #96
  refine step_add_imm (k := k + 37) (slice_getElem? hk (i := 37) rfl) ?_
  -- Offset 38: bl __ecp_nistz384_add_to => XpZ2 = Z2 + a.X at [sp+96]
  refine ops.call_add_to (k := k + 38) (slice_getElem? hk (i := 38) rfl) hZ2c hX1c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hg4_reg')
    (by dsimp only [AltLimbs]; simp_xreg_fast; exact hg4_alt')
    (old := sc96)
    (by simp_xreg_fast; rw [hg4_sp']
        simp only [show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hmem3)
    fun XpZ2 s4 hXpZ2c hXpZ2m _ hXpZ2sav hmem4 => ?_
  rcases hXpZ2sav with ⟨⟨_, hsp4, h24_4, h25_4, _, _, _, h29_4, _, hv4⟩, _, h4_4, h5_4, h6_4, h7_4, h8_4, h9_4⟩
  (try dsimp only at hsp4 h24_4 h25_4 h29_4 hv4 h4_4 h5_4 h6_4 h7_4 h8_4 h9_4 hmem4); simp_xreg_fast at hsp4 h24_4 h25_4 h29_4 hv4 h4_4 h5_4 h6_4 h7_4 h8_4 h9_4 hmem4
  have hsp4' : s4.regs.SP.toBitVec = sp := by rw [hsp4, hg4_sp']
  have h24_4' : s4.regs.X24.toBitVec = dst := by rw [h24_4, hg4_24]
  have h25_4' : s4.regs.X25.toBitVec = src := by rw [h25_4, hg4_25]
  have h29_4' : s4.regs.X29.toBitVec = fp := by rw [h29_4, hg4_29]
  have harg4 : ArgLimbs s4.regs = Z2 := by
    dsimp only [ArgLimbs]; rw [h4_4, h5_4, h6_4, h7_4, h8_4, h9_4]; exact hg4_arg'
  rw [hg4_sp', show (96 : Int64).toBitVec = 96#64 from rfl] at hmem4
  -- Offset 39: add x2, x25, #0
  refine step_add_imm (k := k + 39) (slice_getElem? hk (i := 39) rfl) ?_
  -- Offsets 40..45: copy x4..x9 (= Z2) into x16..x22
  refine step_mov6_arg_to_reg (k := k + 40)
    (slice_getElem? hk (i := 40) rfl) (slice_getElem? hk (i := 41) rfl)
    (slice_getElem? hk (i := 42) rfl) (slice_getElem? hk (i := 43) rfl)
    (slice_getElem? hk (i := 44) rfl) (slice_getElem? hk (i := 45) rfl) fun g5 hg5_reg hg5_sp hg5_o => ?_
  have hg5_sp' : g5.SP.toBitVec = sp := by rw [hg5_sp]; simp_xreg_fast; exact hsp4'
  have hg5_24 : g5.X24.toBitVec = dst := by
    have := hg5_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h24_4']
  have hg5_25 : g5.X25.toBitVec = src := by
    have := hg5_o .X25 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h25_4']
  have hg5_29 : g5.X29.toBitVec = fp := by
    have := hg5_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h29_4']
  have hg5_2 : g5.X2.toBitVec = src := by
    have := hg5_o .X2 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; (try dsimp only [Reg64s.getXReg] at this)
    rw [this, h25_4', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
  have hg5_reg' : RegLimbs g5 = Z2 := by
    rw [hg5_reg]; dsimp only [ArgLimbs]; simp_xreg_fast; exact harg4
  -- Offsets 46..48: load Y2 from [sp+48] into x4..x9
  refine step_ldp6_sp (k := k + 46)
    (slice_getElem? hk (i := 46) rfl) (slice_getElem? hk (i := 47) rfl) (slice_getElem? hk (i := 48) rfl)
    (by rw [hg5_sp']; exact hsp) (x := Y2)
    (by rw [hg5_sp', show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hmem4) ?_
  -- Offset 49: add x0, sp, #144
  refine step_add_imm (k := k + 49) (slice_getElem? hk (i := 49) rfl) ?_
  -- Offset 50: bl __ecp_nistz384_sub_morf => XmZ2 = a.X - Z2 at [sp+144]
  refine ops.call_sub_morf (k := k + 50) (slice_getElem? hk (i := 50) rfl) hX1c hZ2c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hg5_reg')
    (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) Y2 ⋆ Limbs6At (sp + 96#64) XpZ2 ⋆
      Limbs6At (sp + 144#64) Z2 ⋆ Limbs6At (sp + 192#64) sc192 ⋆ Ssave ⋆ CX ⋆ CY ⋆ CZ ⋆ R)
    (old := Z2)
    (by dsimp only [CX, CY, CZ]; ecancel using hmem4)
    (by intro m hm; simp_xreg_fast; rw [hg5_2]
        exact coordSlot_read (old := old.X) heq_in (by dsimp only [CX] at hm; ecancel using hm))
    (by intro m hm; simp_xreg_fast; rw [hg5_sp']
        simp only [show (144 : Int64).toBitVec = 144#64 from rfl]; ecancel using hm)
    fun XmZ2 s5 hXmZ2c hXmZ2m _ hXmZ2sav hmem5 => ?_
  rcases hXmZ2sav with ⟨⟨_, hsp5, h24_5, h25_5, _, _, _, h29_5, _, hv5⟩, _, h4_5, h5_5, h6_5, h7_5, h8_5, h9_5⟩
  (try dsimp only at hsp5 h24_5 h25_5 h29_5 hv5 h4_5 h5_5 h6_5 h7_5 h8_5 h9_5 hmem5); simp_xreg_fast at hsp5 h24_5 h25_5 h29_5 hv5 h4_5 h5_5 h6_5 h7_5 h8_5 h9_5 hmem5
  have hsp5' : s5.regs.SP.toBitVec = sp := by rw [hsp5]; simp_xreg_fast; exact hg5_sp'
  have h24_5' : s5.regs.X24.toBitVec = dst := by rw [h24_5]; simp_xreg_fast; exact hg5_24
  have h25_5' : s5.regs.X25.toBitVec = src := by rw [h25_5]; simp_xreg_fast; exact hg5_25
  have h29_5' : s5.regs.X29.toBitVec = fp := by rw [h29_5]; simp_xreg_fast; exact hg5_29
  have harg5 : ArgLimbs s5.regs = Y2 := by
    dsimp only [ArgLimbs]; rw [h4_5, h5_5, h6_5, h7_5, h8_5, h9_5]; simp_xreg_fast
  rw [hg5_sp', show (144 : Int64).toBitVec = 144#64 from rfl] at hmem5
  -- Offset 51: add x0, sp, #48
  refine step_add_imm (k := k + 51) (slice_getElem? hk (i := 51) rfl) ?_
  -- Offset 52: bl __ecp_nistz384_sqr_mont => Y4 = Y2 * Y2 at [sp+48]
  refine ops.call_sqr_mont (k := k + 52) (slice_getElem? hk (i := 52) rfl) hY2c
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg5)
    (old := Y2)
    (by simp_xreg_fast; rw [hsp5']
        simp only [show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hmem5)
    fun Y4 s6 hY4c hY4m _ hY4sav hmem6 => ?_
  rcases hY4sav with ⟨_, hsp6, h24_6, h25_6, _, _, _, h29_6, _, hv6⟩
  (try dsimp only at hsp6 h24_6 h25_6 h29_6 hv6 hmem6); simp_xreg_fast at hsp6 h24_6 h25_6 h29_6 hv6 hmem6
  have hsp6' : s6.regs.SP.toBitVec = sp := by rw [hsp6, hsp5']
  have h24_6' : s6.regs.X24.toBitVec = dst := by rw [h24_6, h24_5']
  have h25_6' : s6.regs.X25.toBitVec = src := by rw [h25_6, h25_5']
  have h29_6' : s6.regs.X29.toBitVec = fp := by rw [h29_6, h29_5']
  rw [hsp5', show (48 : Int64).toBitVec = 48#64 from rfl] at hmem6
  -- Offset 53: ldr x3, [x25, #48] (a.Y.l0)
  have hmemY6 : s6.dmem =⋆ Limbs6At (src + 48#64) raw1.Y ⋆ _ :=
    coordSlot_read (old := old.Y) heqY (by (try dsimp only [CY] at hmem6); ecancel using hmem6)
  refine step_ldr_reg (k := k + 53) (slice_getElem? hk (i := 53) rfl) (val := raw1.Y.l0)
    (by dsimp only [Reg64s.getXReg]; rw [h25_6', show (48 : Int64).toBitVec = 48#64 from rfl]
        exact limbs6_word0 hmemY6) ?_
  -- Offsets 54..56: load a.Z into x4..x9 from [x25, #96]
  have hmemZ6 : s6.dmem =⋆ Limbs6At (src + 96#64) raw1.Z ⋆ _ :=
    coordSlot_read (old := old.Z) heqZ (by (try dsimp only [CZ] at hmem6); ecancel using hmem6)
  refine step_ldp6_reg (k := k + 54)
    (slice_getElem? hk (i := 54) rfl) (slice_getElem? hk (i := 55) rfl) (slice_getElem? hk (i := 56) rfl)
    (by decide) (by decide) (by decide) (by decide) (x := raw1.Z)
    (by dsimp only [Reg64s.getXReg]; simp_xreg_fast; rw [h25_6', show (96 : Int64).toBitVec = 96#64 from rfl]
        ecancel using hmemZ6) ?_
  -- Offset 57: add x2, x25, #48
  refine step_add_imm (k := k + 57) (slice_getElem? hk (i := 57) rfl) ?_
  -- Offset 58: add x0, sp, #192
  refine step_add_imm (k := k + 58) (slice_getElem? hk (i := 58) rfl) ?_
  -- Offset 59: bl __ecp_nistz384_mul_mont => YZ = a.Z * a.Y at [sp+192]
  refine ops.call_mul_mont (k := k + 59) (slice_getElem? hk (i := 59) rfl) hZ1c hY1c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp6']; exact hsp)
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (P := Limbs6At (sp + 48#64) Y4 ⋆ Limbs6At (sp + 96#64) XpZ2 ⋆
      Limbs6At (sp + 144#64) XmZ2 ⋆ Limbs6At (sp + 192#64) sc192 ⋆ Ssave ⋆ CX ⋆ CY ⋆ CZ ⋆ R)
    (old := sc192)
    (by simp_xreg_fast; rw [hsp6']; ecancel using hmem6)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h25_6', show (48 : Int64).toBitVec = 48#64 from rfl]
        exact coordSlot_read (old := old.Y) heqY (by dsimp only [CY] at hm; ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hsp6', show (192 : Int64).toBitVec = 192#64 from rfl]; ecancel using hm)
    fun YZ s7 hYZc hYZm hYZreg hYZsav hmem7 => ?_
  rcases hYZsav with ⟨⟨_, hsp7, h24_7, h25_7, _, _, _, h29_7, _, hv7⟩, _⟩
  (try dsimp only at hsp7 h24_7 h25_7 h29_7 hv7 hmem7); simp_xreg_fast at hsp7 h24_7 h25_7 h29_7 hv7 hmem7
  have hsp7' : s7.regs.SP.toBitVec = sp := by rw [hsp7]; simp_xreg_fast; exact hsp6'
  have h24_7' : s7.regs.X24.toBitVec = dst := by rw [h24_7]; simp_xreg_fast; exact h24_6'
  have h25_7' : s7.regs.X25.toBitVec = src := by rw [h25_7]; simp_xreg_fast; exact h25_6'
  have h29_7' : s7.regs.X29.toBitVec = fp := by rw [h29_7]; simp_xreg_fast; exact h29_6'
  rw [hsp6', show (192 : Int64).toBitVec = 192#64 from rfl] at hmem7
  -- Offsets 60..65: copy YZ (x16..x22) into x10..x15
  refine step_mov6_reg_to_alt (k := k + 60)
    (slice_getElem? hk (i := 60) rfl) (slice_getElem? hk (i := 61) rfl)
    (slice_getElem? hk (i := 62) rfl) (slice_getElem? hk (i := 63) rfl)
    (slice_getElem? hk (i := 64) rfl) (slice_getElem? hk (i := 65) rfl) fun g8 hg8_alt hg8_reg hg8_sp hg8_o => ?_
  have hg8_sp' : g8.SP.toBitVec = sp := by rw [hg8_sp, hsp7']
  have hg8_24 : g8.X24.toBitVec = dst := by
    have := hg8_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h24_7']
  have hg8_25 : g8.X25.toBitVec = src := by
    have := hg8_o .X25 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h25_7']
  have hg8_29 : g8.X29.toBitVec = fp := by
    have := hg8_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h29_7']
  have hg8_reg' : RegLimbs g8 = YZ := by rw [hg8_reg, hYZreg]
  have hg8_alt' : AltLimbs g8 = YZ := by rw [hg8_alt, hYZreg]
  -- Offsets 66..68: load Y4 from [sp+48] into x4..x9
  refine step_ldp6_sp (k := k + 66)
    (slice_getElem? hk (i := 66) rfl) (slice_getElem? hk (i := 67) rfl) (slice_getElem? hk (i := 68) rfl)
    (by rw [hg8_sp']; exact hsp) (x := Y4)
    (by rw [hg8_sp', show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hmem7) ?_
  -- Offset 69: add x0, x24, #96 (FIRST write to dst.Z — a.Z is no longer needed!)
  refine step_add_imm (k := k + 69) (slice_getElem? hk (i := 69) rfl) ?_
  -- Offset 70: bl __ecp_nistz384_add_to => Z3 = YZ + YZ at [x24+96]
  have hmem7_Z := coordSlot_write_ready (inPlace := inPlace) (dst := dst + 96#64) (src := src + 96#64) (a := raw1.Z) (old := old.Z) (by (try dsimp only [CZ] at hmem7); ecancel using hmem7)
  refine ops.call_add_to (k := k + 70) (slice_getElem? hk (i := 70) rfl) hYZc hYZc
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hg8_reg')
    (by dsimp only [AltLimbs]; simp_xreg_fast; exact hg8_alt')
    (old := if inPlace then raw1.Z else old.Z)
    (by simp_xreg_fast; dsimp only [Reg64s.getXReg]; rw [hg8_24]
        simp only [show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hmem7_Z)
    fun Z3 s8 hZ3c hZ3m _ hZ3sav hmem8 => ?_
  rcases hZ3sav with ⟨⟨_, hsp8, h24_8, h25_8, _, _, _, h29_8, _, hv8⟩, _, h4_8, h5_8, h6_8, h7_8, h8_8, h9_8⟩
  (try dsimp only at hsp8 h24_8 h25_8 h29_8 hv8 h4_8 h5_8 h6_8 h7_8 h8_8 h9_8 hmem8); simp_xreg_fast at hsp8 h24_8 h25_8 h29_8 hv8 h4_8 h5_8 h6_8 h7_8 h8_8 h9_8 hmem8
  have hsp8' : s8.regs.SP.toBitVec = sp := by rw [hsp8]; simp_xreg_fast; exact hg8_sp'
  have h24_8' : s8.regs.X24.toBitVec = dst := by rw [h24_8]; simp_xreg_fast; exact hg8_24
  have h25_8' : s8.regs.X25.toBitVec = src := by rw [h25_8]; simp_xreg_fast; exact hg8_25
  have h29_8' : s8.regs.X29.toBitVec = fp := by rw [h29_8]; simp_xreg_fast; exact hg8_29
  have harg8 : ArgLimbs s8.regs = Y4 := by
    dsimp only [ArgLimbs]; rw [h4_8, h5_8, h6_8, h7_8, h8_8, h9_8]; simp_xreg_fast
  (try dsimp only [Reg64s.getXReg] at hmem8); rw [hg8_24, show (96 : Int64).toBitVec = 96#64 from rfl] at hmem8
  -- Offset 71: add x0, sp, #192
  refine step_add_imm (k := k + 71) (slice_getElem? hk (i := 71) rfl) ?_
  -- Offset 72: bl __ecp_nistz384_sqr_mont => Y4sq = Y4 * Y4 at [sp+192]
  refine ops.call_sqr_mont (k := k + 72) (slice_getElem? hk (i := 72) rfl) hY4c
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg8)
    (old := YZ)
    (by simp_xreg_fast; rw [hsp8']
        simp only [show (192 : Int64).toBitVec = 192#64 from rfl]; ecancel using hmem8)
    fun Y4sq s9 hY4sqc hY4sqm hY4sqreg hY4sqsav hmem9 => ?_
  rcases hY4sqsav with ⟨_, hsp9, h24_9, h25_9, _, _, _, h29_9, _, hv9⟩
  (try dsimp only at hsp9 h24_9 h25_9 h29_9 hv9 hmem9); simp_xreg_fast at hsp9 h24_9 h25_9 h29_9 hv9 hmem9
  have hsp9' : s9.regs.SP.toBitVec = sp := by rw [hsp9, hsp8']
  have h24_9' : s9.regs.X24.toBitVec = dst := by rw [h24_9, h24_8']
  have h25_9' : s9.regs.X25.toBitVec = src := by rw [h25_9, h25_8']
  have h29_9' : s9.regs.X29.toBitVec = fp := by rw [h29_9, h29_8']
  rw [hsp8', show (192 : Int64).toBitVec = 192#64 from rfl] at hmem9
  -- Offset 73: ldr x3, [sp, #144] (XmZ2.l0)
  refine step_ldr_sp (k := k + 73) (slice_getElem? hk (i := 73) rfl)
    (by rw [hsp9']; exact hsp) (val := XmZ2.l0)
    (by rw [hsp9', show (144 : Int64).toBitVec = 144#64 from rfl]
        exact limbs6_word0 (by ecancel using hmem9)) ?_
  -- Offsets 74..76: load XpZ2 from [sp+96] into x4..x9
  refine step_ldp6_sp (k := k + 74)
    (slice_getElem? hk (i := 74) rfl) (slice_getElem? hk (i := 75) rfl) (slice_getElem? hk (i := 76) rfl)
    (by simp_xreg_fast; rw [hsp9']; exact hsp) (x := XpZ2)
    (by simp_xreg_fast; rw [hsp9', show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hmem9) ?_
  -- Offset 77: add x0, x24, #48 (FIRST write to dst.Y — a.Y is no longer needed!)
  refine step_add_imm (k := k + 77) (slice_getElem? hk (i := 77) rfl) ?_
  -- Offset 78: bl __ecp_nistz384_div_by_2 => Y8 at [x24+48], preserving x3 = XmZ2.l0 and ArgLimbs = XpZ2!
  have hmem9_Y := coordSlot_write_ready (inPlace := inPlace) (dst := dst + 48#64) (src := src + 48#64) (a := raw1.Y) (old := old.Y) (by (try dsimp only [CY] at hmem9); ecancel using hmem9)
  refine ops.call_div_by_2 (k := k + 78) (slice_getElem? hk (i := 78) rfl) hY4sqc
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hY4sqreg)
    (old := if inPlace then raw1.Y else old.Y)
    (by simp_xreg_fast; dsimp only [Reg64s.getXReg]; rw [h24_9']
        simp only [show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hmem9_Y)
    fun Y8 s10 hY8c hY8m _ hY8sav hmem10 => ?_
  rcases hY8sav with ⟨⟨_, hsp10, h24_10, h25_10, _, _, _, h29_10, _, hv10⟩,
      h3_10, h4_10, h5_10, h6_10, h7_10, h8_10, h9_10⟩
  (try dsimp only at hsp10 h24_10 h25_10 h29_10 hv10 h3_10 h4_10 h5_10 h6_10 h7_10 h8_10 h9_10 hmem10); simp_xreg_fast at hsp10 h24_10 h25_10 h29_10 hv10 h3_10 h4_10 h5_10 h6_10 h7_10 h8_10 h9_10 hmem10
  have hsp10' : s10.regs.SP.toBitVec = sp := by rw [hsp10]; simp_xreg_fast; exact hsp9'
  have h24_10' : s10.regs.X24.toBitVec = dst := by rw [h24_10]; simp_xreg_fast; exact h24_9'
  have h25_10' : s10.regs.X25.toBitVec = src := by rw [h25_10]; simp_xreg_fast; exact h25_9'
  have h29_10' : s10.regs.X29.toBitVec = fp := by rw [h29_10]; simp_xreg_fast; exact h29_9'
  have h3_10' : s10.regs.X3.toBitVec = XmZ2.l0 := by rw [h3_10]; simp_xreg_fast
  have harg10 : ArgLimbs s10.regs = XpZ2 := by
    dsimp only [ArgLimbs]; rw [h4_10, h5_10, h6_10, h7_10, h8_10, h9_10]; simp_xreg_fast
  (try dsimp only [Reg64s.getXReg] at hmem10); rw [h24_9', show (48 : Int64).toBitVec = 48#64 from rfl] at hmem10
  -- Offset 79: add x2, sp, #144
  refine step_add_imm (k := k + 79) (slice_getElem? hk (i := 79) rfl) ?_
  -- Offset 80: add x0, sp, #96
  refine step_add_imm (k := k + 80) (slice_getElem? hk (i := 80) rfl) ?_
  -- Offset 81: bl __ecp_nistz384_mul_mont => M1 = XpZ2 * XmZ2 at [sp+96]
  let RZ_done : DataMem → Prop :=
    Limbs6At (dst + 96#64) Z3 ⋆ (if inPlace then emp else Limbs6At (src + 96#64) raw1.Z)
  let RY_done_Y8 : DataMem → Prop :=
    Limbs6At (dst + 48#64) Y8 ⋆ (if inPlace then emp else Limbs6At (src + 48#64) raw1.Y)
  have hmem10_clean : s10.dmem =⋆ Owned 48 sp ⋆ Limbs6At (sp + 48#64) Y4 ⋆ Limbs6At (sp + 96#64) XpZ2 ⋆
      Limbs6At (sp + 144#64) XmZ2 ⋆ Limbs6At (sp + 192#64) Y4sq ⋆ Ssave ⋆ CX ⋆ RY_done_Y8 ⋆ RZ_done ⋆ R := by
    dsimp only [RY_done_Y8, RZ_done]; ecancel using hmem10
  refine ops.call_mul_mont (k := k + 81) (slice_getElem? hk (i := 81) rfl) hXpZ2c hXmZ2c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp10']; exact hsp)
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg10)
    (by simp_xreg_fast; exact h3_10')
    (P := Limbs6At (sp + 48#64) Y4 ⋆ Limbs6At (sp + 96#64) XpZ2 ⋆
      Limbs6At (sp + 144#64) XmZ2 ⋆ Limbs6At (sp + 192#64) Y4sq ⋆ Ssave ⋆ CX ⋆ RY_done_Y8 ⋆ RZ_done ⋆ R)
    (old := XpZ2)
    (by simp_xreg_fast; rw [hsp10']; ecancel using hmem10_clean)
    (by intro m hm; simp_xreg_fast
        rw [hsp10', show (144 : Int64).toBitVec = 144#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hsp10', show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hm)
    fun M1 s11 hM1c hM1m hM1reg hM1sav hmem11 => ?_
  rcases hM1sav with ⟨⟨_, hsp11, h24_11, h25_11, _, _, _, h29_11, _, hv11⟩, _⟩
  (try dsimp only at hsp11 h24_11 h25_11 h29_11 hv11 hmem11); simp_xreg_fast at hsp11 h24_11 h25_11 h29_11 hv11 hmem11
  have hsp11' : s11.regs.SP.toBitVec = sp := by rw [hsp11, hsp10']
  have h24_11' : s11.regs.X24.toBitVec = dst := by rw [h24_11, h24_10']
  have h25_11' : s11.regs.X25.toBitVec = src := by rw [h25_11, h25_10']
  have h29_11' : s11.regs.X29.toBitVec = fp := by rw [h29_11, h29_10']
  rw [hsp10', show (96 : Int64).toBitVec = 96#64 from rfl] at hmem11
  -- Offsets 82..87: x10..x15 := M1
  refine step_mov6_reg_to_alt (k := k + 82)
    (slice_getElem? hk (i := 82) rfl) (slice_getElem? hk (i := 83) rfl)
    (slice_getElem? hk (i := 84) rfl) (slice_getElem? hk (i := 85) rfl)
    (slice_getElem? hk (i := 86) rfl) (slice_getElem? hk (i := 87) rfl) fun g12 hg12_alt hg12_reg hg12_sp hg12_o => ?_
  -- Offsets 88..93: x4..x9 := M1
  refine step_mov6_reg_to_arg (k := k + 88)
    (slice_getElem? hk (i := 88) rfl) (slice_getElem? hk (i := 89) rfl)
    (slice_getElem? hk (i := 90) rfl) (slice_getElem? hk (i := 91) rfl)
    (slice_getElem? hk (i := 92) rfl) (slice_getElem? hk (i := 93) rfl) fun g13 hg13_arg hg13_reg hg13_sp hg13_o => ?_
  have hg13_sp' : g13.SP.toBitVec = sp := by rw [hg13_sp, hg12_sp, hsp11']
  have hg13_24 : g13.X24.toBitVec = dst := by
    have h1 := hg13_o .X24 (by simp); have h2 := hg12_o .X24 (by simp)
    dsimp only [Reg64s.getXReg] at h1 h2; rw [h1, h2, h24_11']
  have hg13_25 : g13.X25.toBitVec = src := by
    have h1 := hg13_o .X25 (by simp); have h2 := hg12_o .X25 (by simp)
    dsimp only [Reg64s.getXReg] at h1 h2; rw [h1, h2, h25_11']
  have hg13_29 : g13.X29.toBitVec = fp := by
    have h1 := hg13_o .X29 (by simp); have h2 := hg12_o .X29 (by simp)
    dsimp only [Reg64s.getXReg] at h1 h2; rw [h1, h2, h29_11']
  have hg13_reg' : RegLimbs g13 = M1 := by rw [hg13_reg, hg12_reg, hM1reg]
  have hg13_arg' : ArgLimbs g13 = M1 := by rw [hg13_arg, hg12_reg, hM1reg]
  have hg13_alt' : AltLimbs g13 = M1 := by
    dsimp only [AltLimbs]
    have h10 := hg13_o .X10 (by simp); have h11 := hg13_o .X11 (by simp)
    have h12 := hg13_o .X12 (by simp); have h13 := hg13_o .X13 (by simp)
    have h14 := hg13_o .X14 (by simp); have h15 := hg13_o .X15 (by simp)
    dsimp only [Reg64s.getXReg] at h10 h11 h12 h13 h14 h15
    rw [h10, h11, h12, h13, h14, h15]
    exact hg12_alt.trans hM1reg
  -- Offset 94: add x0, sp, #96
  refine step_add_imm (k := k + 94) (slice_getElem? hk (i := 94) rfl) ?_
  -- Offset 95: bl __ecp_nistz384_add_to => M2 = M1 + M1 at [sp+96] (preserves x0 = sp+96, ArgLimbs = M1)
  refine ops.call_add_to (k := k + 95) (slice_getElem? hk (i := 95) rfl) hM1c hM1c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hg13_reg')
    (by dsimp only [AltLimbs]; simp_xreg_fast; exact hg13_alt')
    (old := M1)
    (by simp_xreg_fast; rw [hg13_sp']
        simp only [show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hmem11)
    fun M2 s14 hM2c hM2m hM2reg hM2sav hmem14 => ?_
  rcases hM2sav with ⟨⟨hx0_14, hsp14, h24_14, h25_14, _, _, _, h29_14, _, hv14⟩,
      _, h4_14, h5_14, h6_14, h7_14, h8_14, h9_14⟩
  (try dsimp only at hx0_14 hsp14 h24_14 h25_14 h29_14 hv14 h4_14 h5_14 h6_14 h7_14 h8_14 h9_14 hmem14); simp_xreg_fast at hx0_14 hsp14 h24_14 h25_14 h29_14 hv14 h4_14 h5_14 h6_14 h7_14 h8_14 h9_14 hmem14
  have hx0_14' : s14.regs.X0.toBitVec = sp + 96#64 := by
    rw [hx0_14]; simp_xreg_fast; rw [hg13_sp', show (96 : Int64).toBitVec = 96#64 from rfl]
  have hsp14' : s14.regs.SP.toBitVec = sp := by rw [hsp14, hg13_sp']
  have h24_14' : s14.regs.X24.toBitVec = dst := by rw [h24_14, hg13_24]
  have h25_14' : s14.regs.X25.toBitVec = src := by rw [h25_14, hg13_25]
  have h29_14' : s14.regs.X29.toBitVec = fp := by rw [h29_14, hg13_29]
  have harg14 : ArgLimbs s14.regs = M1 := by
    dsimp only [ArgLimbs]; rw [h4_14, h5_14, h6_14, h7_14, h8_14, h9_14]; exact hg13_arg'
  rw [hg13_sp', show (96 : Int64).toBitVec = 96#64 from rfl] at hmem14
  -- Offsets 96..101: copy x4..x9 (= M1) into x10..x15
  refine step_mov6_arg_to_alt (k := k + 96)
    (slice_getElem? hk (i := 96) rfl) (slice_getElem? hk (i := 97) rfl)
    (slice_getElem? hk (i := 98) rfl) (slice_getElem? hk (i := 99) rfl)
    (slice_getElem? hk (i := 100) rfl) (slice_getElem? hk (i := 101) rfl) fun g15 hg15_alt hg15_reg hg15_sp hg15_o => ?_
  have hg15_x0 : g15.X0.toBitVec = sp + 96#64 := by
    have := hg15_o .X0 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, hx0_14']
  have hg15_sp' : g15.SP.toBitVec = sp := by rw [hg15_sp, hsp14']
  have hg15_24 : g15.X24.toBitVec = dst := by
    have := hg15_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h24_14']
  have hg15_25 : g15.X25.toBitVec = src := by
    have := hg15_o .X25 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h25_14']
  have hg15_29 : g15.X29.toBitVec = fp := by
    have := hg15_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h29_14']
  have hg15_reg' : RegLimbs g15 = M2 := by rw [hg15_reg, hM2reg]
  have hg15_alt' : AltLimbs g15 = M1 := by rw [hg15_alt, harg14]
  -- Offset 102: ldr x3, [x25] (a.X.l0)
  have hmemX14 : s14.dmem =⋆ Limbs6At src raw1.X ⋆ _ :=
    coordSlot_read (old := old.X) heq_in (by (try dsimp only [CX] at hmem14); ecancel using hmem14)
  refine step_ldr_reg (k := k + 102) (slice_getElem? hk (i := 102) rfl) (val := raw1.X.l0)
    (by dsimp only [Reg64s.getXReg]; rw [hg15_25, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact limbs6_word0 hmemX14) ?_
  -- Offsets 103..105: load Y4 from [sp+48] into x4..x9
  refine step_ldp6_sp (k := k + 103)
    (slice_getElem? hk (i := 103) rfl) (slice_getElem? hk (i := 104) rfl) (slice_getElem? hk (i := 105) rfl)
    (by simp_xreg_fast; rw [hg15_sp']; exact hsp) (x := Y4)
    (by simp_xreg_fast; rw [hg15_sp', show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hmem14) ?_
  -- Offset 106: bl __ecp_nistz384_add_to => M = M2 + M1 at [x0] = [sp+96] (preserves x3 = a.X.l0, ArgLimbs = Y4!)
  refine ops.call_add_to (k := k + 106) (slice_getElem? hk (i := 106) rfl) hM2c hM1c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hg15_reg')
    (by dsimp only [AltLimbs]; simp_xreg_fast; exact hg15_alt')
    (old := M2)
    (by simp_xreg_fast; rw [hg15_x0]; ecancel using hmem14)
    fun M s16 hMc hMm _ hMsav hmem16 => ?_
  rcases hMsav with ⟨⟨_, hsp16, h24_16, h25_16, _, _, _, h29_16, _, hv16⟩,
      h3_16, h4_16, h5_16, h6_16, h7_16, h8_16, h9_16⟩
  (try dsimp only at hsp16 h24_16 h25_16 h29_16 hv16 h3_16 h4_16 h5_16 h6_16 h7_16 h8_16 h9_16 hmem16); simp_xreg_fast at hsp16 h24_16 h25_16 h29_16 hv16 h3_16 h4_16 h5_16 h6_16 h7_16 h8_16 h9_16 hmem16
  have hsp16' : s16.regs.SP.toBitVec = sp := by rw [hsp16]; simp_xreg_fast; exact hg15_sp'
  have h24_16' : s16.regs.X24.toBitVec = dst := by rw [h24_16]; simp_xreg_fast; exact hg15_24
  have h25_16' : s16.regs.X25.toBitVec = src := by rw [h25_16]; simp_xreg_fast; exact hg15_25
  have h29_16' : s16.regs.X29.toBitVec = fp := by rw [h29_16]; simp_xreg_fast; exact hg15_29
  have h3_16' : s16.regs.X3.toBitVec = raw1.X.l0 := by rw [h3_16]; simp_xreg_fast
  have harg16 : ArgLimbs s16.regs = Y4 := by
    dsimp only [ArgLimbs]; rw [h4_16, h5_16, h6_16, h7_16, h8_16, h9_16]; simp_xreg_fast
  rw [hg15_x0] at hmem16
  -- Offset 107: add x2, x25, #0
  refine step_add_imm (k := k + 107) (slice_getElem? hk (i := 107) rfl) ?_
  -- Offset 108: add x0, sp, #48
  refine step_add_imm (k := k + 108) (slice_getElem? hk (i := 108) rfl) ?_
  -- Offset 109: bl __ecp_nistz384_mul_mont => S = Y4 * a.X at [sp+48] (LAST read of a.X!)
  refine ops.call_mul_mont (k := k + 109) (slice_getElem? hk (i := 109) rfl) hY4c hX1c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp16']; exact hsp)
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg16)
    (by simp_xreg_fast; exact h3_16')
    (P := Limbs6At (sp + 48#64) Y4 ⋆ Limbs6At (sp + 96#64) M ⋆
      Limbs6At (sp + 144#64) XmZ2 ⋆ Limbs6At (sp + 192#64) Y4sq ⋆ Ssave ⋆ CX ⋆ RY_done_Y8 ⋆ RZ_done ⋆ R)
    (old := Y4)
    (by simp_xreg_fast; rw [hsp16']; ecancel using hmem16)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h25_16', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact coordSlot_read (old := old.X) heq_in (by dsimp only [CX] at hm; ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hsp16', show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hm)
    fun S s17 hSc hSm hSreg hSsav hmem17 => ?_
  rcases hSsav with ⟨⟨_, hsp17, h24_17, h25_17, _, _, _, h29_17, _, hv17⟩, _⟩
  (try dsimp only at hsp17 h24_17 h25_17 h29_17 hv17 hmem17); simp_xreg_fast at hsp17 h24_17 h25_17 h29_17 hv17 hmem17
  have hsp17' : s17.regs.SP.toBitVec = sp := by rw [hsp17, hsp16']
  have h24_17' : s17.regs.X24.toBitVec = dst := by rw [h24_17, h24_16']
  have h29_17' : s17.regs.X29.toBitVec = fp := by rw [h29_17, h29_16']
  rw [hsp16', show (48 : Int64).toBitVec = 48#64 from rfl] at hmem17
  -- Offsets 110..115: x10..x15 := S
  refine step_mov6_reg_to_alt (k := k + 110)
    (slice_getElem? hk (i := 110) rfl) (slice_getElem? hk (i := 111) rfl)
    (slice_getElem? hk (i := 112) rfl) (slice_getElem? hk (i := 113) rfl)
    (slice_getElem? hk (i := 114) rfl) (slice_getElem? hk (i := 115) rfl) fun g18 hg18_alt hg18_reg hg18_sp hg18_o => ?_
  have hg18_sp' : g18.SP.toBitVec = sp := by rw [hg18_sp, hsp17']
  have hg18_24 : g18.X24.toBitVec = dst := by
    have := hg18_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h24_17']
  have hg18_29 : g18.X29.toBitVec = fp := by
    have := hg18_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h29_17']
  have hg18_reg' : RegLimbs g18 = S := by rw [hg18_reg, hSreg]
  have hg18_alt' : AltLimbs g18 = S := by rw [hg18_alt, hSreg]
  -- Offsets 116..118: load M from [sp+96] into x4..x9
  refine step_ldp6_sp (k := k + 116)
    (slice_getElem? hk (i := 116) rfl) (slice_getElem? hk (i := 117) rfl) (slice_getElem? hk (i := 118) rfl)
    (by rw [hg18_sp']; exact hsp) (x := M)
    (by rw [hg18_sp', show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hmem17) ?_
  -- Offset 119: add x0, sp, #192
  refine step_add_imm (k := k + 119) (slice_getElem? hk (i := 119) rfl) ?_
  -- Offset 120: bl __ecp_nistz384_add_to => S2 = S + S at [sp+192] (preserves ArgLimbs = M!)
  refine ops.call_add_to (k := k + 120) (slice_getElem? hk (i := 120) rfl) hSc hSc
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hg18_reg')
    (by dsimp only [AltLimbs]; simp_xreg_fast; exact hg18_alt')
    (old := Y4sq)
    (by simp_xreg_fast; rw [hg18_sp']
        simp only [show (192 : Int64).toBitVec = 192#64 from rfl]; ecancel using hmem17)
    fun S2 s19 hS2c hS2m _ hS2sav hmem19 => ?_
  rcases hS2sav with ⟨⟨_, hsp19, h24_19, _, _, _, _, h29_19, _, hv19⟩,
      _, h4_19, h5_19, h6_19, h7_19, h8_19, h9_19⟩
  (try dsimp only at hsp19 h24_19 h29_19 hv19 h4_19 h5_19 h6_19 h7_19 h8_19 h9_19 hmem19); simp_xreg_fast at hsp19 h24_19 h29_19 hv19 h4_19 h5_19 h6_19 h7_19 h8_19 h9_19 hmem19
  have hsp19' : s19.regs.SP.toBitVec = sp := by rw [hsp19]; simp_xreg_fast; exact hg18_sp'
  have h24_19' : s19.regs.X24.toBitVec = dst := by rw [h24_19]; simp_xreg_fast; exact hg18_24
  have h29_19' : s19.regs.X29.toBitVec = fp := by rw [h29_19]; simp_xreg_fast; exact hg18_29
  have harg19 : ArgLimbs s19.regs = M := by
    dsimp only [ArgLimbs]; rw [h4_19, h5_19, h6_19, h7_19, h8_19, h9_19]; simp_xreg_fast
  rw [hg18_sp', show (192 : Int64).toBitVec = 192#64 from rfl] at hmem19
  -- Offset 121: add x0, x24, #0 (FIRST write to dst.X!)
  refine step_add_imm (k := k + 121) (slice_getElem? hk (i := 121) rfl) ?_
  -- Offset 122: bl __ecp_nistz384_sqr_mont => Msq = M * M at [x24+0]
  have hmem19_X := coordSlot_write_ready (inPlace := inPlace) (dst := dst) (src := src) (a := raw1.X) (old := old.X) (by (try dsimp only [CX] at hmem19); ecancel using hmem19)
  refine ops.call_sqr_mont (k := k + 122) (slice_getElem? hk (i := 122) rfl) hMc
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg19)
    (old := if inPlace then raw1.X else old.X)
    (by simp_xreg_fast; dsimp only [Reg64s.getXReg]; rw [h24_19']
        simp only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; ecancel using hmem19_X)
    fun Msq s20 hMsqc hMsqm hMsqreg hMsqsav hmem20 => ?_
  rcases hMsqsav with ⟨hx0_20, hsp20, h24_20, _, _, _, _, h29_20, _, hv20⟩
  (try dsimp only at hx0_20 hsp20 h24_20 h29_20 hv20 hmem20); simp_xreg_fast at hx0_20 hsp20 h24_20 h29_20 hv20 hmem20
  have hx0_20' : s20.regs.X0.toBitVec = dst := by
    rw [hx0_20]; simp_xreg_fast; (try dsimp only [Reg64s.getXReg])
    rw [h24_19', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
  have hsp20' : s20.regs.SP.toBitVec = sp := by rw [hsp20, hsp19']
  have h24_20' : s20.regs.X24.toBitVec = dst := by rw [h24_20, h24_19']
  have h29_20' : s20.regs.X29.toBitVec = fp := by rw [h29_20, h29_19']
  (try dsimp only [Reg64s.getXReg] at hmem20)
  rw [h24_19', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at hmem20
  -- Offset 123: add x2, sp, #192
  refine step_add_imm (k := k + 123) (slice_getElem? hk (i := 123) rfl) ?_
  -- Offset 124: bl __ecp_nistz384_sub_from => X3 = Msq - S2 at [x24+0]
  let RX_mid : DataMem → Prop :=
    if inPlace then emp else Limbs6At src raw1.X
  have hmem20_clean : s20.dmem =⋆ Owned 48 sp ⋆ Limbs6At (sp + 48#64) S ⋆ Limbs6At (sp + 96#64) M ⋆
      Limbs6At (sp + 144#64) XmZ2 ⋆ Limbs6At (sp + 192#64) S2 ⋆ Ssave ⋆
      Limbs6At dst Msq ⋆ RX_mid ⋆ RY_done_Y8 ⋆ RZ_done ⋆ R := by
    dsimp only [RX_mid]; ecancel using hmem20
  refine ops.call_sub_from (k := k + 124) (slice_getElem? hk (i := 124) rfl) hMsqc hS2c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hMsqreg)
    (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) S ⋆ Limbs6At (sp + 96#64) M ⋆
      Limbs6At (sp + 144#64) XmZ2 ⋆ Limbs6At (sp + 192#64) S2 ⋆ Ssave ⋆
      Limbs6At dst Msq ⋆ RX_mid ⋆ RY_done_Y8 ⋆ RZ_done ⋆ R)
    (old := Msq)
    hmem20_clean
    (by intro m hm; simp_xreg_fast
        rw [hsp20', show (192 : Int64).toBitVec = 192#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast; rw [hx0_20']; ecancel using hm)
    fun X3 s21 hX3c hX3m hX3reg hX3sav hmem21 => ?_
  rcases hX3sav with ⟨⟨_, hsp21, h24_21, _, _, _, _, h29_21, _, hv21⟩, _⟩
  (try dsimp only at hsp21 h24_21 h29_21 hv21 hmem21); simp_xreg_fast at hsp21 h24_21 h29_21 hv21 hmem21
  have hsp21' : s21.regs.SP.toBitVec = sp := by rw [hsp21, hsp20']
  have h24_21' : s21.regs.X24.toBitVec = dst := by rw [h24_21, h24_20']
  have h29_21' : s21.regs.X29.toBitVec = fp := by rw [h29_21, h29_20']
  rw [hx0_20'] at hmem21
  -- Offset 125: add x2, sp, #48
  refine step_add_imm (k := k + 125) (slice_getElem? hk (i := 125) rfl) ?_
  -- Offset 126: add x0, sp, #48
  refine step_add_imm (k := k + 126) (slice_getElem? hk (i := 126) rfl) ?_
  -- Offset 127: bl __ecp_nistz384_sub_morf => SmX3 = S - X3 at [sp+48] (in-place on [sp+48]!)
  refine ops.call_sub_morf (k := k + 127) (slice_getElem? hk (i := 127) rfl) hSc hX3c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hX3reg)
    (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) S ⋆ Limbs6At (sp + 96#64) M ⋆
      Limbs6At (sp + 144#64) XmZ2 ⋆ Limbs6At (sp + 192#64) S2 ⋆ Ssave ⋆
      Limbs6At dst X3 ⋆ RX_mid ⋆ RY_done_Y8 ⋆ RZ_done ⋆ R)
    (old := S)
    (by ecancel using hmem21)
    (by intro m hm; simp_xreg_fast
        rw [hsp21', show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hsp21', show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hm)
    fun SmX3 s22 hSmX3c hSmX3m hSmX3reg hSmX3sav hmem22 => ?_
  rcases hSmX3sav with ⟨⟨hx0_22, hsp22, h24_22, _, _, _, _, h29_22, _, hv22⟩, _⟩
  (try dsimp only at hx0_22 hsp22 h24_22 h29_22 hv22 hmem22); simp_xreg_fast at hx0_22 hsp22 h24_22 h29_22 hv22 hmem22
  have hx0_22' : s22.regs.X0.toBitVec = sp + 48#64 := by
    rw [hx0_22]; simp_xreg_fast; rw [hsp21', show (48 : Int64).toBitVec = 48#64 from rfl]
  have hsp22' : s22.regs.SP.toBitVec = sp := by rw [hsp22, hsp21']
  have h24_22' : s22.regs.X24.toBitVec = dst := by rw [h24_22, h24_21']
  have h29_22' : s22.regs.X29.toBitVec = fp := by rw [h29_22, h29_21']
  rw [hsp21', show (48 : Int64).toBitVec = 48#64 from rfl] at hmem22
  -- Offset 128: ldr x3, [sp, #96] (M.l0)
  refine step_ldr_sp (k := k + 128) (slice_getElem? hk (i := 128) rfl)
    (by rw [hsp22']; exact hsp) (val := M.l0)
    (by rw [hsp22', show (96 : Int64).toBitVec = 96#64 from rfl]
        exact limbs6_word0 (by ecancel using hmem22)) ?_
  -- Offsets 129..134: copy SmX3 (x16..x22) into x4..x9
  refine step_mov6_reg_to_arg (k := k + 129)
    (slice_getElem? hk (i := 129) rfl) (slice_getElem? hk (i := 130) rfl)
    (slice_getElem? hk (i := 131) rfl) (slice_getElem? hk (i := 132) rfl)
    (slice_getElem? hk (i := 133) rfl) (slice_getElem? hk (i := 134) rfl) fun g23 hg23_arg _ hg23_sp hg23_o => ?_
  have hg23_x0 : g23.X0.toBitVec = sp + 48#64 := by
    have := hg23_o .X0 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, hx0_22']
  have hg23_x3 : g23.X3.toBitVec = M.l0 := by
    have := hg23_o .X3 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this]
  have hg23_sp' : g23.SP.toBitVec = sp := by rw [hg23_sp]; simp_xreg_fast; exact hsp22'
  have hg23_24 : g23.X24.toBitVec = dst := by
    have := hg23_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h24_22']
  have hg23_29 : g23.X29.toBitVec = fp := by
    have := hg23_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h29_22']
  have hg23_arg' : ArgLimbs g23 = SmX3 := by
    rw [hg23_arg]; dsimp only [RegLimbs]; simp_xreg_fast; exact hSmX3reg
  -- Offset 135: add x2, sp, #96
  refine step_add_imm (k := k + 135) (slice_getElem? hk (i := 135) rfl) ?_
  -- Offset 136: bl __ecp_nistz384_mul_mont => MSmX3 = SmX3 * M at [x0] = [sp+48]
  refine ops.call_mul_mont (k := k + 136) (slice_getElem? hk (i := 136) rfl) hSmX3c hMc
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hg23_sp']; exact hsp)
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact hg23_arg')
    (by simp_xreg_fast; exact hg23_x3)
    (P := Limbs6At (sp + 48#64) SmX3 ⋆ Limbs6At (sp + 96#64) M ⋆
      Limbs6At (sp + 144#64) XmZ2 ⋆ Limbs6At (sp + 192#64) S2 ⋆ Ssave ⋆
      Limbs6At dst X3 ⋆ RX_mid ⋆ RY_done_Y8 ⋆ RZ_done ⋆ R)
    (old := SmX3)
    (by simp_xreg_fast; rw [hg23_sp']; ecancel using hmem22)
    (by intro m hm; simp_xreg_fast
        rw [hg23_sp', show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast; rw [hg23_x0]; ecancel using hm)
    fun MSmX3 s24 hMSmX3c hMSmX3m hMSmX3reg hMSmX3sav hmem24 => ?_
  rcases hMSmX3sav with ⟨⟨_, hsp24, h24_24, _, _, _, _, h29_24, _, hv24⟩, _⟩
  (try dsimp only at hsp24 h24_24 h29_24 hv24 hmem24); simp_xreg_fast at hsp24 h24_24 h29_24 hv24 hmem24
  have h24_24' : s24.regs.X24.toBitVec = dst := by rw [h24_24, hg23_24]
  have h29_24' : s24.regs.X29.toBitVec = fp := by rw [h29_24, hg23_29]
  rw [hg23_sp', hg23_x0] at hmem24
  -- Offset 137: add x2, x24, #48
  refine step_add_imm (k := k + 137) (slice_getElem? hk (i := 137) rfl) ?_
  -- Offset 138: add x0, x24, #48
  refine step_add_imm (k := k + 138) (slice_getElem? hk (i := 138) rfl) ?_
  -- Offset 139: bl __ecp_nistz384_sub_from => Y3 = MSmX3 - Y8 at [x24+48] (in-place on [x24+48]!)
  let RY_mid : DataMem → Prop := if inPlace then emp else Limbs6At (src + 48#64) raw1.Y
  have hmem24_clean : s24.dmem =⋆ Owned 48 sp ⋆ Limbs6At (sp + 48#64) MSmX3 ⋆ Limbs6At (sp + 96#64) M ⋆
      Limbs6At (sp + 144#64) XmZ2 ⋆ Limbs6At (sp + 192#64) S2 ⋆ Ssave ⋆
      Limbs6At dst X3 ⋆ RX_mid ⋆ Limbs6At (dst + 48#64) Y8 ⋆ RY_mid ⋆ RZ_done ⋆ R := by
    dsimp only [RY_done_Y8, RY_mid] at hmem24 ⊢; ecancel using hmem24
  refine ops.call_sub_from (k := k + 139) (slice_getElem? hk (i := 139) rfl) hMSmX3c hY8c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hMSmX3reg)
    (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) MSmX3 ⋆ Limbs6At (sp + 96#64) M ⋆
      Limbs6At (sp + 144#64) XmZ2 ⋆ Limbs6At (sp + 192#64) S2 ⋆ Ssave ⋆
      Limbs6At dst X3 ⋆ RX_mid ⋆ Limbs6At (dst + 48#64) Y8 ⋆ RY_mid ⋆ RZ_done ⋆ R)
    (old := Y8)
    hmem24_clean
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h24_24', show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h24_24', show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hm)
    fun Y3 s25 hY3c hY3m _ hY3sav hmem25 => ?_
  rcases hY3sav with ⟨⟨_, _, _, _, _, _, _, h29_25, _, hv25⟩, _⟩
  (try dsimp only at h29_25 hv25 hmem25); simp_xreg_fast at h29_25 hv25 hmem25
  have h29_25' : s25.regs.X29.toBitVec = fp := by rw [h29_25, h29_24']
  (try dsimp only [Reg64s.getXReg] at hmem25); rw [h24_24', show (48 : Int64).toBitVec = 48#64 from rfl] at hmem25
  -- Pack the 4 scratch slots back into `Owned 240 sp`, and pack `X3, Y3, Z3` into `JacOut`!
  let raw3 : RawJacobianPoint := ⟨X3, Y3, Z3⟩
  have hmem25_packed : s25.dmem =⋆ Ssave ⋆ (Owned 240 sp ⋆ JacOut inPlace dst src raw1 raw3 ⋆ R) := by
    have h1 := words6_to_owned48 (a := sp + 48#64) (x := MSmX3) (by ecancel using hmem25)
    have h2 := words6_to_owned48 (a := sp + 96#64) (x := M) (by ecancel using h1)
    have h3 := words6_to_owned48 (a := sp + 144#64) (x := XmZ2) (by ecancel using h2)
    have h4 := words6_to_owned48 (a := sp + 192#64) (x := S2) (by ecancel using h3)
    rw [owned_240_split, jacOut_split]
    cases inPlace <;> simp only [RX_mid, RY_mid, RZ_done, raw3, Bool.false_eq_true, ↓reduceIte] at h4 ⊢ <;>
      ecancel using h4
  -- Offsets 140..147: restore96EpiloguePoint
  refine step_call_slice (k := k + 140)
    (restore96EpiloguePoint_spec L ra r29 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28
      (Owned 240 sp ⋆ JacOut inPlace dst src raw1 raw3 ⋆ R))
    (by refine ⟨by rw [h29_25']; exact hfp, by rw [h29_25']; dsimp only [Ssave] at hmem25_packed; exact hmem25_packed⟩)
    ?_
    (slice_of_slice hk (off := 140) (sub := restore96EpiloguePoint) rfl (by decide))
  rintro s26 ⟨hsp26, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hv26, hm26⟩
  rw [h29_25'] at hsp26 hm26
  have hrep3 : JacobianRep raw3 (P + P) := by
    apply EccAlgebra.point_double_algebra hrep1 hX3c hY3c hZ3c (Y8 := Y8.toFpMont)
    · rw [hY8m, hY4sqm, hY4m, hY2m]; ring
    · rw [hZ3m, hYZm]; ring
    · dsimp only [raw3]; rw [hX3m, hMsqm, hS2m, hMm, hM2m, hM1m, hXpZ2m, hXmZ2m, hZ2m, hSm, hY4m, hY2m]; ring
    · dsimp only [raw3]; rw [hY3m, hMSmX3m, hSmX3m, hMm, hM2m, hM1m, hXpZ2m, hXmZ2m, hZ2m, hSm, hY4m, hY2m]; ring
  refine ⟨rfl, raw3, hrep3, hsp26, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    by rw [hv26, hv25, hv24, hv22, hv21, hv20, hv19, hv17, hv16, hv14, hv11, hv10, hv9, hv8, hv7, hv6, hv5, hv4, hv3, hv2],
    by dsimp only [sp, fp, dst, src] at hm26; ecancel using hm26⟩

/-! ### Top-level AAPCS64 specifications for `ecp_nistz384_point_double` (336B stack) -/

theorem ecp_nistz384_point_double_spec_general {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_point_double.length = Asm.ecp_nistz384_point_double)
    {hmem_entry : "ecp_nistz384_point_double" ∈ Kraken.Program.labels prog}
    (ops : FieldOps (L := L) (prog := prog))
    [Fact p.Prime]
    (inPlace : Bool) (raw1 old : RawJacobianPoint) (P : JacobianPoint)
    (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t =>
        JacobianRep raw1 P ∧
        (inPlace = true → t.regs.X0.toBitVec = t.regs.X1.toBitVec) ∧
        AAPCS64.Call 336 (JacIn inPlace t.regs.X0.toBitVec t.regs.X1.toBitVec raw1 old ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint,
        JacobianRep raw3 (P + P) ∧
        FullRet 336 (JacOut inPlace t.regs.X0.toBitVec t.regs.X1.toBitVec raw1 raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_double") hmem_entry L := by
  rw [callSpec_eq_of_getElem? (slice_getElem? hk (i := 0) rfl)]
  rintro t ⟨hrep1, heq_in, hsp, hlr, hmem⟩
  rw [show (336 : Nat) = 240 + 96 from rfl, reserve_split_frame 240 96 t.regs.SP.toBitVec (by omega)] at hmem
  -- Offset 0: label
  refine step_label (slice_getElem? hk (i := 0) rfl) ?_
  -- Offsets 1..7: save96Prologue
  refine step_fragment_slice (k := k + 1) (k' := k + 8)
    (save96Prologue_spec L (Owned 240 (t.regs.SP.toBitVec - 336#64) ⋆
      JacIn inPlace t.regs.X0.toBitVec t.regs.X1.toBitVec raw1 old ⋆ R))
    ⟨hsp, by ecancel using hmem⟩ ?_ rfl
    (slice_of_slice hk (off := 1) (sub := save96Prologue) rfl (by decide))
  rintro s1 ⟨hr1, hv1, hm1⟩
  -- Offset 8: sub sp, sp, #240
  refine step_sub_imm (k := k + 8) (slice_getElem? hk (i := 8) rfl) ?_
  have hsp_sub : (s1.regs.SP.toBitVec - (240 : Int64).toBitVec) = t.regs.SP.toBitVec - 336#64 := by
    rw [hr1]; simp_xreg_fast; rw [show (240 : Int64).toBitVec = 240#64 from rfl]; bv_omega
  have hfp_eq : s1.regs.X29.toBitVec = t.regs.SP.toBitVec - 96#64 := by
    rw [hr1]; simp_xreg_fast
  have hx0_eq : s1.regs.X0.toBitVec = t.regs.X0.toBitVec := by
    rw [hr1]; simp_xreg_fast
  have hx1_eq : s1.regs.X1.toBitVec = t.regs.X1.toBitVec := by
    rw [hr1]; simp_xreg_fast
  refine eventually_weaken _ _ _ _ ?_
    (double_shortcut_spec hk ops inPlace raw1 old P ra
      t.regs.X29.toBitVec t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec
      t.regs.X22.toBitVec t.regs.X23.toBitVec t.regs.X24.toBitVec t.regs.X25.toBitVec
      t.regs.X26.toBitVec t.regs.X27.toBitVec t.regs.X28.toBitVec R _
      hrep1
      (by simp_xreg_fast; rw [hx0_eq, hx1_eq]; exact heq_in)
      (by dsimp only [EntryAligned]; simp_xreg_fast
          rw [hsp_sub]; exact aligned16_sub hsp (by decide))
      (by simp_xreg_fast; rw [hfp_eq]; exact aligned16_sub hsp (by decide))
      (by simp_xreg_fast
          rw [hsp_sub, hfp_eq, hx0_eq, hx1_eq, ← hlr]; ecancel using hm1))
  rintro ⟨st, pc⟩ ⟨hpc, raw3, hrep3, hsp', h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hv', hm'⟩
  (try dsimp only at hsp' hv' hm'); simp_xreg_fast at hsp' hv' hm'
  rw [hfp_eq] at hsp'
  rw [hsp_sub, hfp_eq, hx0_eq, hx1_eq] at hm'
  refine ⟨hpc, raw3, hrep3,
    ⟨⟨by rw [hsp']; bv_omega,
      ⟨UInt64.eq_of_toBitVec_eq h19, UInt64.eq_of_toBitVec_eq h20,
       UInt64.eq_of_toBitVec_eq h21, UInt64.eq_of_toBitVec_eq h22,
       UInt64.eq_of_toBitVec_eq h23, UInt64.eq_of_toBitVec_eq h24,
       UInt64.eq_of_toBitVec_eq h25, UInt64.eq_of_toBitVec_eq h26,
       UInt64.eq_of_toBitVec_eq h27, UInt64.eq_of_toBitVec_eq h28,
       UInt64.eq_of_toBitVec_eq h29⟩,
      by rw [show (336 : Nat) = 240 + 96 from rfl, reserve_split_frame 240 96 t.regs.SP.toBitVec (by omega)]
         ecancel using hm'⟩,
     by dsimp only [SavedVRegs]; rw [hv', hv1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

theorem ecp_nistz384_point_double_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_point_double.length = Asm.ecp_nistz384_point_double)
    {hmem_entry : "ecp_nistz384_point_double" ∈ Kraken.Program.labels prog}
    (ops : FieldOps (L := L) (prog := prog))
    [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧
        AAPCS64.Call 336 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + P) ∧
        FullRet 336 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_double") hmem_entry L := by
  intro t ⟨hrep1, hcall⟩
  exact ecp_nistz384_point_double_spec_general hk (hmem_entry := hmem_entry) ops false raw1 old P ra R t
    ⟨hrep1, fun h => Bool.noConfusion h, hcall⟩

theorem ecp_nistz384_point_double_inplace_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_point_double.length = Asm.ecp_nistz384_point_double)
    {hmem_entry : "ecp_nistz384_point_double" ∈ Kraken.Program.labels prog}
    (ops : FieldOps (L := L) (prog := prog))
    [Fact p.Prime]
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.X0 = t.regs.X1 ∧
        AAPCS64.Call 336 (JacAt t.regs.X0.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + P) ∧
        FullRet 336 (JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_double") hmem_entry L := by
  intro t ⟨hrep1, heq, hcall⟩
  exact ecp_nistz384_point_double_spec_general hk (hmem_entry := hmem_entry) ops true raw1 raw1 P ra R t
    ⟨hrep1, fun _ => congrArg UInt64.toBitVec heq, hcall⟩

end P384.PointDouble
