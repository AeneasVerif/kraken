import P384AArch64.PointDouble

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
open P384.PointDouble (CoordSlot JacIn JacOut jacIn_split jacOut_split coordSlot_read coordSlot_write_ready limbs6_word0)

namespace P384.PointAddAffine

/-! ### 12-limb zero-test mask for affine point `(raw2.X, raw2.Y)` -/

private theorem step_nonzero_mask12 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    (h0  : prog[k]?      = some (.instr ⟨.W64, .ORR_s (.low (.reg .X16) .W64) (.low (.reg .X16) .W64) ⟨.low (.reg .X17) .W64, 0, .LSL⟩⟩))
    (h1  : prog[k + 1]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X19) .W64) (.low (.reg .X19) .W64) ⟨.low (.reg .X20) .W64, 0, .LSL⟩⟩))
    (h2  : prog[k + 2]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X21) .W64) (.low (.reg .X21) .W64) ⟨.low (.reg .X22) .W64, 0, .LSL⟩⟩))
    (h3  : prog[k + 3]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X10) .W64) (.low (.reg .X10) .W64) ⟨.low (.reg .X11) .W64, 0, .LSL⟩⟩))
    (h4  : prog[k + 4]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X12) .W64) (.low (.reg .X12) .W64) ⟨.low (.reg .X13) .W64, 0, .LSL⟩⟩))
    (h5  : prog[k + 5]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X14) .W64) (.low (.reg .X14) .W64) ⟨.low (.reg .X15) .W64, 0, .LSL⟩⟩))
    (h6  : prog[k + 6]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X16) .W64) (.low (.reg .X16) .W64) ⟨.low (.reg .X19) .W64, 0, .LSL⟩⟩))
    (h7  : prog[k + 7]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X10) .W64) (.low (.reg .X10) .W64) ⟨.low (.reg .X12) .W64, 0, .LSL⟩⟩))
    (h8  : prog[k + 8]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X16) .W64) (.low (.reg .X16) .W64) ⟨.low (.reg .X21) .W64, 0, .LSL⟩⟩))
    (h9  : prog[k + 9]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X10) .W64) (.low (.reg .X10) .W64) ⟨.low (.reg .X14) .W64, 0, .LSL⟩⟩))
    (h10 : prog[k + 10]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X28) .W64) (.low (.reg .X16) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    (h11 : prog[k + 11]? = some (.instr ⟨.W64, .SUBS_e (.low .XZR .W64) (.low (.reg .X28) .W64) (.imm ⟨.int64 0, .S0⟩)⟩))
    (h12 : prog[k + 12]? = some (.instr ⟨.W64, .CSINV (.low (.reg .X28) .W64) (.low .XZR .W64) (.low .XZR .W64) .EQ⟩))
    {s : MachineData} {x y : Limbs6} {post : @Post MachineState}
    (hx : RegLimbs s.regs = x) (hy : AltLimbs s.regs = y)
    (hk : ∀ (g : Reg64s) (st : StatusFlags),
      g.X28.toBitVec = (if !decide (x = .zero ∧ y = .zero) then 0xffffffffffffffff#64 else 0#64) →
      ArgLimbs g = ArgLimbs s.regs → g.SP = s.regs.SP →
      g.X24 = s.regs.X24 → g.X25 = s.regs.X25 → g.X26 = s.regs.X26 →
      g.X27 = s.regs.X27 → g.X29 = s.regs.X29 →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 13)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hx0 : s.regs.X16.toBitVec = x.l0 := by rw [← hx]; rfl
  have hx1 : s.regs.X17.toBitVec = x.l1 := by rw [← hx]; rfl
  have hx2 : s.regs.X19.toBitVec = x.l2 := by rw [← hx]; rfl
  have hx3 : s.regs.X20.toBitVec = x.l3 := by rw [← hx]; rfl
  have hx4 : s.regs.X21.toBitVec = x.l4 := by rw [← hx]; rfl
  have hx5 : s.regs.X22.toBitVec = x.l5 := by rw [← hx]; rfl
  have hy0 : s.regs.X10.toBitVec = y.l0 := by rw [← hy]; rfl
  have hy1 : s.regs.X11.toBitVec = y.l1 := by rw [← hy]; rfl
  have hy2 : s.regs.X12.toBitVec = y.l2 := by rw [← hy]; rfl
  have hy3 : s.regs.X13.toBitVec = y.l3 := by rw [← hy]; rfl
  have hy4 : s.regs.X14.toBitVec = y.l4 := by rw [← hy]; rfl
  have hy5 : s.regs.X15.toBitVec = y.l5 := by rw [← hy]; rfl
  refine step_orr_rr h0 ?_; refine step_orr_rr h1 ?_; refine step_orr_rr h2 ?_
  refine step_orr_rr h3 ?_; refine step_orr_rr h4 ?_; refine step_orr_rr h5 ?_
  refine step_orr_rr h6 ?_; refine step_orr_rr h7 ?_; refine step_orr_rr h8 ?_
  refine step_orr_rr h9 ?_; refine step_orr_rr h10 ?_
  refine step_subs_imm h11 fun st hst => ?_
  refine step_csinv h12 ?_
  have hz : st.z = decide (x = .zero ∧ y = .zero) := by
    rw [hst]; simp_xreg_fast; dsimp only [Reg64s.getXReg]
    rw [hx0, hx1, hx2, hx3, hx4, hx5, hy0, hy1, hy2, hy3, hy4, hy5,
        show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.sub_zero]
    have hor : ((((x.l0 ||| x.l1) ||| (x.l2 ||| x.l3)) ||| (x.l4 ||| x.l5)) |||
                (((y.l0 ||| y.l1) ||| (y.l2 ||| y.l3)) ||| (y.l4 ||| y.l5))) =
        (x.l0 ||| x.l1 ||| x.l2 ||| x.l3 ||| x.l4 ||| x.l5) |||
        (y.l0 ||| y.l1 ||| y.l2 ||| y.l3 ||| y.l4 ||| y.l5) := by simp only [BitVec.or_assoc]
    rw [hor]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, BitVec.or_eq_zero_iff,
        EccAlgebra.limbs6_or64_eq_zero_iff, EccAlgebra.limbs6_or64_eq_zero_iff]
  refine hk _ st
    (by simp_xreg_fast; simp only [CondCode.interp, hz]
        cases decide (x = .zero ∧ y = .zero) <;> decide)
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)

/-! ### Top-level AAPCS64 specifications for `ecp_nistz384_point_add_affine` (624B stack) -/

set_option maxHeartbeats 1200000 in
theorem ecp_nistz384_point_add_affine_spec_general {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_point_add_affine.length = Asm.ecp_nistz384_point_add_affine)
    {hmem_entry : "ecp_nistz384_point_add_affine" ∈ Kraken.Program.labels prog}
    {lone_mont : Int64}
    (hlone : L.label? ".Lone_mont" = some lone_mont)
    (ops : FieldOps (L := L) (prog := prog))
    [Fact p.Prime]
    (inPlace : Bool) (raw1 old : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint)
    (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t =>
        JacobianRep raw1 P ∧ AffineRep raw2 Q ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        (inPlace = true → t.regs.X0.toBitVec = t.regs.X1.toBitVec) ∧
        AAPCS64.Call 624
          (LONE_montAt lone_mont.toBitVec ⋆
           AffAt t.regs.X2.toBitVec raw2 ⋆
           JacIn inPlace t.regs.X0.toBitVec t.regs.X1.toBitVec raw1 old ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint,
        JacobianRep raw3 (P + Q.toJacobian) ∧
        FullRet 624
          (LONE_montAt lone_mont.toBitVec ⋆
           AffAt t.regs.X2.toBitVec raw2 ⋆
           JacOut inPlace t.regs.X0.toBitVec t.regs.X1.toBitVec raw1 raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add_affine") hmem_entry L := by
  rw [callSpec_eq_of_getElem? (slice_getElem? hk (i := 0) rfl)]
  rintro t ⟨hrep1, hrep2, hpre, heq_in, hsp, hlr, hmem⟩
  have hX1c : raw1.X.Canonical := hrep1.1
  have hY1c : raw1.Y.Canonical := hrep1.2.1
  have hZ1c : raw1.Z.Canonical := hrep1.2.2.1
  have hX2c : raw2.X.Canonical := hrep2.1
  have hY2c : raw2.Y.Canonical := hrep2.2.1
  let sp0 := t.regs.SP.toBitVec
  let fp := sp0 - 96#64
  let sp := sp0 - 624#64
  let dst := t.regs.X0.toBitVec
  let p1 := t.regs.X1.toBitVec
  let p2 := t.regs.X2.toBitVec
  let p1z : Bool := decide (raw1.Z = .zero)
  let p2z : Bool := decide (raw2.X = .zero ∧ raw2.Y = .zero)
  let m27 : BitVec 64 := if !p1z then 0xffffffffffffffff#64 else 0#64
  let m28 : BitVec 64 := if !p2z then 0xffffffffffffffff#64 else 0#64
  let Ssave := Save96At fp t.regs.X29.toBitVec t.regs.X30.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
      t.regs.X23.toBitVec t.regs.X24.toBitVec t.regs.X25.toBitVec t.regs.X26.toBitVec
      t.regs.X27.toBitVec t.regs.X28.toBitVec
  let L1 := LONE_montAt lone_mont.toBitVec
  let CX := CoordSlot inPlace dst p1 raw1.X old.X
  let CY := CoordSlot inPlace (dst + 48#64) (p1 + 48#64) raw1.Y old.Y
  let CZ := CoordSlot inPlace (dst + 96#64) (p1 + 96#64) raw1.Z old.Z
  have heqY : inPlace = true → dst + 48#64 = p1 + 48#64 := fun h => congrArg (· + 48#64) (heq_in h)
  have heqZ : inPlace = true → dst + 96#64 = p1 + 96#64 := fun h => congrArg (· + 96#64) (heq_in h)
  let Base := L1 ⋆ Limbs6At p2 raw2.X ⋆ Limbs6At (p2 + 48#64) raw2.Y ⋆ CX ⋆ CY ⋆ CZ ⋆ R
  rw [show (624 : Nat) = 528 + 96 from rfl, reserve_split_frame 528 96 sp0 (by omega)] at hmem
  -- Offset 0: label
  refine step_label (slice_getElem? hk (i := 0) rfl) ?_
  -- Offsets 1..7: save96Prologue
  refine step_fragment_slice (k := k + 1) (k' := k + 8)
    (save96Prologue_spec L (Owned 528 sp ⋆ L1 ⋆ AffAt p2 raw2 ⋆ JacIn inPlace dst p1 raw1 old ⋆ R))
    ⟨hsp, by dsimp only [L1, sp, sp0]; ecancel using hmem⟩ ?_ rfl
    (slice_of_slice hk (off := 1) (sub := save96Prologue) rfl (by decide))
  rintro s1 ⟨hr1, hv1, hm1⟩
  change s1.dmem =⋆ Ssave ⋆ (Owned 528 sp ⋆ L1 ⋆ AffAt p2 raw2 ⋆ JacIn inPlace dst p1 raw1 old ⋆ R) at hm1
  -- Unpack 528B scratch into Owned 48 sp + 10 scratch slots (sp+48 .. sp+480)
  rw [owned_528_split, jacIn_split] at hm1
  dsimp only [AffAt] at hm1
  rcases owned48_to_limbs6 (a := sp + 48#64)  (by ecancel using hm1) with ⟨sc48,  ha1⟩
  rcases owned48_to_limbs6 (a := sp + 96#64)  (by ecancel using ha1) with ⟨sc96,  ha2⟩
  rcases owned48_to_limbs6 (a := sp + 144#64) (by ecancel using ha2) with ⟨sc144, ha3⟩
  rcases owned48_to_limbs6 (a := sp + 192#64) (by ecancel using ha3) with ⟨sc192, ha4⟩
  rcases owned48_to_limbs6 (a := sp + 240#64) (by ecancel using ha4) with ⟨sc240, ha5⟩
  rcases owned48_to_limbs6 (a := sp + 288#64) (by ecancel using ha5) with ⟨sc288, ha6⟩
  rcases owned48_to_limbs6 (a := sp + 336#64) (by ecancel using ha6) with ⟨sc336, ha7⟩
  rcases owned48_to_limbs6 (a := sp + 384#64) (by ecancel using ha7) with ⟨sc384, ha8⟩
  rcases owned48_to_limbs6 (a := sp + 432#64) (by ecancel using ha8) with ⟨sc432, ha9⟩
  rcases owned48_to_limbs6 (a := sp + 480#64) (by ecancel using ha9) with ⟨sc480, hm_init⟩
  have hsp_sub : (s1.regs.SP.toBitVec - (528 : Int64).toBitVec) = sp := by
    rw [hr1]; dsimp only [sp, sp0]; simp_xreg_fast
    rw [show (528 : Int64).toBitVec = 528#64 from rfl]; bv_omega
  have hsp_al : sp.toNat % 16 = 0 := aligned16_sub hsp (by decide)
  have hfp_al : fp.toNat % 16 = 0 := aligned16_sub hsp (by decide)
  -- Offset 8: sub sp, sp, #528
  refine step_sub_imm (k := k + 8) (slice_getElem? hk (i := 8) rfl) ?_
  -- Offsets 9..11: mov x24,x0; mov x25,x1; mov x26,x2
  refine step_orr_rr (k := k + 9)  (slice_getElem? hk (i := 9)  rfl) ?_
  refine step_orr_rr (k := k + 10) (slice_getElem? hk (i := 10) rfl) ?_
  refine step_orr_rr (k := k + 11) (slice_getElem? hk (i := 11) rfl) ?_
  -- Offsets 12..14: ldp x4..x9, [x1, #96..#128] (raw1.Z)
  have hm_Z1 : s1.dmem =⋆ Limbs6At (p1 + 96#64) raw1.Z ⋆ _ :=
    coordSlot_read (old := old.Z) heqZ (by ecancel using hm_init)
  refine step_ldp6_reg (k := k + 12)
    (slice_getElem? hk (i := 12) rfl) (slice_getElem? hk (i := 13) rfl) (slice_getElem? hk (i := 14) rfl)
    (by decide) (by decide) (by decide) (by decide) (x := raw1.Z)
    (by simp_xreg_fast; rw [hr1]; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        simp only [show (96 : Int64).toBitVec = 96#64 from rfl]; dsimp only [p1] at hm_Z1; ecancel using hm_Z1) ?_
  -- Offsets 15..21: step_nonzero_mask6 (dst := .X27) => x27 = mask(!decide(raw1.Z = .zero))
  refine step_nonzero_mask6 (k := k + 15) (dst := .X27)
    (slice_getElem? hk (i := 15) rfl) (slice_getElem? hk (i := 16) rfl)
    (slice_getElem? hk (i := 17) rfl) (slice_getElem? hk (i := 18) rfl)
    (slice_getElem? hk (i := 19) rfl) (slice_getElem? hk (i := 20) rfl)
    (slice_getElem? hk (i := 21) rfl) (by simp)
    (x := raw1.Z) (by dsimp only [ArgLimbs]; simp_xreg_fast)
    fun g1 _ hg1_27 hg1_arg hg1_sp hg1_o => ?_
  have hg1_sp' : g1.SP.toBitVec = sp := by
    rw [hg1_sp]; simp_xreg_fast; exact hsp_sub
  have hg1_24 : g1.X24.toBitVec = dst := by
    have := hg1_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; rw [this, hr1]; simp_xreg_fast; simp [dst]
  have hg1_25 : g1.X25.toBitVec = p1 := by
    have := hg1_o .X25 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; rw [this, hr1]; simp_xreg_fast; simp [p1]
  have hg1_26 : g1.X26.toBitVec = p2 := by
    have := hg1_o .X26 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; rw [this, hr1]; simp_xreg_fast; simp [p2]
  have hg1_2 : g1.X2.toBitVec = p2 := by
    have := hg1_o .X2 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; rw [this, hr1]; simp_xreg_fast; rfl
  have hg1_29 : g1.X29.toBitVec = fp := by
    have := hg1_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; rw [this, hr1]; simp_xreg_fast; rfl
  -- Offsets 22..24: ldp x16..x22, [x2, #0..#32] (raw2.X)
  refine step_ldp6_reg (k := k + 22)
    (slice_getElem? hk (i := 22) rfl) (slice_getElem? hk (i := 23) rfl) (slice_getElem? hk (i := 24) rfl)
    (by decide) (by decide) (by decide) (by decide) (x := raw2.X)
    (by dsimp only [Reg64s.getXReg]; rw [hg1_2, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        ecancel using hm_init) ?_
  -- Offsets 25..27: ldp x10..x15, [x2, #48..#80] (raw2.Y)
  refine step_ldp6_reg (k := k + 25)
    (slice_getElem? hk (i := 25) rfl) (slice_getElem? hk (i := 26) rfl) (slice_getElem? hk (i := 27) rfl)
    (by decide) (by decide) (by decide) (by decide) (x := raw2.Y)
    (by dsimp only [Reg64s.getXReg]; simp_xreg_fast; rw [hg1_2, show (48 : Int64).toBitVec = 48#64 from rfl]
        ecancel using hm_init) ?_
  -- Offsets 28..40: step_nonzero_mask12 => x28 = mask(!decide(raw2.X = .zero ∧ raw2.Y = .zero))
  refine step_nonzero_mask12 (k := k + 28)
    (slice_getElem? hk (i := 28) rfl) (slice_getElem? hk (i := 29) rfl)
    (slice_getElem? hk (i := 30) rfl) (slice_getElem? hk (i := 31) rfl)
    (slice_getElem? hk (i := 32) rfl) (slice_getElem? hk (i := 33) rfl)
    (slice_getElem? hk (i := 34) rfl) (slice_getElem? hk (i := 35) rfl)
    (slice_getElem? hk (i := 36) rfl) (slice_getElem? hk (i := 37) rfl)
    (slice_getElem? hk (i := 38) rfl) (slice_getElem? hk (i := 39) rfl)
    (slice_getElem? hk (i := 40) rfl)
    (x := raw2.X) (y := raw2.Y)
    (by dsimp only [RegLimbs]; simp_xreg_fast) (by dsimp only [AltLimbs]; simp_xreg_fast)
    fun g2 _ hg2_28 hg2_arg hg2_sp hg2_24 hg2_25 hg2_26 hg2_27 hg2_29 => ?_
  have hg2_sp' : g2.SP.toBitVec = sp := by rw [hg2_sp]; simp_xreg_fast; exact hg1_sp'
  have hg2_24' : g2.X24.toBitVec = dst := by rw [hg2_24]; simp_xreg_fast; exact hg1_24
  have hg2_25' : g2.X25.toBitVec = p1 := by rw [hg2_25]; simp_xreg_fast; exact hg1_25
  have hg2_26' : g2.X26.toBitVec = p2 := by rw [hg2_26]; simp_xreg_fast; exact hg1_26
  have hg2_27' : g2.X27.toBitVec = m27 := by
    rw [hg2_27]; simp_xreg_fast; exact hg1_27
  have hg2_29' : g2.X29.toBitVec = fp := by rw [hg2_29]; simp_xreg_fast; exact hg1_29
  have hg2_arg' : ArgLimbs g2 = raw1.Z := by
    rw [hg2_arg]; dsimp only [ArgLimbs]; simp_xreg_fast; exact hg1_arg
  -- Offset 41: add x0, sp, #240
  refine step_add_imm (k := k + 41) (slice_getElem? hk (i := 41) rfl) ?_
  -- Offset 42: bl __ecp_nistz384_sqr_mont => Z1Z1 = raw1.Z^2 at [sp+240]
  refine ops.call_sqr_mont (k := k + 42) (slice_getElem? hk (i := 42) rfl) hZ1c
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact hg2_arg')
    (old := sc240)
    (by simp_xreg_fast; rw [hg2_sp']
        simp only [show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm_init)
    fun Z1Z1 s2 hZ1Z1c hZ1Z1m hZ1Z1reg hZ1Z1sav hm2 => ?_
  rcases hZ1Z1sav with ⟨_, hsp2, h24_2, h25_2, h26_2, h27_2, h28_2, h29_2, _, hv2⟩
  (try dsimp only at hsp2 h24_2 h25_2 h26_2 h27_2 h28_2 h29_2 hv2 hm2); simp_xreg_fast at hsp2 h24_2 h25_2 h26_2 h27_2 h28_2 h29_2 hv2 hm2
  have hsp2' : s2.regs.SP.toBitVec = sp := by rw [hsp2, hg2_sp']
  have h24_2' : s2.regs.X24.toBitVec = dst := by rw [h24_2, hg2_24']
  have h25_2' : s2.regs.X25.toBitVec = p1 := by rw [h25_2, hg2_25']
  have h26_2' : s2.regs.X26.toBitVec = p2 := by rw [h26_2, hg2_26']
  have h27_2' : s2.regs.X27.toBitVec = m27 := by rw [h27_2, hg2_27']
  have h28_2' : s2.regs.X28.toBitVec = m28 := by rw [h28_2, hg2_28]
  have h29_2' : s2.regs.X29.toBitVec = fp := by rw [h29_2, hg2_29']
  rw [hg2_sp', show (240 : Int64).toBitVec = 240#64 from rfl] at hm2
  -- Offsets 43..48: copy Z1Z1 into x4..x9
  refine step_mov6_reg_to_arg (k := k + 43)
    (slice_getElem? hk (i := 43) rfl) (slice_getElem? hk (i := 44) rfl)
    (slice_getElem? hk (i := 45) rfl) (slice_getElem? hk (i := 46) rfl)
    (slice_getElem? hk (i := 47) rfl) (slice_getElem? hk (i := 48) rfl) fun g3 hg3_arg _ hg3_sp hg3_o => ?_
  have hg3_sp' : g3.SP.toBitVec = sp := by rw [hg3_sp, hsp2']
  have hg3_24 : g3.X24.toBitVec = dst := by have := hg3_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h24_2']
  have hg3_25 : g3.X25.toBitVec = p1 := by have := hg3_o .X25 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h25_2']
  have hg3_26 : g3.X26.toBitVec = p2 := by have := hg3_o .X26 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h26_2']
  have hg3_27 : g3.X27.toBitVec = m27 := by have := hg3_o .X27 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h27_2']
  have hg3_28 : g3.X28.toBitVec = m28 := by have := hg3_o .X28 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h28_2']
  have hg3_29 : g3.X29.toBitVec = fp := by have := hg3_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h29_2']
  have hg3_arg' : ArgLimbs g3 = Z1Z1 := by rw [hg3_arg, hZ1Z1reg]
  -- Offset 49: ldr x3, [x26] (raw2.X.l0)
  refine step_ldr_reg (k := k + 49) (slice_getElem? hk (i := 49) rfl) (val := raw2.X.l0)
    (by dsimp only [Reg64s.getXReg]; rw [hg3_26, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact limbs6_word0 (by ecancel using hm2)) ?_
  -- Offset 50: add x2, x26, #0
  refine step_add_imm (k := k + 50) (slice_getElem? hk (i := 50) rfl) ?_
  -- Offset 51: add x0, sp, #192
  refine step_add_imm (k := k + 51) (slice_getElem? hk (i := 51) rfl) ?_
  -- Offset 52: bl __ecp_nistz384_mul_mont => U2 = Z1Z1 * raw2.X at [sp+192]
  refine ops.call_mul_mont (k := k + 52) (slice_getElem? hk (i := 52) rfl) hZ1Z1c hX2c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hg3_sp']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact hg3_arg')
    (by simp_xreg_fast)
    (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) sc192 ⋆ Limbs6At (sp + 240#64) Z1Z1 ⋆
      Limbs6At (sp + 288#64) sc288 ⋆ Limbs6At (sp + 336#64) sc336 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Ssave ⋆ Base)
    (old := sc192)
    (by simp_xreg_fast; rw [hg3_sp']; dsimp only [Base, CX, CY, CZ]; ecancel using hm2)
    (by intro m hm; dsimp only [Base] at hm ⊢; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [hg3_26, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hg3_sp', show (192 : Int64).toBitVec = 192#64 from rfl]; ecancel using hm)
    fun U2 s3 hU2c hU2m hU2reg hU2sav hm3 => ?_
  rcases hU2sav with ⟨⟨_, hsp3, h24_3, h25_3, h26_3, h27_3, h28_3, h29_3, _, hv3⟩, _⟩
  (try dsimp only at hsp3 h24_3 h25_3 h26_3 h27_3 h28_3 h29_3 hv3 hm3); simp_xreg_fast at hsp3 h24_3 h25_3 h26_3 h27_3 h28_3 h29_3 hv3 hm3
  have hsp3' : s3.regs.SP.toBitVec = sp := by rw [hsp3]; simp_xreg_fast; exact hg3_sp'
  have h24_3' : s3.regs.X24.toBitVec = dst := by rw [h24_3]; simp_xreg_fast; exact hg3_24
  have h25_3' : s3.regs.X25.toBitVec = p1 := by rw [h25_3]; simp_xreg_fast; exact hg3_25
  have h26_3' : s3.regs.X26.toBitVec = p2 := by rw [h26_3]; simp_xreg_fast; exact hg3_26
  have h27_3' : s3.regs.X27.toBitVec = m27 := by rw [h27_3]; simp_xreg_fast; exact hg3_27
  have h28_3' : s3.regs.X28.toBitVec = m28 := by rw [h28_3]; simp_xreg_fast; exact hg3_28
  have h29_3' : s3.regs.X29.toBitVec = fp := by rw [h29_3]; simp_xreg_fast; exact hg3_29
  rw [hg3_sp', show (192 : Int64).toBitVec = 192#64 from rfl] at hm3
  -- Offset 53: add x2, x25, #0
  refine step_add_imm (k := k + 53) (slice_getElem? hk (i := 53) rfl) ?_
  -- Offset 54: ldr x3, [x25, #96] (raw1.Z.l0)
  have hm3_Z1 : s3.dmem =⋆ Limbs6At (p1 + 96#64) raw1.Z ⋆ _ :=
    coordSlot_read (old := old.Z) heqZ (by dsimp only [Base, CZ] at hm3; ecancel using hm3)
  refine step_ldr_reg (k := k + 54) (slice_getElem? hk (i := 54) rfl) (val := raw1.Z.l0)
    (by dsimp only [Reg64s.getXReg]; simp_xreg_fast
        rw [h25_3', show (96 : Int64).toBitVec = 96#64 from rfl]; exact limbs6_word0 hm3_Z1) ?_
  -- Offsets 55..57: ldp x4..x9, [sp+240] (Z1Z1)
  refine step_ldp6_sp (k := k + 55)
    (slice_getElem? hk (i := 55) rfl) (slice_getElem? hk (i := 56) rfl) (slice_getElem? hk (i := 57) rfl)
    (by simp_xreg_fast; rw [hsp3']; exact hsp_al) (x := Z1Z1)
    (by simp_xreg_fast; rw [hsp3', show (240 : Int64).toBitVec = 240#64 from rfl]
        ecancel using hm3) ?_
  -- Offset 58: add x0, sp, #288
  refine step_add_imm (k := k + 58) (slice_getElem? hk (i := 58) rfl) ?_
  -- Offset 59: bl __ecp_nistz384_sub_from => H = U2 - raw1.X at [sp+288] (preserves x3 = raw1.Z.l0, ArgLimbs = Z1Z1!)
  refine ops.call_sub_from (k := k + 59) (slice_getElem? hk (i := 59) rfl) hU2c hX1c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hU2reg)
    (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) U2 ⋆ Limbs6At (sp + 240#64) Z1Z1 ⋆
      Limbs6At (sp + 288#64) sc288 ⋆ Limbs6At (sp + 336#64) sc336 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Ssave ⋆ Base)
    (old := sc288)
    (by ecancel using hm3)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h25_3', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact coordSlot_read (old := old.X) heq_in (by dsimp only [Base, CX] at hm; ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hsp3', show (288 : Int64).toBitVec = 288#64 from rfl]; ecancel using hm)
    fun H s4 hHc hHm _ hHsav hm4 => ?_
  rcases hHsav with ⟨⟨_, hsp4, h24_4, h25_4, h26_4, h27_4, h28_4, h29_4, _, hv4⟩,
      h3_4, h4_4, h5_4, h6_4, h7_4, h8_4, h9_4⟩
  (try dsimp only at hsp4 h24_4 h25_4 h26_4 h27_4 h28_4 h29_4 hv4 h3_4 h4_4 h5_4 h6_4 h7_4 h8_4 h9_4 hm4); simp_xreg_fast at hsp4 h24_4 h25_4 h26_4 h27_4 h28_4 h29_4 hv4 h3_4 h4_4 h5_4 h6_4 h7_4 h8_4 h9_4 hm4
  have hsp4' : s4.regs.SP.toBitVec = sp := by rw [hsp4]; simp_xreg_fast; exact hsp3'
  have h24_4' : s4.regs.X24.toBitVec = dst := by rw [h24_4]; simp_xreg_fast; exact h24_3'
  have h25_4' : s4.regs.X25.toBitVec = p1 := by rw [h25_4]; simp_xreg_fast; exact h25_3'
  have h26_4' : s4.regs.X26.toBitVec = p2 := by rw [h26_4]; simp_xreg_fast; exact h26_3'
  have h27_4' : s4.regs.X27.toBitVec = m27 := by rw [h27_4]; simp_xreg_fast; exact h27_3'
  have h28_4' : s4.regs.X28.toBitVec = m28 := by rw [h28_4]; simp_xreg_fast; exact h28_3'
  have h29_4' : s4.regs.X29.toBitVec = fp := by rw [h29_4]; simp_xreg_fast; exact h29_3'
  have h3_4' : s4.regs.X3.toBitVec = raw1.Z.l0 := by rw [h3_4]; simp_xreg_fast
  have harg4 : ArgLimbs s4.regs = Z1Z1 := by
    dsimp only [ArgLimbs]; rw [h4_4, h5_4, h6_4, h7_4, h8_4, h9_4]; simp_xreg_fast
  rw [hsp3', show (288 : Int64).toBitVec = 288#64 from rfl] at hm4
  -- Offset 60: add x2, x25, #96
  refine step_add_imm (k := k + 60) (slice_getElem? hk (i := 60) rfl) ?_
  -- Offset 61: add x0, sp, #240
  refine step_add_imm (k := k + 61) (slice_getElem? hk (i := 61) rfl) ?_
  -- Offset 62: bl __ecp_nistz384_mul_mont => Z1Z1Z1 = Z1Z1 * raw1.Z at [sp+240]
  refine ops.call_mul_mont (k := k + 62) (slice_getElem? hk (i := 62) rfl) hZ1Z1c hZ1c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp4']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg4)
    (by simp_xreg_fast; exact h3_4')
    (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) U2 ⋆ Limbs6At (sp + 240#64) Z1Z1 ⋆
      Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) sc336 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Ssave ⋆ Base)
    (old := Z1Z1)
    (by simp_xreg_fast; rw [hsp4']; ecancel using hm4)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h25_4', show (96 : Int64).toBitVec = 96#64 from rfl]
        exact coordSlot_read (old := old.Z) heqZ (by dsimp only [Base, CZ] at hm; ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hsp4', show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm)
    fun Z1Z1Z1 s5 hZ31c hZ31m _ hZ31sav hm5 => ?_
  rcases hZ31sav with ⟨⟨_, hsp5, h24_5, h25_5, h26_5, h27_5, h28_5, h29_5, _, hv5⟩, _⟩
  (try dsimp only at hsp5 h24_5 h25_5 h26_5 h27_5 h28_5 h29_5 hv5 hm5); simp_xreg_fast at hsp5 h24_5 h25_5 h26_5 h27_5 h28_5 h29_5 hv5 hm5
  have hsp5' : s5.regs.SP.toBitVec = sp := by rw [hsp5, hsp4']
  have h24_5' : s5.regs.X24.toBitVec = dst := by rw [h24_5, h24_4']
  have h25_5' : s5.regs.X25.toBitVec = p1 := by rw [h25_5, h25_4']
  have h26_5' : s5.regs.X26.toBitVec = p2 := by rw [h26_5, h26_4']
  have h27_5' : s5.regs.X27.toBitVec = m27 := by rw [h27_5, h27_4']
  have h28_5' : s5.regs.X28.toBitVec = m28 := by rw [h28_5, h28_4']
  have h29_5' : s5.regs.X29.toBitVec = fp := by rw [h29_5, h29_4']
  rw [hsp4', show (240 : Int64).toBitVec = 240#64 from rfl] at hm5
  -- Offset 63: ldr x3, [x25, #96] (raw1.Z.l0)
  have hm5_Z1 : s5.dmem =⋆ Limbs6At (p1 + 96#64) raw1.Z ⋆ _ :=
    coordSlot_read (old := old.Z) heqZ (by dsimp only [Base, CZ] at hm5; ecancel using hm5)
  refine step_ldr_reg (k := k + 63) (slice_getElem? hk (i := 63) rfl) (val := raw1.Z.l0)
    (by dsimp only [Reg64s.getXReg]; rw [h25_5', show (96 : Int64).toBitVec = 96#64 from rfl]; exact limbs6_word0 hm5_Z1) ?_
  -- Offsets 64..66: ldp x4..x9, [sp+288] (H)
  refine step_ldp6_sp (k := k + 64)
    (slice_getElem? hk (i := 64) rfl) (slice_getElem? hk (i := 65) rfl) (slice_getElem? hk (i := 66) rfl)
    (by simp_xreg_fast; rw [hsp5']; exact hsp_al) (x := H)
    (by simp_xreg_fast; rw [hsp5', show (288 : Int64).toBitVec = 288#64 from rfl]; ecancel using hm5) ?_
  -- Offset 67: add x2, x25, #96
  refine step_add_imm (k := k + 67) (slice_getElem? hk (i := 67) rfl) ?_
  -- Offset 68: add x0, sp, #144
  refine step_add_imm (k := k + 68) (slice_getElem? hk (i := 68) rfl) ?_
  -- Offset 69: bl __ecp_nistz384_mul_mont => Z3 = H * raw1.Z at [sp+144]
  refine ops.call_mul_mont (k := k + 69) (slice_getElem? hk (i := 69) rfl) hHc hZ1c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp5']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) U2 ⋆ Limbs6At (sp + 240#64) Z1Z1Z1 ⋆
      Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) sc336 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Ssave ⋆ Base)
    (old := sc144)
    (by simp_xreg_fast; rw [hsp5']; ecancel using hm5)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h25_5', show (96 : Int64).toBitVec = 96#64 from rfl]
        exact coordSlot_read (old := old.Z) heqZ (by dsimp only [Base, CZ] at hm; ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hsp5', show (144 : Int64).toBitVec = 144#64 from rfl]; ecancel using hm)
    fun Z3 s6 hZ3c hZ3m _ hZ3sav hm6 => ?_
  rcases hZ3sav with ⟨⟨_, hsp6, h24_6, h25_6, h26_6, h27_6, h28_6, h29_6, _, hv6⟩, _⟩
  (try dsimp only at hsp6 h24_6 h25_6 h26_6 h27_6 h28_6 h29_6 hv6 hm6); simp_xreg_fast at hsp6 h24_6 h25_6 h26_6 h27_6 h28_6 h29_6 hv6 hm6
  have hsp6' : s6.regs.SP.toBitVec = sp := by rw [hsp6]; simp_xreg_fast; exact hsp5'
  have h24_6' : s6.regs.X24.toBitVec = dst := by rw [h24_6]; simp_xreg_fast; exact h24_5'
  have h25_6' : s6.regs.X25.toBitVec = p1 := by rw [h25_6]; simp_xreg_fast; exact h25_5'
  have h26_6' : s6.regs.X26.toBitVec = p2 := by rw [h26_6]; simp_xreg_fast; exact h26_5'
  have h27_6' : s6.regs.X27.toBitVec = m27 := by rw [h27_6]; simp_xreg_fast; exact h27_5'
  have h28_6' : s6.regs.X28.toBitVec = m28 := by rw [h28_6]; simp_xreg_fast; exact h28_5'
  have h29_6' : s6.regs.X29.toBitVec = fp := by rw [h29_6]; simp_xreg_fast; exact h29_5'
  rw [hsp5', show (144 : Int64).toBitVec = 144#64 from rfl] at hm6
  -- Offset 70: ldr x3, [x26, #48] (raw2.Y.l0)
  refine step_ldr_reg (k := k + 70) (slice_getElem? hk (i := 70) rfl) (val := raw2.Y.l0)
    (by dsimp only [Reg64s.getXReg]; rw [h26_6', show (48 : Int64).toBitVec = 48#64 from rfl]
        exact limbs6_word0 (by dsimp only [Base] at hm6; ecancel using hm6)) ?_
  -- Offsets 71..73: ldp x4..x9, [sp+240] (Z1Z1Z1)
  refine step_ldp6_sp (k := k + 71)
    (slice_getElem? hk (i := 71) rfl) (slice_getElem? hk (i := 72) rfl) (slice_getElem? hk (i := 73) rfl)
    (by simp_xreg_fast; rw [hsp6']; exact hsp_al) (x := Z1Z1Z1)
    (by simp_xreg_fast; rw [hsp6', show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm6) ?_
  -- Offset 74: add x2, x26, #48
  refine step_add_imm (k := k + 74) (slice_getElem? hk (i := 74) rfl) ?_
  -- Offset 75: add x0, sp, #240
  refine step_add_imm (k := k + 75) (slice_getElem? hk (i := 75) rfl) ?_
  -- Offset 76: bl __ecp_nistz384_mul_mont => S2 = Z1Z1Z1 * raw2.Y at [sp+240]
  refine ops.call_mul_mont (k := k + 76) (slice_getElem? hk (i := 76) rfl) hZ31c hY2c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp6']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) U2 ⋆ Limbs6At (sp + 240#64) Z1Z1Z1 ⋆
      Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) sc336 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Ssave ⋆ Base)
    (old := Z1Z1Z1)
    (by simp_xreg_fast; rw [hsp6']; ecancel using hm6)
    (by intro m hm; dsimp only [Base] at hm ⊢; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h26_6', show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hsp6', show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm)
    fun S2 s7 hS2c hS2m hS2reg hS2sav hm7 => ?_
  rcases hS2sav with ⟨⟨_, hsp7, h24_7, h25_7, h26_7, h27_7, h28_7, h29_7, _, hv7⟩, _⟩
  (try dsimp only at hsp7 h24_7 h25_7 h26_7 h27_7 h28_7 h29_7 hv7 hm7); simp_xreg_fast at hsp7 h24_7 h25_7 h26_7 h27_7 h28_7 h29_7 hv7 hm7
  have hsp7' : s7.regs.SP.toBitVec = sp := by rw [hsp7]; simp_xreg_fast; exact hsp6'
  have h24_7' : s7.regs.X24.toBitVec = dst := by rw [h24_7]; simp_xreg_fast; exact h24_6'
  have h25_7' : s7.regs.X25.toBitVec = p1 := by rw [h25_7]; simp_xreg_fast; exact h25_6'
  have h26_7' : s7.regs.X26.toBitVec = p2 := by rw [h26_7]; simp_xreg_fast; exact h26_6'
  have h27_7' : s7.regs.X27.toBitVec = m27 := by rw [h27_7]; simp_xreg_fast; exact h27_6'
  have h28_7' : s7.regs.X28.toBitVec = m28 := by rw [h28_7]; simp_xreg_fast; exact h28_6'
  have h29_7' : s7.regs.X29.toBitVec = fp := by rw [h29_7]; simp_xreg_fast; exact h29_6'
  rw [hsp6', show (240 : Int64).toBitVec = 240#64 from rfl] at hm7
  -- Offset 77: add x2, x25, #48
  refine step_add_imm (k := k + 77) (slice_getElem? hk (i := 77) rfl) ?_
  -- Offsets 78..80: ldp x4..x9, [sp+288] (H)
  refine step_ldp6_sp (k := k + 78)
    (slice_getElem? hk (i := 78) rfl) (slice_getElem? hk (i := 79) rfl) (slice_getElem? hk (i := 80) rfl)
    (by simp_xreg_fast; rw [hsp7']; exact hsp_al) (x := H)
    (by simp_xreg_fast; rw [hsp7', show (288 : Int64).toBitVec = 288#64 from rfl]
        ecancel using hm7) ?_
  -- Offset 81: add x0, sp, #336
  refine step_add_imm (k := k + 81) (slice_getElem? hk (i := 81) rfl) ?_
  -- Offset 82: bl __ecp_nistz384_sub_from => Rval = S2 - raw1.Y at [sp+336] (preserves ArgLimbs = H!)
  refine ops.call_sub_from (k := k + 82) (slice_getElem? hk (i := 82) rfl) hS2c hY1c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hS2reg)
    (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) U2 ⋆ Limbs6At (sp + 240#64) S2 ⋆
      Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) sc336 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Ssave ⋆ Base)
    (old := sc336)
    (by ecancel using hm7)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h25_7', show (48 : Int64).toBitVec = 48#64 from rfl]
        exact coordSlot_read (old := old.Y) heqY (by dsimp only [Base, CY] at hm; ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hsp7', show (336 : Int64).toBitVec = 336#64 from rfl]; ecancel using hm)
    fun Rval s8 hRc hRm _ hRsav hm8 => ?_
  rcases hRsav with ⟨⟨_, hsp8, h24_8, h25_8, h26_8, h27_8, h28_8, h29_8, _, hv8⟩,
      _, h4_8, h5_8, h6_8, h7_8, h8_8, h9_8⟩
  (try dsimp only at hsp8 h24_8 h25_8 h26_8 h27_8 h28_8 h29_8 hv8 h4_8 h5_8 h6_8 h7_8 h8_8 h9_8 hm8); simp_xreg_fast at hsp8 h24_8 h25_8 h26_8 h27_8 h28_8 h29_8 hv8 h4_8 h5_8 h6_8 h7_8 h8_8 h9_8 hm8
  have hsp8' : s8.regs.SP.toBitVec = sp := by rw [hsp8]; simp_xreg_fast; exact hsp7'
  have h24_8' : s8.regs.X24.toBitVec = dst := by rw [h24_8]; simp_xreg_fast; exact h24_7'
  have h25_8' : s8.regs.X25.toBitVec = p1 := by rw [h25_8]; simp_xreg_fast; exact h25_7'
  have h26_8' : s8.regs.X26.toBitVec = p2 := by rw [h26_8]; simp_xreg_fast; exact h26_7'
  have h27_8' : s8.regs.X27.toBitVec = m27 := by rw [h27_8]; simp_xreg_fast; exact h27_7'
  have h28_8' : s8.regs.X28.toBitVec = m28 := by rw [h28_8]; simp_xreg_fast; exact h28_7'
  have h29_8' : s8.regs.X29.toBitVec = fp := by rw [h29_8]; simp_xreg_fast; exact h29_7'
  have harg8 : ArgLimbs s8.regs = H := by
    dsimp only [ArgLimbs]; rw [h4_8, h5_8, h6_8, h7_8, h8_8, h9_8]; simp_xreg_fast
  rw [hsp7', show (336 : Int64).toBitVec = 336#64 from rfl] at hm8
  -- Offset 83: add x0, sp, #384
  refine step_add_imm (k := k + 83) (slice_getElem? hk (i := 83) rfl) ?_
  -- Offset 84: bl __ecp_nistz384_sqr_mont => H2 = H * H at [sp+384]
  refine ops.call_sqr_mont (k := k + 84) (slice_getElem? hk (i := 84) rfl) hHc
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg8)
    (old := sc384)
    (by simp_xreg_fast; rw [hsp8']
        simp only [show (384 : Int64).toBitVec = 384#64 from rfl]; ecancel using hm8)
    fun H2 s9 hH2c hH2m _ hH2sav hm9 => ?_
  rcases hH2sav with ⟨_, hsp9, h24_9, h25_9, h26_9, h27_9, h28_9, h29_9, _, hv9⟩
  (try dsimp only at hsp9 h24_9 h25_9 h26_9 h27_9 h28_9 h29_9 hv9 hm9); simp_xreg_fast at hsp9 h24_9 h25_9 h26_9 h27_9 h28_9 h29_9 hv9 hm9
  have hsp9' : s9.regs.SP.toBitVec = sp := by rw [hsp9, hsp8']
  have h24_9' : s9.regs.X24.toBitVec = dst := by rw [h24_9, h24_8']
  have h25_9' : s9.regs.X25.toBitVec = p1 := by rw [h25_9, h25_8']
  have h26_9' : s9.regs.X26.toBitVec = p2 := by rw [h26_9, h26_8']
  have h27_9' : s9.regs.X27.toBitVec = m27 := by rw [h27_9, h27_8']
  have h28_9' : s9.regs.X28.toBitVec = m28 := by rw [h28_9, h28_8']
  have h29_9' : s9.regs.X29.toBitVec = fp := by rw [h29_9, h29_8']
  rw [hsp8', show (384 : Int64).toBitVec = 384#64 from rfl] at hm9
  -- Offsets 85..87: ldp x4..x9, [sp+336] (Rval)
  refine step_ldp6_sp (k := k + 85)
    (slice_getElem? hk (i := 85) rfl) (slice_getElem? hk (i := 86) rfl) (slice_getElem? hk (i := 87) rfl)
    (by rw [hsp9']; exact hsp_al) (x := Rval)
    (by rw [hsp9', show (336 : Int64).toBitVec = 336#64 from rfl]; ecancel using hm9) ?_
  -- Offset 88: add x0, sp, #480
  refine step_add_imm (k := k + 88) (slice_getElem? hk (i := 88) rfl) ?_
  -- Offset 89: bl __ecp_nistz384_sqr_mont => R2 = Rval * Rval at [sp+480]
  refine ops.call_sqr_mont (k := k + 89) (slice_getElem? hk (i := 89) rfl) hRc
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (old := sc480)
    (by simp_xreg_fast; rw [hsp9']
        simp only [show (480 : Int64).toBitVec = 480#64 from rfl]; ecancel using hm9)
    fun R2 s10 hR2c hR2m _ hR2sav hm10 => ?_
  rcases hR2sav with ⟨_, hsp10, h24_10, h25_10, h26_10, h27_10, h28_10, h29_10, _, hv10⟩
  (try dsimp only at hsp10 h24_10 h25_10 h26_10 h27_10 h28_10 h29_10 hv10 hm10); simp_xreg_fast at hsp10 h24_10 h25_10 h26_10 h27_10 h28_10 h29_10 hv10 hm10
  have hsp10' : s10.regs.SP.toBitVec = sp := by rw [hsp10]; simp_xreg_fast; exact hsp9'
  have h24_10' : s10.regs.X24.toBitVec = dst := by rw [h24_10]; simp_xreg_fast; exact h24_9'
  have h25_10' : s10.regs.X25.toBitVec = p1 := by rw [h25_10]; simp_xreg_fast; exact h25_9'
  have h26_10' : s10.regs.X26.toBitVec = p2 := by rw [h26_10]; simp_xreg_fast; exact h26_9'
  have h27_10' : s10.regs.X27.toBitVec = m27 := by rw [h27_10]; simp_xreg_fast; exact h27_9'
  have h28_10' : s10.regs.X28.toBitVec = m28 := by rw [h28_10]; simp_xreg_fast; exact h28_9'
  have h29_10' : s10.regs.X29.toBitVec = fp := by rw [h29_10]; simp_xreg_fast; exact h29_9'
  rw [hsp9', show (480 : Int64).toBitVec = 480#64 from rfl] at hm10
  -- Offset 90: ldr x3, [sp, #288] (H.l0)
  refine step_ldr_sp (k := k + 90) (slice_getElem? hk (i := 90) rfl)
    (by rw [hsp10']; exact hsp_al) (val := H.l0)
    (by rw [hsp10', show (288 : Int64).toBitVec = 288#64 from rfl]; exact limbs6_word0 (by ecancel using hm10)) ?_
  -- Offsets 91..93: ldp x4..x9, [sp+384] (H2)
  refine step_ldp6_sp (k := k + 91)
    (slice_getElem? hk (i := 91) rfl) (slice_getElem? hk (i := 92) rfl) (slice_getElem? hk (i := 93) rfl)
    (by simp_xreg_fast; rw [hsp10']; exact hsp_al) (x := H2)
    (by simp_xreg_fast; rw [hsp10', show (384 : Int64).toBitVec = 384#64 from rfl]; ecancel using hm10) ?_
  -- Offset 94: add x2, sp, #288
  refine step_add_imm (k := k + 94) (slice_getElem? hk (i := 94) rfl) ?_
  -- Offset 95: add x0, sp, #432
  refine step_add_imm (k := k + 95) (slice_getElem? hk (i := 95) rfl) ?_
  -- Offset 96: bl __ecp_nistz384_mul_mont => H3 = H2 * H at [sp+432]
  refine ops.call_mul_mont (k := k + 96) (slice_getElem? hk (i := 96) rfl) hH2c hHc
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp10']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) U2 ⋆ Limbs6At (sp + 240#64) S2 ⋆
      Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) Rval ⋆ Limbs6At (sp + 384#64) H2 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) R2 ⋆ Ssave ⋆ Base)
    (old := sc432)
    (by simp_xreg_fast; rw [hsp10']; ecancel using hm10)
    (by intro m hm; simp_xreg_fast
        rw [hsp10', show (288 : Int64).toBitVec = 288#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hsp10', show (432 : Int64).toBitVec = 432#64 from rfl]; ecancel using hm)
    fun H3 s11 hH3c hH3m _ hH3sav hm11 => ?_
  rcases hH3sav with ⟨⟨_, hsp11, h24_11, h25_11, h26_11, h27_11, h28_11, h29_11, _, hv11⟩, _⟩
  (try dsimp only at hsp11 h24_11 h25_11 h26_11 h27_11 h28_11 h29_11 hv11 hm11); simp_xreg_fast at hsp11 h24_11 h25_11 h26_11 h27_11 h28_11 h29_11 hv11 hm11
  have hsp11' : s11.regs.SP.toBitVec = sp := by rw [hsp11]; simp_xreg_fast; exact hsp10'
  have h24_11' : s11.regs.X24.toBitVec = dst := by rw [h24_11]; simp_xreg_fast; exact h24_10'
  have h25_11' : s11.regs.X25.toBitVec = p1 := by rw [h25_11]; simp_xreg_fast; exact h25_10'
  have h26_11' : s11.regs.X26.toBitVec = p2 := by rw [h26_11]; simp_xreg_fast; exact h26_10'
  have h27_11' : s11.regs.X27.toBitVec = m27 := by rw [h27_11]; simp_xreg_fast; exact h27_10'
  have h28_11' : s11.regs.X28.toBitVec = m28 := by rw [h28_11]; simp_xreg_fast; exact h28_10'
  have h29_11' : s11.regs.X29.toBitVec = fp := by rw [h29_11]; simp_xreg_fast; exact h29_10'
  rw [hsp10', show (432 : Int64).toBitVec = 432#64 from rfl] at hm11
  -- Offset 97: ldr x3, [x25] (raw1.X.l0)
  have hm11_X1 : s11.dmem =⋆ Limbs6At p1 raw1.X ⋆ _ :=
    coordSlot_read (old := old.X) heq_in (by dsimp only [Base, CX] at hm11; ecancel using hm11)
  refine step_ldr_reg (k := k + 97) (slice_getElem? hk (i := 97) rfl) (val := raw1.X.l0)
    (by dsimp only [Reg64s.getXReg]; rw [h25_11', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact limbs6_word0 hm11_X1) ?_
  -- Offsets 98..100: ldp x4..x9, [sp+384] (H2)
  refine step_ldp6_sp (k := k + 98)
    (slice_getElem? hk (i := 98) rfl) (slice_getElem? hk (i := 99) rfl) (slice_getElem? hk (i := 100) rfl)
    (by simp_xreg_fast; rw [hsp11']; exact hsp_al) (x := H2)
    (by simp_xreg_fast; rw [hsp11', show (384 : Int64).toBitVec = 384#64 from rfl]; ecancel using hm11) ?_
  -- Offset 101: add x2, x25, #0
  refine step_add_imm (k := k + 101) (slice_getElem? hk (i := 101) rfl) ?_
  -- Offset 102: add x0, sp, #192
  refine step_add_imm (k := k + 102) (slice_getElem? hk (i := 102) rfl) ?_
  -- Offset 103: bl __ecp_nistz384_mul_mont => U1H2 = H2 * raw1.X at [sp+192]
  refine ops.call_mul_mont (k := k + 103) (slice_getElem? hk (i := 103) rfl) hH2c hX1c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp11']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) U2 ⋆ Limbs6At (sp + 240#64) S2 ⋆
      Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) Rval ⋆ Limbs6At (sp + 384#64) H2 ⋆
      Limbs6At (sp + 432#64) H3 ⋆ Limbs6At (sp + 480#64) R2 ⋆ Ssave ⋆ Base)
    (old := U2)
    (by simp_xreg_fast; rw [hsp11']; ecancel using hm11)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h25_11', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact coordSlot_read (old := old.X) heq_in (by dsimp only [Base, CX] at hm; ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hsp11', show (192 : Int64).toBitVec = 192#64 from rfl]; ecancel using hm)
    fun U1H2 s12 hU1H2c hU1H2m hU1H2reg hU1H2sav hm12 => ?_
  rcases hU1H2sav with ⟨⟨_, hsp12, h24_12, h25_12, h26_12, h27_12, h28_12, h29_12, _, hv12⟩, _⟩
  (try dsimp only at hsp12 h24_12 h25_12 h26_12 h27_12 h28_12 h29_12 hv12 hm12); simp_xreg_fast at hsp12 h24_12 h25_12 h26_12 h27_12 h28_12 h29_12 hv12 hm12
  have hsp12' : s12.regs.SP.toBitVec = sp := by rw [hsp12]; simp_xreg_fast; exact hsp11'
  have h24_12' : s12.regs.X24.toBitVec = dst := by rw [h24_12]; simp_xreg_fast; exact h24_11'
  have h25_12' : s12.regs.X25.toBitVec = p1 := by rw [h25_12]; simp_xreg_fast; exact h25_11'
  have h26_12' : s12.regs.X26.toBitVec = p2 := by rw [h26_12]; simp_xreg_fast; exact h26_11'
  have h27_12' : s12.regs.X27.toBitVec = m27 := by rw [h27_12]; simp_xreg_fast; exact h27_11'
  have h28_12' : s12.regs.X28.toBitVec = m28 := by rw [h28_12]; simp_xreg_fast; exact h28_11'
  have h29_12' : s12.regs.X29.toBitVec = fp := by rw [h29_12]; simp_xreg_fast; exact h29_11'
  rw [hsp11', show (192 : Int64).toBitVec = 192#64 from rfl] at hm12
  -- Offsets 104..109: x10..x15 := U1H2
  refine step_mov6_reg_to_alt (k := k + 104)
    (slice_getElem? hk (i := 104) rfl) (slice_getElem? hk (i := 105) rfl)
    (slice_getElem? hk (i := 106) rfl) (slice_getElem? hk (i := 107) rfl)
    (slice_getElem? hk (i := 108) rfl) (slice_getElem? hk (i := 109) rfl) fun g13 hg13_alt hg13_reg hg13_sp hg13_o => ?_
  have hg13_sp' : g13.SP.toBitVec = sp := by rw [hg13_sp, hsp12']
  have hg13_24 : g13.X24.toBitVec = dst := by have := hg13_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h24_12']
  have hg13_25 : g13.X25.toBitVec = p1 := by have := hg13_o .X25 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h25_12']
  have hg13_26 : g13.X26.toBitVec = p2 := by have := hg13_o .X26 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h26_12']
  have hg13_27 : g13.X27.toBitVec = m27 := by have := hg13_o .X27 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h27_12']
  have hg13_28 : g13.X28.toBitVec = m28 := by have := hg13_o .X28 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h28_12']
  have hg13_29 : g13.X29.toBitVec = fp := by have := hg13_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h29_12']
  -- Offset 110: add x0, sp, #384
  refine step_add_imm (k := k + 110) (slice_getElem? hk (i := 110) rfl) ?_
  -- Offset 111: bl __ecp_nistz384_add_to => twoU1H2 = U1H2 + U1H2 at [sp+384]
  refine ops.call_add_to (k := k + 111) (slice_getElem? hk (i := 111) rfl) hU1H2c hU1H2c
    (by rw [← hU1H2reg, ← hg13_reg]; dsimp only [RegLimbs]; simp_xreg_fast)
    (by rw [← hU1H2reg, ← hg13_alt]; dsimp only [AltLimbs]; simp_xreg_fast)
    (old := H2)
    (by simp_xreg_fast; rw [hg13_sp']
        simp only [show (384 : Int64).toBitVec = 384#64 from rfl]; ecancel using hm12)
    fun twoU1H2 s14 h2Uc h2Um h2Ureg h2Usav hm14 => ?_
  rcases h2Usav with ⟨⟨_, hsp14, h24_14, h25_14, h26_14, h27_14, h28_14, h29_14, _, hv14⟩, _⟩
  (try dsimp only at hsp14 h24_14 h25_14 h26_14 h27_14 h28_14 h29_14 hv14 hm14); simp_xreg_fast at hsp14 h24_14 h25_14 h26_14 h27_14 h28_14 h29_14 hv14 hm14
  have hsp14' : s14.regs.SP.toBitVec = sp := by rw [hsp14, hg13_sp']
  have h24_14' : s14.regs.X24.toBitVec = dst := by rw [h24_14, hg13_24]
  have h25_14' : s14.regs.X25.toBitVec = p1 := by rw [h25_14, hg13_25]
  have h26_14' : s14.regs.X26.toBitVec = p2 := by rw [h26_14, hg13_26]
  have h27_14' : s14.regs.X27.toBitVec = m27 := by rw [h27_14, hg13_27]
  have h28_14' : s14.regs.X28.toBitVec = m28 := by rw [h28_14, hg13_28]
  have h29_14' : s14.regs.X29.toBitVec = fp := by rw [h29_14, hg13_29]
  rw [hg13_sp', show (384 : Int64).toBitVec = 384#64 from rfl] at hm14
  -- Offset 112: add x2, sp, #480
  refine step_add_imm (k := k + 112) (slice_getElem? hk (i := 112) rfl) ?_
  -- Offset 113: add x0, sp, #48
  refine step_add_imm (k := k + 113) (slice_getElem? hk (i := 113) rfl) ?_
  -- Offset 114: bl __ecp_nistz384_sub_morf => X3a = R2 - twoU1H2 at [sp+48] (preserves x0 = sp+48!)
  refine ops.call_sub_morf (k := k + 114) (slice_getElem? hk (i := 114) rfl) hR2c h2Uc
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact h2Ureg)
    (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) U1H2 ⋆ Limbs6At (sp + 240#64) S2 ⋆
      Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) Rval ⋆ Limbs6At (sp + 384#64) twoU1H2 ⋆
      Limbs6At (sp + 432#64) H3 ⋆ Limbs6At (sp + 480#64) R2 ⋆ Ssave ⋆ Base)
    (old := sc48)
    (by ecancel using hm14)
    (by intro m hm; simp_xreg_fast
        rw [hsp14', show (480 : Int64).toBitVec = 480#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hsp14', show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hm)
    fun X3a s15 hX3ac hX3am hX3areg hX3asav hm15 => ?_
  rcases hX3asav with ⟨⟨hx0_15, hsp15, h24_15, h25_15, h26_15, h27_15, h28_15, h29_15, _, hv15⟩, _⟩
  (try dsimp only at hx0_15 hsp15 h24_15 h25_15 h26_15 h27_15 h28_15 h29_15 hv15 hm15); simp_xreg_fast at hx0_15 hsp15 h24_15 h25_15 h26_15 h27_15 h28_15 h29_15 hv15 hm15
  have hx0_15' : s15.regs.X0.toBitVec = sp + 48#64 := by rw [hx0_15]; simp_xreg_fast; rw [hsp14', show (48 : Int64).toBitVec = 48#64 from rfl]
  have hsp15' : s15.regs.SP.toBitVec = sp := by rw [hsp15, hsp14']
  have h24_15' : s15.regs.X24.toBitVec = dst := by rw [h24_15, h24_14']
  have h25_15' : s15.regs.X25.toBitVec = p1 := by rw [h25_15, h25_14']
  have h26_15' : s15.regs.X26.toBitVec = p2 := by rw [h26_15, h26_14']
  have h27_15' : s15.regs.X27.toBitVec = m27 := by rw [h27_15, h27_14']
  have h28_15' : s15.regs.X28.toBitVec = m28 := by rw [h28_15, h28_14']
  have h29_15' : s15.regs.X29.toBitVec = fp := by rw [h29_15, h29_14']
  rw [hsp14', show (48 : Int64).toBitVec = 48#64 from rfl] at hm15
  -- Offset 115: add x2, sp, #432
  refine step_add_imm (k := k + 115) (slice_getElem? hk (i := 115) rfl) ?_
  -- Offset 116: bl __ecp_nistz384_sub_from => X3 = X3a - H3 at [x0] = [sp+48]
  refine ops.call_sub_from (k := k + 116) (slice_getElem? hk (i := 116) rfl) hX3ac hH3c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hX3areg)
    (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) X3a ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) U1H2 ⋆ Limbs6At (sp + 240#64) S2 ⋆
      Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) Rval ⋆ Limbs6At (sp + 384#64) twoU1H2 ⋆
      Limbs6At (sp + 432#64) H3 ⋆ Limbs6At (sp + 480#64) R2 ⋆ Ssave ⋆ Base)
    (old := X3a)
    (by ecancel using hm15)
    (by intro m hm; simp_xreg_fast
        rw [hsp15', show (432 : Int64).toBitVec = 432#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast; rw [hx0_15']; ecancel using hm)
    fun X3 s16 hX3c hX3m hX3reg hX3sav hm16 => ?_
  rcases hX3sav with ⟨⟨_, hsp16, h24_16, h25_16, h26_16, h27_16, h28_16, h29_16, _, hv16⟩, _⟩
  (try dsimp only at hsp16 h24_16 h25_16 h26_16 h27_16 h28_16 h29_16 hv16 hm16); simp_xreg_fast at hsp16 h24_16 h25_16 h26_16 h27_16 h28_16 h29_16 hv16 hm16
  have hsp16' : s16.regs.SP.toBitVec = sp := by rw [hsp16, hsp15']
  have h24_16' : s16.regs.X24.toBitVec = dst := by rw [h24_16, h24_15']
  have h25_16' : s16.regs.X25.toBitVec = p1 := by rw [h25_16, h25_15']
  have h26_16' : s16.regs.X26.toBitVec = p2 := by rw [h26_16, h26_15']
  have h27_16' : s16.regs.X27.toBitVec = m27 := by rw [h27_16, h27_15']
  have h28_16' : s16.regs.X28.toBitVec = m28 := by rw [h28_16, h28_15']
  have h29_16' : s16.regs.X29.toBitVec = fp := by rw [h29_16, h29_15']
  rw [hx0_15'] at hm16
  -- Offset 117: add x2, sp, #192
  refine step_add_imm (k := k + 117) (slice_getElem? hk (i := 117) rfl) ?_
  -- Offset 118: ldr x3, [x25, #48] (raw1.Y.l0)
  have hm16_Y1 : s16.dmem =⋆ Limbs6At (p1 + 48#64) raw1.Y ⋆ _ :=
    coordSlot_read (old := old.Y) heqY (by dsimp only [Base, CY] at hm16; ecancel using hm16)
  refine step_ldr_reg (k := k + 118) (slice_getElem? hk (i := 118) rfl) (val := raw1.Y.l0)
    (by dsimp only [Reg64s.getXReg]; simp_xreg_fast
        rw [h25_16', show (48 : Int64).toBitVec = 48#64 from rfl]; exact limbs6_word0 hm16_Y1) ?_
  -- Offsets 119..121: ldp x4..x9, [sp+432] (H3)
  refine step_ldp6_sp (k := k + 119)
    (slice_getElem? hk (i := 119) rfl) (slice_getElem? hk (i := 120) rfl) (slice_getElem? hk (i := 121) rfl)
    (by simp_xreg_fast; rw [hsp16']; exact hsp_al) (x := H3)
    (by simp_xreg_fast; rw [hsp16', show (432 : Int64).toBitVec = 432#64 from rfl]
        ecancel using hm16) ?_
  -- Offset 122: add x0, sp, #96
  refine step_add_imm (k := k + 122) (slice_getElem? hk (i := 122) rfl) ?_
  -- Offset 123: bl __ecp_nistz384_sub_morf => U1H2mX3 = U1H2 - X3 at [sp+96] (preserves x3 = raw1.Y.l0, ArgLimbs = H3!)
  refine ops.call_sub_morf (k := k + 123) (slice_getElem? hk (i := 123) rfl) hU1H2c hX3c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hX3reg)
    (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) X3 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) U1H2 ⋆ Limbs6At (sp + 240#64) S2 ⋆
      Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) Rval ⋆ Limbs6At (sp + 384#64) twoU1H2 ⋆
      Limbs6At (sp + 432#64) H3 ⋆ Limbs6At (sp + 480#64) R2 ⋆ Ssave ⋆ Base)
    (old := sc96)
    (by ecancel using hm16)
    (by intro m hm; simp_xreg_fast
        rw [hsp16', show (192 : Int64).toBitVec = 192#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hsp16', show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hm)
    fun U1H2mX3 s17 hU1mX3c hU1mX3m _ hU1mX3sav hm17 => ?_
  rcases hU1mX3sav with ⟨⟨_, hsp17, h24_17, h25_17, h26_17, h27_17, h28_17, h29_17, _, hv17⟩,
      h3_17, h4_17, h5_17, h6_17, h7_17, h8_17, h9_17⟩
  (try dsimp only at hsp17 h24_17 h25_17 h26_17 h27_17 h28_17 h29_17 hv17 h3_17 h4_17 h5_17 h6_17 h7_17 h8_17 h9_17 hm17); simp_xreg_fast at hsp17 h24_17 h25_17 h26_17 h27_17 h28_17 h29_17 hv17 h3_17 h4_17 h5_17 h6_17 h7_17 h8_17 h9_17 hm17
  have hsp17' : s17.regs.SP.toBitVec = sp := by rw [hsp17]; simp_xreg_fast; exact hsp16'
  have h24_17' : s17.regs.X24.toBitVec = dst := by rw [h24_17]; simp_xreg_fast; exact h24_16'
  have h25_17' : s17.regs.X25.toBitVec = p1 := by rw [h25_17]; simp_xreg_fast; exact h25_16'
  have h26_17' : s17.regs.X26.toBitVec = p2 := by rw [h26_17]; simp_xreg_fast; exact h26_16'
  have h27_17' : s17.regs.X27.toBitVec = m27 := by rw [h27_17]; simp_xreg_fast; exact h27_16'
  have h28_17' : s17.regs.X28.toBitVec = m28 := by rw [h28_17]; simp_xreg_fast; exact h28_16'
  have h29_17' : s17.regs.X29.toBitVec = fp := by rw [h29_17]; simp_xreg_fast; exact h29_16'
  have h3_17' : s17.regs.X3.toBitVec = raw1.Y.l0 := by rw [h3_17]; simp_xreg_fast
  have harg17 : ArgLimbs s17.regs = H3 := by
    dsimp only [ArgLimbs]; rw [h4_17, h5_17, h6_17, h7_17, h8_17, h9_17]; simp_xreg_fast
  rw [hsp16', show (96 : Int64).toBitVec = 96#64 from rfl] at hm17
  -- Offset 124: add x2, x25, #48
  refine step_add_imm (k := k + 124) (slice_getElem? hk (i := 124) rfl) ?_
  -- Offset 125: add x0, sp, #240
  refine step_add_imm (k := k + 125) (slice_getElem? hk (i := 125) rfl) ?_
  -- Offset 126: bl __ecp_nistz384_mul_mont => Y1H3 = H3 * raw1.Y at [sp+240]
  refine ops.call_mul_mont (k := k + 126) (slice_getElem? hk (i := 126) rfl) hH3c hY1c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp17']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg17)
    (by simp_xreg_fast; exact h3_17')
    (P := Limbs6At (sp + 48#64) X3 ⋆ Limbs6At (sp + 96#64) U1H2mX3 ⋆
      Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) U1H2 ⋆ Limbs6At (sp + 240#64) S2 ⋆
      Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) Rval ⋆ Limbs6At (sp + 384#64) twoU1H2 ⋆
      Limbs6At (sp + 432#64) H3 ⋆ Limbs6At (sp + 480#64) R2 ⋆ Ssave ⋆ Base)
    (old := S2)
    (by simp_xreg_fast; rw [hsp17']; ecancel using hm17)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h25_17', show (48 : Int64).toBitVec = 48#64 from rfl]
        exact coordSlot_read (old := old.Y) heqY (by dsimp only [Base, CY] at hm; ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hsp17', show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm)
    fun Y1H3 s18 hY1H3c hY1H3m _ hY1H3sav hm18 => ?_
  rcases hY1H3sav with ⟨⟨_, hsp18, h24_18, h25_18, h26_18, h27_18, h28_18, h29_18, _, hv18⟩, _⟩
  (try dsimp only at hsp18 h24_18 h25_18 h26_18 h27_18 h28_18 h29_18 hv18 hm18); simp_xreg_fast at hsp18 h24_18 h25_18 h26_18 h27_18 h28_18 h29_18 hv18 hm18
  have hsp18' : s18.regs.SP.toBitVec = sp := by rw [hsp18, hsp17']
  have h24_18' : s18.regs.X24.toBitVec = dst := by rw [h24_18, h24_17']
  have h25_18' : s18.regs.X25.toBitVec = p1 := by rw [h25_18, h25_17']
  have h26_18' : s18.regs.X26.toBitVec = p2 := by rw [h26_18, h26_17']
  have h27_18' : s18.regs.X27.toBitVec = m27 := by rw [h27_18, h27_17']
  have h28_18' : s18.regs.X28.toBitVec = m28 := by rw [h28_18, h28_17']
  have h29_18' : s18.regs.X29.toBitVec = fp := by rw [h29_18, h29_17']
  rw [hsp17', show (240 : Int64).toBitVec = 240#64 from rfl] at hm18
  -- Offset 127: ldr x3, [sp, #336] (Rval.l0)
  refine step_ldr_sp (k := k + 127) (slice_getElem? hk (i := 127) rfl)
    (by rw [hsp18']; exact hsp_al) (val := Rval.l0)
    (by rw [hsp18', show (336 : Int64).toBitVec = 336#64 from rfl]; exact limbs6_word0 (by ecancel using hm18)) ?_
  -- Offsets 128..130: ldp x4..x9, [sp+96] (U1H2mX3)
  refine step_ldp6_sp (k := k + 128)
    (slice_getElem? hk (i := 128) rfl) (slice_getElem? hk (i := 129) rfl) (slice_getElem? hk (i := 130) rfl)
    (by simp_xreg_fast; rw [hsp18']; exact hsp_al) (x := U1H2mX3)
    (by simp_xreg_fast; rw [hsp18', show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hm18) ?_
  -- Offset 131: add x2, sp, #336
  refine step_add_imm (k := k + 131) (slice_getElem? hk (i := 131) rfl) ?_
  -- Offset 132: add x0, sp, #96
  refine step_add_imm (k := k + 132) (slice_getElem? hk (i := 132) rfl) ?_
  -- Offset 133: bl __ecp_nistz384_mul_mont => RU1 = U1H2mX3 * Rval at [sp+96] (preserves x0 = sp+96!)
  refine ops.call_mul_mont (k := k + 133) (slice_getElem? hk (i := 133) rfl) hU1mX3c hRc
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp18']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (P := Limbs6At (sp + 48#64) X3 ⋆ Limbs6At (sp + 96#64) U1H2mX3 ⋆
      Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) U1H2 ⋆ Limbs6At (sp + 240#64) Y1H3 ⋆
      Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) Rval ⋆ Limbs6At (sp + 384#64) twoU1H2 ⋆
      Limbs6At (sp + 432#64) H3 ⋆ Limbs6At (sp + 480#64) R2 ⋆ Ssave ⋆ Base)
    (old := U1H2mX3)
    (by simp_xreg_fast; rw [hsp18']; ecancel using hm18)
    (by intro m hm; simp_xreg_fast
        rw [hsp18', show (336 : Int64).toBitVec = 336#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hsp18', show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hm)
    fun RU1 s19 hRU1c hRU1m hRU1reg hRU1sav hm19 => ?_
  rcases hRU1sav with ⟨⟨hx0_19, hsp19, h24_19, h25_19, h26_19, h27_19, h28_19, h29_19, _, hv19⟩, _⟩
  (try dsimp only at hx0_19 hsp19 h24_19 h25_19 h26_19 h27_19 h28_19 h29_19 hv19 hm19); simp_xreg_fast at hx0_19 hsp19 h24_19 h25_19 h26_19 h27_19 h28_19 h29_19 hv19 hm19
  have hx0_19' : s19.regs.X0.toBitVec = sp + 96#64 := by rw [hx0_19]; simp_xreg_fast; rw [hsp18', show (96 : Int64).toBitVec = 96#64 from rfl]
  have hsp19' : s19.regs.SP.toBitVec = sp := by rw [hsp19]; simp_xreg_fast; exact hsp18'
  have h24_19' : s19.regs.X24.toBitVec = dst := by rw [h24_19]; simp_xreg_fast; exact h24_18'
  have h25_19' : s19.regs.X25.toBitVec = p1 := by rw [h25_19]; simp_xreg_fast; exact h25_18'
  have h26_19' : s19.regs.X26.toBitVec = p2 := by rw [h26_19]; simp_xreg_fast; exact h26_18'
  have h27_19' : s19.regs.X27.toBitVec = m27 := by rw [h27_19]; simp_xreg_fast; exact h27_18'
  have h28_19' : s19.regs.X28.toBitVec = m28 := by rw [h28_19]; simp_xreg_fast; exact h28_18'
  have h29_19' : s19.regs.X29.toBitVec = fp := by rw [h29_19]; simp_xreg_fast; exact h29_18'
  rw [hsp18', show (96 : Int64).toBitVec = 96#64 from rfl] at hm19
  -- Offset 134: add x2, sp, #240
  refine step_add_imm (k := k + 134) (slice_getElem? hk (i := 134) rfl) ?_
  -- Offset 135: bl __ecp_nistz384_sub_from => Y3 = RU1 - Y1H3 at [x0] = [sp+96]
  refine ops.call_sub_from (k := k + 135) (slice_getElem? hk (i := 135) rfl) hRU1c hY1H3c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hRU1reg)
    (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) X3 ⋆ Limbs6At (sp + 96#64) RU1 ⋆
      Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) U1H2 ⋆ Limbs6At (sp + 240#64) Y1H3 ⋆
      Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) Rval ⋆ Limbs6At (sp + 384#64) twoU1H2 ⋆
      Limbs6At (sp + 432#64) H3 ⋆ Limbs6At (sp + 480#64) R2 ⋆ Ssave ⋆ Base)
    (old := RU1)
    (by ecancel using hm19)
    (by intro m hm; simp_xreg_fast
        rw [hsp19', show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast; rw [hx0_19']; ecancel using hm)
    fun Y3 s20 hY3c hY3m _ hY3sav hm20 => ?_
  rcases hY3sav with ⟨⟨_, hsp20, h24_20, h25_20, h26_20, h27_20, h28_20, h29_20, _, hv20⟩, _⟩
  (try dsimp only at hsp20 h24_20 h25_20 h26_20 h27_20 h28_20 h29_20 hv20 hm20); simp_xreg_fast at hsp20 h24_20 h25_20 h26_20 h27_20 h28_20 h29_20 hv20 hm20
  have hsp20' : s20.regs.SP.toBitVec = sp := by rw [hsp20, hsp19']
  have h24_20' : s20.regs.X24.toBitVec = dst := by rw [h24_20, h24_19']
  have h25_20' : s20.regs.X25.toBitVec = p1 := by rw [h25_20, h25_19']
  have h26_20' : s20.regs.X26.toBitVec = p2 := by rw [h26_20, h26_19']
  have h27_20' : s20.regs.X27.toBitVec = m27 := by rw [h27_20, h27_19']
  have h28_20' : s20.regs.X28.toBitVec = m28 := by rw [h28_20, h28_19']
  have h29_20' : s20.regs.X29.toBitVec = fp := by rw [h29_20, h29_19']
  rw [hx0_19'] at hm20
  -- Pack the 10 scratch slots (except X3, Y3, Z3) into one frame `ScRest`!
  let ScRest : DataMem → Prop :=
    Owned 48 sp ⋆ Limbs6At (sp + 48#64) X3 ⋆ Limbs6At (sp + 96#64) Y3 ⋆
    Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) U1H2 ⋆ Limbs6At (sp + 240#64) Y1H3 ⋆
    Limbs6At (sp + 288#64) H ⋆ Limbs6At (sp + 336#64) Rval ⋆ Limbs6At (sp + 384#64) twoU1H2 ⋆
    Limbs6At (sp + 432#64) H3 ⋆ Limbs6At (sp + 480#64) R2 ⋆ Ssave ⋆
    L1 ⋆ Limbs6At p2 raw2.X ⋆ Limbs6At (p2 + 48#64) raw2.Y ⋆ R
  -- Offsets 136..161: step_ct_select6 for X (spOff := 48, coordOff := 0)
  let RX_keep : DataMem → Prop := if inPlace then emp else Limbs6At p1 raw1.X
  refine step_ct_select6 (k := k + 136) (spOff := 48) (coordOff := 0)
    (slice_getElem? hk (i := 136) rfl) (slice_getElem? hk (i := 137) rfl)
    (slice_getElem? hk (i := 138) rfl) (slice_getElem? hk (i := 139) rfl)
    (slice_getElem? hk (i := 140) rfl) (slice_getElem? hk (i := 141) rfl)
    (slice_getElem? hk (i := 142) rfl) (slice_getElem? hk (i := 143) rfl)
    (slice_getElem? hk (i := 144) rfl) (slice_getElem? hk (i := 145) rfl)
    (slice_getElem? hk (i := 146) rfl) (slice_getElem? hk (i := 147) rfl)
    (slice_getElem? hk (i := 148) rfl) (slice_getElem? hk (i := 149) rfl)
    (slice_getElem? hk (i := 150) rfl) (slice_getElem? hk (i := 151) rfl)
    (slice_getElem? hk (i := 152) rfl) (slice_getElem? hk (i := 153) rfl)
    (slice_getElem? hk (i := 154) rfl) (slice_getElem? hk (i := 155) rfl)
    (slice_getElem? hk (i := 156) rfl) (slice_getElem? hk (i := 157) rfl)
    (slice_getElem? hk (i := 158) rfl) (slice_getElem? hk (i := 159) rfl)
    (slice_getElem? hk (i := 160) rfl) (slice_getElem? hk (i := 161) rfl)
    (v3 := X3) (v2 := raw2.X) (v1 := raw1.X) (old := if inPlace then raw1.X else old.X)
    (p1z := p1z) (p2z := p2z)
    (P := ScRest ⋆ CX ⋆ CY ⋆ CZ)
    (R_out := ScRest ⋆ RX_keep ⋆ CY ⋆ CZ)
    (by dsimp only [EntryAligned]; rw [hsp20']; exact hsp_al) h27_20' h28_20'
    (by dsimp only [ScRest, Base] at hm20 ⊢; ecancel using hm20)
    (by intro m hm; rw [hsp20', show (48 : Int64).toBitVec = 48#64 from rfl]; dsimp only [ScRest] at hm; ecancel using hm)
    (by intro m hm; rw [h26_20', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; dsimp only [ScRest] at hm; ecancel using hm)
    (by intro m hm; rw [h25_20', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact coordSlot_read (old := old.X) heq_in (by dsimp only [CX] at hm; ecancel using hm))
    (by intro m hm; rw [h24_20', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        have := coordSlot_write_ready (inPlace := inPlace) (dst := dst) (src := p1) (a := raw1.X) (old := old.X) (by dsimp only [CX] at hm; ecancel using hm)
        dsimp only [RX_keep]; ecancel using this)
    fun g21 _ m21 hg21_sp hg21_24 hg21_25 hg21_26 hg21_27 hg21_28 hg21_29 hm21 => ?_
  let selX : Limbs6 := if p2z then raw1.X else if p1z then raw2.X else X3
  have hg21_sp' : g21.SP.toBitVec = sp := by rw [hg21_sp, hsp20']
  have hg21_24' : g21.X24.toBitVec = dst := by rw [hg21_24, h24_20']
  have hg21_25' : g21.X25.toBitVec = p1 := by rw [hg21_25, h25_20']
  have hg21_26' : g21.X26.toBitVec = p2 := by rw [hg21_26, h26_20']
  have hg21_27' : g21.X27.toBitVec = m27 := by rw [hg21_27, h27_20']
  have hg21_28' : g21.X28.toBitVec = m28 := by rw [hg21_28, h28_20']
  have hg21_29' : g21.X29.toBitVec = fp := by rw [hg21_29, h29_20']
  rw [h24_20', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at hm21
  -- Offsets 162..187: step_ct_select6 for Y (spOff := 96, coordOff := 48)
  let RY_keep : DataMem → Prop := if inPlace then emp else Limbs6At (p1 + 48#64) raw1.Y
  refine step_ct_select6 (k := k + 162) (spOff := 96) (coordOff := 48)
    (slice_getElem? hk (i := 162) rfl) (slice_getElem? hk (i := 163) rfl)
    (slice_getElem? hk (i := 164) rfl) (slice_getElem? hk (i := 165) rfl)
    (slice_getElem? hk (i := 166) rfl) (slice_getElem? hk (i := 167) rfl)
    (slice_getElem? hk (i := 168) rfl) (slice_getElem? hk (i := 169) rfl)
    (slice_getElem? hk (i := 170) rfl) (slice_getElem? hk (i := 171) rfl)
    (slice_getElem? hk (i := 172) rfl) (slice_getElem? hk (i := 173) rfl)
    (slice_getElem? hk (i := 174) rfl) (slice_getElem? hk (i := 175) rfl)
    (slice_getElem? hk (i := 176) rfl) (slice_getElem? hk (i := 177) rfl)
    (slice_getElem? hk (i := 178) rfl) (slice_getElem? hk (i := 179) rfl)
    (slice_getElem? hk (i := 180) rfl) (slice_getElem? hk (i := 181) rfl)
    (slice_getElem? hk (i := 182) rfl) (slice_getElem? hk (i := 183) rfl)
    (slice_getElem? hk (i := 184) rfl) (slice_getElem? hk (i := 185) rfl)
    (slice_getElem? hk (i := 186) rfl) (slice_getElem? hk (i := 187) rfl)
    (v3 := Y3) (v2 := raw2.Y) (v1 := raw1.Y) (old := if inPlace then raw1.Y else old.Y)
    (p1z := p1z) (p2z := p2z)
    (P := ScRest ⋆ Limbs6At dst selX ⋆ RX_keep ⋆ CY ⋆ CZ)
    (R_out := ScRest ⋆ Limbs6At dst selX ⋆ RX_keep ⋆ RY_keep ⋆ CZ)
    (by dsimp only [EntryAligned]; rw [hg21_sp']; exact hsp_al) hg21_27' hg21_28'
    (by ecancel using hm21)
    (by intro m hm; rw [hg21_sp', show (96 : Int64).toBitVec = 96#64 from rfl]; dsimp only [ScRest] at hm; ecancel using hm)
    (by intro m hm; rw [hg21_26', show (48 : Int64).toBitVec = 48#64 from rfl]; dsimp only [ScRest] at hm; ecancel using hm)
    (by intro m hm; rw [hg21_25', show (48 : Int64).toBitVec = 48#64 from rfl]
        exact coordSlot_read (old := old.Y) heqY (by dsimp only [CY] at hm; ecancel using hm))
    (by intro m hm; rw [hg21_24', show (48 : Int64).toBitVec = 48#64 from rfl]
        have := coordSlot_write_ready (inPlace := inPlace) (dst := dst + 48#64) (src := p1 + 48#64) (a := raw1.Y) (old := old.Y) (by dsimp only [CY] at hm; ecancel using hm)
        dsimp only [RY_keep]; ecancel using this)
    fun g22 _ m22 hg22_sp hg22_24 hg22_25 hg22_26 hg22_27 hg22_28 hg22_29 hm22 => ?_
  let selY : Limbs6 := if p2z then raw1.Y else if p1z then raw2.Y else Y3
  have hg22_sp' : g22.SP.toBitVec = sp := by rw [hg22_sp, hg21_sp']
  have hg22_24' : g22.X24.toBitVec = dst := by rw [hg22_24, hg21_24']
  have hg22_25' : g22.X25.toBitVec = p1 := by rw [hg22_25, hg21_25']
  have hg22_27' : g22.X27.toBitVec = m27 := by rw [hg22_27, hg21_27']
  have hg22_28' : g22.X28.toBitVec = m28 := by rw [hg22_28, hg21_28']
  have hg22_29' : g22.X29.toBitVec = fp := by rw [hg22_29, hg21_29']
  rw [hg21_24', show (48 : Int64).toBitVec = 48#64 from rfl] at hm22
  -- Offsets 188..190: adrp x26, .Lone_mont; add x26, x26, :lo12:.Lone_mont; sub x26, x26, #96
  refine step_adrp (k := k + 188) (slice_getElem? hk (i := 188) rfl) hlone ?_
  refine step_add_lo12 (k := k + 189) (slice_getElem? hk (i := 189) rfl) hlone ?_
  refine step_sub_imm (k := k + 190) (slice_getElem? hk (i := 190) rfl) ?_
  -- Offsets 191..216: step_ct_select6 for Z (spOff := 144, coordOff := 96)
  let RZ_keep : DataMem → Prop := if inPlace then emp else Limbs6At (p1 + 96#64) raw1.Z
  refine step_ct_select6 (k := k + 191) (spOff := 144) (coordOff := 96)
    (slice_getElem? hk (i := 191) rfl) (slice_getElem? hk (i := 192) rfl)
    (slice_getElem? hk (i := 193) rfl) (slice_getElem? hk (i := 194) rfl)
    (slice_getElem? hk (i := 195) rfl) (slice_getElem? hk (i := 196) rfl)
    (slice_getElem? hk (i := 197) rfl) (slice_getElem? hk (i := 198) rfl)
    (slice_getElem? hk (i := 199) rfl) (slice_getElem? hk (i := 200) rfl)
    (slice_getElem? hk (i := 201) rfl) (slice_getElem? hk (i := 202) rfl)
    (slice_getElem? hk (i := 203) rfl) (slice_getElem? hk (i := 204) rfl)
    (slice_getElem? hk (i := 205) rfl) (slice_getElem? hk (i := 206) rfl)
    (slice_getElem? hk (i := 207) rfl) (slice_getElem? hk (i := 208) rfl)
    (slice_getElem? hk (i := 209) rfl) (slice_getElem? hk (i := 210) rfl)
    (slice_getElem? hk (i := 211) rfl) (slice_getElem? hk (i := 212) rfl)
    (slice_getElem? hk (i := 213) rfl) (slice_getElem? hk (i := 214) rfl)
    (slice_getElem? hk (i := 215) rfl) (slice_getElem? hk (i := 216) rfl)
    (v3 := Z3) (v2 := .LONE_mont) (v1 := raw1.Z) (old := if inPlace then raw1.Z else old.Z)
    (p1z := p1z) (p2z := p2z)
    (P := ScRest ⋆ Limbs6At dst selX ⋆ RX_keep ⋆ Limbs6At (dst + 48#64) selY ⋆ RY_keep ⋆ CZ)
    (R_out := ScRest ⋆ Limbs6At dst selX ⋆ RX_keep ⋆ Limbs6At (dst + 48#64) selY ⋆ RY_keep ⋆ RZ_keep)
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hg22_sp']; exact hsp_al)
    (by simp_xreg_fast; exact hg22_27')
    (by simp_xreg_fast; exact hg22_28')
    (by ecancel using hm22)
    (by intro m hm; simp_xreg_fast
        rw [hg22_sp', show (144 : Int64).toBitVec = 144#64 from rfl]; dsimp only [ScRest] at hm; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [adrp_add_lo12, show (96 : Int64).toBitVec = 96#64 from rfl]
        have hsub : lone_mont.toBitVec - 96#64 + 96#64 = lone_mont.toBitVec := by bv_omega
        rw [hsub]; dsimp only [ScRest, L1, LONE_montAt] at hm; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hg22_25', show (96 : Int64).toBitVec = 96#64 from rfl]
        exact coordSlot_read (old := old.Z) heqZ (by dsimp only [CZ] at hm; ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hg22_24', show (96 : Int64).toBitVec = 96#64 from rfl]
        have := coordSlot_write_ready (inPlace := inPlace) (dst := dst + 96#64) (src := p1 + 96#64) (a := raw1.Z) (old := old.Z) (by dsimp only [CZ] at hm; ecancel using hm)
        dsimp only [RZ_keep]; ecancel using this)
    fun g23 _ m23 _ _ _ _ _ _ hg23_29 hm23 => ?_
  let selZ : Limbs6 := if p2z then raw1.Z else if p1z then .LONE_mont else Z3
  let out : RawJacobianPoint := ⟨selX, selY, selZ⟩
  have hg23_29' : g23.X29.toBitVec = fp := by
    rw [hg23_29]; simp_xreg_fast; exact hg22_29'
  -- Pack the 10 scratch slots back into Owned 528 sp, and pack out into JacOut
  have hm23_packed : m23 =⋆ Ssave ⋆ (Owned 528 sp ⋆ L1 ⋆ AffAt p2 raw2 ⋆ JacOut inPlace dst p1 raw1 out ⋆ R) := by
    (try dsimp only at hm23); simp_xreg_fast at hm23
    rw [hg22_24', show (96 : Int64).toBitVec = 96#64 from rfl] at hm23
    dsimp only [ScRest] at hm23
    have h1  := words6_to_owned48 (a := sp + 48#64)  (x := X3)      (by ecancel using hm23)
    have h2  := words6_to_owned48 (a := sp + 96#64)  (x := Y3)      (by ecancel using h1)
    have h3  := words6_to_owned48 (a := sp + 144#64) (x := Z3)      (by ecancel using h2)
    have h4  := words6_to_owned48 (a := sp + 192#64) (x := U1H2)    (by ecancel using h3)
    have h5  := words6_to_owned48 (a := sp + 240#64) (x := Y1H3)    (by ecancel using h4)
    have h6  := words6_to_owned48 (a := sp + 288#64) (x := H)       (by ecancel using h5)
    have h7  := words6_to_owned48 (a := sp + 336#64) (x := Rval)    (by ecancel using h6)
    have h8  := words6_to_owned48 (a := sp + 384#64) (x := twoU1H2) (by ecancel using h7)
    have h9  := words6_to_owned48 (a := sp + 432#64) (x := H3)      (by ecancel using h8)
    have h10 := words6_to_owned48 (a := sp + 480#64) (x := R2)      (by ecancel using h9)
    rw [owned_528_split, jacOut_split]; dsimp only [AffAt, out]
    cases inPlace <;> simp only [RX_keep, RY_keep, RZ_keep, Bool.false_eq_true, ↓reduceIte, emp_sep, sep_emp] at h10 ⊢ <;> ecancel using h10
  -- Offsets 217..224: restore96EpiloguePoint
  refine step_call_slice (k := k + 217)
    (restore96EpiloguePoint_spec L ra t.regs.X29.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
      t.regs.X23.toBitVec t.regs.X24.toBitVec t.regs.X25.toBitVec t.regs.X26.toBitVec
      t.regs.X27.toBitVec t.regs.X28.toBitVec
      (Owned 528 sp ⋆ L1 ⋆ AffAt p2 raw2 ⋆ JacOut inPlace dst p1 raw1 out ⋆ R))
    (by refine ⟨by rw [hg23_29']; exact hfp_al, by rw [hg23_29', ← hlr]; dsimp only [Ssave] at hm23_packed; exact hm23_packed⟩)
    ?_
    (slice_of_slice hk (off := 217) (sub := restore96EpiloguePoint) rfl (by decide))
  rintro s24 ⟨hsp24, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hv24, hm24⟩
  rw [hg23_29'] at hsp24 hm24
  have hout_eq : out =
      (if raw2.X = .zero ∧ raw2.Y = .zero then raw1
       else if raw1.Z = .zero then ⟨raw2.X, raw2.Y, .LONE_mont⟩
       else ⟨X3, Y3, Z3⟩) := by
    dsimp only [out, selX, selY, selZ, p1z, p2z]
    by_cases h2 : raw2.X = .zero ∧ raw2.Y = .zero
    · simp [h2]
    · by_cases h1 : raw1.Z = .zero
      · simp [h2, h1]
      · simp [h2, h1]
  have hrep_out : JacobianRep out (P + Q.toJacobian) := by
    rw [hout_eq]
    apply EccAlgebra.point_add_affine_algebra (raw3 := ⟨X3, Y3, Z3⟩) hrep1 hrep2 hpre hX3c hY3c hZ3c
    · dsimp only; rw [hZ3m, hHm, hU2m, hZ1Z1m]; ring
    · dsimp only; rw [hX3m, hX3am, hR2m, h2Um, hH3m, hU1H2m, hH2m, hRm, hS2m, hZ31m, hHm, hU2m, hZ1Z1m]; ring
    · dsimp only; rw [hY3m, hRU1m, hU1mX3m, hY1H3m, hH3m, hU1H2m, hH2m, hRm, hS2m, hZ31m, hHm, hU2m, hZ1Z1m]; ring
  refine ⟨rfl, out, hrep_out,
    ⟨⟨by rw [hsp24]; dsimp only [fp, sp0]; bv_omega,
      ⟨UInt64.eq_of_toBitVec_eq h19, UInt64.eq_of_toBitVec_eq h20,
       UInt64.eq_of_toBitVec_eq h21, UInt64.eq_of_toBitVec_eq h22,
       UInt64.eq_of_toBitVec_eq h23, UInt64.eq_of_toBitVec_eq h24,
       UInt64.eq_of_toBitVec_eq h25, UInt64.eq_of_toBitVec_eq h26,
       UInt64.eq_of_toBitVec_eq h27, UInt64.eq_of_toBitVec_eq h28,
       UInt64.eq_of_toBitVec_eq h29⟩,
      by rw [show (624 : Nat) = 528 + 96 from rfl, reserve_split_frame 528 96 sp0 (by omega)]
         dsimp only [sp, fp, sp0, L1] at hm24 ⊢; ecancel using hm24⟩,
     by dsimp only [SavedVRegs]; rw [hv24, hv20, hv19, hv18, hv17, hv16, hv15, hv14, hv12, hv11, hv10, hv9, hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

theorem ecp_nistz384_point_add_affine_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_point_add_affine.length = Asm.ecp_nistz384_point_add_affine)
    {hmem_entry : "ecp_nistz384_point_add_affine" ∈ Kraken.Program.labels prog}
    {lone_mont : Int64} (hlone : L.label? ".Lone_mont" = some lone_mont)
    (ops : FieldOps (L := L) (prog := prog)) [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (raw2 : RawAffinePoint) (P : JacobianPoint) (Q : AffinePoint)
    (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        AAPCS64.Call 624
          (LONE_montAt lone_mont.toBitVec ⋆ AffAt t.regs.X2.toBitVec raw2 ⋆
           JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + Q.toJacobian) ∧
        FullRet 624
          (LONE_montAt lone_mont.toBitVec ⋆ AffAt t.regs.X2.toBitVec raw2 ⋆
           JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add_affine") hmem_entry L := by
  intro t ⟨h1, h2, hpre, hsp, hlr, hm⟩
  have hm' : t.dmem =⋆ Reserve 624 t.regs.SP.toBitVec ⋆
      (LONE_montAt lone_mont.toBitVec ⋆ AffAt t.regs.X2.toBitVec raw2 ⋆
       JacIn false t.regs.X0.toBitVec t.regs.X1.toBitVec raw1 old ⋆ R) := by
    dsimp only [JacIn]; simp only [Bool.false_eq_true, ↓reduceIte]; ecancel using hm
  refine eventually_weaken _ _ _ _ ?_
    (ecp_nistz384_point_add_affine_spec_general hk (hmem_entry := hmem_entry) hlone ops false raw1 old raw2 P Q ra R t
      ⟨h1, h2, hpre, fun h => Bool.noConfusion h, hsp, hlr, hm'⟩)
  rintro ⟨st, pc⟩ ⟨hpc, raw3, hrep3, ⟨hsp', hcal, hmem⟩, hv⟩
  refine ⟨hpc, raw3, hrep3, ⟨hsp', hcal, ?_⟩, hv⟩
  dsimp only [JacOut] at hmem; simp only [Bool.false_eq_true, ↓reduceIte] at hmem
  ecancel using hmem

theorem ecp_nistz384_point_add_affine_inplace_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_point_add_affine.length = Asm.ecp_nistz384_point_add_affine)
    {hmem_entry : "ecp_nistz384_point_add_affine" ∈ Kraken.Program.labels prog}
    {lone_mont : Int64} (hlone : L.label? ".Lone_mont" = some lone_mont)
    (ops : FieldOps (L := L) (prog := prog)) [Fact p.Prime]
    (raw1 : RawJacobianPoint) (raw2 : RawAffinePoint) (P : JacobianPoint) (Q : AffinePoint)
    (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧ t.regs.X0 = t.regs.X1 ∧
        AAPCS64.Call 624
          (LONE_montAt lone_mont.toBitVec ⋆ AffAt t.regs.X2.toBitVec raw2 ⋆
           JacAt t.regs.X0.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + Q.toJacobian) ∧
        FullRet 624
          (LONE_montAt lone_mont.toBitVec ⋆ AffAt t.regs.X2.toBitVec raw2 ⋆
           JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add_affine") hmem_entry L := by
  intro t ⟨h1, h2, hpre, heq, hcall⟩
  exact ecp_nistz384_point_add_affine_spec_general hk (hmem_entry := hmem_entry) hlone ops true raw1 raw1 raw2 P Q ra R t
    ⟨h1, h2, hpre, fun _ => congrArg UInt64.toBitVec heq, hcall⟩

end P384.PointAddAffine
