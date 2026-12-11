import P384AArch64.MontRed
import P384AArch64.FieldAddSub

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64
open P384.FragTactics
open P384.InstrRules
open P384.CommonFrags
open P384.MontRed
open P384.FieldAddSub (step_bl_callSpec slice_getElem? slice_of_slice callSpec_eq_of_getElem?)

namespace P384.FieldMulMont

/-! ### Round helpers for `__ecp_nistz384_mul_mont` -/

/-- Round 0 mul + umulh + ldr next b + add chain (19 instructions, offsets `1..19`). -/
private theorem step_mul_round0_core {L : Labels} [WellFormedLayout Asm.__ecp_nistz384_mul_mont]
    {s : MachineData} {a b : Limbs6} {sc0 : BitVec 64} {P R_b R_rest : DataMem → Prop}
    {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hb0 : s.regs.X3.toBitVec = b.l0)
    (hmem : s.dmem =⋆ Word64At s.regs.SP.toBitVec sc0 ⋆ R_rest ⋆ P)
    (hPb : ∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b)
    (hk : ∀ (p1 p2 p3 p4 p5 p6 : BitVec 64) (g0 : Reg64s) (st0 : StatusFlags),
      ((a.l0 * b.l0).toNat : ℤ) + 2 ^ 64 * ((Limbs6.mk p1 p2 p3 p4 p5 p6).toNat : ℤ) =
        (a.toNat : ℤ) * (b.l0.toNat : ℤ) →
      (g0.getXReg .X16).toBitVec = a.l0 * b.l0 →
      (g0.getXReg .X17).toBitVec = p1 → (g0.getXReg .X19).toBitVec = p2 →
      (g0.getXReg .X20).toBitVec = p3 → (g0.getXReg .X21).toBitVec = p4 →
      (g0.getXReg .X22).toBitVec = p5 → (g0.getXReg .X23).toBitVec = p6 →
      (g0.getXReg .X3).toBitVec = b.l1 →
      g0.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [.X3, .X10, .X11, .X12, .X13, .X14, .X15, .X16, .X17, .X19, .X20, .X21, .X22, .X23] →
        g0.getXReg r = s.regs.getXReg r) →
      Eventually (step1 Asm.__ecp_nistz384_mul_mont.toExecutable L) post
        ⟨{ s with regs := g0, status := st0 },
         Asm.__ecp_nistz384_mul_mont.toExecutable.addrOf 20⟩) :
    Eventually (step1 Asm.__ecp_nistz384_mul_mont.toExecutable L) post
      ⟨s, Asm.__ecp_nistz384_mul_mont.toExecutable.addrOf 1⟩ := by
  have ha0 : s.regs.X4.toBitVec = a.l0 := by rw [← ha]; rfl
  have ha1 : s.regs.X5.toBitVec = a.l1 := by rw [← ha]; rfl
  have ha2 : s.regs.X6.toBitVec = a.l2 := by rw [← ha]; rfl
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  have hmb : s.dmem =⋆ Word64At (s.regs.X2.toBitVec + 8#64) b.l1 ⋆
      (Word64At s.regs.SP.toBitVec sc0 ⋆ R_rest ⋆
       Word64At s.regs.X2.toBitVec b.l0 ⋆ Word64At (s.regs.X2.toBitVec + 16#64) b.l2 ⋆
       Word64At (s.regs.X2.toBitVec + 24#64) b.l3 ⋆ Word64At (s.regs.X2.toBitVec + 32#64) b.l4 ⋆
       Word64At (s.regs.X2.toBitVec + 40#64) b.l5 ⋆ R_b) := by
    have h1 := sep_lift (fun _ h => hPb _ h) (by ecancel using hmem)
    dsimp only [Limbs6At] at h1; ecancel using h1
  refine step_mul (k := 1) rfl ?_; refine step_umulh (k := 2) rfl ?_
  refine step_mul (k := 3) rfl ?_; refine step_umulh (k := 4) rfl ?_
  refine step_mul (k := 5) rfl ?_; refine step_umulh (k := 6) rfl ?_
  refine step_mul (k := 7) rfl ?_; refine step_umulh (k := 8) rfl ?_
  refine step_mul (k := 9) rfl ?_; refine step_umulh (k := 10) rfl ?_
  refine step_mul (k := 11) rfl ?_; refine step_umulh (k := 12) rfl ?_
  refine step_ldr_reg (k := 13) rfl (val := b.l1)
    (by simp_xreg_fast; dsimp only [Reg64s.getXReg]
        simpa only [show (8 : Int64).toBitVec = 8#64 from rfl] using hmb) ?_
  refine step_adds_rr (k := 14) rfl fun p1 c0 st0 _ hst0 hp1 => ?_
  refine step_adcs_rr (k := 15) rfl fun p2 c1 st1 hst1 hp2 => ?_
  refine step_adcs_rr (k := 16) rfl fun p3 c2 st2 hst2 hp3 => ?_
  refine step_adcs_rr (k := 17) rfl fun p4 c3 st3 hst3 hp4 => ?_
  refine step_adcs_rr (k := 18) rfl fun p5 c4 st4 hst4 hp5 => ?_
  refine step_adc_rr (k := 19) rfl fun p6 c5 _ hp6 => ?_
  try dsimp only [Reg64s.getXReg] at hp1 hp2 hp3 hp4 hp5 hp6
  simp only [ha0, ha1, ha2, ha3, ha4, ha5, hb0] at hp1 hp2 hp3 hp4 hp5 hp6
  rw [hst0] at hp2; rw [hst1] at hp3; rw [hst2] at hp4; rw [hst3] at hp5; rw [hst4] at hp6
  have hmul0 : ((a.l0 * b.l0).toNat : ℤ) + 2 ^ 64 * ((Limbs6.mk p1 p2 p3 p4 p5 p6).toNat : ℤ) =
      (a.toNat : ℤ) * (b.l0.toNat : ℤ) := by
    have htel := add6_telescope (a := ⟨a.l1 * b.l0, a.l2 * b.l0, a.l3 * b.l0, a.l4 * b.l0, a.l5 * b.l0,
        (BitVec.ofInt 128 (a.l5.unsigned * b.l0.unsigned)).extractLsb' 64 64⟩)
      (b := ⟨(BitVec.ofInt 128 (a.l0.unsigned * b.l0.unsigned)).extractLsb' 64 64,
        (BitVec.ofInt 128 (a.l1.unsigned * b.l0.unsigned)).extractLsb' 64 64,
        (BitVec.ofInt 128 (a.l2.unsigned * b.l0.unsigned)).extractLsb' 64 64,
        (BitVec.ofInt 128 (a.l3.unsigned * b.l0.unsigned)).extractLsb' 64 64,
        (BitVec.ofInt 128 (a.l4.unsigned * b.l0.unsigned)).extractLsb' 64 64, 0#64⟩)
      (s := ⟨p1, p2, p3, p4, p5, p6⟩) hp1 hp2 hp3 hp4 hp5 hp6
    have hm0 := mul64_umulh_eq a.l0 b.l0; have hm1 := mul64_umulh_eq a.l1 b.l0
    have hm2 := mul64_umulh_eq a.l2 b.l0; have hm3 := mul64_umulh_eq a.l3 b.l0
    have hm4 := mul64_umulh_eq a.l4 b.l0; have hm5 := mul64_umulh_eq a.l5 b.l0
    have hprod_lt : a.toNat * b.l0.toNat < 2 ^ 448 := by nlinarith [a.toNat_lt, b.l0.isLt]
    have hsum : ((a.l0 * b.l0).toNat : ℤ) + 2 ^ 64 * (((Limbs6.mk p1 p2 p3 p4 p5 p6).toNat : ℤ) +
        (if c5 then (2 ^ 384 : ℤ) else 0)) = (a.toNat : ℤ) * (b.l0.toNat : ℤ) := by
      dsimp only [Limbs6.toNat] at htel ⊢
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at htel
      push_cast at htel ⊢
      linear_combination 2 ^ 64 * htel + hm0 + 2 ^ 64 * hm1 + 2 ^ 128 * hm2 +
        2 ^ 192 * hm3 + 2 ^ 256 * hm4 + 2 ^ 320 * hm5
    have hc5_false : c5 = false := by
      cases c5
      · rfl
      · simp only [↓reduceIte] at hsum
        have hltZ : (a.toNat : ℤ) * (b.l0.toNat : ℤ) < 2 ^ 448 := by exact_mod_cast hprod_lt
        linarith [Int.natCast_nonneg (a.l0 * b.l0).toNat,
          Int.natCast_nonneg (Limbs6.mk p1 p2 p3 p4 p5 p6).toNat]
    simpa only [hc5_false, Bool.false_eq_true, ↓reduceIte, add_zero] using hsum
  refine hk p1 p2 p3 p4 p5 p6 _ _ hmul0
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne,
          UInt64.toBitVec_ofBitVec]; dsimp only [Reg64s.getXReg]; rw [ha0, hb0])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp only [setRegOrZr64_reg, getXReg_setXReg_self, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp only [setRegOrZr64_reg, setXReg_SP])
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨hx3, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx19, hx20, hx21, hx22, hx23⟩
        simp only [setRegOrZr64_reg,
          getXReg_setXReg_ne _ (Ne.symm hx23), getXReg_setXReg_ne _ (Ne.symm hx22),
          getXReg_setXReg_ne _ (Ne.symm hx21), getXReg_setXReg_ne _ (Ne.symm hx20),
          getXReg_setXReg_ne _ (Ne.symm hx19), getXReg_setXReg_ne _ (Ne.symm hx17),
          getXReg_setXReg_ne _ (Ne.symm hx16), getXReg_setXReg_ne _ (Ne.symm hx15),
          getXReg_setXReg_ne _ (Ne.symm hx14), getXReg_setXReg_ne _ (Ne.symm hx13),
          getXReg_setXReg_ne _ (Ne.symm hx12), getXReg_setXReg_ne _ (Ne.symm hx11),
          getXReg_setXReg_ne _ (Ne.symm hx10), getXReg_setXReg_ne _ (Ne.symm hx3)])

/-- Round 0 mul + red + store (32 instructions, offsets `1..32`). -/
private theorem step_mul_round0 {L : Labels} [WellFormedLayout Asm.__ecp_nistz384_mul_mont]
    {s : MachineData} {a b : Limbs6} {sc0 : BitVec 64} {P R_b R_rest : DataMem → Prop}
    {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hb0 : s.regs.X3.toBitVec = b.l0)
    (hsp : EntryAligned s)
    (hmem : s.dmem =⋆ Word64At s.regs.SP.toBitVec sc0 ⋆ R_rest ⋆ P)
    (hPb : ∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b)
    (hk : ∀ (r1 r2 r3 r4 r5 r6 m0 : BitVec 64) (rb0 : Bool)
        (g : Reg64s) (st : StatusFlags) (m' : DataMem),
      let acc : Limbs6 := ⟨r1, r2, r3, r4, r5, r6⟩
      (a.toNat : ℤ) * (b.l0.toNat : ℤ) + (m0.toNat : ℤ) * (p : ℤ) =
        2 ^ 64 * ((acc.toNat : ℤ) - (if rb0 then (2 ^ 192 : ℤ) else 0)) + (m0.toNat : ℤ) * (2 ^ 384 : ℤ) →
      g.X17.toBitVec = r1 → g.X19.toBitVec = r2 → g.X20.toBitVec = r3 →
      g.X21.toBitVec = r4 → g.X22.toBitVec = r5 → g.X23.toBitVec = r6 →
      g.X1.toBitVec = (if rb0 then 1#64 else 0#64) →
      g.X3.toBitVec = b.l1 →
      ArgLimbs g = a →
      g.X0 = s.regs.X0 → g.X2 = s.regs.X2 → g.SP = s.regs.SP →
      g.X24 = s.regs.X24 → g.X25 = s.regs.X25 → g.X26 = s.regs.X26 →
      g.X27 = s.regs.X27 → g.X28 = s.regs.X28 → g.X29 = s.regs.X29 → g.X30 = s.regs.X30 →
      (m' =⋆ Word64At s.regs.SP.toBitVec m0 ⋆ R_rest ⋆ P) →
      Eventually (step1 Asm.__ecp_nistz384_mul_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st, dmem := m' },
         Asm.__ecp_nistz384_mul_mont.toExecutable.addrOf 33⟩) :
    Eventually (step1 Asm.__ecp_nistz384_mul_mont.toExecutable L) post
      ⟨s, Asm.__ecp_nistz384_mul_mont.toExecutable.addrOf 1⟩ := by
  refine step_mul_round0_core ha hb0 hmem hPb
    fun p1 p2 p3 p4 p5 p6 g0 st0 hmul0 hg0_16 hg0_17 hg0_19 hg0_20 hg0_21 hg0_22 hg0_23 hg0_3 hg0_sp hg0_o => ?_
  refine step_mont_word_red (k := 20)
    (rx := .X16) (r1 := .X17) (r2 := .X19) (r3 := .X20)
    (rt0 := .X10) (rt1 := .X11) (rt2 := .X12) (rb_src := .XZR)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) (rb := false) rfl
    fun r1' r2' r3' rb0 g st hred hm0 hr1 hr2 hr3 hx1 hsp_g _ hother => ?_
  dsimp only at hred hm0 hsp_g hother
  rw [hg0_16, hg0_17, hg0_19, hg0_20] at hred
  rw [hg0_16] at hm0
  have hsp_g_s : g.SP = s.regs.SP := hsp_g.trans hg0_sp
  let m0 := (a.l0 * b.l0) + ((a.l0 * b.l0) <<< 32)
  have hsp_g' : g.SP.toBitVec = s.regs.SP.toBitVec := congrArg UInt64.toBitVec hsp_g_s
  refine step_str_sp (k := 32) rfl (by rw [hsp_g']; exact hsp) (old := sc0) (R := R_rest ⋆ P)
    (by dsimp only; rw [hsp_g', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; ecancel using hmem)
    fun m' hm' => ?_
  have hr4 : g.X21.toBitVec = p4 := by
    change (g.getXReg .X21).toBitVec = p4; rw [hother .X21 (by simp)]; exact hg0_21
  have hr5 : g.X22.toBitVec = p5 := by
    change (g.getXReg .X22).toBitVec = p5; rw [hother .X22 (by simp)]; exact hg0_22
  have hr6 : g.X23.toBitVec = p6 := by
    change (g.getXReg .X23).toBitVec = p6; rw [hother .X23 (by simp)]; exact hg0_23
  have hinv : (a.toNat : ℤ) * (b.l0.toNat : ℤ) + (m0.toNat : ℤ) * (p : ℤ) =
      2 ^ 64 * (((Limbs6.mk r1' r2' r3' p4 p5 p6).toNat : ℤ) - (if rb0 then (2 ^ 192 : ℤ) else 0)) +
      (m0.toNat : ℤ) * (2 ^ 384 : ℤ) := by
    dsimp only [Limbs6.toNat, m0] at hmul0 hred ⊢
    push_cast at hmul0 hred ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hred
    linear_combination hred - hmul0
  have hother_s : ∀ r : XReg,
      r ∉ [.X1, .X3, .X10, .X11, .X12, .X13, .X14, .X15, .X16, .X17, .X19, .X20, .X21, .X22, .X23] →
      g.getXReg r = s.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨hx1, hx3, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx19, hx20, hx21, hx22, hx23⟩
    rw [hother r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hx16, hx17, hx19, hx20, hx10, hx11, hx12, hx1⟩)]
    exact hg0_o r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hx3, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx19, hx20, hx21, hx22, hx23⟩)
  refine hk r1' r2' r3' p4 p5 p6 m0 rb0 g st m' hinv hr1 hr2 hr3 hr4 hr5 hr6 hx1
    (by change (g.getXReg .X3).toBitVec = b.l1; rw [hother .X3 (by simp)]; exact hg0_3)
    (by dsimp only [ArgLimbs]
        have h4 := hother_s .X4 (by simp); have h5 := hother_s .X5 (by simp)
        have h6 := hother_s .X6 (by simp); have h7 := hother_s .X7 (by simp)
        have h8 := hother_s .X8 (by simp); have h9 := hother_s .X9 (by simp)
        dsimp only [Reg64s.getXReg] at h4 h5 h6 h7 h8 h9
        rw [h4, h5, h6, h7, h8, h9]; exact ha)
    (hother_s .X0 (by simp))
    (hother_s .X2 (by simp)) hsp_g_s
    (hother_s .X24 (by simp))
    (hother_s .X25 (by simp))
    (hother_s .X26 (by simp))
    (hother_s .X27 (by simp))
    (hother_s .X28 (by simp))
    (hother_s .X29 (by simp))
    (hother_s .X30 (by simp))
    (by rw [hsp_g', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, hm0] at hm'; ecancel using hm')

/-- Parameterized mul-acc + ldr-next + word-red + str-sp round (39 instructions, rounds 1..4). -/
private theorem step_mul_round_mid {L : Labels} [WellFormedLayout Asm.__ecp_nistz384_mul_mont]
    {k : Nat} {a0 a1 a2 a3 a4 a5 a6 : XReg} {bOff spOff : Int64}
    (hp1_0  : Asm.__ecp_nistz384_mul_mont[k]?      = some (.instr ⟨.W64, .MADD (.low (.reg .X10) .W64) (.low (.reg .X4) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (hp1_1  : Asm.__ecp_nistz384_mul_mont[k + 1]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X11) .W64) (.low (.reg .X5) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (hp1_2  : Asm.__ecp_nistz384_mul_mont[k + 2]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X12) .W64) (.low (.reg .X6) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (hp1_3  : Asm.__ecp_nistz384_mul_mont[k + 3]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X13) .W64) (.low (.reg .X7) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (hp1_4  : Asm.__ecp_nistz384_mul_mont[k + 4]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X14) .W64) (.low (.reg .X8) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (hp1_5  : Asm.__ecp_nistz384_mul_mont[k + 5]?  = some (.instr ⟨.W64, .MADD (.low (.reg .X15) .W64) (.low (.reg .X9) .W64) (.low (.reg .X3) .W64) (.low .XZR .W64)⟩))
    (hp1_6  : Asm.__ecp_nistz384_mul_mont[k + 6]?  = some (.instr ⟨.W64, .ADDS_s (.low (.reg a0) .W64) (.low (.reg a0) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    (hp1_7  : Asm.__ecp_nistz384_mul_mont[k + 7]?  = some (.instr ⟨.W64, .UMULH (.low (.reg .X10) .W64) (.low (.reg .X4) .W64) (.low (.reg .X3) .W64)⟩))
    (hp1_8  : Asm.__ecp_nistz384_mul_mont[k + 8]?  = some (.instr ⟨.W64, .ADCS (.low (.reg a1) .W64) (.low (.reg a1) .W64) (.low (.reg .X11) .W64)⟩))
    (hp1_9  : Asm.__ecp_nistz384_mul_mont[k + 9]?  = some (.instr ⟨.W64, .UMULH (.low (.reg .X11) .W64) (.low (.reg .X5) .W64) (.low (.reg .X3) .W64)⟩))
    (hp1_10 : Asm.__ecp_nistz384_mul_mont[k + 10]? = some (.instr ⟨.W64, .ADCS (.low (.reg a2) .W64) (.low (.reg a2) .W64) (.low (.reg .X12) .W64)⟩))
    (hp1_11 : Asm.__ecp_nistz384_mul_mont[k + 11]? = some (.instr ⟨.W64, .UMULH (.low (.reg .X12) .W64) (.low (.reg .X6) .W64) (.low (.reg .X3) .W64)⟩))
    (hp1_12 : Asm.__ecp_nistz384_mul_mont[k + 12]? = some (.instr ⟨.W64, .ADCS (.low (.reg a3) .W64) (.low (.reg a3) .W64) (.low (.reg .X13) .W64)⟩))
    (hp1_13 : Asm.__ecp_nistz384_mul_mont[k + 13]? = some (.instr ⟨.W64, .UMULH (.low (.reg .X13) .W64) (.low (.reg .X7) .W64) (.low (.reg .X3) .W64)⟩))
    (hp1_14 : Asm.__ecp_nistz384_mul_mont[k + 14]? = some (.instr ⟨.W64, .ADCS (.low (.reg a4) .W64) (.low (.reg a4) .W64) (.low (.reg .X14) .W64)⟩))
    (hp1_15 : Asm.__ecp_nistz384_mul_mont[k + 15]? = some (.instr ⟨.W64, .UMULH (.low (.reg .X14) .W64) (.low (.reg .X8) .W64) (.low (.reg .X3) .W64)⟩))
    (hp1_16 : Asm.__ecp_nistz384_mul_mont[k + 16]? = some (.instr ⟨.W64, .ADCS (.low (.reg a5) .W64) (.low (.reg a5) .W64) (.low (.reg .X15) .W64)⟩))
    (hp1_17 : Asm.__ecp_nistz384_mul_mont[k + 17]? = some (.instr ⟨.W64, .UMULH (.low (.reg .X15) .W64) (.low (.reg .X9) .W64) (.low (.reg .X3) .W64)⟩))
    (hp1_18 : Asm.__ecp_nistz384_mul_mont[k + 18]? = some (.instr ⟨.W64, .ADC (.low (.reg a6) .W64) (.low .XZR .W64) (.low .XZR .W64)⟩))
    (hldr   : Asm.__ecp_nistz384_mul_mont[k + 19]? = some (.instr ⟨.W64, .LDR (.low (.reg .X3) .W64) (.addr ⟨.low (.reg .X2) .W64, .imm ⟨.int64 bOff, none⟩⟩)⟩))
    (hp2_0  : Asm.__ecp_nistz384_mul_mont[k + 20]? = some (.instr ⟨.W64, .ADDS_s (.low (.reg a1) .W64) (.low (.reg a1) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    (hp2_1  : Asm.__ecp_nistz384_mul_mont[k + 21]? = some (.instr ⟨.W64, .ADCS (.low (.reg a2) .W64) (.low (.reg a2) .W64) (.low (.reg .X11) .W64)⟩))
    (hp2_2  : Asm.__ecp_nistz384_mul_mont[k + 22]? = some (.instr ⟨.W64, .ADCS (.low (.reg a3) .W64) (.low (.reg a3) .W64) (.low (.reg .X12) .W64)⟩))
    (hp2_3  : Asm.__ecp_nistz384_mul_mont[k + 23]? = some (.instr ⟨.W64, .ADCS (.low (.reg a4) .W64) (.low (.reg a4) .W64) (.low (.reg .X13) .W64)⟩))
    (hp2_4  : Asm.__ecp_nistz384_mul_mont[k + 24]? = some (.instr ⟨.W64, .ADCS (.low (.reg a5) .W64) (.low (.reg a5) .W64) (.low (.reg .X14) .W64)⟩))
    (hp2_5  : Asm.__ecp_nistz384_mul_mont[k + 25]? = some (.instr ⟨.W64, .ADC (.low (.reg a6) .W64) (.low (.reg a6) .W64) (.low (.reg .X15) .W64)⟩))
    (hr_0   : Asm.__ecp_nistz384_mul_mont[k + 26]? = some (.instr ⟨.W64, .UBFM (.low (.reg .X10) .W64) (.low (.reg a0) .W64) 32 31⟩))
    (hr_1   : Asm.__ecp_nistz384_mul_mont[k + 27]? = some (.instr ⟨.W64, .ADDS_s (.low (.reg a0) .W64) (.low (.reg a0) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    (hr_2   : Asm.__ecp_nistz384_mul_mont[k + 28]? = some (.instr ⟨.W64, .UBFM (.low (.reg .X11) .W64) (.low (.reg a0) .W64) 32 63⟩))
    (hr_3   : Asm.__ecp_nistz384_mul_mont[k + 29]? = some (.instr ⟨.W64, .CSINC (.low (.reg .X12) .W64) (.low (.reg .X11) .W64) (.low (.reg .X11) .W64) .CC⟩))
    (hr_4   : Asm.__ecp_nistz384_mul_mont[k + 30]? = some (.instr ⟨.W64, .SUBS_s (.low (.reg .X10) .W64) (.low (.reg .X10) .W64) ⟨.low (.reg .X12) .W64, 0, .LSL⟩⟩))
    (hr_5   : Asm.__ecp_nistz384_mul_mont[k + 31]? = some (.instr ⟨.W64, .SBC (.low (.reg .X11) .W64) (.low (.reg .X11) .W64) (.low .XZR .W64)⟩))
    (hr_6   : Asm.__ecp_nistz384_mul_mont[k + 32]? = some (.instr ⟨.W64, .ADDS_s (.low (.reg .X11) .W64) (.low (.reg .X11) .W64) ⟨.low (.reg a0) .W64, 0, .LSL⟩⟩))
    (hr_7   : Asm.__ecp_nistz384_mul_mont[k + 33]? = some (.instr ⟨.W64, .ADC (.low (.reg .X12) .W64) (.low (.reg .X1) .W64) (.low .XZR .W64)⟩))
    (hr_8   : Asm.__ecp_nistz384_mul_mont[k + 34]? = some (.instr ⟨.W64, .SUBS_s (.low (.reg a1) .W64) (.low (.reg a1) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    (hr_9   : Asm.__ecp_nistz384_mul_mont[k + 35]? = some (.instr ⟨.W64, .SBCS (.low (.reg a2) .W64) (.low (.reg a2) .W64) (.low (.reg .X11) .W64)⟩))
    (hr_10  : Asm.__ecp_nistz384_mul_mont[k + 36]? = some (.instr ⟨.W64, .SBCS (.low (.reg a3) .W64) (.low (.reg a3) .W64) (.low (.reg .X12) .W64)⟩))
    (hr_11  : Asm.__ecp_nistz384_mul_mont[k + 37]? = some (.instr ⟨.W64, .CSINC (.low (.reg .X1) .W64) (.low .XZR .W64) (.low .XZR .W64) .CS⟩))
    (hstr   : Asm.__ecp_nistz384_mul_mont[k + 38]? = some (.instr ⟨.W64, .STR (.low (.reg a0) .W64) ⟨.low .SP .W64, .imm ⟨.int64 spOff, none⟩⟩⟩))
    (hdisj :
      [a0, a1, a2, a3, a4, a5, a6, .X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9,
       .X10, .X11, .X12, .X13, .X14, .X15, .X24, .X25, .X26, .X27, .X28, .X29, .X30].Nodup := by simp)
    {s : MachineData} {a acc : Limbs6} {bj bnext sc : BitVec 64} {rb : Bool}
    {P R_b R_rest : DataMem → Prop} {post : @Post MachineState}
    (ha : ArgLimbs s.regs = a)
    (hacc0 : (s.regs.getXReg a0).toBitVec = acc.l0) (hacc1 : (s.regs.getXReg a1).toBitVec = acc.l1)
    (hacc2 : (s.regs.getXReg a2).toBitVec = acc.l2) (hacc3 : (s.regs.getXReg a3).toBitVec = acc.l3)
    (hacc4 : (s.regs.getXReg a4).toBitVec = acc.l4) (hacc5 : (s.regs.getXReg a5).toBitVec = acc.l5)
    (hbj : s.regs.X3.toBitVec = bj)
    (hrb : s.regs.X1.toBitVec = if rb then 1#64 else 0#64)
    (hsp : EntryAligned s)
    (hmem : s.dmem =⋆ Word64At (s.regs.SP.toBitVec + spOff.toBitVec) sc ⋆ R_rest ⋆ P)
    (hPb : ∀ m, P m → m =⋆ Word64At (s.regs.X2.toBitVec + bOff.toBitVec) bnext ⋆ R_b)
    (hk : ∀ (n0 n1 n2 n3 n4 n5 mj : BitVec 64) (rb' : Bool)
        (g : Reg64s) (st : StatusFlags) (m' : DataMem),
      let acc' : Limbs6 := ⟨n0, n1, n2, n3, n4, n5⟩
      ((acc.toNat : ℤ) - (if rb then (2 ^ 192 : ℤ) else 0)) + (a.toNat : ℤ) * (bj.toNat : ℤ) +
          (mj.toNat : ℤ) * (p : ℤ) =
        2 ^ 64 * ((acc'.toNat : ℤ) - (if rb' then (2 ^ 192 : ℤ) else 0)) +
        (mj.toNat : ℤ) * (2 ^ 384 : ℤ) →
      (g.getXReg a1).toBitVec = n0 → (g.getXReg a2).toBitVec = n1 → (g.getXReg a3).toBitVec = n2 →
      (g.getXReg a4).toBitVec = n3 → (g.getXReg a5).toBitVec = n4 → (g.getXReg a6).toBitVec = n5 →
      g.X1.toBitVec = (if rb' then 1#64 else 0#64) →
      g.X3.toBitVec = bnext →
      ArgLimbs g = a →
      g.X0 = s.regs.X0 → g.X2 = s.regs.X2 → g.SP = s.regs.SP →
      g.X24 = s.regs.X24 → g.X25 = s.regs.X25 → g.X26 = s.regs.X26 →
      g.X27 = s.regs.X27 → g.X28 = s.regs.X28 → g.X29 = s.regs.X29 → g.X30 = s.regs.X30 →
      (m' =⋆ Word64At (s.regs.SP.toBitVec + spOff.toBitVec) mj ⋆ R_rest ⋆ P) →
      Eventually (step1 Asm.__ecp_nistz384_mul_mont.toExecutable L) post
        ⟨{ s with regs := g, status := st, dmem := m' },
         Asm.__ecp_nistz384_mul_mont.toExecutable.addrOf (k + 39)⟩) :
    Eventually (step1 Asm.__ecp_nistz384_mul_mont.toExecutable L) post
      ⟨s, Asm.__ecp_nistz384_mul_mont.toExecutable.addrOf k⟩ := by
  have hmb : s.dmem =⋆ Word64At (s.regs.X2.toBitVec + bOff.toBitVec) bnext ⋆
      (Word64At (s.regs.SP.toBitVec + spOff.toBitVec) sc ⋆ R_rest ⋆ R_b) := by
    have h1 := sep_lift (fun _ h => hPb _ h) (by ecancel using hmem)
    ecancel using h1
  have ha0 : s.regs.X4.toBitVec = a.l0 := by rw [← ha]; rfl
  have ha1 : s.regs.X5.toBitVec = a.l1 := by rw [← ha]; rfl
  have ha2 : s.regs.X6.toBitVec = a.l2 := by rw [← ha]; rfl
  have ha3 : s.regs.X7.toBitVec = a.l3 := by rw [← ha]; rfl
  have ha4 : s.regs.X8.toBitVec = a.l4 := by rw [← ha]; rfl
  have ha5 : s.regs.X9.toBitVec = a.l5 := by rw [← ha]; rfl
  have hdisj_split := List.nodup_append (l₁ := [a0, a1, a2, a3, a4, a5, a6])
    (l₂ := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15,
            .X24, .X25, .X26, .X27, .X28, .X29, .X30]) |>.mp hdisj
  have hnodup_a : [a0, a1, a2, a3, a4, a5, a6].Nodup := hdisj_split.1
  have hdisj_a : ∀ x ∈ ([a0, a1, a2, a3, a4, a5, a6] : List XReg),
      ∀ y ∈ ([.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15,
              .X24, .X25, .X26, .X27, .X28, .X29, .X30] : List XReg), x ≠ y := hdisj_split.2.2
  refine step_mulacc6_part1 (k := k) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) (a6 := a6)
    hp1_0 hp1_1 hp1_2 hp1_3 hp1_4 hp1_5 hp1_6 hp1_7 hp1_8 hp1_9 hp1_10 hp1_11 hp1_12 hp1_13 hp1_14 hp1_15 hp1_16 hp1_17 hp1_18
    (by exact List.Nodup.sublist (by repeat first | apply List.Sublist.cons₂ | apply List.Sublist.cons | exact .slnil) hdisj)
    fun u0 u1 u2 u3 u4 u5 c1 g1 _ hu1 hg1_0 hg1_1 hg1_2 hg1_3 hg1_4 hg1_5 hg1_6 hg1_alt hg1_sp hg1_o => ?_
  have hx2_1 : g1.X2 = s.regs.X2 := hg1_o .X2 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨(hdisj_a a0 (by simp) .X2 (by simp)).symm, (hdisj_a a1 (by simp) .X2 (by simp)).symm,
      (hdisj_a a2 (by simp) .X2 (by simp)).symm, (hdisj_a a3 (by simp) .X2 (by simp)).symm,
      (hdisj_a a4 (by simp) .X2 (by simp)).symm, (hdisj_a a5 (by simp) .X2 (by simp)).symm,
      (hdisj_a a6 (by simp) .X2 (by simp)).symm, by decide, by decide, by decide, by decide, by decide, by decide⟩)
  refine step_ldr_reg (k := k + 19) hldr (val := bnext)
    (by dsimp only [Reg64s.getXReg]; rw [hx2_1]; exact hmb) ?_
  refine step_mulacc6_part2 (k := k + 20) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) (a6 := a6)
    hp2_0 (by simpa [Nat.add_assoc] using hp2_1) (by simpa [Nat.add_assoc] using hp2_2)
    (by simpa [Nat.add_assoc] using hp2_3) (by simpa [Nat.add_assoc] using hp2_4)
    (by simpa [Nat.add_assoc] using hp2_5)
    (by exact List.Nodup.sublist (by repeat first | apply List.Sublist.cons₂ | apply List.Sublist.cons | exact .slnil) hdisj)
    fun w1 w2 w3 w4 w5 w6 c2 g2 _ hw2 hg2_1 hg2_2 hg2_3 hg2_4 hg2_5 hg2_6 hg2_sp hg2_o => ?_
  have hmulacc : (u0.toNat : ℤ) + 2 ^ 64 * ((Limbs6.mk w1 w2 w3 w4 w5 w6).toNat : ℤ) =
      (acc.toNat : ℤ) + (a.toNat : ℤ) * (bj.toNat : ℤ) := by
    apply mulacc6_combine (c1 := c1) (c2 := c2)
    · simpa only [hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, ha0, ha1, ha2, ha3, ha4, ha5, hbj] using hu1
    · have hne3 : ∀ r ∈ [a1, a2, a3, a4, a5, a6], r ≠ .X3 := fun r hr =>
        hdisj_a r (by simp only [List.mem_cons] at hr ⊢; exact Or.inr hr) .X3 (by simp)
      have halt2 : AltLimbs (g1.setXReg .X3 bnext) = AltLimbs g1 := by
        dsimp only [AltLimbs]; simp_xreg_fast
      rw [halt2, hg1_alt] at hw2
      rw [getXReg_setXReg_ne _ (hne3 a1 (by simp)).symm, hg1_1,
          getXReg_setXReg_ne _ (hne3 a2 (by simp)).symm, hg1_2,
          getXReg_setXReg_ne _ (hne3 a3 (by simp)).symm, hg1_3,
          getXReg_setXReg_ne _ (hne3 a4 (by simp)).symm, hg1_4,
          getXReg_setXReg_ne _ (hne3 a5 (by simp)).symm, hg1_5,
          getXReg_setXReg_ne _ (hne3 a6 (by simp)).symm, hg1_6,
          ha0, ha1, ha2, ha3, ha4, ha5, hbj] at hw2
      exact hw2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true] at hnodup_a
  have hg2_x1 : g2.X1.toBitVec = if rb then 1#64 else 0#64 := by
    have h1 := hg2_o .X1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨(hdisj_a a1 (by simp) .X1 (by simp)).symm, (hdisj_a a2 (by simp) .X1 (by simp)).symm,
        (hdisj_a a3 (by simp) .X1 (by simp)).symm, (hdisj_a a4 (by simp) .X1 (by simp)).symm,
        (hdisj_a a5 (by simp) .X1 (by simp)).symm, (hdisj_a a6 (by simp) .X1 (by simp)).symm⟩)
    have h2 := hg1_o .X1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨(hdisj_a a0 (by simp) .X1 (by simp)).symm, (hdisj_a a1 (by simp) .X1 (by simp)).symm,
        (hdisj_a a2 (by simp) .X1 (by simp)).symm, (hdisj_a a3 (by simp) .X1 (by simp)).symm,
        (hdisj_a a4 (by simp) .X1 (by simp)).symm, (hdisj_a a5 (by simp) .X1 (by simp)).symm,
        (hdisj_a a6 (by simp) .X1 (by simp)).symm, by decide, by decide, by decide, by decide, by decide, by decide⟩)
    dsimp only [Reg64s.getXReg] at h1 h2; rw [h1]; simp_xreg_fast; rw [h2]; exact hrb
  have hg2_a0 : (g2.getXReg a0).toBitVec = u0 := by
    have h1 := hg2_o a0 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hnodup_a.1)
    rw [h1, getXReg_setXReg_ne _ (hdisj_a a0 (by simp) .X3 (by simp)).symm, hg1_0]
  refine step_mont_word_red (k := k + 26)
    (rx := a0) (r1 := a1) (r2 := a2) (r3 := a3)
    (rt0 := .X10) (rt1 := .X11) (rt2 := .X12) (rb_src := .reg .X1)
    hr_0 (by simpa [Nat.add_assoc] using hr_1) (by simpa [Nat.add_assoc] using hr_2)
    (by simpa [Nat.add_assoc] using hr_3) (by simpa [Nat.add_assoc] using hr_4)
    (by simpa [Nat.add_assoc] using hr_5) (by simpa [Nat.add_assoc] using hr_6)
    (by simpa [Nat.add_assoc] using hr_7) (by simpa [Nat.add_assoc] using hr_8)
    (by simpa [Nat.add_assoc] using hr_9) (by simpa [Nat.add_assoc] using hr_10)
    (by simpa [Nat.add_assoc] using hr_11)
    (by refine ⟨by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
          exact ⟨⟨hnodup_a.1.1, hnodup_a.1.2.1, hnodup_a.1.2.2.1,
                  hdisj_a a0 (by simp) .X10 (by simp), hdisj_a a0 (by simp) .X11 (by simp),
                  hdisj_a a0 (by simp) .X12 (by simp), hdisj_a a0 (by simp) .X1 (by simp)⟩,
                 ⟨hnodup_a.2.1.1, hnodup_a.2.1.2.1,
                  hdisj_a a1 (by simp) .X10 (by simp), hdisj_a a1 (by simp) .X11 (by simp),
                  hdisj_a a1 (by simp) .X12 (by simp), hdisj_a a1 (by simp) .X1 (by simp)⟩,
                 ⟨hnodup_a.2.2.1.1,
                  hdisj_a a2 (by simp) .X10 (by simp), hdisj_a a2 (by simp) .X11 (by simp),
                  hdisj_a a2 (by simp) .X12 (by simp), hdisj_a a2 (by simp) .X1 (by simp)⟩,
                 ⟨hdisj_a a3 (by simp) .X10 (by simp), hdisj_a a3 (by simp) .X11 (by simp),
                  hdisj_a a3 (by simp) .X12 (by simp), hdisj_a a3 (by simp) .X1 (by simp)⟩,
                 by decide⟩, ?_⟩
        rintro r ⟨⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(hdisj_a a0 (by simp) .X1 (by simp)).symm, (hdisj_a a1 (by simp) .X1 (by simp)).symm,
          (hdisj_a a2 (by simp) .X1 (by simp)).symm, (hdisj_a a3 (by simp) .X1 (by simp)).symm,
          by decide, by decide, by decide⟩)
    (rb := rb) (by exact hg2_x1)
    fun n0 n1 n2 rb' g3 st3 hred hm_j hn0 hn1 hn2 hx1_3 hsp_3 _ hg3_o => ?_
  rw [hg2_a0] at hm_j
  rw [hg2_a0, hg2_1, hg2_2, hg2_3] at hred
  have hsp_eq : g3.SP = s.regs.SP := hsp_3.trans (hg2_sp.trans (by simp_xreg_fast; exact hg1_sp))
  have hsp_bv : g3.SP.toBitVec = s.regs.SP.toBitVec := congrArg UInt64.toBitVec hsp_eq
  refine step_str_sp (k := k + 38) hstr (by rw [hsp_bv]; exact hsp) (old := sc) (R := R_rest ⋆ P)
    (by dsimp only; rw [hsp_bv]; ecancel using hmem) fun m' hm' => ?_
  have hpres : ∀ r : XReg,
      r ∉ [a0, a1, a2, a3, a4, a5, a6, .X1, .X3, .X10, .X11, .X12, .X13, .X14, .X15] →
      g3.getXReg r = s.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨ha0r, ha1r, ha2r, ha3r, ha4r, ha5r, ha6r, hx1r, hx3r, hx10r, hx11r, hx12r, hx13r, hx14r, hx15r⟩
    rw [hg3_o r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨ha0r, ha1r, ha2r, ha3r, hx10r, hx11r, hx12r, hx1r⟩),
        hg2_o r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨ha1r, ha2r, ha3r, ha4r, ha5r, ha6r⟩)]
    dsimp only
    rw [getXReg_setXReg_ne _ (Ne.symm hx3r),
        hg1_o r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨ha0r, ha1r, ha2r, ha3r, ha4r, ha5r, ha6r, hx10r, hx11r, hx12r, hx13r, hx14r, hx15r⟩)]
  have hpres_c : ∀ r ∈ ([.X0, .X2, .X4, .X5, .X6, .X7, .X8, .X9, .X24, .X25, .X26, .X27, .X28, .X29, .X30] : List XReg),
      g3.getXReg r = s.regs.getXReg r := by
    intro r hr
    have hr_in : r ∈ ([.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15,
        .X24, .X25, .X26, .X27, .X28, .X29, .X30] : List XReg) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine hpres r ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨(hdisj_a a0 (by simp) r hr_in).symm, (hdisj_a a1 (by simp) r hr_in).symm,
      (hdisj_a a2 (by simp) r hr_in).symm, (hdisj_a a3 (by simp) r hr_in).symm,
      (hdisj_a a4 (by simp) r hr_in).symm, (hdisj_a a5 (by simp) r hr_in).symm,
      (hdisj_a a6 (by simp) r hr_in).symm, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hn3 : (g3.getXReg a4).toBitVec = w4 := by
    rw [hg3_o a4 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hnodup_a.1.2.2.2.1, Ne.symm hnodup_a.2.1.2.2.1, Ne.symm hnodup_a.2.2.1.2.1, Ne.symm hnodup_a.2.2.2.1.1,
        hdisj_a a4 (by simp) .X10 (by simp), hdisj_a a4 (by simp) .X11 (by simp),
        hdisj_a a4 (by simp) .X12 (by simp), hdisj_a a4 (by simp) .X1 (by simp)⟩), hg2_4]
  have hn4 : (g3.getXReg a5).toBitVec = w5 := by
    rw [hg3_o a5 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hnodup_a.1.2.2.2.2.1, Ne.symm hnodup_a.2.1.2.2.2.1, Ne.symm hnodup_a.2.2.1.2.2.1, Ne.symm hnodup_a.2.2.2.1.2.1,
        hdisj_a a5 (by simp) .X10 (by simp), hdisj_a a5 (by simp) .X11 (by simp),
        hdisj_a a5 (by simp) .X12 (by simp), hdisj_a a5 (by simp) .X1 (by simp)⟩), hg2_5]
  have hn5 : (g3.getXReg a6).toBitVec = w6 := by
    rw [hg3_o a6 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hnodup_a.1.2.2.2.2.2, Ne.symm hnodup_a.2.1.2.2.2.2, Ne.symm hnodup_a.2.2.1.2.2.2, Ne.symm hnodup_a.2.2.2.1.2.2,
        hdisj_a a6 (by simp) .X10 (by simp), hdisj_a a6 (by simp) .X11 (by simp),
        hdisj_a a6 (by simp) .X12 (by simp), hdisj_a a6 (by simp) .X1 (by simp)⟩), hg2_6]
  have hinv : ((acc.toNat : ℤ) - (if rb then (2 ^ 192 : ℤ) else 0)) + (a.toNat : ℤ) * (bj.toNat : ℤ) +
        ((u0 + (u0 <<< 32)).toNat : ℤ) * (p : ℤ) =
      2 ^ 64 * (((Limbs6.mk n0 n1 n2 w4 w5 w6).toNat : ℤ) - (if rb' then (2 ^ 192 : ℤ) else 0)) +
      ((u0 + (u0 <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ) := by
    dsimp only [Limbs6.toNat] at hmulacc ⊢
    push_cast at hmulacc hred ⊢
    linear_combination hred - hmulacc
  refine hk n0 n1 n2 w4 w5 w6 (u0 + (u0 <<< 32)) rb' g3 st3 m' hinv
    hn0 hn1 hn2 hn3 hn4 hn5 hx1_3
    (by change (g3.getXReg .X3).toBitVec = bnext
        rw [hg3_o .X3 (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨(hdisj_a a0 (by simp) .X3 (by simp)).symm, (hdisj_a a1 (by simp) .X3 (by simp)).symm,
                (hdisj_a a2 (by simp) .X3 (by simp)).symm, (hdisj_a a3 (by simp) .X3 (by simp)).symm,
                by decide, by decide, by decide, by decide⟩),
            hg2_o .X3 (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨(hdisj_a a1 (by simp) .X3 (by simp)).symm, (hdisj_a a2 (by simp) .X3 (by simp)).symm,
                (hdisj_a a3 (by simp) .X3 (by simp)).symm, (hdisj_a a4 (by simp) .X3 (by simp)).symm,
                (hdisj_a a5 (by simp) .X3 (by simp)).symm, (hdisj_a a6 (by simp) .X3 (by simp)).symm⟩)]; simp_xreg_fast)
    (by dsimp only [ArgLimbs]
        have h4 := hpres_c .X4 (by simp); have h5 := hpres_c .X5 (by simp)
        have h6 := hpres_c .X6 (by simp); have h7 := hpres_c .X7 (by simp)
        have h8 := hpres_c .X8 (by simp); have h9 := hpres_c .X9 (by simp)
        dsimp only [Reg64s.getXReg] at h4 h5 h6 h7 h8 h9; rw [h4, h5, h6, h7, h8, h9]; exact ha)
    (hpres_c .X0 (by simp))
    (hpres_c .X2 (by simp))
    hsp_eq
    (hpres_c .X24 (by simp))
    (hpres_c .X25 (by simp))
    (hpres_c .X26 (by simp))
    (hpres_c .X27 (by simp))
    (hpres_c .X28 (by simp))
    (hpres_c .X29 (by simp))
    (hpres_c .X30 (by simp))
    (by rw [hsp_bv, hm_j] at hm'; ecancel using hm')

/-! ### Full specification of `__ecp_nistz384_mul_mont` (260 directives) -/

private theorem mont6_combine
    (A b0 b1 b2 b3 b4 b5 m0 m1 m2 m3 m4 m5 acc0 acc1 acc2 acc3 acc4 n0 n1 n2 w4 w5 w6 q3 q4 q5 P : ℤ)
    (rb0 rb1 rb2 rb3 rb4 rb5 bf : Bool)
    (h0 : A * b0 + m0 * P = 2 ^ 64 * (acc0 - if rb0 then 2 ^ 192 else 0) + m0 * 2 ^ 384)
    (h1 : (acc0 - if rb0 then 2 ^ 192 else 0) + A * b1 + m1 * P = 2 ^ 64 * (acc1 - if rb1 then 2 ^ 192 else 0) + m1 * 2 ^ 384)
    (h2 : (acc1 - if rb1 then 2 ^ 192 else 0) + A * b2 + m2 * P = 2 ^ 64 * (acc2 - if rb2 then 2 ^ 192 else 0) + m2 * 2 ^ 384)
    (h3 : (acc2 - if rb2 then 2 ^ 192 else 0) + A * b3 + m3 * P = 2 ^ 64 * (acc3 - if rb3 then 2 ^ 192 else 0) + m3 * 2 ^ 384)
    (h4 : (acc3 - if rb3 then 2 ^ 192 else 0) + A * b4 + m4 * P = 2 ^ 64 * (acc4 - if rb4 then 2 ^ 192 else 0) + m4 * 2 ^ 384)
    (h5 : (acc4 - if rb4 then 2 ^ 192 else 0) + A * b5 + m5 * P =
      2 ^ 64 * (n0 + 2 ^ 64 * n1 + 2 ^ 128 * n2 + 2 ^ 192 * w4 + 2 ^ 256 * w5 + 2 ^ 320 * w6 - if rb5 then 2 ^ 192 else 0) + m5 * 2 ^ 384)
    (hp : q3 + 2 ^ 64 * q4 + 2 ^ 128 * q5 - (if bf then 2 ^ 192 else 0) =
      w4 + 2 ^ 64 * w5 + 2 ^ 128 * w6 - (if rb5 then 1 else 0)) :
    A * (b0 + 2 ^ 64 * b1 + 2 ^ 128 * b2 + 2 ^ 192 * b3 + 2 ^ 256 * b4 + 2 ^ 320 * b5) +
      (m0 + 2 ^ 64 * m1 + 2 ^ 128 * m2 + 2 ^ 192 * m3 + 2 ^ 256 * m4 + 2 ^ 320 * m5) * P =
    2 ^ 384 * ((m0 + 2 ^ 64 * m1 + 2 ^ 128 * m2 + 2 ^ 192 * m3 + 2 ^ 256 * m4 + 2 ^ 320 * m5) +
      (n0 + 2 ^ 64 * n1 + 2 ^ 128 * n2 + 2 ^ 192 * q3 + 2 ^ 256 * q4 + 2 ^ 320 * q5) -
      (if bf then 2 ^ 384 else 0)) := by
  have hrb5 : (if rb5 then (2 ^ 192 : ℤ) else 0) = 2 ^ 192 * (if rb5 then (1 : ℤ) else 0) := by cases rb5 <;> norm_num
  have hbf : (if bf then (2 ^ 384 : ℤ) else 0) = 2 ^ 192 * (if bf then (2 ^ 192 : ℤ) else 0) := by cases bf <;> norm_num
  have hB2 : ((2 : ℤ) ^ 64) ^ 2 = 2 ^ 128 := by norm_num
  have hB3 : ((2 : ℤ) ^ 64) ^ 3 = 2 ^ 192 := by norm_num
  have hB4 : ((2 : ℤ) ^ 64) ^ 4 = 2 ^ 256 := by norm_num
  have hB5 : ((2 : ℤ) ^ 64) ^ 5 = 2 ^ 320 := by norm_num
  have hB6 : ((2 : ℤ) ^ 64) ^ 6 = 2 ^ 384 := by norm_num
  rw [hrb5] at h5
  rw [hbf]
  have hstep : ∀ B : ℤ,
      A * b0 + m0 * P = B * (acc0 - if rb0 then B ^ 3 else 0) + m0 * B ^ 6 →
      (acc0 - if rb0 then B ^ 3 else 0) + A * b1 + m1 * P = B * (acc1 - if rb1 then B ^ 3 else 0) + m1 * B ^ 6 →
      (acc1 - if rb1 then B ^ 3 else 0) + A * b2 + m2 * P = B * (acc2 - if rb2 then B ^ 3 else 0) + m2 * B ^ 6 →
      (acc2 - if rb2 then B ^ 3 else 0) + A * b3 + m3 * P = B * (acc3 - if rb3 then B ^ 3 else 0) + m3 * B ^ 6 →
      (acc3 - if rb3 then B ^ 3 else 0) + A * b4 + m4 * P = B * (acc4 - if rb4 then B ^ 3 else 0) + m4 * B ^ 6 →
      (acc4 - if rb4 then B ^ 3 else 0) + A * b5 + m5 * P =
        B * (n0 + B * n1 + B ^ 2 * n2 + B ^ 3 * w4 + B ^ 4 * w5 + B ^ 5 * w6 - B ^ 3 * (if rb5 then 1 else 0)) + m5 * B ^ 6 →
      q3 + B * q4 + B ^ 2 * q5 - (if bf then B ^ 3 else 0) = w4 + B * w5 + B ^ 2 * w6 - (if rb5 then 1 else 0) →
      A * (b0 + B * b1 + B ^ 2 * b2 + B ^ 3 * b3 + B ^ 4 * b4 + B ^ 5 * b5) +
        (m0 + B * m1 + B ^ 2 * m2 + B ^ 3 * m3 + B ^ 4 * m4 + B ^ 5 * m5) * P =
      B ^ 6 * ((m0 + B * m1 + B ^ 2 * m2 + B ^ 3 * m3 + B ^ 4 * m4 + B ^ 5 * m5) +
        (n0 + B * n1 + B ^ 2 * n2 + B ^ 3 * q3 + B ^ 4 * q4 + B ^ 5 * q5) -
        B ^ 3 * (if bf then B ^ 3 else 0)) := by
    intro B k0 k1 k2 k3 k4 k5 kp
    linear_combination k0 + B * k1 + B ^ 2 * k2 + B ^ 3 * k3 + B ^ 4 * k4 + B ^ 5 * k5 - B ^ 9 * kp
  have hres := hstep (2 ^ 64)
      (by simpa only [hB3, hB6] using h0)
      (by simpa only [hB3, hB6] using h1)
      (by simpa only [hB3, hB6] using h2)
      (by simpa only [hB3, hB6] using h3)
      (by simpa only [hB3, hB6] using h4)
      (by simpa only [hB2, hB3, hB4, hB5, hB6] using h5)
      (by simpa only [hB2, hB3] using hp)
  simp only [hB2, hB3, hB4, hB5, hB6] at hres
  exact hres

theorem __ecp_nistz384_mul_mont_spec_general (L : Labels)
    [WellFormedLayout Asm.__ecp_nistz384_mul_mont]
    (a b old : Limbs6) (ra : Int64) (P R_b R_out : DataMem → Prop) :
    CallSpec Asm.__ecp_nistz384_mul_mont ra
      (fun s => a.Canonical ∧ b.Canonical ∧
        EntryAligned s ∧
        ArgLimbs s.regs = a ∧ s.regs.X3.toBitVec = b.l0 ∧
        s.regs.X30.toBitVec = ra.toBitVec ∧
        (s.dmem =⋆ Owned 48 s.regs.SP.toBitVec ⋆ P) ∧
        (∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b) ∧
        (∀ m, P m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out))
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFpMont = a.toFpMont * b.toFpMont ∧
        RegLimbs s'.regs = res ∧
        InternalCC.SavedMul s s' ∧
        s'.dmem =⋆ Owned 48 s.regs.SP.toBitVec ⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out)
      "__ecp_nistz384_mul_mont" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro s ⟨ha, hb, hsp, harg, hb0, hlr, hmem, hPb, hPout⟩
  rcases owned48_to_limbs6 hmem with ⟨sc, hsc⟩
  dsimp only [Limbs6At] at hsc
  have hPb1 : ∀ m, P m → m =⋆ Word64At (s.regs.X2.toBitVec + (16 : Int64).toBitVec) b.l2 ⋆
      (Word64At s.regs.X2.toBitVec b.l0 ⋆ Word64At (s.regs.X2.toBitVec + 8#64) b.l1 ⋆
       Word64At (s.regs.X2.toBitVec + 24#64) b.l3 ⋆ Word64At (s.regs.X2.toBitVec + 32#64) b.l4 ⋆
       Word64At (s.regs.X2.toBitVec + 40#64) b.l5 ⋆ R_b) := fun m hm => by
    have h := hPb m hm; dsimp only [Limbs6At] at h; rw [show (16 : Int64).toBitVec = 16#64 from rfl]; ecancel using h
  have hPb2 : ∀ m, P m → m =⋆ Word64At (s.regs.X2.toBitVec + (24 : Int64).toBitVec) b.l3 ⋆
      (Word64At s.regs.X2.toBitVec b.l0 ⋆ Word64At (s.regs.X2.toBitVec + 8#64) b.l1 ⋆
       Word64At (s.regs.X2.toBitVec + 16#64) b.l2 ⋆ Word64At (s.regs.X2.toBitVec + 32#64) b.l4 ⋆
       Word64At (s.regs.X2.toBitVec + 40#64) b.l5 ⋆ R_b) := fun m hm => by
    have h := hPb m hm; dsimp only [Limbs6At] at h; rw [show (24 : Int64).toBitVec = 24#64 from rfl]; ecancel using h
  have hPb3 : ∀ m, P m → m =⋆ Word64At (s.regs.X2.toBitVec + (32 : Int64).toBitVec) b.l4 ⋆
      (Word64At s.regs.X2.toBitVec b.l0 ⋆ Word64At (s.regs.X2.toBitVec + 8#64) b.l1 ⋆
       Word64At (s.regs.X2.toBitVec + 16#64) b.l2 ⋆ Word64At (s.regs.X2.toBitVec + 24#64) b.l3 ⋆
       Word64At (s.regs.X2.toBitVec + 40#64) b.l5 ⋆ R_b) := fun m hm => by
    have h := hPb m hm; dsimp only [Limbs6At] at h; rw [show (32 : Int64).toBitVec = 32#64 from rfl]; ecancel using h
  have hPb4 : ∀ m, P m → m =⋆ Word64At (s.regs.X2.toBitVec + (40 : Int64).toBitVec) b.l5 ⋆
      (Word64At s.regs.X2.toBitVec b.l0 ⋆ Word64At (s.regs.X2.toBitVec + 8#64) b.l1 ⋆
       Word64At (s.regs.X2.toBitVec + 16#64) b.l2 ⋆ Word64At (s.regs.X2.toBitVec + 24#64) b.l3 ⋆
       Word64At (s.regs.X2.toBitVec + 32#64) b.l4 ⋆ R_b) := fun m hm => by
    have h := hPb m hm; dsimp only [Limbs6At] at h; rw [show (40 : Int64).toBitVec = 40#64 from rfl]; ecancel using h
  refine step_label (k := 0) rfl ?_
  -- Round 0 (offsets 1..32)
  refine step_mul_round0 harg hb0 hsp (sc0 := sc.l0) (P := P) (R_b := R_b)
    (R_rest := Word64At (s.regs.SP.toBitVec + 8#64) sc.l1 ⋆ Word64At (s.regs.SP.toBitVec + 16#64) sc.l2 ⋆
      Word64At (s.regs.SP.toBitVec + 24#64) sc.l3 ⋆ Word64At (s.regs.SP.toBitVec + 32#64) sc.l4 ⋆
      Word64At (s.regs.SP.toBitVec + 40#64) sc.l5)
    (by ecancel using hsc) hPb
    fun a0_0 a0_1 a0_2 a0_3 a0_4 a0_5 m0 rb0 g0 st0 m_0 hinv0
      h0_0 h0_1 h0_2 h0_3 h0_4 h0_5 hx1_0 hb1 harg0 hx0_0 hx2_0 hsp0
      h24_0 h25_0 h26_0 h27_0 h28_0 h29_0 h30_0 hm_0 => ?_
  -- Round 1 (offsets 33..71)
  refine step_mul_round_mid (k := 33) (a0 := .X17) (a1 := .X19) (a2 := .X20) (a3 := .X21)
    (a4 := .X22) (a5 := .X23) (a6 := .X16) (bOff := 16) (spOff := 8)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (acc := ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5⟩) (bj := b.l1) (bnext := b.l2) (sc := sc.l1) (rb := rb0)
    (P := P)
    (R_rest := Word64At s.regs.SP.toBitVec m0 ⋆ Word64At (s.regs.SP.toBitVec + 16#64) sc.l2 ⋆
      Word64At (s.regs.SP.toBitVec + 24#64) sc.l3 ⋆ Word64At (s.regs.SP.toBitVec + 32#64) sc.l4 ⋆
      Word64At (s.regs.SP.toBitVec + 40#64) sc.l5)
    harg0 h0_0 h0_1 h0_2 h0_3 h0_4 h0_5 hb1 hx1_0 (by dsimp only [EntryAligned]; rw [hsp0]; exact hsp)
    (by rw [hsp0, show (8 : Int64).toBitVec = 8#64 from rfl]; ecancel using hm_0)
    (by rw [hx2_0]; exact hPb1)
    fun a1_0 a1_1 a1_2 a1_3 a1_4 a1_5 m1 rb1 g1 st1 m_1 hinv1
      h1_0 h1_1 h1_2 h1_3 h1_4 h1_5 hx1_1 hb2 harg1 hx0_1 hx2_1 hsp1
      h24_1 h25_1 h26_1 h27_1 h28_1 h29_1 h30_1 hm_1 => ?_
  dsimp only at hx0_1 hx2_1 hsp1 h24_1 h25_1 h26_1 h27_1 h28_1 h29_1 h30_1 hm_1
  -- Round 2 (offsets 72..110)
  refine step_mul_round_mid (k := 72) (a0 := .X19) (a1 := .X20) (a2 := .X21) (a3 := .X22)
    (a4 := .X23) (a5 := .X16) (a6 := .X17) (bOff := 24) (spOff := 16)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (acc := ⟨a1_0, a1_1, a1_2, a1_3, a1_4, a1_5⟩) (bj := b.l2) (bnext := b.l3) (sc := sc.l2) (rb := rb1)
    (P := P)
    (R_rest := Word64At s.regs.SP.toBitVec m0 ⋆ Word64At (s.regs.SP.toBitVec + 8#64) m1 ⋆
      Word64At (s.regs.SP.toBitVec + 24#64) sc.l3 ⋆ Word64At (s.regs.SP.toBitVec + 32#64) sc.l4 ⋆
      Word64At (s.regs.SP.toBitVec + 40#64) sc.l5)
    harg1 h1_0 h1_1 h1_2 h1_3 h1_4 h1_5 hb2 hx1_1 (by dsimp only [EntryAligned]; rw [hsp1, hsp0]; exact hsp)
    (by rw [hsp1, hsp0, show (16 : Int64).toBitVec = 16#64 from rfl]; rw [hsp0, show (8 : Int64).toBitVec = 8#64 from rfl] at hm_1; ecancel using hm_1)
    (by rw [hx2_1, hx2_0]; exact hPb2)
    fun a2_0 a2_1 a2_2 a2_3 a2_4 a2_5 m2 rb2 g2 st2 m_2 hinv2
      h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 hx1_2 hb3 harg2 hx0_2 hx2_2 hsp2
      h24_2 h25_2 h26_2 h27_2 h28_2 h29_2 h30_2 hm_2 => ?_
  dsimp only at hx0_2 hx2_2 hsp2 h24_2 h25_2 h26_2 h27_2 h28_2 h29_2 h30_2 hm_2
  -- Round 3 (offsets 111..149)
  refine step_mul_round_mid (k := 111) (a0 := .X20) (a1 := .X21) (a2 := .X22) (a3 := .X23)
    (a4 := .X16) (a5 := .X17) (a6 := .X19) (bOff := 32) (spOff := 24)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (acc := ⟨a2_0, a2_1, a2_2, a2_3, a2_4, a2_5⟩) (bj := b.l3) (bnext := b.l4) (sc := sc.l3) (rb := rb2)
    (P := P)
    (R_rest := Word64At s.regs.SP.toBitVec m0 ⋆ Word64At (s.regs.SP.toBitVec + 8#64) m1 ⋆
      Word64At (s.regs.SP.toBitVec + 16#64) m2 ⋆ Word64At (s.regs.SP.toBitVec + 32#64) sc.l4 ⋆
      Word64At (s.regs.SP.toBitVec + 40#64) sc.l5)
    harg2 h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 hb3 hx1_2 (by dsimp only [EntryAligned]; rw [hsp2, hsp1, hsp0]; exact hsp)
    (by rw [hsp2, hsp1, hsp0, show (24 : Int64).toBitVec = 24#64 from rfl]
        rw [hsp1, hsp0, show (16 : Int64).toBitVec = 16#64 from rfl] at hm_2; ecancel using hm_2)
    (by rw [hx2_2, hx2_1, hx2_0]; exact hPb3)
    fun a3_0 a3_1 a3_2 a3_3 a3_4 a3_5 m3 rb3 g3 st3 m_3 hinv3
      h3_0 h3_1 h3_2 h3_3 h3_4 h3_5 hx1_3 hb4 harg3 hx0_3 hx2_3 hsp3
      h24_3 h25_3 h26_3 h27_3 h28_3 h29_3 h30_3 hm_3 => ?_
  dsimp only at hx0_3 hx2_3 hsp3 h24_3 h25_3 h26_3 h27_3 h28_3 h29_3 h30_3 hm_3
  -- Round 4 (offsets 150..188)
  refine step_mul_round_mid (k := 150) (a0 := .X21) (a1 := .X22) (a2 := .X23) (a3 := .X16)
    (a4 := .X17) (a5 := .X19) (a6 := .X20) (bOff := 40) (spOff := 32)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (acc := ⟨a3_0, a3_1, a3_2, a3_3, a3_4, a3_5⟩) (bj := b.l4) (bnext := b.l5) (sc := sc.l4) (rb := rb3)
    (P := P)
    (R_rest := Word64At s.regs.SP.toBitVec m0 ⋆ Word64At (s.regs.SP.toBitVec + 8#64) m1 ⋆
      Word64At (s.regs.SP.toBitVec + 16#64) m2 ⋆ Word64At (s.regs.SP.toBitVec + 24#64) m3 ⋆
      Word64At (s.regs.SP.toBitVec + 40#64) sc.l5)
    harg3 h3_0 h3_1 h3_2 h3_3 h3_4 h3_5 hb4 hx1_3 (by dsimp only [EntryAligned]; rw [hsp3, hsp2, hsp1, hsp0]; exact hsp)
    (by rw [hsp3, hsp2, hsp1, hsp0, show (32 : Int64).toBitVec = 32#64 from rfl]
        rw [hsp2, hsp1, hsp0, show (24 : Int64).toBitVec = 24#64 from rfl] at hm_3; ecancel using hm_3)
    (by rw [hx2_3, hx2_2, hx2_1, hx2_0]; exact hPb4)
    fun a4_0 a4_1 a4_2 a4_3 a4_4 a4_5 m4 rb4 g4 st4 m_4 hinv4
      h4_0 h4_1 h4_2 h4_3 h4_4 h4_5 hx1_4 hb5 harg4 hx0_4 hx2_4 hsp4
      h24_4 h25_4 h26_4 h27_4 h28_4 h29_4 h30_4 hm_4 => ?_
  dsimp only at hx0_4 hx2_4 hsp4 h24_4 h25_4 h26_4 h27_4 h28_4 h29_4 h30_4 hm_4
  -- Round 5 (offsets 189..226, no `ldr x3`)
  have hsp4_s : g4.SP = s.regs.SP := hsp4.trans (hsp3.trans (hsp2.trans (hsp1.trans hsp0)))
  have hx0_4s : g4.X0 = s.regs.X0 := hx0_4.trans (hx0_3.trans (hx0_2.trans (hx0_1.trans hx0_0)))
  have h24_4s : g4.X24 = s.regs.X24 := h24_4.trans (h24_3.trans (h24_2.trans (h24_1.trans h24_0)))
  have h25_4s : g4.X25 = s.regs.X25 := h25_4.trans (h25_3.trans (h25_2.trans (h25_1.trans h25_0)))
  have h26_4s : g4.X26 = s.regs.X26 := h26_4.trans (h26_3.trans (h26_2.trans (h26_1.trans h26_0)))
  have h27_4s : g4.X27 = s.regs.X27 := h27_4.trans (h27_3.trans (h27_2.trans (h27_1.trans h27_0)))
  have h28_4s : g4.X28 = s.regs.X28 := h28_4.trans (h28_3.trans (h28_2.trans (h28_1.trans h28_0)))
  have h29_4s : g4.X29 = s.regs.X29 := h29_4.trans (h29_3.trans (h29_2.trans (h29_1.trans h29_0)))
  have h30_4s : g4.X30 = s.regs.X30 := h30_4.trans (h30_3.trans (h30_2.trans (h30_1.trans h30_0)))
  have h4a0 : g4.X4.toBitVec = a.l0 := by rw [← harg4]; rfl
  have h4a1 : g4.X5.toBitVec = a.l1 := by rw [← harg4]; rfl
  have h4a2 : g4.X6.toBitVec = a.l2 := by rw [← harg4]; rfl
  have h4a3 : g4.X7.toBitVec = a.l3 := by rw [← harg4]; rfl
  have h4a4 : g4.X8.toBitVec = a.l4 := by rw [← harg4]; rfl
  have h4a5 : g4.X9.toBitVec = a.l5 := by rw [← harg4]; rfl
  refine step_mulacc6_part1 (k := 189) (a0 := .X22) (a1 := .X23) (a2 := .X16) (a3 := .X17)
    (a4 := .X19) (a5 := .X20) (a6 := .X21)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    fun u0 u1 u2 u3 u4 u5 c1 g5a _ hu5a hg5a_0 hg5a_1 hg5a_2 hg5a_3 hg5a_4 hg5a_5 hg5a_6 hg5a_alt hg5a_sp hg5a_o => ?_
  dsimp only at hu5a hg5a_alt hg5a_sp hg5a_o
  refine step_mulacc6_part2 (k := 208) (a1 := .X23) (a2 := .X16) (a3 := .X17) (a4 := .X19) (a5 := .X20) (a6 := .X21)
    rfl rfl rfl rfl rfl rfl (by simp)
    fun w1 w2 w3 w4 w5 w6 c2 g5b _ hw5b hg5b_1 hg5b_2 hg5b_3 hg5b_4 hg5b_5 hg5b_6 hg5b_sp hg5b_o => ?_
  dsimp only at hw5b hg5b_sp hg5b_o
  have hmulacc5 : (u0.toNat : ℤ) + 2 ^ 64 * ((Limbs6.mk w1 w2 w3 w4 w5 w6).toNat : ℤ) =
      ((Limbs6.mk a4_0 a4_1 a4_2 a4_3 a4_4 a4_5).toNat : ℤ) + (a.toNat : ℤ) * (b.l5.toNat : ℤ) := by
    apply mulacc6_combine (c1 := c1) (c2 := c2)
    · simpa only [h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4a0, h4a1, h4a2, h4a3, h4a4, h4a5, hb5] using hu5a
    · rw [hg5a_alt, hg5a_1, hg5a_2, hg5a_3, hg5a_4, hg5a_5, hg5a_6,
          h4a0, h4a1, h4a2, h4a3, h4a4, h4a5, hb5] at hw5b
      exact hw5b
  refine step_mont_word_red (k := 214)
    (rx := .X22) (r1 := .X23) (r2 := .X16) (r3 := .X17)
    (rt0 := .X10) (rt1 := .X11) (rt2 := .X12) (rb_src := .reg .X1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (rb := rb4) (by dsimp only [Reg64s.getRegOrZr64]
                    rw [hg5b_o .X1 (by simp), hg5a_o .X1 (by simp)]; exact hx1_4)
    fun n0 n1 n2 rb5 g5c st5c hred5 hm5 hn0 hn1 hn2 _ hsp_5c hcf_5c hg5c_o => ?_
  have hg5b_x22 : (g5b.getXReg .X22).toBitVec = u0 := by rw [hg5b_o .X22 (by simp)]; exact hg5a_0
  dsimp only at hred5 hm5 hsp_5c hg5c_o
  rw [hg5b_x22] at hm5
  rw [hg5b_x22, hg5b_1, hg5b_2, hg5b_3] at hred5
  have hsp_5c_s : g5c.SP = s.regs.SP := hsp_5c.trans (hg5b_sp.trans (hg5a_sp.trans hsp4_s))
  have hsp_5c_bv : g5c.SP.toBitVec = s.regs.SP.toBitVec := congrArg UInt64.toBitVec hsp_5c_s
  rw [hsp3, hsp2, hsp1, hsp0, show (32 : Int64).toBitVec = 32#64 from rfl] at hm_4
  refine step_str_sp (k := 226) rfl (by rw [hsp_5c_bv]; exact hsp) (old := sc.l5)
    (by rw [hsp_5c_bv, show (40 : Int64).toBitVec = 40#64 from rfl]; ecancel using hm_4)
    fun m_5 hm_5 => ?_
  -- Final borrow propagation (offsets 227..230)
  refine step_mont_borrow_prop3 (k := 227) (r3 := .X19) (r4 := .X20) (r5 := .X21) (ctop := .X22)
    rfl rfl rfl rfl (by simp) hcf_5c
    fun q3 q4 q5 bf g6 st6 hprop hq3 hq4 hq5 hctop6 hsp_6 hg6_o => ?_
  try dsimp only at hprop hsp_6 hg6_o
  have hg5c_19 : (g5c.getXReg .X19).toBitVec = w4 := by rw [hg5c_o .X19 (by simp)]; exact hg5b_4
  have hg5c_20 : (g5c.getXReg .X20).toBitVec = w5 := by rw [hg5c_o .X20 (by simp)]; exact hg5b_5
  have hg5c_21 : (g5c.getXReg .X21).toBitVec = w6 := by rw [hg5c_o .X21 (by simp)]; exact hg5b_6
  rw [hg5c_19, hg5c_20, hg5c_21] at hprop
  let mAll : Limbs6 := ⟨m0, m1, m2, m3, m4, u0 + (u0 <<< 32)⟩
  have hm_5_limbs : m_5 =⋆ Limbs6At s.regs.SP.toBitVec mAll ⋆ P := by
    rw [hsp_5c_bv, show (40 : Int64).toBitVec = 40#64 from rfl, hm5] at hm_5
    dsimp only [Limbs6At, mAll]; ecancel using hm_5
  have hsp_6_s : g6.SP = s.regs.SP := hsp_6.trans hsp_5c_s
  have hsp_6_bv : g6.SP.toBitVec = s.regs.SP.toBitVec := congrArg UInt64.toBitVec hsp_6_s
  -- Reload m0..m5 from `[sp..sp+48)` into `x10..x15` (offsets 231..233)
  refine step_ldp6_sp (k := 231) rfl rfl rfl (by rw [hsp_6_bv]; exact hsp) (x := mAll)
    (by rw [hsp_6_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact hm_5_limbs) ?_
  -- Combine all 6 rounds + borrow propagation into the single Montgomery equation!
  have hmont_all :
      ((a.toNat * b.toNat : ℕ) : ℤ) + (mAll.toNat : ℤ) * (p : ℤ) =
        2 ^ 384 * ((mAll.toNat : ℤ) + ((Limbs6.mk n0 n1 n2 q3 q4 q5).toNat : ℤ) -
          (if bf then (2 ^ 384 : ℤ) else 0)) := by
    have hinv5 : ((Limbs6.mk a4_0 a4_1 a4_2 a4_3 a4_4 a4_5).toNat : ℤ) -
          (if rb4 then (2 ^ 192 : ℤ) else 0) + (a.toNat : ℤ) * (b.l5.toNat : ℤ) +
          ((u0 + (u0 <<< 32)).toNat : ℤ) * (p : ℤ) =
        2 ^ 64 * (((Limbs6.mk n0 n1 n2 w4 w5 w6).toNat : ℤ) - (if rb5 then (2 ^ 192 : ℤ) else 0)) +
        ((u0 + (u0 <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ) := by
      dsimp only [Limbs6.toNat] at hmulacc5 ⊢
      push_cast at hmulacc5 hred5 ⊢
      linear_combination hred5 - hmulacc5
    have hinv5' : ((Limbs6.mk a4_0 a4_1 a4_2 a4_3 a4_4 a4_5).toNat : ℤ) -
          (if rb4 then (2 ^ 192 : ℤ) else 0) + (a.toNat : ℤ) * (b.l5.toNat : ℤ) +
          ((u0 + (u0 <<< 32)).toNat : ℤ) * (p : ℤ) =
        2 ^ 64 * ((n0.toNat : ℤ) + 2 ^ 64 * (n1.toNat : ℤ) + 2 ^ 128 * (n2.toNat : ℤ) +
          2 ^ 192 * (w4.toNat : ℤ) + 2 ^ 256 * (w5.toNat : ℤ) + 2 ^ 320 * (w6.toNat : ℤ) -
          (if rb5 then (2 ^ 192 : ℤ) else 0)) +
        ((u0 + (u0 <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ) := by
      simpa only [Limbs6.toNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hinv5
    have hcomb := mont6_combine (a.toNat : ℤ) b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat b.l4.toNat b.l5.toNat
      m0.toNat m1.toNat m2.toNat m3.toNat m4.toNat (u0 + (u0 <<< 32)).toNat
      (Limbs6.mk a0_0 a0_1 a0_2 a0_3 a0_4 a0_5).toNat
      (Limbs6.mk a1_0 a1_1 a1_2 a1_3 a1_4 a1_5).toNat
      (Limbs6.mk a2_0 a2_1 a2_2 a2_3 a2_4 a2_5).toNat
      (Limbs6.mk a3_0 a3_1 a3_2 a3_3 a3_4 a3_5).toNat
      (Limbs6.mk a4_0 a4_1 a4_2 a4_3 a4_4 a4_5).toNat
      n0.toNat n1.toNat n2.toNat w4.toNat w5.toNat w6.toNat q3.toNat q4.toNat q5.toNat (p : ℤ)
      rb0 rb1 rb2 rb3 rb4 rb5 bf hinv0 hinv1 hinv2 hinv3 hinv4 hinv5' hprop
    simpa only [Nat.cast_mul, Limbs6.toNat, mAll, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hcomb
  have hx0_6 : g6.X0 = s.regs.X0 := by
    change g6.getXReg .X0 = s.regs.X0
    rw [hg6_o .X0 (by simp), hg5c_o .X0 (by simp), hg5b_o .X0 (by simp), hg5a_o .X0 (by simp)]
    exact hx0_4s
  have h30_6 : g6.X30 = s.regs.X30 := by
    change g6.getXReg .X30 = s.regs.X30
    rw [hg6_o .X30 (by simp), hg5c_o .X30 (by simp), hg5b_o .X30 (by simp), hg5a_o .X30 (by simp)]
    exact h30_4s
  have hm_out : m_5 =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ (Limbs6At s.regs.SP.toBitVec mAll ⋆ R_out) := by
    have h1 := sep_lift (fun _ h => hPout _ h) hm_5_limbs
    ecancel using h1
  -- Final `acc + m`, conditional sub `p`, store `[x0]`, `ret` (offsets 234..259)
  refine step_mont_add_m_finish (k := 234)
    (s0 := .X23) (s1 := .X16) (s2 := .X17) (s3 := .X19) (s4 := .X20) (s5 := .X21)
    (ctop := .X22) (k1r := .X3)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (by simp)
    (T := a.toNat * b.toNat) (bf := bf) (old := old) (ra := ra)
    (R := Limbs6At s.regs.SP.toBitVec mAll ⋆ R_out)
    (mul_lt_p_mul_R ha hb)
    (by simp_xreg_fast; exact hctop6)
    (by dsimp only [AltLimbs]
        simp_xreg_fast
        rw [hg6_o .X23 (by simp), hn0, hg6_o .X16 (by simp), hn1, hg6_o .X17 (by simp), hn2,
            hq3, hq4, hq5]
        exact hmont_all)
    (by simp_xreg_fast; rw [h30_6]; exact hlr)
    (by simp_xreg_fast; rw [hx0_6]; exact hm_out) ?_
  intro res s' hcan hfp hreg hbase h49 hm_fin
  have hpres_all : ∀ r : XReg,
      r ∈ [.X0, .X4, .X5, .X6, .X7, .X8, .X9, .X24, .X25, .X26, .X27, .X28, .X29, .X30] →
      g6.getXReg r = s.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hx0_6
    · rw [hg6_o .X4 (by simp), hg5c_o .X4 (by simp), hg5b_o .X4 (by simp), hg5a_o .X4 (by simp)]
      dsimp only [Reg64s.getXReg]; exact UInt64.eq_of_toBitVec_eq (h4a0.trans (by rw [← harg]; rfl))
    · rw [hg6_o .X5 (by simp), hg5c_o .X5 (by simp), hg5b_o .X5 (by simp), hg5a_o .X5 (by simp)]
      dsimp only [Reg64s.getXReg]; exact UInt64.eq_of_toBitVec_eq (h4a1.trans (by rw [← harg]; rfl))
    · rw [hg6_o .X6 (by simp), hg5c_o .X6 (by simp), hg5b_o .X6 (by simp), hg5a_o .X6 (by simp)]
      dsimp only [Reg64s.getXReg]; exact UInt64.eq_of_toBitVec_eq (h4a2.trans (by rw [← harg]; rfl))
    · rw [hg6_o .X7 (by simp), hg5c_o .X7 (by simp), hg5b_o .X7 (by simp), hg5a_o .X7 (by simp)]
      dsimp only [Reg64s.getXReg]; exact UInt64.eq_of_toBitVec_eq (h4a3.trans (by rw [← harg]; rfl))
    · rw [hg6_o .X8 (by simp), hg5c_o .X8 (by simp), hg5b_o .X8 (by simp), hg5a_o .X8 (by simp)]
      dsimp only [Reg64s.getXReg]; exact UInt64.eq_of_toBitVec_eq (h4a4.trans (by rw [← harg]; rfl))
    · rw [hg6_o .X9 (by simp), hg5c_o .X9 (by simp), hg5b_o .X9 (by simp), hg5a_o .X9 (by simp)]
      dsimp only [Reg64s.getXReg]; exact UInt64.eq_of_toBitVec_eq (h4a5.trans (by rw [← harg]; rfl))
    · rw [hg6_o .X24 (by simp), hg5c_o .X24 (by simp), hg5b_o .X24 (by simp), hg5a_o .X24 (by simp)]; exact h24_4s
    · rw [hg6_o .X25 (by simp), hg5c_o .X25 (by simp), hg5b_o .X25 (by simp), hg5a_o .X25 (by simp)]; exact h25_4s
    · rw [hg6_o .X26 (by simp), hg5c_o .X26 (by simp), hg5b_o .X26 (by simp), hg5a_o .X26 (by simp)]; exact h26_4s
    · rw [hg6_o .X27 (by simp), hg5c_o .X27 (by simp), hg5b_o .X27 (by simp), hg5a_o .X27 (by simp)]; exact h27_4s
    · rw [hg6_o .X28 (by simp), hg5c_o .X28 (by simp), hg5b_o .X28 (by simp), hg5a_o .X28 (by simp)]; exact h28_4s
    · rw [hg6_o .X29 (by simp), hg5c_o .X29 (by simp), hg5b_o .X29 (by simp), hg5a_o .X29 (by simp)]; exact h29_4s
    · exact h30_6
  refine ⟨rfl, res, hcan, mul_canonical_toFpMont hfp, hreg, ?_, ?_⟩
  · rcases hbase with ⟨hx0', hsp', h24', h25', h26', h27', h28', h29', h30', hv'⟩
    try dsimp only at hx0' hsp' h24' h25' h26' h27' h28' h29' h30' hv'
    simp_xreg_fast at hx0' hsp' h24' h25' h26' h27' h28' h29' h30'
    refine ⟨⟨hx0'.trans hx0_6, hsp'.trans hsp_6_s,
      h24'.trans (hpres_all .X24 (by simp)), h25'.trans (hpres_all .X25 (by simp)),
      h26'.trans (hpres_all .X26 (by simp)), h27'.trans (hpres_all .X27 (by simp)),
      h28'.trans (hpres_all .X28 (by simp)), h29'.trans (hpres_all .X29 (by simp)),
      h30'.trans h30_6, hv'⟩,
      by have := h49 .X4 (by simp) (by simp); simp_xreg_fast at this; dsimp only [Reg64s.getXReg] at this; exact this.trans (hpres_all .X4 (by simp)),
      by have := h49 .X5 (by simp) (by simp); simp_xreg_fast at this; dsimp only [Reg64s.getXReg] at this; exact this.trans (hpres_all .X5 (by simp)),
      by have := h49 .X6 (by simp) (by simp); simp_xreg_fast at this; dsimp only [Reg64s.getXReg] at this; exact this.trans (hpres_all .X6 (by simp)),
      by have := h49 .X7 (by simp) (by simp); simp_xreg_fast at this; dsimp only [Reg64s.getXReg] at this; exact this.trans (hpres_all .X7 (by simp)),
      by have := h49 .X8 (by simp) (by simp); simp_xreg_fast at this; dsimp only [Reg64s.getXReg] at this; exact this.trans (hpres_all .X8 (by simp)),
      by have := h49 .X9 (by simp) (by simp); simp_xreg_fast at this; dsimp only [Reg64s.getXReg] at this; exact this.trans (hpres_all .X9 (by simp))⟩
  · simp_xreg_fast at hm_fin
    rw [hx0_6] at hm_fin
    have hown := words6_to_owned48 (a := s.regs.SP.toBitVec) (by ecancel using hm_fin)
    dsimp only
    ecancel using hown

/-! ### Exported wrapper `ecp_nistz384_mul_mont` (18 directives, 112B stack = 64B save + 48B scratch) -/

theorem ecp_nistz384_mul_mont_spec_general {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_mul_mont.length = Asm.ecp_nistz384_mul_mont)
    {hmem_entry : "ecp_nistz384_mul_mont" ∈ Kraken.Program.labels prog}
    {hmem_callee : "__ecp_nistz384_mul_mont" ∈ Kraken.Program.labels prog}
    (hlbl_callee : L.label? "__ecp_nistz384_mul_mont" = prog.toExecutable.labels.label? "__ecp_nistz384_mul_mont")
    (hcallee : ∀ (a b old : Limbs6) (ra' : Int64) (P' R_b' R_out' : DataMem → Prop),
      CallSpec prog ra'
        (fun s => a.Canonical ∧ b.Canonical ∧ EntryAligned s ∧
          ArgLimbs s.regs = a ∧ s.regs.X3.toBitVec = b.l0 ∧ s.regs.X30.toBitVec = ra'.toBitVec ∧
          (s.dmem =⋆ Owned 48 s.regs.SP.toBitVec ⋆ P') ∧
          (∀ m, P' m → m =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b') ∧
          (∀ m, P' m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out'))
        (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFpMont = a.toFpMont * b.toFpMont ∧
          RegLimbs s'.regs = res ∧ InternalCC.SavedMul s s' ∧
          s'.dmem =⋆ Owned 48 s.regs.SP.toBitVec ⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out')
        "__ecp_nistz384_mul_mont" (L := L))
    (a b old : Limbs6) (ra : Int64) (P R_a R_b R_out : DataMem → Prop) :
    CallSpec prog ra
      (fun t => a.Canonical ∧ b.Canonical ∧
        AAPCS64.Call 112 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X2.toBitVec b ⋆ R_b) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFpMont = a.toFpMont * b.toFpMont ∧
        FullRet 112 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      "ecp_nistz384_mul_mont" (L := L) := by
  rw [callSpec_eq_of_getElem? (slice_getElem? hk (i := 0) rfl)]
  rintro t ⟨ha, hb, ⟨hsp, hlr, hmem⟩, hPa, hPb, hPout⟩
  rw [show (112 : Nat) = 48 + 64 from rfl, reserve_split_frame 48 64 t.regs.SP.toBitVec (by omega)] at hmem
  refine step_label (slice_getElem? hk (i := 0) rfl) ?_
  refine step_fragment_slice (k := k + 1) (k' := k + 6)
    (save64Prologue_spec L (Owned 48 (t.regs.SP.toBitVec - 112#64) ⋆ P))
    ⟨hsp, by ecancel using hmem⟩ ?_ rfl
    (slice_of_slice hk (off := 1) (sub := save64Prologue) rfl (by decide))
  rintro s1 ⟨hr1, hv1, hm1⟩
  refine step_sub_imm (k := k + 6) (slice_getElem? hk (i := 6) rfl) ?_
  let Ssave := Save64At (t.regs.SP.toBitVec - 64#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
      t.regs.X23.toBitVec t.regs.X24.toBitVec
  have hm1_b : s1.dmem =⋆ Word64At t.regs.X2.toBitVec b.l0 ⋆
      (Ssave ⋆ Owned 48 (t.regs.SP.toBitVec - 112#64) ⋆
       Word64At (t.regs.X2.toBitVec + 8#64) b.l1 ⋆ Word64At (t.regs.X2.toBitVec + 16#64) b.l2 ⋆
       Word64At (t.regs.X2.toBitVec + 24#64) b.l3 ⋆ Word64At (t.regs.X2.toBitVec + 32#64) b.l4 ⋆
       Word64At (t.regs.X2.toBitVec + 40#64) b.l5 ⋆ R_b) := by
    have h1 := sep_lift (fun _ h => hPb _ h) (by ecancel using hm1)
    dsimp only [Limbs6At] at h1; ecancel using h1
  refine step_ldr_reg (k := k + 7) (slice_getElem? hk (i := 7) rfl) (val := b.l0)
    (by rw [hr1]; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hm1_b) ?_
  have hm1_a : s1.dmem =⋆ Limbs6At t.regs.X1.toBitVec a ⋆
      (Ssave ⋆ Owned 48 (t.regs.SP.toBitVec - 112#64) ⋆ R_a) := by
    have h1 := sep_lift (fun _ h => hPa _ h) (by ecancel using hm1)
    ecancel using h1
  refine step_ldp6_reg (k := k + 8)
    (slice_getElem? hk (i := 8) rfl) (slice_getElem? hk (i := 9) rfl) (slice_getElem? hk (i := 10) rfl)
    (by decide) (by decide) (by decide) (by decide) (x := a)
    (by rw [hr1]; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hm1_a) ?_
  have hsp_112 : ((t.regs.SP.toBitVec - 64#64) - (48 : Int64).toBitVec) = t.regs.SP.toBitVec - 112#64 := by
    rw [show (48 : Int64).toBitVec = 48#64 from rfl]; bv_omega
  refine step_bl_callSpec (k := k + 11) (slice_getElem? hk (i := 11) rfl) hlbl_callee
    (hcallee a b old (prog.toExecutable.addrOf (k + 12)) (Ssave ⋆ P) (Ssave ⋆ R_b) (Ssave ⋆ R_out))
    (by refine ⟨ha, hb, ?_, by dsimp only [ArgLimbs]; simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, ?_, ?_, ?_⟩
        · dsimp only [EntryAligned]
          simp_xreg_fast; rw [hr1]; simp_xreg_fast
          rw [hsp_112]; exact aligned16_sub hsp (by decide)
        · try dsimp only; simp_xreg_fast; rw [hr1]; simp_xreg_fast
          rw [hsp_112]; dsimp only [Ssave]; ecancel using hm1
        · intro m hm
          have h1 := sep_lift (fun _ h => hPb _ h) hm
          dsimp only; simp_xreg_fast; rw [hr1]; simp_xreg_fast; ecancel using h1
        · intro m hm
          have h1 := sep_lift (fun _ h => hPout _ h) hm
          dsimp only; simp_xreg_fast; rw [hr1]; simp_xreg_fast; ecancel using h1) ?_
  rintro s2 ⟨res, hcan, hfm, _, ⟨⟨_, _, _, h25, h26, h27, h28, h29, _, hv2⟩, _⟩, hm2⟩
  dsimp only at h25 h26 h27 h28 h29 hv2 hm2
  simp_xreg_fast at h25 h26 h27 h28 h29 hm2
  rw [hr1] at h25 h26 h27 h28 h29 hm2
  simp_xreg_fast at h25 h26 h27 h28 h29 hm2
  rw [hsp_112] at hm2
  have hfp2_bv : s2.regs.X29.toBitVec = t.regs.SP.toBitVec - 64#64 := by rw [h29]; simp_xreg_fast
  refine step_call_slice (k := k + 12)
    (restore64EpilogueFP_spec L ra t.regs.X29.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec
      t.regs.X22.toBitVec t.regs.X23.toBitVec t.regs.X24.toBitVec
      (Owned 48 (t.regs.SP.toBitVec - 112#64) ⋆ Limbs6At t.regs.X0.toBitVec res ⋆ R_out))
    (by refine ⟨by rw [hfp2_bv]; exact aligned16_sub hsp (by decide), ?_⟩
        rw [hfp2_bv, ← hlr]; dsimp only [Ssave] at hm2; ecancel using hm2) ?_
    (slice_of_slice hk (off := 12) (sub := restore64EpilogueFP) rfl (by decide))
  rintro s3 ⟨hsp3, h19, h20, h21, h22, h23, h24, h25', h26', h27', h28', h29', hv3, hm3⟩
  refine ⟨rfl, res, hcan, hfm,
    ⟨⟨by rw [hsp3, hfp2_bv]; bv_omega,
      ⟨UInt64.eq_of_toBitVec_eq h19, UInt64.eq_of_toBitVec_eq h20,
       UInt64.eq_of_toBitVec_eq h21, UInt64.eq_of_toBitVec_eq h22,
       UInt64.eq_of_toBitVec_eq h23, UInt64.eq_of_toBitVec_eq h24,
       h25'.trans h25, h26'.trans h26, h27'.trans h27, h28'.trans h28,
       UInt64.eq_of_toBitVec_eq h29'⟩,
      by rw [show (112 : Nat) = 48 + 64 from rfl, reserve_split_frame 48 64 t.regs.SP.toBitVec (by omega)]
         rw [hfp2_bv] at hm3; ecancel using hm3⟩,
     by dsimp only [SavedVRegs]; rw [hv3, hv2, hv1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

end P384.FieldMulMont
