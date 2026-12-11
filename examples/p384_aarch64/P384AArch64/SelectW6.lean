import P384AArch64.SelectW5

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64
open P384.FragTactics
open P384.InstrRules
open P384.SelectW5 (select1 dite_select1 dite_range_singleton dite_range_cons
  bit_mask128 bv32_eq_ofNat bv32_add1_zeroExtend bv32_take_zeroExtend
  getLsbD_bit5_of_range take64_append drop64_append abstract_vregs)

namespace P384.SelectW6

theorem select1_aff_rep (tbl : List RawAffinePoint) (pts : List AffinePoint)
    (hlen : tbl.length = pts.length)
    (hrep : ∀ i (hi : i < tbl.length), AffineRep tbl[i] (pts[i]'(hlen ▸ hi)))
    (idx : Nat) :
    AffineRep (select1 .zero tbl idx) (select1 0 pts idx) := by
  unfold select1
  by_cases h : 1 ≤ idx ∧ idx ≤ tbl.length
  · have h' : 1 ≤ idx ∧ idx ≤ pts.length := ⟨h.1, hlen ▸ h.2⟩
    simp only [h, h']
    exact hrep (idx - 1) (by omega)
  · have h' : ¬(1 ≤ idx ∧ idx ≤ pts.length) := by omega
    simp only [h, h', ↓reduceDIte]
    exact affineRep_zero

def AffTableAt (addr : BitVec 64) : List RawAffinePoint → DataMem → Prop
  | [] => emp
  | p :: rest => AffAt addr p ⋆ AffTableAt (addr + 96#64) rest

def _root_.P384.RawAffinePoint.v0 (p : RawAffinePoint) : BitVec 128 := p.X.l1 ++ p.X.l0
def _root_.P384.RawAffinePoint.v1 (p : RawAffinePoint) : BitVec 128 := p.X.l3 ++ p.X.l2
def _root_.P384.RawAffinePoint.v2 (p : RawAffinePoint) : BitVec 128 := p.X.l5 ++ p.X.l4
def _root_.P384.RawAffinePoint.v3 (p : RawAffinePoint) : BitVec 128 := p.Y.l1 ++ p.Y.l0
def _root_.P384.RawAffinePoint.v4 (p : RawAffinePoint) : BitVec 128 := p.Y.l3 ++ p.Y.l2
def _root_.P384.RawAffinePoint.v5 (p : RawAffinePoint) : BitVec 128 := p.Y.l5 ++ p.Y.l4

theorem aff_zero_vs :
    RawAffinePoint.zero.v0 = 0#128 ∧ RawAffinePoint.zero.v1 = 0#128 ∧
    RawAffinePoint.zero.v2 = 0#128 ∧ RawAffinePoint.zero.v3 = 0#128 ∧
    RawAffinePoint.zero.v4 = 0#128 ∧ RawAffinePoint.zero.v5 = 0#128 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Loop invariant & proof for `ecp_nistz384_select_w6` -/

private theorem w6_loop {L : Labels} [WellFormedLayout Asm.ecp_nistz384_select_w6]
    (hL : Asm.ecp_nistz384_select_w6.toExecutable.labels ⊆ L)
    {idx : BitVec 32} {dst : BitVec 64} {post : @Post MachineState} :
    ∀ (rem : List RawAffinePoint) (k0 : Nat) (ptr : BitVec 64)
      (a0 a1 a2 a3 a4 a5 : BitVec 128) (s : MachineData) (R : DataMem → Prop),
      1 ≤ rem.length →
      1 ≤ k0 →
      k0 + rem.length = 33 →
      s.regs.X1.toBitVec = ptr →
      s.regs.X2.toBitVec.take 32 = idx →
      s.regs.X9.toBitVec = (BitVec.ofNat 32 (k0 - 1)).zeroExtend 64 →
      s.regs.X10.toBitVec = dst →
      s.vregs.V16 = a0 → s.vregs.V17 = a1 → s.vregs.V18 = a2 →
      s.vregs.V19 = a3 → s.vregs.V20 = a4 → s.vregs.V21 = a5 →
      (s.dmem =⋆ AffTableAt ptr rem ⋆ R) →
      (∀ (g : Reg64s) (v : VRegs) (st' : StatusFlags),
        g.SP = s.regs.SP → g.X10 = s.regs.X10 → g.X30 = s.regs.X30 →
        g.X19 = s.regs.X19 → g.X20 = s.regs.X20 → g.X21 = s.regs.X21 →
        g.X22 = s.regs.X22 → g.X23 = s.regs.X23 → g.X24 = s.regs.X24 →
        g.X25 = s.regs.X25 → g.X26 = s.regs.X26 → g.X27 = s.regs.X27 →
        g.X28 = s.regs.X28 → g.X29 = s.regs.X29 →
        SavedVRegs s { s with vregs := v } →
        v.V16 = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].v0 else a0) →
        v.V17 = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].v1 else a1) →
        v.V18 = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].v2 else a2) →
        v.V19 = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].v3 else a3) →
        v.V20 = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].v4 else a4) →
        v.V21 = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].v5 else a5) →
        Eventually (step1 Asm.ecp_nistz384_select_w6.toExecutable L) post
          ⟨{ s with regs := g, vregs := v, status := st' },
           Asm.ecp_nistz384_select_w6.toExecutable.addrOf 23⟩) →
      Eventually (step1 Asm.ecp_nistz384_select_w6.toExecutable L) post
        ⟨s, Asm.ecp_nistz384_select_w6.toExecutable.addrOf 9⟩ := by
  intro rem
  induction rem with
  | nil => intro _ _ _ _ _ _ _ _ _ _ hlen; simp at hlen
  | cons p rest ih =>
    intro k0 ptr a0 a1 a2 a3 a4 a5 s R
      _ hk0 hsum hx1 hx2 hx9 hx10
      hv16 hv17 hv18 hv19 hv20 hv21 hmem hcont
    have hmem_p : s.dmem =⋆
        Word64At ptr p.X.l0 ⋆ Word64At (ptr + 8#64) p.X.l1 ⋆
        Word64At (ptr + 16#64) p.X.l2 ⋆ Word64At (ptr + 24#64) p.X.l3 ⋆
        Word64At (ptr + 32#64) p.X.l4 ⋆ Word64At (ptr + 40#64) p.X.l5 ⋆
        Word64At (ptr + 48#64) p.Y.l0 ⋆ Word64At (ptr + 56#64) p.Y.l1 ⋆
        Word64At (ptr + 64#64) p.Y.l2 ⋆ Word64At (ptr + 72#64) p.Y.l3 ⋆
        Word64At (ptr + 80#64) p.Y.l4 ⋆ Word64At (ptr + 88#64) p.Y.l5 ⋆
        (AffTableAt (ptr + 96#64) rest ⋆ R) := by
      dsimp only [AffTableAt, AffAt, Limbs6At] at hmem
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmem
      ecancel using hmem
    have hk0_le : k0 ≤ 32 := by simp only [List.length_cons] at hsum; omega
    have hw9' : ((s.regs.X9.toBitVec.take 32) + BitVec.ofInt 32 (1 : Int64).toInt) =
        BitVec.ofNat 32 k0 := by
      rw [hx9]
      simpa only [Nat.sub_add_cancel hk0] using bv32_add1_zeroExtend (k := k0 - 1) (by omega)
    refine step_label (k := 9) rfl ?_
    refine step_add_imm_w32 (k := 10) rfl ?_
    refine step_ld1_4_2d_post (k := 11) rfl
      (lo0 := p.X.l0) (hi0 := p.X.l1) (lo1 := p.X.l2) (hi1 := p.X.l3)
      (lo2 := p.X.l4) (hi2 := p.X.l5) (lo3 := p.Y.l0) (hi3 := p.Y.l1)
      (by simp_xreg; dsimp only [Reg64s.getXReg]; rw [hx1]; ecancel using hmem_p) ?_
    refine step_subs_rr_w32 (k := 12) rfl fun st hstz => ?_
    refine step_csinv (k := 13) rfl ?_
    refine step_ld1_2_2d_post (k := 14) rfl
      (lo0 := p.Y.l2) (hi0 := p.Y.l3) (lo1 := p.Y.l4) (hi1 := p.Y.l5)
      (by simp_xreg; dsimp only [Reg64s.getXReg]; rw [hx1]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hmem_p) ?_
    refine step_dup_2d (k := 15) rfl ?_
    refine step_bit_16b (k := 16) rfl ?_
    refine step_bit_16b (k := 17) rfl ?_
    refine step_bit_16b (k := 18) rfl ?_
    refine step_bit_16b (k := 19) rfl ?_
    refine step_bit_16b (k := 20) rfl ?_
    refine step_bit_16b (k := 21) rfl ?_
    refine abstract_vregs fun v1 hv1 => ?_
    have hz_eq : st.z = decide (idx.toNat = k0) := by
      rw [hstz]
      simp_xreg
      try dsimp only [Reg64s.getXReg]
      rw [show (s.regs.X9.toBitVec.take 32) + BitVec.ofInt 32 (1 : Int64).toInt =
          BitVec.ofNat 32 k0 from hw9', bv32_take_zeroExtend, hx2]
      exact bv32_eq_ofNat (by omega)
    have hcond : CondCode.NE.interp st = !decide (idx.toNat = k0) := by
      simp only [CondCode.interp, hz_eq]
    have hv_saved : SavedVRegs s { s with vregs := v1 } := by
      rw [hv1]; dsimp only [SavedVRegs]; simp_vreg; simp only [and_self]
    have hf16 : v1.V16 = if idx.toNat = k0 then p.v0 else a0 := by
      rw [hv1]; simp_vreg; simp_xreg; rw [hcond, hv16]; exact bit_mask128 a0 p.v0
    have hf17 : v1.V17 = if idx.toNat = k0 then p.v1 else a1 := by
      rw [hv1]; simp_vreg; simp_xreg; rw [hcond, hv17]; exact bit_mask128 a1 p.v1
    have hf18 : v1.V18 = if idx.toNat = k0 then p.v2 else a2 := by
      rw [hv1]; simp_vreg; simp_xreg; rw [hcond, hv18]; exact bit_mask128 a2 p.v2
    have hf19 : v1.V19 = if idx.toNat = k0 then p.v3 else a3 := by
      rw [hv1]; simp_vreg; simp_xreg; rw [hcond, hv19]; exact bit_mask128 a3 p.v3
    have hf20 : v1.V20 = if idx.toNat = k0 then p.v4 else a4 := by
      rw [hv1]; simp_vreg; simp_xreg; rw [hcond, hv20]; exact bit_mask128 a4 p.v4
    have hf21 : v1.V21 = if idx.toNat = k0 then p.v5 else a5 := by
      rw [hv1]; simp_vreg; simp_xreg; rw [hcond, hv21]; exact bit_mask128 a5 p.v5
    clear hv1
    have hloop : L.label? ".Lselect_w6_loop" =
        some (Asm.ecp_nistz384_select_w6.toExecutable.addrOf 9) :=
      hL _ _ (Kraken.label?_eq_some_addrOf (p := Asm.ecp_nistz384_select_w6) (k := 9) (lbl := ".Lselect_w6_loop") rfl)
    refine step_tbz_w32 (k := 22) rfl hloop ?_ ?_
    · intro hbit
      cases rest with
      | nil =>
        have hk32 : k0 = 32 := by simp only [List.length_singleton] at hsum; omega
        simp_xreg at hbit
        try dsimp only [Reg64s.getXReg] at hbit
        rw [show (s.regs.X9.toBitVec.take 32) + BitVec.ofInt 32 (1 : Int64).toInt =
            BitVec.ofNat 32 k0 from hw9', bv32_take_zeroExtend, getLsbD_bit5_of_range hk0 hk0_le, hk32] at hbit
        simp at hbit
      | cons q qs =>
        refine ih (k0 + 1) (ptr + 96#64)
          (if idx.toNat = k0 then p.v0 else a0) (if idx.toNat = k0 then p.v1 else a1)
          (if idx.toNat = k0 then p.v2 else a2) (if idx.toNat = k0 then p.v3 else a3)
          (if idx.toNat = k0 then p.v4 else a4) (if idx.toNat = k0 then p.v5 else a5)
          _ (AffAt ptr p ⋆ R)
          (by simp) (by omega) (by simp only [List.length_cons] at hsum ⊢; omega)
          (by simp_xreg; try dsimp only [Reg64s.getXReg]; rw [hx1]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
          (by simp_xreg; exact hx2)
          (by simp_xreg; try dsimp only [Reg64s.getXReg]
              rw [show (s.regs.X9.toBitVec.take 32) + BitVec.ofInt 32 (1 : Int64).toInt =
                  BitVec.ofNat 32 k0 from hw9']; simp)
          (by simp_xreg; exact hx10)
          hf16 hf17 hf18 hf19 hf20 hf21
          (by dsimp only; rw [AffTableAt] at hmem; ecancel using hmem) ?_
        intro g v st'' hsp hx10' hlr h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hv'
          h16' h17' h18' h19' h20' h21'
        refine hcont g v st''
          (hsp.trans (by simp_xreg)) (hx10'.trans (by simp_xreg)) (hlr.trans (by simp_xreg))
          (h19.trans (by simp_xreg)) (h20.trans (by simp_xreg)) (h21.trans (by simp_xreg))
          (h22.trans (by simp_xreg)) (h23.trans (by simp_xreg)) (h24.trans (by simp_xreg))
          (h25.trans (by simp_xreg)) (h26.trans (by simp_xreg)) (h27.trans (by simp_xreg))
          (h28.trans (by simp_xreg)) (h29.trans (by simp_xreg)) ?_
          (h16'.trans (dite_range_cons RawAffinePoint.v0 a0))
          (h17'.trans (dite_range_cons RawAffinePoint.v1 a1))
          (h18'.trans (dite_range_cons RawAffinePoint.v2 a2))
          (h19'.trans (dite_range_cons RawAffinePoint.v3 a3))
          (h20'.trans (dite_range_cons RawAffinePoint.v4 a4))
          (h21'.trans (dite_range_cons RawAffinePoint.v5 a5))
        dsimp only [SavedVRegs] at hv_saved hv' ⊢
        rcases hv_saved with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
        rcases hv' with ⟨t8, t9, t10, t11, t12, t13, t14, t15⟩
        exact ⟨t8.trans s8, t9.trans s9, t10.trans s10, t11.trans s11,
               t12.trans s12, t13.trans s13, t14.trans s14, t15.trans s15⟩
    · intro hbit
      cases rest with
      | nil =>
        exact hcont _ v1 st
          (by simp_xreg) (by simp_xreg) (by simp_xreg) (by simp_xreg) (by simp_xreg)
          (by simp_xreg) (by simp_xreg) (by simp_xreg) (by simp_xreg) (by simp_xreg)
          (by simp_xreg) (by simp_xreg) (by simp_xreg) (by simp_xreg) hv_saved
          (hf16.trans (dite_range_singleton RawAffinePoint.v0 a0))
          (hf17.trans (dite_range_singleton RawAffinePoint.v1 a1))
          (hf18.trans (dite_range_singleton RawAffinePoint.v2 a2))
          (hf19.trans (dite_range_singleton RawAffinePoint.v3 a3))
          (hf20.trans (dite_range_singleton RawAffinePoint.v4 a4))
          (hf21.trans (dite_range_singleton RawAffinePoint.v5 a5))
      | cons q qs =>
        have hklt : k0 < 32 := by simp only [List.length_cons] at hsum; omega
        simp_xreg at hbit
        try dsimp only [Reg64s.getXReg] at hbit
        rw [show (s.regs.X9.toBitVec.take 32) + BitVec.ofInt 32 (1 : Int64).toInt =
            BitVec.ofNat 32 k0 from hw9', bv32_take_zeroExtend, getLsbD_bit5_of_range hk0 hk0_le] at hbit
        have : k0 = 32 := of_decide_eq_true hbit
        omega

/-- Full functional specification of `ecp_nistz384_select_w6` (32-entry Affine table, 0B stack). -/
theorem ecp_nistz384_select_w6_spec (L : Labels) [WellFormedLayout Asm.ecp_nistz384_select_w6]
    (hL : Asm.ecp_nistz384_select_w6.toExecutable.labels ⊆ L)
    (tbl : List RawAffinePoint) (old : RawAffinePoint) (ra : Int64)
    (R : DataMem → Prop) :
    CallSpec Asm.ecp_nistz384_select_w6 ra
      (fun t => tbl.length = 32 ∧
        AAPCS64.Call 0 (AffTableAt t.regs.X1.toBitVec tbl ⋆ AffAt t.regs.X0.toBitVec old ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.X2.toBitVec.take 32).toNat
        FullRet 0 (AffTableAt t.regs.X1.toBitVec tbl ⋆
          AffAt t.regs.X0.toBitVec (select1 .zero tbl idx) ⋆ R) ra t st)
      "ecp_nistz384_select_w6" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro t ⟨hlen, hsp, hlr, hmem⟩
  let idx32 : BitVec 32 := t.regs.X2.toBitVec.take 32
  let dst := t.regs.X0.toBitVec
  let res := select1 .zero tbl idx32.toNat
  refine step_label (k := 0) rfl ?_
  refine step_orr_rr (k := 1) rfl ?_
  refine step_movz_w32 (k := 2) rfl ?_
  refine step_movi_zero (k := 3) rfl ?_
  refine step_movi_zero (k := 4) rfl ?_
  refine step_movi_zero (k := 5) rfl ?_
  refine step_movi_zero (k := 6) rfl ?_
  refine step_movi_zero (k := 7) rfl ?_
  refine step_movi_zero (k := 8) rfl ?_
  refine abstract_vregs fun v0 hv0 => ?_
  have hv0_saved : SavedVRegs t { t with vregs := v0 } := by
    rw [hv0]; dsimp only [SavedVRegs]; simp_vreg; simp only [and_self]
  refine w6_loop hL (idx := idx32) (dst := dst) tbl 1 t.regs.X1.toBitVec
    0#128 0#128 0#128 0#128 0#128 0#128 _ _
    (by omega) (by omega) (by omega)
    (by simp_xreg)
    (by simp_xreg; rfl)
    (by simp_xreg; rfl)
    (by simp_xreg; dsimp only [Reg64s.getXReg]; simp [dst])
    (by rw [hv0]; simp_vreg; rfl) (by rw [hv0]; simp_vreg; rfl) (by rw [hv0]; simp_vreg; rfl)
    (by rw [hv0]; simp_vreg; rfl) (by rw [hv0]; simp_vreg; rfl) (by rw [hv0]; simp_vreg; rfl)
    (by ecancel using hmem) ?_
  intro g v st' hsp' hx10' hlr' h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hv_saved
    hv16 hv17 hv18 hv19 hv20 hv21
  have ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩ := aff_zero_vs
  rw [dite_select1 _ hw0] at hv16; rw [dite_select1 _ hw1] at hv17; rw [dite_select1 _ hw2] at hv18
  rw [dite_select1 _ hw3] at hv19; rw [dite_select1 _ hw4] at hv20; rw [dite_select1 _ hw5] at hv21
  have hdst_g : (g.getXReg .X10).toBitVec = dst := by
    dsimp only [Reg64s.getXReg]; rw [hx10']
    simp_xreg
    dsimp only [Reg64s.getXReg, dst]; simp
  have hmem_dst : t.dmem =⋆
      Word64At dst old.X.l0 ⋆ Word64At (dst + 8#64) old.X.l1 ⋆
      Word64At (dst + 16#64) old.X.l2 ⋆ Word64At (dst + 24#64) old.X.l3 ⋆
      Word64At (dst + 32#64) old.X.l4 ⋆ Word64At (dst + 40#64) old.X.l5 ⋆
      Word64At (dst + 48#64) old.Y.l0 ⋆ Word64At (dst + 56#64) old.Y.l1 ⋆
      Word64At (dst + 64#64) old.Y.l2 ⋆ Word64At (dst + 72#64) old.Y.l3 ⋆
      Word64At (dst + 80#64) old.Y.l4 ⋆ Word64At (dst + 88#64) old.Y.l5 ⋆
      (Reserve 0 t.regs.SP.toBitVec ⋆ AffTableAt t.regs.X1.toBitVec tbl ⋆ R) := by
    dsimp only [AffAt, Limbs6At] at hmem
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmem
    ecancel using hmem
  refine step_st1_4_2d_post (k := 23) rfl
    (old0 := old.X.l0) (old1 := old.X.l1) (old2 := old.X.l2) (old3 := old.X.l3)
    (old4 := old.X.l4) (old5 := old.X.l5) (old6 := old.Y.l0) (old7 := old.Y.l1)
    (by dsimp only; rw [hdst_g]; ecancel using hmem_dst) fun m1 hm1 => ?_
  refine step_st1_2_2d_none (k := 24) rfl
    (old0 := old.Y.l2) (old1 := old.Y.l3) (old2 := old.Y.l4) (old3 := old.Y.l5)
    (by simp_xreg; rw [hdst_g]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ecancel using hm1) fun m2 hm2 => ?_
  refine step_ret (k := 25) rfl (ra := ra)
    (by simp_xreg; rw [hlr']; simp_xreg; exact hlr) ?_
  refine ⟨rfl, ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp_xreg; rw [hsp']; simp_xreg
  · simp_xreg; rw [h19]; simp_xreg
  · simp_xreg; rw [h20]; simp_xreg
  · simp_xreg; rw [h21]; simp_xreg
  · simp_xreg; rw [h22]; simp_xreg
  · simp_xreg; rw [h23]; simp_xreg
  · simp_xreg; rw [h24]; simp_xreg
  · simp_xreg; rw [h25]; simp_xreg
  · simp_xreg; rw [h26]; simp_xreg
  · simp_xreg; rw [h27]; simp_xreg
  · simp_xreg; rw [h28]; simp_xreg
  · simp_xreg; rw [h29]; simp_xreg
  · simp_vreg at hm2
    simp_xreg at hm2
    rw [hdst_g, hv16, hv17, hv18, hv19, hv20, hv21] at hm2
    simp only [RawAffinePoint.v0, RawAffinePoint.v1, RawAffinePoint.v2,
      RawAffinePoint.v3, RawAffinePoint.v4, RawAffinePoint.v5,
      take64_append, drop64_append, BitVec.add_assoc, BitVec.reduceAdd] at hm2
    dsimp only [AffAt, Limbs6At]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ecancel using hm2
  · dsimp only [SavedVRegs] at hv0_saved hv_saved ⊢
    rcases hv0_saved with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
    rcases hv_saved with ⟨t8, t9, t10, t11, t12, t13, t14, t15⟩
    exact ⟨t8.trans s8, t9.trans s9, t10.trans s10, t11.trans s11,
           t12.trans s12, t13.trans s13, t14.trans s14, t15.trans s15⟩

end P384.SelectW6
