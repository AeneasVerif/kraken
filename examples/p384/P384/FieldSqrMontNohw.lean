import Kraken.SeparationTactics
import P384.SqrMontNohwSq
import P384.MontSysV
import P384.MontEpilogue
import P384.MontRed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.SqrMontNohw

namespace P384.FieldSqrMontNohw

private def p4ldProg : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 8⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 16⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64))  (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 24⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64))  (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 32⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 40⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 48⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 56⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 64⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 72⟩)))),
  .instr (.regular .W64 .W32 (.xor (.reg (.low .rbx .W32)) (.regOrMem (.reg (.low .rbx .W32)))))
]

private theorem p4ld_spec {L : Labels} [WellFormedLayout p4ldProg]
    (wLo wHi : Limbs6) (P : DataMem → Prop) :
    FragmentSpec p4ldProg
      (fun s =>
        s.dmem =⋆ Limbs6At (s.regs.rsp.toBitVec + 8#64) wLo ⋆
                  Limbs6At (s.regs.rsp.toBitVec + 56#64) wHi ⋆ P)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.regs.get64 .r14 = wLo.l0 ∧ s'.regs.get64 .r15 = wLo.l1 ∧ s'.regs.get64 .r8 = wLo.l2 ∧
        s'.regs.get64 .r9 = wLo.l3 ∧ s'.regs.get64 .r10 = wLo.l4 ∧ s'.regs.get64 .r11 = wLo.l5 ∧
        s'.regs.get64 .r12 = wHi.l0 ∧ s'.regs.get64 .r13 = wHi.l1 ∧ s'.regs.get64 .rsi = wHi.l2 ∧
        s'.regs.get64 .rbx = 0#64 ∧
        s'.regs.get64 .rsp = s.regs.rsp.toBitVec ∧
        s'.regs.get64 .rdi = s.regs.rdi.toBitVec ∧
        s'.regs.get64 .rbp = s.regs.rbp.toBitVec) L :=
  FragmentSpec.of_addrOf_zero fun s hmem => by
    have hmem_lo : s.dmem =⋆ Limbs6At (s.regs.rsp.toBitVec + 8#64) wLo ⋆
        (Limbs6At (s.regs.rsp.toBitVec + 56#64) wHi ⋆ P) := by ecancel using hmem
    have hmem_hi : s.dmem =⋆ Limbs6At (s.regs.rsp.toBitVec + 56#64) wHi ⋆
        (Limbs6At (s.regs.rsp.toBitVec + 8#64) wLo ⋆ P) := by ecancel using hmem
    have hl1 : s.regs.rsp.toBitVec + 8#64 + 8#64 = s.regs.rsp.toBitVec + 16#64 := by bv_omega
    have hl2 : s.regs.rsp.toBitVec + 8#64 + 16#64 = s.regs.rsp.toBitVec + 24#64 := by bv_omega
    have hl3 : s.regs.rsp.toBitVec + 8#64 + 24#64 = s.regs.rsp.toBitVec + 32#64 := by bv_omega
    have hl4 : s.regs.rsp.toBitVec + 8#64 + 32#64 = s.regs.rsp.toBitVec + 40#64 := by bv_omega
    have hl5 : s.regs.rsp.toBitVec + 8#64 + 40#64 = s.regs.rsp.toBitVec + 48#64 := by bv_omega
    have hh1 : s.regs.rsp.toBitVec + 56#64 + 8#64 = s.regs.rsp.toBitVec + 64#64 := by bv_omega
    have hh2 : s.regs.rsp.toBitVec + 56#64 + 16#64 = s.regs.rsp.toBitVec + 72#64 := by bv_omega
    refine step_mov_rm rfl (val := wLo.l0)
      (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p0 hmem_lo) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := wLo.l1)
      (by dsimp only [Reg64s.get64]; rw [norm_off16, ← hl1]; exact limbs6_p1 hmem_lo) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := wLo.l2)
      (by dsimp only [Reg64s.get64]; rw [norm_off24, ← hl2]; exact limbs6_p2 hmem_lo) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := wLo.l3)
      (by dsimp only [Reg64s.get64]; rw [norm_off32, ← hl3]; exact limbs6_p3 hmem_lo) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := wLo.l4)
      (by dsimp only [Reg64s.get64]; rw [norm_off40, ← hl4]; exact limbs6_p4 hmem_lo) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := wLo.l5)
      (by dsimp only [Reg64s.get64]; rw [norm_off48, ← hl5]; exact limbs6_p5 hmem_lo) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := wHi.l0)
      (by dsimp only [Reg64s.get64]; rw [norm_off56]; exact limbs6_p0 hmem_hi) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := wHi.l1)
      (by dsimp only [Reg64s.get64]; rw [norm_off64, ← hh1]; exact limbs6_p1 hmem_hi) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := wHi.l2)
      (by dsimp only [Reg64s.get64]; rw [norm_off72, ← hh2]; exact limbs6_p2 hmem_hi) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_xorl_self rfl ?_
    intro _ _ _
    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sqr_montq_body_core (L : Labels) [WellFormedLayout AsmB.sqr_montq.tail]
    (a old : Limbs6) (lpoly ra : Int64)
    (P R_poly R_write : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hlt : a.toNat * a.toNat < p * 2 ^ 384) :
    CallSpec AsmB.sqr_montq.tail ra
      (fun t =>
        RegLimbs t.regs = a ∧
        (t.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
                   Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆ P) ∧
        (∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (∀ m0, P m0 → m0 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t s =>
        ∃ res : Limbs6,
          res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
              Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
              Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
            ra t s) (L := L) := by
  refine CallSpec.of_addrOf_zero ?_
  rintro t ⟨hreg, hmem, hp_poly, hp_write⟩
  set sp := t.regs.rsp.toBitVec
  have hl1 : sp + 8#64 + 8#64 = sp + 16#64 := by bv_omega
  have hl2 : sp + 8#64 + 16#64 = sp + 24#64 := by bv_omega
  have hl3 : sp + 8#64 + 24#64 = sp + 32#64 := by bv_omega
  have hl4 : sp + 8#64 + 32#64 = sp + 40#64 := by bv_omega
  have hl5 : sp + 8#64 + 40#64 = sp + 48#64 := by bv_omega
  have hh1 : sp + 56#64 + 8#64 = sp + 64#64 := by bv_omega
  have hh2 : sp + 56#64 + 16#64 = sp + 72#64 := by bv_omega
  have hh3 : sp + 56#64 + 24#64 = sp + 80#64 := by bv_omega
  have hh4 : sp + 56#64 + 32#64 = sp + 88#64 := by bv_omega
  have hh5 : sp + 56#64 + 40#64 = sp + 96#64 := by bv_omega
  have hn0 : (0 + (8 : Int64)).toBitVec = 8#64 := rfl
  have hn1 : (8 + (8 : Int64)).toBitVec = 16#64 := rfl
  have hn2 : (16 + (8 : Int64)).toBitVec = 24#64 := rfl
  have hn3 : (24 + (8 : Int64)).toBitVec = 32#64 := rfl
  have hn4 : (32 + (8 : Int64)).toBitVec = 40#64 := rfl
  have hn5 : (40 + (8 : Int64)).toBitVec = 48#64 := rfl
  have hn6 : (48 + (8 : Int64)).toBitVec = 56#64 := rfl
  have hn7 : (56 + (8 : Int64)).toBitVec = 64#64 := rfl
  have hn8 : (64 + (8 : Int64)).toBitVec = 72#64 := rfl
  have hn9 : (72 + (8 : Int64)).toBitVec = 80#64 := rfl
  have hn10 : (80 + (8 : Int64)).toBitVec = 88#64 := rfl
  have hn11 : (88 + (8 : Int64)).toBitVec = 96#64 := rfl
  rw [owned48_eq (sp + 8#64), owned48_eq (sp + 56#64),
      hl1, hl2, hl3, hl4, hl5, hh1, hh2, hh3, hh4, hh5] at hmem
  kfrag (sqrNohw_spec (base := 8) a P)
    ⟨hreg, by rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11]; ecancel using hmem⟩
  rintro s_sq ⟨hsp_sq, hdi_sq, hbp_sq, hdf_sq, hzm_sq,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hm_sq, hTw⟩
  rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11] at hm_sq
  let wLo : Limbs6 := ⟨w0, w1, w2, w3, w4, w5⟩
  let wHi : Limbs6 := ⟨w6, w7, w8, w9, w10, w11⟩
  have hmem_lh : s_sq.dmem =⋆ (Limbs6At (sp + 8#64) wLo ⋆ Limbs6At (sp + 56#64) wHi) ⋆ P := by
    dsimp only [Limbs6At, wLo, wHi]
    rw [hl1, hl2, hl3, hl4, hl5, hh1, hh2, hh3, hh4, hh5]
    ecancel using hm_sq
  have hmem_hi : s_sq.dmem =⋆ Limbs6At (sp + 56#64) wHi ⋆ (Limbs6At (sp + 8#64) wLo ⋆ P) := by
    ecancel using hmem_lh
  kfrag (p4ld_spec wLo wHi P) (by rw [hsp_sq]; ecancel using hmem_lh)
  rintro g0 ⟨hm_g0, hdf_g0, hzm_g0, hg0_14, hg0_15, hg0_8, hg0_9, hg0_10, hg0_11,
    hg0_12, hg0_13, hg0_si, hg0_bx, hg0_sp, hg0_di, hg0_bp⟩
  dsimp only [wLo, wHi] at hg0_14 hg0_15 hg0_8 hg0_9 hg0_10 hg0_11 hg0_12 hg0_13 hg0_si
  rw [hsp_sq] at hg0_sp; rw [hdi_sq] at hg0_di; rw [hbp_sq] at hg0_bp

  kfrag (mont_red_nohw_spec (rx := .r14) (r1 := .r15) (r2 := .r8) (r3 := .r9) (rb := .rbx)
      (by decide) (b_in := false)) hg0_bx
  rintro _ ⟨q0, sq0, a1, a2, a3, d0, rfl, _, hq0_14, hq0_15, hq0_8, hq0_9, hq0_bx, hfq0, hred0⟩
  rw [hg0_14] at hq0_14; rw [hg0_14, hg0_15, hg0_8, hg0_9] at hred0
  let m0 := w0 + (w0 <<< 32)

  kfrag (mont_red_nohw_spec (rx := .r15) (r1 := .r8) (r2 := .r9) (r3 := .r10) (rb := .rbx)
      (by decide) (b_in := d0)) hq0_bx
  rintro _ ⟨q1, sq1, b2, b3, b4, d1, rfl, _, hq1_15, hq1_8, hq1_9, hq1_10, hq1_bx, hfq1, hred1⟩
  have hq0_10 : q0.get64 .r10 = w4 := by
    rw [hfq0 .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_10]
  rw [hq0_15] at hq1_15; rw [hq0_15, hq0_8, hq0_9, hq0_10] at hred1
  let m1 := a1 + (a1 <<< 32)

  kfrag (mont_red_nohw_spec (rx := .r8) (r1 := .r9) (r2 := .r10) (r3 := .r11) (rb := .rbx)
      (by decide) (b_in := d1)) hq1_bx
  rintro _ ⟨q2, sq2, c3, c4, c5, d2, rfl, _, hq2_8, hq2_9, hq2_10, hq2_11, hq2_bx, hfq2, hred2⟩
  have hq1_11 : q1.get64 .r11 = w5 := by
    rw [hfq1 .r11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .r11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_11]
  rw [hq1_8] at hq2_8; rw [hq1_8, hq1_9, hq1_10, hq1_11] at hred2
  let m2 := b2 + (b2 <<< 32)

  kfrag (mont_red_nohw_spec (rx := .r9) (r1 := .r10) (r2 := .r11) (r3 := .r12) (rb := .rbx)
      (by decide) (b_in := d2)) hq2_bx
  rintro _ ⟨q3, sq3, e4, e5, e6, d3, rfl, _, hq3_9, hq3_10, hq3_11, hq3_12, hq3_bx, hfq3, hred3⟩
  have hq2_12 : q2.get64 .r12 = w6 := by
    rw [hfq2 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_12]
  rw [hq2_9] at hq3_9; rw [hq2_9, hq2_10, hq2_11, hq2_12] at hred3
  let m3 := c3 + (c3 <<< 32)

  kfrag (mont_red_nohw_spec (rx := .r10) (r1 := .r11) (r2 := .r12) (r3 := .r13) (rb := .rbx)
      (by decide) (b_in := d3)) hq3_bx
  rintro _ ⟨q4, sq4, f5, f6, f7, d4, rfl, _, hq4_10, hq4_11, hq4_12, hq4_13, hq4_bx, hfq4, hred4⟩
  have hq3_13 : q3.get64 .r13 = w7 := by
    rw [hfq3 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq2 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_13]
  rw [hq3_10] at hq4_10; rw [hq3_10, hq3_11, hq3_12, hq3_13] at hred4
  let m4 := e4 + (e4 <<< 32)

  kfrag (mont_red_nohw_spec (rx := .r11) (r1 := .r12) (r2 := .r13) (r3 := .rsi) (rb := .rbx)
      (by decide) (b_in := d4)) hq4_bx
  rintro _ ⟨q5, sq5, u0, u1, u2, d5, rfl, hcf5, hq5_11, hq5_12, hq5_13, hq5_si, _, hfq5, hred5⟩
  have hq4_si : q4.get64 .rsi = w8 := by
    rw [hfq4 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq3 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq2 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_si]
  rw [hq4_11] at hq5_11; rw [hq4_11, hq4_12, hq4_13, hq4_si] at hred5
  let m5 := f5 + (f5 <<< 32)

  have hq5_sp : q5.get64 .rsp = sp := by
    rw [hfq5 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq4 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq3 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq2 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_sp]
  have hq5_di : q5.get64 .rdi = t.regs.rdi.toBitVec := by
    rw [hfq5 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq4 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq3 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq2 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_di]
  have hq5_bp : q5.get64 .rbp = t.regs.rbp.toBitVec := by
    rw [hfq5 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq4 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq3 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq2 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_bp]

  have hp3 := limbs6_p3 hmem_hi
  dsimp only [wHi] at hp3
  refine step_mov_rm rfl (val := w9)
    (R := Word64At (sp + 56#64) w6 ⋆ Word64At (sp + 56#64 + 8#64) w7 ⋆
          Word64At (sp + 56#64 + 16#64) w8 ⋆ Word64At (sp + 56#64 + 32#64) w10 ⋆
          Word64At (sp + 56#64 + 40#64) w11 ⋆ (Limbs6At (sp + 8#64) wLo ⋆ P))
    (by rw [hm_g0, hq5_sp, norm_off80, ← hh3]; exact hp3) ?_
  let mVec : Limbs6 := ⟨m0, m1, m2, m3, m4, m5⟩
  let uVec : Limbs6 := ⟨u0, u1, u2, w9, w10, w11⟩
  have hmont : ((a.toNat * a.toNat : ℕ) : ℤ) + (mVec.toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * ((mVec.toNat : ℤ) + (uVec.toNat : ℤ) - (if d5 then (2 ^ 192 : ℤ) else 0)) := by
    have hite192 : (if d5 then (2 ^ 192 : ℤ) else 0) = 2 ^ 192 * (if d5 then (1 : ℤ) else 0) := by
      cases d5 <;> simp
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hred0
    rw [hite192] at hred5 ⊢
    generalize a.toNat = an at hTw ⊢
    dsimp only [Limbs6.toNat, mVec, uVec]; push_cast at hTw ⊢
    linear_combination -hTw + hred0 + 2 ^ 64 * hred1 + 2 ^ 128 * hred2 +
      2 ^ 192 * hred3 + 2 ^ 256 * hred4 + 2 ^ 320 * hred5
  have hm_reg : RegLimbs (q5.set64 .rax w9) = mVec := by
    dsimp only [RegLimbs, mVec]
    change Limbs6.mk (q5.get64 .r14) (q5.get64 .r15) (q5.get64 .r8)
      (q5.get64 .r9) (q5.get64 .r10) (q5.get64 .r11) = _
    rw [hfq5 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq4 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq3 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq2 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hq0_14,
        hfq5 .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq4 .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq3 .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq2 .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hq1_15,
        hfq5 .r8  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq4 .r8  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq3 .r8  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hq2_8,
        hfq5 .r9  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq4 .r9  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hq3_9,
        hfq5 .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hq4_10,
        hq5_11]
  have hq5_di_u64 : q5.rdi = t.regs.rdi := UInt64.eq_of_toBitVec_eq hq5_di
  have hq5_bp_u64 : q5.rbp = t.regs.rbp := UInt64.eq_of_toBitVec_eq hq5_bp
  kret (sqr_mont_epilogue_spec (T := a.toNat * a.toNat) (u := uVec) (m := mVec) (old := old)
      (b_in := d5) (lpoly := lpoly) (ra := ra)
      (R_poly := (Limbs6At (sp + 8#64) wLo ⋆ Limbs6At (sp + 56#64) wHi) ⋆ R_poly)
      (R_write := (Limbs6At (sp + 8#64) wLo ⋆ Limbs6At (sp + 56#64) wHi) ⋆ R_write)
      hlpoly hlt hmont)
    ⟨hm_reg, hq5_12, hq5_13, hq5_si, rfl, hcf5,
     by rw [hm_g0]
        have hp := sep_lift_right hp_poly (sep_mp (sep_comm _ _) hmem_lh)
        ecancel using hp,
     by change g0.dmem =⋆ Word64At (q5.get64 .rsp + 88#64) w10 ⋆ _
        have hp4 := limbs6_p4 hmem_hi; dsimp only [wHi] at hp4
        rw [hm_g0, hq5_sp, ← hh4]; exact hp4,
     by change g0.dmem =⋆ Word64At (q5.get64 .rsp + 96#64) w11 ⋆ _
        have hp5 := limbs6_p5 hmem_hi; dsimp only [wHi] at hp5
        rw [hm_g0, hq5_sp, ← hh5]; exact hp5,
     by change g0.dmem =⋆ RetCell ra (q5.get64 .rsp) ⋆ Limbs6At (q5.get64 .rdi) old ⋆ _
        rw [hm_g0, hq5_sp, hq5_di]
        have hw := sep_lift_right hp_write (sep_mp (sep_comm _ _) hmem_lh)
        ecancel using hw⟩
  rintro s' ⟨res, hcan, hfp, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  have hfm := mul_canonical_toFpMont hfp
  refine ⟨rfl, res, hfm.1, hfm.2, hcan, hrl, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hrsp]; exact congrArg (· + 8#64) hq5_sp
  · rw [hrdi]; exact hq5_di_u64
  · rw [hrbp]; exact hq5_bp_u64
  · rw [hdf, hdf_g0, hdf_sq]
  · rw [hzmms, hzm_g0, hzm_sq]
  · change s'.dmem =⋆ RetCell ra (q5.get64 .rsp) ⋆ Limbs6At (q5.get64 .rdi) res ⋆
      ((Limbs6At (sp + 8#64) wLo ⋆ Limbs6At (sp + 56#64) wHi) ⋆ R_write) at hm
    rw [hq5_sp, hq5_di] at hm
    have hf1 := limbs6_to_owned48 (a := sp + 8#64) (x := wLo)
      (R := Limbs6At (sp + 56#64) wHi ⋆ RetCell ra sp ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      (by ecancel using hm)
    have hf2 := limbs6_to_owned48 (a := sp + 56#64) (x := wHi)
      (R := Owned 48 (sp + 8#64) ⋆ RetCell ra sp ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      (by ecancel using hf1)
    dsimp only [sp] at hf2 ⊢
    ecancel using hf2

theorem sqr_montq_spec (L : Labels) [WellFormedLayout AsmB.sqr_montq]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.sqr_montq ra
      (fun t => InternalCC.Call a
        (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
          LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_sqr_montq" (L := L) := by
  refine CallSpec.cast AsmB.sqr_montq_head.symm (CallSpec.of_label_cons fun t ⟨ha, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _ ?_
    (sqr_montq_body_core L a old lpoly ra
      (RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (LpolyAt lpoly.toBitVec ⋆ R) hlpoly (mul_lt_p_mul_R ha ha) t
      ⟨hreg, by ecancel using hmem, fun _ _ => by ecancel, fun _ _ => by ecancel⟩)
  rintro st ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, hm⟩
  exact ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, by ecancel using hm⟩

private theorem sqr_mont_nohw_mem_labels (pre post : Program) :
    "ecp_nistz384_sqr_mont_nohw" ∈ Kraken.Program.labels ((pre ++ AsmB.sqr_mont_nohw) ++ post) := by
  simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append]
  exact Or.inl (Or.inr (Kraken.Program.mem_labels_of_getElem? (j := 0) rfl))

private theorem sqr_mont_nohw_core {L : Labels} {pre post : Program}
    [layout : WellFormedLayout ((pre ++ AsmB.sqr_mont_nohw) ++ post)]
    {t : MachineData} {a : Limbs6} {ra : Int64}
    {P_in R_a : DataMem → Prop} {P_out : Limbs6 → DataMem → Prop}
    (ha : a.Canonical)
    (hcallee_mem : "__ecp_nistz384_sqr_montq" ∈ Kraken.Program.labels ((pre ++ AsmB.sqr_mont_nohw) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_sqr_montq" =
      ((pre ++ AsmB.sqr_mont_nohw) ++ post).toExecutable.labels.label? "__ecp_nistz384_sqr_montq")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.sqr_mont_nohw) ++ post) ra'
        (fun s => s.regs.rdi = t.regs.rdi ∧
          InternalCC.Call a
            (Owned 48 (s.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (s.regs.rsp.toBitVec + 56#64) ⋆
              P_in ⋆ R') ra' s)
        (fun s st => ∃ res : Limbs6,
          res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (s.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (s.regs.rsp.toBitVec + 56#64) ⋆
              P_out res ⋆ R') ra' s st)
        "__ecp_nistz384_sqr_montq" hcallee_mem L)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 160 t.regs.rsp.toBitVec ⋆ P_in))
    (hp_a : ∀ m0, P_in m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) :
    Eventually (step1 ((pre ++ AsmB.sqr_mont_nohw) ++ post).toExecutable L)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          SysV.Ret 160 (P_out res) ra t st.data)
      ⟨t, (((pre ++ AsmB.sqr_mont_nohw) ++ post).toExecutable.labels.label?
        "ecp_nistz384_sqr_mont_nohw").get (Kraken.label?_isSome_of_mem (sqr_mont_nohw_mem_labels pre post))⟩ := by
  let l_pm : WellFormedLayout (pre ++ AsmB.sqr_mont_nohw) := layout.take (pre ++ AsmB.sqr_mont_nohw)
  let l_m : WellFormedLayout AsmB.sqr_mont_nohw := l_pm.drop pre
  have hstart_m : AsmB.sqr_mont_nohw.toExecutable.labels.label? "ecp_nistz384_sqr_mont_nohw" =
      some (AsmB.sqr_mont_nohw.toExecutable.addrOf 0) :=
    Kraken.label?_of_getElem? (p := AsmB.sqr_mont_nohw) (j := 0) rfl
  have hstart_p : ((pre ++ AsmB.sqr_mont_nohw) ++ post).toExecutable.labels.label? "ecp_nistz384_sqr_mont_nohw" =
      some (AsmB.sqr_mont_nohw.toExecutable.addrOf 0) :=
    Kraken.labels_append_left_subset (pre ++ AsmB.sqr_mont_nohw) post _ _
      (Kraken.labels_append_right_subset pre AsmB.sqr_mont_nohw _ _ hstart_m)
  have hget_start : (((pre ++ AsmB.sqr_mont_nohw) ++ post).toExecutable.labels.label?
      "ecp_nistz384_sqr_mont_nohw").get (Kraken.label?_isSome_of_mem (sqr_mont_nohw_mem_labels pre post)) =
      AsmB.sqr_mont_nohw.toExecutable.addrOf 0 := by
    simp [hstart_p]
  rw [hget_start]
  set sp := t.regs.rsp.toBitVec
  set ra_inner := AsmB.sqr_mont_nohw.toExecutable.addrOf 16
  set callee := (((pre ++ AsmB.sqr_mont_nohw) ++ post).toExecutable.labels.label?
    "__ecp_nistz384_sqr_montq").get (Kraken.label?_isSome_of_mem hcallee_mem)
  have hcallee_eq : L.label? "__ecp_nistz384_sqr_montq" = some callee := by
    rw [hcallee_lbl]; exact Option.some_get (Kraken.label?_isSome_of_mem hcallee_mem) |>.symm
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  let R_inner := sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)
  have hres_split : t.dmem =⋆ Owned 48 (sp - 48#64) ⋆
      (RetCell ra sp ⋆ Owned 8 (sp - 160#64) ⋆ Owned 48 (sp - 152#64) ⋆
       Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ P_in) := by
    rw [reserve160_eq] at hmem
    ecancel using hmem
  have hsp152 : sp - 48#64 - ((96 : Int64) + 8).toBitVec = sp - 152#64 := by
    rw [show ((96 : Int64) + 8).toBitVec = 104#64 from rfl]; bv_omega
  have hsp160 : sp - 152#64 - 8#64 = sp - 160#64 := by bv_omega
  have hsp_s1 : sp - 160#64 + 8#64 = sp - 152#64 := by bv_omega
  have hsp_s2 : sp - 160#64 + 56#64 = sp - 104#64 := by bv_omega
  have hsp_back : sp - 152#64 + (152 : Int64).toBitVec = sp := by
    rw [show (152 : Int64).toBitVec = 152#64 from rfl]; bv_omega
  have hpre : Eventually (step1 AsmB.sqr_mont_nohw.toExecutable L)
      (fun st => st.pc = callee ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rsp.toBitVec = sp - 160#64 ∧
        st.data.df = false ∧
        InternalCC.Call a
          (Owned 48 (st.data.regs.rsp.toBitVec + 8#64) ⋆
            Owned 48 (st.data.regs.rsp.toBitVec + 56#64) ⋆
            P_in ⋆ R_inner) ra_inner st.data)
      ⟨t, AsmB.sqr_mont_nohw.toExecutable.addrOf 0⟩ := by
    refine step_label rfl ?_
    kfrag (push6_callee_saved_spec (R := RetCell ra sp ⋆ Owned 8 (sp - 160#64) ⋆
        Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ P_in)) hres_split
    rintro _ ⟨m_p, rfl, hm_p⟩
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_sub_ri_add rfl ?_
    intro _
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_label rfl ?_
    have hm_p_s : m_p =⋆ (sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 160#64) ⋆
        Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64)) ⋆ P_in := by
      dsimp only [sv, sp]; ecancel using hm_p
    have hm_p_a : m_p =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
        (sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 160#64) ⋆ Owned 48 (sp - 152#64) ⋆
         Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ R_a) := by
      have h := sep_lift_right hp_a (sep_mp (sep_comm _ _) hm_p_s)
      ecancel using h
    refine step_mov_rm rfl (val := a.l0)
      (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 hm_p_a) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := a.l1)
      (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 hm_p_a) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := a.l2)
      (by dsimp only [Reg64s.get64]; rw [norm_off16]; exact limbs6_p2 hm_p_a) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := a.l3)
      (by dsimp only [Reg64s.get64]; rw [norm_off24]; exact limbs6_p3 hm_p_a) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := a.l4)
      (by dsimp only [Reg64s.get64]; rw [norm_off32]; exact limbs6_p4 hm_p_a) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := a.l5)
      (by dsimp only [Reg64s.get64]; rw [norm_off40]; exact limbs6_p5 hm_p_a) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    rcases Owned.elim (n := 8) (a := sp - 160#64)
      (R := sv ⋆ RetCell ra sp ⋆ Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆
            Owned 8 (sp - 56#64) ⋆ P_in)
      (by ecancel using hm_p_s) with ⟨bra, hlra, hbra⟩
    refine step_call_lbl rfl hcallee_eq
      (by dsimp only [Reg64s.get64]; rw [hsp152, hsp160]; exact hbra) hlra ?_
    dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
    rw [hsp152, hsp160]
    have hm_c := storeInt_bytes hbra hlra (v := ra_inner.toBitVec)
    refine Eventually.done _ ⟨rfl, rfl, rfl, hdf, ha, rfl, ?_⟩
    dsimp only [UInt64.toBitVec_ofBitVec]
    rw [hsp_s1, hsp_s2]
    dsimp only [R_inner, sv, RetCell, Word64At]
    ecancel using hm_c
  refine eventually_trans _ _ _ _
    (embed_slice pre AsmB.sqr_mont_nohw post _ _ hpre) ?_
  rintro ⟨s_call, pc_call⟩ ⟨rfl, hdi_c, hsp_c, hdf_c, hcall_c⟩
  refine eventually_trans _ _ _ _
    (hcallee ra_inner R_inner s_call ⟨hdi_c, hcall_c⟩) ?_
  rintro ⟨s_ret, pc_ret⟩ ⟨rfl, res, hfp, hfm, hcan, _, hrsp_r, ⟨_, _, hdf_r, _⟩, hm_r⟩
  rw [hsp_c, hsp_s1] at hrsp_r hm_r; rw [hsp_s2] at hm_r
  refine embed_slice pre AsmB.sqr_mont_nohw post _ _ ?_
  refine step_lea_disp rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  have hrc_own := retcell_to_owned (ra := ra_inner) (a := sp - 160#64)
    (R := Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆ P_out res ⋆ sv ⋆ RetCell ra sp ⋆
          Owned 8 (sp - 56#64))
    (by dsimp only [R_inner] at hm_r; ecancel using hm_r)
  kret (restore6_and_ret_spec (lbl := ".Lsqrq_epilogue") (t0 := t) (ra := ra)
      (R := Owned 8 (sp - 160#64) ⋆ Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆
            Owned 8 (sp - 56#64) ⋆ P_out res))
    ⟨by dsimp only [UInt64.toBitVec_ofBitVec]; rw [hrsp_r, hsp_back],
     hdf_r.trans hdf_c,
     by ecancel using hrc_own⟩
  rintro s_end ⟨hrsp', hdf', hsaved', hm'⟩
  refine ⟨rfl, res, hcan, hfp, hfm, hrsp', hdf', hsaved', ?_⟩
  rw [reserve160_eq]
  ecancel using hm'

theorem ecp_nistz384_sqr_mont_nohw_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.sqr_mont_nohw) ++ post)]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_sqr_montq" ∈ Kraken.Program.labels ((pre ++ AsmB.sqr_mont_nohw) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_sqr_montq" =
      ((pre ++ AsmB.sqr_mont_nohw) ++ post).toExecutable.labels.label? "__ecp_nistz384_sqr_montq")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.sqr_mont_nohw) ++ post) ra'
        (fun t => InternalCC.Call a
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
              LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_sqr_montq" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.sqr_mont_nohw) ++ post) ra
      (fun t => a.Canonical ∧
        SysV.Call 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_sqr_mont_nohw" (sqr_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, -, hdf, hmem⟩
  exact sqr_mont_nohw_core (R_a := _) ha hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, ha', hreg, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi] at hm'; ecancel⟩)
        (hcallee ra' (Limbs6At t.regs.rsi.toBitVec a ⋆ R ⋆ R') s ⟨ha', hreg, by rw [hdi]; ecancel⟩))
    hdf hmem (fun _ _ => by ecancel)

theorem ecp_nistz384_sqr_mont_nohw_inplace_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.sqr_mont_nohw) ++ post)]
    (a : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_sqr_montq" ∈ Kraken.Program.labels ((pre ++ AsmB.sqr_mont_nohw) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_sqr_montq" =
      ((pre ++ AsmB.sqr_mont_nohw) ++ post).toExecutable.labels.label? "__ecp_nistz384_sqr_montq")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.sqr_mont_nohw) ++ post) ra'
        (fun t => InternalCC.Call a
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
              LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_sqr_montq" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.sqr_mont_nohw) ++ post) ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_sqr_mont_nohw" (sqr_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, heq, -, hdf, hmem⟩
  exact sqr_mont_nohw_core (R_a := _) ha hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, ha', hreg, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfp, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha', hreg, by rw [hdi]; ecancel⟩))
    hdf hmem (fun _ _ => by rw [← heq]; ecancel)

end P384.FieldSqrMontNohw
