import P384.SqrMontADXSq
import P384.MontSysV
import P384.MontEpilogue
import P384.MontRed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.SqrMontADXSq

namespace P384.FieldSqrMontADX

private theorem sl_len : AsmB.sqr_montx.tail.length = 261 := rfl
private def p3ldProg : Program := [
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
private theorem sl_p3ld : (AsmB.sqr_montx.tail.drop 126).take 10 = p3ldProg := rfl
private theorem p3ld_len : p3ldProg.length = 10 := rfl
private theorem sl_red0 : (AsmB.sqr_montx.tail.drop 136).take 14 = montRedAdxProg .r14 .r15 .r8 .r9 .rbx := rfl
private theorem sl_red1 : (AsmB.sqr_montx.tail.drop 150).take 14 = montRedAdxProg .r15 .r8 .r9 .r10 .rbx := rfl
private theorem sl_red2 : (AsmB.sqr_montx.tail.drop 164).take 14 = montRedAdxProg .r8 .r9 .r10 .r11 .rbx := rfl
private theorem sl_red3 : (AsmB.sqr_montx.tail.drop 178).take 14 = montRedAdxProg .r9 .r10 .r11 .r12 .rbx := rfl
private theorem sl_red4 : (AsmB.sqr_montx.tail.drop 192).take 14 = montRedAdxProg .r10 .r11 .r12 .r13 .rbx := rfl
private theorem sl_red5 : (AsmB.sqr_montx.tail.drop 206).take 14 = montRedAdxProg .r11 .r12 .r13 .rsi .rbx := rfl
private theorem sl_mov80 : AsmB.sqr_montx.tail[220] = .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 80⟩)))) := rfl
private theorem wrap_push6 : (AsmB.sqr_mont_adx.drop 1).take 6 = push6CalleeSavedProg := rfl
private theorem wrap_rest6 : AsmB.sqr_mont_adx.drop 17 = restore6AndRetProg ".Lsqrx_epilogue" := rfl

private theorem step_p3ldProg {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : p3ldProg.IsInfixAt prog k)
    {s : MachineData} {wLo wHi : Limbs6} {P : DataMem → Prop} {post : @Post MachineState}
    (hmem_lo : s.dmem =⋆ Limbs6At (s.regs.rsp.toBitVec + 8#64) wLo ⋆ (Limbs6At (s.regs.rsp.toBitVec + 56#64) wHi ⋆ P))
    (hmem_hi : s.dmem =⋆ Limbs6At (s.regs.rsp.toBitVec + 56#64) wHi ⋆ (Limbs6At (s.regs.rsp.toBitVec + 8#64) wLo ⋆ P))
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags),
      regs'.get64 .r14 = wLo.l0 → regs'.get64 .r15 = wLo.l1 → regs'.get64 .r8 = wLo.l2 →
      regs'.get64 .r9 = wLo.l3 → regs'.get64 .r10 = wLo.l4 → regs'.get64 .r11 = wLo.l5 →
      regs'.get64 .r12 = wHi.l0 → regs'.get64 .r13 = wHi.l1 → regs'.get64 .rsi = wHi.l2 →
      regs'.get64 .rbx = 0#64 →
      regs'.get64 .rsp = s.regs.rsp.toBitVec →
      regs'.get64 .rdi = s.regs.rdi.toBitVec →
      regs'.get64 .rbp = s.regs.rbp.toBitVec →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 10)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hl1 : s.regs.rsp.toBitVec + 8#64 + 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hl2 : s.regs.rsp.toBitVec + 8#64 + 16#64 = s.regs.rsp.toBitVec + 24#64 := by rw [BitVec.add_assoc]; rfl
  have hl3 : s.regs.rsp.toBitVec + 8#64 + 24#64 = s.regs.rsp.toBitVec + 32#64 := by rw [BitVec.add_assoc]; rfl
  have hl4 : s.regs.rsp.toBitVec + 8#64 + 32#64 = s.regs.rsp.toBitVec + 40#64 := by rw [BitVec.add_assoc]; rfl
  have hl5 : s.regs.rsp.toBitVec + 8#64 + 40#64 = s.regs.rsp.toBitVec + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hh1 : s.regs.rsp.toBitVec + 56#64 + 8#64 = s.regs.rsp.toBitVec + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hh2 : s.regs.rsp.toBitVec + 56#64 + 16#64 = s.regs.rsp.toBitVec + 72#64 := by rw [BitVec.add_assoc]; rfl
  rw [show k = k + 0 from rfl]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (i := 0) (by rw [p3ld_len]; decide) rfl) (val := wLo.l0)
    (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p0 hmem_lo) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (i := 1) (by rw [p3ld_len]; decide) rfl) (val := wLo.l1)
    (by dsimp only [Reg64s.get64]; rw [norm_off16, ← hl1]; exact limbs6_p1 hmem_lo) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (i := 2) (by rw [p3ld_len]; decide) rfl) (val := wLo.l2)
    (by dsimp only [Reg64s.get64]; rw [norm_off24, ← hl2]; exact limbs6_p2 hmem_lo) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (i := 3) (by rw [p3ld_len]; decide) rfl) (val := wLo.l3)
    (by dsimp only [Reg64s.get64]; rw [norm_off32, ← hl3]; exact limbs6_p3 hmem_lo) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (i := 4) (by rw [p3ld_len]; decide) rfl) (val := wLo.l4)
    (by dsimp only [Reg64s.get64]; rw [norm_off40, ← hl4]; exact limbs6_p4 hmem_lo) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (i := 5) (by rw [p3ld_len]; decide) rfl) (val := wLo.l5)
    (by dsimp only [Reg64s.get64]; rw [norm_off48, ← hl5]; exact limbs6_p5 hmem_lo) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (i := 6) (by rw [p3ld_len]; decide) rfl) (val := wHi.l0)
    (by dsimp only [Reg64s.get64]; rw [norm_off56]; exact limbs6_p0 hmem_hi) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (i := 7) (by rw [p3ld_len]; decide) rfl) (val := wHi.l1)
    (by dsimp only [Reg64s.get64]; rw [norm_off64, ← hh1]; exact limbs6_p1 hmem_hi) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (i := 8) (by rw [p3ld_len]; decide) rfl) (val := wHi.l2)
    (by dsimp only [Reg64s.get64]; rw [norm_off72, ← hh2]; exact limbs6_p2 hmem_hi) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_xorl_self (List.IsInfixAt.getElem?_eq hk (i := 9) (by rw [p3ld_len]; decide) rfl) ?_
  intro st0 _ _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  exact hcont _ st0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem sqr_adx_reduce12 {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmB.sqr_montx.tail.IsInfixAt prog k)
    {s : MachineData} {T : ℕ}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64}
    {old : Limbs6} {lpoly ra : Int64} {P R_poly R_write : DataMem → Prop}
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hT : T < p * 2 ^ 384)
    (hTw : (w0.toNat : ℤ) + 2 ^ 64 * (w1.toNat : ℤ) + 2 ^ 128 * (w2.toNat : ℤ) +
        2 ^ 192 * (w3.toNat : ℤ) + 2 ^ 256 * (w4.toNat : ℤ) + 2 ^ 320 * (w5.toNat : ℤ) +
        2 ^ 384 * (w6.toNat : ℤ) + 2 ^ 448 * (w7.toNat : ℤ) + 2 ^ 512 * (w8.toNat : ℤ) +
        2 ^ 576 * (w9.toNat : ℤ) + 2 ^ 640 * (w10.toNat : ℤ) + 2 ^ 704 * (w11.toNat : ℤ) = (T : ℤ))
    (hmem : s.dmem =⋆ Word64At (s.regs.rsp.toBitVec + 8#64) w0 ⋆ Word64At (s.regs.rsp.toBitVec + 16#64) w1 ⋆
      Word64At (s.regs.rsp.toBitVec + 24#64) w2 ⋆ Word64At (s.regs.rsp.toBitVec + 32#64) w3 ⋆
      Word64At (s.regs.rsp.toBitVec + 40#64) w4 ⋆ Word64At (s.regs.rsp.toBitVec + 48#64) w5 ⋆
      Word64At (s.regs.rsp.toBitVec + 56#64) w6 ⋆ Word64At (s.regs.rsp.toBitVec + 64#64) w7 ⋆
      Word64At (s.regs.rsp.toBitVec + 72#64) w8 ⋆ Word64At (s.regs.rsp.toBitVec + 80#64) w9 ⋆
      Word64At (s.regs.rsp.toBitVec + 88#64) w10 ⋆ Word64At (s.regs.rsp.toBitVec + 96#64) w11 ⋆ P)
    (hp_poly : ∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
    (hp_write : ∀ m0, P m0 → m0 =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      Limbs6At s.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = (T : Fp) * (R_inv_p : Fp) ∧
          RegLimbs st.data.regs = res ∧
          st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
          st.data.regs.rdi = s.regs.rdi ∧
          st.data.regs.rbp = s.regs.rbp ∧
          st.data.df = s.df ∧
          st.data.zmms = s.zmms ∧
          st.data.dmem =⋆ Owned 48 (s.regs.rsp.toBitVec + 8#64) ⋆
            Owned 48 (s.regs.rsp.toBitVec + 56#64) ⋆
            RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R_write)
      ⟨s, prog.toExecutable.addrOf (k + 126)⟩ := by
  set sp := s.regs.rsp.toBitVec
  let wLo : Limbs6 := ⟨w0, w1, w2, w3, w4, w5⟩
  let wHi : Limbs6 := ⟨w6, w7, w8, w9, w10, w11⟩
  have hl1 : sp + 8#64 + 8#64 = sp + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hl2 : sp + 8#64 + 16#64 = sp + 24#64 := by rw [BitVec.add_assoc]; rfl
  have hl3 : sp + 8#64 + 24#64 = sp + 32#64 := by rw [BitVec.add_assoc]; rfl
  have hl4 : sp + 8#64 + 32#64 = sp + 40#64 := by rw [BitVec.add_assoc]; rfl
  have hl5 : sp + 8#64 + 40#64 = sp + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hh1 : sp + 56#64 + 8#64 = sp + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hh2 : sp + 56#64 + 16#64 = sp + 72#64 := by rw [BitVec.add_assoc]; rfl
  have hh3 : sp + 56#64 + 24#64 = sp + 80#64 := by rw [BitVec.add_assoc]; rfl
  have hh4 : sp + 56#64 + 32#64 = sp + 88#64 := by rw [BitVec.add_assoc]; rfl
  have hh5 : sp + 56#64 + 40#64 = sp + 96#64 := by rw [BitVec.add_assoc]; rfl
  have hmem_lh : s.dmem =⋆ (Limbs6At (sp + 8#64) wLo ⋆ Limbs6At (sp + 56#64) wHi) ⋆ P := by
    dsimp only [Limbs6At, wLo, wHi]; rw [hl1, hl2, hl3, hl4, hl5, hh1, hh2, hh3, hh4, hh5]
    exact sep_mp (by sep_ac) hmem
  have hmem_lo : s.dmem =⋆ Limbs6At (sp + 8#64) wLo ⋆ (Limbs6At (sp + 56#64) wHi ⋆ P) :=
    sep_mp (by sep_ac) hmem_lh
  have hmem_hi : s.dmem =⋆ Limbs6At (sp + 56#64) wHi ⋆ (Limbs6At (sp + 8#64) wLo ⋆ P) :=
    sep_mp (by sep_ac) hmem_lh
  have hkld : p3ldProg.IsInfixAt prog (k + 126) :=
    isInfixAt_slice (m := 126) (len := 10) (by rw [sl_len]; omega) sl_p3ld hk
  refine step_p3ldProg hkld hmem_lo hmem_hi ?_
  intro g0 st0 hg0_14 hg0_15 hg0_8 hg0_9 hg0_10 hg0_11 hg0_12 hg0_13 hg0_si hg0_bx hg0_sp hg0_di hg0_bp
  dsimp only [wLo, wHi] at hg0_14 hg0_15 hg0_8 hg0_9 hg0_10 hg0_11 hg0_12 hg0_13 hg0_si
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mont_red_adx (isInfixAt_slice (m := 136) (len := 14) (by rw [sl_len]; omega) sl_red0 hk)
    (by decide) (b_in := false) hg0_bx ?_
  intro q0 sq0 a1 a2 a3 d0 _ hq0_14 hq0_15 hq0_8 hq0_9 hq0_bx hfq0 hred0
  rw [hg0_14] at hq0_14; rw [hg0_14, hg0_15, hg0_8, hg0_9] at hred0
  let m0 := w0 + (w0 <<< 32)
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mont_red_adx (isInfixAt_slice (m := 150) (len := 14) (by rw [sl_len]; omega) sl_red1 hk)
    (by decide) (b_in := d0) hq0_bx ?_
  intro q1 sq1 b2 b3 b4 d1 _ hq1_15 hq1_8 hq1_9 hq1_10 hq1_bx hfq1 hred1
  have hq0_10 : q0.get64 .r10 = w4 := by rw [hfq0 .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_10]
  rw [hq0_15] at hq1_15; rw [hq0_15, hq0_8, hq0_9, hq0_10] at hred1
  let m1 := a1 + (a1 <<< 32)
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mont_red_adx (isInfixAt_slice (m := 164) (len := 14) (by rw [sl_len]; omega) sl_red2 hk)
    (by decide) (b_in := d1) hq1_bx ?_
  intro q2 sq2 c3 c4 c5 d2 _ hq2_8 hq2_9 hq2_10 hq2_11 hq2_bx hfq2 hred2
  have hq1_11 : q1.get64 .r11 = w5 := by
    rw [hfq1 .r11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .r11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_11]
  rw [hq1_8] at hq2_8; rw [hq1_8, hq1_9, hq1_10, hq1_11] at hred2
  let m2 := b2 + (b2 <<< 32)
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mont_red_adx (isInfixAt_slice (m := 178) (len := 14) (by rw [sl_len]; omega) sl_red3 hk)
    (by decide) (b_in := d2) hq2_bx ?_
  intro q3 sq3 e4 e5 e6 d3 _ hq3_9 hq3_10 hq3_11 hq3_12 hq3_bx hfq3 hred3
  have hq2_12 : q2.get64 .r12 = w6 := by
    rw [hfq2 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_12]
  rw [hq2_9] at hq3_9; rw [hq2_9, hq2_10, hq2_11, hq2_12] at hred3
  let m3 := c3 + (c3 <<< 32)
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mont_red_adx (isInfixAt_slice (m := 192) (len := 14) (by rw [sl_len]; omega) sl_red4 hk)
    (by decide) (b_in := d3) hq3_bx ?_
  intro q4 sq4 f5 f6 f7 d4 _ hq4_10 hq4_11 hq4_12 hq4_13 hq4_bx hfq4 hred4
  have hq3_13 : q3.get64 .r13 = w7 := by
    rw [hfq3 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq2 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_13]
  rw [hq3_10] at hq4_10; rw [hq3_10, hq3_11, hq3_12, hq3_13] at hred4
  let m4 := e4 + (e4 <<< 32)
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mont_red_adx (isInfixAt_slice (m := 206) (len := 14) (by rw [sl_len]; omega) sl_red5 hk)
    (by decide) (b_in := d4) hq4_bx ?_
  intro q5 sq5 u0 u1 u2 d5 hcf5 hq5_11 hq5_12 hq5_13 hq5_si _ hfq5 hred5
  have hq4_si : q4.get64 .rsi = w8 := by
    rw [hfq4 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq3 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq2 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_si]
  rw [hq4_11] at hq5_11; rw [hq4_11, hq4_12, hq4_13, hq4_si] at hred5
  let m5 := f5 + (f5 <<< 32)
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hq5_sp : q5.get64 .rsp = sp := by
    rw [hfq5 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq4 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq3 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq2 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_sp]
  have hq5_di : q5.get64 .rdi = s.regs.rdi.toBitVec := by
    rw [hfq5 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq4 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq3 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq2 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_di]
  have hq5_bp : q5.get64 .rbp = s.regs.rbp.toBitVec := by
    rw [hfq5 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq4 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq3 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq2 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq1 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfq0 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg0_bp]

  have hp3 := limbs6_p3 hmem_hi
  dsimp only [wHi] at hp3
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (i := 220) (by rw [sl_len]; decide) sl_mov80) (val := w9)
    (R := Word64At (sp + 56#64) w6 ⋆ Word64At (sp + 56#64 + 8#64) w7 ⋆
          Word64At (sp + 56#64 + 16#64) w8 ⋆ Word64At (sp + 56#64 + 32#64) w10 ⋆
          Word64At (sp + 56#64 + 40#64) w11 ⋆ (Limbs6At (sp + 8#64) wLo ⋆ P))
    (by rw [hq5_sp, norm_off80, ← hh3]; exact hp3) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let mVec : Limbs6 := ⟨m0, m1, m2, m3, m4, m5⟩
  let uVec : Limbs6 := ⟨u0, u1, u2, w9, w10, w11⟩
  have hmont : (T : ℤ) + (mVec.toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * ((mVec.toNat : ℤ) + (uVec.toNat : ℤ) - (if d5 then (2 ^ 192 : ℤ) else 0)) := by
    have hite192 : (if d5 then (2 ^ 192 : ℤ) else 0) = 2 ^ 192 * (if d5 then (1 : ℤ) else 0) := by
      cases d5 <;> simp
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hred0
    rw [hite192] at hred5 ⊢
    dsimp only [Limbs6.toNat, mVec, uVec]; push_cast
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
  have hepi : AsmB.sqrMontEpilogue.IsInfixAt prog (k + 221) :=
    isInfixAt_split_drop (m := 221) (by rw [sl_len]; omega) hk
  refine eventually_weaken _ _ _ _ ?_
    (sqr_mont_epilogue_spec hepi
      (s := { regs := q5.set64 .rax w9, zmms := s.zmms, status := sq5, df := s.df, dmem := s.dmem })
      (T := T) (u := uVec) (m := mVec) (old := old) (b_in := d5)
      (lpoly := lpoly) (ra := ra)
      (R_poly := (Limbs6At (sp + 8#64) wLo ⋆ Limbs6At (sp + 56#64) wHi) ⋆ R_poly)
      (R_write := (Limbs6At (sp + 8#64) wLo ⋆ Limbs6At (sp + 56#64) wHi) ⋆ R_write)
      hlpoly hT hm_reg hq5_12 hq5_13 hq5_si rfl hcf5 hmont
      (sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_poly (sep_mp (sep_comm _ _) hmem_lh)))
      (by change s.dmem =⋆ Word64At (q5.get64 .rsp + 88#64) w10 ⋆ _
          have hp4 := limbs6_p4 hmem_hi; dsimp only [wHi] at hp4; rw [hq5_sp, ← hh4]; exact hp4)
      (by change s.dmem =⋆ Word64At (q5.get64 .rsp + 96#64) w11 ⋆ _
          have hp5 := limbs6_p5 hmem_hi; dsimp only [wHi] at hp5; rw [hq5_sp, ← hh5]; exact hp5)
      (by change s.dmem =⋆ RetCell ra (q5.get64 .rsp) ⋆ Limbs6At (q5.get64 .rdi) old ⋆ _
          rw [hq5_sp, hq5_di]
          have hw := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right (fun m0 hm0 =>
            sep_mp (by sep_ac) (hp_write m0 hm0) :
              ∀ m0, P m0 → m0 =⋆ (RetCell ra sp ⋆ Limbs6At s.regs.rdi.toBitVec old) ⋆ R_write) (sep_mp (sep_comm _ _) hmem_lh))
          exact sep_mp (by sep_ac) hw))
  rintro st ⟨hpc, res, hcan, hfp, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  refine ⟨hpc, res, hcan, hfp, hrl, ?_, ?_, ?_, hdf, hzmms, ?_⟩
  · rw [hrsp]; exact congrArg (· + 8#64) hq5_sp
  · exact hrdi.trans (UInt64.eq_of_toBitVec_eq hq5_di)
  · exact hrbp.trans (UInt64.eq_of_toBitVec_eq hq5_bp)
  · change st.data.dmem =⋆ RetCell ra (q5.get64 .rsp) ⋆ Limbs6At (q5.get64 .rdi) res ⋆
      ((Limbs6At (sp + 8#64) wLo ⋆ Limbs6At (sp + 56#64) wHi) ⋆ R_write) at hm
    rw [hq5_sp, hq5_di] at hm
    have hf1 := limbs6_to_owned48 (a := sp + 8#64) (x := wLo)
      (R := Limbs6At (sp + 56#64) wHi ⋆ RetCell ra sp ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R_write)
      (sep_mp (by sep_ac) hm)
    have hf2 := limbs6_to_owned48 (a := sp + 56#64) (x := wHi)
      (R := Owned 48 (sp + 8#64) ⋆ RetCell ra sp ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R_write)
      (sep_mp (by sep_ac) hf1)
    exact sep_mp (by sep_ac) hf2

theorem sqr_montx_body_core {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmB.sqr_montx.tail.IsInfixAt prog k)
    {t : MachineData} {a old : Limbs6} {lpoly ra : Int64}
    {P R_poly R_write : DataMem → Prop}
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hlt : a.toNat * a.toNat < p * 2 ^ 384)
    (hreg : RegLimbs t.regs = a)
    (hmem : t.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
                      Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆ P)
    (hp_poly : ∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
    (hp_write : ∀ m0, P m0 → m0 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          RegLimbs st.data.regs = res ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.regs.rdi = t.regs.rdi ∧
          st.data.regs.rbp = t.regs.rbp ∧
          st.data.df = t.df ∧
          st.data.zmms = t.zmms ∧
          st.data.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
            Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
            RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  set sp := t.regs.rsp.toBitVec
  have hl1 : sp + 8#64 + 8#64 = sp + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hl2 : sp + 8#64 + 16#64 = sp + 24#64 := by rw [BitVec.add_assoc]; rfl
  have hl3 : sp + 8#64 + 24#64 = sp + 32#64 := by rw [BitVec.add_assoc]; rfl
  have hl4 : sp + 8#64 + 32#64 = sp + 40#64 := by rw [BitVec.add_assoc]; rfl
  have hl5 : sp + 8#64 + 40#64 = sp + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hh1 : sp + 56#64 + 8#64 = sp + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hh2 : sp + 56#64 + 16#64 = sp + 72#64 := by rw [BitVec.add_assoc]; rfl
  have hh3 : sp + 56#64 + 24#64 = sp + 80#64 := by rw [BitVec.add_assoc]; rfl
  have hh4 : sp + 56#64 + 32#64 = sp + 88#64 := by rw [BitVec.add_assoc]; rfl
  have hh5 : sp + 56#64 + 40#64 = sp + 96#64 := by rw [BitVec.add_assoc]; rfl
  rw [owned48_eq (sp + 8#64), owned48_eq (sp + 56#64),
      hl1, hl2, hl3, hl4, hl5, hh1, hh2, hh3, hh4, hh5] at hmem
  have hsq : (sqrAdxProg 8).IsInfixAt prog k := by
    rw [sqrAdxProg_field]
    exact isInfixAt_split_take hk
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
  refine sqr_adx_p1_r0 (base := 8) (isInfixAt_split_take hsq) hreg
    (R := Owned 8 (sp + 8#64) ⋆ Owned 8 (sp + 32#64) ⋆ Owned 8 (sp + 40#64) ⋆
          Owned 8 (sp + 48#64) ⋆ Owned 8 (sp + 56#64) ⋆ Owned 8 (sp + 64#64) ⋆
          Owned 8 (sp + 72#64) ⋆ Owned 8 (sp + 80#64) ⋆ Owned 8 (sp + 88#64) ⋆
          Owned 8 (sp + 96#64) ⋆ P)
    (by rw [hn1, hn2]; exact sep_mp (by sep_ac) hmem) ?_
  intro g0 sg0 m0 t1 t2 u2 u3 u4 u5 hr0 hsp0 hdi0 hbp0 hu2 hu3 hu4 hu5 hm0 heq0
  rw [hn1, hn2] at hm0
  refine sqr_adx_p1_r1 (base := 8) (isInfixAt_slice (m := 13) (len := 19) (by rw [sqrAdxProg_len]; decide) rfl hsq) hr0 hu2 hu3 hu4 hu5
    (R := Owned 8 (sp + 8#64) ⋆ Word64At (sp + 16#64) t1 ⋆ Word64At (sp + 24#64) t2 ⋆
          Owned 8 (sp + 48#64) ⋆ Owned 8 (sp + 56#64) ⋆ Owned 8 (sp + 64#64) ⋆
          Owned 8 (sp + 72#64) ⋆ Owned 8 (sp + 80#64) ⋆ Owned 8 (sp + 88#64) ⋆
          Owned 8 (sp + 96#64) ⋆ P)
    (by rw [hsp0, hn3, hn4]; exact sep_mp (by sep_ac) hm0) ?_
  intro g1 sg1 m1 t3 t4 v4 v5 v6 hr1 hsp1 hdi1 hbp1 hv4 hv5 hv6 hm1 heq1
  rw [hsp0] at hsp1 hm1; rw [hdi0] at hdi1; rw [hbp0] at hbp1
  rw [hn3, hn4] at hm1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine sqr_adx_p1_r2 (base := 8) (isInfixAt_slice (m := 32) (len := 16) (by rw [sqrAdxProg_len]; decide) rfl hsq) hr1 hv4 hv5 hv6
    (R := Owned 8 (sp + 8#64) ⋆ Word64At (sp + 16#64) t1 ⋆ Word64At (sp + 24#64) t2 ⋆
          Word64At (sp + 32#64) t3 ⋆ Word64At (sp + 40#64) t4 ⋆ Owned 8 (sp + 64#64) ⋆
          Owned 8 (sp + 72#64) ⋆ Owned 8 (sp + 80#64) ⋆ Owned 8 (sp + 88#64) ⋆
          Owned 8 (sp + 96#64) ⋆ P)
    (by rw [hsp1, hn5, hn6]; exact sep_mp (by sep_ac) hm1) ?_
  intro g2 sg2 m2 t5 t6 q6 q7 hr2 hsp2 hdi2 hbp2 hq6 hq7 hm2 heq2
  rw [hsp1] at hsp2 hm2; rw [hdi1] at hdi2; rw [hbp1] at hbp2
  rw [hn5, hn6] at hm2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine sqr_adx_p1_r34 (base := 8)
    (isInfixAt_slice (m := 48) (len := 13) (by rw [sqrAdxProg_len]; decide) rfl hsq)
    (by rw [Nat.add_assoc]; exact isInfixAt_slice (m := 61) (len := 7) (by rw [sqrAdxProg_len]; decide) rfl hsq)
    hr2 hq6 hq7
    (R := Owned 8 (sp + 8#64) ⋆ Word64At (sp + 16#64) t1 ⋆ Word64At (sp + 24#64) t2 ⋆
          Word64At (sp + 32#64) t3 ⋆ Word64At (sp + 40#64) t4 ⋆ Word64At (sp + 48#64) t5 ⋆
          Word64At (sp + 56#64) t6 ⋆ Owned 8 (sp + 96#64) ⋆ P)
    (by rw [hsp2, hn7, hn8, hn9, hn10]; exact sep_mp (by sep_ac) hm2) ?_
  intro g3 sg3 m3 t7 t8 t9 t10 hr3 hsp3 hdi3 hbp3 hm3 heq34
  rw [hsp2] at hsp3 hm3; rw [hdi2] at hdi3; rw [hbp2] at hbp3
  rw [hn7, hn8, hn9, hn10] at hm3
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hupper : 2 ^ 64 * ((t1.toNat : ℤ) + 2 ^ 64 * (t2.toNat : ℤ) + 2 ^ 128 * (t3.toNat : ℤ) +
      2 ^ 192 * (t4.toNat : ℤ) + 2 ^ 256 * (t5.toNat : ℤ) + 2 ^ 320 * (t6.toNat : ℤ) +
      2 ^ 384 * (t7.toNat : ℤ) + 2 ^ 448 * (t8.toNat : ℤ) + 2 ^ 512 * (t9.toNat : ℤ) +
      2 ^ 576 * (t10.toNat : ℤ)) =
    (a.l0.toNat : ℤ) * (2 ^ 64 * (a.l1.toNat : ℤ) + 2 ^ 128 * (a.l2.toNat : ℤ) +
      2 ^ 192 * (a.l3.toNat : ℤ) + 2 ^ 256 * (a.l4.toNat : ℤ) + 2 ^ 320 * (a.l5.toNat : ℤ)) +
    2 ^ 64 * (a.l1.toNat : ℤ) * (2 ^ 128 * (a.l2.toNat : ℤ) + 2 ^ 192 * (a.l3.toNat : ℤ) +
      2 ^ 256 * (a.l4.toNat : ℤ) + 2 ^ 320 * (a.l5.toNat : ℤ)) +
    2 ^ 128 * (a.l2.toNat : ℤ) * (2 ^ 192 * (a.l3.toNat : ℤ) + 2 ^ 256 * (a.l4.toNat : ℤ) +
      2 ^ 320 * (a.l5.toNat : ℤ)) +
    2 ^ 192 * (a.l3.toNat : ℤ) * (2 ^ 256 * (a.l4.toNat : ℤ) + 2 ^ 320 * (a.l5.toNat : ℤ)) +
    2 ^ 256 * (a.l4.toNat : ℤ) * (2 ^ 320 * (a.l5.toNat : ℤ)) := by
    linear_combination 2 ^ 64 * heq0 + 2 ^ 192 * heq1 + 2 ^ 320 * heq2 + 2 ^ 448 * heq34
  refine sqr_adx_phase2 (base := 8) hsq hr3 (R := P)
    (by rw [hsp3, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11]; exact sep_mp (by sep_ac) hm3) hupper ?_
  intro g4 sg4 m4 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 hsp4 hdi4 hbp4 hm4 hsq
  rw [hsp3] at hsp4 hm4; rw [hdi3] at hdi4; rw [hbp3] at hbp4
  rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11] at hm4
  refine eventually_weaken _ _ _ _ ?_
    (sqr_adx_reduce12 hk hlpoly hlt hsq (old := old) (ra := ra) (P := P)
      (R_poly := R_poly) (R_write := R_write)
      (by rw [hsp4]; exact hm4) hp_poly (by rw [hsp4, hdi4]; exact hp_write))
  rintro st ⟨hpc, res, hcan, hfp, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  have hfm := mul_canonical_toFpMont hfp
  rw [hsp4] at hrsp hm; rw [hdi4] at hrdi hm; rw [hbp4] at hrbp
  exact ⟨hpc, res, hcan, hfm.1, hfm.2, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩

theorem sqr_montx_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmB.sqr_montx.IsInfixAt prog k)
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "__ecp_nistz384_sqr_montx" ra
      (fun t => a.Canonical ∧ RegLimbs t.regs = a ∧
        t.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
          Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
          LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rdi = t.regs.rdi ∧ st.regs.rbp = t.regs.rbp ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
          Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
          LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hreg, hmem⟩
  refine step_label_infix (AsmB.sqr_montx_head ▸ hk) ?_
  intro htail
  refine eventually_weaken _ _ _ _ ?_
    (sqr_montx_body_core htail hlpoly (mul_lt_p_mul_R ha ha) hreg (old := old) (ra := ra)
      (P := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ R)
      (sep_mp (by sep_ac) hmem) (fun _ h => sep_mp (by sep_ac) h) (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfp, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hfm, hrl, hrsp, hrdi, hrbp, hdf, hzmms, sep_mp (by sep_ac) hm⟩

private theorem sqr_mont_adx_core {prog : Program} [WellFormedLayout prog] {k kc : Nat}
    (hk : AsmB.sqr_mont_adx.IsInfixAt prog k)
    (hkc : AsmB.sqr_montx.IsInfixAt prog kc)
    {t : MachineData} {a old : Limbs6} {lpoly ra : Int64}
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    {P R_poly R_a R_write : DataMem → Prop}
    (hlt : a.toNat * a.toNat < p * 2 ^ 384)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 160 t.regs.rsp.toBitVec ⋆ P))
    (hp_poly : ∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
    (hp_a : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a)
    (hp_write : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.df = false ∧
          SysV.SavedRegs t st.data ∧
          st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
            (Reserve 160 t.regs.rsp.toBitVec ⋆ (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)))
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  set sp := t.regs.rsp.toBitVec
  have hres_split : t.dmem =⋆ Owned 48 (sp - 48#64) ⋆
      (RetCell ra sp ⋆ Owned 8 (sp - 160#64) ⋆ Owned 48 (sp - 152#64) ⋆
       Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ P) := by
    rw [reserve160_eq] at hmem; exact sep_mp (by sep_ac) hmem
  rw [show k = k + 0 from rfl]
  refine step_label (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_push6_callee_saved (isInfixAt_slice (m := 1) (len := 6) (by decide) wrap_push6 hk)
    hres_split ?_
  intro m_p hm_p; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sub_ri_add (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_label (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  have hm_p_s : m_p =⋆ (sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 160#64) ⋆ Owned 48 (sp - 152#64) ⋆
       Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64)) ⋆ P :=
    sep_mp (by dsimp only [sp, sv]; sep_ac) hm_p
  have hm_p_a : m_p =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
      (sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 160#64) ⋆ Owned 48 (sp - 152#64) ⋆
       Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ R_a) :=
    sep_mp (by sep_ac) (sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_a (sep_mp (sep_comm _ _) hm_p_s)))
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (val := a.l0)
    (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 hm_p_a) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (val := a.l1)
    (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 hm_p_a) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (val := a.l2)
    (by dsimp only [Reg64s.get64]; rw [norm_off16]; exact limbs6_p2 hm_p_a) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (val := a.l3)
    (by dsimp only [Reg64s.get64]; rw [norm_off24]; exact limbs6_p3 hm_p_a) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (val := a.l4)
    (by dsimp only [Reg64s.get64]; rw [norm_off32]; exact limbs6_p4 hm_p_a) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (val := a.l5)
    (by dsimp only [Reg64s.get64]; rw [norm_off40]; exact limbs6_p5 hm_p_a) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  have hsp152 : sp - 48#64 - ((96 : Int64) + 8).toBitVec = sp - 152#64 := by rw [show ((96 : Int64) + 8).toBitVec = 104#64 from rfl]; bv_omega
  have hsp160 : sp - 152#64 - 8#64 = sp - 160#64 := by bv_omega
  have hsp_s1 : sp - 160#64 + 8#64 = sp - 152#64 := by bv_omega
  have hsp_s2 : sp - 160#64 + 56#64 = sp - 104#64 := by bv_omega
  have hsp_back : sp - 152#64 + (152 : Int64).toBitVec = sp := by rw [show (152 : Int64).toBitVec = 152#64 from rfl]; bv_omega
  rcases Owned.elim (n := 8) (a := sp - 160#64)
    (R := sv ⋆ RetCell ra sp ⋆ Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆
          Owned 8 (sp - 56#64) ⋆ P)
    (sep_mp (by sep_ac) hm_p_s) with ⟨bra, hlra, hbra⟩
  refine step_call_lbl (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (Kraken.label?_of_infix hkc (i := 0) (by decide) rfl)
    (by dsimp only [Reg64s.get64]; rw [hsp152, hsp160]; exact hbra) hlra ?_
  dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]
  rw [hsp152, hsp160]
  have hm_c := storeInt_bytes hbra hlra (v := (prog.toExecutable.addrOf (k + 15 + 1)).toBitVec)
  generalize Mem.storeInt m_p (sp - 160#64) 8 (prog.toExecutable.addrOf (k + 15 + 1)).toBitVec.toInt = m_c at hm_c ⊢
  refine step_label_infix (AsmB.sqr_montx_head ▸ hkc) ?_
  intro hctail
  let P' := RetCell (prog.toExecutable.addrOf (k + 15 + 1)) (sp - 160#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ P
  refine eventually_trans _ _ _ _
    (sqr_montx_body_core hctail hlpoly hlt (a := a) (old := old)
      (ra := prog.toExecutable.addrOf (k + 15 + 1)) (P := P')
      (R_poly := RetCell (prog.toExecutable.addrOf (k + 15 + 1)) (sp - 160#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ R_poly)
      (R_write := sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ R_write)
      rfl
      (by dsimp only [UInt64.toBitVec_ofBitVec]; rw [hsp_s1, hsp_s2]
          exact sep_mp (by dsimp only [P', RetCell, Word64At]; sep_ac) hm_c)
      (fun _ h => sep_mp (by sep_ac) (sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_poly (sep_mp (sep_comm (RetCell (prog.toExecutable.addrOf (k + 15 + 1)) (sp - 160#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)) _) h))))
      (fun _ h => sep_mp (by sep_ac) (sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_write (sep_mp (sep_comm (RetCell (prog.toExecutable.addrOf (k + 15 + 1)) (sp - 160#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)) _) h))))) ?_
  rintro ⟨s_ret, pc_ret⟩ ⟨hpc, res, hcan, hfp, hfm, _, hrsp_r, _, _, hdf_r, _, hm_r⟩
  dsimp only [UInt64.toBitVec_ofBitVec] at hpc hrsp_r hdf_r hm_r
  rw [hpc, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hsp_s1] at hrsp_r hm_r; rw [hsp_s2] at hm_r
  refine step_lea_disp (List.IsInfixAt.getElem?_eq hk (i := 16) (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  have hrc_own := retcell_to_owned (ra := prog.toExecutable.addrOf (k + 15 + 1)) (a := sp - 160#64)
    (R := Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ sv ⋆
          RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ R_write)
    (sep_mp (by sep_ac) hm_r)
  refine eventually_weaken _ _ _ _ ?_
    (step_restore6_and_ret (t0 := t) (ra := ra)
      (isInfixAt_split_drop (m := 17) (by decide) hk |> fun h => wrap_rest6 ▸ h)
      (R := Owned 8 (sp - 160#64) ⋆ Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆
            Owned 8 (sp - 56#64) ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      (by dsimp only [UInt64.toBitVec_ofBitVec]; rw [hrsp_r, hsp_back])
      (hdf_r.trans hdf)
      (sep_mp (by dsimp only [sv]; sep_ac) hrc_own))
  rintro st ⟨hpc', hrsp', hdf', hsaved', hm'⟩
  refine ⟨hpc', res, hcan, hfp, hfm, hrsp', hdf', hsaved', ?_⟩
  rw [reserve160_eq]
  exact sep_mp (by sep_ac) hm'

theorem ecp_nistz384_sqr_mont_adx_spec {prog : Program} [WellFormedLayout prog] {k kc : Nat}
    (hk : AsmB.sqr_mont_adx.IsInfixAt prog k)
    (hkc : AsmB.sqr_montx.IsInfixAt prog kc)
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "ecp_nistz384_sqr_mont_adx" ra
      (fun t => a.Canonical ∧
        SysV.Call 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (sqr_mont_adx_core hk hkc hlpoly (mul_lt_p_mul_R ha ha) hdf hmem
      (R_poly := Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_a := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h) (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfp, hfm, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfp, hfm, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_sqr_mont_adx_inplace_spec {prog : Program} [WellFormedLayout prog] {k kc : Nat}
    (hk : AsmB.sqr_mont_adx.IsInfixAt prog k)
    (hkc : AsmB.sqr_montx.IsInfixAt prog kc)
    (a : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "ecp_nistz384_sqr_mont_adx" ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, heq, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (sqr_mont_adx_core hk hkc hlpoly (mul_lt_p_mul_R ha ha) hdf hmem (old := a)
      (R_poly := Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_a := LpolyAt lpoly.toBitVec ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => by rw [← heq]; exact sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfp, hfm, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfp, hfm, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

end P384.FieldSqrMontADX
