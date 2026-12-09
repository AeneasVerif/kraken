import P384.AsmC
import P384.OrdRed
import P384.OrdEpilogue
import P384.OrdMulAcc
import P384.SepAc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.OrdSpec
open P384.OrdInstrRules
open P384.OrdRed
open P384.OrdEpilogue
open P384.OrdMulAcc

namespace P384.OrdMulMontADX

private def row0AdxProg : Program := [
  .instr (.regular .W64 .W64 (.mulx (.low .r9  .W64) (.low .r8  .W64) (.mem ⟨some (.reg .rsi), none, .int64 0⟩))),
  .instr (.regular .W64 .W64 (.mulx (.low .r10 .W64) (.low .rax .W64) (.mem ⟨some (.reg .rsi), none, .int64 8⟩))),
  .instr (.regular .W64 .W64 (.add  (.reg (.low .r9  .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.mulx (.low .r11 .W64) (.low .rax .W64) (.mem ⟨some (.reg .rsi), none, .int64 16⟩))),
  .instr (.regular .W64 .W64 (.adc  (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.mulx (.low .r12 .W64) (.low .rax .W64) (.mem ⟨some (.reg .rsi), none, .int64 24⟩))),
  .instr (.regular .W64 .W64 (.adc  (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.mulx (.low .r13 .W64) (.low .rax .W64) (.mem ⟨some (.reg .rsi), none, .int64 32⟩))),
  .instr (.regular .W64 .W64 (.adc  (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.mulx (.low .r14 .W64) (.low .rax .W64) (.mem ⟨some (.reg .rsi), none, .int64 40⟩))),
  .instr (.regular .W64 .W64 (.adc  (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.adc  (.reg (.low .r14 .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.xor  (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r15 .W64)))))
]

private theorem sl_len   : AsmC.ord_mul_mont_adx.length = 286 := rfl
private theorem sl_lbl0  : AsmC.ord_mul_mont_adx[0] = .label "ecp_nistz384_ord_mul_mont_adx" := rfl
private theorem sl_push6 : (AsmC.ord_mul_mont_adx.drop 1).take 6 = push6CalleeSavedProg := rfl
private theorem sl_lbl7  : AsmC.ord_mul_mont_adx[7] = .label ".Lord_mulx_body" := rfl
private theorem sl_i8    : AsmC.ord_mul_mont_adx[8] = .instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rdx .W64))))) := rfl
private theorem sl_i9    : AsmC.ord_mul_mont_adx[9] = .instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem ⟨some (.reg .rbp), none, .int64 0⟩)))) := rfl
private theorem sl_row0  : (AsmC.ord_mul_mont_adx.drop 10).take 13 = row0AdxProg := rfl
private theorem sl_red0  : (AsmC.ord_mul_mont_adx.drop 23).take 19  = ordRedAdxProg .r8  .r9  .r10 .r11 .r12 .r13 .r14 .r15 := rfl
private theorem sl_row1  : (AsmC.ord_mul_mont_adx.drop 42).take 23  = ordMulAccAdxProg 8  .r9  .r10 .r11 .r12 .r13 .r14 .r15 .r8  := rfl
private theorem sl_red1  : (AsmC.ord_mul_mont_adx.drop 65).take 19  = ordRedAdxProg .r9  .r10 .r11 .r12 .r13 .r14 .r15 .r8  := rfl
private theorem sl_row2  : (AsmC.ord_mul_mont_adx.drop 84).take 23  = ordMulAccAdxProg 16 .r10 .r11 .r12 .r13 .r14 .r15 .r8  .r9  := rfl
private theorem sl_red2  : (AsmC.ord_mul_mont_adx.drop 107).take 19 = ordRedAdxProg .r10 .r11 .r12 .r13 .r14 .r15 .r8  .r9  := rfl
private theorem sl_row3  : (AsmC.ord_mul_mont_adx.drop 126).take 23 = ordMulAccAdxProg 24 .r11 .r12 .r13 .r14 .r15 .r8  .r9  .r10 := rfl
private theorem sl_red3  : (AsmC.ord_mul_mont_adx.drop 149).take 19 = ordRedAdxProg .r11 .r12 .r13 .r14 .r15 .r8  .r9  .r10 := rfl
private theorem sl_row4  : (AsmC.ord_mul_mont_adx.drop 168).take 23 = ordMulAccAdxProg 32 .r12 .r13 .r14 .r15 .r8  .r9  .r10 .r11 := rfl
private theorem sl_red4  : (AsmC.ord_mul_mont_adx.drop 191).take 19 = ordRedAdxProg .r12 .r13 .r14 .r15 .r8  .r9  .r10 .r11 := rfl
private theorem sl_row5  : (AsmC.ord_mul_mont_adx.drop 210).take 23 = ordMulAccAdxProg 40 .r13 .r14 .r15 .r8  .r9  .r10 .r11 .r12 := rfl
private theorem sl_red5  : (AsmC.ord_mul_mont_adx.drop 233).take 19 = ordRedAdxProg .r13 .r14 .r15 .r8  .r9  .r10 .r11 .r12 := rfl
private theorem sl_reduc : (AsmC.ord_mul_mont_adx.drop 252).take 19 = ordReduceProg := rfl
private theorem sl_store : (AsmC.ord_mul_mont_adx.drop 271).take 6  = store6RdiProg := rfl
private theorem sl_rest6 : (AsmC.ord_mul_mont_adx.drop 277).take 9  = restore6RspAndRetProg ".Lord_mulx_epilogue" := rfl

private theorem step_row0_adx {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : row0AdxProg.IsInfixAt prog k)
    {s : MachineData} {a : Limbs6} {b0 : BitVec 64} {Ra : DataMem → Prop}
    {post : @Post MachineState}
    (hrdx : s.regs.rdx.toBitVec = b0)
    (ha_mem : s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ Ra)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (x0 y1 y2 y3 y4 y5 y6 : BitVec 64),
      regs'.get64 .r8 = x0 → regs'.get64 .r9 = y1 → regs'.get64 .r10 = y2 →
      regs'.get64 .r11 = y3 → regs'.get64 .r12 = y4 → regs'.get64 .r13 = y5 →
      regs'.get64 .r14 = y6 → regs'.get64 .r15 = 0#64 →
      regs'.get64 .rdi = s.regs.rdi.toBitVec →
      regs'.get64 .rsi = s.regs.rsi.toBitVec →
      regs'.get64 .rbp = s.regs.rbp.toBitVec →
      regs'.get64 .rsp = s.regs.rsp.toBitVec →
      (x0.toNat : ℤ) + 2 ^ 64 * (y1.toNat : ℤ) + 2 ^ 128 * (y2.toNat : ℤ) +
          2 ^ 192 * (y3.toNat : ℤ) + 2 ^ 256 * (y4.toNat : ℤ) +
          2 ^ 320 * (y5.toNat : ℤ) + 2 ^ 384 * (y6.toNat : ℤ) +
          2 ^ 448 * ((0#64 : BitVec 64).toNat : ℤ) =
        (a.toNat : ℤ) * (b0.toNat : ℤ) →
      x0.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat +
        2 ^ 256 * y4.toNat + 2 ^ 320 * y5.toNat + 2 ^ 384 * y6.toNat +
        2 ^ 448 * (0#64 : BitVec 64).toNat < 2 ^ 448 + 2 ^ 384 →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 13)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hlen : row0AdxProg.length = 13 := rfl
  rw [show k = k + 0 from rfl]
  refine step_mulxq_rm (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 ha_mem) ?_
  intro p0l p0h hm0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm0 ⊢
  refine step_mulxq_rm (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 ha_mem) ?_
  intro p1l p1h hm1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm1 ⊢
  refine step_add_rr (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) ?_
  intro y1 c1 st1 hst1 hy1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hy1 ⊢
  refine step_mulxq_rm (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_off16]; exact limbs6_p2 ha_mem) ?_
  intro p2l p2h hm2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm2 ⊢
  refine step_adc_rr (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) ?_
  intro y2 c2 st2 hst2 hy2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hy2 ⊢
  refine step_mulxq_rm (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_off24]; exact limbs6_p3 ha_mem) ?_
  intro p3l p3h hm3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm3 ⊢
  refine step_adc_rr (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) ?_
  intro y3 c3 st3 hst3 hy3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hy3 ⊢
  refine step_mulxq_rm (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_off32]; exact limbs6_p4 ha_mem) ?_
  intro p4l p4h hm4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm4 ⊢
  refine step_adc_rr (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) ?_
  intro y4 c4 st4 hst4 hy4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hy4 ⊢
  refine step_mulxq_rm (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_off40]; exact limbs6_p5 ha_mem) ?_
  intro p5l p5h hm5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hm5 ⊢
  refine step_adc_rr (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) ?_
  intro y5 c5 st5 hst5 hy5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hy5 ⊢
  refine step_adc_ri0 (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) ?_
  intro y6 c6 st6 hst6 hy6; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hy6 ⊢
  refine step_xor_self (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) ?_
  intro st7 _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  rw [hrdx] at hm0 hm1 hm2 hm3 hm4 hm5
  rw [hst1] at hy2; rw [hst2] at hy3; rw [hst3] at hy4; rw [hst4] at hy5; rw [hst5] at hy6
  rw [ite_pow64 c1] at hy1; rw [ite_pow64 c2] at hy2; rw [ite_pow64 c3] at hy3
  rw [ite_pow64 c4] at hy4; rw [ite_pow64 c5] at hy5; rw [ite_pow64 c6] at hy6
  let outNat : ℕ :=
    p0l.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat +
    2 ^ 256 * y4.toNat + 2 ^ 320 * y5.toNat + 2 ^ 384 * y6.toNat
  have htele : (outNat : ℤ) + (if c6 then ((2 ^ 448 : ℕ) : ℤ) else 0) =
      ((a.toNat * b0.toNat : ℕ) : ℤ) := by
    have hc6' : (if c6 then ((2 ^ 448 : ℕ) : ℤ) else 0) =
        2 ^ 448 * (if c6 then (1 : ℤ) else 0) := by cases c6 <;> simp
    rw [hc6']; dsimp only [outNat, Limbs6.toNat]; push_cast
    linear_combination
      hm0 + 2 ^ 64 * hm1 + 2 ^ 128 * hm2 + 2 ^ 192 * hm3 + 2 ^ 256 * hm4 + 2 ^ 320 * hm5 +
      2 ^ 64 * hy1 + 2 ^ 128 * hy2 + 2 ^ 192 * hy3 + 2 ^ 256 * hy4 + 2 ^ 320 * hy5 + 2 ^ 384 * hy6
  have hlt448 : a.toNat * b0.toNat < 2 ^ 448 := by
    have := ord_mul_add_lt (k := 384) (acc := 0) (by positivity) b0.isLt a.toNat_lt
    rw [Nat.zero_add, Nat.mul_comm] at this; exact this
  have hclean := ord_no_ov1 htele hlt448
  refine hcont _ st7 p0l y1 y2 y3 y4 y5 y6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
  · dsimp only [outNat] at hclean; push_cast at hclean
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, mul_zero, add_zero]
    exact hclean
  · have hnat : outNat = a.toNat * b0.toNat := by exact_mod_cast hclean
    dsimp only [outNat] at hnat
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero]
    omega

private theorem step_ord_mul_round_adx {prog : Program} [WellFormedLayout prog] {k : Nat} {off_b : Int64}
    {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    (hred_p : (ordRedAdxProg rx r1 r2 r3 r4 r5 r6 r7).IsInfixAt prog k)
    (hrow_p : (ordMulAccAdxProg off_b r1 r2 r3 r4 r5 r6 r7 rx).IsInfixAt prog (k + 19))
    (hn_red : ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup)
    (hn_row : ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, r1, r2, r3, r4, r5, r6, r7, rx] : List Reg64).Nodup)
    (h_sp_ok : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rsp ≠ r)
    (h_di_ok : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rdi ≠ r)
    (h_si_ok : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rsi ≠ r)
    (h_bp_ok : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rbp ≠ r)
    {s : MachineData} {a : Limbs6} {bj : BitVec 64}
    {x y1 y2 y3 y4 y5 y6 y7 sp a_ptr b_ptr r_ptr : BitVec 64}
    {lordc lordk : Int64} {Rc Rk Ra Rb : DataMem → Prop}
    {post : @Post MachineState}
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk)
    (hmem_c : s.dmem =⋆ LordCAt lordc.toBitVec ⋆ Rc)
    (hmem_k : s.dmem =⋆ LordKAt lordk.toBitVec ⋆ Rk)
    (hmem_a : s.dmem =⋆ Limbs6At a_ptr a ⋆ Ra)
    (hmem_b : s.dmem =⋆ Word64At (b_ptr + off_b.toBitVec) bj ⋆ Rb)
    (hs_rx : s.regs.get64 rx = x) (hs_r1 : s.regs.get64 r1 = y1)
    (hs_r2 : s.regs.get64 r2 = y2) (hs_r3 : s.regs.get64 r3 = y3)
    (hs_r4 : s.regs.get64 r4 = y4) (hs_r5 : s.regs.get64 r5 = y5)
    (hs_r6 : s.regs.get64 r6 = y6) (hs_r7 : s.regs.get64 r7 = y7)
    (hs_sp : s.regs.get64 .rsp = sp) (hs_si : s.regs.get64 .rsi = a_ptr)
    (hs_bp : s.regs.get64 .rbp = b_ptr) (hs_di : s.regs.get64 .rdi = r_ptr)
    (hA_lt : x.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat +
      2 ^ 256 * y4.toNat + 2 ^ 320 * y5.toNat + 2 ^ 384 * y6.toNat +
      2 ^ 448 * y7.toNat < 2 ^ 448 + 2 ^ 384)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64),
      regs'.get64 r1 = w0 → regs'.get64 r2 = w1 → regs'.get64 r3 = w2 → regs'.get64 r4 = w3 →
      regs'.get64 r5 = w4 → regs'.get64 r6 = w5 → regs'.get64 r7 = w6 → regs'.get64 rx = w7 →
      regs'.get64 .rsp = sp → regs'.get64 .rsi = a_ptr →
      regs'.get64 .rbp = b_ptr → regs'.get64 .rdi = r_ptr →
      2 ^ 64 * ((w0.toNat : ℤ) + 2 ^ 64 * (w1.toNat : ℤ) + 2 ^ 128 * (w2.toNat : ℤ) +
          2 ^ 192 * (w3.toNat : ℤ) + 2 ^ 256 * (w4.toNat : ℤ) +
          2 ^ 320 * (w5.toNat : ℤ) + 2 ^ 384 * (w6.toNat : ℤ) + 2 ^ 448 * (w7.toNat : ℤ)) =
        (x.toNat : ℤ) + 2 ^ 64 * (y1.toNat : ℤ) + 2 ^ 128 * (y2.toNat : ℤ) +
          2 ^ 192 * (y3.toNat : ℤ) + 2 ^ 256 * (y4.toNat : ℤ) +
          2 ^ 320 * (y5.toNat : ℤ) + 2 ^ 384 * (y6.toNat : ℤ) + 2 ^ 448 * (y7.toNat : ℤ) +
          ((x * nK_bv).toNat : ℤ) * (n : ℤ) + 2 ^ 64 * ((a.toNat : ℤ) * (bj.toNat : ℤ)) →
      w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
        2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * w6.toNat +
        2 ^ 448 * w7.toNat < 2 ^ 448 + 2 ^ 384 →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 42)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hA_eq : x.toNat + 2 ^ 64 *
      (y1.toNat + 2 ^ 64 * y2.toNat + 2 ^ 128 * y3.toNat + 2 ^ 192 * y4.toNat +
        2 ^ 256 * y5.toNat + 2 ^ 320 * y6.toNat + 2 ^ 384 * y7.toNat) =
      x.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat +
        2 ^ 256 * y4.toNat + 2 ^ 320 * y5.toNat + 2 ^ 384 * y6.toNat + 2 ^ 448 * y7.toNat := by
    ring
  have hrb : x.toNat + 2 ^ 64 *
      (y1.toNat + 2 ^ 64 * y2.toNat + 2 ^ 128 * y3.toNat + 2 ^ 192 * y4.toNat +
        2 ^ 256 * y5.toNat + 2 ^ 320 * y6.toNat + 2 ^ 384 * y7.toNat) +
      (x * nK_bv).toNat * n < 2 ^ 512 := by
    rw [hA_eq]
    have h1 := ord_red_bound_mul (x * nK_bv) hA_lt
    have h2 : (2 * 2 ^ 448 : ℕ) < 2 ^ 512 := by norm_num
    omega
  refine step_ord_red_adx hred_p hn_red hlordc hlordk hmem_c hmem_k
    (by rw [hs_rx, hs_r1, hs_r2, hs_r3, hs_r4, hs_r5, hs_r6, hs_r7]; exact hrb) ?_
  intro q sq u1 u2 u3 u4 u5 u6 u7 hq_rx hq_1 hq_2 hq_3 hq_4 hq_5 hq_6 hq_7 hfq hred
  rw [hs_rx, hs_r1, hs_r2, hs_r3, hs_r4, hs_r5, hs_r6, hs_r7] at hred
  have hq_sp : q.get64 .rsp = sp :=
    (hfq .rsp (by decide) (by decide) (by decide) (by decide)
      (h_sp_ok _ (by simp)) (h_sp_ok _ (by simp)) (h_sp_ok _ (by simp)) (h_sp_ok _ (by simp))
      (h_sp_ok _ (by simp)) (h_sp_ok _ (by simp)) (h_sp_ok _ (by simp)) (h_sp_ok _ (by simp))).trans hs_sp
  have hq_si : q.get64 .rsi = a_ptr :=
    (hfq .rsi (by decide) (by decide) (by decide) (by decide)
      (h_si_ok _ (by simp)) (h_si_ok _ (by simp)) (h_si_ok _ (by simp)) (h_si_ok _ (by simp))
      (h_si_ok _ (by simp)) (h_si_ok _ (by simp)) (h_si_ok _ (by simp)) (h_si_ok _ (by simp))).trans hs_si
  have hq_bp : q.get64 .rbp = b_ptr :=
    (hfq .rbp (by decide) (by decide) (by decide) (by decide)
      (h_bp_ok _ (by simp)) (h_bp_ok _ (by simp)) (h_bp_ok _ (by simp)) (h_bp_ok _ (by simp))
      (h_bp_ok _ (by simp)) (h_bp_ok _ (by simp)) (h_bp_ok _ (by simp)) (h_bp_ok _ (by simp))).trans hs_bp
  have hq_di : q.get64 .rdi = r_ptr :=
    (hfq .rdi (by decide) (by decide) (by decide) (by decide)
      (h_di_ok _ (by simp)) (h_di_ok _ (by simp)) (h_di_ok _ (by simp)) (h_di_ok _ (by simp))
      (h_di_ok _ (by simp)) (h_di_ok _ (by simp)) (h_di_ok _ (by simp)) (h_di_ok _ (by simp))).trans hs_di
  have hS'_lt : u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
      2 ^ 256 * u5.toNat + 2 ^ 320 * u6.toNat + 2 ^ 384 * u7.toNat < 2 * 2 ^ 384 :=
    ord_red_out_lt_2R (x * nK_bv) hA_lt (by push_cast; linear_combination hred)
  refine step_ord_mulacc_adx hrow_p hn_row (a := a) (bj := bj)
    hq_rx
    (by rw [hq_1, hq_2, hq_3, hq_4, hq_5, hq_6, hq_7]; exact hS'_lt)
    (by rw [hq_si]; exact hmem_a)
    (by rw [hq_bp]; exact hmem_b) ?_
  intro g sg w0 w1 w2 w3 w4 w5 w6 w7 hg_1 hg_2 hg_3 hg_4 hg_5 hg_6 hg_7 hg_rx hfg hrow
  rw [hq_1, hq_2, hq_3, hq_4, hq_5, hq_6, hq_7] at hrow
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hcont g sg w0 w1 w2 w3 w4 w5 w6 w7 hg_1 hg_2 hg_3 hg_4 hg_5 hg_6 hg_7 hg_rx
    ((hfg .rsp (by decide) (by decide) (by decide) (by decide)
      (h_sp_ok _ (by simp)) (h_sp_ok _ (by simp)) (h_sp_ok _ (by simp)) (h_sp_ok _ (by simp))
      (h_sp_ok _ (by simp)) (h_sp_ok _ (by simp)) (h_sp_ok _ (by simp)) (h_sp_ok _ (by simp))).trans hq_sp)
    ((hfg .rsi (by decide) (by decide) (by decide) (by decide)
      (h_si_ok _ (by simp)) (h_si_ok _ (by simp)) (h_si_ok _ (by simp)) (h_si_ok _ (by simp))
      (h_si_ok _ (by simp)) (h_si_ok _ (by simp)) (h_si_ok _ (by simp)) (h_si_ok _ (by simp))).trans hq_si)
    ((hfg .rbp (by decide) (by decide) (by decide) (by decide)
      (h_bp_ok _ (by simp)) (h_bp_ok _ (by simp)) (h_bp_ok _ (by simp)) (h_bp_ok _ (by simp))
      (h_bp_ok _ (by simp)) (h_bp_ok _ (by simp)) (h_bp_ok _ (by simp)) (h_bp_ok _ (by simp))).trans hq_bp)
    ((hfg .rdi (by decide) (by decide) (by decide) (by decide)
      (h_di_ok _ (by simp)) (h_di_ok _ (by simp)) (h_di_ok _ (by simp)) (h_di_ok _ (by simp))
      (h_di_ok _ (by simp)) (h_di_ok _ (by simp)) (h_di_ok _ (by simp)) (h_di_ok _ (by simp))).trans hq_di)
    (by linear_combination hred + 2 ^ 64 * hrow)
    (by have hnat : w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
            2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * w6.toNat + 2 ^ 448 * w7.toNat =
            (u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
              2 ^ 256 * u5.toNat + 2 ^ 320 * u6.toNat + 2 ^ 384 * u7.toNat) + a.toNat * bj.toNat := by
          exact_mod_cast hrow
        rw [hnat]; exact ord_mulacc7_bound a bj hS'_lt)

theorem ord_mul_mont_adx_core {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmC.ord_mul_mont_adx.IsInfixAt prog k)
    {t : MachineData} {a b old : Limbs6} {lord lordc lordk ra : Int64}
    {P R_ord R_c R_k R_a R_b R_write : DataMem → Prop}
    (hlord  : prog.toExecutable.labels.label? ".Lord"  = some lord)
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk)
    (hlt : a.toNat * b.toNat < n * 2 ^ 384)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 48 t.regs.rsp.toBitVec ⋆ P))
    (hp_ord   : ∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord)
    (hp_c     : ∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c)
    (hp_k     : ∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k)
    (hp_a     : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a)
    (hp_b     : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R_b)
    (hp_write : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.CanonicalOrd ∧
          res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
          res.toFqMont = a.toFqMont * b.toFqMont ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.df = false ∧
          SysV.SavedRegs t st.data ∧
          st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
            Reserve 48 t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  let sp := t.regs.rsp.toBitVec
  rw [reserve48_eq] at hmem
  rw [show k = k + 0 from rfl]

  refine step_label (List.IsInfixAt.getElem?_eq hk (by rw [sl_len]; omega) sl_lbl0) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_push6_callee_saved
    (isInfixAt_slice (m := 1) (len := 6) (by rw [sl_len]; omega) sl_push6 hk)
    (R := RetCell ra sp ⋆ P)
    (sep_mp (by dsimp only [sp]; sep_ac) hmem) ?_
  intro m_p hm_p
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  have hmp_sp : m_p =⋆ (sv ⋆ RetCell ra sp) ⋆ P := sep_mp (by dsimp only [sv, sp]; sep_ac) hm_p
  have hm_ord := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_ord (sep_mp (sep_comm _ _) hmp_sp))
  have hm_c   := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_c (sep_mp (sep_comm _ _) hmp_sp))
  have hm_k   := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_k (sep_mp (sep_comm _ _) hmp_sp))
  have hm_a   := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_a (sep_mp (sep_comm _ _) hmp_sp))
  have hm_b   := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_b (sep_mp (sep_comm _ _) hmp_sp))

  refine step_label (List.IsInfixAt.getElem?_eq hk (by rw [sl_len]; omega) sl_lbl7) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by rw [sl_len]; omega) sl_i8) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]

  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by rw [sl_len]; omega) sl_i9) (val := b.l0)
    (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 hm_b) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]

  refine step_row0_adx
    (isInfixAt_slice (m := 10) (len := 13) (by rw [sl_len]; omega) sl_row0 hk)
    rfl hm_a ?_
  intro g0 s0 x0 y01 y02 y03 y04 y05 y06
    hg0_8 hg0_9 hg0_10 hg0_11 hg0_12 hg0_13 hg0_14 hg0_15 hg0_di hg0_si hg0_bp hg0_sp hrow0 hlt0
  rw [Nat.add_assoc]; dsimp only [UInt64.toBitVec_ofBitVec, Nat.reduceAdd] at hg0_sp hg0_bp hg0_si hg0_di ⊢

  refine step_ord_mul_round_adx
    (isInfixAt_slice (m := 23) (len := 19) (by rw [sl_len]; omega) sl_red0 hk)
    (by rw [Nat.add_assoc]; exact isInfixAt_slice (m := 42) (len := 23) (by rw [sl_len]; omega) sl_row1 hk)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlordc hlordk hm_c hm_k hm_a (by rw [norm_off8]; exact limbs6_p1 hm_b)
    hg0_8 hg0_9 hg0_10 hg0_11 hg0_12 hg0_13 hg0_14 hg0_15 hg0_sp hg0_si hg0_bp hg0_di hlt0 ?_
  intro g1 s1 x1 y11 y12 y13 y14 y15 y16 y17
    hg1_9 hg1_10 hg1_11 hg1_12 hg1_13 hg1_14 hg1_15 hg1_8 hg1_sp hg1_si hg1_bp hg1_di hr0 hlt1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_ord_mul_round_adx
    (isInfixAt_slice (m := 65) (len := 19) (by rw [sl_len]; omega) sl_red1 hk)
    (by rw [Nat.add_assoc]; exact isInfixAt_slice (m := 84) (len := 23) (by rw [sl_len]; omega) sl_row2 hk)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlordc hlordk hm_c hm_k hm_a (by rw [norm_off16]; exact limbs6_p2 hm_b)
    hg1_9 hg1_10 hg1_11 hg1_12 hg1_13 hg1_14 hg1_15 hg1_8 hg1_sp hg1_si hg1_bp hg1_di hlt1 ?_
  intro g2 s2 x2 y21 y22 y23 y24 y25 y26 y27
    hg2_10 hg2_11 hg2_12 hg2_13 hg2_14 hg2_15 hg2_8 hg2_9 hg2_sp hg2_si hg2_bp hg2_di hr1 hlt2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_ord_mul_round_adx
    (isInfixAt_slice (m := 107) (len := 19) (by rw [sl_len]; omega) sl_red2 hk)
    (by rw [Nat.add_assoc]; exact isInfixAt_slice (m := 126) (len := 23) (by rw [sl_len]; omega) sl_row3 hk)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlordc hlordk hm_c hm_k hm_a (by rw [norm_off24]; exact limbs6_p3 hm_b)
    hg2_10 hg2_11 hg2_12 hg2_13 hg2_14 hg2_15 hg2_8 hg2_9 hg2_sp hg2_si hg2_bp hg2_di hlt2 ?_
  intro g3 s3 x3 y31 y32 y33 y34 y35 y36 y37
    hg3_11 hg3_12 hg3_13 hg3_14 hg3_15 hg3_8 hg3_9 hg3_10 hg3_sp hg3_si hg3_bp hg3_di hr2 hlt3
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_ord_mul_round_adx
    (isInfixAt_slice (m := 149) (len := 19) (by rw [sl_len]; omega) sl_red3 hk)
    (by rw [Nat.add_assoc]; exact isInfixAt_slice (m := 168) (len := 23) (by rw [sl_len]; omega) sl_row4 hk)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlordc hlordk hm_c hm_k hm_a (by rw [norm_off32]; exact limbs6_p4 hm_b)
    hg3_11 hg3_12 hg3_13 hg3_14 hg3_15 hg3_8 hg3_9 hg3_10 hg3_sp hg3_si hg3_bp hg3_di hlt3 ?_
  intro g4 s4 x4 y41 y42 y43 y44 y45 y46 y47
    hg4_12 hg4_13 hg4_14 hg4_15 hg4_8 hg4_9 hg4_10 hg4_11 hg4_sp hg4_si hg4_bp hg4_di hr3 hlt4
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_ord_mul_round_adx
    (isInfixAt_slice (m := 191) (len := 19) (by rw [sl_len]; omega) sl_red4 hk)
    (by rw [Nat.add_assoc]; exact isInfixAt_slice (m := 210) (len := 23) (by rw [sl_len]; omega) sl_row5 hk)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hlordc hlordk hm_c hm_k hm_a (by rw [norm_off40]; exact limbs6_p5 hm_b)
    hg4_12 hg4_13 hg4_14 hg4_15 hg4_8 hg4_9 hg4_10 hg4_11 hg4_sp hg4_si hg4_bp hg4_di hlt4 ?_
  intro g5 s5 x5 y51 y52 y53 y54 y55 y56 y57
    hg5_13 hg5_14 hg5_15 hg5_8 hg5_9 hg5_10 hg5_11 hg5_12 hg5_sp hg5_si hg5_bp hg5_di hr4 hlt5
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  have hrb5 : x5.toNat + 2 ^ 64 *
      (y51.toNat + 2 ^ 64 * y52.toNat + 2 ^ 128 * y53.toNat + 2 ^ 192 * y54.toNat +
        2 ^ 256 * y55.toNat + 2 ^ 320 * y56.toNat + 2 ^ 384 * y57.toNat) +
      (x5 * nK_bv).toNat * n < 2 ^ 512 := by
    have heq : x5.toNat + 2 ^ 64 *
        (y51.toNat + 2 ^ 64 * y52.toNat + 2 ^ 128 * y53.toNat + 2 ^ 192 * y54.toNat +
          2 ^ 256 * y55.toNat + 2 ^ 320 * y56.toNat + 2 ^ 384 * y57.toNat) =
        x5.toNat + 2 ^ 64 * y51.toNat + 2 ^ 128 * y52.toNat + 2 ^ 192 * y53.toNat +
          2 ^ 256 * y54.toNat + 2 ^ 320 * y55.toNat + 2 ^ 384 * y56.toNat + 2 ^ 448 * y57.toNat := by ring
    rw [heq]
    have h1 := ord_red_bound_mul (x5 * nK_bv) hlt5
    have h2 : (2 * 2 ^ 448 : ℕ) < 2 ^ 512 := by norm_num
    omega
  refine step_ord_red_adx
    (isInfixAt_slice (m := 233) (len := 19) (by rw [sl_len]; omega) sl_red5 hk)
    (by decide) hlordc hlordk hm_c hm_k
    (by rw [hg5_13, hg5_14, hg5_15, hg5_8, hg5_9, hg5_10, hg5_11, hg5_12]; exact hrb5) ?_
  intro g6 s6 f0 f1 f2 f3 f4 f5 f6 _ hg6_14 hg6_15 hg6_8 hg6_9 hg6_10 hg6_11 hg6_12 hfg6 hr5
  rw [hg5_13, hg5_14, hg5_15, hg5_8, hg5_9, hg5_10, hg5_11, hg5_12] at hr5
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hg6_sp : g6.rsp.toBitVec = sp - 48#64 :=
    (hfg6 .rsp (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hg5_sp
  have hg6_di : g6.rdi.toBitVec = t.regs.rdi.toBitVec :=
    (hfg6 .rdi (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hg5_di
  let u : Limbs6 := ⟨f0, f1, f2, f3, f4, f5⟩
  let mLimbs : Limbs6 := ⟨x0 * nK_bv, x1 * nK_bv, x2 * nK_bv, x3 * nK_bv, x4 * nK_bv, x5 * nK_bv⟩
  have hmont : 2 ^ 384 * ((u.toNat + 2 ^ 384 * f6.toNat : ℕ) : ℤ) =
      ((a.toNat * b.toNat : ℕ) : ℤ) + (mLimbs.toNat : ℤ) * (n : ℤ) := by
    generalize a.toNat = an at hrow0 hr0 hr1 hr2 hr3 hr4 ⊢
    dsimp only [u, mLimbs, Limbs6.toNat]; push_cast
    linear_combination
      hrow0 + hr0 + 2 ^ 64 * hr1 + 2 ^ 128 * hr2 + 2 ^ 192 * hr3 + 2 ^ 256 * hr4 + 2 ^ 320 * hr5
  have hS6_lt : u.toNat + 2 ^ 384 * f6.toNat < 2 * n :=
    ord_final_lt_two_n hlt mLimbs.toNat_lt hmont

  refine step_ord_reduce
    (isInfixAt_slice (m := 252) (len := 19) (by rw [sl_len]; omega) sl_reduc hk)
    (u := u) (u6 := f6) hlord
    (by dsimp only [RegLimbs, u]; rw [show g6.r14.toBitVec = f0 from hg6_14,
          show g6.r15.toBitVec = f1 from hg6_15, show g6.r8.toBitVec = f2 from hg6_8,
          show g6.r9.toBitVec = f3 from hg6_9, show g6.r10.toBitVec = f4 from hg6_10,
          show g6.r11.toBitVec = f5 from hg6_11])
    hg6_12 hS6_lt hm_ord ?_
  intro res borrow g7 s7 hcan hres_nat hrl7 hg7_di _ hg7_sp
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_store6_rdi
    (isInfixAt_slice (m := 271) (len := 6) (by rw [sl_len]; omega) sl_store hk)
    (old := old) (F := (sv ⋆ RetCell ra sp) ⋆ R_write)
    (by rw [hg7_di, hg6_di]; exact sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_write (sep_mp (sep_comm _ _) hmp_sp))) ?_
  intro m_out hm_out
  rw [hg7_di, hg6_di, hrl7] at hm_out
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine eventually_weaken _ _ _ _ ?_
    (step_restore6_rsp_and_ret
      (isInfixAt_slice (m := 277) (len := 9) (by rw [sl_len]; omega) sl_rest6 hk)
      (t0 := t) (ra := ra)
      (R := Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      (by rw [hg7_sp, hg6_sp]) hdf
      (sep_mp (by dsimp only [sv, sp]; sep_ac) hm_out))
  rintro st ⟨hpc', hrsp', hdf', hsaved', hm'⟩
  have ⟨hfq, hfqm⟩ := ord_canonical_toFqMont (ord_mont_toFq hmont hres_nat)
  rw [reserve48_eq]
  exact ⟨hpc', res, hcan, hfq, hfqm, hrsp', hdf', hsaved', sep_mp (by sep_ac) hm'⟩

theorem ecp_nistz384_ord_mul_mont_adx_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmC.ord_mul_mont_adx.IsInfixAt prog k)
    (a b old : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : prog.toExecutable.labels.label? ".Lord"  = some lord)
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk) :
    CallSpec prog "ecp_nistz384_ord_mul_mont_adx" ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (ord_mul_mont_adx_core hk hlord hlordc hlordk (ord_mul_lt_n_mul_R ha hb) hdf hmem
      (R_ord := LordCAt lordc.toBitVec ⋆ LordKAt lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆
        Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_c := LordAt lord.toBitVec ⋆ LordKAt lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆
        Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_k := LordAt lord.toBitVec ⋆ LordCAt lordc.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆
        Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_a := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_b := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfq, hfm, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfq, hfm, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_ord_mul_mont_adx_inplace_a_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmC.ord_mul_mont_adx.IsInfixAt prog k)
    (a b : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : prog.toExecutable.labels.label? ".Lord"  = some lord)
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk) :
    CallSpec prog "ecp_nistz384_ord_mul_mont_adx" ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, heq, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (ord_mul_mont_adx_core hk hlord hlordc hlordk (ord_mul_lt_n_mul_R ha hb) hdf hmem (old := a)
      (R_ord := LordCAt lordc.toBitVec ⋆ LordKAt lordk.toBitVec ⋆
        Limbs6At t.regs.rdi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R)
      (R_c := LordAt lord.toBitVec ⋆ LordKAt lordk.toBitVec ⋆
        Limbs6At t.regs.rdi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R)
      (R_k := LordAt lord.toBitVec ⋆ LordCAt lordc.toBitVec ⋆
        Limbs6At t.regs.rdi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R)
      (R_a := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rdx.toBitVec b ⋆ R)
      (R_b := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_write := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rdx.toBitVec b ⋆ R)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => by rw [← heq]; exact sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfq, hfm, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfq, hfm, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_ord_mul_mont_adx_inplace_b_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmC.ord_mul_mont_adx.IsInfixAt prog k)
    (a b : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : prog.toExecutable.labels.label? ".Lord"  = some lord)
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk) :
    CallSpec prog "ecp_nistz384_ord_mul_mont_adx" ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, heq, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (ord_mul_mont_adx_core hk hlord hlordc hlordk (ord_mul_lt_n_mul_R ha hb) hdf hmem (old := b)
      (R_ord := LordCAt lordc.toBitVec ⋆ LordKAt lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (R_c := LordAt lord.toBitVec ⋆ LordKAt lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (R_k := LordAt lord.toBitVec ⋆ LordCAt lordc.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (R_a := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (R_b := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ R)
      (R_write := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ R)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => by rw [← heq]; exact sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfq, hfm, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfq, hfm, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_ord_mul_mont_adx_alias_ab_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmC.ord_mul_mont_adx.IsInfixAt prog k)
    (a old : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : prog.toExecutable.labels.label? ".Lord"  = some lord)
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk) :
    CallSpec prog "ecp_nistz384_ord_mul_mont_adx" ra
      (fun t => a.CanonicalOrd ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, heq, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (ord_mul_mont_adx_core hk hlord hlordc hlordk (ord_mul_lt_n_mul_R ha ha) hdf hmem
      (a := a) (b := a) (old := old)
      (R_ord := LordCAt lordc.toBitVec ⋆ LordKAt lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_c := LordAt lord.toBitVec ⋆ LordKAt lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_k := LordAt lord.toBitVec ⋆ LordCAt lordc.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_a := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_b := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ R)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => by rw [← heq]; exact sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfq, hfm, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfq, hfm, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_ord_mul_mont_adx_inplace_ab_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmC.ord_mul_mont_adx.IsInfixAt prog k)
    (a : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : prog.toExecutable.labels.label? ".Lord"  = some lord)
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk) :
    CallSpec prog "ecp_nistz384_ord_mul_mont_adx" ra
      (fun t => a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, h1, h2, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (ord_mul_mont_adx_core hk hlord hlordc hlordk (ord_mul_lt_n_mul_R ha ha) hdf hmem
      (a := a) (b := a) (old := a)
      (R_ord := LordCAt lordc.toBitVec ⋆ LordKAt lordk.toBitVec ⋆
        Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_c := LordAt lord.toBitVec ⋆ LordKAt lordk.toBitVec ⋆
        Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_k := LordAt lord.toBitVec ⋆ LordCAt lordc.toBitVec ⋆
        Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_a := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆ R)
      (R_b := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆ R)
      (R_write := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆ R)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => by rw [← h1]; exact sep_mp (by sep_ac) h)
      (fun _ h => by rw [← h2]; exact sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hfq, hfm, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfq, hfm, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

end P384.OrdMulMontADX
