import Kraken.SeparationTactics
import P384.AsmC
import P384.OrdRed
import P384.OrdEpilogue
import P384.OrdMulAcc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.OrdSpec
open P384.OrdInstrRules
open P384.OrdRed
open P384.OrdEpilogue
open P384.OrdMulAcc

namespace P384.OrdMulMontADX

local macro "reg_frame " hs:ident,+ : tactic => do
  let steps ← hs.getElems.mapM fun h =>
    `(tactic| (first | exact $h | (refine Eq.trans (by apply $h <;> decide) ?_; (repeat rw [get64_set64_ne _ (by decide)]))))
  `(tactic| (
    (repeat rw [get64_set64_ne _ (by decide)])
    $[$steps]*
    try rfl))

local macro "ord_frame " h:ident ok:ident hend:ident : tactic =>
  `(tactic| exact Eq.trans (by apply $h <;> first | decide | exact $ok _ (by simp)) $hend)

local macro "sep_lift " hp:term:max hm:term:max : term =>
  `(sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right $hp (sep_mp (sep_comm _ _) $hm)))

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

private def ordMulRoundAdxProg (off_b : Int64) (rx r1 r2 r3 r4 r5 r6 r7 : Reg64) : Program :=
  ordRedAdxProg rx r1 r2 r3 r4 r5 r6 r7 ++
  ordMulAccAdxProg off_b r1 r2 r3 r4 r5 r6 r7 rx

private theorem row0Adx_spec {L : Labels} [WellFormedLayout row0AdxProg]
    (a : Limbs6) (b0 : BitVec 64) (Ra : DataMem → Prop) :
    FragmentSpec row0AdxProg
      (fun s => s.regs.rdx.toBitVec = b0 ∧ s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ Ra)
      (fun s s' =>
        ∃ (regs' : Reg64s) (st' : StatusFlags) (x0 y1 y2 y3 y4 y5 y6 : BitVec 64),
          s' = { s with regs := regs', status := st' } ∧
          regs'.get64 .r8 = x0 ∧ regs'.get64 .r9 = y1 ∧ regs'.get64 .r10 = y2 ∧
          regs'.get64 .r11 = y3 ∧ regs'.get64 .r12 = y4 ∧ regs'.get64 .r13 = y5 ∧
          regs'.get64 .r14 = y6 ∧ regs'.get64 .r15 = 0#64 ∧
          regs'.get64 .rdi = s.regs.rdi.toBitVec ∧
          regs'.get64 .rsi = s.regs.rsi.toBitVec ∧
          regs'.get64 .rbp = s.regs.rbp.toBitVec ∧
          regs'.get64 .rsp = s.regs.rsp.toBitVec ∧
          (x0.toNat : ℤ) + 2 ^ 64 * (y1.toNat : ℤ) + 2 ^ 128 * (y2.toNat : ℤ) +
              2 ^ 192 * (y3.toNat : ℤ) + 2 ^ 256 * (y4.toNat : ℤ) +
              2 ^ 320 * (y5.toNat : ℤ) + 2 ^ 384 * (y6.toNat : ℤ) +
              2 ^ 448 * ((0#64 : BitVec 64).toNat : ℤ) =
            (a.toNat : ℤ) * (b0.toNat : ℤ) ∧
          x0.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat +
            2 ^ 256 * y4.toNat + 2 ^ 320 * y5.toNat + 2 ^ 384 * y6.toNat +
            2 ^ 448 * (0#64 : BitVec 64).toNat < 2 ^ 448 + 2 ^ 384) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hrdx, ha_mem⟩ => by
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 ha_mem) ?_
    intro p0l p0h hm0; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm0 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 ha_mem) ?_
    intro p1l p1h hm1; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1 ⊢
    refine step_add_rr rfl ?_
    intro y1 c1 st1 hst1 hy1; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hy1 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off16]; exact limbs6_p2 ha_mem) ?_
    intro p2l p2h hm2; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2 ⊢
    refine step_adc_rr rfl ?_
    intro y2 c2 st2 hst2 hy2; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hy2 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off24]; exact limbs6_p3 ha_mem) ?_
    intro p3l p3h hm3; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm3 ⊢
    refine step_adc_rr rfl ?_
    intro y3 c3 st3 hst3 hy3; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hy3 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off32]; exact limbs6_p4 ha_mem) ?_
    intro p4l p4h hm4; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm4 ⊢
    refine step_adc_rr rfl ?_
    intro y4 c4 st4 hst4 hy4; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hy4 ⊢
    refine step_mulxq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off40]; exact limbs6_p5 ha_mem) ?_
    intro p5l p5h hm5; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm5 ⊢
    refine step_adc_rr rfl ?_
    intro y5 c5 st5 hst5 hy5; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hy5 ⊢
    refine step_adc_ri0 rfl ?_
    intro y6 c6 st6 hst6 hy6; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hy6 ⊢
    refine step_xor_self rfl ?_
    intro st7 _; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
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
    refine Eventually.done _ ⟨rfl, _, st7, p0l, y1, y2, y3, y4, y5, y6, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · dsimp only [outNat] at hclean; push_cast at hclean
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, mul_zero, add_zero]
      exact hclean
    · have hnat : outNat = a.toNat * b0.toNat := by exact_mod_cast hclean
      dsimp only [outNat] at hnat
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero]
      omega

private theorem ordMulRoundAdx_spec {L : Labels} {off_b : Int64}
    {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    [WellFormedLayout (ordMulRoundAdxProg off_b rx r1 r2 r3 r4 r5 r6 r7)]
    (hn_red : ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup)
    (hn_row : ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, r1, r2, r3, r4, r5, r6, r7, rx] : List Reg64).Nodup)
    (h_sp_ok : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rsp ≠ r)
    (h_di_ok : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rdi ≠ r)
    (h_si_ok : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rsi ≠ r)
    (h_bp_ok : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rbp ≠ r)
    (a : Limbs6) (bj : BitVec 64)
    (x y1 y2 y3 y4 y5 y6 y7 sp a_ptr b_ptr r_ptr : BitVec 64)
    {lordc lordk : Int64} (Rc Rk Ra Rb : DataMem → Prop)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    FragmentSpec (ordMulRoundAdxProg off_b rx r1 r2 r3 r4 r5 r6 r7)
      (fun s =>
        (s.dmem =⋆ LordCAt lordc.toBitVec ⋆ Rc) ∧
        (s.dmem =⋆ LordKAt lordk.toBitVec ⋆ Rk) ∧
        (s.dmem =⋆ Limbs6At a_ptr a ⋆ Ra) ∧
        (s.dmem =⋆ Word64At (b_ptr + off_b.toBitVec) bj ⋆ Rb) ∧
        s.regs.get64 rx = x ∧ s.regs.get64 r1 = y1 ∧
        s.regs.get64 r2 = y2 ∧ s.regs.get64 r3 = y3 ∧
        s.regs.get64 r4 = y4 ∧ s.regs.get64 r5 = y5 ∧
        s.regs.get64 r6 = y6 ∧ s.regs.get64 r7 = y7 ∧
        s.regs.get64 .rsp = sp ∧ s.regs.get64 .rsi = a_ptr ∧
        s.regs.get64 .rbp = b_ptr ∧ s.regs.get64 .rdi = r_ptr ∧
        x.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat +
          2 ^ 256 * y4.toNat + 2 ^ 320 * y5.toNat + 2 ^ 384 * y6.toNat +
          2 ^ 448 * y7.toNat < 2 ^ 448 + 2 ^ 384)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.regs.get64 .rsp = sp ∧ s'.regs.get64 .rsi = a_ptr ∧
        s'.regs.get64 .rbp = b_ptr ∧ s'.regs.get64 .rdi = r_ptr ∧
        2 ^ 64 * (((s'.regs.get64 r1).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 r2).toNat : ℤ) +
            2 ^ 128 * ((s'.regs.get64 r3).toNat : ℤ) + 2 ^ 192 * ((s'.regs.get64 r4).toNat : ℤ) +
            2 ^ 256 * ((s'.regs.get64 r5).toNat : ℤ) + 2 ^ 320 * ((s'.regs.get64 r6).toNat : ℤ) +
            2 ^ 384 * ((s'.regs.get64 r7).toNat : ℤ) + 2 ^ 448 * ((s'.regs.get64 rx).toNat : ℤ)) =
          (x.toNat : ℤ) + 2 ^ 64 * (y1.toNat : ℤ) + 2 ^ 128 * (y2.toNat : ℤ) +
            2 ^ 192 * (y3.toNat : ℤ) + 2 ^ 256 * (y4.toNat : ℤ) +
            2 ^ 320 * (y5.toNat : ℤ) + 2 ^ 384 * (y6.toNat : ℤ) + 2 ^ 448 * (y7.toNat : ℤ) +
            ((x * nK_bv).toNat : ℤ) * (n : ℤ) + 2 ^ 64 * ((a.toNat : ℤ) * (bj.toNat : ℤ)) ∧
        (s'.regs.get64 r1).toNat + 2 ^ 64 * (s'.regs.get64 r2).toNat +
          2 ^ 128 * (s'.regs.get64 r3).toNat + 2 ^ 192 * (s'.regs.get64 r4).toNat +
          2 ^ 256 * (s'.regs.get64 r5).toNat + 2 ^ 320 * (s'.regs.get64 r6).toNat +
          2 ^ 384 * (s'.regs.get64 r7).toNat + 2 ^ 448 * (s'.regs.get64 rx).toNat <
          2 ^ 448 + 2 ^ 384) L :=
  FragmentSpec.of_addrOf_zero fun s
      ⟨hmem_c, hmem_k, hmem_a, hmem_b, hs_rx, hs_r1, hs_r2, hs_r3, hs_r4, hs_r5, hs_r6, hs_r7,
       hs_sp, hs_si, hs_bp, hs_di, hA_lt⟩ => by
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
    kfrag (ordRedAdxProg_spec hn_red (Rc := Rc) (Rk := Rk) hlordc hlordk)
      ⟨hmem_c, hmem_k, by rw [hs_rx, hs_r1, hs_r2, hs_r3, hs_r4, hs_r5, hs_r6, hs_r7]; exact hrb⟩
    rintro _ ⟨q, sq, u1, u2, u3, u4, u5, u6, u7, rfl, hq_rx, hq_1, hq_2, hq_3, hq_4, hq_5, hq_6, hq_7, hfq, hred⟩
    rw [hs_rx, hs_r1, hs_r2, hs_r3, hs_r4, hs_r5, hs_r6, hs_r7] at hred
    have hq_sp : q.get64 .rsp = sp := by ord_frame hfq h_sp_ok hs_sp
    have hq_si : q.get64 .rsi = a_ptr := by ord_frame hfq h_si_ok hs_si
    have hq_bp : q.get64 .rbp = b_ptr := by ord_frame hfq h_bp_ok hs_bp
    have hq_di : q.get64 .rdi = r_ptr := by ord_frame hfq h_di_ok hs_di
    have hS'_lt : u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
        2 ^ 256 * u5.toNat + 2 ^ 320 * u6.toNat + 2 ^ 384 * u7.toNat < 2 * 2 ^ 384 :=
      ord_red_out_lt_2R (x * nK_bv) hA_lt (by push_cast; linear_combination hred)
    kfrag (ordMulAccAdx_spec hn_row a bj Ra Rb)
      ⟨hq_rx, by rw [hq_1, hq_2, hq_3, hq_4, hq_5, hq_6, hq_7]; exact hS'_lt,
       by rw [hq_si]; exact hmem_a, by rw [hq_bp]; exact hmem_b⟩
    intro s' ⟨hm', hdf', hzm', hfg, hrow⟩
    rw [hq_1, hq_2, hq_3, hq_4, hq_5, hq_6, hq_7] at hrow
    refine Eventually.done _ ⟨rfl, hm', hdf', hzm',
      (by ord_frame hfg h_sp_ok hq_sp),
      (by ord_frame hfg h_si_ok hq_si),
      (by ord_frame hfg h_bp_ok hq_bp),
      (by ord_frame hfg h_di_ok hq_di),
      (by linear_combination hred + 2 ^ 64 * hrow),
      (by have hnat : (s'.regs.get64 r1).toNat + 2 ^ 64 * (s'.regs.get64 r2).toNat +
              2 ^ 128 * (s'.regs.get64 r3).toNat + 2 ^ 192 * (s'.regs.get64 r4).toNat +
              2 ^ 256 * (s'.regs.get64 r5).toNat + 2 ^ 320 * (s'.regs.get64 r6).toNat +
              2 ^ 384 * (s'.regs.get64 r7).toNat + 2 ^ 448 * (s'.regs.get64 rx).toNat =
              (u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
                2 ^ 256 * u5.toNat + 2 ^ 320 * u6.toNat + 2 ^ 384 * u7.toNat) + a.toNat * bj.toNat := by
            exact_mod_cast hrow
          rw [hnat]; exact ord_mulacc7_bound a bj hS'_lt)⟩

theorem ord_mul_mont_adx_core (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_adx.tail]
    (a b old : Limbs6) (lord lordc lordk ra : Int64)
    (P R_ord R_c R_k R_a R_b R_write : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk)
    (hlt : a.toNat * b.toNat < n * 2 ^ 384) :
    CallSpec AsmC.ord_mul_mont_adx.tail ra
      (fun t =>
        t.df = false ∧
        (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 48 t.regs.rsp.toBitVec ⋆ P)) ∧
        (∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord) ∧
        (∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c) ∧
        (∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k) ∧
        (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
        (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R_b) ∧
        (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t s =>
        ∃ res : Limbs6,
          res.CanonicalOrd ∧
          res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
          res.toFqMont = a.toFqMont * b.toFqMont ∧
          s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          s.df = false ∧
          SysV.SavedRegs t s ∧
          s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
            Reserve 48 t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) (L := L) := by
  refine CallSpec.of_addrOf_zero fun t ⟨hdf, hmem, hp_ord, hp_c, hp_k, hp_a, hp_b, hp_write⟩ => ?_
  set sp := t.regs.rsp.toBitVec
  rw [reserve48_eq] at hmem
  kfrag (push6_callee_saved_spec (R := RetCell ra sp ⋆ P)) (by ecancel using hmem)
  rintro _ ⟨m_p, rfl, hm_p⟩
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  have hmp_sp : m_p =⋆ (sv ⋆ RetCell ra sp) ⋆ P := by dsimp only [sv, sp]; ecancel using hm_p
  have hm_ord := sep_lift hp_ord hmp_sp
  have hm_c   := sep_lift hp_c hmp_sp
  have hm_k   := sep_lift hp_k hmp_sp
  have hm_a   := sep_lift hp_a hmp_sp
  have hm_b   := sep_lift hp_b hmp_sp
  refine step_label rfl ?_
  refine step_mov_rr rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_mov_rm rfl (val := b.l0)
    (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 hm_b) ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  kfrag (row0Adx_spec a b.l0 _) ⟨rfl, hm_a⟩
  rintro _ ⟨g0, s0, x0, y01, y02, y03, y04, y05, y06, rfl,
    hg0_8, hg0_9, hg0_10, hg0_11, hg0_12, hg0_13, hg0_14, hg0_15, hg0_di, hg0_si, hg0_bp, hg0_sp, hrow0, hlt0⟩
  dsimp only [UInt64.toBitVec_ofBitVec] at hg0_sp hg0_bp hg0_si hg0_di ⊢
  kfrag (ordMulRoundAdx_spec (off_b := 8) (rx := .r8) (r1 := .r9) (r2 := .r10) (r3 := .r11)
      (r4 := .r12) (r5 := .r13) (r6 := .r14) (r7 := .r15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      a b.l1 x0 y01 y02 y03 y04 y05 y06 0#64 (sp - 48#64) t.regs.rsi.toBitVec t.regs.rdx.toBitVec t.regs.rdi.toBitVec
      _ _ _ _ hlordc hlordk)
    ⟨hm_c, hm_k, hm_a, by rw [norm_off8]; exact limbs6_p1 hm_b,
     hg0_8, hg0_9, hg0_10, hg0_11, hg0_12, hg0_13, hg0_14, hg0_15, hg0_sp, hg0_si, hg0_bp, hg0_di, hlt0⟩
  intro g1 ⟨hm1, hdf1, hzm1, hg1_sp, hg1_si, hg1_bp, hg1_di, hr0, hlt1⟩
  set x1 := g1.regs.get64 .r9
  kfrag (ordMulRoundAdx_spec (off_b := 16) (rx := .r9) (r1 := .r10) (r2 := .r11) (r3 := .r12)
      (r4 := .r13) (r5 := .r14) (r6 := .r15) (r7 := .r8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      a b.l2 x1 (g1.regs.get64 .r10) (g1.regs.get64 .r11) (g1.regs.get64 .r12)
      (g1.regs.get64 .r13) (g1.regs.get64 .r14) (g1.regs.get64 .r15) (g1.regs.get64 .r8)
      (sp - 48#64) t.regs.rsi.toBitVec t.regs.rdx.toBitVec t.regs.rdi.toBitVec
      _ _ _ _ hlordc hlordk)
    ⟨by rw [hm1]; exact hm_c, by rw [hm1]; exact hm_k, by rw [hm1]; exact hm_a,
     by rw [hm1, norm_off16]; exact limbs6_p2 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg1_sp, hg1_si, hg1_bp, hg1_di, hlt1⟩
  intro g2 ⟨hm2, hdf2, hzm2, hg2_sp, hg2_si, hg2_bp, hg2_di, hr1, hlt2⟩
  set x2 := g2.regs.get64 .r10
  kfrag (ordMulRoundAdx_spec (off_b := 24) (rx := .r10) (r1 := .r11) (r2 := .r12) (r3 := .r13)
      (r4 := .r14) (r5 := .r15) (r6 := .r8) (r7 := .r9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      a b.l3 x2 (g2.regs.get64 .r11) (g2.regs.get64 .r12) (g2.regs.get64 .r13)
      (g2.regs.get64 .r14) (g2.regs.get64 .r15) (g2.regs.get64 .r8) (g2.regs.get64 .r9)
      (sp - 48#64) t.regs.rsi.toBitVec t.regs.rdx.toBitVec t.regs.rdi.toBitVec
      _ _ _ _ hlordc hlordk)
    ⟨by rw [hm2, hm1]; exact hm_c, by rw [hm2, hm1]; exact hm_k, by rw [hm2, hm1]; exact hm_a,
     by rw [hm2, hm1, norm_off24]; exact limbs6_p3 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg2_sp, hg2_si, hg2_bp, hg2_di, hlt2⟩
  intro g3 ⟨hm3, hdf3, hzm3, hg3_sp, hg3_si, hg3_bp, hg3_di, hr2, hlt3⟩
  set x3 := g3.regs.get64 .r11
  kfrag (ordMulRoundAdx_spec (off_b := 32) (rx := .r11) (r1 := .r12) (r2 := .r13) (r3 := .r14)
      (r4 := .r15) (r5 := .r8) (r6 := .r9) (r7 := .r10)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      a b.l4 x3 (g3.regs.get64 .r12) (g3.regs.get64 .r13) (g3.regs.get64 .r14)
      (g3.regs.get64 .r15) (g3.regs.get64 .r8) (g3.regs.get64 .r9) (g3.regs.get64 .r10)
      (sp - 48#64) t.regs.rsi.toBitVec t.regs.rdx.toBitVec t.regs.rdi.toBitVec
      _ _ _ _ hlordc hlordk)
    ⟨by rw [hm3, hm2, hm1]; exact hm_c, by rw [hm3, hm2, hm1]; exact hm_k, by rw [hm3, hm2, hm1]; exact hm_a,
     by rw [hm3, hm2, hm1, norm_off32]; exact limbs6_p4 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg3_sp, hg3_si, hg3_bp, hg3_di, hlt3⟩
  intro g4 ⟨hm4, hdf4, hzm4, hg4_sp, hg4_si, hg4_bp, hg4_di, hr3, hlt4⟩
  set x4 := g4.regs.get64 .r12
  kfrag (ordMulRoundAdx_spec (off_b := 40) (rx := .r12) (r1 := .r13) (r2 := .r14) (r3 := .r15)
      (r4 := .r8) (r5 := .r9) (r6 := .r10) (r7 := .r11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      a b.l5 x4 (g4.regs.get64 .r13) (g4.regs.get64 .r14) (g4.regs.get64 .r15)
      (g4.regs.get64 .r8) (g4.regs.get64 .r9) (g4.regs.get64 .r10) (g4.regs.get64 .r11)
      (sp - 48#64) t.regs.rsi.toBitVec t.regs.rdx.toBitVec t.regs.rdi.toBitVec
      _ _ _ _ hlordc hlordk)
    ⟨by rw [hm4, hm3, hm2, hm1]; exact hm_c, by rw [hm4, hm3, hm2, hm1]; exact hm_k,
     by rw [hm4, hm3, hm2, hm1]; exact hm_a, by rw [hm4, hm3, hm2, hm1, norm_off40]; exact limbs6_p5 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg4_sp, hg4_si, hg4_bp, hg4_di, hlt4⟩
  intro g5 ⟨hm5, hdf5, hzm5, hg5_sp, hg5_si, hg5_bp, hg5_di, hr4, hlt5⟩
  set x5 := g5.regs.get64 .r13
  have hm5_eq : g5.dmem = m_p := by rw [hm5, hm4, hm3, hm2, hm1]
  have hdf5_eq : g5.df = false := by rw [hdf5, hdf4, hdf3, hdf2, hdf1]; exact hdf
  have hrb5 : x5.toNat + 2 ^ 64 *
      ((g5.regs.get64 .r14).toNat + 2 ^ 64 * (g5.regs.get64 .r15).toNat +
        2 ^ 128 * (g5.regs.get64 .r8).toNat + 2 ^ 192 * (g5.regs.get64 .r9).toNat +
        2 ^ 256 * (g5.regs.get64 .r10).toNat + 2 ^ 320 * (g5.regs.get64 .r11).toNat +
        2 ^ 384 * (g5.regs.get64 .r12).toNat) +
      (x5 * nK_bv).toNat * n < 2 ^ 512 := by
    have heq : x5.toNat + 2 ^ 64 *
        ((g5.regs.get64 .r14).toNat + 2 ^ 64 * (g5.regs.get64 .r15).toNat +
          2 ^ 128 * (g5.regs.get64 .r8).toNat + 2 ^ 192 * (g5.regs.get64 .r9).toNat +
          2 ^ 256 * (g5.regs.get64 .r10).toNat + 2 ^ 320 * (g5.regs.get64 .r11).toNat +
          2 ^ 384 * (g5.regs.get64 .r12).toNat) =
        x5.toNat + 2 ^ 64 * (g5.regs.get64 .r14).toNat + 2 ^ 128 * (g5.regs.get64 .r15).toNat +
          2 ^ 192 * (g5.regs.get64 .r8).toNat + 2 ^ 256 * (g5.regs.get64 .r9).toNat +
          2 ^ 320 * (g5.regs.get64 .r10).toNat + 2 ^ 384 * (g5.regs.get64 .r11).toNat +
          2 ^ 448 * (g5.regs.get64 .r12).toNat := by ring
    rw [heq]
    have h1 := ord_red_bound_mul (x5 * nK_bv) hlt5
    have h2 : (2 * 2 ^ 448 : ℕ) < 2 ^ 512 := by norm_num
    omega
  kfrag (ordRedAdxProg_spec (rx := .r13) (r1 := .r14) (r2 := .r15) (r3 := .r8)
      (r4 := .r9) (r5 := .r10) (r6 := .r11) (r7 := .r12) (by decide) hlordc hlordk)
    ⟨by rw [hm5_eq]; exact hm_c, by rw [hm5_eq]; exact hm_k, hrb5⟩
  rintro _ ⟨g6, s6, f0, f1, f2, f3, f4, f5, f6, rfl, _,
    hg6_14, hg6_15, hg6_8, hg6_9, hg6_10, hg6_11, hg6_12, hfg6, hr5⟩
  have hg6_sp : g6.rsp.toBitVec = sp - 48#64 := by
    change g6.get64 .rsp = _; reg_frame hfg6, hg5_sp
  have hg6_di : g6.rdi.toBitVec = t.regs.rdi.toBitVec := by
    change g6.get64 .rdi = _; reg_frame hfg6, hg5_di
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
  kfrag (ord_reduce_spec (u := u) (u6 := f6) hlord hS6_lt)
    ⟨by dsimp only [RegLimbs, u]
        rw [show g6.r14.toBitVec = f0 from hg6_14,
            show g6.r15.toBitVec = f1 from hg6_15,
            show g6.r8.toBitVec = f2 from hg6_8,
            show g6.r9.toBitVec = f3 from hg6_9,
            show g6.r10.toBitVec = f4 from hg6_10,
            show g6.r11.toBitVec = f5 from hg6_11],
     hg6_12, by rw [hm5_eq]; exact hm_ord⟩
  intro g7 ⟨res, borrow, hcan, hres_nat, hrl7, hg7_di, _, hg7_sp, hg7_df, _, hg7_dm⟩
  have hg7_di_bv : g7.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by
    rw [hg7_di]; exact hg6_di
  have hg7_sp_bv : g7.regs.rsp.toBitVec = sp - 48#64 := by
    rw [hg7_sp]; exact hg6_sp
  kfrag (ord_store6_rdi_spec (old := old) (F := (sv ⋆ RetCell ra sp) ⋆ R_write))
    (by rw [hg7_dm, hm5_eq, hg7_di_bv]; exact sep_lift hp_write hmp_sp)
  rintro _ ⟨m_out, rfl, hm_out⟩
  rw [hg7_di_bv, hrl7] at hm_out
  kret (restore6_rsp_and_ret_spec (lbl := ".Lord_mulx_epilogue") (t0 := t) (ra := ra)
      (R := Limbs6At t.regs.rdi.toBitVec res ⋆ R_write))
    ⟨hg7_sp_bv, by rw [hg7_df, hdf5_eq], by dsimp only [sv, sp]; ecancel using hm_out⟩
  rintro s' ⟨hrsp', hdf', hsaved', hm'⟩
  have ⟨hfq, hfqm⟩ := ord_canonical_toFqMont (ord_mont_toFq hmont hres_nat)
  rw [reserve48_eq]
  exact ⟨rfl, res, hcan, hfq, hfqm, hrsp', hdf', hsaved', by ecancel using hm'⟩

private theorem ord_mul_mont_adx_head :
    AsmC.ord_mul_mont_adx = .label "ecp_nistz384_ord_mul_mont_adx" :: AsmC.ord_mul_mont_adx.tail := rfl

private theorem ord_mul_mont_adx_call_spec {L : Labels} [WellFormedLayout AsmC.ord_mul_mont_adx]
    {a b old : Limbs6} {lord lordc lordk ra : Int64}
    {Pre : MachineData → Prop} {M_out : MachineData → Limbs6 → DataMem → Prop}
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk)
    (hpre : ∀ t, Pre t →
      a.CanonicalOrd ∧ b.CanonicalOrd ∧
      ∃ M_in R_consts R_a R_b R_write,
        SysV.Call 48 M_in ra t ∧
        (∀ m0, M_in m0 → m0 =⋆ OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆ R_consts) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R_b) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) ∧
        (∀ res m0, (m0 =⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) → m0 =⋆ M_out t res)) :
    CallSpec AsmC.ord_mul_mont_adx ra Pre
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (M_out t res) ra t st) "ecp_nistz384_ord_mul_mont_adx" (L := L) := by
  refine CallSpec.cast ord_mul_mont_adx_head.symm ?_
  refine CallSpec.of_label_cons fun [WellFormedLayout _] t ht => ?_
  rcases hpre t ht with
    ⟨ha, hb, M_in, R_consts, R_a, R_b, R_write, ⟨-, hdf, hmem⟩, hconsts, ha', hb', hwrite, hout⟩
  refine eventually_weaken _ _ _ _ ?_
    (ord_mul_mont_adx_core L a b old lord lordc lordk ra
      M_in
      (LordCAt lordc.toBitVec ⋆ LordKAt lordk.toBitVec ⋆ R_consts)
      (LordAt lord.toBitVec ⋆ LordKAt lordk.toBitVec ⋆ R_consts)
      (LordAt lord.toBitVec ⋆ LordCAt lordc.toBitVec ⋆ R_consts)
      R_a R_b R_write
      hlord hlordc hlordk (ord_mul_lt_n_mul_R ha hb) t
      ⟨hdf, hmem,
       fun _ h => by have h' := hconsts _ h; dsimp only [OrdConstsAt] at h'; ecancel using h',
       fun _ h => by have h' := hconsts _ h; dsimp only [OrdConstsAt] at h'; ecancel using h',
       fun _ h => by have h' := hconsts _ h; dsimp only [OrdConstsAt] at h'; ecancel using h',
       ha', hb', hwrite⟩)
  rintro st ⟨hpc, res, hcan, hfq, hfm, hrsp, hdf', hsaved, hm⟩
  refine ⟨hpc, res, hcan, hfq, hfm, hrsp, hdf', hsaved, ?_⟩
  have h1 : st.data.dmem =⋆ (Owned 8 t.regs.rsp.toBitVec ⋆ Reserve 48 t.regs.rsp.toBitVec) ⋆
      (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) := by ecancel using hm
  have h2 := sep_lift_right (hout res) (sep_mp (sep_comm _ _) h1)
  ecancel using h2

theorem ecp_nistz384_ord_mul_mont_adx_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_adx]
    (a b old : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_adx ra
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
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st) "ecp_nistz384_ord_mul_mont_adx" (L := L) := by
  refine ord_mul_mont_adx_call_spec (old := old) hlord hlordc hlordk fun _ ⟨ha, hb, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_adx_inplace_a_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_adx]
    (a b : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_adx ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_adx" (L := L) := by
  refine ord_mul_mont_adx_call_spec (old := a) hlord hlordc hlordk fun _ ⟨ha, hb, heq, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel, fun _ _ => by ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_adx_inplace_b_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_adx]
    (a b : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_adx ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_adx" (L := L) := by
  refine ord_mul_mont_adx_call_spec (old := b) hlord hlordc hlordk fun _ ⟨ha, hb, heq, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_adx_alias_ab_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_adx]
    (a old : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_adx ra
      (fun t => a.CanonicalOrd ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_adx" (L := L) := by
  refine ord_mul_mont_adx_call_spec (old := old) hlord hlordc hlordk fun _ ⟨ha, heq, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_adx_inplace_ab_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_adx]
    (a : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_adx ra
      (fun t => a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st) "ecp_nistz384_ord_mul_mont_adx" (L := L) := by
  refine ord_mul_mont_adx_call_spec (old := a) hlord hlordc hlordk fun _ ⟨ha, h1, h2, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← h1]; ecancel, fun _ _ => by rw [← h2]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

end P384.OrdMulMontADX
