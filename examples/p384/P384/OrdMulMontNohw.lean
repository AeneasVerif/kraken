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

namespace P384.OrdMulMontNohw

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

private def mulRow0StepProg (off : Int64) (rlo rhi : Reg64) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.mul (.mem ⟨some (.reg .rsi), none, .int64 off⟩))),
  .instr (.regular .W64 .W64 (.add (.reg (.low rlo .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low rhi .W64)) (.regOrMem (.reg (.low .rdx .W64)))))
]

private def row0NohwProg : Program :=
  [ .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
    .instr (.regular .W64 .W64 (.mul (.mem ⟨some (.reg .rsi), none, .int64 0⟩))),
    .instr (.regular .W64 .W64 (.mov (.reg (.low .r8  .W64)) (.regOrMem (.reg (.low .rax .W64))))),
    .instr (.regular .W64 .W64 (.mov (.reg (.low .r9  .W64)) (.regOrMem (.reg (.low .rdx .W64))))) ] ++
  mulRow0StepProg 8  .r9  .r10 ++
  mulRow0StepProg 16 .r10 .r11 ++
  mulRow0StepProg 24 .r11 .r12 ++
  mulRow0StepProg 32 .r12 .r13 ++
  mulRow0StepProg 40 .r13 .r14 ++
  [ .instr (.regular .W64 .W64 (.xor (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r15 .W64))))) ]

private def ordMulRoundNohwProg (off_b : Int64) (rx r1 r2 r3 r4 r5 r6 r7 : Reg64) : Program :=
  ordRedNohwProg rx r1 r2 r3 r4 r5 r6 r7 ++
  ordMulAccNohwProg off_b r1 r2 r3 r4 r5 r6 r7 rx

private theorem mulRow0Step_spec {L : Labels} {off : Int64} {rlo rhi : Reg64}
    [WellFormedLayout (mulRow0StepProg off rlo rhi)]
    (hlo_a : rlo ≠ .rax) (hlo_d : rlo ≠ .rdx) (hlo_hi : rlo ≠ rhi)
    (ai : BitVec 64) (R : DataMem → Prop) :
    FragmentSpec (mulRow0StepProg off rlo rhi)
      (fun s => s.dmem =⋆ Word64At (s.regs.get64 .rsi + off.toBitVec) ai ⋆ R)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rdx → r ≠ rlo → r ≠ rhi → s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 rlo).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 rhi).toNat : ℤ) =
          ((s.regs.get64 rlo).toNat : ℤ) + ((s.regs.get64 .rcx).toNat : ℤ) * (ai.toNat : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s hmem => by
    refine step_mov_rr rfl ?_
    refine step_mulq_rm rfl (by rw [get64_set64_ne _ (by decide)]; exact hmem) ?_
    intro plo phi st1 hmul
    rw [get64_set64_self] at hmul
    refine step_add_rr rfl ?_
    intro vlo c1 st2 hst2 hlo
    rw [get64_set64_ne _ (by decide), get64_set64_self,
        get64_set64_ne _ hlo_d.symm, get64_set64_ne _ hlo_a.symm,
        get64_set64_ne _ hlo_a.symm] at hlo
    refine step_adc_ri0 rfl ?_
    intro vhi c2 st3 hst3 hhi
    rw [get64_set64_ne _ hlo_d, get64_set64_self, hst2] at hhi
    refine step_mov_rr rfl ?_
    rw [get64_set64_self]
    rw [ite_pow64 c1] at hlo; rw [ite_pow64 c2] at hhi
    have hc2_128 : (if c2 then ((2 ^ 128 : ℕ) : ℤ) else 0) =
        2 ^ 128 * (if c2 then (1 : ℤ) else 0) := by cases c2 <;> simp
    have hov : ((vlo.toNat + 2 ^ 64 * vhi.toNat : ℕ) : ℤ) +
        (if c2 then ((2 ^ 128 : ℕ) : ℤ) else 0) =
        (((s.regs.get64 rlo).toNat + (s.regs.get64 .rcx).toNat * ai.toNat : ℕ) : ℤ) := by
      rw [hc2_128]; push_cast; linear_combination hlo + 2 ^ 64 * hhi + hmul
    have hclean := ord_no_ov1 hov (ord_mul_add_lt (s.regs.get64 rlo).isLt (s.regs.get64 .rcx).isLt ai.isLt)
    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl,
      (by intro r ha hd h1 h2
          rw [get64_set64_ne _ h2.symm, get64_set64_ne _ hd.symm, get64_set64_ne _ h1.symm,
              get64_set64_ne _ hd.symm, get64_set64_ne _ ha.symm, get64_set64_ne _ ha.symm]),
      (by rw [get64_set64_ne _ hlo_hi.symm, get64_set64_ne _ hlo_d.symm, get64_set64_self,
              get64_set64_self]
          push_cast at hclean; exact hclean)⟩

private theorem row0Nohw_spec {L : Labels} [WellFormedLayout row0NohwProg]
    (a : Limbs6) (b0 : BitVec 64) (Ra : DataMem → Prop) :
    FragmentSpec row0NohwProg
      (fun s => s.regs.rcx.toBitVec = b0 ∧ s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ Ra)
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.regs.get64 .r15 = 0#64 ∧
        s'.regs.get64 .rdi = s.regs.rdi.toBitVec ∧
        s'.regs.get64 .rsi = s.regs.rsi.toBitVec ∧
        s'.regs.get64 .rbp = s.regs.rbp.toBitVec ∧
        s'.regs.get64 .rsp = s.regs.rsp.toBitVec ∧
        ((s'.regs.get64 .r8).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 .r9).toNat : ℤ) +
            2 ^ 128 * ((s'.regs.get64 .r10).toNat : ℤ) + 2 ^ 192 * ((s'.regs.get64 .r11).toNat : ℤ) +
            2 ^ 256 * ((s'.regs.get64 .r12).toNat : ℤ) + 2 ^ 320 * ((s'.regs.get64 .r13).toNat : ℤ) +
            2 ^ 384 * ((s'.regs.get64 .r14).toNat : ℤ) + 2 ^ 448 * ((0#64 : BitVec 64).toNat : ℤ) =
          (a.toNat : ℤ) * (b0.toNat : ℤ) ∧
        (s'.regs.get64 .r8).toNat + 2 ^ 64 * (s'.regs.get64 .r9).toNat +
          2 ^ 128 * (s'.regs.get64 .r10).toNat + 2 ^ 192 * (s'.regs.get64 .r11).toNat +
          2 ^ 256 * (s'.regs.get64 .r12).toNat + 2 ^ 320 * (s'.regs.get64 .r13).toNat +
          2 ^ 384 * (s'.regs.get64 .r14).toNat + 2 ^ 448 * (0#64 : BitVec 64).toNat <
          2 ^ 448 + 2 ^ 384) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hrcx, ha_mem⟩ => by
    refine step_mov_rr rfl ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mulq_rm rfl (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 ha_mem) ?_
    intro x0 c0 st0 hm0
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm0 ⊢
    refine step_mov_rr rfl ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rr rfl ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    kfrag (mulRow0Step_spec (off := 8) (rlo := .r9) (rhi := .r10) (by decide) (by decide) (by decide) a.l1 _)
      (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 ha_mem)
    intro s1 ⟨hm1, hdf1, hzm1, hfg1, heq1⟩
    have hg1_si : s1.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfg1
    have hg1_cx : s1.regs.get64 .rcx = b0 := by reg_frame hfg1, hrcx
    kfrag (mulRow0Step_spec (off := 16) (rlo := .r10) (rhi := .r11) (by decide) (by decide) (by decide) a.l2 _)
      (by rw [hm1, hg1_si, norm_off16]; exact limbs6_p2 ha_mem)
    intro s2 ⟨hm2, hdf2, hzm2, hfg2, heq2⟩
    have hg2_si : s2.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfg2, hg1_si
    have hg2_cx : s2.regs.get64 .rcx = b0 := by reg_frame hfg2, hg1_cx
    kfrag (mulRow0Step_spec (off := 24) (rlo := .r11) (rhi := .r12) (by decide) (by decide) (by decide) a.l3 _)
      (by rw [hm2, hm1, hg2_si, norm_off24]; exact limbs6_p3 ha_mem)
    intro s3 ⟨hm3, hdf3, hzm3, hfg3, heq3⟩
    have hg3_si : s3.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfg3, hg2_si
    have hg3_cx : s3.regs.get64 .rcx = b0 := by reg_frame hfg3, hg2_cx
    kfrag (mulRow0Step_spec (off := 32) (rlo := .r12) (rhi := .r13) (by decide) (by decide) (by decide) a.l4 _)
      (by rw [hm3, hm2, hm1, hg3_si, norm_off32]; exact limbs6_p4 ha_mem)
    intro s4 ⟨hm4, hdf4, hzm4, hfg4, heq4⟩
    have hg4_si : s4.regs.get64 .rsi = s.regs.rsi.toBitVec := by reg_frame hfg4, hg3_si
    have hg4_cx : s4.regs.get64 .rcx = b0 := by reg_frame hfg4, hg3_cx
    kfrag (mulRow0Step_spec (off := 40) (rlo := .r13) (rhi := .r14) (by decide) (by decide) (by decide) a.l5 _)
      (by rw [hm4, hm3, hm2, hm1, hg4_si, norm_off40]; exact limbs6_p5 ha_mem)
    intro s5 ⟨hm5, hdf5, hzm5, hfg5, heq5⟩
    refine step_xor_self rfl ?_
    intro st6 _
    rw [hrcx] at hm0
    dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at heq1
    rw [hrcx] at heq1
    rw [hg1_cx] at heq2; rw [hg2_cx] at heq3; rw [hg3_cx] at heq4; rw [hg4_cx] at heq5
    have hr8  : s5.regs.get64 .r8  = x0 := by reg_frame hfg5, hfg4, hfg3, hfg2, hfg1
    have hr9  : s5.regs.get64 .r9  = s1.regs.get64 .r9  := by reg_frame hfg5, hfg4, hfg3, hfg2
    have hr10 : s5.regs.get64 .r10 = s2.regs.get64 .r10 := by reg_frame hfg5, hfg4, hfg3
    have hr11 : s5.regs.get64 .r11 = s3.regs.get64 .r11 := by reg_frame hfg5, hfg4
    have hr12 : s5.regs.get64 .r12 = s4.regs.get64 .r12 := by reg_frame hfg5
    have hsum : ((s5.regs.get64 .r8).toNat : ℤ) + 2 ^ 64 * ((s5.regs.get64 .r9).toNat : ℤ) +
        2 ^ 128 * ((s5.regs.get64 .r10).toNat : ℤ) + 2 ^ 192 * ((s5.regs.get64 .r11).toNat : ℤ) +
        2 ^ 256 * ((s5.regs.get64 .r12).toNat : ℤ) + 2 ^ 320 * ((s5.regs.get64 .r13).toNat : ℤ) +
        2 ^ 384 * ((s5.regs.get64 .r14).toNat : ℤ) =
        (a.toNat : ℤ) * (b0.toNat : ℤ) := by
      rw [hr8, hr9, hr10, hr11, hr12]
      dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec, Limbs6.toNat] at heq2 heq3 heq4 heq5 ⊢
      push_cast
      linear_combination hm0 + 2 ^ 64 * heq1 + 2 ^ 128 * heq2 + 2 ^ 192 * heq3 +
        2 ^ 256 * heq4 + 2 ^ 320 * heq5
    have hlt448 : a.toNat * b0.toNat < 2 ^ 448 := by
      have := ord_mul_add_lt (k := 384) (acc := 0) (by positivity) b0.isLt a.toNat_lt
      rw [Nat.zero_add, Nat.mul_comm] at this; exact this
    refine Eventually.done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm5, hm4, hm3, hm2, hm1]
    · rw [hdf5, hdf4, hdf3, hdf2, hdf1]
    · rw [hzm5, hzm4, hzm3, hzm2, hzm1]
    · rfl
    · change (s5.regs.set64 .r15 0#64).get64 .rdi = _; reg_frame hfg5, hfg4, hfg3, hfg2, hfg1
    · change (s5.regs.set64 .r15 0#64).get64 .rsi = _; reg_frame hfg5, hg4_si
    · change (s5.regs.set64 .r15 0#64).get64 .rbp = _; reg_frame hfg5, hfg4, hfg3, hfg2, hfg1
    · change (s5.regs.set64 .r15 0#64).get64 .rsp = _; reg_frame hfg5, hfg4, hfg3, hfg2, hfg1
    · dsimp only [Reg64s.set64, Reg64s.get64] at hsum ⊢
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, mul_zero, add_zero]
      exact hsum
    · dsimp only [Reg64s.set64, Reg64s.get64] at hsum ⊢
      have hnat : s5.regs.r8.toBitVec.toNat + 2 ^ 64 * s5.regs.r9.toBitVec.toNat +
          2 ^ 128 * s5.regs.r10.toBitVec.toNat + 2 ^ 192 * s5.regs.r11.toBitVec.toNat +
          2 ^ 256 * s5.regs.r12.toBitVec.toNat + 2 ^ 320 * s5.regs.r13.toBitVec.toNat +
          2 ^ 384 * s5.regs.r14.toBitVec.toNat = a.toNat * b0.toNat := by
        exact_mod_cast hsum
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero]
      omega

private theorem ordMulRoundNohw_spec {L : Labels} {off_b : Int64}
    {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    [WellFormedLayout (ordMulRoundNohwProg off_b rx r1 r2 r3 r4 r5 r6 r7)]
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
    FragmentSpec (ordMulRoundNohwProg off_b rx r1 r2 r3 r4 r5 r6 r7)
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
    kfrag (ordRedNohwProg_spec hn_red (Rc := Rc) (Rk := Rk) hlordc hlordk)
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
    kfrag (ordMulAccNohw_spec hn_row a bj Ra Rb)
      ⟨hq_rx, by rw [hq_si]; exact hmem_a, by rw [hq_bp]; exact hmem_b⟩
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

theorem ord_mul_mont_nohw_core (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_nohw.tail]
    (a b old : Limbs6) (lord lordc lordk ra : Int64)
    (P R_ord R_c R_k R_a R_b R_write : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk)
    (hlt : a.toNat * b.toNat < n * 2 ^ 384) :
    CallSpec AsmC.ord_mul_mont_nohw.tail ra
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
  kfrag (row0Nohw_spec a b.l0 _) ⟨rfl, hm_a⟩
  intro g0 ⟨hm0, hdf0, hzm0, hg0_15, hg0_di, hg0_si, hg0_bp, hg0_sp, hrow0, hlt0⟩
  dsimp only [UInt64.toBitVec_ofBitVec] at hg0_sp hg0_bp hg0_si hg0_di ⊢
  set x0 := g0.regs.get64 .r8
  kfrag (ordMulRoundNohw_spec (off_b := 8) (rx := .r8) (r1 := .r9) (r2 := .r10) (r3 := .r11)
      (r4 := .r12) (r5 := .r13) (r6 := .r14) (r7 := .r15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      a b.l1 x0 (g0.regs.get64 .r9) (g0.regs.get64 .r10) (g0.regs.get64 .r11)
      (g0.regs.get64 .r12) (g0.regs.get64 .r13) (g0.regs.get64 .r14) 0#64
      (sp - 48#64) t.regs.rsi.toBitVec t.regs.rdx.toBitVec t.regs.rdi.toBitVec
      _ _ _ _ hlordc hlordk)
    ⟨by rw [hm0]; exact hm_c, by rw [hm0]; exact hm_k, by rw [hm0]; exact hm_a,
     by rw [hm0, norm_off8]; exact limbs6_p1 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg0_15, hg0_sp, hg0_si, hg0_bp, hg0_di, hlt0⟩
  intro g1 ⟨hm1, hdf1, hzm1, hg1_sp, hg1_si, hg1_bp, hg1_di, hr0, hlt1⟩
  set x1 := g1.regs.get64 .r9
  kfrag (ordMulRoundNohw_spec (off_b := 16) (rx := .r9) (r1 := .r10) (r2 := .r11) (r3 := .r12)
      (r4 := .r13) (r5 := .r14) (r6 := .r15) (r7 := .r8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      a b.l2 x1 (g1.regs.get64 .r10) (g1.regs.get64 .r11) (g1.regs.get64 .r12)
      (g1.regs.get64 .r13) (g1.regs.get64 .r14) (g1.regs.get64 .r15) (g1.regs.get64 .r8)
      (sp - 48#64) t.regs.rsi.toBitVec t.regs.rdx.toBitVec t.regs.rdi.toBitVec
      _ _ _ _ hlordc hlordk)
    ⟨by rw [hm1, hm0]; exact hm_c, by rw [hm1, hm0]; exact hm_k, by rw [hm1, hm0]; exact hm_a,
     by rw [hm1, hm0, norm_off16]; exact limbs6_p2 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg1_sp, hg1_si, hg1_bp, hg1_di, hlt1⟩
  intro g2 ⟨hm2, hdf2, hzm2, hg2_sp, hg2_si, hg2_bp, hg2_di, hr1, hlt2⟩
  set x2 := g2.regs.get64 .r10
  kfrag (ordMulRoundNohw_spec (off_b := 24) (rx := .r10) (r1 := .r11) (r2 := .r12) (r3 := .r13)
      (r4 := .r14) (r5 := .r15) (r6 := .r8) (r7 := .r9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      a b.l3 x2 (g2.regs.get64 .r11) (g2.regs.get64 .r12) (g2.regs.get64 .r13)
      (g2.regs.get64 .r14) (g2.regs.get64 .r15) (g2.regs.get64 .r8) (g2.regs.get64 .r9)
      (sp - 48#64) t.regs.rsi.toBitVec t.regs.rdx.toBitVec t.regs.rdi.toBitVec
      _ _ _ _ hlordc hlordk)
    ⟨by rw [hm2, hm1, hm0]; exact hm_c, by rw [hm2, hm1, hm0]; exact hm_k,
     by rw [hm2, hm1, hm0]; exact hm_a, by rw [hm2, hm1, hm0, norm_off24]; exact limbs6_p3 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg2_sp, hg2_si, hg2_bp, hg2_di, hlt2⟩
  intro g3 ⟨hm3, hdf3, hzm3, hg3_sp, hg3_si, hg3_bp, hg3_di, hr2, hlt3⟩
  set x3 := g3.regs.get64 .r11
  kfrag (ordMulRoundNohw_spec (off_b := 32) (rx := .r11) (r1 := .r12) (r2 := .r13) (r3 := .r14)
      (r4 := .r15) (r5 := .r8) (r6 := .r9) (r7 := .r10)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      a b.l4 x3 (g3.regs.get64 .r12) (g3.regs.get64 .r13) (g3.regs.get64 .r14)
      (g3.regs.get64 .r15) (g3.regs.get64 .r8) (g3.regs.get64 .r9) (g3.regs.get64 .r10)
      (sp - 48#64) t.regs.rsi.toBitVec t.regs.rdx.toBitVec t.regs.rdi.toBitVec
      _ _ _ _ hlordc hlordk)
    ⟨by rw [hm3, hm2, hm1, hm0]; exact hm_c, by rw [hm3, hm2, hm1, hm0]; exact hm_k,
     by rw [hm3, hm2, hm1, hm0]; exact hm_a, by rw [hm3, hm2, hm1, hm0, norm_off32]; exact limbs6_p4 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg3_sp, hg3_si, hg3_bp, hg3_di, hlt3⟩
  intro g4 ⟨hm4, hdf4, hzm4, hg4_sp, hg4_si, hg4_bp, hg4_di, hr3, hlt4⟩
  set x4 := g4.regs.get64 .r12
  kfrag (ordMulRoundNohw_spec (off_b := 40) (rx := .r12) (r1 := .r13) (r2 := .r14) (r3 := .r15)
      (r4 := .r8) (r5 := .r9) (r6 := .r10) (r7 := .r11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      a b.l5 x4 (g4.regs.get64 .r13) (g4.regs.get64 .r14) (g4.regs.get64 .r15)
      (g4.regs.get64 .r8) (g4.regs.get64 .r9) (g4.regs.get64 .r10) (g4.regs.get64 .r11)
      (sp - 48#64) t.regs.rsi.toBitVec t.regs.rdx.toBitVec t.regs.rdi.toBitVec
      _ _ _ _ hlordc hlordk)
    ⟨by rw [hm4, hm3, hm2, hm1, hm0]; exact hm_c, by rw [hm4, hm3, hm2, hm1, hm0]; exact hm_k,
     by rw [hm4, hm3, hm2, hm1, hm0]; exact hm_a, by rw [hm4, hm3, hm2, hm1, hm0, norm_off40]; exact limbs6_p5 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg4_sp, hg4_si, hg4_bp, hg4_di, hlt4⟩
  intro g5 ⟨hm5, hdf5, hzm5, hg5_sp, hg5_si, hg5_bp, hg5_di, hr4, hlt5⟩
  set x5 := g5.regs.get64 .r13
  have hm5_eq : g5.dmem = m_p := by rw [hm5, hm4, hm3, hm2, hm1, hm0]
  have hdf5_eq : g5.df = false := by rw [hdf5, hdf4, hdf3, hdf2, hdf1, hdf0]; exact hdf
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
  kfrag (ordRedNohwProg_spec (rx := .r13) (r1 := .r14) (r2 := .r15) (r3 := .r8)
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
  kret (restore6_rsp_and_ret_spec (lbl := ".Lord_mulq_epilogue") (t0 := t) (ra := ra)
      (R := Limbs6At t.regs.rdi.toBitVec res ⋆ R_write))
    ⟨hg7_sp_bv, by rw [hg7_df, hdf5_eq], by dsimp only [sv, sp]; ecancel using hm_out⟩
  rintro s' ⟨hrsp', hdf', hsaved', hm'⟩
  have ⟨hfq, hfqm⟩ := ord_canonical_toFqMont (ord_mont_toFq hmont hres_nat)
  rw [reserve48_eq]
  exact ⟨rfl, res, hcan, hfq, hfqm, hrsp', hdf', hsaved', by ecancel using hm'⟩

private theorem ord_mul_mont_nohw_head :
    AsmC.ord_mul_mont_nohw = .label "ecp_nistz384_ord_mul_mont_nohw" :: AsmC.ord_mul_mont_nohw.tail := rfl

private theorem ord_mul_mont_nohw_call_spec {L : Labels} [WellFormedLayout AsmC.ord_mul_mont_nohw]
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
    CallSpec AsmC.ord_mul_mont_nohw ra Pre
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (M_out t res) ra t st) "ecp_nistz384_ord_mul_mont_nohw" (L := L) := by
  refine CallSpec.cast ord_mul_mont_nohw_head.symm ?_
  refine CallSpec.of_label_cons fun [WellFormedLayout _] t ht => ?_
  rcases hpre t ht with
    ⟨ha, hb, M_in, R_consts, R_a, R_b, R_write, ⟨-, hdf, hmem⟩, hconsts, ha', hb', hwrite, hout⟩
  refine eventually_weaken _ _ _ _ ?_
    (ord_mul_mont_nohw_core L a b old lord lordc lordk ra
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

theorem ecp_nistz384_ord_mul_mont_nohw_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_nohw]
    (a b old : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_nohw ra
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
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st) "ecp_nistz384_ord_mul_mont_nohw" (L := L) := by
  refine ord_mul_mont_nohw_call_spec (old := old) hlord hlordc hlordk fun _ ⟨ha, hb, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_nohw_inplace_a_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_nohw]
    (a b : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_nohw ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_nohw" (L := L) := by
  refine ord_mul_mont_nohw_call_spec (old := a) hlord hlordc hlordk fun _ ⟨ha, hb, heq, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel, fun _ _ => by ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_nohw_inplace_b_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_nohw]
    (a b : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_nohw ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_nohw" (L := L) := by
  refine ord_mul_mont_nohw_call_spec (old := b) hlord hlordc hlordk fun _ ⟨ha, hb, heq, hcall⟩ => ?_
  exact ⟨ha, hb, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_nohw_alias_ab_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_nohw]
    (a old : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_nohw ra
      (fun t => a.CanonicalOrd ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_nohw" (L := L) := by
  refine ord_mul_mont_nohw_call_spec (old := old) hlord hlordc hlordk fun _ ⟨ha, heq, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_mul_mont_nohw_inplace_ab_spec (L : Labels) [WellFormedLayout AsmC.ord_mul_mont_nohw]
    (a : Limbs6) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_mul_mont_nohw ra
      (fun t => a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st) "ecp_nistz384_ord_mul_mont_nohw" (L := L) := by
  refine ord_mul_mont_nohw_call_spec (old := a) hlord hlordc hlordk fun _ ⟨ha, h1, h2, hcall⟩ => ?_
  exact ⟨ha, ha, _, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← h1]; ecancel, fun _ _ => by rw [← h2]; ecancel,
    fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

end P384.OrdMulMontNohw
