import P384.SqrMontADXSq
import P384.OrdRed
import P384.OrdEpilogue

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
open P384.OrdSpec
open P384.OrdInstrRules
open P384.OrdRed
open P384.OrdEpilogue

namespace P384.OrdSqrMontADX

private def load6RsiProg : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 0⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 8⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r8  .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 16⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r9  .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 24⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 32⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 40⟩))))
]

private theorem sl_len    : AsmC.ord_sqr_mont_adx.length = 311 := rfl
private theorem sl_lbl0   : AsmC.ord_sqr_mont_adx[0] = .label "ecp_nistz384_ord_sqr_mont_adx" := rfl
private theorem sl_push6  : (AsmC.ord_sqr_mont_adx.drop 1).take 6 = push6CalleeSavedProg := rfl
private theorem sl_subrsp : AsmC.ord_sqr_mont_adx[7] = .instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.add (.int64 96) (.int64 8))))) := rfl
private theorem sl_lbl8   : AsmC.ord_sqr_mont_adx[8] = .label ".Lord_sqrx_body" := rfl
private theorem sl_load6  : (AsmC.ord_sqr_mont_adx.drop 9).take 6 = load6RsiProg := rfl
private theorem sl_movbp  : AsmC.ord_sqr_mont_adx[15] = .instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rdx .W64))))) := rfl
private theorem sl_jmp    : AsmC.ord_sqr_mont_adx[16] = .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".Loop_ord_sqrx") .after_current_instruction)))) := rfl
private theorem sl_loopl  : AsmC.ord_sqr_mont_adx[18] = .label ".Loop_ord_sqrx" := rfl
private theorem sl_ldlo   : (AsmC.ord_sqr_mont_adx.drop 145).take 8  = ordLoadLo6Prog := rfl
private theorem sl_red0   : (AsmC.ord_sqr_mont_adx.drop 153).take 19 = ordRedAdxProg .r8  .r9  .r10 .r11 .r12 .r13 .r14 .r15 := rfl
private theorem sl_red1   : (AsmC.ord_sqr_mont_adx.drop 172).take 19 = ordRedAdxProg .r9  .r10 .r11 .r12 .r13 .r14 .r15 .r8  := rfl
private theorem sl_red2   : (AsmC.ord_sqr_mont_adx.drop 191).take 19 = ordRedAdxProg .r10 .r11 .r12 .r13 .r14 .r15 .r8  .r9  := rfl
private theorem sl_red3   : (AsmC.ord_sqr_mont_adx.drop 210).take 19 = ordRedAdxProg .r11 .r12 .r13 .r14 .r15 .r8  .r9  .r10 := rfl
private theorem sl_red4   : (AsmC.ord_sqr_mont_adx.drop 229).take 19 = ordRedAdxProg .r12 .r13 .r14 .r15 .r8  .r9  .r10 .r11 := rfl
private theorem sl_red5   : (AsmC.ord_sqr_mont_adx.drop 248).take 19 = ordRedAdxProg .r13 .r14 .r15 .r8  .r9  .r10 .r11 .r12 := rfl
private theorem sl_addhi  : (AsmC.ord_sqr_mont_adx.drop 267).take 7  = ordAddHi6Prog := rfl
private theorem sl_reduc  : (AsmC.ord_sqr_mont_adx.drop 274).take 19 = ordReduceProg := rfl
private theorem sl_dec    : AsmC.ord_sqr_mont_adx[293] = .instr (.regular .W64 .W64 (.dec (.reg (.low .rbp .W64)))) := rfl
private theorem sl_jnz    : AsmC.ord_sqr_mont_adx[294] = .instr (.regular .W64 .W64 (.jcc .nz ".Loop_ord_sqrx")) := rfl
private theorem sl_store  : (AsmC.ord_sqr_mont_adx.drop 295).take 6  = store6RdiProg := rfl
private theorem sl_leasi  : AsmC.ord_sqr_mont_adx[301] = .instr (.regular .W64 .W64 (.lea (.low .rsi .W64) ⟨some (.reg .rsp), none, .int64 152⟩)) := rfl
private theorem sl_rest6  : (AsmC.ord_sqr_mont_adx.drop 302).take 9  = restore6AndRetProg ".Lord_sqrx_epilogue" := rfl

private theorem step_load6_rsi {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : load6RsiProg.IsInfixAt prog k)
    {s : MachineData} {a : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (ha : s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ R)
    (hcont : ∀ (regs' : Reg64s),
      RegLimbs regs' = a →
      regs'.rsp = s.regs.rsp →
      regs'.rdi = s.regs.rdi →
      regs'.rdx = s.regs.rdx →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := regs' }, prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hlen : load6RsiProg.length = 6 := rfl
  rw [show k = k + 0 from rfl]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) (val := a.l0)
    (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 ha) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) (val := a.l1)
    (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 ha) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) (val := a.l2)
    (by dsimp only [Reg64s.get64]; rw [norm_off16]; exact limbs6_p2 ha) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) (val := a.l3)
    (by dsimp only [Reg64s.get64]; rw [norm_off24]; exact limbs6_p3 ha) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) (val := a.l4)
    (by dsimp only [Reg64s.get64]; rw [norm_off32]; exact limbs6_p4 ha) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by rw [hlen]; omega) rfl) (val := a.l5)
    (by dsimp only [Reg64s.get64]; rw [norm_off40]; exact limbs6_p5 ha) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  exact hcont _ rfl rfl rfl rfl

private theorem step_ord_sqr_red1_adx {prog : Program} [WellFormedLayout prog] {k : Nat}
    {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    (hk : (ordRedAdxProg rx r1 r2 r3 r4 r5 r6 r7).IsInfixAt prog k)
    (hn : ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup)
    (h_sp : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rsp ≠ r)
    (h_di : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rdi ≠ r)
    (h_bp : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rbp ≠ r)
    {s : MachineData} {x y1 y2 y3 y4 y5 y6 y7 sp r_ptr bp : BitVec 64}
    {lordc lordk : Int64} {Rc Rk : DataMem → Prop} {post : @Post MachineState}
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk)
    (hmem_c : s.dmem =⋆ LordCAt lordc.toBitVec ⋆ Rc)
    (hmem_k : s.dmem =⋆ LordKAt lordk.toBitVec ⋆ Rk)
    (hx : s.regs.get64 rx = x) (h1 : s.regs.get64 r1 = y1)
    (h2 : s.regs.get64 r2 = y2) (h3 : s.regs.get64 r3 = y3)
    (h4 : s.regs.get64 r4 = y4) (h5 : s.regs.get64 r5 = y5)
    (h6 : s.regs.get64 r6 = y6) (h7 : s.regs.get64 r7 = y7)
    (hsp : s.regs.get64 .rsp = sp) (hdi : s.regs.get64 .rdi = r_ptr)
    (hbp : s.regs.get64 .rbp = bp)
    (hS_lt : x.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat +
      2 ^ 256 * y4.toNat + 2 ^ 320 * y5.toNat + 2 ^ 384 * y6.toNat + 2 ^ 448 * y7.toNat < 2 ^ 384)
    (hcont : ∀ (g : Reg64s) (sg : StatusFlags) (u1 u2 u3 u4 u5 u6 u7 : BitVec 64),
      g.get64 r1 = u1 → g.get64 r2 = u2 → g.get64 r3 = u3 → g.get64 r4 = u4 →
      g.get64 r5 = u5 → g.get64 r6 = u6 → g.get64 r7 = u7 → g.get64 rx = 0#64 →
      g.get64 .rsp = sp → g.get64 .rdi = r_ptr → g.get64 .rbp = bp →
      2 ^ 64 * ((u1.toNat : ℤ) + 2 ^ 64 * (u2.toNat : ℤ) + 2 ^ 128 * (u3.toNat : ℤ) +
          2 ^ 192 * (u4.toNat : ℤ) + 2 ^ 256 * (u5.toNat : ℤ) +
          2 ^ 320 * (u6.toNat : ℤ) + 2 ^ 384 * (u7.toNat : ℤ)) =
        (x.toNat : ℤ) + 2 ^ 64 * (y1.toNat : ℤ) + 2 ^ 128 * (y2.toNat : ℤ) +
          2 ^ 192 * (y3.toNat : ℤ) + 2 ^ 256 * (y4.toNat : ℤ) +
          2 ^ 320 * (y5.toNat : ℤ) + 2 ^ 384 * (y6.toNat : ℤ) + 2 ^ 448 * (y7.toNat : ℤ) +
          ((x * nK_bv).toNat : ℤ) * (n : ℤ) →
      u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
        2 ^ 256 * u5.toNat + 2 ^ 320 * u6.toNat + 2 ^ 384 * u7.toNat +
        2 ^ 448 * (0#64 : BitVec 64).toNat < 2 ^ 384 →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := g, status := sg }, prog.toExecutable.addrOf (k + 19)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have heq : x.toNat + 2 ^ 64 *
      (y1.toNat + 2 ^ 64 * y2.toNat + 2 ^ 128 * y3.toNat + 2 ^ 192 * y4.toNat +
        2 ^ 256 * y5.toNat + 2 ^ 320 * y6.toNat + 2 ^ 384 * y7.toNat) =
      x.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat +
        2 ^ 256 * y4.toNat + 2 ^ 320 * y5.toNat + 2 ^ 384 * y6.toNat + 2 ^ 448 * y7.toNat := by ring
  have hrb : x.toNat + 2 ^ 64 *
      (y1.toNat + 2 ^ 64 * y2.toNat + 2 ^ 128 * y3.toNat + 2 ^ 192 * y4.toNat +
        2 ^ 256 * y5.toNat + 2 ^ 320 * y6.toNat + 2 ^ 384 * y7.toNat) +
      (x * nK_bv).toNat * n < 2 ^ 512 := by
    rw [heq]
    have h1 := ord_red_bound_sqr (x * nK_bv) hS_lt
    have h2 : (2 ^ 448 : ℕ) < 2 ^ 512 := by norm_num
    omega
  refine step_ord_red_adx hk hn hlordc hlordk hmem_c hmem_k
    (by rw [hx, h1, h2, h3, h4, h5, h6, h7]; exact hrb) ?_
  intro g sg u1 u2 u3 u4 u5 u6 u7 hgx hg1 hg2 hg3 hg4 hg5 hg6 hg7 hfg hred
  rw [hx, h1, h2, h3, h4, h5, h6, h7] at hred
  have hred' : 2 ^ 64 * ((u1.toNat : ℤ) + 2 ^ 64 * (u2.toNat : ℤ) + 2 ^ 128 * (u3.toNat : ℤ) +
      2 ^ 192 * (u4.toNat : ℤ) + 2 ^ 256 * (u5.toNat : ℤ) +
      2 ^ 320 * (u6.toNat : ℤ) + 2 ^ 384 * (u7.toNat : ℤ)) =
    (x.toNat : ℤ) + 2 ^ 64 * (y1.toNat : ℤ) + 2 ^ 128 * (y2.toNat : ℤ) +
      2 ^ 192 * (y3.toNat : ℤ) + 2 ^ 256 * (y4.toNat : ℤ) +
      2 ^ 320 * (y5.toNat : ℤ) + 2 ^ 384 * (y6.toNat : ℤ) + 2 ^ 448 * (y7.toNat : ℤ) +
      ((x * nK_bv).toNat : ℤ) * (n : ℤ) := by linear_combination hred
  have hout : u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
      2 ^ 256 * u5.toNat + 2 ^ 320 * u6.toNat + 2 ^ 384 * u7.toNat < 2 ^ 384 :=
    ord_red_out_lt_R (x * nK_bv) hS_lt (by push_cast; exact hred')
  refine hcont g sg u1 u2 u3 u4 u5 u6 u7 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hgx
    ((hfg .rsp (by decide) (by decide) (by decide) (by decide)
      (h_sp _ (by simp)) (h_sp _ (by simp)) (h_sp _ (by simp)) (h_sp _ (by simp))
      (h_sp _ (by simp)) (h_sp _ (by simp)) (h_sp _ (by simp)) (h_sp _ (by simp))).trans hsp)
    ((hfg .rdi (by decide) (by decide) (by decide) (by decide)
      (h_di _ (by simp)) (h_di _ (by simp)) (h_di _ (by simp)) (h_di _ (by simp))
      (h_di _ (by simp)) (h_di _ (by simp)) (h_di _ (by simp)) (h_di _ (by simp))).trans hdi)
    ((hfg .rbp (by decide) (by decide) (by decide) (by decide)
      (h_bp _ (by simp)) (h_bp _ (by simp)) (h_bp _ (by simp)) (h_bp _ (by simp))
      (h_bp _ (by simp)) (h_bp _ (by simp)) (h_bp _ (by simp)) (h_bp _ (by simp))).trans hbp)
    hred'
    (by simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero]; exact hout)

private theorem ord_sqr_adx_reduce12 {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmC.ord_sqr_mont_adx.IsInfixAt prog k)
    {s : MachineData} {a wLo wHi : Limbs6} {lord lordc lordk : Int64}
    {P R_ord R_c R_k : DataMem → Prop} {post : @Post MachineState}
    (hlord  : prog.toExecutable.labels.label? ".Lord"  = some lord)
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk)
    (ha : a.CanonicalOrd)
    (hsq : (wLo.toNat : ℤ) + 2 ^ 384 * (wHi.toNat : ℤ) = (a.toNat : ℤ) * (a.toNat : ℤ))
    (hmem : s.dmem =⋆ Limbs6At s.regs.rsp.toBitVec wLo ⋆
                      Limbs6At (s.regs.rsp.toBitVec + 48#64) wHi ⋆ P)
    (hp_ord : ∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord)
    (hp_c   : ∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c)
    (hp_k   : ∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k)
    (hcont : ∀ (res : Limbs6) (regs' : Reg64s) (st' : StatusFlags),
      res.CanonicalOrd →
      res.toFqMont = a.toFqMont * a.toFqMont →
      RegLimbs regs' = res →
      regs'.rsp = s.regs.rsp →
      regs'.rdi = s.regs.rdi →
      regs'.rbp = s.regs.rbp →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 293)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 145)⟩ := by
  let sp := s.regs.rsp.toBitVec
  have hmem_lh : s.dmem =⋆ (Limbs6At sp wLo ⋆ Limbs6At (sp + 48#64) wHi) ⋆ P :=
    sep_mp (by sep_ac) hmem
  have hm_ord := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_ord (sep_mp (sep_comm _ _) hmem_lh))
  have hm_c   := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_c (sep_mp (sep_comm _ _) hmem_lh))
  have hm_k   := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_k (sep_mp (sep_comm _ _) hmem_lh))

  refine step_ord_load_lo6
    (isInfixAt_slice (m := 145) (len := 8) (by rw [sl_len]; omega) sl_ldlo hk)
    (R := Limbs6At (sp + 48#64) wHi ⋆ P) (sep_mp (by sep_ac) hmem) ?_
  intro st_ld; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hlo_lt : wLo.l0.toNat + 2 ^ 64 * wLo.l1.toNat + 2 ^ 128 * wLo.l2.toNat +
      2 ^ 192 * wLo.l3.toNat + 2 ^ 256 * wLo.l4.toNat + 2 ^ 320 * wLo.l5.toNat +
      2 ^ 384 * (0#64 : BitVec 64).toNat + 2 ^ 448 * (0#64 : BitVec 64).toNat < 2 ^ 384 := by
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero]
    exact wLo.toNat_lt

  refine step_ord_sqr_red1_adx
    (isInfixAt_slice (m := 153) (len := 19) (by rw [sl_len]; omega) sl_red0 hk)
    (by decide) (by decide) (by decide) (by decide)
    (x := wLo.l0) (y1 := wLo.l1) (y2 := wLo.l2) (y3 := wLo.l3)
    (y4 := wLo.l4) (y5 := wLo.l5) (y6 := 0#64) (y7 := 0#64)
    (sp := sp) (r_ptr := s.regs.rdi.toBitVec) (bp := s.regs.rbp.toBitVec)
    hlordc hlordk hm_c hm_k
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hlo_lt ?_
  intro g1 _ x1 y11 y12 y13 y14 y15 y16 hg1_9 hg1_10 hg1_11 hg1_12 hg1_13 hg1_14 hg1_15 hg1_8
    hg1_sp hg1_di hg1_bp hr0 hlt1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_ord_sqr_red1_adx
    (isInfixAt_slice (m := 172) (len := 19) (by rw [sl_len]; omega) sl_red1 hk)
    (by decide) (by decide) (by decide) (by decide) hlordc hlordk hm_c hm_k
    hg1_9 hg1_10 hg1_11 hg1_12 hg1_13 hg1_14 hg1_15 hg1_8 hg1_sp hg1_di hg1_bp hlt1 ?_
  intro g2 _ x2 y21 y22 y23 y24 y25 y26 hg2_10 hg2_11 hg2_12 hg2_13 hg2_14 hg2_15 hg2_8 hg2_9
    hg2_sp hg2_di hg2_bp hr1 hlt2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_ord_sqr_red1_adx
    (isInfixAt_slice (m := 191) (len := 19) (by rw [sl_len]; omega) sl_red2 hk)
    (by decide) (by decide) (by decide) (by decide) hlordc hlordk hm_c hm_k
    hg2_10 hg2_11 hg2_12 hg2_13 hg2_14 hg2_15 hg2_8 hg2_9 hg2_sp hg2_di hg2_bp hlt2 ?_
  intro g3 _ x3 y31 y32 y33 y34 y35 y36 hg3_11 hg3_12 hg3_13 hg3_14 hg3_15 hg3_8 hg3_9 hg3_10
    hg3_sp hg3_di hg3_bp hr2 hlt3
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_ord_sqr_red1_adx
    (isInfixAt_slice (m := 210) (len := 19) (by rw [sl_len]; omega) sl_red3 hk)
    (by decide) (by decide) (by decide) (by decide) hlordc hlordk hm_c hm_k
    hg3_11 hg3_12 hg3_13 hg3_14 hg3_15 hg3_8 hg3_9 hg3_10 hg3_sp hg3_di hg3_bp hlt3 ?_
  intro g4 _ x4 y41 y42 y43 y44 y45 y46 hg4_12 hg4_13 hg4_14 hg4_15 hg4_8 hg4_9 hg4_10 hg4_11
    hg4_sp hg4_di hg4_bp hr3 hlt4
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_ord_sqr_red1_adx
    (isInfixAt_slice (m := 229) (len := 19) (by rw [sl_len]; omega) sl_red4 hk)
    (by decide) (by decide) (by decide) (by decide) hlordc hlordk hm_c hm_k
    hg4_12 hg4_13 hg4_14 hg4_15 hg4_8 hg4_9 hg4_10 hg4_11 hg4_sp hg4_di hg4_bp hlt4 ?_
  intro g5 _ x5 y51 y52 y53 y54 y55 y56 hg5_13 hg5_14 hg5_15 hg5_8 hg5_9 hg5_10 hg5_11 hg5_12
    hg5_sp hg5_di hg5_bp hr4 hlt5
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_ord_sqr_red1_adx
    (isInfixAt_slice (m := 248) (len := 19) (by rw [sl_len]; omega) sl_red5 hk)
    (by decide) (by decide) (by decide) (by decide) hlordc hlordk hm_c hm_k
    hg5_13 hg5_14 hg5_15 hg5_8 hg5_9 hg5_10 hg5_11 hg5_12 hg5_sp hg5_di hg5_bp hlt5 ?_
  intro g6 _ f0 f1 f2 f3 f4 f5 f6 hg6_14 hg6_15 hg6_8 hg6_9 hg6_10 hg6_11 hg6_12 _
    hg6_sp hg6_di hg6_bp hr5 hlt6
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hf6_zero : f6 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero] at hlt6 ⊢
    omega
  let acc : Limbs6 := ⟨f0, f1, f2, f3, f4, f5⟩

  refine step_ord_add_hi6
    (isInfixAt_slice (m := 267) (len := 7) (by rw [sl_len]; omega) sl_addhi hk)
    (acc := acc) (hi := wHi) (R := Limbs6At sp wLo ⋆ P)
    (by dsimp only [RegLimbs, acc]
        rw [show g6.r14.toBitVec = f0 from hg6_14, show g6.r15.toBitVec = f1 from hg6_15,
            show g6.r8.toBitVec = f2 from hg6_8, show g6.r9.toBitVec = f3 from hg6_9,
            show g6.r10.toBitVec = f4 from hg6_10, show g6.r11.toBitVec = f5 from hg6_11])
    (by rw [show g6.r12.toBitVec = f6 from hg6_12, hf6_zero])
    (by rw [show g6.rsp.toBitVec = sp from hg6_sp]; exact sep_mp (by sep_ac) hmem) ?_
  intro sum u6 _ hadd
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let mLimbs : Limbs6 := ⟨wLo.l0 * nK_bv, x1 * nK_bv, x2 * nK_bv, x3 * nK_bv, x4 * nK_bv, x5 * nK_bv⟩
  have hf6_nat : (f6.toNat : ℤ) = 0 := by rw [hf6_zero]; rfl
  have hlo_red : 2 ^ 384 * (acc.toNat : ℤ) = (wLo.toNat : ℤ) + (mLimbs.toNat : ℤ) * (n : ℤ) := by
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, mul_zero, add_zero] at hr0 hr1 hr2 hr3 hr4 hr5
    rw [hf6_nat, mul_zero, add_zero] at hr5
    dsimp only [acc, mLimbs, Limbs6.toNat]; push_cast
    linear_combination hr0 + 2 ^ 64 * hr1 + 2 ^ 128 * hr2 + 2 ^ 192 * hr3 + 2 ^ 256 * hr4 + 2 ^ 320 * hr5
  have hmont : 2 ^ 384 * ((sum.toNat + 2 ^ 384 * u6.toNat : ℕ) : ℤ) =
      ((a.toNat * a.toNat : ℕ) : ℤ) + (mLimbs.toNat : ℤ) * (n : ℤ) := by
    push_cast; linear_combination 2 ^ 384 * hadd + hlo_red + hsq
  have hlt2n : sum.toNat + 2 ^ 384 * u6.toNat < 2 * n :=
    ord_final_lt_two_n (ord_mul_lt_n_mul_R ha ha) mLimbs.toNat_lt hmont

  refine step_ord_reduce
    (isInfixAt_slice (m := 274) (len := 19) (by rw [sl_len]; omega) sl_reduc hk)
    (u := sum) (u6 := u6) hlord rfl rfl hlt2n hm_ord ?_
  intro res borrow g7 s7 hcan hres_nat hrl7 hg7_di hg7_bp hg7_sp
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have ⟨_, hfqm⟩ := ord_canonical_toFqMont (ord_mont_toFq hmont hres_nat)
  exact hcont res g7 s7 hcan hfqm hrl7
    (hg7_sp.trans (UInt64.eq_of_toBitVec_eq hg6_sp))
    (hg7_di.trans (UInt64.eq_of_toBitVec_eq hg6_di))
    (hg7_bp.trans (UInt64.eq_of_toBitVec_eq hg6_bp))

private theorem ord_sqr_adx_iter {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmC.ord_sqr_mont_adx.IsInfixAt prog k)
    {s : MachineData} {a : Limbs6} {lord lordc lordk : Int64}
    {P R_ord R_c R_k : DataMem → Prop} {post : @Post MachineState}
    (hlord  : prog.toExecutable.labels.label? ".Lord"  = some lord)
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk)
    (ha : a.CanonicalOrd)
    (hreg : RegLimbs s.regs = a)
    (hmem : s.dmem =⋆ Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ P)
    (hp_ord : ∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord)
    (hp_c   : ∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c)
    (hp_k   : ∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k)
    (hcont : ∀ (res : Limbs6) (g : Reg64s) (st' : StatusFlags) (m' : DataMem),
      res.CanonicalOrd →
      res.toFqMont = a.toFqMont * a.toFqMont →
      RegLimbs g = res →
      g.rsp = s.regs.rsp →
      g.rdi = s.regs.rdi →
      g.rbp.toBitVec = s.regs.rbp.toBitVec - 1#64 →
      st'.zf = (s.regs.rbp.toBitVec - 1#64 == 0#64) →
      (m' =⋆ Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ P) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := g, status := st', dmem := m' }, prog.toExecutable.addrOf (k + 294)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 18)⟩ := by
  let sp := s.regs.rsp.toBitVec
  have hk_sq : (sqrAdxProg 0).IsInfixAt prog (k + 19) := by
    rw [sqrAdxProg_ord]
    exact isInfixAt_slice (m := 19) (len := 126) (by rw [sl_len]; omega) rfl hk
  refine step_label (List.IsInfixAt.getElem?_eq hk (i := 18) (by rw [sl_len]; omega) sl_loopl) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have h48_8  : sp + 48#64 + 8#64  = sp + 56#64 := by rw [BitVec.add_assoc]; rfl
  have h48_16 : sp + 48#64 + 16#64 = sp + 64#64 := by rw [BitVec.add_assoc]; rfl
  have h48_24 : sp + 48#64 + 24#64 = sp + 72#64 := by rw [BitVec.add_assoc]; rfl
  have h48_32 : sp + 48#64 + 32#64 = sp + 80#64 := by rw [BitVec.add_assoc]; rfl
  have h48_40 : sp + 48#64 + 40#64 = sp + 88#64 := by rw [BitVec.add_assoc]; rfl
  have hsplit : s.dmem =⋆ Owned 8 sp ⋆ Owned 8 (sp + 8#64) ⋆ Owned 8 (sp + 16#64) ⋆
      Owned 8 (sp + 24#64) ⋆ Owned 8 (sp + 32#64) ⋆ Owned 8 (sp + 40#64) ⋆
      Owned 8 (sp + 48#64) ⋆ Owned 8 (sp + 56#64) ⋆ Owned 8 (sp + 64#64) ⋆
      Owned 8 (sp + 72#64) ⋆ Owned 8 (sp + 80#64) ⋆ Owned 8 (sp + 88#64) ⋆ P := by
    rw [owned48_eq sp, owned48_eq (sp + 48#64), h48_8, h48_16, h48_24, h48_32, h48_40] at hmem
    exact sep_mp (by sep_ac) hmem
  have hn0 : sp + (0 + (0 : Int64)).toBitVec = sp := BitVec.add_zero sp
  have hn1 : (8 + (0 : Int64)).toBitVec = 8#64 := rfl
  have hn2 : (16 + (0 : Int64)).toBitVec = 16#64 := rfl
  have hn3 : (24 + (0 : Int64)).toBitVec = 24#64 := rfl
  have hn4 : (32 + (0 : Int64)).toBitVec = 32#64 := rfl
  have hn5 : (40 + (0 : Int64)).toBitVec = 40#64 := rfl
  have hn6 : (48 + (0 : Int64)).toBitVec = 48#64 := rfl
  have hn7 : (56 + (0 : Int64)).toBitVec = 56#64 := rfl
  have hn8 : (64 + (0 : Int64)).toBitVec = 64#64 := rfl
  have hn9 : (72 + (0 : Int64)).toBitVec = 72#64 := rfl
  have hn10 : (80 + (0 : Int64)).toBitVec = 80#64 := rfl
  have hn11 : (88 + (0 : Int64)).toBitVec = 88#64 := rfl
  refine sqr_adx_p1_r0 (base := 0) (isInfixAt_split_take hk_sq) hreg
    (R := Owned 8 sp ⋆ Owned 8 (sp + 24#64) ⋆ Owned 8 (sp + 32#64) ⋆ Owned 8 (sp + 40#64) ⋆
          Owned 8 (sp + 48#64) ⋆ Owned 8 (sp + 56#64) ⋆ Owned 8 (sp + 64#64) ⋆
          Owned 8 (sp + 72#64) ⋆ Owned 8 (sp + 80#64) ⋆ Owned 8 (sp + 88#64) ⋆ P)
    (by rw [hn1, hn2]; exact sep_mp (by sep_ac) hsplit) ?_
  intro g0 sg0 m0 t1 t2 u2 u3 u4 u5 hr0 hsp0 hdi0 hbp0 hu2 hu3 hu4 hu5 hm0 heq0
  rw [hn1, hn2] at hm0
  refine sqr_adx_p1_r1 (base := 0) (isInfixAt_slice (m := 13) (len := 19) (by rw [sqrAdxProg_len]; decide) rfl hk_sq)
    hr0 hu2 hu3 hu4 hu5
    (R := Owned 8 sp ⋆ Word64At (sp + 8#64) t1 ⋆ Word64At (sp + 16#64) t2 ⋆
          Owned 8 (sp + 40#64) ⋆ Owned 8 (sp + 48#64) ⋆ Owned 8 (sp + 56#64) ⋆
          Owned 8 (sp + 64#64) ⋆ Owned 8 (sp + 72#64) ⋆ Owned 8 (sp + 80#64) ⋆
          Owned 8 (sp + 88#64) ⋆ P)
    (by rw [hsp0, hn3, hn4]; exact sep_mp (by sep_ac) hm0) ?_
  intro g1 sg1 m1 t3 t4 v4 v5 v6 hr1 hsp1 hdi1 hbp1 hv4 hv5 hv6 hm1 heq1
  rw [hsp0] at hsp1 hm1; rw [hdi0] at hdi1; rw [hbp0] at hbp1
  rw [hn3, hn4] at hm1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine sqr_adx_p1_r2 (base := 0) (isInfixAt_slice (m := 32) (len := 16) (by rw [sqrAdxProg_len]; decide) rfl hk_sq)
    hr1 hv4 hv5 hv6
    (R := Owned 8 sp ⋆ Word64At (sp + 8#64) t1 ⋆ Word64At (sp + 16#64) t2 ⋆
          Word64At (sp + 24#64) t3 ⋆ Word64At (sp + 32#64) t4 ⋆ Owned 8 (sp + 56#64) ⋆
          Owned 8 (sp + 64#64) ⋆ Owned 8 (sp + 72#64) ⋆ Owned 8 (sp + 80#64) ⋆
          Owned 8 (sp + 88#64) ⋆ P)
    (by rw [hsp1, hn5, hn6]; exact sep_mp (by sep_ac) hm1) ?_
  intro g2 sg2 m2 t5 t6 q6 q7 hr2 hsp2 hdi2 hbp2 hq6 hq7 hm2 heq2
  rw [hsp1] at hsp2 hm2; rw [hdi1] at hdi2; rw [hbp1] at hbp2
  rw [hn5, hn6] at hm2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine sqr_adx_p1_r34 (base := 0)
    (isInfixAt_slice (m := 48) (len := 13) (by rw [sqrAdxProg_len]; decide) rfl hk_sq)
    (by rw [Nat.add_assoc]; exact isInfixAt_slice (m := 61) (len := 7) (by rw [sqrAdxProg_len]; decide) rfl hk_sq)
    hr2 hq6 hq7
    (R := Owned 8 sp ⋆ Word64At (sp + 8#64) t1 ⋆ Word64At (sp + 16#64) t2 ⋆
          Word64At (sp + 24#64) t3 ⋆ Word64At (sp + 32#64) t4 ⋆ Word64At (sp + 40#64) t5 ⋆
          Word64At (sp + 48#64) t6 ⋆ Owned 8 (sp + 88#64) ⋆ P)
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
  refine sqr_adx_phase2 (base := 0) hk_sq hr3 (R := P)
    (by rw [hsp3, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11]; exact sep_mp (by sep_ac) hm3) hupper ?_
  intro g4 sg4 m4 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 hsp4 hdi4 hbp4 hm4 hsq
  rw [hsp3] at hsp4 hm4; rw [hdi3] at hdi4; rw [hbp3] at hbp4
  rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11] at hm4
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let wLo : Limbs6 := ⟨w0, w1, w2, w3, w4, w5⟩
  let wHi : Limbs6 := ⟨w6, w7, w8, w9, w10, w11⟩
  have hm4_lh : m4 =⋆ Limbs6At sp wLo ⋆ Limbs6At (sp + 48#64) wHi ⋆ P := by
    dsimp only [Limbs6At, wLo, wHi]; rw [h48_8, h48_16, h48_24, h48_32, h48_40]
    exact sep_mp (by sep_ac) hm4
  have hsq_lh : (wLo.toNat : ℤ) + 2 ^ 384 * (wHi.toNat : ℤ) = (a.toNat : ℤ) * (a.toNat : ℤ) := by
    generalize a.toNat = an at hsq ⊢
    dsimp only [wLo, wHi, Limbs6.toNat]; push_cast at hsq ⊢; linear_combination hsq
  refine ord_sqr_adx_reduce12 hk hlord hlordc hlordk ha hsq_lh
    (by rw [hsp4]; exact hm4_lh) hp_ord hp_c hp_k ?_
  intro res g5 s5 hcan hfqm hrl5 hg5_sp hg5_di hg5_bp
  refine step_dec_r (List.IsInfixAt.getElem?_eq hk (i := 293) (by rw [sl_len]; omega) sl_dec) ?_
  intro s6 hzf; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hown1 := limbs6_to_owned48 (a := sp) (x := wLo)
    (R := Limbs6At (sp + 48#64) wHi ⋆ P) (sep_mp (by sep_ac) hm4_lh)
  have hown2 := limbs6_to_owned48 (a := sp + 48#64) (x := wHi)
    (R := Owned 48 sp ⋆ P) (sep_mp (by sep_ac) hown1)
  have hbp_eq : g5.rbp = s.regs.rbp := hg5_bp.trans hbp4
  exact hcont res _ s6 m4 hcan hfqm
    (by simpa only [RegLimbs, Reg64s.set64] using hrl5)
    (by change g5.rsp = s.regs.rsp; exact hg5_sp.trans hsp4)
    (by change g5.rdi = s.regs.rdi; exact hg5_di.trans hdi4)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hbp_eq])
    (by rw [hzf]; dsimp only [Reg64s.get64]; rw [hbp_eq])
    (sep_mp (by sep_ac) hown2)

private theorem ord_sqr_adx_loop {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmC.ord_sqr_mont_adx.IsInfixAt prog k)
    {lord lordc lordk : Int64}
    {P R_ord R_c R_k : DataMem → Prop}
    (hlord  : prog.toExecutable.labels.label? ".Lord"  = some lord)
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk)
    (hp_ord : ∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord)
    (hp_c   : ∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c)
    (hp_k   : ∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k) :
    ∀ (m : ℕ) (s : MachineData) (a : Limbs6),
      m + 1 < 2 ^ 64 →
      a.CanonicalOrd →
      RegLimbs s.regs = a →
      s.regs.rbp.toBitVec = BitVec.ofNat 64 (m + 1) →
      (s.dmem =⋆ Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ P) →
      Eventually (step1 prog.toExecutable)
        (fun st =>
          st.pc = prog.toExecutable.addrOf (k + 295) ∧
          ∃ res : Limbs6,
            res.CanonicalOrd ∧
            res.toFqMont = a.toFqMont ^ (2 ^ (m + 1)) ∧
            RegLimbs st.data.regs = res ∧
            st.data.regs.rsp = s.regs.rsp ∧
            st.data.regs.rdi = s.regs.rdi ∧
            st.data.df = s.df ∧
            st.data.dmem =⋆ Owned 48 s.regs.rsp.toBitVec ⋆
              Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ P)
        ⟨s, prog.toExecutable.addrOf (k + 18)⟩ := by
  intro m
  induction m with
  | zero =>
    intro s a _ ha hreg hbp hmem
    refine ord_sqr_adx_iter hk hlord hlordc hlordk ha hreg hmem hp_ord hp_c hp_k ?_
    intro res g st' m' hcan hfqm hrl hsp hdi _ hzf hm'
    have hzf_true : st'.zf = true := by rw [hzf, hbp]; decide
    refine step_jnz_fallthrough (List.IsInfixAt.getElem?_eq hk (i := 294) (by rw [sl_len]; omega) sl_jnz) hzf_true ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    exact .done _ ⟨rfl, res, hcan, by simpa [sq] using hfqm, hrl, hsp, hdi, rfl, hm'⟩
  | succ m' ih =>
    intro s a hlt ha hreg hbp hmem
    refine ord_sqr_adx_iter hk hlord hlordc hlordk ha hreg hmem hp_ord hp_c hp_k ?_
    intro res g st' dm' hcan hfqm hrl hsp hdi hbp' hzf hm'
    have hdec_eq : s.regs.rbp.toBitVec - 1#64 = BitVec.ofNat 64 (m' + 1) := by
      rw [hbp, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          show BitVec.ofNat 64 1 + -1#64 = 0#64 from rfl, BitVec.add_zero]
    have hzf_false : st'.zf = false := by
      rw [hzf, hdec_eq]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
    refine step_jnz_taken (List.IsInfixAt.getElem?_eq hk (i := 294) (by rw [sl_len]; omega) sl_jnz) (Kraken.label?_of_infix hk (by decide) sl_loopl) hzf_false ?_
    refine eventually_weaken _ _ _ _ ?_
      (ih _ res (by omega) hcan hrl (hbp'.trans hdec_eq) (by rw [hsp]; exact hm'))
    rintro st ⟨hpc, final, hfc, hff, hfrl, hfsp, hfdi, hfdf, hfm⟩
    rw [hsp] at hfsp hfm; rw [hdi] at hfdi
    exact ⟨hpc, final, hfc, hff.trans (ord_pow2_step (m' + 1) hfqm), hfrl, hfsp, hfdi, hfdf, hfm⟩

theorem ord_sqr_mont_adx_core {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmC.ord_sqr_mont_adx.IsInfixAt prog k)
    {t : MachineData} {a old : Limbs6} {rep : ℕ} {lord lordc lordk ra : Int64}
    {P R_ord R_c R_k R_a R_write : DataMem → Prop}
    (hlord  : prog.toExecutable.labels.label? ".Lord"  = some lord)
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk)
    (hrep_pos : 1 ≤ rep) (hrep_lt : rep < 2 ^ 64)
    (hrdx : t.regs.rdx.toBitVec = BitVec.ofNat 64 rep)
    (ha : a.CanonicalOrd)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 152 t.regs.rsp.toBitVec ⋆ P))
    (hp_ord   : ∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord)
    (hp_c     : ∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c)
    (hp_k     : ∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k)
    (hp_a     : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a)
    (hp_write : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.CanonicalOrd ∧
          res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.df = false ∧
          SysV.SavedRegs t st.data ∧
          st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
            Reserve 152 t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  let sp := t.regs.rsp.toBitVec
  rw [reserve152_eq] at hmem
  rw [show k = k + 0 from rfl]
  refine step_label (List.IsInfixAt.getElem?_eq hk (by rw [sl_len]; omega) sl_lbl0) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_push6_callee_saved
    (isInfixAt_slice (m := 1) (len := 6) (by rw [sl_len]; omega) sl_push6 hk)
    (R := RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 48 (sp - 152#64) ⋆ P)
    (sep_mp (by dsimp only [sp]; sep_ac) hmem) ?_
  intro m_p hm_p
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sub_ri_add (List.IsInfixAt.getElem?_eq hk (by rw [sl_len]; omega) sl_subrsp) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_label (List.IsInfixAt.getElem?_eq hk (by rw [sl_len]; omega) sl_lbl8) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  let P' := sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ P
  have hmp_a : m_p =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
      ((sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 48 (sp - 152#64)) ⋆ R_a) :=
    sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_a (sep_mp (sep_comm _ _) (sep_mp (by dsimp only [sv, sp]; sep_ac) hm_p)))
  refine step_load6_rsi
    (isInfixAt_slice (m := 9) (len := 6) (by rw [sl_len]; omega) sl_load6 hk) hmp_a ?_
  intro g_ld hrl_ld hsp_ld hdi_ld hrdx_ld
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by rw [sl_len]; omega) sl_movbp) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_jmp_lbl (List.IsInfixAt.getElem?_eq hk (by rw [sl_len]; omega) sl_jmp) (Kraken.label?_of_infix hk (by decide) sl_loopl) ?_
  have hsp152 : sp - 48#64 - ((96 : Int64) + 8).toBitVec = sp - 152#64 := by
    rw [show ((96 : Int64) + 8).toBitVec = 104#64 from rfl, BitVec.sub_sub]; rfl
  have hsp104 : sp - 152#64 + 48#64 = sp - 104#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have hsp_back : sp - 152#64 + (152 : Int64).toBitVec = sp := by
    rw [show (152 : Int64).toBitVec = 152#64 from rfl, BitVec.sub_add_cancel]
  obtain ⟨m, rfl⟩ : ∃ m, rep = m + 1 := ⟨rep - 1, by omega⟩
  refine eventually_trans _ _ _ _
    (ord_sqr_adx_loop hk hlord hlordc hlordk (P := P')
      (R_ord := (sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)) ⋆ R_ord)
      (R_c := (sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)) ⋆ R_c)
      (R_k := (sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)) ⋆ R_k)
      (fun _ h => sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_ord (sep_mp (sep_comm _ _) h)))
      (fun _ h => sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_c (sep_mp (sep_comm _ _) h)))
      (fun _ h => sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_k (sep_mp (sep_comm _ _) h)))
      m _ a hrep_lt ha
      (by simpa only [RegLimbs, Reg64s.set64] using hrl_ld)
      (by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec, Reg64s.get64]; rw [hrdx_ld]; exact hrdx)
      (by change m_p =⋆ Owned 48 g_ld.rsp.toBitVec ⋆ Owned 48 (g_ld.rsp.toBitVec + 48#64) ⋆ P'
          rw [hsp_ld]; dsimp only [UInt64.toBitVec_ofBitVec]; rw [hsp152, hsp104]
          exact sep_mp (by dsimp only [P', sv, sp]; sep_ac) hm_p)) ?_
  rintro ⟨s_end, pc_end⟩ ⟨hpc_e, res, hcan, hpow, hrl_e, hsp_e, hdi_e, hdf_e, hm_e⟩
  dsimp only at hpc_e hrl_e hsp_e hdi_e hdf_e hm_e
  rw [hpc_e]
  have hsp_e' : s_end.regs.rsp.toBitVec = sp - 152#64 := by
    have := congrArg UInt64.toBitVec hsp_e
    dsimp only [Reg64s.set64] at this
    rw [hsp_ld] at this; dsimp only [UInt64.toBitVec_ofBitVec] at this
    exact this.trans hsp152
  have hdi_e' : s_end.regs.rdi = t.regs.rdi := hdi_e.trans hdi_ld
  have hm_e' : s_end.dmem =⋆ Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆ P' := by
    have h0 : g_ld.rsp.toBitVec = sp - 152#64 := by
      rw [hsp_ld]; dsimp only [UInt64.toBitVec_ofBitVec]; exact hsp152
    simpa only [Reg64s.set64, h0, hsp104] using hm_e

  refine step_store6_rdi
    (isInfixAt_slice (m := 295) (len := 6) (by rw [sl_len]; omega) sl_store hk)
    (old := old)
    (F := (Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)) ⋆ R_write)
    (by rw [hdi_e']; exact sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _))) (sep_lift_right hp_write (sep_mp (sep_comm _ _) (sep_mp (by dsimp only [P']; sep_ac) hm_e')))) ?_
  intro m_out hm_out
  rw [hdi_e', hrl_e] at hm_out
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_lea_disp (List.IsInfixAt.getElem?_eq hk (i := 301) (by rw [sl_len]; omega) sl_leasi) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]

  refine eventually_weaken _ _ _ _ ?_
    (step_restore6_and_ret
      (isInfixAt_slice (m := 302) (len := 9) (by rw [sl_len]; omega) sl_rest6 hk)
      (t0 := t) (ra := ra)
      (R := Owned 8 (sp - 56#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 48 (sp - 152#64) ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      (by dsimp only [UInt64.toBitVec_ofBitVec]; rw [hsp_e', hsp_back])
      (hdf_e.trans hdf)
      (sep_mp (by dsimp only [sv, sp]; sep_ac) hm_out))
  rintro st ⟨hpc', hrsp', hdf', hsaved', hm'⟩
  rw [reserve152_eq]
  exact ⟨hpc', res, hcan, hpow, hrsp', hdf', hsaved', sep_mp (by dsimp only [sp]; sep_ac) hm'⟩

theorem ecp_nistz384_ord_sqr_mont_adx_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmC.ord_sqr_mont_adx.IsInfixAt prog k)
    (a old : Limbs6) (rep : ℕ) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : prog.toExecutable.labels.label? ".Lord"  = some lord)
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk) :
    CallSpec prog "ecp_nistz384_ord_sqr_mont_adx" ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧
        SysV.Call 152 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hpos, hlt, hrdx, ha, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (ord_sqr_mont_adx_core hk hlord hlordc hlordk hpos hlt hrdx ha hdf hmem
      (R_ord := LordCAt lordc.toBitVec ⋆ LordKAt lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_c := LordAt lord.toBitVec ⋆ LordKAt lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_k := LordAt lord.toBitVec ⋆ LordCAt lordc.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_a := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
        Limbs6At t.regs.rsi.toBitVec a ⋆ R)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hpow, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hpow, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_ord_sqr_mont_adx_inplace_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmC.ord_sqr_mont_adx.IsInfixAt prog k)
    (a : Limbs6) (rep : ℕ) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : prog.toExecutable.labels.label? ".Lord"  = some lord)
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk) :
    CallSpec prog "ecp_nistz384_ord_sqr_mont_adx" ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 152 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hpos, hlt, hrdx, ha, heq, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (ord_sqr_mont_adx_core hk hlord hlordc hlordk hpos hlt hrdx ha hdf hmem (old := a)
      (R_ord := LordCAt lordc.toBitVec ⋆ LordKAt lordk.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_c := LordAt lord.toBitVec ⋆ LordKAt lordk.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_k := LordAt lord.toBitVec ⋆ LordCAt lordc.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_a := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆ R)
      (R_write := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆ R)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => sep_mp (by dsimp only [OrdConstsAt]; sep_ac) h)
      (fun _ h => by rw [← heq]; exact sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hcan, hpow, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hpow, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

end P384.OrdSqrMontADX
