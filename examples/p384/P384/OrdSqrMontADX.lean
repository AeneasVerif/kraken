import P384.SqrMontADXSq
import P384.OrdRed
import P384.OrdEpilogue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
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

private theorem load6_rsi_spec {L : Labels} [WellFormedLayout load6RsiProg]
    {a : Limbs6} {R : DataMem → Prop} :
    FragmentSpec load6RsiProg
      (fun s => s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ R)
      (fun s s' =>
        ∃ regs' : Reg64s,
          s' = { s with regs := regs' } ∧
          RegLimbs regs' = a ∧
          regs'.rsp = s.regs.rsp ∧
          regs'.rdi = s.regs.rdi ∧
          regs'.rdx = s.regs.rdx) L :=
  FragmentSpec.of_addrOf_zero fun s ha => by
    refine step_mov_rm rfl (val := a.l0)
      (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 ha) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := a.l1)
      (by dsimp only [Reg64s.get64]; rw [norm_off8]; exact limbs6_p1 ha) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := a.l2)
      (by dsimp only [Reg64s.get64]; rw [norm_off16]; exact limbs6_p2 ha) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := a.l3)
      (by dsimp only [Reg64s.get64]; rw [norm_off24]; exact limbs6_p3 ha) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := a.l4)
      (by dsimp only [Reg64s.get64]; rw [norm_off32]; exact limbs6_p4 ha) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    refine step_mov_rm rfl (val := a.l5)
      (by dsimp only [Reg64s.get64]; rw [norm_off40]; exact limbs6_p5 ha) ?_
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
    exact Eventually.done _ ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩

private theorem ordSqrRed1Adx_spec {L : Labels}
    {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    [WellFormedLayout (ordRedAdxProg rx r1 r2 r3 r4 r5 r6 r7)]
    (hn : ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup)
    (h_sp : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rsp ≠ r)
    (h_di : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rdi ≠ r)
    (h_bp : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rbp ≠ r)
    {x y1 y2 y3 y4 y5 y6 y7 sp r_ptr bp : BitVec 64}
    {lordc lordk : Int64} {Rc Rk : DataMem → Prop}
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    FragmentSpec (ordRedAdxProg rx r1 r2 r3 r4 r5 r6 r7)
      (fun s =>
        (s.dmem =⋆ LordCAt lordc.toBitVec ⋆ Rc) ∧
        (s.dmem =⋆ LordKAt lordk.toBitVec ⋆ Rk) ∧
        s.regs.get64 rx = x ∧ s.regs.get64 r1 = y1 ∧
        s.regs.get64 r2 = y2 ∧ s.regs.get64 r3 = y3 ∧
        s.regs.get64 r4 = y4 ∧ s.regs.get64 r5 = y5 ∧
        s.regs.get64 r6 = y6 ∧ s.regs.get64 r7 = y7 ∧
        s.regs.get64 .rsp = sp ∧ s.regs.get64 .rdi = r_ptr ∧ s.regs.get64 .rbp = bp ∧
        x.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat +
          2 ^ 256 * y4.toNat + 2 ^ 320 * y5.toNat + 2 ^ 384 * y6.toNat + 2 ^ 448 * y7.toNat < 2 ^ 384)
      (fun s s' =>
        ∃ (g : Reg64s) (sg : StatusFlags) (u1 u2 u3 u4 u5 u6 u7 : BitVec 64),
          s' = { s with regs := g, status := sg } ∧
          g.get64 r1 = u1 ∧ g.get64 r2 = u2 ∧ g.get64 r3 = u3 ∧ g.get64 r4 = u4 ∧
          g.get64 r5 = u5 ∧ g.get64 r6 = u6 ∧ g.get64 r7 = u7 ∧ g.get64 rx = 0#64 ∧
          g.get64 .rsp = sp ∧ g.get64 .rdi = r_ptr ∧ g.get64 .rbp = bp ∧
          2 ^ 64 * ((u1.toNat : ℤ) + 2 ^ 64 * (u2.toNat : ℤ) + 2 ^ 128 * (u3.toNat : ℤ) +
              2 ^ 192 * (u4.toNat : ℤ) + 2 ^ 256 * (u5.toNat : ℤ) +
              2 ^ 320 * (u6.toNat : ℤ) + 2 ^ 384 * (u7.toNat : ℤ)) =
            (x.toNat : ℤ) + 2 ^ 64 * (y1.toNat : ℤ) + 2 ^ 128 * (y2.toNat : ℤ) +
              2 ^ 192 * (y3.toNat : ℤ) + 2 ^ 256 * (y4.toNat : ℤ) +
              2 ^ 320 * (y5.toNat : ℤ) + 2 ^ 384 * (y6.toNat : ℤ) + 2 ^ 448 * (y7.toNat : ℤ) +
              ((x * nK_bv).toNat : ℤ) * (n : ℤ) ∧
          u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
            2 ^ 256 * u5.toNat + 2 ^ 320 * u6.toNat + 2 ^ 384 * u7.toNat +
            2 ^ 448 * (0#64 : BitVec 64).toNat < 2 ^ 384) L := by
  rintro s ⟨hmem_c, hmem_k, hx, h1, h2, h3, h4, h5, h6, h7, hsp, hdi, hbp, hS_lt⟩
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
    have h1' := ord_red_bound_sqr (x * nK_bv) hS_lt
    have h2' : (2 ^ 448 : ℕ) < 2 ^ 512 := by norm_num
    omega
  refine eventually_weaken _ _ _ _ ?_
    (ordRedAdxProg_spec hn hlordc hlordk (Rc := Rc) (Rk := Rk) s
      ⟨hmem_c, hmem_k, by rw [hx, h1, h2, h3, h4, h5, h6, h7]; exact hrb⟩)
  rintro st ⟨hpc, g, sg, u1, u2, u3, u4, u5, u6, u7, hst, hgx, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hfg, hred⟩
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
  refine ⟨hpc, g, sg, u1, u2, u3, u4, u5, u6, u7, hst, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hgx,
    ((hfg .rsp (by decide) (by decide) (by decide) (by decide)
      (h_sp _ (by simp)) (h_sp _ (by simp)) (h_sp _ (by simp)) (h_sp _ (by simp))
      (h_sp _ (by simp)) (h_sp _ (by simp)) (h_sp _ (by simp)) (h_sp _ (by simp))).trans hsp),
    ((hfg .rdi (by decide) (by decide) (by decide) (by decide)
      (h_di _ (by simp)) (h_di _ (by simp)) (h_di _ (by simp)) (h_di _ (by simp))
      (h_di _ (by simp)) (h_di _ (by simp)) (h_di _ (by simp)) (h_di _ (by simp))).trans hdi),
    ((hfg .rbp (by decide) (by decide) (by decide) (by decide)
      (h_bp _ (by simp)) (h_bp _ (by simp)) (h_bp _ (by simp)) (h_bp _ (by simp))
      (h_bp _ (by simp)) (h_bp _ (by simp)) (h_bp _ (by simp)) (h_bp _ (by simp))).trans hbp),
    hred',
    by simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero]; exact hout⟩

private theorem ord_sqr_adx_reduce12 {L : Labels} [WellFormedLayout AsmC.ord_sqr_mont_adx]
    {s : MachineData} {a wLo wHi : Limbs6} {lord lordc lordk : Int64}
    {P R_ord R_c R_k : DataMem → Prop} {post : @Post MachineState}
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk)
    (ha : a.CanonicalOrd)
    (hsq : (wLo.toNat : ℤ) + 2 ^ 384 * (wHi.toNat : ℤ) = (a.toNat : ℤ) * (a.toNat : ℤ))
    (hmem : s.dmem =⋆ Limbs6At s.regs.rsp.toBitVec wLo ⋆
                      Limbs6At (s.regs.rsp.toBitVec + 48#64) wHi ⋆ P)
    (hp_ord : ∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord)
    (hp_c   : ∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c)
    (hp_k   : ∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k)
    (hcont : ∀ (res : Limbs6) (s' : MachineData),
      res.CanonicalOrd →
      res.toFqMont = a.toFqMont * a.toFqMont →
      RegLimbs s'.regs = res →
      s'.regs.rsp = s.regs.rsp →
      s'.regs.rdi = s.regs.rdi →
      s'.regs.rbp = s.regs.rbp →
      s'.df = s.df →
      s'.zmms = s.zmms →
      s'.dmem = s.dmem →
      Eventually (step1 AsmC.ord_sqr_mont_adx.toExecutable L) post
        ⟨s', AsmC.ord_sqr_mont_adx.toExecutable.addrOf 293⟩) :
    Eventually (step1 AsmC.ord_sqr_mont_adx.toExecutable L) post
      ⟨s, AsmC.ord_sqr_mont_adx.toExecutable.addrOf 145⟩ := by
  let sp := s.regs.rsp.toBitVec
  have hmem_lh : s.dmem =⋆ (Limbs6At sp wLo ⋆ Limbs6At (sp + 48#64) wHi) ⋆ P := by
    ecancel using hmem
  have hm_ord := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _)))
    (sep_lift_right hp_ord (sep_mp (sep_comm _ _) hmem_lh))
  have hm_c   := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _)))
    (sep_lift_right hp_c (sep_mp (sep_comm _ _) hmem_lh))
  have hm_k   := sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _)))
    (sep_lift_right hp_k (sep_mp (sep_comm _ _) hmem_lh))
  kfrag (ord_load_lo6_spec (lo := wLo) (R := Limbs6At (sp + 48#64) wHi ⋆ P))
    (by ecancel using hmem)
  rintro _ ⟨st_ld, rfl⟩
  have hlo_lt : wLo.l0.toNat + 2 ^ 64 * wLo.l1.toNat + 2 ^ 128 * wLo.l2.toNat +
      2 ^ 192 * wLo.l3.toNat + 2 ^ 256 * wLo.l4.toNat + 2 ^ 320 * wLo.l5.toNat +
      2 ^ 384 * (0#64 : BitVec 64).toNat + 2 ^ 448 * (0#64 : BitVec 64).toNat < 2 ^ 384 := by
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero]
    exact wLo.toNat_lt
  kfrag (ordSqrRed1Adx_spec (rx := .r8) (r1 := .r9) (r2 := .r10) (r3 := .r11)
      (r4 := .r12) (r5 := .r13) (r6 := .r14) (r7 := .r15)
      (by decide) (by decide) (by decide) (by decide)
      (x := wLo.l0) (y1 := wLo.l1) (y2 := wLo.l2) (y3 := wLo.l3)
      (y4 := wLo.l4) (y5 := wLo.l5) (y6 := 0#64) (y7 := 0#64)
      (sp := sp) (r_ptr := s.regs.rdi.toBitVec) (bp := s.regs.rbp.toBitVec)
      hlordc hlordk)
    ⟨hm_c, hm_k, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlo_lt⟩
  rintro _ ⟨g1, _, x1, y11, y12, y13, y14, y15, y16, rfl,
    hg1_9, hg1_10, hg1_11, hg1_12, hg1_13, hg1_14, hg1_15, hg1_8,
    hg1_sp, hg1_di, hg1_bp, hr0, hlt1⟩
  kfrag (ordSqrRed1Adx_spec (rx := .r9) (r1 := .r10) (r2 := .r11) (r3 := .r12)
      (r4 := .r13) (r5 := .r14) (r6 := .r15) (r7 := .r8)
      (by decide) (by decide) (by decide) (by decide) hlordc hlordk)
    ⟨hm_c, hm_k, hg1_9, hg1_10, hg1_11, hg1_12, hg1_13, hg1_14, hg1_15, hg1_8,
     hg1_sp, hg1_di, hg1_bp, hlt1⟩
  rintro _ ⟨g2, _, x2, y21, y22, y23, y24, y25, y26, rfl,
    hg2_10, hg2_11, hg2_12, hg2_13, hg2_14, hg2_15, hg2_8, hg2_9,
    hg2_sp, hg2_di, hg2_bp, hr1, hlt2⟩
  kfrag (ordSqrRed1Adx_spec (rx := .r10) (r1 := .r11) (r2 := .r12) (r3 := .r13)
      (r4 := .r14) (r5 := .r15) (r6 := .r8) (r7 := .r9)
      (by decide) (by decide) (by decide) (by decide) hlordc hlordk)
    ⟨hm_c, hm_k, hg2_10, hg2_11, hg2_12, hg2_13, hg2_14, hg2_15, hg2_8, hg2_9,
     hg2_sp, hg2_di, hg2_bp, hlt2⟩
  rintro _ ⟨g3, _, x3, y31, y32, y33, y34, y35, y36, rfl,
    hg3_11, hg3_12, hg3_13, hg3_14, hg3_15, hg3_8, hg3_9, hg3_10,
    hg3_sp, hg3_di, hg3_bp, hr2, hlt3⟩
  kfrag (ordSqrRed1Adx_spec (rx := .r11) (r1 := .r12) (r2 := .r13) (r3 := .r14)
      (r4 := .r15) (r5 := .r8) (r6 := .r9) (r7 := .r10)
      (by decide) (by decide) (by decide) (by decide) hlordc hlordk)
    ⟨hm_c, hm_k, hg3_11, hg3_12, hg3_13, hg3_14, hg3_15, hg3_8, hg3_9, hg3_10,
     hg3_sp, hg3_di, hg3_bp, hlt3⟩
  rintro _ ⟨g4, _, x4, y41, y42, y43, y44, y45, y46, rfl,
    hg4_12, hg4_13, hg4_14, hg4_15, hg4_8, hg4_9, hg4_10, hg4_11,
    hg4_sp, hg4_di, hg4_bp, hr3, hlt4⟩
  kfrag (ordSqrRed1Adx_spec (rx := .r12) (r1 := .r13) (r2 := .r14) (r3 := .r15)
      (r4 := .r8) (r5 := .r9) (r6 := .r10) (r7 := .r11)
      (by decide) (by decide) (by decide) (by decide) hlordc hlordk)
    ⟨hm_c, hm_k, hg4_12, hg4_13, hg4_14, hg4_15, hg4_8, hg4_9, hg4_10, hg4_11,
     hg4_sp, hg4_di, hg4_bp, hlt4⟩
  rintro _ ⟨g5, _, x5, y51, y52, y53, y54, y55, y56, rfl,
    hg5_13, hg5_14, hg5_15, hg5_8, hg5_9, hg5_10, hg5_11, hg5_12,
    hg5_sp, hg5_di, hg5_bp, hr4, hlt5⟩
  kfrag (ordSqrRed1Adx_spec (rx := .r13) (r1 := .r14) (r2 := .r15) (r3 := .r8)
      (r4 := .r9) (r5 := .r10) (r6 := .r11) (r7 := .r12)
      (by decide) (by decide) (by decide) (by decide) hlordc hlordk)
    ⟨hm_c, hm_k, hg5_13, hg5_14, hg5_15, hg5_8, hg5_9, hg5_10, hg5_11, hg5_12,
     hg5_sp, hg5_di, hg5_bp, hlt5⟩
  rintro _ ⟨g6, _, f0, f1, f2, f3, f4, f5, f6, rfl,
    hg6_14, hg6_15, hg6_8, hg6_9, hg6_10, hg6_11, hg6_12, _,
    hg6_sp, hg6_di, hg6_bp, hr5, hlt6⟩
  have hf6_zero : f6 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero] at hlt6 ⊢
    omega
  let acc : Limbs6 := ⟨f0, f1, f2, f3, f4, f5⟩
  kfrag (ord_add_hi6_spec (acc := acc) (hi := wHi) (R := Limbs6At sp wLo ⋆ P))
    ⟨by dsimp only [RegLimbs, acc]
        rw [show g6.r14.toBitVec = f0 from hg6_14, show g6.r15.toBitVec = f1 from hg6_15,
            show g6.r8.toBitVec = f2 from hg6_8, show g6.r9.toBitVec = f3 from hg6_9,
            show g6.r10.toBitVec = f4 from hg6_10, show g6.r11.toBitVec = f5 from hg6_11],
     by rw [show g6.r12.toBitVec = f6 from hg6_12, hf6_zero],
     by rw [show g6.rsp.toBitVec = sp from hg6_sp]; ecancel using hmem⟩
  rintro _ ⟨sum, u6, _, hadd, rfl⟩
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
  kfrag (ord_reduce_spec (u := sum) (u6 := u6) hlord hlt2n) ⟨rfl, rfl, hm_ord⟩
  rintro s7 ⟨res, borrow, hcan, hres_nat, hrl7, hg7_di, hg7_bp, hg7_sp, h7_df, h7_zm, h7_dm⟩
  have ⟨_, hfqm⟩ := ord_canonical_toFqMont (ord_mont_toFq hmont hres_nat)
  exact hcont res s7 hcan hfqm hrl7
    (hg7_sp.trans (UInt64.eq_of_toBitVec_eq hg6_sp))
    (hg7_di.trans (UInt64.eq_of_toBitVec_eq hg6_di))
    (hg7_bp.trans (UInt64.eq_of_toBitVec_eq hg6_bp))
    h7_df h7_zm h7_dm

private theorem ord_sqr_adx_iter {L : Labels} [WellFormedLayout AsmC.ord_sqr_mont_adx]
    {s : MachineData} {a : Limbs6} {lord lordc lordk : Int64}
    {P R_ord R_c R_k : DataMem → Prop} {post : @Post MachineState}
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk)
    (ha : a.CanonicalOrd)
    (hreg : RegLimbs s.regs = a)
    (hmem : s.dmem =⋆ Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ P)
    (hp_ord : ∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord)
    (hp_c   : ∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c)
    (hp_k   : ∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k)
    (hcont : ∀ (res : Limbs6) (s' : MachineData),
      res.CanonicalOrd →
      res.toFqMont = a.toFqMont * a.toFqMont →
      RegLimbs s'.regs = res →
      s'.regs.rsp = s.regs.rsp →
      s'.regs.rdi = s.regs.rdi →
      s'.regs.rbp.toBitVec = s.regs.rbp.toBitVec - 1#64 →
      s'.status.zf = (s.regs.rbp.toBitVec - 1#64 == 0#64) →
      s'.df = s.df →
      (s'.dmem =⋆ Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ P) →
      Eventually (step1 AsmC.ord_sqr_mont_adx.toExecutable L) post
        ⟨s', AsmC.ord_sqr_mont_adx.toExecutable.addrOf 294⟩) :
    Eventually (step1 AsmC.ord_sqr_mont_adx.toExecutable L) post
      ⟨s, AsmC.ord_sqr_mont_adx.toExecutable.addrOf 18⟩ := by
  let sp := s.regs.rsp.toBitVec
  refine step_label (k := 18) rfl ?_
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
    ecancel using hmem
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
  kfrag (sqrAdx_spec (base := 0) a P)
    ⟨hreg, by rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11]; exact hsplit⟩
  rintro s4 ⟨hsp4, hdi4, hbp4, hdf4, hzm4, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hm4, hsq⟩
  rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11] at hm4
  let wLo : Limbs6 := ⟨w0, w1, w2, w3, w4, w5⟩
  let wHi : Limbs6 := ⟨w6, w7, w8, w9, w10, w11⟩
  have hm4_lh : s4.dmem =⋆ Limbs6At sp wLo ⋆ Limbs6At (sp + 48#64) wHi ⋆ P := by
    dsimp only [Limbs6At, wLo, wHi]; rw [h48_8, h48_16, h48_24, h48_32, h48_40]
    ecancel using hm4
  have hsq_lh : (wLo.toNat : ℤ) + 2 ^ 384 * (wHi.toNat : ℤ) = (a.toNat : ℤ) * (a.toNat : ℤ) := by
    generalize a.toNat = an at hsq ⊢
    dsimp only [wLo, wHi, Limbs6.toNat]; push_cast at hsq ⊢; linear_combination hsq
  refine ord_sqr_adx_reduce12 hlord hlordc hlordk ha hsq_lh
    (by rw [hsp4]; exact hm4_lh) hp_ord hp_c hp_k ?_
  intro res s5 hcan hfqm hrl5 hg5_sp hg5_di hg5_bp h5_df _ h5_dm
  refine step_dec_r (k := 293) rfl ?_
  intro s6 hzf
  have hown1 := limbs6_to_owned48 (a := sp) (x := wLo)
    (R := Limbs6At (sp + 48#64) wHi ⋆ P) (by ecancel using hm4_lh)
  have hown2 := limbs6_to_owned48 (a := sp + 48#64) (x := wHi)
    (R := Owned 48 sp ⋆ P) (by ecancel using hown1)
  have hbp_eq : s5.regs.rbp = s.regs.rbp := hg5_bp.trans hbp4
  exact hcont res _ hcan hfqm
    (by simpa only [RegLimbs, Reg64s.set64] using hrl5)
    (by change s5.regs.rsp = s.regs.rsp; exact hg5_sp.trans hsp4)
    (by change s5.regs.rdi = s.regs.rdi; exact hg5_di.trans hdi4)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hbp_eq])
    (by rw [hzf]; dsimp only [Reg64s.get64]; rw [hbp_eq])
    (h5_df.trans hdf4)
    (by dsimp only; rw [h5_dm]; ecancel using hown2)

private theorem ord_sqr_adx_loop {L : Labels} [WellFormedLayout AsmC.ord_sqr_mont_adx]
    (hL : AsmC.ord_sqr_mont_adx.toExecutable.labels ⊆ L)
    {lord lordc lordk : Int64}
    {P R_ord R_c R_k : DataMem → Prop}
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk)
    (hp_ord : ∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord)
    (hp_c   : ∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c)
    (hp_k   : ∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k) :
    ∀ (m : ℕ) (s : MachineData) (a : Limbs6),
      m + 1 < 2 ^ 64 →
      a.CanonicalOrd →
      RegLimbs s.regs = a →
      s.regs.rbp.toBitVec = BitVec.ofNat 64 (m + 1) →
      (s.dmem =⋆ Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ P) →
      Eventually (step1 AsmC.ord_sqr_mont_adx.toExecutable L)
        (fun st =>
          st.pc = AsmC.ord_sqr_mont_adx.toExecutable.addrOf 295 ∧
          ∃ res : Limbs6,
            res.CanonicalOrd ∧
            res.toFqMont = a.toFqMont ^ (2 ^ (m + 1)) ∧
            RegLimbs st.data.regs = res ∧
            st.data.regs.rsp = s.regs.rsp ∧
            st.data.regs.rdi = s.regs.rdi ∧
            st.data.df = s.df ∧
            st.data.dmem =⋆ Owned 48 s.regs.rsp.toBitVec ⋆
              Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ P)
        ⟨s, AsmC.ord_sqr_mont_adx.toExecutable.addrOf 18⟩ := by
  have hloop : L.label? ".Loop_ord_sqrx" = some (AsmC.ord_sqr_mont_adx.toExecutable.addrOf 18) :=
    hL _ _ (Kraken.label?_eq_some_addrOf (p := AsmC.ord_sqr_mont_adx) (k := 18) (lbl := ".Loop_ord_sqrx") rfl)
  intro m
  induction m with
  | zero =>
    intro s a _ ha hreg hbp hmem
    refine ord_sqr_adx_iter hlord hlordc hlordk ha hreg hmem hp_ord hp_c hp_k ?_
    intro res s' hcan hfqm hrl hsp hdi _ hzf hdf' hm'
    have hzf_true : s'.status.zf = true := by rw [hzf, hbp]; decide
    refine step_jnz_fallthrough (k := 294) rfl hzf_true ?_
    exact .done _ ⟨rfl, res, hcan, by simpa [sq] using hfqm, hrl, hsp, hdi, hdf', hm'⟩
  | succ m' ih =>
    intro s a hlt ha hreg hbp hmem
    refine ord_sqr_adx_iter hlord hlordc hlordk ha hreg hmem hp_ord hp_c hp_k ?_
    intro res s' hcan hfqm hrl hsp hdi hbp' hzf hdf' hm'
    have hdec_eq : s.regs.rbp.toBitVec - 1#64 = BitVec.ofNat 64 (m' + 1) := by
      rw [hbp, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          show BitVec.ofNat 64 1 + -1#64 = 0#64 from rfl, BitVec.add_zero]
    have hzf_false : s'.status.zf = false := by
      rw [hzf, hdec_eq]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
    refine step_jnz_taken (k := 294) rfl hloop hzf_false ?_
    refine eventually_weaken _ _ _ _ ?_
      (ih s' res (by omega) hcan hrl (hbp'.trans hdec_eq) (by rw [hsp]; exact hm'))
    rintro st ⟨hpc, final, hfc, hff, hfrl, hfsp, hfdi, hfdf, hfm⟩
    rw [hsp] at hfsp hfm; rw [hdi] at hfdi
    exact ⟨hpc, final, hfc, hff.trans (ord_pow2_step (m' + 1) hfqm), hfrl, hfsp, hfdi, hfdf.trans hdf', hfm⟩

theorem ord_sqr_mont_adx_core {L : Labels} [WellFormedLayout AsmC.ord_sqr_mont_adx]
    (hL : AsmC.ord_sqr_mont_adx.toExecutable.labels ⊆ L)
    {t : MachineData} {a old : Limbs6} {rep : ℕ} {lord lordc lordk ra : Int64}
    {P R_ord R_c R_k R_a R_write : DataMem → Prop}
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk)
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
    Eventually (step1 AsmC.ord_sqr_mont_adx.toExecutable L)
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
      ⟨t, AsmC.ord_sqr_mont_adx.toExecutable.addrOf 0⟩ := by
  let sp := t.regs.rsp.toBitVec
  have hloop : L.label? ".Loop_ord_sqrx" = some (AsmC.ord_sqr_mont_adx.toExecutable.addrOf 18) :=
    hL _ _ (Kraken.label?_eq_some_addrOf (p := AsmC.ord_sqr_mont_adx) (k := 18) (lbl := ".Loop_ord_sqrx") rfl)
  rw [reserve152_eq] at hmem
  refine step_label (k := 0) rfl ?_
  kfrag (push6_callee_saved_spec
      (R := RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 48 (sp - 152#64) ⋆ P))
    (by dsimp only [sp] at hmem ⊢; ecancel using hmem)
  rintro _ ⟨m_p, rfl, hm_p⟩
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_sub_ri_add (k := 7) rfl ?_
  intro _; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  refine step_label (k := 8) rfl ?_
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  let P' := sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ P
  have hmp_a : m_p =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
      ((sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 48 (sp - 152#64)) ⋆ R_a) :=
    sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _)))
      (sep_lift_right hp_a (sep_mp (sep_comm _ _) (by dsimp only [sv, sp] at hm_p ⊢; ecancel using hm_p)))
  kfrag (load6_rsi_spec (a := a)) hmp_a
  rintro _ ⟨g_ld, rfl, hrl_ld, hsp_ld, hdi_ld, hrdx_ld⟩
  refine step_mov_rr (k := 15) rfl ?_
  refine step_jmp_lbl (k := 16) rfl hloop ?_
  have hsp152 : sp - 48#64 - ((96 : Int64) + 8).toBitVec = sp - 152#64 := by
    rw [show ((96 : Int64) + 8).toBitVec = 104#64 from rfl, BitVec.sub_sub]; rfl
  have hsp104 : sp - 152#64 + 48#64 = sp - 104#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have hsp_back : sp - 152#64 + (152 : Int64).toBitVec = sp := by
    rw [show (152 : Int64).toBitVec = 152#64 from rfl, BitVec.sub_add_cancel]
  obtain ⟨m, rfl⟩ : ∃ m, rep = m + 1 := ⟨rep - 1, by omega⟩
  refine eventually_trans _ _ _ _
    (ord_sqr_adx_loop hL hlord hlordc hlordk (P := P')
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
          dsimp only [P', sv, sp] at hm_p ⊢; ecancel using hm_p)) ?_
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
  kfrag (ord_store6_rdi_spec (old := old)
      (F := (Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)) ⋆ R_write))
    (by rw [hdi_e']
        exact sep_mp ((sep_assoc _ _ _).trans (congrArg _ (sep_comm _ _)))
          (sep_lift_right hp_write (sep_mp (sep_comm _ _) (by dsimp only [P'] at hm_e'; ecancel using hm_e'))))
  rintro _ ⟨m_out, rfl, hm_out⟩
  rw [hdi_e', hrl_e] at hm_out
  refine step_lea_disp (k := 301) rfl ?_
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
  kret (restore6_and_ret_spec (lbl := ".Lord_sqrx_epilogue") (t0 := t) (ra := ra)
      (R := Owned 8 (sp - 56#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 48 (sp - 152#64) ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R_write))
    ⟨by dsimp only [UInt64.toBitVec_ofBitVec]; rw [hsp_e', hsp_back],
     hdf_e.trans hdf,
     by dsimp only [sv, sp] at hm_out ⊢; ecancel using hm_out⟩
  rintro s' ⟨hrsp', hdf', hsaved', hm'⟩
  rw [reserve152_eq]
  exact ⟨rfl, res, hcan, hpow, hrsp', hdf', hsaved', by dsimp only [sp] at hm' ⊢; ecancel using hm'⟩

theorem ecp_nistz384_ord_sqr_mont_adx_spec (L : Labels) [WellFormedLayout AsmC.ord_sqr_mont_adx]
    (hL : AsmC.ord_sqr_mont_adx.toExecutable.labels ⊆ L)
    (a old : Limbs6) (rep : ℕ) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_sqr_mont_adx ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧
        SysV.Call 152 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_sqr_mont_adx" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro t ⟨hpos, hlt, hrdx, ha, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (ord_sqr_mont_adx_core hL hlord hlordc hlordk hpos hlt hrdx ha hdf hmem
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
      (fun _ h => by dsimp only [OrdConstsAt] at h; ecancel using h)
      (fun _ h => by dsimp only [OrdConstsAt] at h; ecancel using h)
      (fun _ h => by dsimp only [OrdConstsAt] at h; ecancel using h)
      (fun _ h => by ecancel using h)
      (fun _ h => by ecancel using h))
  rintro st ⟨hpc, res, hcan, hpow, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hpow, hrsp, hdf', hsaved, by ecancel using hm⟩

theorem ecp_nistz384_ord_sqr_mont_adx_inplace_spec (L : Labels) [WellFormedLayout AsmC.ord_sqr_mont_adx]
    (hL : AsmC.ord_sqr_mont_adx.toExecutable.labels ⊆ L)
    (a : Limbs6) (rep : ℕ) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_sqr_mont_adx ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 152 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_sqr_mont_adx" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro t ⟨hpos, hlt, hrdx, ha, heq, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (ord_sqr_mont_adx_core hL hlord hlordc hlordk hpos hlt hrdx ha hdf hmem (old := a)
      (R_ord := LordCAt lordc.toBitVec ⋆ LordKAt lordk.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_c := LordAt lord.toBitVec ⋆ LordKAt lordk.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_k := LordAt lord.toBitVec ⋆ LordCAt lordc.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_a := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆ R)
      (R_write := OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆ R)
      (fun _ h => by dsimp only [OrdConstsAt] at h; ecancel using h)
      (fun _ h => by dsimp only [OrdConstsAt] at h; ecancel using h)
      (fun _ h => by dsimp only [OrdConstsAt] at h; ecancel using h)
      (fun _ h => by rw [← heq]; ecancel using h)
      (fun _ h => by ecancel using h))
  rintro st ⟨hpc, res, hcan, hpow, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hpow, hrsp, hdf', hsaved, by ecancel using hm⟩

end P384.OrdSqrMontADX
