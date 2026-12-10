import P384.OrdEpilogue
import P384.OrdInstrRules

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.MontSep
open P384.OrdSpec
open P384.OrdInstrRules
open P384.OrdEpilogue

namespace P384.OrdMontCommon

local macro "ord_frame " h:ident ok:ident hend:ident : tactic =>
  `(tactic| exact Eq.trans (by apply $h <;> first | decide | exact $ok _ (by simp only [List.mem_cons, true_or, or_true])) $hend)

private theorem addrOf_drop_wf (p₁ p₂ : Program) [l : WellFormedLayout (p₁ ++ p₂)] (i : Nat) :
    letI := l.drop p₁
    p₂.toExecutable.addrOf i = (p₁ ++ p₂).toExecutable.addrOf (p₁.length + i) :=
  Kraken.Program.addrOf_drop p₁ p₂ i (l := l.toLayout)

private abbrev OrdRedSpec (L : Labels)
    (redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program)
    (lordc lordk : Int64) : Prop :=
  ∀ {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    [WellFormedLayout (redProg rx r1 r2 r3 r4 r5 r6 r7)],
    ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup →
    ∀ {Rc Rk : DataMem → Prop},
    FragmentSpec (redProg rx r1 r2 r3 r4 r5 r6 r7)
      (fun s =>
        (s.dmem =⋆ LordCAt lordc.toBitVec ⋆ Rc) ∧
        (s.dmem =⋆ LordKAt lordk.toBitVec ⋆ Rk) ∧
        (s.regs.get64 rx).toNat + 2 ^ 64 *
            ((s.regs.get64 r1).toNat + 2 ^ 64 * (s.regs.get64 r2).toNat +
              2 ^ 128 * (s.regs.get64 r3).toNat + 2 ^ 192 * (s.regs.get64 r4).toNat +
              2 ^ 256 * (s.regs.get64 r5).toNat + 2 ^ 320 * (s.regs.get64 r6).toNat +
              2 ^ 384 * (s.regs.get64 r7).toNat) +
            ((s.regs.get64 rx) * nK_bv).toNat * n < 2 ^ 512)
      (fun s s' =>
        ∃ (regs' : Reg64s) (st' : StatusFlags) (u1 u2 u3 u4 u5 u6 u7 : BitVec 64),
          s' = { s with regs := regs', status := st' } ∧
          regs'.get64 rx = 0#64 ∧
          regs'.get64 r1 = u1 ∧ regs'.get64 r2 = u2 ∧ regs'.get64 r3 = u3 ∧
          regs'.get64 r4 = u4 ∧ regs'.get64 r5 = u5 ∧ regs'.get64 r6 = u6 ∧ regs'.get64 r7 = u7 ∧
          (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx →
            r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ r4 → r ≠ r5 → r ≠ r6 → r ≠ r7 →
            regs'.get64 r = s.regs.get64 r) ∧
          2 ^ 64 * ((u1.toNat : ℤ) + 2 ^ 64 * (u2.toNat : ℤ) + 2 ^ 128 * (u3.toNat : ℤ) +
              2 ^ 192 * (u4.toNat : ℤ) + 2 ^ 256 * (u5.toNat : ℤ) +
              2 ^ 320 * (u6.toNat : ℤ) + 2 ^ 384 * (u7.toNat : ℤ)) =
            ((s.regs.get64 rx).toNat : ℤ) +
            2 ^ 64 * (((s.regs.get64 r1).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r2).toNat : ℤ) +
              2 ^ 128 * ((s.regs.get64 r3).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r4).toNat : ℤ) +
              2 ^ 256 * ((s.regs.get64 r5).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 r6).toNat : ℤ) +
              2 ^ 384 * ((s.regs.get64 r7).toNat : ℤ)) +
            (((s.regs.get64 rx) * nK_bv).toNat : ℤ) * (n : ℤ)) L

private abbrev OrdMulAccSpec (L : Labels)
    (accProg : Int64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program)
    (a : Limbs6) : Prop :=
  ∀ {off_b : Int64} {t0 t1 t2 t3 t4 t5 t6 t7 : Reg64}
    [WellFormedLayout (accProg off_b t0 t1 t2 t3 t4 t5 t6 t7)],
    ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6, t7] : List Reg64).Nodup →
    ∀ (bj : BitVec 64) (Ra Rb : DataMem → Prop),
    FragmentSpec (accProg off_b t0 t1 t2 t3 t4 t5 t6 t7)
      (fun s =>
        s.regs.get64 t7 = 0#64 ∧
        (s.regs.get64 t0).toNat + 2 ^ 64 * (s.regs.get64 t1).toNat +
          2 ^ 128 * (s.regs.get64 t2).toNat + 2 ^ 192 * (s.regs.get64 t3).toNat +
          2 ^ 256 * (s.regs.get64 t4).toNat + 2 ^ 320 * (s.regs.get64 t5).toNat +
          2 ^ 384 * (s.regs.get64 t6).toNat < 2 * 2 ^ 384 ∧
        (s.dmem =⋆ Limbs6At (s.regs.get64 .rsi) a ⋆ Ra) ∧
        (s.dmem =⋆ Word64At (s.regs.get64 .rbp + off_b.toBitVec) bj ⋆ Rb))
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx →
          r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → r ≠ t7 →
          s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 t0).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 t1).toNat : ℤ) +
            2 ^ 128 * ((s'.regs.get64 t2).toNat : ℤ) + 2 ^ 192 * ((s'.regs.get64 t3).toNat : ℤ) +
            2 ^ 256 * ((s'.regs.get64 t4).toNat : ℤ) + 2 ^ 320 * ((s'.regs.get64 t5).toNat : ℤ) +
            2 ^ 384 * ((s'.regs.get64 t6).toNat : ℤ) + 2 ^ 448 * ((s'.regs.get64 t7).toNat : ℤ) =
          ((s.regs.get64 t0).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 t1).toNat : ℤ) +
            2 ^ 128 * ((s.regs.get64 t2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 t3).toNat : ℤ) +
            2 ^ 256 * ((s.regs.get64 t4).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 t5).toNat : ℤ) +
            2 ^ 384 * ((s.regs.get64 t6).toNat : ℤ) +
            (a.toNat : ℤ) * (bj.toNat : ℤ)) L

private def ordMulRoundProg
    (redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program)
    (accProg : Int64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program)
    (off_b : Int64) (rx r1 r2 r3 r4 r5 r6 r7 : Reg64) : Program :=
  redProg rx r1 r2 r3 r4 r5 r6 r7 ++
  accProg off_b r1 r2 r3 r4 r5 r6 r7 rx

private theorem ord_mul_round_spec_of {L : Labels}
    {redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    {accProg : Int64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    {off_b : Int64} {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    [layout : WellFormedLayout (ordMulRoundProg redProg accProg off_b rx r1 r2 r3 r4 r5 r6 r7)]
    (a : Limbs6) (bj : BitVec 64)
    {x y1 y2 y3 y4 y5 y6 y7 sp a_ptr b_ptr r_ptr : BitVec 64}
    {lordc lordk : Int64} {Rc Rk Ra Rb : DataMem → Prop}
    (hn_red : ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup := by decide)
    (hn_row : ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, r1, r2, r3, r4, r5, r6, r7, rx] : List Reg64).Nodup := by decide)
    (h_sp_ok : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rsp ≠ r := by decide)
    (h_di_ok : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rdi ≠ r := by decide)
    (h_si_ok : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rsi ≠ r := by decide)
    (h_bp_ok : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rbp ≠ r := by decide)
    (hred : OrdRedSpec L redProg lordc lordk)
    (hacc : OrdMulAccSpec L accProg a) :
    FragmentSpec (ordMulRoundProg redProg accProg off_b rx r1 r2 r3 r4 r5 r6 r7)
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
    have hrb : x.toNat + 2 ^ 64 *
        (y1.toNat + 2 ^ 64 * y2.toNat + 2 ^ 128 * y3.toNat + 2 ^ 192 * y4.toNat +
          2 ^ 256 * y5.toNat + 2 ^ 320 * y6.toNat + 2 ^ 384 * y7.toNat) +
        (x * nK_bv).toNat * n < 2 ^ 512 := by
      have h1 := ord_red_bound_mul (x * nK_bv) hA_lt
      have h2 : (2 * 2 ^ 448 : ℕ) < 2 ^ 512 := by norm_num
      omega
    dsimp only [ordMulRoundProg] at layout ⊢
    refine step_append_frag (hred hn_red (Rc := Rc) (Rk := Rk))
      ⟨hmem_c, hmem_k, by rw [hs_rx, hs_r1, hs_r2, hs_r3, hs_r4, hs_r5, hs_r6, hs_r7]; exact hrb⟩ ?_
    rintro l₂ hl₂ _ ⟨q, sq, u1, u2, u3, u4, u5, u6, u7, rfl, hq_rx, hq_1, hq_2, hq_3, hq_4, hq_5, hq_6, hq_7, hfq, hred_eq⟩
    rw [hs_rx, hs_r1, hs_r2, hs_r3, hs_r4, hs_r5, hs_r6, hs_r7] at hred_eq
    have hq_sp : q.get64 .rsp = sp := by ord_frame hfq h_sp_ok hs_sp
    have hq_si : q.get64 .rsi = a_ptr := by ord_frame hfq h_si_ok hs_si
    have hq_bp : q.get64 .rbp = b_ptr := by ord_frame hfq h_bp_ok hs_bp
    have hq_di : q.get64 .rdi = r_ptr := by ord_frame hfq h_di_ok hs_di
    have hS'_lt : u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
        2 ^ 256 * u5.toNat + 2 ^ 320 * u6.toNat + 2 ^ 384 * u7.toNat < 2 * 2 ^ 384 :=
      ord_red_out_lt_2R (x * nK_bv) hA_lt (by push_cast; linear_combination hred_eq)
    rw [Kraken.Executable.addrOf_zero]
    refine eventually_weaken _ _ _ _ ?_
      (hacc hn_row bj Ra Rb _
        ⟨hq_rx, by rw [hq_1, hq_2, hq_3, hq_4, hq_5, hq_6, hq_7]; exact hS'_lt,
         by rw [hq_si]; exact hmem_a, by rw [hq_bp]; exact hmem_b⟩)
    rintro ⟨s', pc'⟩ ⟨hpc', hm', hdf', hzm', hfg, hrow⟩
    dsimp only at hpc' hm' hdf' hzm' hfg hrow
    rw [hq_1, hq_2, hq_3, hq_4, hq_5, hq_6, hq_7] at hrow
    refine ⟨?_, hm', hdf', hzm',
      by ord_frame hfg h_sp_ok hq_sp,
      by ord_frame hfg h_si_ok hq_si,
      by ord_frame hfg h_bp_ok hq_bp,
      by ord_frame hfg h_di_ok hq_di,
      by linear_combination hred_eq + 2 ^ 64 * hrow,
      by have hnat : (s'.regs.get64 r1).toNat + 2 ^ 64 * (s'.regs.get64 r2).toNat +
              2 ^ 128 * (s'.regs.get64 r3).toNat + 2 ^ 192 * (s'.regs.get64 r4).toNat +
              2 ^ 256 * (s'.regs.get64 r5).toNat + 2 ^ 320 * (s'.regs.get64 r6).toNat +
              2 ^ 384 * (s'.regs.get64 r7).toNat + 2 ^ 448 * (s'.regs.get64 rx).toNat =
              (u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
                2 ^ 256 * u5.toNat + 2 ^ 320 * u6.toNat + 2 ^ 384 * u7.toNat) + a.toNat * bj.toNat := by
            exact_mod_cast hrow
         rw [hnat]; exact ord_mulacc7_bound a bj hS'_lt⟩
    subst hl₂
    rw [hpc']
    refine (Kraken.Program.addrOf_drop (redProg rx r1 r2 r3 r4 r5 r6 r7) _
      (accProg off_b r1 r2 r3 r4 r5 r6 r7 rx).length (l := layout.toLayout)).trans ?_
    congr 1
    simp only [List.length_append]

def ordMulMontBodyProg (bodyLbl epilogueLbl : Label) (bReg : Reg64) (row0Prog : Program)
    (redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program)
    (accProg : Int64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program) : Program :=
  push6CalleeSavedProg ++
  (⸨prog|
  ❰bodyLbl❱:
    movq %rdx, %rbp
    movq 0(%rbp), %❰.low bReg .W64❱
  ⸩ ++
  (row0Prog ++
  (ordMulRoundProg redProg accProg 8  .r8  .r9  .r10 .r11 .r12 .r13 .r14 .r15 ++
  (ordMulRoundProg redProg accProg 16 .r9  .r10 .r11 .r12 .r13 .r14 .r15 .r8  ++
  (ordMulRoundProg redProg accProg 24 .r10 .r11 .r12 .r13 .r14 .r15 .r8  .r9  ++
  (ordMulRoundProg redProg accProg 32 .r11 .r12 .r13 .r14 .r15 .r8  .r9  .r10 ++
  (ordMulRoundProg redProg accProg 40 .r12 .r13 .r14 .r15 .r8  .r9  .r10 .r11 ++
  (redProg .r13 .r14 .r15 .r8 .r9 .r10 .r11 .r12 ++
  (ordReduceProg ++
  (ordStore6RdiProg ++
  restore6RspAndRetProg epilogueLbl))))))))))

theorem ord_mul_mont_core_of {L : Labels} {prog row0Prog : Program}
    {bodyLbl epilogueLbl : Label} {bReg : Reg64}
    {redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    {accProg : Int64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    [layout : WellFormedLayout prog]
    (hprog : prog = ordMulMontBodyProg bodyLbl epilogueLbl bReg row0Prog redProg accProg)
    (hbreg_ne : bReg ≠ .rdi ∧ bReg ≠ .rsi ∧ bReg ≠ .rbp ∧ bReg ≠ .rsp := by decide)
    (a b old : Limbs6) (lord lordc lordk ra : Int64)
    (P R_ord R_c R_k R_a R_b R_write : DataMem → Prop)
    (hlord : L.label? ".Lord" = some lord)
    (hlt : a.toNat * b.toNat < n * 2 ^ 384)
    (hrow0 : ∀ [WellFormedLayout row0Prog] (Ra' : DataMem → Prop),
      FragmentSpec row0Prog
        (fun s => s.regs.get64 bReg = b.l0 ∧ s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ Ra')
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
            (a.toNat : ℤ) * (b.l0.toNat : ℤ) ∧
          (s'.regs.get64 .r8).toNat + 2 ^ 64 * (s'.regs.get64 .r9).toNat +
            2 ^ 128 * (s'.regs.get64 .r10).toNat + 2 ^ 192 * (s'.regs.get64 .r11).toNat +
            2 ^ 256 * (s'.regs.get64 .r12).toNat + 2 ^ 320 * (s'.regs.get64 .r13).toNat +
            2 ^ 384 * (s'.regs.get64 .r14).toNat + 2 ^ 448 * (0#64 : BitVec 64).toNat <
            2 ^ 448 + 2 ^ 384) L)
    (hred : OrdRedSpec L redProg lordc lordk)
    (hacc : OrdMulAccSpec L accProg a) :
    CallSpec prog ra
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
          res.toFqMont = a.toFqMont * b.toFqMont ∧
          s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          s.df = false ∧
          SysV.SavedRegs t s ∧
          s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
            Reserve 48 t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) (L := L) := by
  subst hprog
  rcases hbreg_ne with ⟨hb_di, hb_si, hb_bp, hb_sp⟩
  refine CallSpec.of_addrOf_zero fun t ⟨hdf, hmem, hp_ord, hp_c, hp_k, hp_a, hp_b, hp_write⟩ => ?_
  set sp := t.regs.rsp.toBitVec
  rw [reserve48_eq] at hmem
  dsimp only [ordMulMontBodyProg] at layout ⊢
  refine step_append_frag (push6_callee_saved_spec (R := RetCell ra sp ⋆ P)) (by ecancel using hmem) ?_
  rintro _ _ _ ⟨m_p, rfl, hm_p⟩
  dsimp_regs
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  have hmp_sp : m_p =⋆ (sv ⋆ RetCell ra sp) ⋆ P := by dsimp only [sv, sp]; ecancel using hm_p
  have hm_ord := sep_lift hp_ord hmp_sp
  have hm_c   := sep_lift hp_c hmp_sp
  have hm_k   := sep_lift hp_k hmp_sp
  have hm_a   := sep_lift hp_a hmp_sp
  have hm_b   := sep_lift hp_b hmp_sp
  refine step_append_frag (sub := ⸨prog|
    ❰bodyLbl❱:
      movq %rdx, %rbp
      movq 0(%rbp), %❰.low bReg .W64❱
    ⸩)
    (Pre := fun s => s.dmem = m_p ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rsi = t.regs.rsi ∧
      s.regs.rdi = t.regs.rdi ∧ s.regs.rsp.toBitVec = sp - 48#64 ∧ s.df = false)
    (Post := fun _ s' => s'.dmem = m_p ∧ s'.df = false ∧
      s'.regs.get64 bReg = b.l0 ∧ s'.regs.rsi = t.regs.rsi ∧ s'.regs.rdi = t.regs.rdi ∧
      s'.regs.rbp = t.regs.rdx ∧ s'.regs.rsp.toBitVec = sp - 48#64)
    (fun [_] => FragmentSpec.of_addrOf_zero fun s ⟨hdm, hrdx, hrsi, hrdi, hrsp, hdf_s⟩ => by
      refine step_label rfl ?_
      refine step_mov_rr rfl ?_; dsimp_regs
      refine step_mov_rm rfl (val := b.l0)
        (by dsimp only [Reg64s.get64]; rw [hdm, hrdx, norm_off0]; exact limbs6_p0 hm_b) ?_
      refine Eventually.done _ ⟨rfl, hdm, hdf_s, get64_set64_self _ _ _,
        UInt64.eq_of_toBitVec_eq (by
          rw [show (_ : Reg64s).rsi.toBitVec = (_ : Reg64s).get64 .rsi from rfl, get64_set64_ne _ hb_si]
          exact congrArg UInt64.toBitVec hrsi),
        UInt64.eq_of_toBitVec_eq (by
          rw [show (_ : Reg64s).rdi.toBitVec = (_ : Reg64s).get64 .rdi from rfl, get64_set64_ne _ hb_di]
          exact congrArg UInt64.toBitVec hrdi),
        UInt64.eq_of_toBitVec_eq (by
          rw [show (_ : Reg64s).rbp.toBitVec = (_ : Reg64s).get64 .rbp from rfl, get64_set64_ne _ hb_bp]
          exact congrArg UInt64.toBitVec hrdx),
        by rw [show (_ : Reg64s).rsp.toBitVec = (_ : Reg64s).get64 .rsp from rfl, get64_set64_ne _ hb_sp]; exact hrsp⟩)
    ⟨rfl, rfl, rfl, rfl, rfl, hdf⟩ ?_
  rintro _ _ s_pre ⟨hm_pre, hdf_pre, hbreg_pre, hsi_pre, hdi_pre, hbp_pre, hsp_pre⟩
  refine step_append_frag (hrow0 _) ⟨hbreg_pre, by rw [hm_pre, hsi_pre]; exact hm_a⟩ ?_
  rintro _ _ g0 ⟨hm0, hdf0, hzm0, hg0_15, hg0_di, hg0_si, hg0_bp, hg0_sp, hrow0_eq, hlt0⟩
  rw [hdi_pre] at hg0_di; rw [hsi_pre] at hg0_si; rw [hbp_pre] at hg0_bp; rw [hsp_pre] at hg0_sp
  rw [hm_pre] at hm0; rw [hdf_pre] at hdf0
  set x0 := g0.regs.get64 .r8
  refine step_append_frag (ord_mul_round_spec_of (off_b := 8) (rx := .r8) (r1 := .r9) (r2 := .r10)
      (r3 := .r11) (r4 := .r12) (r5 := .r13) (r6 := .r14) (r7 := .r15) a b.l1 (hred := hred) (hacc := hacc))
    ⟨by rw [hm0]; exact hm_c, by rw [hm0]; exact hm_k, by rw [hm0]; exact hm_a,
     by rw [hm0, norm_off8]; exact limbs6_p1 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg0_15, hg0_sp, hg0_si, hg0_bp, hg0_di, hlt0⟩ ?_
  rintro _ _ g1 ⟨hm1, hdf1, hzm1, hg1_sp, hg1_si, hg1_bp, hg1_di, hr0, hlt1⟩
  set x1 := g1.regs.get64 .r9
  refine step_append_frag (ord_mul_round_spec_of (off_b := 16) (rx := .r9) (r1 := .r10) (r2 := .r11)
      (r3 := .r12) (r4 := .r13) (r5 := .r14) (r6 := .r15) (r7 := .r8) a b.l2 (hred := hred) (hacc := hacc))
    ⟨by rw [hm1, hm0]; exact hm_c, by rw [hm1, hm0]; exact hm_k, by rw [hm1, hm0]; exact hm_a,
     by rw [hm1, hm0, norm_off16]; exact limbs6_p2 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg1_sp, hg1_si, hg1_bp, hg1_di, hlt1⟩ ?_
  rintro _ _ g2 ⟨hm2, hdf2, hzm2, hg2_sp, hg2_si, hg2_bp, hg2_di, hr1, hlt2⟩
  set x2 := g2.regs.get64 .r10
  refine step_append_frag (ord_mul_round_spec_of (off_b := 24) (rx := .r10) (r1 := .r11) (r2 := .r12)
      (r3 := .r13) (r4 := .r14) (r5 := .r15) (r6 := .r8) (r7 := .r9) a b.l3 (hred := hred) (hacc := hacc))
    ⟨by rw [hm2, hm1, hm0]; exact hm_c, by rw [hm2, hm1, hm0]; exact hm_k,
     by rw [hm2, hm1, hm0]; exact hm_a, by rw [hm2, hm1, hm0, norm_off24]; exact limbs6_p3 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg2_sp, hg2_si, hg2_bp, hg2_di, hlt2⟩ ?_
  rintro _ _ g3 ⟨hm3, hdf3, hzm3, hg3_sp, hg3_si, hg3_bp, hg3_di, hr2, hlt3⟩
  set x3 := g3.regs.get64 .r11
  refine step_append_frag (ord_mul_round_spec_of (off_b := 32) (rx := .r11) (r1 := .r12) (r2 := .r13)
      (r3 := .r14) (r4 := .r15) (r5 := .r8) (r6 := .r9) (r7 := .r10) a b.l4 (hred := hred) (hacc := hacc))
    ⟨by rw [hm3, hm2, hm1, hm0]; exact hm_c, by rw [hm3, hm2, hm1, hm0]; exact hm_k,
     by rw [hm3, hm2, hm1, hm0]; exact hm_a, by rw [hm3, hm2, hm1, hm0, norm_off32]; exact limbs6_p4 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg3_sp, hg3_si, hg3_bp, hg3_di, hlt3⟩ ?_
  rintro _ _ g4 ⟨hm4, hdf4, hzm4, hg4_sp, hg4_si, hg4_bp, hg4_di, hr3, hlt4⟩
  set x4 := g4.regs.get64 .r12
  refine step_append_frag (ord_mul_round_spec_of (off_b := 40) (rx := .r12) (r1 := .r13) (r2 := .r14)
      (r3 := .r15) (r4 := .r8) (r5 := .r9) (r6 := .r10) (r7 := .r11) a b.l5 (hred := hred) (hacc := hacc))
    ⟨by rw [hm4, hm3, hm2, hm1, hm0]; exact hm_c, by rw [hm4, hm3, hm2, hm1, hm0]; exact hm_k,
     by rw [hm4, hm3, hm2, hm1, hm0]; exact hm_a, by rw [hm4, hm3, hm2, hm1, hm0, norm_off40]; exact limbs6_p5 hm_b,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg4_sp, hg4_si, hg4_bp, hg4_di, hlt4⟩ ?_
  rintro _ _ g5 ⟨hm5, hdf5, hzm5, hg5_sp, hg5_si, hg5_bp, hg5_di, hr4, hlt5⟩
  set x5 := g5.regs.get64 .r13
  have hm5_eq : g5.dmem = m_p := by rw [hm5, hm4, hm3, hm2, hm1, hm0]
  have hdf5_eq : g5.df = false := by rw [hdf5, hdf4, hdf3, hdf2, hdf1, hdf0]
  have hrb5 : x5.toNat + 2 ^ 64 *
      ((g5.regs.get64 .r14).toNat + 2 ^ 64 * (g5.regs.get64 .r15).toNat +
        2 ^ 128 * (g5.regs.get64 .r8).toNat + 2 ^ 192 * (g5.regs.get64 .r9).toNat +
        2 ^ 256 * (g5.regs.get64 .r10).toNat + 2 ^ 320 * (g5.regs.get64 .r11).toNat +
        2 ^ 384 * (g5.regs.get64 .r12).toNat) +
      (x5 * nK_bv).toNat * n < 2 ^ 512 := by
    have h1 := ord_red_bound_mul (x5 * nK_bv) hlt5
    have h2 : (2 * 2 ^ 448 : ℕ) < 2 ^ 512 := by norm_num
    omega
  refine step_append_frag (hred (rx := .r13) (r1 := .r14) (r2 := .r15) (r3 := .r8)
      (r4 := .r9) (r5 := .r10) (r6 := .r11) (r7 := .r12) (by decide))
    ⟨by rw [hm5_eq]; exact hm_c, by rw [hm5_eq]; exact hm_k, hrb5⟩ ?_
  rintro _ _ _ ⟨g6, s6, f0, f1, f2, f3, f4, f5, f6, rfl, _,
    hg6_14, hg6_15, hg6_8, hg6_9, hg6_10, hg6_11, hg6_12, hfg6, hr5⟩
  have hg6_sp : g6.get64 .rsp = sp - 48#64 := by reg_frame hfg6, hg5_sp
  have hg6_di : g6.get64 .rdi = t.regs.rdi.toBitVec := by reg_frame hfg6, hg5_di
  let u : Limbs6 := ⟨f0, f1, f2, f3, f4, f5⟩
  let mLimbs : Limbs6 := ⟨x0 * nK_bv, x1 * nK_bv, x2 * nK_bv, x3 * nK_bv, x4 * nK_bv, x5 * nK_bv⟩
  have hmont : 2 ^ 384 * ((u.toNat + 2 ^ 384 * f6.toNat : ℕ) : ℤ) =
      ((a.toNat * b.toNat : ℕ) : ℤ) + (mLimbs.toNat : ℤ) * (n : ℤ) := by
    generalize a.toNat = an at hrow0_eq hr0 hr1 hr2 hr3 hr4 ⊢
    dsimp only [u, mLimbs, Limbs6.toNat]; push_cast
    linear_combination
      hrow0_eq + hr0 + 2 ^ 64 * hr1 + 2 ^ 128 * hr2 + 2 ^ 192 * hr3 + 2 ^ 256 * hr4 + 2 ^ 320 * hr5
  have hS6_lt : u.toNat + 2 ^ 384 * f6.toNat < 2 * n :=
    ord_final_lt_two_n hlt mLimbs.toNat_lt hmont
  refine step_append_frag (ord_reduce_spec (u := u) (u6 := f6) hlord hS6_lt)
    ⟨by dsimp only [Reg64s.get64] at hg6_14 hg6_15 hg6_8 hg6_9 hg6_10 hg6_11
        simp only [RegLimbs, u, hg6_14, hg6_15, hg6_8, hg6_9, hg6_10, hg6_11],
     hg6_12, by rw [hm5_eq]; exact hm_ord⟩ ?_
  rintro _ _ g7 ⟨res, _, hcan, hres_nat, hrl7, hg7_di, _, hg7_sp, hg7_df, _, hg7_dm⟩
  have hg7_di_bv : g7.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hg7_di]; exact hg6_di
  have hg7_sp_bv : g7.regs.rsp.toBitVec = sp - 48#64 := by rw [hg7_sp]; exact hg6_sp
  refine step_append_frag (ord_store6_rdi_spec (old := old) (F := (sv ⋆ RetCell ra sp) ⋆ R_write))
    (by rw [hg7_dm, hm5_eq, hg7_di_bv]; exact sep_lift hp_write hmp_sp) ?_
  rintro _ _ _ ⟨m_out, rfl, hm_out⟩
  rw [hg7_di_bv, hrl7] at hm_out
  rw [Kraken.Executable.addrOf_zero]
  refine eventually_weaken _ _ _ _ ?_
    (restore6_rsp_and_ret_spec (lbl := epilogueLbl) (t0 := t) (ra := ra)
      (R := Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) _
      ⟨hg7_sp_bv, by rw [hg7_df, hdf5_eq], by dsimp only [sv, sp]; ecancel using hm_out⟩)
  rintro ⟨s', pc'⟩ ⟨hpc', hrsp', hdf', hsaved', hm'⟩
  dsimp only at hpc' hrsp' hdf' hsaved' hm'
  rw [reserve48_eq]
  exact ⟨hpc', res, hcan, ord_mont_toFqMont hmont hres_nat, hrsp', hdf', hsaved', by ecancel using hm'⟩

theorem ord_mul_mont_call_spec_of {L : Labels} {prog : Program} {lbl : Label}
    [WellFormedLayout prog]
    (hhead : prog = .label lbl :: prog.tail)
    {a b old : Limbs6} {lord lordc lordk ra : Int64}
    {Pre : MachineData → Prop} {M_out : MachineData → Limbs6 → DataMem → Prop}
    (hcore : ∀ [WellFormedLayout prog.tail]
      (P R_ord R_c R_k R_a R_b R_write : DataMem → Prop), a.toNat * b.toNat < n * 2 ^ 384 →
      CallSpec prog.tail ra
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
            res.toFqMont = a.toFqMont * b.toFqMont ∧
            s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
            s.df = false ∧
            SysV.SavedRegs t s ∧
            s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
              Reserve 48 t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) (L := L))
    (hpre : ∀ t, Pre t →
      a.CanonicalOrd ∧ b.CanonicalOrd ∧
      ∃ M_in R_consts R_a R_b R_write,
        SysV.Call 48 M_in ra t ∧
        (∀ m0, M_in m0 → m0 =⋆ OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆ R_consts) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R_b) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) ∧
        (∀ res m0, (m0 =⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) → m0 =⋆ M_out t res)) :
    CallSpec prog ra Pre
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (M_out t res) ra t st)
      lbl (by rw [hhead]; simp [Kraken.Program.labels]) (L := L) := by
  refine CallSpec.cast hhead.symm (CallSpec.of_label_cons fun [WellFormedLayout _] t ht => ?_)
  rcases hpre t ht with
    ⟨ha, hb, M_in, R_consts, R_a, R_b, R_write, ⟨-, hdf, hmem⟩, hconsts, ha', hb', hwrite, hout⟩
  refine eventually_weaken _ _ _ _ ?_
    (hcore M_in
      (LordCAt lordc.toBitVec ⋆ LordKAt lordk.toBitVec ⋆ R_consts)
      (LordAt lord.toBitVec ⋆ LordKAt lordk.toBitVec ⋆ R_consts)
      (LordAt lord.toBitVec ⋆ LordCAt lordc.toBitVec ⋆ R_consts)
      R_a R_b R_write (ord_mul_lt_n_mul_R ha hb) t
      ⟨hdf, hmem,
       fun _ h => by have h' := hconsts _ h; dsimp only [OrdConstsAt] at h'; ecancel using h',
       fun _ h => by have h' := hconsts _ h; dsimp only [OrdConstsAt] at h'; ecancel using h',
       fun _ h => by have h' := hconsts _ h; dsimp only [OrdConstsAt] at h'; ecancel using h',
       ha', hb', hwrite⟩)
  rintro st ⟨hpc, res, hcan, hfm, hrsp, hdf', hsaved, hm⟩
  refine ⟨hpc, res, hcan, hfm, hrsp, hdf', hsaved, ?_⟩
  have h2 := Std.ExtHashMap.sep_lift_right (hout res)
    (R := Owned 8 t.regs.rsp.toBitVec ⋆ Reserve 48 t.regs.rsp.toBitVec) (by ecancel using hm)
  ecancel using h2

private theorem ord_sqr_red1_spec_of {L : Labels}
    {redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    [WellFormedLayout (redProg rx r1 r2 r3 r4 r5 r6 r7)]
    {x y1 y2 y3 y4 y5 y6 y7 sp r_ptr bp : BitVec 64}
    {lordc lordk : Int64} {Rc Rk : DataMem → Prop}
    (hred : OrdRedSpec L redProg lordc lordk)
    (hn : ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup := by decide)
    (h_sp : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rsp ≠ r := by decide)
    (h_di : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rdi ≠ r := by decide)
    (h_bp : ∀ r ∈ [rx, r1, r2, r3, r4, r5, r6, r7], Reg64.rbp ≠ r := by decide) :
    FragmentSpec (redProg rx r1 r2 r3 r4 r5 r6 r7)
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
  have hrb : x.toNat + 2 ^ 64 *
      (y1.toNat + 2 ^ 64 * y2.toNat + 2 ^ 128 * y3.toNat + 2 ^ 192 * y4.toNat +
        2 ^ 256 * y5.toNat + 2 ^ 320 * y6.toNat + 2 ^ 384 * y7.toNat) +
      (x * nK_bv).toNat * n < 2 ^ 512 := by
    have h1' := ord_red_bound_sqr (x * nK_bv) hS_lt
    have h2' : (2 ^ 448 : ℕ) < 2 ^ 512 := by norm_num
    omega
  refine eventually_weaken _ _ _ _ ?_
    (hred hn (Rc := Rc) (Rk := Rk) s
      ⟨hmem_c, hmem_k, by rw [hx, h1, h2, h3, h4, h5, h6, h7]; exact hrb⟩)
  rintro st ⟨hpc, g, sg, u1, u2, u3, u4, u5, u6, u7, hst, hgx, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hfg, hred_eq⟩
  rw [hx, h1, h2, h3, h4, h5, h6, h7] at hred_eq
  have hred' : 2 ^ 64 * ((u1.toNat : ℤ) + 2 ^ 64 * (u2.toNat : ℤ) + 2 ^ 128 * (u3.toNat : ℤ) +
      2 ^ 192 * (u4.toNat : ℤ) + 2 ^ 256 * (u5.toNat : ℤ) +
      2 ^ 320 * (u6.toNat : ℤ) + 2 ^ 384 * (u7.toNat : ℤ)) =
    (x.toNat : ℤ) + 2 ^ 64 * (y1.toNat : ℤ) + 2 ^ 128 * (y2.toNat : ℤ) +
      2 ^ 192 * (y3.toNat : ℤ) + 2 ^ 256 * (y4.toNat : ℤ) +
      2 ^ 320 * (y5.toNat : ℤ) + 2 ^ 384 * (y6.toNat : ℤ) + 2 ^ 448 * (y7.toNat : ℤ) +
      ((x * nK_bv).toNat : ℤ) * (n : ℤ) := by linear_combination hred_eq
  have hout : u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
      2 ^ 256 * u5.toNat + 2 ^ 320 * u6.toNat + 2 ^ 384 * u7.toNat < 2 ^ 384 :=
    ord_red_out_lt_R (x * nK_bv) hS_lt (by push_cast; exact hred')
  refine ⟨hpc, g, sg, u1, u2, u3, u4, u5, u6, u7, hst, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hgx,
    by ord_frame hfg h_sp hsp,
    by ord_frame hfg h_di hdi,
    by ord_frame hfg h_bp hbp,
    hred',
    by simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero]; exact hout⟩

private abbrev ordSqrReduce12Prog
    (redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program) : Program :=
  ordLoadLo6Prog ++
  (redProg .r8  .r9  .r10 .r11 .r12 .r13 .r14 .r15 ++
  (redProg .r9  .r10 .r11 .r12 .r13 .r14 .r15 .r8  ++
  (redProg .r10 .r11 .r12 .r13 .r14 .r15 .r8  .r9  ++
  (redProg .r11 .r12 .r13 .r14 .r15 .r8  .r9  .r10 ++
  (redProg .r12 .r13 .r14 .r15 .r8  .r9  .r10 .r11 ++
  (redProg .r13 .r14 .r15 .r8  .r9  .r10 .r11 .r12 ++
  (ordAddHi6Prog ++
  ordReduceProg)))))))

private theorem ord_sqr_reduce12_spec_of {L : Labels}
    {redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    [layout : WellFormedLayout (ordSqrReduce12Prog redProg)]
    {a wLo wHi : Limbs6} {lord lordc lordk : Int64}
    {P R_ord R_c R_k : DataMem → Prop}
    (hlord : L.label? ".Lord" = some lord)
    (ha : a.CanonicalOrd)
    (hsq : (wLo.toNat : ℤ) + 2 ^ 384 * (wHi.toNat : ℤ) = (a.toNat : ℤ) * (a.toNat : ℤ))
    (hp_ord : ∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord)
    (hp_c   : ∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c)
    (hp_k   : ∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k)
    (hred : OrdRedSpec L redProg lordc lordk) :
    FragmentSpec (ordSqrReduce12Prog redProg)
      (fun s =>
        s.dmem =⋆ Limbs6At s.regs.rsp.toBitVec wLo ⋆
                  Limbs6At (s.regs.rsp.toBitVec + 48#64) wHi ⋆ P)
      (fun s s' =>
        ∃ res : Limbs6,
          res.CanonicalOrd ∧
          res.toFqMont = a.toFqMont * a.toFqMont ∧
          RegLimbs s'.regs = res ∧
          s'.regs.rsp = s.regs.rsp ∧
          s'.regs.rdi = s.regs.rdi ∧
          s'.regs.rbp = s.regs.rbp ∧
          s'.df = s.df ∧
          s'.zmms = s.zmms ∧
          s'.dmem = s.dmem) L :=
  FragmentSpec.of_addrOf_zero fun s hmem => by
    let sp := s.regs.rsp.toBitVec
    have hmem_lh : s.dmem =⋆ (Limbs6At sp wLo ⋆ Limbs6At (sp + 48#64) wHi) ⋆ P := by
      ecancel using hmem
    have hm_ord := sep_lift hp_ord hmem_lh
    have hm_c   := sep_lift hp_c hmem_lh
    have hm_k   := sep_lift hp_k hmem_lh
    refine step_append_frag (ord_load_lo6_spec (lo := wLo) (R := Limbs6At (sp + 48#64) wHi ⋆ P))
      (by ecancel using hmem) ?_
    rintro l1 hl1 _ ⟨st_ld, rfl⟩
    have hlo_lt : wLo.l0.toNat + 2 ^ 64 * wLo.l1.toNat + 2 ^ 128 * wLo.l2.toNat +
        2 ^ 192 * wLo.l3.toNat + 2 ^ 256 * wLo.l4.toNat + 2 ^ 320 * wLo.l5.toNat +
        2 ^ 384 * (0#64 : BitVec 64).toNat + 2 ^ 448 * (0#64 : BitVec 64).toNat < 2 ^ 384 := by
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero]
      exact wLo.toNat_lt
    refine step_append_frag (ord_sqr_red1_spec_of (rx := .r8) (r1 := .r9) (r2 := .r10) (r3 := .r11)
        (r4 := .r12) (r5 := .r13) (r6 := .r14) (r7 := .r15)
        (x := wLo.l0) (y1 := wLo.l1) (y2 := wLo.l2) (y3 := wLo.l3)
        (y4 := wLo.l4) (y5 := wLo.l5) (y6 := 0#64) (y7 := 0#64)
        (sp := sp) (r_ptr := s.regs.rdi.toBitVec) (bp := s.regs.rbp.toBitVec) hred)
      ⟨hm_c, hm_k, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlo_lt⟩ ?_
    rintro l2 hl2 _ ⟨g1, _, x1, y11, y12, y13, y14, y15, y16, rfl,
      hg1_9, hg1_10, hg1_11, hg1_12, hg1_13, hg1_14, hg1_15, hg1_8,
      hg1_sp, hg1_di, hg1_bp, hr0, hlt1⟩
    refine step_append_frag (ord_sqr_red1_spec_of (rx := .r9) (r1 := .r10) (r2 := .r11) (r3 := .r12)
        (r4 := .r13) (r5 := .r14) (r6 := .r15) (r7 := .r8) hred)
      ⟨hm_c, hm_k, hg1_9, hg1_10, hg1_11, hg1_12, hg1_13, hg1_14, hg1_15, hg1_8,
       hg1_sp, hg1_di, hg1_bp, hlt1⟩ ?_
    rintro l3 hl3 _ ⟨g2, _, x2, y21, y22, y23, y24, y25, y26, rfl,
      hg2_10, hg2_11, hg2_12, hg2_13, hg2_14, hg2_15, hg2_8, hg2_9,
      hg2_sp, hg2_di, hg2_bp, hr1, hlt2⟩
    refine step_append_frag (ord_sqr_red1_spec_of (rx := .r10) (r1 := .r11) (r2 := .r12) (r3 := .r13)
        (r4 := .r14) (r5 := .r15) (r6 := .r8) (r7 := .r9) hred)
      ⟨hm_c, hm_k, hg2_10, hg2_11, hg2_12, hg2_13, hg2_14, hg2_15, hg2_8, hg2_9,
       hg2_sp, hg2_di, hg2_bp, hlt2⟩ ?_
    rintro l4 hl4 _ ⟨g3, _, x3, y31, y32, y33, y34, y35, y36, rfl,
      hg3_11, hg3_12, hg3_13, hg3_14, hg3_15, hg3_8, hg3_9, hg3_10,
      hg3_sp, hg3_di, hg3_bp, hr2, hlt3⟩
    refine step_append_frag (ord_sqr_red1_spec_of (rx := .r11) (r1 := .r12) (r2 := .r13) (r3 := .r14)
        (r4 := .r15) (r5 := .r8) (r6 := .r9) (r7 := .r10) hred)
      ⟨hm_c, hm_k, hg3_11, hg3_12, hg3_13, hg3_14, hg3_15, hg3_8, hg3_9, hg3_10,
       hg3_sp, hg3_di, hg3_bp, hlt3⟩ ?_
    rintro l5 hl5 _ ⟨g4, _, x4, y41, y42, y43, y44, y45, y46, rfl,
      hg4_12, hg4_13, hg4_14, hg4_15, hg4_8, hg4_9, hg4_10, hg4_11,
      hg4_sp, hg4_di, hg4_bp, hr3, hlt4⟩
    refine step_append_frag (ord_sqr_red1_spec_of (rx := .r12) (r1 := .r13) (r2 := .r14) (r3 := .r15)
        (r4 := .r8) (r5 := .r9) (r6 := .r10) (r7 := .r11) hred)
      ⟨hm_c, hm_k, hg4_12, hg4_13, hg4_14, hg4_15, hg4_8, hg4_9, hg4_10, hg4_11,
       hg4_sp, hg4_di, hg4_bp, hlt4⟩ ?_
    rintro l6 hl6 _ ⟨g5, _, x5, y51, y52, y53, y54, y55, y56, rfl,
      hg5_13, hg5_14, hg5_15, hg5_8, hg5_9, hg5_10, hg5_11, hg5_12,
      hg5_sp, hg5_di, hg5_bp, hr4, hlt5⟩
    refine step_append_frag (ord_sqr_red1_spec_of (rx := .r13) (r1 := .r14) (r2 := .r15) (r3 := .r8)
        (r4 := .r9) (r5 := .r10) (r6 := .r11) (r7 := .r12) hred)
      ⟨hm_c, hm_k, hg5_13, hg5_14, hg5_15, hg5_8, hg5_9, hg5_10, hg5_11, hg5_12,
       hg5_sp, hg5_di, hg5_bp, hlt5⟩ ?_
    rintro l7 hl7 _ ⟨g6, _, f0, f1, f2, f3, f4, f5, f6, rfl,
      hg6_14, hg6_15, hg6_8, hg6_9, hg6_10, hg6_11, hg6_12, _,
      hg6_sp, hg6_di, hg6_bp, hr5, hlt6⟩
    have hf6_zero : f6 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, mul_zero, add_zero] at hlt6 ⊢
      omega
    let acc : Limbs6 := ⟨f0, f1, f2, f3, f4, f5⟩
    refine step_append_frag (ord_add_hi6_spec (acc := acc) (hi := wHi) (R := Limbs6At sp wLo ⋆ P))
      ⟨by dsimp only [Reg64s.get64] at hg6_14 hg6_15 hg6_8 hg6_9 hg6_10 hg6_11
          simp only [RegLimbs, acc, hg6_14, hg6_15, hg6_8, hg6_9, hg6_10, hg6_11],
       by dsimp only [Reg64s.get64] at hg6_12; rw [hg6_12, hf6_zero],
       by dsimp only [Reg64s.get64] at hg6_sp; rw [hg6_sp]; ecancel using hmem⟩ ?_
    rintro l8 hl8 _ ⟨sum, u6, _, hadd, rfl⟩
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
    rw [Kraken.Executable.addrOf_zero]
    refine eventually_weaken _ _ _ _ ?_
      (ord_reduce_spec (u := sum) (u6 := u6) hlord hlt2n _ ⟨rfl, rfl, hm_ord⟩)
    rintro ⟨s7, pc7⟩ ⟨hpc7, res, _, hcan, hres_nat, hrl7, hg7_di, hg7_bp, hg7_sp, h7_df, h7_zm, h7_dm⟩
    dsimp only at hpc7 hrl7 hg7_di hg7_bp hg7_sp h7_df h7_zm h7_dm
    refine ⟨?_, res, hcan, ord_mont_toFqMont hmont hres_nat, hrl7,
      hg7_sp.trans (UInt64.eq_of_toBitVec_eq hg6_sp),
      hg7_di.trans (UInt64.eq_of_toBitVec_eq hg6_di),
      hg7_bp.trans (UInt64.eq_of_toBitVec_eq hg6_bp),
      h7_df, h7_zm, h7_dm⟩
    subst hl8 hl7 hl6 hl5 hl4 hl3 hl2 hl1
    rw [hpc7]
    simp only [addrOf_drop_wf]
    congr 1
    simp only [List.length_append]

private abbrev OrdSqrSpec (L : Labels) (sqrProg : Program) (x : Limbs6) (Q : DataMem → Prop) : Prop :=
  ∀ [WellFormedLayout sqrProg],
    FragmentSpec sqrProg
      (fun s =>
        RegLimbs s.regs = x ∧
        s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (0 + (0 : Int64)).toBitVec) ⋆
                  Owned 8 (s.regs.rsp.toBitVec + (8 + (0 : Int64)).toBitVec) ⋆
                  Owned 8 (s.regs.rsp.toBitVec + (16 + (0 : Int64)).toBitVec) ⋆
                  Owned 8 (s.regs.rsp.toBitVec + (24 + (0 : Int64)).toBitVec) ⋆
                  Owned 8 (s.regs.rsp.toBitVec + (32 + (0 : Int64)).toBitVec) ⋆
                  Owned 8 (s.regs.rsp.toBitVec + (40 + (0 : Int64)).toBitVec) ⋆
                  Owned 8 (s.regs.rsp.toBitVec + (48 + (0 : Int64)).toBitVec) ⋆
                  Owned 8 (s.regs.rsp.toBitVec + (56 + (0 : Int64)).toBitVec) ⋆
                  Owned 8 (s.regs.rsp.toBitVec + (64 + (0 : Int64)).toBitVec) ⋆
                  Owned 8 (s.regs.rsp.toBitVec + (72 + (0 : Int64)).toBitVec) ⋆
                  Owned 8 (s.regs.rsp.toBitVec + (80 + (0 : Int64)).toBitVec) ⋆
                  Owned 8 (s.regs.rsp.toBitVec + (88 + (0 : Int64)).toBitVec) ⋆ Q)
      (fun s s' =>
        s'.regs.rsp = s.regs.rsp ∧
        s'.regs.rdi = s.regs.rdi ∧
        s'.regs.rbp = s.regs.rbp ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64,
          (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + (0 + (0 : Int64)).toBitVec) w0 ⋆
                      Word64At (s.regs.rsp.toBitVec + (8 + (0 : Int64)).toBitVec) w1 ⋆
                      Word64At (s.regs.rsp.toBitVec + (16 + (0 : Int64)).toBitVec) w2 ⋆
                      Word64At (s.regs.rsp.toBitVec + (24 + (0 : Int64)).toBitVec) w3 ⋆
                      Word64At (s.regs.rsp.toBitVec + (32 + (0 : Int64)).toBitVec) w4 ⋆
                      Word64At (s.regs.rsp.toBitVec + (40 + (0 : Int64)).toBitVec) w5 ⋆
                      Word64At (s.regs.rsp.toBitVec + (48 + (0 : Int64)).toBitVec) w6 ⋆
                      Word64At (s.regs.rsp.toBitVec + (56 + (0 : Int64)).toBitVec) w7 ⋆
                      Word64At (s.regs.rsp.toBitVec + (64 + (0 : Int64)).toBitVec) w8 ⋆
                      Word64At (s.regs.rsp.toBitVec + (72 + (0 : Int64)).toBitVec) w9 ⋆
                      Word64At (s.regs.rsp.toBitVec + (80 + (0 : Int64)).toBitVec) w10 ⋆
                      Word64At (s.regs.rsp.toBitVec + (88 + (0 : Int64)).toBitVec) w11 ⋆ Q) ∧
          (w0.toNat : ℤ) + 2 ^ 64 * (w1.toNat : ℤ) + 2 ^ 128 * (w2.toNat : ℤ) +
            2 ^ 192 * (w3.toNat : ℤ) + 2 ^ 256 * (w4.toNat : ℤ) + 2 ^ 320 * (w5.toNat : ℤ) +
            2 ^ 384 * (w6.toNat : ℤ) + 2 ^ 448 * (w7.toNat : ℤ) + 2 ^ 512 * (w8.toNat : ℤ) +
            2 ^ 576 * (w9.toNat : ℤ) + 2 ^ 640 * (w10.toNat : ℤ) + 2 ^ 704 * (w11.toNat : ℤ) =
            ((x.toNat * x.toNat : ℕ) : ℤ)) L

private abbrev ordSqrIterBodyProg (loopLbl : Label) (sqrProg : Program)
    (redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program) : Program :=
  ⸨prog|
  ❰loopLbl❱:
  ⸩ ++
  (sqrProg ++
  (ordSqrReduce12Prog redProg ++
  ⸨prog|
    decq %rbp
  ⸩))

private theorem ord_sqr_iter_spec_of {L : Labels} {loopLbl : Label} {sqrProg : Program}
    {redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    [layout : WellFormedLayout (ordSqrIterBodyProg loopLbl sqrProg redProg)]
    {a : Limbs6} {lord lordc lordk : Int64}
    {P R_ord R_c R_k : DataMem → Prop}
    (hlord : L.label? ".Lord" = some lord)
    (ha : a.CanonicalOrd)
    (hp_ord : ∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord)
    (hp_c   : ∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c)
    (hp_k   : ∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k)
    (hsqr : OrdSqrSpec L sqrProg a P)
    (hred : OrdRedSpec L redProg lordc lordk) :
    FragmentSpec (ordSqrIterBodyProg loopLbl sqrProg redProg)
      (fun s =>
        RegLimbs s.regs = a ∧
        s.dmem =⋆ Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ P)
      (fun s s' =>
        ∃ res : Limbs6,
          res.CanonicalOrd ∧
          res.toFqMont = a.toFqMont * a.toFqMont ∧
          RegLimbs s'.regs = res ∧
          s'.regs.rsp = s.regs.rsp ∧
          s'.regs.rdi = s.regs.rdi ∧
          s'.regs.rbp.toBitVec = s.regs.rbp.toBitVec - 1#64 ∧
          s'.status.zf = (s.regs.rbp.toBitVec - 1#64 == 0#64) ∧
          s'.df = s.df ∧
          s'.dmem =⋆ Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ P) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hreg, hmem⟩ => by
    let sp := s.regs.rsp.toBitVec
    refine step_append_frag (sub := ⸨prog| ❰loopLbl❱: ⸩)
      (Pre := fun _ => True) (Post := fun s0 s1 => s0 = s1)
      (fun [_] => FragmentSpec.of_addrOf_zero fun _ _ =>
        step_label rfl (Eventually.done _ ⟨rfl, rfl⟩)) trivial ?_
    rintro l1 hl1 _ rfl
    have h48_8  : sp + 48#64 + 8#64  = sp + 56#64 := by bv_omega
    have h48_16 : sp + 48#64 + 16#64 = sp + 64#64 := by bv_omega
    have h48_24 : sp + 48#64 + 24#64 = sp + 72#64 := by bv_omega
    have h48_32 : sp + 48#64 + 32#64 = sp + 80#64 := by bv_omega
    have h48_40 : sp + 48#64 + 40#64 = sp + 88#64 := by bv_omega
    have hsplit : s.dmem =⋆ Owned 8 sp ⋆ Owned 8 (sp + 8#64) ⋆ Owned 8 (sp + 16#64) ⋆
        Owned 8 (sp + 24#64) ⋆ Owned 8 (sp + 32#64) ⋆ Owned 8 (sp + 40#64) ⋆
        Owned 8 (sp + 48#64) ⋆ Owned 8 (sp + 56#64) ⋆ Owned 8 (sp + 64#64) ⋆
        Owned 8 (sp + 72#64) ⋆ Owned 8 (sp + 80#64) ⋆ Owned 8 (sp + 88#64) ⋆ P := by
      rw [owned48_eq sp, owned48_eq (sp + 48#64), h48_8, h48_16, h48_24, h48_32, h48_40] at hmem
      ecancel using hmem
    refine step_append_frag hsqr
      ⟨hreg, by simpa only [Int64.add_zero, norm_off0, norm_off8, norm_off16, norm_off24, norm_off32,
        norm_off40, norm_off48, norm_off56, norm_off64, norm_off72, norm_off80, norm_off88] using hsplit⟩ ?_
    rintro l2 hl2 s4 ⟨hsp4, hdi4, hbp4, hdf4, hzm4, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hm4, hsq⟩
    simp only [Int64.add_zero, norm_off0, norm_off8, norm_off16, norm_off24, norm_off32,
      norm_off40, norm_off48, norm_off56, norm_off64, norm_off72, norm_off80, norm_off88] at hm4
    let wLo : Limbs6 := ⟨w0, w1, w2, w3, w4, w5⟩
    let wHi : Limbs6 := ⟨w6, w7, w8, w9, w10, w11⟩
    have hm4_lh : s4.dmem =⋆ Limbs6At sp wLo ⋆ Limbs6At (sp + 48#64) wHi ⋆ P := by
      dsimp only [Limbs6At, wLo, wHi]; rw [h48_8, h48_16, h48_24, h48_32, h48_40]
      ecancel using hm4
    have hsq_lh : (wLo.toNat : ℤ) + 2 ^ 384 * (wHi.toNat : ℤ) = (a.toNat : ℤ) * (a.toNat : ℤ) := by
      generalize a.toNat = an at hsq ⊢
      dsimp only [wLo, wHi, Limbs6.toNat]; push_cast at hsq ⊢; linear_combination hsq
    refine step_append_frag (ord_sqr_reduce12_spec_of hlord ha hsq_lh hp_ord hp_c hp_k hred)
      (by rw [hsp4]; exact hm4_lh) ?_
    rintro l3 hl3 s5 ⟨res, hcan, hfqm, hrl5, hg5_sp, hg5_di, hg5_bp, h5_df, _, h5_dm⟩
    refine step_dec_r rfl ?_
    intro s6 hzf
    have hown1 := limbs6_to_owned48 (a := sp) (x := wLo)
      (R := Limbs6At (sp + 48#64) wHi ⋆ P) (by ecancel using hm4_lh)
    have hown2 := limbs6_to_owned48 (a := sp + 48#64) (x := wHi)
      (R := Owned 48 sp ⋆ P) (by ecancel using hown1)
    have hbp_eq : s5.regs.rbp = s.regs.rbp := hg5_bp.trans hbp4
    refine Eventually.done _ ⟨?_, res, hcan, hfqm,
      by simpa only [RegLimbs, Reg64s.set64] using hrl5,
      by dsimp only [Reg64s.set64]; exact hg5_sp.trans hsp4,
      by dsimp only [Reg64s.set64]; exact hg5_di.trans hdi4,
      by dsimp_regs; rw [hbp_eq],
      by rw [hzf]; dsimp only [Reg64s.get64]; rw [hbp_eq],
      h5_df.trans hdf4,
      by dsimp only; rw [h5_dm]; ecancel using hown2⟩
    subst hl3 hl2 hl1
    simp only [addrOf_drop_wf]
    congr 1
    simp only [List.length_append, List.length_cons, List.length_nil]

private def ordSqrPrologueProg (entryLbl bodyLbl loopLbl : Label) : Program :=
  ⸨prog|
  ❰entryLbl❱:
  ⸩ ++
  push6CalleeSavedProg ++
  ⸨prog|
    subq $96+8, %rsp
  ❰bodyLbl❱:
  ⸩ ++
  load6RsiProg ++
  ⸨prog|
    movq %rdx, %rbp
    jmp ❰.rel (.sub (.label loopLbl) .after_current_instruction)❱
  ⸩ ++
  [.instr (.regular .W64 .W64 (.nopalign 32 none))]

private abbrev ordSqrPostLoopProg (epilogueLbl : Label) : Program :=
  ordStore6RdiProg ++
  (⸨prog|
    leaq 152(%rsp), %rsi
  ⸩ ++
  restore6AndRetProg epilogueLbl)

def ordSqrMontProg (entryLbl bodyLbl loopLbl epilogueLbl : Label)
    (sqrProg : Program)
    (redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program) : Program :=
  ordSqrPrologueProg entryLbl bodyLbl loopLbl ++
  ordSqrIterBodyProg loopLbl sqrProg redProg ++
  ⸨prog|
    jnz ❰loopLbl❱
  ⸩ ++
  ordSqrPostLoopProg epilogueLbl

theorem ord_sqr_mont_core_of {L : Labels} {prog sqrProg : Program}
    {entryLbl bodyLbl loopLbl epilogueLbl : Label}
    {redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    [layout : WellFormedLayout prog]
    (hprog : prog = ordSqrMontProg entryLbl bodyLbl loopLbl epilogueLbl sqrProg redProg)
    (hL : prog.toExecutable.labels ⊆ L)
    {t : MachineData} {a old : Limbs6} {rep : ℕ} {lord lordc lordk ra : Int64}
    {P R_ord R_c R_k R_a R_write : DataMem → Prop}
    (hlord : L.label? ".Lord" = some lord)
    (hrep_pos : 1 ≤ rep) (hrep_lt : rep < 2 ^ 64)
    (hrdx : t.regs.rdx.toBitVec = BitVec.ofNat 64 rep)
    (ha : a.CanonicalOrd)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 152 t.regs.rsp.toBitVec ⋆ P))
    (hp_ord   : ∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord)
    (hp_c     : ∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c)
    (hp_k     : ∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k)
    (hp_a     : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a)
    (hp_write : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write)
    (hsqr : ∀ (x : Limbs6) (Q : DataMem → Prop), OrdSqrSpec L sqrProg x Q)
    (hred : OrdRedSpec L redProg lordc lordk) :
    Eventually (step1 prog.toExecutable L)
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
      ⟨t, prog.toExecutable.addrOf 0⟩ := by
  subst hprog
  let sp := t.regs.rsp.toBitVec
  let pro := ordSqrPrologueProg entryLbl bodyLbl loopLbl
  let iter := ordSqrIterBodyProg loopLbl sqrProg redProg
  let jnzP : Program := ⸨prog| jnz ❰loopLbl❱ ⸩
  let postP := ordSqrPostLoopProg epilogueLbl
  have hpro_len : (ordSqrPrologueProg entryLbl bodyLbl loopLbl).length = 18 := rfl
  have hdrop_iter : ((ordSqrMontProg entryLbl bodyLbl loopLbl epilogueLbl sqrProg redProg).drop 18).take iter.length = iter := by
    dsimp only [ordSqrMontProg]
    rw [List.append_assoc, List.append_assoc, ← hpro_len, List.drop_left, List.take_left]
  have hjnz_at : (ordSqrMontProg entryLbl bodyLbl loopLbl epilogueLbl sqrProg redProg)[18 + iter.length]? =
      some (.instr (.regular .W64 .W64 (.jcc .nz loopLbl))) := by
    dsimp only [ordSqrMontProg]
    rw [List.append_assoc, List.getElem?_append_right (by simp only [List.length_append, hpro_len, iter]; omega)]
    rw [show 18 + iter.length - (ordSqrPrologueProg entryLbl bodyLbl loopLbl ++ iter).length = 0 by
      simp only [List.length_append, hpro_len, iter]; omega]
    rfl
  have hdrop_post : ((ordSqrMontProg entryLbl bodyLbl loopLbl epilogueLbl sqrProg redProg).drop (18 + iter.length + 1)).take postP.length = postP := by
    dsimp only [ordSqrMontProg]
    have h1 : (pro ++ iter ++ jnzP).length = 18 + iter.length + 1 := by
      simp only [List.length_append, pro, hpro_len, jnzP]
      rfl
    rw [← h1, List.drop_left, List.take_length]
  have hloop : L.label? loopLbl =
      some ((ordSqrMontProg entryLbl bodyLbl loopLbl epilogueLbl sqrProg redProg).toExecutable.addrOf 18) := by
    apply hL
    refine Kraken.label?_of_getElem? (j := 18) ?_
    dsimp only [ordSqrMontProg]
    rw [List.append_assoc, List.append_assoc, ← hpro_len, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  rw [reserve152_eq] at hmem
  have hsp152 : sp - 48#64 - ((96 : Int64) + 8).toBitVec = sp - 152#64 := by
    rw [show ((96 : Int64) + 8).toBitVec = 104#64 by decide]; bv_omega
  have h0 : (ordSqrMontProg entryLbl bodyLbl loopLbl epilogueLbl sqrProg redProg)[0]? = some (.label entryLbl) := rfl
  refine step_label (k := 0) h0 ?_
  refine step_fragment_slice (k := 1) (push6_callee_saved_spec
      (R := RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 48 (sp - 152#64) ⋆ P))
    (by dsimp only [sp]; ecancel using hmem) ?_ (hk' := rfl) (hdrop := rfl)
  rintro _ ⟨m_p, rfl, hm_p⟩
  dsimp_regs
  refine step_sub_ri_add (k := 7) rfl ?_
  intro _; dsimp_regs
  refine step_label (k := 8) rfl ?_
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  have hmp_a := sep_lift hp_a
    (by dsimp only [sv, sp] at hm_p ⊢; ecancel using hm_p)
  refine step_fragment_slice (k := 9) (load6_rsi_spec (a := a)) hmp_a ?_ (hk' := rfl) (hdrop := rfl)
  rintro _ ⟨g_ld, rfl, hrl_ld, hsp_ld, hdi_ld, hrdx_ld⟩
  refine step_mov_rr (k := 15) rfl ?_
  refine step_jmp_lbl (k := 16) rfl hloop ?_
  have hg_sp : g_ld.rsp.toBitVec = sp - 152#64 := by
    rw [hsp_ld]; dsimp only [UInt64.toBitVec_ofBitVec]; exact hsp152
  let P' := sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64) ⋆ P
  have hsp104 : sp - 152#64 + 48#64 = sp - 104#64 := by bv_omega
  have hsp_back : sp - 152#64 + (152 : Int64).toBitVec = sp := by
    rw [show (152 : Int64).toBitVec = 152#64 by decide]; bv_omega
  have hloop_ind : ∀ (m : ℕ) (s : MachineData) (x : Limbs6),
      m + 1 < 2 ^ 64 →
      x.CanonicalOrd →
      RegLimbs s.regs = x →
      s.regs.rbp.toBitVec = BitVec.ofNat 64 (m + 1) →
      (s.dmem =⋆ Owned 48 s.regs.rsp.toBitVec ⋆ Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ P') →
      Eventually (step1 (ordSqrMontProg entryLbl bodyLbl loopLbl epilogueLbl sqrProg redProg).toExecutable L)
        (fun st =>
          st.pc = (ordSqrMontProg entryLbl bodyLbl loopLbl epilogueLbl sqrProg redProg).toExecutable.addrOf (18 + iter.length + 1) ∧
          ∃ res : Limbs6,
            res.CanonicalOrd ∧
            res.toFqMont = x.toFqMont ^ (2 ^ (m + 1)) ∧
            RegLimbs st.data.regs = res ∧
            st.data.regs.rsp = s.regs.rsp ∧
            st.data.regs.rdi = s.regs.rdi ∧
            st.data.df = s.df ∧
            st.data.dmem =⋆ Owned 48 s.regs.rsp.toBitVec ⋆
              Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ P')
        ⟨s, (ordSqrMontProg entryLbl bodyLbl loopLbl epilogueLbl sqrProg redProg).toExecutable.addrOf 18⟩ := by
    intro m
    induction m with
    | zero =>
      intro s x _ hx hreg hbp hmem_s
      refine step_fragment_slice (k := 18) (k' := 18 + iter.length)
        (ord_sqr_iter_spec_of (P := P') hlord hx
          (fun _ h => sep_lift hp_ord h) (fun _ h => sep_lift hp_c h) (fun _ h => sep_lift hp_k h)
          (hsqr x P') hred)
        ⟨hreg, hmem_s⟩ ?_ (hk' := rfl) (hdrop := hdrop_iter)
      rintro s' ⟨res, hcan, hfqm, hrl, hsp, hdi, _, hzf, hdf', hm'⟩
      have hzf_true : s'.status.zf = true := by rw [hzf, hbp]; decide
      refine step_jnz_fallthrough (k := 18 + iter.length) hjnz_at hzf_true ?_
      exact .done _ ⟨rfl, res, hcan, by simpa [sq] using hfqm, hrl, hsp, hdi, hdf', hm'⟩
    | succ m' ih =>
      intro s x hlt hx hreg hbp hmem_s
      refine step_fragment_slice (k := 18) (k' := 18 + iter.length)
        (ord_sqr_iter_spec_of (P := P') hlord hx
          (fun _ h => sep_lift hp_ord h) (fun _ h => sep_lift hp_c h) (fun _ h => sep_lift hp_k h)
          (hsqr x P') hred)
        ⟨hreg, hmem_s⟩ ?_ (hk' := rfl) (hdrop := hdrop_iter)
      rintro s' ⟨res, hcan, hfqm, hrl, hsp, hdi, hbp', hzf, hdf', hm'⟩
      have hdec_eq : s.regs.rbp.toBitVec - 1#64 = BitVec.ofNat 64 (m' + 1) := by
        rw [hbp]; bv_omega
      have hzf_false : s'.status.zf = false := by
        rw [hzf, hdec_eq]; simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
      refine step_jnz_taken (k := 18 + iter.length) hjnz_at hloop hzf_false ?_
      refine eventually_weaken _ _ _ _ ?_
        (ih s' res (by omega) hcan hrl (hbp'.trans hdec_eq) (by rw [hsp]; exact hm'))
      rintro st ⟨hpc, final, hfc, hff, hfrl, hfsp, hfdi, hfdf, hfm⟩
      rw [hsp] at hfsp hfm; rw [hdi] at hfdi
      exact ⟨hpc, final, hfc, hff.trans (ord_pow2_step (m' + 1) hfqm), hfrl, hfsp, hfdi, hfdf.trans hdf', hfm⟩
  obtain ⟨m, rfl⟩ : ∃ m, rep = m + 1 := ⟨rep - 1, by omega⟩
  refine eventually_trans _ _ _ _
    (hloop_ind m _ a hrep_lt ha
      (by simpa only [RegLimbs, Reg64s.set64] using hrl_ld)
      (by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec, Reg64s.get64]; rw [hrdx_ld]; exact hrdx)
      (by dsimp only [Reg64s.set64]; rw [hg_sp, hsp104]; dsimp only [P', sv, sp] at hm_p ⊢; ecancel using hm_p)) ?_
  rintro ⟨s_end, pc_end⟩ ⟨hpc_e, res, hcan, hpow, hrl_e, hsp_e, hdi_e, hdf_e, hm_e⟩
  dsimp only at hpc_e hrl_e hsp_e hdi_e hdf_e hm_e
  rw [hpc_e]
  have hsp_e' : s_end.regs.rsp.toBitVec = sp - 152#64 := by
    have := congrArg UInt64.toBitVec hsp_e
    dsimp only [Reg64s.set64] at this
    exact this.trans hg_sp
  have hdi_e' : s_end.regs.rdi = t.regs.rdi := hdi_e.trans hdi_ld
  have hm_e' : s_end.dmem =⋆ Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆ P' := by
    simpa only [Reg64s.set64, hg_sp, hsp104] using hm_e
  refine step_call_slice (k := 18 + iter.length + 1) (sub := ordSqrPostLoopProg epilogueLbl) (ra := ra)
    (Pre := fun s => RegLimbs s.regs = res ∧ s.regs.rdi = t.regs.rdi ∧
      s.regs.rsp.toBitVec = sp - 152#64 ∧ s.df = false ∧
      s.dmem =⋆ Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆ P')
    (Post := fun _ s' => s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
      s'.df = false ∧ SysV.SavedRegs t s' ∧
      s'.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
        Reserve 152 t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
    (fun [_] => CallSpec.of_addrOf_zero fun s ⟨hrl_s, hdi_s, hsp_s, hdf_s, hm_s⟩ => by
      refine step_append_frag (ord_store6_rdi_spec (old := old)
          (F := (Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆ sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)) ⋆ R_write))
        (by rw [hdi_s]; exact sep_lift hp_write (by dsimp only [P'] at hm_s; ecancel using hm_s)) ?_
      rintro _ _ _ ⟨m_out, rfl, hm_out⟩
      rw [hdi_s, hrl_s] at hm_out
      refine step_append_frag (sub := ⸨prog| leaq 152(%rsp), %rsi ⸩)
        (Pre := fun s0 => s0.regs.rsp.toBitVec = sp - 152#64 ∧ s0.df = false ∧ s0.dmem = m_out)
        (Post := fun _ s1 => s1.regs.rsi.toBitVec = sp ∧ s1.df = false ∧ s1.dmem = m_out)
        (fun [_] => FragmentSpec.of_addrOf_zero fun s0 ⟨hsp0, hdf0, hdm0⟩ => by
          refine step_lea_disp rfl ?_; dsimp_regs
          exact Eventually.done _ ⟨rfl, by rw [hsp0, hsp_back], hdf0, hdm0⟩)
        ⟨hsp_s, hdf_s, rfl⟩ ?_
      rintro _ _ s1 ⟨hsi1, hdf1, hdm1⟩
      rw [Kraken.Executable.addrOf_zero]
      refine eventually_weaken _ _ _ _ ?_
        (restore6_and_ret_spec (lbl := epilogueLbl) (t0 := t) (ra := ra)
          (R := Owned 8 (sp - 56#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 48 (sp - 152#64) ⋆
                Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) s1
          ⟨hsi1, hdf1, by rw [hdm1]; dsimp only [sv, sp] at hm_out ⊢; ecancel using hm_out⟩)
      rintro ⟨s', pc'⟩ ⟨hpc', hrsp', hdf', hsaved', hm'⟩
      dsimp only at hpc' hrsp' hdf' hsaved' hm'
      rw [reserve152_eq]
      exact ⟨hpc', hrsp', hdf', hsaved', by dsimp only [sp] at hm' ⊢; ecancel using hm'⟩)
    ⟨hrl_e, hdi_e', hsp_e', hdf_e.trans hdf, hm_e'⟩
    (fun s' ⟨hrsp', hdf', hsaved', hm'⟩ => ⟨rfl, res, hcan, hpow, hrsp', hdf', hsaved', hm'⟩)
    (hdrop := hdrop_post)

theorem ord_sqr_mont_call_spec_of {L : Labels} {prog : Program} {lbl : Label}
    [WellFormedLayout prog]
    (h0 : prog[0]? = some (.label lbl))
    {a old : Limbs6} {rep : ℕ} {lord lordc lordk ra : Int64}
    {Pre : MachineData → Prop} {M_out : MachineData → Limbs6 → DataMem → Prop}
    (hcore : ∀ (t : MachineData) (P R_ord R_c R_k R_a R_write : DataMem → Prop),
      1 ≤ rep → rep < 2 ^ 64 → t.regs.rdx.toBitVec = BitVec.ofNat 64 rep →
      a.CanonicalOrd → t.df = false →
      (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 152 t.regs.rsp.toBitVec ⋆ P)) →
      (∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord) →
      (∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c) →
      (∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k) →
      (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) →
      (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) →
      Eventually (step1 prog.toExecutable L)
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
        ⟨t, prog.toExecutable.addrOf 0⟩)
    (hpre : ∀ t, Pre t →
      1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧ a.CanonicalOrd ∧
      ∃ M_in R_consts R_a R_write,
        SysV.Call 152 M_in ra t ∧
        (∀ m0, M_in m0 → m0 =⋆ OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆ R_consts) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) ∧
        (∀ res m0, (m0 =⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) → m0 =⋆ M_out t res)) :
    CallSpec prog ra Pre
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (M_out t res) ra t st)
      lbl (Kraken.Program.mem_labels_of_getElem? (j := 0) h0) (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) (by
    cases prog with
    | nil => cases h0
    | cons d ds =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      subst h0; simp only [List.findIdx?_cons, Kraken.Directive.isLabel, beq_self_eq_true, ↓reduceIte])]
  intro t ht
  rcases hpre t ht with
    ⟨hpos, hlt, hrdx, ha, M_in, R_consts, R_a, R_write, ⟨-, hdf, hmem⟩, hconsts, ha', hwrite, hout⟩
  refine eventually_weaken _ _ _ _ ?_
    (hcore t M_in
      (LordCAt lordc.toBitVec ⋆ LordKAt lordk.toBitVec ⋆ R_consts)
      (LordAt lord.toBitVec ⋆ LordKAt lordk.toBitVec ⋆ R_consts)
      (LordAt lord.toBitVec ⋆ LordCAt lordc.toBitVec ⋆ R_consts)
      R_a R_write hpos hlt hrdx ha hdf hmem
      (fun _ h => by have h' := hconsts _ h; dsimp only [OrdConstsAt] at h'; ecancel using h')
      (fun _ h => by have h' := hconsts _ h; dsimp only [OrdConstsAt] at h'; ecancel using h')
      (fun _ h => by have h' := hconsts _ h; dsimp only [OrdConstsAt] at h'; ecancel using h')
      ha' hwrite)
  rintro st ⟨hpc, res, hcan, hpow, hrsp, hdf', hsaved, hm⟩
  refine ⟨hpc, res, hcan, hpow, hrsp, hdf', hsaved, ?_⟩
  have h2 := Std.ExtHashMap.sep_lift_right (hout res)
    (R := Owned 8 t.regs.rsp.toBitVec ⋆ Reserve 152 t.regs.rsp.toBitVec) (by ecancel using hm)
  ecancel using h2

end P384.OrdMontCommon
