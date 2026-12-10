import Kraken.SeparationTactics
import P384.MontSysV
import P384.MontEpilogue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.MontSep

namespace P384.FieldMontCommon

local macro "norm_base8" loc?:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [
    show (0 + (8 : Int64)).toBitVec = 8#64 from rfl,
    show (8 + (8 : Int64)).toBitVec = 16#64 from rfl,
    show (16 + (8 : Int64)).toBitVec = 24#64 from rfl,
    show (24 + (8 : Int64)).toBitVec = 32#64 from rfl,
    show (32 + (8 : Int64)).toBitVec = 40#64 from rfl,
    show (40 + (8 : Int64)).toBitVec = 48#64 from rfl,
    show (48 + (8 : Int64)).toBitVec = 56#64 from rfl,
    show (56 + (8 : Int64)).toBitVec = 64#64 from rfl,
    show (64 + (8 : Int64)).toBitVec = 72#64 from rfl,
    show (72 + (8 : Int64)).toBitVec = 80#64 from rfl,
    show (80 + (8 : Int64)).toBitVec = 88#64 from rfl,
    show (88 + (8 : Int64)).toBitVec = 96#64 from rfl] $[$loc?:location]?)

private abbrev MontRedSpec (L : Labels)
    (redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program) : Prop :=
  ∀ {rx r1 r2 r3 rb : Reg64} [WellFormedLayout (redProg rx r1 r2 r3 rb)],
    ([.rax, .rcx, .rdx, rx, r1, r2, r3, rb] : List Reg64).Nodup → ∀ {b_in : Bool},
    FragmentSpec (redProg rx r1 r2 r3 rb)
      (fun s => s.regs.get64 rb = BitVec.ofNat 64 b_in.toNat)
      (fun s s' =>
        ∃ (regs' : Reg64s) (st' : StatusFlags) (r1' r2' r3' : BitVec 64) (b_out : Bool),
          s' = { s with regs := regs', status := st' } ∧
          st'.cf = b_out ∧
          regs'.get64 rx = s.regs.get64 rx + (s.regs.get64 rx <<< 32) ∧
          regs'.get64 r1 = r1' ∧
          regs'.get64 r2 = r2' ∧
          regs'.get64 r3 = r3' ∧
          regs'.get64 rb = BitVec.ofNat 64 b_out.toNat ∧
          (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ rb →
            regs'.get64 r = s.regs.get64 r) ∧
          ((s.regs.get64 rx).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r1).toNat : ℤ) +
              2 ^ 128 * ((s.regs.get64 r2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r3).toNat : ℤ) -
              (if b_in then (2 ^ 192 : ℤ) else 0) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (p : ℤ) =
            2 ^ 64 * ((r1'.toNat : ℤ) + 2 ^ 64 * (r2'.toNat : ℤ) + 2 ^ 128 * (r3'.toNat : ℤ) -
              (if b_out then (2 ^ 192 : ℤ) else 0)) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ)) L

private abbrev MulAcc6Spec (L : Labels)
    (accProg : Int64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program)
    (a : Limbs6) : Prop :=
  ∀ {off_b : Int64} {t0 t1 t2 t3 t4 t5 t6 : Reg64}
    [WellFormedLayout (accProg off_b t0 t1 t2 t3 t4 t5 t6)],
    ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, t0, t1, t2, t3, t4, t5, t6] : List Reg64).Nodup →
    ∀ (bj : BitVec 64) (Ra' Rb' : DataMem → Prop),
    FragmentSpec (accProg off_b t0 t1 t2 t3 t4 t5 t6)
      (fun s =>
        s.regs.get64 t6 = 0#64 ∧
        (s.dmem =⋆ Limbs6At (s.regs.get64 .rsi) a ⋆ Ra') ∧
        (s.dmem =⋆ Word64At (s.regs.get64 .rbp + off_b.toBitVec) bj ⋆ Rb'))
      (fun s s' =>
        s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx →
          r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 →
          s'.regs.get64 r = s.regs.get64 r) ∧
        ((s'.regs.get64 t0).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 t1).toNat : ℤ) +
            2 ^ 128 * ((s'.regs.get64 t2).toNat : ℤ) + 2 ^ 192 * ((s'.regs.get64 t3).toNat : ℤ) +
            2 ^ 256 * ((s'.regs.get64 t4).toNat : ℤ) + 2 ^ 320 * ((s'.regs.get64 t5).toNat : ℤ) +
            2 ^ 384 * ((s'.regs.get64 t6).toNat : ℤ) =
          ((Limbs6.mk (s.regs.get64 t0) (s.regs.get64 t1) (s.regs.get64 t2)
              (s.regs.get64 t3) (s.regs.get64 t4) (s.regs.get64 t5)).toNat : ℤ) +
            (a.toNat : ℤ) * (bj.toNat : ℤ)) L

theorem mem_labels_of_head_slice {lbl : Label} {p : Program}
    (h : p[0]? = some (.label lbl)) (pre post : Program) :
    lbl ∈ Kraken.Program.labels ((pre ++ p) ++ post) := by
  simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append]
  exact Or.inl (Or.inr (Kraken.Program.mem_labels_of_getElem? (j := 0) h))

private def sqrLoadProg : Program := ⸨prog|
  movq 8(%rsp), %r14
  movq 16(%rsp), %r15
  movq 24(%rsp), %r8
  movq 32(%rsp), %r9
  movq 40(%rsp), %r10
  movq 48(%rsp), %r11
  movq 56(%rsp), %r12
  movq 64(%rsp), %r13
  movq 72(%rsp), %rsi
  xorl %ebx, %ebx
⸩

private theorem sqr_load_spec {L : Labels} [WellFormedLayout sqrLoadProg]
    (wLo wHi : Limbs6) (P : DataMem → Prop) :
    FragmentSpec sqrLoadProg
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
    step_ld_rm wLo.l0 (rw [norm_off8]; exact limbs6_p0 hmem_lo)
    step_ld_rm wLo.l1
      (rw [norm_off16, show s.regs.rsp.toBitVec + 16#64 = s.regs.rsp.toBitVec + 8#64 + 8#64 by bv_omega]; exact limbs6_p1 hmem_lo)
    step_ld_rm wLo.l2
      (rw [norm_off24, show s.regs.rsp.toBitVec + 24#64 = s.regs.rsp.toBitVec + 8#64 + 16#64 by bv_omega]; exact limbs6_p2 hmem_lo)
    step_ld_rm wLo.l3
      (rw [norm_off32, show s.regs.rsp.toBitVec + 32#64 = s.regs.rsp.toBitVec + 8#64 + 24#64 by bv_omega]; exact limbs6_p3 hmem_lo)
    step_ld_rm wLo.l4
      (rw [norm_off40, show s.regs.rsp.toBitVec + 40#64 = s.regs.rsp.toBitVec + 8#64 + 32#64 by bv_omega]; exact limbs6_p4 hmem_lo)
    step_ld_rm wLo.l5
      (rw [norm_off48, show s.regs.rsp.toBitVec + 48#64 = s.regs.rsp.toBitVec + 8#64 + 40#64 by bv_omega]; exact limbs6_p5 hmem_lo)
    step_ld_rm wHi.l0 (rw [norm_off56]; exact limbs6_p0 hmem_hi)
    step_ld_rm wHi.l1
      (rw [norm_off64, show s.regs.rsp.toBitVec + 64#64 = s.regs.rsp.toBitVec + 56#64 + 8#64 by bv_omega]; exact limbs6_p1 hmem_hi)
    step_ld_rm wHi.l2
      (rw [norm_off72, show s.regs.rsp.toBitVec + 72#64 = s.regs.rsp.toBitVec + 56#64 + 16#64 by bv_omega]; exact limbs6_p2 hmem_hi)
    refine step_xorl_self rfl ?_
    intro _ _ _
    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def sqrMontBodyProg (sqrProg : Program)
    (redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program) : Program :=
  sqrProg ++
  (sqrLoadProg ++
  (redProg .r14 .r15 .r8 .r9 .rbx ++
  (redProg .r15 .r8 .r9 .r10 .rbx ++
  (redProg .r8 .r9 .r10 .r11 .rbx ++
  (redProg .r9 .r10 .r11 .r12 .rbx ++
  (redProg .r10 .r11 .r12 .r13 .rbx ++
  (redProg .r11 .r12 .r13 .rsi .rbx ++
  (⸨prog| movq 80(%rsp), %rax ⸩ ++
  AsmB.sqrMontEpilogue))))))))

theorem sqr_mont_body_core_of {L : Labels} {prog sqrProg : Program}
    {redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    [layout : WellFormedLayout prog]
    (hprog : prog = sqrMontBodyProg sqrProg redProg)
    (a old : Limbs6) (lpoly ra : Int64)
    (P R_poly R_write : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hlt : a.toNat * a.toNat < p * 2 ^ 384)
    (hsqr : ∀ [WellFormedLayout sqrProg],
      FragmentSpec sqrProg
        (fun s =>
          RegLimbs s.regs = a ∧
          s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + (0 + (8 : Int64)).toBitVec) ⋆
                    Owned 8 (s.regs.rsp.toBitVec + (8 + (8 : Int64)).toBitVec) ⋆
                    Owned 8 (s.regs.rsp.toBitVec + (16 + (8 : Int64)).toBitVec) ⋆
                    Owned 8 (s.regs.rsp.toBitVec + (24 + (8 : Int64)).toBitVec) ⋆
                    Owned 8 (s.regs.rsp.toBitVec + (32 + (8 : Int64)).toBitVec) ⋆
                    Owned 8 (s.regs.rsp.toBitVec + (40 + (8 : Int64)).toBitVec) ⋆
                    Owned 8 (s.regs.rsp.toBitVec + (48 + (8 : Int64)).toBitVec) ⋆
                    Owned 8 (s.regs.rsp.toBitVec + (56 + (8 : Int64)).toBitVec) ⋆
                    Owned 8 (s.regs.rsp.toBitVec + (64 + (8 : Int64)).toBitVec) ⋆
                    Owned 8 (s.regs.rsp.toBitVec + (72 + (8 : Int64)).toBitVec) ⋆
                    Owned 8 (s.regs.rsp.toBitVec + (80 + (8 : Int64)).toBitVec) ⋆
                    Owned 8 (s.regs.rsp.toBitVec + (88 + (8 : Int64)).toBitVec) ⋆ P)
        (fun s s' =>
          s'.regs.rsp = s.regs.rsp ∧
          s'.regs.rdi = s.regs.rdi ∧
          s'.regs.rbp = s.regs.rbp ∧
          s'.df = s.df ∧ s'.zmms = s.zmms ∧
          ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64,
            (s'.dmem =⋆ Word64At (s.regs.rsp.toBitVec + (0 + (8 : Int64)).toBitVec) w0 ⋆
                        Word64At (s.regs.rsp.toBitVec + (8 + (8 : Int64)).toBitVec) w1 ⋆
                        Word64At (s.regs.rsp.toBitVec + (16 + (8 : Int64)).toBitVec) w2 ⋆
                        Word64At (s.regs.rsp.toBitVec + (24 + (8 : Int64)).toBitVec) w3 ⋆
                        Word64At (s.regs.rsp.toBitVec + (32 + (8 : Int64)).toBitVec) w4 ⋆
                        Word64At (s.regs.rsp.toBitVec + (40 + (8 : Int64)).toBitVec) w5 ⋆
                        Word64At (s.regs.rsp.toBitVec + (48 + (8 : Int64)).toBitVec) w6 ⋆
                        Word64At (s.regs.rsp.toBitVec + (56 + (8 : Int64)).toBitVec) w7 ⋆
                        Word64At (s.regs.rsp.toBitVec + (64 + (8 : Int64)).toBitVec) w8 ⋆
                        Word64At (s.regs.rsp.toBitVec + (72 + (8 : Int64)).toBitVec) w9 ⋆
                        Word64At (s.regs.rsp.toBitVec + (80 + (8 : Int64)).toBitVec) w10 ⋆
                        Word64At (s.regs.rsp.toBitVec + (88 + (8 : Int64)).toBitVec) w11 ⋆ P) ∧
            (w0.toNat : ℤ) + 2 ^ 64 * (w1.toNat : ℤ) + 2 ^ 128 * (w2.toNat : ℤ) +
              2 ^ 192 * (w3.toNat : ℤ) + 2 ^ 256 * (w4.toNat : ℤ) + 2 ^ 320 * (w5.toNat : ℤ) +
              2 ^ 384 * (w6.toNat : ℤ) + 2 ^ 448 * (w7.toNat : ℤ) + 2 ^ 512 * (w8.toNat : ℤ) +
              2 ^ 576 * (w9.toNat : ℤ) + 2 ^ 640 * (w10.toNat : ℤ) + 2 ^ 704 * (w11.toNat : ℤ) =
              ((a.toNat * a.toNat : ℕ) : ℤ)) L)
    (hred : MontRedSpec L redProg) :
    CallSpec prog ra
      (fun t =>
        RegLimbs t.regs = a ∧
        (t.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
                   Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆ P) ∧
        (∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (∀ m0, P m0 → m0 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t s =>
        ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
              Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
              Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
            ra t s) (L := L) := by
  subst hprog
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
  rw [owned48_eq (sp + 8#64), owned48_eq (sp + 56#64),
      hl1, hl2, hl3, hl4, hl5, hh1, hh2, hh3, hh4, hh5] at hmem
  dsimp only [sqrMontBodyProg] at layout ⊢
  refine step_append_frag hsqr ⟨hreg, by norm_base8; ecancel using hmem⟩ ?_
  rintro _ _ s_sq ⟨hsp_sq, hdi_sq, hbp_sq, hdf_sq, hzm_sq,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hm_sq, hTw⟩
  norm_base8 at hm_sq
  let wLo : Limbs6 := ⟨w0, w1, w2, w3, w4, w5⟩
  let wHi : Limbs6 := ⟨w6, w7, w8, w9, w10, w11⟩
  have hmem_lh : s_sq.dmem =⋆ (Limbs6At (sp + 8#64) wLo ⋆ Limbs6At (sp + 56#64) wHi) ⋆ P := by
    dsimp only [Limbs6At, wLo, wHi]
    rw [hl1, hl2, hl3, hl4, hl5, hh1, hh2, hh3, hh4, hh5]
    ecancel using hm_sq
  have hmem_hi : s_sq.dmem =⋆ Limbs6At (sp + 56#64) wHi ⋆ (Limbs6At (sp + 8#64) wLo ⋆ P) := by
    ecancel using hmem_lh
  refine step_append_frag (sqr_load_spec wLo wHi P) (by rw [hsp_sq]; ecancel using hmem_lh) ?_
  rintro _ _ g0 ⟨hm_g0, hdf_g0, hzm_g0, hg0_14, hg0_15, hg0_8, hg0_9, hg0_10, hg0_11,
    hg0_12, hg0_13, hg0_si, hg0_bx, hg0_sp, hg0_di, hg0_bp⟩
  dsimp only [wLo, wHi] at hg0_14 hg0_15 hg0_8 hg0_9 hg0_10 hg0_11 hg0_12 hg0_13 hg0_si
  rw [hsp_sq] at hg0_sp; rw [hdi_sq] at hg0_di; rw [hbp_sq] at hg0_bp
  refine step_append_frag (hred (rx := .r14) (r1 := .r15) (r2 := .r8) (r3 := .r9) (rb := .rbx)
      (by decide) (b_in := false)) hg0_bx ?_
  rintro _ _ _ ⟨q0, sq0, a1, a2, a3, d0, rfl, _, hq0_14, hq0_15, hq0_8, hq0_9, hq0_bx, hfq0, hred0⟩
  rw [hg0_14] at hq0_14; rw [hg0_14, hg0_15, hg0_8, hg0_9] at hred0
  let m0 := w0 + (w0 <<< 32)
  refine step_append_frag (hred (rx := .r15) (r1 := .r8) (r2 := .r9) (r3 := .r10) (rb := .rbx)
      (by decide) (b_in := d0)) hq0_bx ?_
  rintro _ _ _ ⟨q1, sq1, b2, b3, b4, d1, rfl, _, hq1_15, hq1_8, hq1_9, hq1_10, hq1_bx, hfq1, hred1⟩
  have hq0_10 : q0.get64 .r10 = w4 := by reg_frame hfq0, hg0_10
  rw [hq0_15] at hq1_15; rw [hq0_15, hq0_8, hq0_9, hq0_10] at hred1
  let m1 := a1 + (a1 <<< 32)
  refine step_append_frag (hred (rx := .r8) (r1 := .r9) (r2 := .r10) (r3 := .r11) (rb := .rbx)
      (by decide) (b_in := d1)) hq1_bx ?_
  rintro _ _ _ ⟨q2, sq2, c3, c4, c5, d2, rfl, _, hq2_8, hq2_9, hq2_10, hq2_11, hq2_bx, hfq2, hred2⟩
  have hq1_11 : q1.get64 .r11 = w5 := by reg_frame hfq1, hfq0, hg0_11
  rw [hq1_8] at hq2_8; rw [hq1_8, hq1_9, hq1_10, hq1_11] at hred2
  let m2 := b2 + (b2 <<< 32)
  refine step_append_frag (hred (rx := .r9) (r1 := .r10) (r2 := .r11) (r3 := .r12) (rb := .rbx)
      (by decide) (b_in := d2)) hq2_bx ?_
  rintro _ _ _ ⟨q3, sq3, e4, e5, e6, d3, rfl, _, hq3_9, hq3_10, hq3_11, hq3_12, hq3_bx, hfq3, hred3⟩
  have hq2_12 : q2.get64 .r12 = w6 := by reg_frame hfq2, hfq1, hfq0, hg0_12
  rw [hq2_9] at hq3_9; rw [hq2_9, hq2_10, hq2_11, hq2_12] at hred3
  let m3 := c3 + (c3 <<< 32)
  refine step_append_frag (hred (rx := .r10) (r1 := .r11) (r2 := .r12) (r3 := .r13) (rb := .rbx)
      (by decide) (b_in := d3)) hq3_bx ?_
  rintro _ _ _ ⟨q4, sq4, f5, f6, f7, d4, rfl, _, hq4_10, hq4_11, hq4_12, hq4_13, hq4_bx, hfq4, hred4⟩
  have hq3_13 : q3.get64 .r13 = w7 := by reg_frame hfq3, hfq2, hfq1, hfq0, hg0_13
  rw [hq3_10] at hq4_10; rw [hq3_10, hq3_11, hq3_12, hq3_13] at hred4
  let m4 := e4 + (e4 <<< 32)
  refine step_append_frag (hred (rx := .r11) (r1 := .r12) (r2 := .r13) (r3 := .rsi) (rb := .rbx)
      (by decide) (b_in := d4)) hq4_bx ?_
  rintro _ _ _ ⟨q5, sq5, u0, u1, u2, d5, rfl, hcf5, hq5_11, hq5_12, hq5_13, hq5_si, _, hfq5, hred5⟩
  have hq4_si : q4.get64 .rsi = w8 := by reg_frame hfq4, hfq3, hfq2, hfq1, hfq0, hg0_si
  rw [hq4_11] at hq5_11; rw [hq4_11, hq4_12, hq4_13, hq4_si] at hred5
  let m5 := f5 + (f5 <<< 32)
  have hq5_sp : q5.get64 .rsp = sp := by reg_frame hfq5, hfq4, hfq3, hfq2, hfq1, hfq0, hg0_sp
  have hq5_di : q5.get64 .rdi = t.regs.rdi.toBitVec := by reg_frame hfq5, hfq4, hfq3, hfq2, hfq1, hfq0, hg0_di
  have hq5_bp : q5.get64 .rbp = t.regs.rbp.toBitVec := by reg_frame hfq5, hfq4, hfq3, hfq2, hfq1, hfq0, hg0_bp
  have hp3 := limbs6_p3 hmem_hi; dsimp only [wHi] at hp3
  refine step_mov_rm rfl (val := w9) (R := _)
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
    have hr14 : q5.get64 .r14 = m0 := by reg_frame hfq5, hfq4, hfq3, hfq2, hfq1, hq0_14
    have hr15 : q5.get64 .r15 = m1 := by reg_frame hfq5, hfq4, hfq3, hfq2, hq1_15
    have hr8  : q5.get64 .r8  = m2 := by reg_frame hfq5, hfq4, hfq3, hq2_8
    have hr9  : q5.get64 .r9  = m3 := by reg_frame hfq5, hfq4, hq3_9
    have hr10 : q5.get64 .r10 = m4 := by reg_frame hfq5, hq4_10
    dsimp only [Reg64s.get64] at hr14 hr15 hr8 hr9 hr10 hq5_11
    simp only [RegLimbs, Reg64s.set64, mVec, m5, hr14, hr15, hr8, hr9, hr10, hq5_11]
  kret (sqr_mont_epilogue_spec (T := a.toNat * a.toNat) (u := uVec) (m := mVec) (old := old)
      (b_in := d5) (lpoly := lpoly) (ra := ra)
      (R_poly := (Limbs6At (sp + 8#64) wLo ⋆ Limbs6At (sp + 56#64) wHi) ⋆ R_poly)
      (R_write := (Limbs6At (sp + 8#64) wLo ⋆ Limbs6At (sp + 56#64) wHi) ⋆ R_write)
      hlpoly hlt hmont)
    ⟨hm_reg, hq5_12, hq5_13, hq5_si, rfl, hcf5,
     by rw [hm_g0]; exact sep_lift hp_poly hmem_lh,
     by have hp4 := limbs6_p4 hmem_hi; dsimp only [wHi] at hp4
        dsimp only [Reg64s.set64]; rw [hm_g0, show q5.rsp.toBitVec = sp from hq5_sp, ← hh4]; exact hp4,
     by have hp5 := limbs6_p5 hmem_hi; dsimp only [wHi] at hp5
        dsimp only [Reg64s.set64]; rw [hm_g0, show q5.rsp.toBitVec = sp from hq5_sp, ← hh5]; exact hp5,
     by dsimp only [Reg64s.set64]
        rw [hm_g0, show q5.rsp.toBitVec = sp from hq5_sp, show q5.rdi.toBitVec = t.regs.rdi.toBitVec from hq5_di]
        have hw := sep_lift hp_write hmem_lh
        ecancel using hw⟩
  rintro s' ⟨res, hcan, hfp, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  refine ⟨rfl, res, mul_canonical_toFpMont hfp, hcan, hrl, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hrsp]; exact congrArg (· + 8#64) hq5_sp
  · rw [hrdi]; exact UInt64.eq_of_toBitVec_eq hq5_di
  · rw [hrbp]; exact UInt64.eq_of_toBitVec_eq hq5_bp
  · rw [hdf, hdf_g0, hdf_sq]
  · rw [hzmms, hzm_g0, hzm_sq]
  · dsimp only [Reg64s.set64] at hm
    rw [show q5.rsp.toBitVec = sp from hq5_sp, show q5.rdi.toBitVec = t.regs.rdi.toBitVec from hq5_di] at hm
    have hf1 := limbs6_to_owned48 (a := sp + 8#64) (x := wLo) (R := _) (by ecancel using hm)
    have hf2 := limbs6_to_owned48 (a := sp + 56#64) (x := wHi) (R := _) (by ecancel using hf1)
    ecancel using hf2

theorem sqr_mont_spec_of {L : Labels} {prog : Program} {lbl : Label}
    [WellFormedLayout prog]
    (hhead : prog = .label lbl :: prog.tail)
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hbody : ∀ [WellFormedLayout prog.tail]
      (P R_poly R_write : DataMem → Prop), a.toNat * a.toNat < p * 2 ^ 384 →
      CallSpec prog.tail ra
        (fun t =>
          RegLimbs t.regs = a ∧
          (t.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
                     Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆ P) ∧
          (∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
          (∀ m0, P m0 → m0 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
        (fun t s =>
          ∃ res : Limbs6,
            res.toFpMont = a.toFpMont * a.toFpMont ∧
            InternalCC.RetAdd res
              (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
                Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
                Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
              ra t s) (L := L)) :
    CallSpec prog ra
      (fun t => InternalCC.Call a
        (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
          LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      lbl (by rw [hhead]; simp [Kraken.Program.labels]) (L := L) := by
  refine CallSpec.cast hhead.symm (CallSpec.of_label_cons fun t ⟨ha, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _ ?_
    (hbody
      (RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (LpolyAt lpoly.toBitVec ⋆ R) (mul_lt_p_mul_R ha ha) t
      ⟨hreg, by ecancel using hmem, fun _ _ => by ecancel, fun _ _ => by ecancel⟩)
  rintro st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm⟩
  exact ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by ecancel using hm⟩

def sqrMontSysVProg (entryLbl bodyLbl calleeLbl epilogueLbl : Label) : Program :=
  ⸨prog|
  ❰entryLbl❱:
  ⸩ ++
  push6CalleeSavedProg ++
  ⸨prog|
    subq $96+8, %rsp
  ❰bodyLbl❱:
    movq 0(%rsi), %r14
    movq 8(%rsi), %r15
    movq 16(%rsi), %r8
    movq 24(%rsi), %r9
    movq 32(%rsi), %r10
    movq 40(%rsi), %r11
    call ❰.rel (.sub (.label calleeLbl) .after_current_instruction)❱
    leaq 152(%rsp), %rsi
  ⸩ ++
  restore6AndRetProg epilogueLbl

theorem sqr_mont_sysv_core {L : Labels} {fnProg pre post : Program}
    {entryLbl bodyLbl calleeLbl epilogueLbl : Label}
    [layout : WellFormedLayout ((pre ++ fnProg) ++ post)]
    (hfn : fnProg = sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl)
    (hmem_entry : entryLbl ∈ Kraken.Program.labels ((pre ++ fnProg) ++ post))
    {t : MachineData} {a : Limbs6} {ra : Int64}
    {P_in R_a : DataMem → Prop} {P_out : Limbs6 → DataMem → Prop}
    (ha : a.Canonical)
    (hcallee_mem : calleeLbl ∈ Kraken.Program.labels ((pre ++ fnProg) ++ post))
    (hcallee_lbl : L.label? calleeLbl =
      ((pre ++ fnProg) ++ post).toExecutable.labels.label? calleeLbl)
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ fnProg) ++ post) ra'
        (fun s => s.regs.rdi = t.regs.rdi ∧
          InternalCC.Call a
            (Owned 48 (s.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (s.regs.rsp.toBitVec + 56#64) ⋆
              P_in ⋆ R') ra' s)
        (fun s st => ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (s.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (s.regs.rsp.toBitVec + 56#64) ⋆
              P_out res ⋆ R') ra' s st)
        calleeLbl hcallee_mem L)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 160 t.regs.rsp.toBitVec ⋆ P_in))
    (hp_a : ∀ m0, P_in m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) :
    Eventually (step1 ((pre ++ fnProg) ++ post).toExecutable L)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          SysV.Ret 160 (P_out res) ra t st.data)
      ⟨t, (((pre ++ fnProg) ++ post).toExecutable.labels.label?
        entryLbl).get (Kraken.label?_isSome_of_mem hmem_entry)⟩ := by
  subst hfn
  let l_pm : WellFormedLayout (pre ++ sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl) :=
    layout.take (pre ++ sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl)
  let _ : WellFormedLayout (sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl) := l_pm.drop pre
  have hstart_p : ((pre ++ sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl) ++ post).toExecutable.labels.label? entryLbl =
      some ((sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl).toExecutable.addrOf 0) :=
    Kraken.labels_append_left_subset (pre ++ sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl) post _ _
      (Kraken.labels_append_right_subset pre (sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl) _ _
        (Kraken.label?_of_getElem? (p := sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl) (j := 0) rfl))
  rw [show (((pre ++ sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl) ++ post).toExecutable.labels.label?
      entryLbl).get (Kraken.label?_isSome_of_mem hmem_entry) =
      (sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl).toExecutable.addrOf 0 by simp [hstart_p]]
  set sp := t.regs.rsp.toBitVec
  set ra_inner := (sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl).toExecutable.addrOf 16
  set callee := (((pre ++ sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl) ++ post).toExecutable.labels.label?
    calleeLbl).get (Kraken.label?_isSome_of_mem hcallee_mem)
  have hcallee_eq : L.label? calleeLbl = some callee := by
    rw [hcallee_lbl]; exact (Option.some_get (Kraken.label?_isSome_of_mem hcallee_mem)).symm
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  let R_inner := sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)
  have hres_split : t.dmem =⋆ Owned 48 (sp - 48#64) ⋆
      (RetCell ra sp ⋆ Owned 8 (sp - 160#64) ⋆ Owned 48 (sp - 152#64) ⋆
       Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ P_in) := by
    rw [reserve160_eq] at hmem; ecancel using hmem
  have hsp152 : sp - 48#64 - ((96 : Int64) + 8).toBitVec = sp - 152#64 := by
    rw [show ((96 : Int64) + 8).toBitVec = 104#64 from rfl]; bv_omega
  have hsp160 : sp - 152#64 - 8#64 = sp - 160#64 := by bv_omega
  have hsp_s1 : sp - 160#64 + 8#64 = sp - 152#64 := by bv_omega
  have hsp_s2 : sp - 160#64 + 56#64 = sp - 104#64 := by bv_omega
  have hsp_back : sp - 152#64 + (152 : Int64).toBitVec = sp := by
    rw [show (152 : Int64).toBitVec = 152#64 from rfl]; bv_omega
  have hpre : Eventually (step1 (sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl).toExecutable L)
      (fun st => st.pc = callee ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rsp.toBitVec = sp - 160#64 ∧
        st.data.df = false ∧
        InternalCC.Call a
          (Owned 48 (st.data.regs.rsp.toBitVec + 8#64) ⋆
            Owned 48 (st.data.regs.rsp.toBitVec + 56#64) ⋆
            P_in ⋆ R_inner) ra_inner st.data)
      ⟨t, (sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl).toExecutable.addrOf 0⟩ := by
    refine step_label rfl ?_
    kfrag (push6_callee_saved_spec (R := _)) hres_split
    rintro _ ⟨m_p, rfl, hm_p⟩; dsimp_regs
    refine step_sub_ri_add rfl ?_; intro _; dsimp_regs
    refine step_label rfl ?_
    have hm_p_s : m_p =⋆ (sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 160#64) ⋆
        Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64)) ⋆ P_in := by
      dsimp only [sv, sp]; ecancel using hm_p
    have hm_p_a := sep_lift hp_a hm_p_s
    step_ld_rm a.l0 (rw [norm_off0]; exact limbs6_p0 hm_p_a)
    step_ld_rm a.l1 (rw [norm_off8]; exact limbs6_p1 hm_p_a)
    step_ld_rm a.l2 (rw [norm_off16]; exact limbs6_p2 hm_p_a)
    step_ld_rm a.l3 (rw [norm_off24]; exact limbs6_p3 hm_p_a)
    step_ld_rm a.l4 (rw [norm_off32]; exact limbs6_p4 hm_p_a)
    step_ld_rm a.l5 (rw [norm_off40]; exact limbs6_p5 hm_p_a)
    rcases Owned.elim (n := 8) (a := sp - 160#64) (R := _)
      (by ecancel using hm_p_s) with ⟨bra, hlra, hbra⟩
    refine step_call_lbl rfl hcallee_eq
      (by dsimp only [Reg64s.get64]; rw [hsp152, hsp160]; exact hbra) hlra ?_
    dsimp_regs; rw [hsp152, hsp160]
    have hm_c := storeInt_bytes hbra hlra (v := ra_inner.toBitVec)
    refine Eventually.done _ ⟨rfl, rfl, rfl, hdf, ha, rfl, ?_⟩
    dsimp only [UInt64.toBitVec_ofBitVec, R_inner, sv, RetCell, Word64At]
    rw [hsp_s1, hsp_s2]
    ecancel using hm_c
  refine eventually_trans _ _ _ _
    (embed_slice pre (sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl) post _ _ hpre) ?_
  rintro ⟨s_call, pc_call⟩ ⟨rfl, hdi_c, hsp_c, hdf_c, hcall_c⟩
  refine eventually_trans _ _ _ _ (hcallee ra_inner R_inner s_call ⟨hdi_c, hcall_c⟩) ?_
  rintro ⟨s_ret, pc_ret⟩ ⟨rfl, res, hfm, hcan, _, hrsp_r, ⟨_, _, hdf_r, _⟩, hm_r⟩
  rw [hsp_c, hsp_s1] at hrsp_r hm_r; rw [hsp_s2] at hm_r
  refine embed_slice pre (sqrMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl) post _ _ ?_
  refine step_lea_disp rfl ?_; dsimp_regs
  have hrc_own := retcell_to_owned (ra := ra_inner) (a := sp - 160#64) (R := _)
    (by dsimp only [R_inner] at hm_r; ecancel using hm_r)
  kret (restore6_and_ret_spec (lbl := epilogueLbl) (t0 := t) (ra := ra)
      (R := Owned 8 (sp - 160#64) ⋆ Owned 48 (sp - 152#64) ⋆ Owned 48 (sp - 104#64) ⋆
            Owned 8 (sp - 56#64) ⋆ P_out res))
    ⟨by dsimp only [UInt64.toBitVec_ofBitVec]; rw [hrsp_r, hsp_back],
     hdf_r.trans hdf_c,
     by ecancel using hrc_own⟩
  rintro s_end ⟨hrsp', hdf', hsaved', hm'⟩
  refine ⟨rfl, res, hcan, hfm, hrsp', hdf', hsaved', ?_⟩
  rw [reserve160_eq]; ecancel using hm'

private def mulRoundProg
    (redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program)
    (accProg : Int64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program)
    (off_m off_b : Int64) (rx r1 r2 r3 r4 r5 r6 : Reg64) : Program :=
  redProg rx r1 r2 r3 .r13 ++
  (⸨prog|
    movq %❰.low rx .W64❱, 8+❰off_m❱(%rsp)
    xorq %❰.low rx .W64❱, %❰.low rx .W64❱
  ⸩ ++
  accProg off_b r1 r2 r3 r4 r5 r6 rx)

private theorem mul_round_spec_of {L : Labels}
    {redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    {accProg : Int64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    {off_m off_b : Int64} {rx r1 r2 r3 r4 r5 r6 : Reg64}
    [layout : WellFormedLayout (mulRoundProg redProg accProg off_m off_b rx r1 r2 r3 r4 r5 r6)]
    (a : Limbs6) (bi : BitVec 64) {b_in : Bool}
    {R_stk Ra Rb : DataMem → Prop}
    (hn_red : ([.rax, .rcx, .rdx, rx, r1, r2, r3, .r13] : List Reg64).Nodup := by decide)
    (hn_acc : ([.rax, .rbx, .rcx, .rdx, .rsi, .rbp, r1, r2, r3, r4, r5, r6, rx] : List Reg64).Nodup := by decide)
    (h_non_red : ∀ r ∈ [r4, r5, r6, .rsp, .rsi, .rbp, .rdi],
      r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ rx ∧ r ≠ r1 ∧ r ≠ r2 ∧ r ≠ r3 ∧ r ≠ .r13 := by decide)
    (h_non_acc : ∀ r ∈ [.r13, .rsp, .rsi, .rbp, .rdi],
      r ≠ .rax ∧ r ≠ .rbx ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ r1 ∧ r ≠ r2 ∧ r ≠ r3 ∧ r ≠ r4 ∧ r ≠ r5 ∧ r ≠ r6 ∧ r ≠ rx := by decide)
    (h_rx_ne : ∀ r ∈ [r1, r2, r3, r4, r5, r6, .rsi, .rbp], r ≠ rx := by decide)
    (hred : MontRedSpec L redProg)
    (hacc : MulAcc6Spec L accProg a) :
    FragmentSpec (mulRoundProg redProg accProg off_m off_b rx r1 r2 r3 r4 r5 r6)
      (fun s =>
        s.regs.get64 .r13 = BitVec.ofNat 64 b_in.toNat ∧
        (s.dmem =⋆ Owned 8 (s.regs.get64 .rsp + ((8 : Int64) + off_m).toBitVec) ⋆ R_stk) ∧
        (∀ m0, R_stk m0 → m0 =⋆ Limbs6At (s.regs.get64 .rsi) a ⋆ Ra) ∧
        (∀ m0, R_stk m0 → m0 =⋆ Word64At (s.regs.get64 .rbp + off_b.toBitVec) bi ⋆ Rb))
      (fun s s' =>
        ∃ d_out : Bool,
          (s'.dmem =⋆ Word64At (s.regs.get64 .rsp + ((8 : Int64) + off_m).toBitVec)
            (s.regs.get64 rx + (s.regs.get64 rx <<< 32)) ⋆ R_stk) ∧
          s'.df = s.df ∧ s'.zmms = s.zmms ∧
          s'.regs.get64 .r13 = BitVec.ofNat 64 d_out.toNat ∧
          s'.regs.get64 .rsp = s.regs.get64 .rsp ∧
          s'.regs.get64 .rsi = s.regs.get64 .rsi ∧
          s'.regs.get64 .rbp = s.regs.get64 .rbp ∧
          s'.regs.get64 .rdi = s.regs.get64 .rdi ∧
          ((s.regs.get64 rx).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r1).toNat : ℤ) +
              2 ^ 128 * ((s.regs.get64 r2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r3).toNat : ℤ) +
              2 ^ 256 * ((s.regs.get64 r4).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 r5).toNat : ℤ) +
              2 ^ 384 * ((s.regs.get64 r6).toNat : ℤ) - (if b_in then (2 ^ 192 : ℤ) else 0) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (p : ℤ) +
              2 ^ 64 * ((a.toNat : ℤ) * (bi.toNat : ℤ)) =
            2 ^ 64 * (((s'.regs.get64 r1).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 r2).toNat : ℤ) +
              2 ^ 128 * ((s'.regs.get64 r3).toNat : ℤ) + 2 ^ 192 * ((s'.regs.get64 r4).toNat : ℤ) +
              2 ^ 256 * ((s'.regs.get64 r5).toNat : ℤ) + 2 ^ 320 * ((s'.regs.get64 r6).toNat : ℤ) +
              2 ^ 384 * ((s'.regs.get64 rx).toNat : ℤ) - (if d_out then (2 ^ 192 : ℤ) else 0)) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hb_in, hmem, hp_a, hp_b⟩ => by
    dsimp only [mulRoundProg] at layout ⊢
    refine step_append_frag (hred hn_red (b_in := b_in)) hb_in ?_
    rintro l₂ hl₂ _ ⟨q, sq, z1, z2, z3, d_out, rfl, _, hq_rx, hq_1, hq_2, hq_3, hq_13, hfq, hred_eq⟩
    have hq_pres : ∀ r ∈ [r4, r5, r6, .rsp, .rsi, .rbp, .rdi], q.get64 r = s.regs.get64 r := by
      intro r hr; rcases h_non_red r hr with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      exact hfq r h0 h1 h2 h3 h4 h5 h6 h7
    have hq_sp : q.get64 .rsp = s.regs.get64 .rsp := hq_pres .rsp (by simp)
    have hq_si : q.get64 .rsi = s.regs.get64 .rsi := hq_pres .rsi (by simp)
    have hq_bp : q.get64 .rbp = s.regs.get64 .rbp := hq_pres .rbp (by simp)
    have hq_di : q.get64 .rdi = s.regs.get64 .rdi := hq_pres .rdi (by simp)
    have hq_4  : q.get64 r4   = s.regs.get64 r4   := hq_pres r4   (by simp)
    have hq_5  : q.get64 r5   = s.regs.get64 r5   := hq_pres r5   (by simp)
    have hq_6  : q.get64 r6   = s.regs.get64 r6   := hq_pres r6   (by simp)
    refine step_mov_mr_add_owned rfl (R := R_stk) (by rw [hq_sp]; exact hmem) ?_
    intro dm hdm; rw [hq_sp, hq_rx] at hdm
    refine step_xor_self rfl ?_; intro _ _
    refine step_fragment_slice (k := 2) (hacc hn_acc bi _ _)
      ⟨by rw [get64_set64_self],
       by rw [get64_set64_ne _ (h_rx_ne .rsi (by simp)).symm, hq_si]; exact sep_lift hp_a hdm,
       by rw [get64_set64_ne _ (h_rx_ne .rbp (by simp)).symm, hq_bp]; exact sep_lift hp_b hdm⟩
      ?_ (hk' := Nat.add_comm _ _) (hdrop := List.take_length)
    intro g ⟨hm, hdf, hzm, hfg, hrow⟩
    have hg_pres : ∀ r ∈ [.r13, .rsp, .rsi, .rbp, .rdi], g.regs.get64 r = q.get64 r := by
      intro r hr; rcases h_non_acc r hr with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      rw [hfg r h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, get64_set64_ne _ h10.symm]
    simp only [get64_set64_ne _ (h_rx_ne r1 (by simp)).symm,
      get64_set64_ne _ (h_rx_ne r2 (by simp)).symm,
      get64_set64_ne _ (h_rx_ne r3 (by simp)).symm,
      get64_set64_ne _ (h_rx_ne r4 (by simp)).symm,
      get64_set64_ne _ (h_rx_ne r5 (by simp)).symm,
      get64_set64_ne _ (h_rx_ne r6 (by simp)).symm,
      hq_1, hq_2, hq_3, hq_4, hq_5, hq_6] at hrow
    refine Eventually.done _ ⟨?_, d_out, hm ▸ hdm, hdf, hzm,
      (hg_pres .r13 (by simp)).trans hq_13,
      (hg_pres .rsp (by simp)).trans hq_sp,
      (hg_pres .rsi (by simp)).trans hq_si,
      (hg_pres .rbp (by simp)).trans hq_bp,
      (hg_pres .rdi (by simp)).trans hq_di,
      by generalize a.toNat = an at hrow ⊢; dsimp only [Limbs6.toNat] at hrow; push_cast at hrow
         linear_combination hred_eq - 2 ^ 64 * hrow⟩
    subst hl₂
    refine (Kraken.Program.addrOf_drop (redProg rx r1 r2 r3 .r13) _
      ((accProg off_b r1 r2 r3 r4 r5 r6 rx).length + 2) (l := layout.toLayout)).trans ?_
    congr 1
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

def mulMontBodyProg (row0Prog : Program)
    (redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program)
    (accProg : Int64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program) : Program :=
  row0Prog ++
  (mulRoundProg redProg accProg 0 8 .r15 .r8 .r9 .r10 .r11 .r12 .r14 ++
  (mulRoundProg redProg accProg 8 16 .r8 .r9 .r10 .r11 .r12 .r14 .r15 ++
  (mulRoundProg redProg accProg 16 24 .r9 .r10 .r11 .r12 .r14 .r15 .r8 ++
  (mulRoundProg redProg accProg 24 32 .r10 .r11 .r12 .r14 .r15 .r8 .r9 ++
  (mulRoundProg redProg accProg 32 40 .r11 .r12 .r14 .r15 .r8 .r9 .r10 ++
  (redProg .r12 .r14 .r15 .r8 .r13 ++
  (⸨prog| movq %r12, 8+40(%rsp) ⸩ ++
  AsmB.mulMontEpilogue)))))))

theorem mul_mont_body_core_of {L : Labels} {prog row0Prog : Program}
    {redProg : Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    {accProg : Int64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Reg64 → Program}
    {bReg : Reg64}
    [layout : WellFormedLayout prog]
    (hprog : prog = mulMontBodyProg row0Prog redProg accProg)
    (a b old : Limbs6) (lpoly ra : Int64)
    (P R_poly R_a R_b R_write : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hlt : a.toNat * b.toNat < p * 2 ^ 384)
    (hrow0 : ∀ [WellFormedLayout row0Prog] (Ra' : DataMem → Prop),
      FragmentSpec row0Prog
        (fun s => s.regs.get64 bReg = b.l0 ∧ s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ Ra')
        (fun s s' =>
          s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
          s'.regs.get64 .r13 = 0#64 ∧
          s'.regs.get64 .rdi = s.regs.rdi.toBitVec ∧
          s'.regs.get64 .rsi = s.regs.rsi.toBitVec ∧
          s'.regs.get64 .rbp = s.regs.rbp.toBitVec ∧
          s'.regs.get64 .rsp = s.regs.rsp.toBitVec ∧
          ((s'.regs.get64 .r15).toNat : ℤ) + 2 ^ 64 * ((s'.regs.get64 .r8).toNat : ℤ) +
              2 ^ 128 * ((s'.regs.get64 .r9).toNat : ℤ) + 2 ^ 192 * ((s'.regs.get64 .r10).toNat : ℤ) +
              2 ^ 256 * ((s'.regs.get64 .r11).toNat : ℤ) + 2 ^ 320 * ((s'.regs.get64 .r12).toNat : ℤ) +
              2 ^ 384 * ((s'.regs.get64 .r14).toNat : ℤ) =
            (a.toNat : ℤ) * (b.l0.toNat : ℤ)) L)
    (hred : MontRedSpec L redProg)
    (hacc : MulAcc6Spec L accProg a) :
    CallSpec prog ra
      (fun t =>
        t.regs.get64 bReg = b.l0 ∧
        (t.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ P) ∧
        (∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
        (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b) ∧
        (∀ m0, P m0 → m0 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t s =>
        ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
            ra t s) (L := L) := by
  subst hprog
  refine CallSpec.of_addrOf_zero ?_
  rintro t ⟨hbreg, hmem, hp_poly, hp_a, hp_b, hp_write⟩
  set sp := t.regs.rsp.toBitVec
  set b_ptr := t.regs.rbp.toBitVec
  set r_ptr := t.regs.rdi.toBitVec
  have hsp16 : sp + 8#64 + 8#64 = sp + 16#64 := by bv_omega
  have hsp24 : sp + 8#64 + 16#64 = sp + 24#64 := by bv_omega
  have hsp32 : sp + 8#64 + 24#64 = sp + 32#64 := by bv_omega
  have hsp40 : sp + 8#64 + 32#64 = sp + 40#64 := by bv_omega
  have hsp48 : sp + 8#64 + 40#64 = sp + 48#64 := by bv_omega
  have hstk0 : t.dmem =⋆ Owned 8 (sp + 8#64) ⋆
      (Owned 8 (sp + 16#64) ⋆ Owned 8 (sp + 24#64) ⋆ Owned 8 (sp + 32#64) ⋆
       Owned 8 (sp + 40#64) ⋆ Owned 8 (sp + 48#64) ⋆ P) := by
    rw [owned48_eq, hsp16, hsp24, hsp32, hsp40, hsp48] at hmem
    ecancel using hmem
  dsimp only [mulMontBodyProg] at layout ⊢
  refine step_append_frag (hrow0 _) ⟨hbreg, sep_lift hp_a hmem⟩ ?_
  rintro _ _ g0 ⟨hm0, hdf0, hzm0, hg0_13, hg0_di, hg0_si, hg0_bp, hg0_sp, hrow0_eq⟩
  set x0 := g0.regs.get64 .r15
  refine step_append_frag (mul_round_spec_of (off_m := 0) (off_b := 8) (rx := .r15) (r1 := .r8) (r2 := .r9)
      (r3 := .r10) (r4 := .r11) (r5 := .r12) (r6 := .r14) a b.l1 (b_in := false)
      (hred := hred) (hacc := hacc))
    ⟨hg0_13, by rw [hm0, hg0_sp, norm_add8_0]; exact hstk0,
     fun _ h => by rw [hg0_si]; exact sep_lift hp_a (by ecancel using h),
     fun _ h => by rw [hg0_bp, norm_off8]; exact sep_lift (fun m0 hm0 => limbs6_p1 (hp_b m0 hm0)) (by ecancel using h)⟩ ?_
  rintro _ _ g1 ⟨d0, hdm0, hdf1, hzm1, hg1_13, hg1_sp, hg1_si, hg1_bp, hg1_di, hr0⟩
  rw [hg0_sp, norm_add8_0] at hdm0
  rw [hg0_sp] at hg1_sp; rw [hg0_si] at hg1_si; rw [hg0_bp] at hg1_bp; rw [hg0_di] at hg1_di
  set x1 := g1.regs.get64 .r8
  refine step_append_frag (mul_round_spec_of (off_m := 8) (off_b := 16) (rx := .r8) (r1 := .r9) (r2 := .r10)
      (r3 := .r11) (r4 := .r12) (r5 := .r14) (r6 := .r15) a b.l2 (b_in := d0)
      (hred := hred) (hacc := hacc))
    ⟨hg1_13, by rw [hg1_sp, norm_add8_8]; ecancel using hdm0,
     fun _ h => by rw [hg1_si]; exact sep_lift hp_a (by ecancel using h),
     fun _ h => by rw [hg1_bp, norm_off16]; exact sep_lift (fun m0 hm0 => limbs6_p2 (hp_b m0 hm0)) (by ecancel using h)⟩ ?_
  rintro _ _ g2 ⟨d1, hdm1, hdf2, hzm2, hg2_13, hg2_sp, hg2_si, hg2_bp, hg2_di, hr1⟩
  rw [hg1_sp, norm_add8_8] at hdm1
  rw [hg1_sp] at hg2_sp; rw [hg1_si] at hg2_si; rw [hg1_bp] at hg2_bp; rw [hg1_di] at hg2_di
  set x2 := g2.regs.get64 .r9
  refine step_append_frag (mul_round_spec_of (off_m := 16) (off_b := 24) (rx := .r9) (r1 := .r10) (r2 := .r11)
      (r3 := .r12) (r4 := .r14) (r5 := .r15) (r6 := .r8) a b.l3 (b_in := d1)
      (hred := hred) (hacc := hacc))
    ⟨hg2_13, by rw [hg2_sp, norm_add8_16]; ecancel using hdm1,
     fun _ h => by rw [hg2_si]; exact sep_lift hp_a (by ecancel using h),
     fun _ h => by rw [hg2_bp, norm_off24]; exact sep_lift (fun m0 hm0 => limbs6_p3 (hp_b m0 hm0)) (by ecancel using h)⟩ ?_
  rintro _ _ g3 ⟨d2, hdm2, hdf3, hzm3, hg3_13, hg3_sp, hg3_si, hg3_bp, hg3_di, hr2⟩
  rw [hg2_sp, norm_add8_16] at hdm2
  rw [hg2_sp] at hg3_sp; rw [hg2_si] at hg3_si; rw [hg2_bp] at hg3_bp; rw [hg2_di] at hg3_di
  set x3 := g3.regs.get64 .r10
  refine step_append_frag (mul_round_spec_of (off_m := 24) (off_b := 32) (rx := .r10) (r1 := .r11) (r2 := .r12)
      (r3 := .r14) (r4 := .r15) (r5 := .r8) (r6 := .r9) a b.l4 (b_in := d2)
      (hred := hred) (hacc := hacc))
    ⟨hg3_13, by rw [hg3_sp, norm_add8_24]; ecancel using hdm2,
     fun _ h => by rw [hg3_si]; exact sep_lift hp_a (by ecancel using h),
     fun _ h => by rw [hg3_bp, norm_off32]; exact sep_lift (fun m0 hm0 => limbs6_p4 (hp_b m0 hm0)) (by ecancel using h)⟩ ?_
  rintro _ _ g4 ⟨d3, hdm3, hdf4, hzm4, hg4_13, hg4_sp, hg4_si, hg4_bp, hg4_di, hr3⟩
  rw [hg3_sp, norm_add8_24] at hdm3
  rw [hg3_sp] at hg4_sp; rw [hg3_si] at hg4_si; rw [hg3_bp] at hg4_bp; rw [hg3_di] at hg4_di
  set x4 := g4.regs.get64 .r11
  refine step_append_frag (mul_round_spec_of (off_m := 32) (off_b := 40) (rx := .r11) (r1 := .r12) (r2 := .r14)
      (r3 := .r15) (r4 := .r8) (r5 := .r9) (r6 := .r10) a b.l5 (b_in := d3)
      (hred := hred) (hacc := hacc))
    ⟨hg4_13, by rw [hg4_sp, norm_add8_32]; ecancel using hdm3,
     fun _ h => by rw [hg4_si]; exact sep_lift hp_a (by ecancel using h),
     fun _ h => by rw [hg4_bp, norm_off40]; exact sep_lift (fun m0 hm0 => limbs6_p5 (hp_b m0 hm0)) (by ecancel using h)⟩ ?_
  rintro _ _ g5 ⟨d4, hdm4, hdf5, hzm5, hg5_13, hg5_sp, _, hg5_bp, hg5_di, hr4⟩
  rw [hg4_sp, norm_add8_32] at hdm4
  rw [hg4_sp] at hg5_sp; rw [hg4_bp] at hg5_bp; rw [hg4_di] at hg5_di
  set x5 := g5.regs.get64 .r12
  refine step_append_frag (hred (rx := .r12) (r1 := .r14) (r2 := .r15) (r3 := .r8) (rb := .r13)
      (by decide) (b_in := d4)) hg5_13 ?_
  rintro _ _ _ ⟨q5, sq5, z51, z52, z53, d5, rfl, hcf5, hq5_12, hq5_14, hq5_15, hq5_8, _, hfq5, hred5⟩
  have hq5_sp : q5.get64 .rsp = sp := by reg_frame hfq5, hg5_sp
  have hq5_bp : q5.get64 .rbp = b_ptr := by reg_frame hfq5, hg5_bp
  have hq5_di : q5.get64 .rdi = r_ptr := by reg_frame hfq5, hg5_di
  have hq5_9  : q5.get64 .r9  = g5.regs.get64 .r9  := by reg_frame hfq5
  have hq5_10 : q5.get64 .r10 = g5.regs.get64 .r10 := by reg_frame hfq5
  have hq5_11 : q5.get64 .r11 = g5.regs.get64 .r11 := by reg_frame hfq5
  refine step_mov_mr_add_owned rfl (by rw [hq5_sp, norm_add8_40]; ecancel using hdm4) ?_
  intro dm5 hdm5; rw [hq5_sp, norm_add8_40, hq5_12] at hdm5
  let mVec : Limbs6 := ⟨x0 + (x0 <<< 32), x1 + (x1 <<< 32), x2 + (x2 <<< 32),
                        x3 + (x3 <<< 32), x4 + (x4 <<< 32), x5 + (x5 <<< 32)⟩
  let uVec : Limbs6 := ⟨z51, z52, z53, g5.regs.get64 .r9, g5.regs.get64 .r10, g5.regs.get64 .r11⟩
  have hdm5_m : dm5 =⋆ Limbs6At (sp + 8#64) mVec ⋆ P := by
    dsimp only [Limbs6At, mVec]
    rw [hsp16, hsp24, hsp32, hsp40, hsp48]
    ecancel using hdm5
  have hmont : ((a.toNat * b.toNat : ℕ) : ℤ) + (mVec.toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * ((mVec.toNat : ℤ) + (uVec.toNat : ℤ) - (if d5 then (2 ^ 192 : ℤ) else 0)) := by
    have hite192 : (if d5 then (2 ^ 192 : ℤ) else 0) = 2 ^ 192 * (if d5 then (1 : ℤ) else 0) := by
      cases d5 <;> simp
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hr0
    rw [hite192] at hred5 ⊢
    generalize a.toNat = an at hrow0_eq hr0 hr1 hr2 hr3 hr4 ⊢
    dsimp only [Limbs6.toNat, mVec, uVec]
    push_cast
    linear_combination -hrow0_eq + hr0 + 2 ^ 64 * hr1 + 2 ^ 128 * hr2 + 2 ^ 192 * hr3 +
      2 ^ 256 * hr4 + 2 ^ 320 * hred5
  have hreg_u : RegLimbs q5 = uVec := by
    dsimp only [Reg64s.get64] at hq5_14 hq5_15 hq5_8 hq5_9 hq5_10 hq5_11
    simp only [RegLimbs, Reg64s.get64, uVec, hq5_14, hq5_15, hq5_8, hq5_9, hq5_10, hq5_11]
  kret (mul_mont_epilogue_spec (T := a.toNat * b.toNat) (u := uVec) (m := mVec) (old := old)
      (b_in := d5) (lpoly := lpoly) (ra := ra)
      (R_poly := Limbs6At (sp + 8#64) mVec ⋆ R_poly) (R_m := P)
      (R_write := Limbs6At (sp + 8#64) mVec ⋆ R_write) hlpoly hlt hmont)
    ⟨hreg_u, hcf5,
     sep_lift hp_poly hdm5_m,
     by rw [show q5.rsp.toBitVec = sp from hq5_sp]; exact hdm5_m,
     by rw [show q5.rsp.toBitVec = sp from hq5_sp, show q5.rdi.toBitVec = r_ptr from hq5_di]
        have hw := sep_lift hp_write hdm5_m
        ecancel using hw⟩
  rintro s' ⟨res, hcan, hfp, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  refine ⟨rfl, res, mul_canonical_toFpMont hfp, hcan, hrl, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hrsp]; exact congrArg (· + 8#64) hq5_sp
  · rw [hrdi]; exact UInt64.eq_of_toBitVec_eq hq5_di
  · rw [hrbp]; exact UInt64.eq_of_toBitVec_eq hq5_bp
  · rw [hdf, hdf5, hdf4, hdf3, hdf2, hdf1, hdf0]
  · rw [hzmms, hzm5, hzm4, hzm3, hzm2, hzm1, hzm0]
  · rw [show q5.rsp.toBitVec = sp from hq5_sp, show q5.rdi.toBitVec = r_ptr from hq5_di] at hm
    have hfold := limbs6_to_owned48 (a := sp + 8#64) (x := mVec) (R := _) (by ecancel using hm)
    dsimp only [sp, r_ptr] at hfold ⊢
    ecancel using hfold

theorem mul_mont_call_spec_of {L : Labels} {prog : Program} {lbl : Label} {bReg : Reg64}
    [WellFormedLayout prog]
    (hhead : prog = .label lbl :: prog.tail)
    {a b old : Limbs6} {lpoly ra : Int64}
    {Pre : MachineData → Prop} {M_out : MachineData → Limbs6 → DataMem → Prop}
    (hbody : ∀ [WellFormedLayout prog.tail]
      (P R_poly R_a R_b R_write : DataMem → Prop), a.toNat * b.toNat < p * 2 ^ 384 →
      CallSpec prog.tail ra
        (fun t =>
          t.regs.get64 bReg = b.l0 ∧
          (t.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ P) ∧
          (∀ m0, P m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
          (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
          (∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b) ∧
          (∀ m0, P m0 → m0 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
        (fun t s =>
          ∃ res : Limbs6,
            res.toFpMont = a.toFpMont * b.toFpMont ∧
            InternalCC.RetAdd res
              (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
              ra t s) (L := L))
    (hpre : ∀ t, Pre t →
      a.Canonical ∧ b.Canonical ∧
      ∃ M_in R_poly R_a R_b R_write,
        InternalCC.CallMul bReg b.l0 M_in ra t ∧
        (∀ m0, M_in m0 → m0 =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b) ∧
        (∀ m0, M_in m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) ∧
        (∀ res m0, (m0 =⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) →
          m0 =⋆ M_out t res)) :
    CallSpec prog ra Pre
      (fun t st => ∃ res : Limbs6,
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        InternalCC.RetAdd res (M_out t res) ra t st)
      lbl (by rw [hhead]; simp [Kraken.Program.labels]) (L := L) := by
  refine CallSpec.cast hhead.symm (CallSpec.of_label_cons fun t ht => ?_)
  rcases hpre t ht with
    ⟨ha, hb, M_in, R_poly, R_a, R_b, R_write, ⟨hbreg, hmem⟩, hpoly, ha', hb', hwrite, hout⟩
  refine eventually_weaken _ _ _ _ ?_
    (hbody
      (RetCell ra t.regs.rsp.toBitVec ⋆ M_in)
      (RetCell ra t.regs.rsp.toBitVec ⋆ R_poly)
      (RetCell ra t.regs.rsp.toBitVec ⋆ R_a)
      (RetCell ra t.regs.rsp.toBitVec ⋆ R_b)
      R_write (mul_lt_p_mul_R ha hb) t
      ⟨hbreg, by ecancel using hmem,
        fun _ h => sep_lift hpoly h,
        fun _ h => sep_lift ha' h,
        fun _ h => sep_lift hb' h,
        fun _ h => by have h' := sep_lift hwrite h; ecancel using h'⟩)
  rintro st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm⟩
  refine ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, ?_⟩
  have h' := Std.ExtHashMap.sep_lift_right (hout res) (sep_mp (Std.ExtHashMap.sep_comm _ _) hm)
  ecancel using h'

def mulMontSysVProg (entryLbl bodyLbl calleeLbl epilogueLbl : Label) (bReg : Reg64) : Program :=
  ⸨prog|
  ❰entryLbl❱:
  ⸩ ++
  push6CalleeSavedProg ++
  ⸨prog|
    subq $48+8, %rsp
  ❰bodyLbl❱:
    movq %rdx, %rbp
    movq 0(%rbp), %❰.low bReg .W64❱
    call ❰.rel (.sub (.label calleeLbl) .after_current_instruction)❱
    leaq 104(%rsp), %rsi
  ⸩ ++
  restore6AndRetProg epilogueLbl

theorem mul_mont_sysv_core {L : Labels} {fnProg pre post : Program}
    {entryLbl bodyLbl calleeLbl epilogueLbl : Label} {bReg : Reg64}
    [layout : WellFormedLayout ((pre ++ fnProg) ++ post)]
    (hfn : fnProg = mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg)
    (hmem_entry : entryLbl ∈ Kraken.Program.labels ((pre ++ fnProg) ++ post))
    (hbreg_ne : bReg ≠ .rdi ∧ bReg ≠ .rsi ∧ bReg ≠ .rbp ∧ bReg ≠ .rsp := by decide)
    {t : MachineData} {a b : Limbs6} {ra : Int64}
    {P_in R_b : DataMem → Prop} {P_out : Limbs6 → DataMem → Prop}
    (hcallee_mem : calleeLbl ∈ Kraken.Program.labels ((pre ++ fnProg) ++ post))
    (hcallee_lbl : L.label? calleeLbl =
      ((pre ++ fnProg) ++ post).toExecutable.labels.label? calleeLbl)
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ fnProg) ++ post) ra'
        (fun s => s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rbp = t.regs.rdx ∧
          InternalCC.CallMul bReg b.l0 (P_in ⋆ R') ra' s)
        (fun s st => ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          InternalCC.RetAdd res (Owned 48 (s.regs.rsp.toBitVec + 8#64) ⋆ P_out res ⋆ R') ra' s st)
        calleeLbl hcallee_mem L)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 112 t.regs.rsp.toBitVec ⋆ P_in))
    (hp_b : ∀ m0, P_in m0 → m0 =⋆ Limbs6At t.regs.rdx.toBitVec b ⋆ R_b) :
    Eventually (step1 ((pre ++ fnProg) ++ post).toExecutable L)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFpMont = a.toFpMont * b.toFpMont ∧
          SysV.Ret 112 (P_out res) ra t st.data)
      ⟨t, (((pre ++ fnProg) ++ post).toExecutable.labels.label?
        entryLbl).get (Kraken.label?_isSome_of_mem hmem_entry)⟩ := by
  subst hfn
  rcases hbreg_ne with ⟨hb_di, hb_si, hb_bp, hb_sp⟩
  let l_pm : WellFormedLayout (pre ++ mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg) :=
    layout.take (pre ++ mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg)
  let _ : WellFormedLayout (mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg) := l_pm.drop pre
  have hstart_p : ((pre ++ mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg) ++ post).toExecutable.labels.label? entryLbl =
      some ((mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg).toExecutable.addrOf 0) :=
    Kraken.labels_append_left_subset (pre ++ mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg) post _ _
      (Kraken.labels_append_right_subset pre (mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg) _ _
        (Kraken.label?_of_getElem? (p := mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg) (j := 0) rfl))
  rw [show (((pre ++ mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg) ++ post).toExecutable.labels.label?
      entryLbl).get (Kraken.label?_isSome_of_mem hmem_entry) =
      (mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg).toExecutable.addrOf 0 by simp [hstart_p]]
  set sp := t.regs.rsp.toBitVec
  set ra_inner := (mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg).toExecutable.addrOf 12
  set callee := (((pre ++ mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg) ++ post).toExecutable.labels.label?
    calleeLbl).get (Kraken.label?_isSome_of_mem hcallee_mem)
  have hcallee_eq : L.label? calleeLbl = some callee := by
    rw [hcallee_lbl]; exact (Option.some_get (Kraken.label?_isSome_of_mem hcallee_mem)).symm
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  let R_inner := sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 56#64)
  have hres_split : t.dmem =⋆ Owned 48 (sp - 48#64) ⋆
      (RetCell ra sp ⋆ Owned 8 (sp - 112#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ P_in) := by
    rw [reserve112_eq] at hmem; ecancel using hmem
  have hsp104 : sp - 48#64 - ((48 : Int64) + 8).toBitVec = sp - 104#64 := by
    rw [show ((48 : Int64) + 8).toBitVec = 56#64 from rfl]; bv_omega
  have hsp112 : sp - 104#64 - 8#64 = sp - 112#64 := by bv_omega
  have hsp_scr : sp - 112#64 + 8#64 = sp - 104#64 := by bv_omega
  have hsp_back : sp - 104#64 + (104 : Int64).toBitVec = sp := by
    rw [show (104 : Int64).toBitVec = 104#64 from rfl]; bv_omega
  have hpre : Eventually (step1 (mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg).toExecutable L)
      (fun st => st.pc = callee ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rsi = t.regs.rsi ∧
        st.data.regs.rbp = t.regs.rdx ∧ st.data.regs.rsp.toBitVec = sp - 112#64 ∧
        st.data.df = false ∧
        InternalCC.CallMul bReg b.l0 (P_in ⋆ R_inner) ra_inner st.data)
      ⟨t, (mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg).toExecutable.addrOf 0⟩ := by
    refine step_label rfl ?_
    kfrag (push6_callee_saved_spec (R := _)) hres_split
    rintro _ ⟨m_p, rfl, hm_p⟩; dsimp_regs
    refine step_sub_ri_add rfl ?_; intro _; dsimp_regs
    refine step_label rfl ?_
    refine step_mov_rr rfl ?_; dsimp_regs
    have hm_p_s : m_p =⋆ (sv ⋆ RetCell ra sp ⋆ Owned 8 (sp - 112#64) ⋆
        Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64)) ⋆ P_in := by
      dsimp only [sv, sp]; ecancel using hm_p
    refine step_mov_rm rfl (val := b.l0)
      (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact limbs6_p0 (sep_lift hp_b hm_p_s)) ?_
    rcases Owned.elim (n := 8) (a := sp - 112#64) (R := _)
      (by ecancel using hm_p_s) with ⟨bra, hlra, hbra⟩
    have hsp_eq : (({ t.regs with
          rsp := UInt64.ofBitVec (sp - 48#64 - ((48 : Int64) + 8).toBitVec),
          rbp := t.regs.rdx }).set64 bReg b.l0).get64 .rsp = sp - 104#64 := by
      rw [get64_set64_ne _ hb_sp]; dsimp_regs; exact hsp104
    refine step_call_lbl rfl hcallee_eq (by rw [hsp_eq, hsp112]; exact hbra) hlra ?_
    rw [hsp_eq, hsp112]
    have hm_c := storeInt_bytes hbra hlra (v := ra_inner.toBitVec)
    have hrdi_eq : ((({ t.regs with
          rsp := UInt64.ofBitVec (sp - 48#64 - ((48 : Int64) + 8).toBitVec),
          rbp := t.regs.rdx }).set64 bReg b.l0).set64 .rsp (sp - 112#64)).get64 .rdi =
        t.regs.rdi.toBitVec := by
      rw [get64_set64_ne _ (by decide), get64_set64_ne _ hb_di]; rfl
    have hrsi_eq : ((({ t.regs with
          rsp := UInt64.ofBitVec (sp - 48#64 - ((48 : Int64) + 8).toBitVec),
          rbp := t.regs.rdx }).set64 bReg b.l0).set64 .rsp (sp - 112#64)).get64 .rsi =
        t.regs.rsi.toBitVec := by
      rw [get64_set64_ne _ (by decide), get64_set64_ne _ hb_si]; rfl
    have hrbp_eq : ((({ t.regs with
          rsp := UInt64.ofBitVec (sp - 48#64 - ((48 : Int64) + 8).toBitVec),
          rbp := t.regs.rdx }).set64 bReg b.l0).set64 .rsp (sp - 112#64)).get64 .rbp =
        t.regs.rdx.toBitVec := by
      rw [get64_set64_ne _ (by decide), get64_set64_ne _ hb_bp]; rfl
    have hbreg_eq : ((({ t.regs with
          rsp := UInt64.ofBitVec (sp - 48#64 - ((48 : Int64) + 8).toBitVec),
          rbp := t.regs.rdx }).set64 bReg b.l0).set64 .rsp (sp - 112#64)).get64 bReg = b.l0 := by
      rw [get64_set64_ne _ hb_sp.symm, get64_set64_self]
    refine Eventually.done _ ⟨rfl, UInt64.eq_of_toBitVec_eq hrdi_eq, UInt64.eq_of_toBitVec_eq hrsi_eq,
      UInt64.eq_of_toBitVec_eq hrbp_eq, by simp only [Reg64s.set64, UInt64.toBitVec_ofBitVec],
      hdf, hbreg_eq, ?_⟩
    dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec, R_inner, sv, RetCell, Word64At]
    rw [hsp_scr]; ecancel using hm_c
  refine eventually_trans _ _ _ _
    (embed_slice pre (mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg) post _ _ hpre) ?_
  rintro ⟨s_call, pc_call⟩ ⟨rfl, hdi_c, hsi_c, hbp_c, hsp_c, hdf_c, hcall_c⟩
  refine eventually_trans _ _ _ _ (hcallee ra_inner R_inner s_call ⟨hdi_c, hsi_c, hbp_c, hcall_c⟩) ?_
  rintro ⟨s_ret, pc_ret⟩ ⟨rfl, res, hfm, hcan, _, hrsp_r, ⟨_, _, hdf_r, _⟩, hm_r⟩
  rw [hsp_c, hsp_scr] at hrsp_r hm_r
  refine embed_slice pre (mulMontSysVProg entryLbl bodyLbl calleeLbl epilogueLbl bReg) post _ _ ?_
  refine step_lea_disp rfl ?_; dsimp_regs
  have hrc_own := retcell_to_owned (ra := ra_inner) (a := sp - 112#64) (R := _)
    (by dsimp only [R_inner] at hm_r; ecancel using hm_r)
  kret (restore6_and_ret_spec (lbl := epilogueLbl) (t0 := t) (ra := ra)
      (R := Owned 8 (sp - 112#64) ⋆ Owned 48 (sp - 104#64) ⋆ Owned 8 (sp - 56#64) ⋆ P_out res))
    ⟨by dsimp only [UInt64.toBitVec_ofBitVec]; rw [hrsp_r, hsp_back],
     hdf_r.trans hdf_c,
     by ecancel using hrc_own⟩
  rintro s_end ⟨hrsp', hdf', hsaved', hm'⟩
  refine ⟨rfl, res, hcan, hfm, hrsp', hdf', hsaved', ?_⟩
  rw [reserve112_eq]; ecancel using hm'

end P384.FieldMontCommon
