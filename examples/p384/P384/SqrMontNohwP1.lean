import P384.AsmC
import P384.MontSep
import P384.MontMulAccNohw
import P384.SqrMontADXSq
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
open P384.SqrMontADXSq (shiftRsp get_len no_ov1)

namespace P384.SqrMontNohw

def sqrNohwProg (base : Int64) : Program :=
  shiftRsp base ((AsmC.ord_sqr_mont_nohw.drop 19).take 166)

theorem sqrNohwProg_field : sqrNohwProg 8 = AsmB.sqr_montq.tail.take 166 := rfl
theorem sqrNohwProg_ord : sqrNohwProg 0 = (AsmC.ord_sqr_mont_nohw.drop 19).take 166 := rfl
theorem sqrNohwProg_len (base : Int64) : (sqrNohwProg base).length = 166 := rfl

private def mulStep0Prog (ra rb t_lo t_hi : Reg64) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low ra .W64))))),
  .instr (.regular .W64 .W64 (.mul (.reg (.low rb .W64)))),
  .instr (.regular .W64 .W64 (.add (.reg (.low t_lo .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low t_hi .W64)) (.regOrMem (.reg (.low .rdx .W64)))))
]

private def mulAccRRProg (ra rb ti : Reg64) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low ra .W64))))),
  .instr (.regular .W64 .W64 (.mul (.reg (.low rb .W64)))),
  .instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.add (.reg (.low ti .W64)) (.regOrMem (.reg (.low .rax .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rdx .W64)))))
]

private abbrev r0HeadProg (base : Int64) : Program := (sqrNohwProg base).take 4
private theorem r0HeadProg_len (base : Int64) : (r0HeadProg base).length = 4 := rfl
private theorem sl_r0_1 (base : Int64) : ((sqrNohwProg base).drop 4).take 5 = mulStep0Prog .r14 .r8 .rcx .r12 := rfl
private theorem sl_r0_2 (base : Int64) : ((sqrNohwProg base).drop 9).take 5 = mulStep0Prog .r14 .r9 .r12 .r13 := rfl
private theorem sl_r0_3 (base : Int64) : ((sqrNohwProg base).drop 14).take 5 = mulStep0Prog .r14 .r10 .r13 .rsi := rfl
private theorem sl_r0_4 (base : Int64) : ((sqrNohwProg base).drop 19).take 5 = mulStep0Prog .r14 .r11 .rsi .rbx := rfl

private theorem sl_r1_0 (base : Int64) : ((sqrNohwProg base).drop 25).take 5 = mulStep0Prog .r15 .r8 .r12 .rcx := rfl
private theorem sl_r1_1 (base : Int64) : ((sqrNohwProg base).drop 30).take 7 = mulAccRRProg .r15 .r9 .r13 := rfl
private theorem sl_r1_2 (base : Int64) : ((sqrNohwProg base).drop 37).take 7 = mulAccRRProg .r15 .r10 .rsi := rfl
private theorem sl_r1_3 (base : Int64) : ((sqrNohwProg base).drop 44).take 7 = mulAccRRProg .r15 .r11 .rbx := rfl

private theorem sl_r2_0 (base : Int64) : ((sqrNohwProg base).drop 54).take 5 = mulStep0Prog .r8 .r9 .rsi .rcx := rfl
private theorem sl_r2_1 (base : Int64) : ((sqrNohwProg base).drop 59).take 7 = mulAccRRProg .r8 .r10 .rbx := rfl
private theorem sl_r2_2 (base : Int64) : ((sqrNohwProg base).drop 66).take 7 = mulAccRRProg .r8 .r11 .r12 := rfl

private theorem sl_r3_0 (base : Int64) : ((sqrNohwProg base).drop 76).take 5 = mulStep0Prog .r9 .r10 .r12 .rcx := rfl
private theorem sl_r3_1 (base : Int64) : ((sqrNohwProg base).drop 81).take 7 = mulAccRRProg .r9 .r11 .rsi := rfl

private theorem sl_r4_0 (base : Int64) : ((sqrNohwProg base).drop 91).take 5 = mulStep0Prog .r10 .r11 .r12 .rcx := rfl

private theorem step_mulStep0 {prog : Program} [WellFormedLayout prog] {k : Nat} {ra rb t_lo t_hi : Reg64}
    (hk : (mulStep0Prog ra rb t_lo t_hi).IsInfixAt prog k)
    (h_rb_rax : rb ≠ .rax) (h_lo_rax : t_lo ≠ .rax) (h_lo_rdx : t_lo ≠ .rdx) (h_hi_lo : t_hi ≠ t_lo)
    {s : MachineData} {post : @Post MachineState}
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (v_lo v_hi : BitVec 64),
      regs'.get64 t_lo = v_lo → regs'.get64 t_hi = v_hi →
      (∀ r, r ≠ .rax → r ≠ .rdx → r ≠ t_lo → r ≠ t_hi → regs'.get64 r = s.regs.get64 r) →
      (v_lo.toNat : ℤ) + 2 ^ 64 * (v_hi.toNat : ℤ) =
        ((s.regs.get64 t_lo).toNat : ℤ) + ((s.regs.get64 ra).toNat : ℤ) * ((s.regs.get64 rb).toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 5)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have h_rax_rdx : Reg64.rax ≠ .rdx := by decide
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by simp only [mulStep0Prog, List.length_cons, List.length_nil]; decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulq_rr (List.IsInfixAt.getElem?_eq hk (by simp only [mulStep0Prog, List.length_cons, List.length_nil]; decide) rfl) ?_
  intro plo phi st1 hmul
  rw [get64_set64_self, get64_set64_ne _ h_rb_rax.symm] at hmul
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_add_rr (List.IsInfixAt.getElem?_eq hk (by simp only [mulStep0Prog, List.length_cons, List.length_nil]; decide) rfl) ?_
  intro v_lo c1 st2 hst2 hlo
  rw [get64_set64_ne _ h_rax_rdx.symm, get64_set64_self,
      get64_set64_ne _ h_lo_rdx.symm, get64_set64_ne _ h_lo_rax.symm,
      get64_set64_ne _ h_lo_rax.symm] at hlo
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_ri0 (List.IsInfixAt.getElem?_eq hk (by simp only [mulStep0Prog, List.length_cons, List.length_nil]; decide) rfl) ?_
  intro v_hi e1 st3 _ hhi
  rw [get64_set64_ne _ h_lo_rdx, get64_set64_self, hst2] at hhi
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by simp only [mulStep0Prog, List.length_cons, List.length_nil]; decide) rfl) ?_
  rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [ite_pow64 c1] at hlo
  rw [ite_pow64 e1] at hhi
  have he1 : (if e1 then (2 ^ 128 : ℤ) else 0) = 2 ^ 128 * (if e1 then (1 : ℤ) else 0) := by
    cases e1 <;> simp
  have hsum : (v_lo.toNat : ℤ) + 2 ^ 64 * (v_hi.toNat : ℤ) +
      (if false then (2 ^ 128 : ℤ) else 0) + (if e1 then (2 ^ 128 : ℤ) else 0) =
      ((s.regs.get64 ra).toNat : ℤ) * ((s.regs.get64 rb).toNat : ℤ) +
        ((0#64).toNat : ℤ) + ((s.regs.get64 t_lo).toNat : ℤ) := by
    rw [he1]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero]
    linear_combination hlo + hmul + 2 ^ 64 * hhi
  have hclean := mul1_acc2_no_overflow hsum
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, add_zero] at hclean
  refine hcont _ st3 v_lo v_hi
    (by rw [get64_set64_ne _ h_hi_lo, get64_set64_ne _ h_lo_rdx.symm, get64_set64_self])
    (by rw [get64_set64_self])
    (by intro r h0 h1 h2 h3
        rw [get64_set64_ne _ h3.symm, get64_set64_ne _ h1.symm, get64_set64_ne _ h2.symm,
            get64_set64_ne _ h1.symm, get64_set64_ne _ h0.symm, get64_set64_ne _ h0.symm])
    (by linear_combination hclean)

private theorem step_mulAccRR {prog : Program} [WellFormedLayout prog] {k : Nat} {ra rb ti : Reg64}
    (hk : (mulAccRRProg ra rb ti).IsInfixAt prog k)
    (h_rb_rax : rb ≠ .rax) (h_ti_rax : ti ≠ .rax) (h_ti_rcx : ti ≠ .rcx) (h_ti_rdx : ti ≠ .rdx)
    {s : MachineData} {post : @Post MachineState}
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (ui c' : BitVec 64),
      regs'.get64 ti = ui → regs'.get64 .rcx = c' →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ ti → regs'.get64 r = s.regs.get64 r) →
      (ui.toNat : ℤ) + 2 ^ 64 * (c'.toNat : ℤ) =
        ((s.regs.get64 ti).toNat : ℤ) + ((s.regs.get64 .rcx).toNat : ℤ) +
          ((s.regs.get64 ra).toNat : ℤ) * ((s.regs.get64 rb).toNat : ℤ) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 7)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have h_rax_rcx : Reg64.rax ≠ .rcx := by decide
  have h_rax_rdx : Reg64.rax ≠ .rdx := by decide
  have h_rcx_rdx : Reg64.rcx ≠ .rdx := by decide
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by simp only [mulAccRRProg, List.length_cons, List.length_nil]; decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulq_rr (List.IsInfixAt.getElem?_eq hk (by simp only [mulAccRRProg, List.length_cons, List.length_nil]; decide) rfl) ?_
  intro plo phi st1 hmul
  rw [get64_set64_self, get64_set64_ne _ h_rb_rax.symm] at hmul
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_add_rr (List.IsInfixAt.getElem?_eq hk (by simp only [mulAccRRProg, List.length_cons, List.length_nil]; decide) rfl) ?_
  intro a1 c1 st2 hst2 ha1
  rw [get64_set64_ne _ h_rcx_rdx.symm, get64_set64_ne _ h_rax_rcx,
      get64_set64_ne _ h_rax_rcx, get64_set64_ne _ h_rax_rdx.symm, get64_set64_self] at ha1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_ri0 (List.IsInfixAt.getElem?_eq hk (by simp only [mulAccRRProg, List.length_cons, List.length_nil]; decide) rfl) ?_
  intro d1 e1 st3 _ hd1
  rw [get64_set64_ne _ h_rax_rdx, get64_set64_self, hst2] at hd1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_add_rr (List.IsInfixAt.getElem?_eq hk (by simp only [mulAccRRProg, List.length_cons, List.length_nil]; decide) rfl) ?_
  intro ui c2 st4 hst4 hui
  rw [get64_set64_ne _ h_rax_rdx.symm, get64_set64_self,
      get64_set64_ne _ h_ti_rdx.symm, get64_set64_ne _ h_ti_rax.symm,
      get64_set64_ne _ h_ti_rdx.symm, get64_set64_ne _ h_ti_rax.symm,
      get64_set64_ne _ h_ti_rax.symm] at hui
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_ri0 (List.IsInfixAt.getElem?_eq hk (by simp only [mulAccRRProg, List.length_cons, List.length_nil]; decide) rfl) ?_
  intro d2 e2 st5 _ hd2
  rw [get64_set64_ne _ h_ti_rdx, get64_set64_self, hst4] at hd2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by simp only [mulAccRRProg, List.length_cons, List.length_nil]; decide) rfl) ?_
  rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [ite_pow64 c1] at ha1; rw [ite_pow64 c2] at hui
  rw [ite_pow64 e1] at hd1; rw [ite_pow64 e2] at hd2
  have he1 : (if e1 then (2 ^ 128 : ℤ) else 0) = 2 ^ 128 * (if e1 then (1 : ℤ) else 0) := by cases e1 <;> simp
  have he2 : (if e2 then (2 ^ 128 : ℤ) else 0) = 2 ^ 128 * (if e2 then (1 : ℤ) else 0) := by cases e2 <;> simp
  have hsum : (ui.toNat : ℤ) + 2 ^ 64 * (d2.toNat : ℤ) +
      (if e1 then (2 ^ 128 : ℤ) else 0) + (if e2 then (2 ^ 128 : ℤ) else 0) =
      ((s.regs.get64 ra).toNat : ℤ) * ((s.regs.get64 rb).toNat : ℤ) +
        ((s.regs.get64 .rcx).toNat : ℤ) + ((s.regs.get64 ti).toNat : ℤ) := by
    rw [he1, he2]; linear_combination hui + ha1 + hmul + 2 ^ 64 * hd1 + 2 ^ 64 * hd2
  have hclean := mul1_acc2_no_overflow hsum
  refine hcont _ st5 ui d2
    (by rw [get64_set64_ne _ h_ti_rcx.symm, get64_set64_ne _ h_ti_rdx.symm, get64_set64_self])
    (by rw [get64_set64_self])
    (by intro r h0 h1 h2 h3
        rw [get64_set64_ne _ h1.symm, get64_set64_ne _ h2.symm, get64_set64_ne _ h3.symm,
            get64_set64_ne _ h2.symm, get64_set64_ne _ h0.symm, get64_set64_ne _ h2.symm,
            get64_set64_ne _ h0.symm, get64_set64_ne _ h0.symm])
    (by linear_combination hclean)

theorem sqr_nohw_phase1 {prog : Program} [WellFormedLayout prog] {k : Nat} {base : Int64}
    (hk : (sqrNohwProg base).IsInfixAt prog k)
    {s : MachineData} {a : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (hreg : RegLimbs s.regs = a)
    (hmem : s.dmem =⋆
      Owned 8 (s.regs.rsp.toBitVec + (8 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (16 + base).toBitVec) ⋆
      Owned 8 (s.regs.rsp.toBitVec + (24 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (32 + base).toBitVec) ⋆
      Owned 8 (s.regs.rsp.toBitVec + (40 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (48 + base).toBitVec) ⋆
      Owned 8 (s.regs.rsp.toBitVec + (56 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (64 + base).toBitVec) ⋆
      Owned 8 (s.regs.rsp.toBitVec + (72 + base).toBitVec) ⋆ Owned 8 (s.regs.rsp.toBitVec + (80 + base).toBitVec) ⋆ R)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (m' : DataMem)
        (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : BitVec 64),
      RegLimbs regs' = a →
      regs'.rsp = s.regs.rsp → regs'.rdi = s.regs.rdi → regs'.rbp = s.regs.rbp →
      (m' =⋆ Word64At (s.regs.rsp.toBitVec + (8 + base).toBitVec) t1 ⋆ Word64At (s.regs.rsp.toBitVec + (16 + base).toBitVec) t2 ⋆
             Word64At (s.regs.rsp.toBitVec + (24 + base).toBitVec) t3 ⋆ Word64At (s.regs.rsp.toBitVec + (32 + base).toBitVec) t4 ⋆
             Word64At (s.regs.rsp.toBitVec + (40 + base).toBitVec) t5 ⋆ Word64At (s.regs.rsp.toBitVec + (48 + base).toBitVec) t6 ⋆
             Word64At (s.regs.rsp.toBitVec + (56 + base).toBitVec) t7 ⋆ Word64At (s.regs.rsp.toBitVec + (64 + base).toBitVec) t8 ⋆
             Word64At (s.regs.rsp.toBitVec + (72 + base).toBitVec) t9 ⋆ Word64At (s.regs.rsp.toBitVec + (80 + base).toBitVec) t10 ⋆ R) →
      2 ^ 64 * ((t1.toNat : ℤ) + 2 ^ 64 * (t2.toNat : ℤ) + 2 ^ 128 * (t3.toNat : ℤ) +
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
        2 ^ 256 * (a.l4.toNat : ℤ) * (2 ^ 320 * (a.l5.toNat : ℤ)) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st', dmem := m' }, prog.toExecutable.addrOf (k + 98)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have ha0 : s.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have ha1 : s.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : s.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : s.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : s.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : s.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  set sp := s.regs.rsp.toBitVec
  have hkh : (r0HeadProg base).IsInfixAt prog k := isInfixAt_split_take hk
  rw [show k = k + 0 from rfl]

  refine step_mov_rr (get_len (r0HeadProg_len base) hkh (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mulq_rr (get_len (r0HeadProg_len base) hkh (by decide) rfl) ?_
  intro t1 p01h _ hm01
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm01; rw [ha0, ha1] at hm01
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_mr_owned (get_len (r0HeadProg_len base) hkh (by decide) rfl)
    (R := Owned 8 (sp + (16 + base).toBitVec) ⋆ Owned 8 (sp + (24 + base).toBitVec) ⋆ Owned 8 (sp + (32 + base).toBitVec) ⋆
          Owned 8 (sp + (40 + base).toBitVec) ⋆ Owned 8 (sp + (48 + base).toBitVec) ⋆ Owned 8 (sp + (56 + base).toBitVec) ⋆
          Owned 8 (sp + (64 + base).toBitVec) ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by sep_ac) hmem) ?_
  intro m1 hm1; dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_len (r0HeadProg_len base) hkh (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]

  refine step_mulStep0 (isInfixAt_slice (m := 4) (len := 5) (by rw [sqrNohwProg_len]; decide) (sl_r0_1 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r1 _ t2 k02 hr1_cx hr1_12 hfr1 h02
  dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at h02; rw [ha0, ha2] at h02
  have h1_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r1.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hfr1 _ (by decide) (by decide) (by decide) (by decide)
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulStep0 (isInfixAt_slice (m := 9) (len := 5) (by rw [sqrNohwProg_len]; decide) (sl_r0_2 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r2 _ u02 k03 hr2_12 hr2_13 hfr2 h03
  rw [hr1_12, h1_rl .r14 (by simp), h1_rl .r9 (by simp)] at h03; rw [show s.regs.get64 .r14 = a.l0 from ha0, show s.regs.get64 .r9 = a.l3 from ha3] at h03
  have h2_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r2.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr2 _ (by decide) (by decide) (by decide) (by decide)]; exact h1_rl _ (by simp))
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulStep0 (isInfixAt_slice (m := 14) (len := 5) (by rw [sqrNohwProg_len]; decide) (sl_r0_3 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r3 _ u03 k04 hr3_13 hr3_si hfr3 h04
  rw [hr2_13, h2_rl .r14 (by simp), h2_rl .r10 (by simp)] at h04; rw [show s.regs.get64 .r14 = a.l0 from ha0, show s.regs.get64 .r10 = a.l4 from ha4] at h04
  have h3_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r3.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr3 _ (by decide) (by decide) (by decide) (by decide)]; exact h2_rl _ (by simp))
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulStep0 (isInfixAt_slice (m := 19) (len := 5) (by rw [sqrNohwProg_len]; decide) (sl_r0_4 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r4 _ u04 u05 hr4_si hr4_bx hfr4 h05
  rw [hr3_si, h3_rl .r14 (by simp), h3_rl .r11 (by simp)] at h05; rw [show s.regs.get64 .r14 = a.l0 from ha0, show s.regs.get64 .r11 = a.l5 from ha5] at h05
  have h4_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r4.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr4 _ (by decide) (by decide) (by decide) (by decide)]; exact h3_rl _ (by simp))
  have hr4_cx : r4.get64 .rcx = t2 := by
    rw [hfr4 .rcx (by decide) (by decide) (by decide) (by decide),
        hfr3 .rcx (by decide) (by decide) (by decide) (by decide),
        hfr2 .rcx (by decide) (by decide) (by decide) (by decide), hr1_cx]
  have hr4_12 : r4.get64 .r12 = u02 := by
    rw [hfr4 .r12 (by decide) (by decide) (by decide) (by decide),
        hfr3 .r12 (by decide) (by decide) (by decide) (by decide), hr2_12]
  have hr4_13 : r4.get64 .r13 = u03 := by
    rw [hfr4 .r13 (by decide) (by decide) (by decide) (by decide), hr3_13]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mov_mr_owned (get_len (sqrNohwProg_len base) hk (i := 24) (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ Owned 8 (sp + (24 + base).toBitVec) ⋆ Owned 8 (sp + (32 + base).toBitVec) ⋆
          Owned 8 (sp + (40 + base).toBitVec) ⋆ Owned 8 (sp + (48 + base).toBitVec) ⋆ Owned 8 (sp + (56 + base).toBitVec) ⋆
          Owned 8 (sp + (64 + base).toBitVec) ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R)
    (by rw [h4_rl .rsp (by simp)]; exact sep_mp (by dsimp only [Reg64s.get64]; sep_ac) hm1) ?_
  intro m2 hm2; rw [h4_rl .rsp (by simp), hr4_cx] at hm2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mulStep0 (isInfixAt_slice (m := 25) (len := 5) (by rw [sqrNohwProg_len]; decide) (sl_r1_0 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r5 _ t3 k13 hr5_12 hr5_cx hfr5 h12
  rw [hr4_12, h4_rl .r15 (by simp), h4_rl .r8 (by simp)] at h12; rw [show s.regs.get64 .r15 = a.l1 from ha1, show s.regs.get64 .r8 = a.l2 from ha2] at h12
  have h5_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r5.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr5 _ (by decide) (by decide) (by decide) (by decide)]; exact h4_rl _ (by simp))
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulAccRR (isInfixAt_slice (m := 30) (len := 7) (by rw [sqrNohwProg_len]; decide) (sl_r1_1 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r6 _ t4 k14 hr6_13 hr6_cx hfr6 h13
  rw [hfr5 .r13 (by decide) (by decide) (by decide) (by decide), hr4_13, hr5_cx, h5_rl .r15 (by simp), h5_rl .r9 (by simp)] at h13
  rw [show s.regs.get64 .r15 = a.l1 from ha1, show s.regs.get64 .r9 = a.l3 from ha3] at h13
  have h6_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r6.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr6 _ (by decide) (by decide) (by decide) (by decide)]; exact h5_rl _ (by simp))
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulAccRR (isInfixAt_slice (m := 37) (len := 7) (by rw [sqrNohwProg_len]; decide) (sl_r1_2 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r7 _ v14 k15 hr7_si hr7_cx hfr7 h14
  rw [hfr6 .rsi (by decide) (by decide) (by decide) (by decide), hfr5 .rsi (by decide) (by decide) (by decide) (by decide), hr4_si, hr6_cx,
      h6_rl .r15 (by simp), h6_rl .r10 (by simp)] at h14
  rw [show s.regs.get64 .r15 = a.l1 from ha1, show s.regs.get64 .r10 = a.l4 from ha4] at h14
  have h7_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r7.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr7 _ (by decide) (by decide) (by decide) (by decide)]; exact h6_rl _ (by simp))
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulAccRR (isInfixAt_slice (m := 44) (len := 7) (by rw [sqrNohwProg_len]; decide) (sl_r1_3 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r8 _ v15 v16 hr8_bx hr8_cx hfr8 h15
  rw [hfr7 .rbx (by decide) (by decide) (by decide) (by decide), hfr6 .rbx (by decide) (by decide) (by decide) (by decide),
      hfr5 .rbx (by decide) (by decide) (by decide) (by decide), hr4_bx, hr7_cx,
      h7_rl .r15 (by simp), h7_rl .r11 (by simp)] at h15
  rw [show s.regs.get64 .r15 = a.l1 from ha1, show s.regs.get64 .r11 = a.l5 from ha5] at h15
  have h8_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r8.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr8 _ (by decide) (by decide) (by decide) (by decide)]; exact h7_rl _ (by simp))
  have hr8_12 : r8.get64 .r12 = t3 := by
    rw [hfr8 .r12 (by decide) (by decide) (by decide) (by decide), hfr7 .r12 (by decide) (by decide) (by decide) (by decide),
        hfr6 .r12 (by decide) (by decide) (by decide) (by decide), hr5_12]
  have hr8_13 : r8.get64 .r13 = t4 := by
    rw [hfr8 .r13 (by decide) (by decide) (by decide) (by decide), hfr7 .r13 (by decide) (by decide) (by decide) (by decide), hr6_13]
  have hr8_si : r8.get64 .rsi = v14 := by
    rw [hfr8 .rsi (by decide) (by decide) (by decide) (by decide), hr7_si]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mov_mr_owned (get_len (sqrNohwProg_len base) hk (i := 51) (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Owned 8 (sp + (32 + base).toBitVec) ⋆
          Owned 8 (sp + (40 + base).toBitVec) ⋆ Owned 8 (sp + (48 + base).toBitVec) ⋆ Owned 8 (sp + (56 + base).toBitVec) ⋆
          Owned 8 (sp + (64 + base).toBitVec) ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R)
    (by rw [h8_rl .rsp (by simp)]; exact sep_mp (by dsimp only [Reg64s.get64]; sep_ac) hm2) ?_
  intro m3 hm3; rw [h8_rl .rsp (by simp), hr8_12] at hm3
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr_owned (get_len (sqrNohwProg_len base) hk (i := 52) (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Owned 8 (sp + (40 + base).toBitVec) ⋆ Owned 8 (sp + (48 + base).toBitVec) ⋆ Owned 8 (sp + (56 + base).toBitVec) ⋆
          Owned 8 (sp + (64 + base).toBitVec) ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R)
    (by rw [h8_rl .rsp (by simp)]; exact sep_mp (by dsimp only [Reg64s.get64]; sep_ac) hm3) ?_
  intro m4 hm4; rw [h8_rl .rsp (by simp), hr8_13] at hm4
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_len (sqrNohwProg_len base) hk (i := 53) (by decide) rfl) ?_
  rw [hr8_cx, Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mulStep0 (isInfixAt_slice (m := 54) (len := 5) (by rw [sqrNohwProg_len]; decide) (sl_r2_0 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r9 _ t5 k24 hr9_si hr9_cx hfr9 h23
  rw [get64_set64_ne _ (by decide), hr8_si, get64_set64_ne _ (by decide), h8_rl .r8 (by simp),
      get64_set64_ne _ (by decide), h8_rl .r9 (by simp)] at h23
  rw [show s.regs.get64 .r8 = a.l2 from ha2, show s.regs.get64 .r9 = a.l3 from ha3] at h23
  have h9_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r9.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr9 _ (by decide) (by decide) (by decide) (by decide), get64_set64_ne _ (by decide)]; exact h8_rl _ (by simp))
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulAccRR (isInfixAt_slice (m := 59) (len := 7) (by rw [sqrNohwProg_len]; decide) (sl_r2_1 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r10 _ t6 k25 hr10_bx hr10_cx hfr10 h24
  rw [hfr9 .rbx (by decide) (by decide) (by decide) (by decide), get64_set64_ne _ (by decide), hr8_bx, hr9_cx,
      h9_rl .r8 (by simp), h9_rl .r10 (by simp)] at h24
  rw [show s.regs.get64 .r8 = a.l2 from ha2, show s.regs.get64 .r10 = a.l4 from ha4] at h24
  have h10_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r10.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr10 _ (by decide) (by decide) (by decide) (by decide)]; exact h9_rl _ (by simp))
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulAccRR (isInfixAt_slice (m := 66) (len := 7) (by rw [sqrNohwProg_len]; decide) (sl_r2_2 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r11 _ q26 q27 hr11_12 hr11_cx hfr11 h25
  rw [hfr10 .r12 (by decide) (by decide) (by decide) (by decide), hfr9 .r12 (by decide) (by decide) (by decide) (by decide),
      get64_set64_self, hr10_cx, h10_rl .r8 (by simp), h10_rl .r11 (by simp)] at h25
  rw [show s.regs.get64 .r8 = a.l2 from ha2, show s.regs.get64 .r11 = a.l5 from ha5] at h25
  have h11_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r11.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr11 _ (by decide) (by decide) (by decide) (by decide)]; exact h10_rl _ (by simp))
  have hr11_si : r11.get64 .rsi = t5 := by
    rw [hfr11 .rsi (by decide) (by decide) (by decide) (by decide), hfr10 .rsi (by decide) (by decide) (by decide) (by decide), hr9_si]
  have hr11_bx : r11.get64 .rbx = t6 := by
    rw [hfr11 .rbx (by decide) (by decide) (by decide) (by decide), hr10_bx]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mov_mr_owned (get_len (sqrNohwProg_len base) hk (i := 73) (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Owned 8 (sp + (48 + base).toBitVec) ⋆ Owned 8 (sp + (56 + base).toBitVec) ⋆
          Owned 8 (sp + (64 + base).toBitVec) ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R)
    (by rw [h11_rl .rsp (by simp)]; exact sep_mp (by dsimp only [Reg64s.get64]; sep_ac) hm4) ?_
  intro m5 hm5; rw [h11_rl .rsp (by simp), hr11_si] at hm5
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr_owned (get_len (sqrNohwProg_len base) hk (i := 74) (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Owned 8 (sp + (56 + base).toBitVec) ⋆
          Owned 8 (sp + (64 + base).toBitVec) ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R)
    (by rw [h11_rl .rsp (by simp)]; exact sep_mp (by dsimp only [Reg64s.get64]; sep_ac) hm5) ?_
  intro m6 hm6; rw [h11_rl .rsp (by simp), hr11_bx] at hm6
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_len (sqrNohwProg_len base) hk (i := 75) (by decide) rfl) ?_
  rw [hr11_cx, Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mulStep0 (isInfixAt_slice (m := 76) (len := 5) (by rw [sqrNohwProg_len]; decide) (sl_r3_0 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r12 _ t7 k35 hr12_12 hr12_cx hfr12 h34
  rw [get64_set64_ne _ (by decide), hr11_12, get64_set64_ne _ (by decide), h11_rl .r9 (by simp),
      get64_set64_ne _ (by decide), h11_rl .r10 (by simp)] at h34
  rw [show s.regs.get64 .r9 = a.l3 from ha3, show s.regs.get64 .r10 = a.l4 from ha4] at h34
  have h12_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r12.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr12 _ (by decide) (by decide) (by decide) (by decide), get64_set64_ne _ (by decide)]; exact h11_rl _ (by simp))
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulAccRR (isInfixAt_slice (m := 81) (len := 7) (by rw [sqrNohwProg_len]; decide) (sl_r3_1 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r13 _ t8 z38 hr13_si hr13_cx hfr13 h35
  rw [hfr12 .rsi (by decide) (by decide) (by decide) (by decide), get64_set64_self, hr12_cx,
      h12_rl .r9 (by simp), h12_rl .r11 (by simp)] at h35
  rw [show s.regs.get64 .r9 = a.l3 from ha3, show s.regs.get64 .r11 = a.l5 from ha5] at h35
  have h13_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r13.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr13 _ (by decide) (by decide) (by decide) (by decide)]; exact h12_rl _ (by simp))
  have hr13_12 : r13.get64 .r12 = t7 := by
    rw [hfr13 .r12 (by decide) (by decide) (by decide) (by decide), hr12_12]
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mov_mr_owned (get_len (sqrNohwProg_len base) hk (i := 88) (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
          Owned 8 (sp + (64 + base).toBitVec) ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R)
    (by rw [h13_rl .rsp (by simp)]; exact sep_mp (by dsimp only [Reg64s.get64]; sep_ac) hm6) ?_
  intro m7 hm7; rw [h13_rl .rsp (by simp), hr13_12] at hm7
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr_owned (get_len (sqrNohwProg_len base) hk (i := 89) (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
          Word64At (sp + (56 + base).toBitVec) t7 ⋆ Owned 8 (sp + (72 + base).toBitVec) ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R)
    (by rw [h13_rl .rsp (by simp)]; exact sep_mp (by dsimp only [Reg64s.get64]; sep_ac) hm7) ?_
  intro m8 hm8; rw [h13_rl .rsp (by simp), hr13_si] at hm8
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_len (sqrNohwProg_len base) hk (i := 90) (by decide) rfl) ?_
  rw [hr13_cx, Nat.add_assoc]; dsimp only [Nat.reduceAdd]

  refine step_mulStep0 (isInfixAt_slice (m := 91) (len := 5) (by rw [sqrNohwProg_len]; decide) (sl_r4_0 base) hk) (by decide) (by decide) (by decide) (by decide) ?_
  intro r14 stf t9 t10 hr14_12 hr14_cx hfr14 h45
  rw [get64_set64_self, get64_set64_ne _ (by decide), h13_rl .r10 (by simp),
      get64_set64_ne _ (by decide), h13_rl .r11 (by simp)] at h45
  rw [show s.regs.get64 .r10 = a.l4 from ha4, show s.regs.get64 .r11 = a.l5 from ha5] at h45
  have h14_rl : ∀ r, r = .r14 ∨ r = .r15 ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11 ∨ r = .rsp ∨ r = .rdi ∨ r = .rbp → r14.get64 r = s.regs.get64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hfr14 _ (by decide) (by decide) (by decide) (by decide), get64_set64_ne _ (by decide)]; exact h13_rl _ (by simp))
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr_owned (get_len (sqrNohwProg_len base) hk (i := 96) (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
          Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Owned 8 (sp + (80 + base).toBitVec) ⋆ R)
    (by rw [h14_rl .rsp (by simp)]; exact sep_mp (by dsimp only [Reg64s.get64]; sep_ac) hm8) ?_
  intro m9 hm9; rw [h14_rl .rsp (by simp), hr14_12] at hm9
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr_owned (get_len (sqrNohwProg_len base) hk (i := 97) (by decide) rfl)
    (R := Word64At (sp + (8 + base).toBitVec) t1 ⋆ Word64At (sp + (16 + base).toBitVec) t2 ⋆ Word64At (sp + (24 + base).toBitVec) t3 ⋆
          Word64At (sp + (32 + base).toBitVec) t4 ⋆ Word64At (sp + (40 + base).toBitVec) t5 ⋆ Word64At (sp + (48 + base).toBitVec) t6 ⋆
          Word64At (sp + (56 + base).toBitVec) t7 ⋆ Word64At (sp + (64 + base).toBitVec) t8 ⋆ Word64At (sp + (72 + base).toBitVec) t9 ⋆ R)
    (by rw [h14_rl .rsp (by simp)]; exact sep_mp (by dsimp only [Reg64s.get64]; sep_ac) hm9) ?_
  intro m10 hm10; rw [h14_rl .rsp (by simp), hr14_cx] at hm10
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hcont r14 stf m10 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 ?_
    (UInt64.eq_of_toBitVec_eq (h14_rl .rsp (by simp)))
    (UInt64.eq_of_toBitVec_eq (h14_rl .rdi (by simp)))
    (UInt64.eq_of_toBitVec_eq (h14_rl .rbp (by simp)))
    (sep_mp (by dsimp only [Reg64s.get64]; sep_ac) hm10) ?_
  · rw [← hreg]; dsimp only [RegLimbs]
    change Limbs6.mk (r14.get64 .r14) (r14.get64 .r15) (r14.get64 .r8) (r14.get64 .r9) (r14.get64 .r10) (r14.get64 .r11) = _
    rw [h14_rl .r14 (by simp), h14_rl .r15 (by simp), h14_rl .r8 (by simp),
        h14_rl .r9 (by simp), h14_rl .r10 (by simp), h14_rl .r11 (by simp)]; rfl
  · linear_combination
      2 ^ 64 * (hm01 + 2 ^ 64 * h02 + 2 ^ 128 * h03 + 2 ^ 192 * h04 + 2 ^ 256 * h05) +
      2 ^ 192 * (h12 + 2 ^ 64 * h13 + 2 ^ 128 * h14 + 2 ^ 192 * h15) +
      2 ^ 320 * (h23 + 2 ^ 64 * h24 + 2 ^ 128 * h25) +
      2 ^ 448 * (h34 + 2 ^ 64 * h35) +
      2 ^ 576 * h45

end P384.SqrMontNohw
