import P384.MontSep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

namespace P384.MontCommon

def Saved6At (sp v_rbp v_rbx v_r12 v_r13 v_r14 v_r15 : BitVec 64) : DataMem → Prop :=
  Word64At (sp - 48#64) v_r15 ⋆
  Word64At (sp - 40#64) v_r14 ⋆
  Word64At (sp - 32#64) v_r13 ⋆
  Word64At (sp - 24#64) v_r12 ⋆
  Word64At (sp - 16#64) v_rbx ⋆
  Word64At (sp - 8#64) v_rbp

private theorem saved6_p15 {m : DataMem} {sp a b c d e f : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Saved6At sp a b c d e f ⋆ R) :
    m =⋆ Word64At (sp - 48#64) f ⋆ (Word64At (sp - 40#64) e ⋆ Word64At (sp - 32#64) d ⋆
      Word64At (sp - 24#64) c ⋆ Word64At (sp - 16#64) b ⋆ Word64At (sp - 8#64) a ⋆ R) :=
  sep_mp (by dsimp only [Saved6At]; ac_rfl) h

private theorem saved6_p14 {m : DataMem} {sp a b c d e f : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Saved6At sp a b c d e f ⋆ R) :
    m =⋆ Word64At (sp - 40#64) e ⋆ (Word64At (sp - 48#64) f ⋆ Word64At (sp - 32#64) d ⋆
      Word64At (sp - 24#64) c ⋆ Word64At (sp - 16#64) b ⋆ Word64At (sp - 8#64) a ⋆ R) :=
  sep_mp (by dsimp only [Saved6At]; ac_rfl) h

private theorem saved6_p13 {m : DataMem} {sp a b c d e f : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Saved6At sp a b c d e f ⋆ R) :
    m =⋆ Word64At (sp - 32#64) d ⋆ (Word64At (sp - 48#64) f ⋆ Word64At (sp - 40#64) e ⋆
      Word64At (sp - 24#64) c ⋆ Word64At (sp - 16#64) b ⋆ Word64At (sp - 8#64) a ⋆ R) :=
  sep_mp (by dsimp only [Saved6At]; ac_rfl) h

private theorem saved6_p12 {m : DataMem} {sp a b c d e f : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Saved6At sp a b c d e f ⋆ R) :
    m =⋆ Word64At (sp - 24#64) c ⋆ (Word64At (sp - 48#64) f ⋆ Word64At (sp - 40#64) e ⋆
      Word64At (sp - 32#64) d ⋆ Word64At (sp - 16#64) b ⋆ Word64At (sp - 8#64) a ⋆ R) :=
  sep_mp (by dsimp only [Saved6At]; ac_rfl) h

private theorem saved6_pbx {m : DataMem} {sp a b c d e f : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Saved6At sp a b c d e f ⋆ R) :
    m =⋆ Word64At (sp - 16#64) b ⋆ (Word64At (sp - 48#64) f ⋆ Word64At (sp - 40#64) e ⋆
      Word64At (sp - 32#64) d ⋆ Word64At (sp - 24#64) c ⋆ Word64At (sp - 8#64) a ⋆ R) :=
  sep_mp (by dsimp only [Saved6At]; ac_rfl) h

private theorem saved6_pbp {m : DataMem} {sp a b c d e f : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Saved6At sp a b c d e f ⋆ R) :
    m =⋆ Word64At (sp - 8#64) a ⋆ (Word64At (sp - 48#64) f ⋆ Word64At (sp - 40#64) e ⋆
      Word64At (sp - 32#64) d ⋆ Word64At (sp - 24#64) c ⋆ Word64At (sp - 16#64) b ⋆ R) :=
  sep_mp (by dsimp only [Saved6At]; ac_rfl) h

private theorem step_push_owned {prog : Program} [WellFormedLayout prog] {k : Nat} {r : Reg64}
    {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low r .W64)))))))
    {s : MachineData} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Owned 8 (s.regs.get64 .rsp - 8#64) ⋆ R)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Word64At (s.regs.get64 .rsp - 8#64) (s.regs.get64 r) ⋆ R) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64), dmem := m' },
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  rcases Owned.elim hmem with ⟨bs, hl, hbs⟩
  exact step_push_r hd hbs hl (hk _ (storeInt_bytes hbs hl))

def push6CalleeSavedProg : Program := [
  .instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbp .W64))))),
  .instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbx .W64))))),
  .instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r12 .W64))))),
  .instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r13 .W64))))),
  .instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r14 .W64))))),
  .instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r15 .W64)))))
]

def restore6AndRetProg (epilogueLabel : Label) : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 (-48)⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 (-40)⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 (-32)⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 (-24)⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 (-16)⟩)))),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.mem ⟨some (.reg .rsi), none, .int64 (-8)⟩)))),
  .instr (.regular .W64 .W64 (.lea (.low .rsp .W64) ⟨some (.reg .rsi), none, .int64 0⟩)),
  .label epilogueLabel,
  .instr (.regular .W64 .W64 .ret)
]

theorem step_push6_callee_saved {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : push6CalleeSavedProg.IsInfixAt prog k)
    {s : MachineData} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Owned 48 (s.regs.rsp.toBitVec - 48#64) ⋆ R)
    (hcont : ∀ (m' : DataMem),
      (m' =⋆ Saved6At s.regs.rsp.toBitVec
        s.regs.rbp.toBitVec s.regs.rbx.toBitVec s.regs.r12.toBitVec
        s.regs.r13.toBitVec s.regs.r14.toBitVec s.regs.r15.toBitVec ⋆ R) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := s.regs.set64 .rsp (s.regs.rsp.toBitVec - 48#64), dmem := m' },
         prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have h16 : s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 := by
    rw [BitVec.sub_sub]; rfl
  have h24 : s.regs.rsp.toBitVec - 16#64 - 8#64 = s.regs.rsp.toBitVec - 24#64 := by
    rw [BitVec.sub_sub]; rfl
  have h32 : s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 := by
    rw [BitVec.sub_sub]; rfl
  have h40 : s.regs.rsp.toBitVec - 32#64 - 8#64 = s.regs.rsp.toBitVec - 40#64 := by
    rw [BitVec.sub_sub]; rfl
  have h48 : s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 := by
    rw [BitVec.sub_sub]; rfl
  rw [owned48_sub_eq] at hmem
  rw [show k = k + 0 from rfl]
  refine step_push_owned (get_step hk (by decide) rfl)
    (R := Owned 8 (s.regs.rsp.toBitVec - 48#64) ⋆ Owned 8 (s.regs.rsp.toBitVec - 40#64) ⋆
          Owned 8 (s.regs.rsp.toBitVec - 32#64) ⋆ Owned 8 (s.regs.rsp.toBitVec - 24#64) ⋆
          Owned 8 (s.regs.rsp.toBitVec - 16#64) ⋆ R)
    (by change s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆
          (Owned 8 (s.regs.rsp.toBitVec - 48#64) ⋆ Owned 8 (s.regs.rsp.toBitVec - 40#64) ⋆
           Owned 8 (s.regs.rsp.toBitVec - 32#64) ⋆ Owned 8 (s.regs.rsp.toBitVec - 24#64) ⋆
           Owned 8 (s.regs.rsp.toBitVec - 16#64) ⋆ R)
        exact sep_mp (by ac_rfl) hmem) ?_
  intro m0 hm0; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] at hm0 ⊢
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_push_owned (get_step hk (by decide) rfl)
    (R := Owned 8 (s.regs.rsp.toBitVec - 48#64) ⋆ Owned 8 (s.regs.rsp.toBitVec - 40#64) ⋆
          Owned 8 (s.regs.rsp.toBitVec - 32#64) ⋆ Owned 8 (s.regs.rsp.toBitVec - 24#64) ⋆
          Word64At (s.regs.rsp.toBitVec - 8#64) s.regs.rbp.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [h16]; exact sep_mp (by ac_rfl) hm0) ?_
  intro m1 hm1; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] at hm1 ⊢; rw [h16] at hm1 ⊢
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_push_owned (get_step hk (by decide) rfl)
    (R := Owned 8 (s.regs.rsp.toBitVec - 48#64) ⋆ Owned 8 (s.regs.rsp.toBitVec - 40#64) ⋆
          Owned 8 (s.regs.rsp.toBitVec - 32#64) ⋆
          Word64At (s.regs.rsp.toBitVec - 16#64) s.regs.rbx.toBitVec ⋆
          Word64At (s.regs.rsp.toBitVec - 8#64) s.regs.rbp.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [h24]; exact sep_mp (by ac_rfl) hm1) ?_
  intro m2 hm2; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] at hm2 ⊢; rw [h24] at hm2 ⊢
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_push_owned (get_step hk (by decide) rfl)
    (R := Owned 8 (s.regs.rsp.toBitVec - 48#64) ⋆ Owned 8 (s.regs.rsp.toBitVec - 40#64) ⋆
          Word64At (s.regs.rsp.toBitVec - 24#64) s.regs.r12.toBitVec ⋆
          Word64At (s.regs.rsp.toBitVec - 16#64) s.regs.rbx.toBitVec ⋆
          Word64At (s.regs.rsp.toBitVec - 8#64) s.regs.rbp.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [h32]; exact sep_mp (by ac_rfl) hm2) ?_
  intro m3 hm3; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] at hm3 ⊢; rw [h32] at hm3 ⊢
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_push_owned (get_step hk (by decide) rfl)
    (R := Owned 8 (s.regs.rsp.toBitVec - 48#64) ⋆
          Word64At (s.regs.rsp.toBitVec - 32#64) s.regs.r13.toBitVec ⋆
          Word64At (s.regs.rsp.toBitVec - 24#64) s.regs.r12.toBitVec ⋆
          Word64At (s.regs.rsp.toBitVec - 16#64) s.regs.rbx.toBitVec ⋆
          Word64At (s.regs.rsp.toBitVec - 8#64) s.regs.rbp.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [h40]; exact sep_mp (by ac_rfl) hm3) ?_
  intro m4 hm4; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] at hm4 ⊢; rw [h40] at hm4 ⊢
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_push_owned (get_step hk (by decide) rfl)
    (R := Word64At (s.regs.rsp.toBitVec - 40#64) s.regs.r14.toBitVec ⋆
          Word64At (s.regs.rsp.toBitVec - 32#64) s.regs.r13.toBitVec ⋆
          Word64At (s.regs.rsp.toBitVec - 24#64) s.regs.r12.toBitVec ⋆
          Word64At (s.regs.rsp.toBitVec - 16#64) s.regs.rbx.toBitVec ⋆
          Word64At (s.regs.rsp.toBitVec - 8#64) s.regs.rbp.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [h48]; exact sep_mp (by ac_rfl) hm4) ?_
  intro m5 hm5; dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] at hm5 ⊢; rw [h48] at hm5 ⊢
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  exact hcont m5 (sep_mp (by dsimp only [Saved6At]; ac_rfl) hm5)

theorem saved6_to_owned48 {m : DataMem} {sp a b c d e f : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Saved6At sp a b c d e f ⋆ R) : m =⋆ Owned 48 (sp - 48#64) ⋆ R := by
  have h1 : sp - 48#64 + 8#64 = sp - 40#64 := by bv_omega
  have h2 : sp - 48#64 + 16#64 = sp - 32#64 := by bv_omega
  have h3 : sp - 48#64 + 24#64 = sp - 24#64 := by bv_omega
  have h4 : sp - 48#64 + 32#64 = sp - 16#64 := by bv_omega
  have h5 : sp - 48#64 + 40#64 = sp - 8#64 := by bv_omega
  exact words6_to_owned48 (a := sp - 48#64) (v0 := f) (v1 := e) (v2 := d) (v3 := c) (v4 := b) (v5 := a) (R := R)
    (by rw [h1, h2, h3, h4, h5]; exact h)

theorem step_restore6_and_ret {prog : Program} [WellFormedLayout prog] {k : Nat} {lbl : Label}
    (hk : (restore6AndRetProg lbl).IsInfixAt prog k)
    {s t0 : MachineData} {ra : Int64} {R : DataMem → Prop}
    (hrsi : s.regs.rsi.toBitVec = t0.regs.rsp.toBitVec)
    (hdf : s.df = false)
    (hmem : s.dmem =⋆ RetCell ra t0.regs.rsp.toBitVec ⋆
      Saved6At t0.regs.rsp.toBitVec
        t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
        t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆ R) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        st.data.regs.rsp.toBitVec = t0.regs.rsp.toBitVec + 8#64 ∧
        st.data.df = false ∧
        SysV.SavedRegs t0 st.data ∧
        st.data.dmem =⋆ Owned 8 t0.regs.rsp.toBitVec ⋆
          Owned 48 (t0.regs.rsp.toBitVec - 48#64) ⋆ R)
      ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hm48 : t0.regs.rsp.toBitVec + (-48 : Int64).toBitVec = t0.regs.rsp.toBitVec - 48#64 := by
    rw [show (-48 : Int64).toBitVec = -48#64 from rfl, BitVec.sub_eq_add_neg]
  have hm40 : t0.regs.rsp.toBitVec + (-40 : Int64).toBitVec = t0.regs.rsp.toBitVec - 40#64 := by
    rw [show (-40 : Int64).toBitVec = -40#64 from rfl, BitVec.sub_eq_add_neg]
  have hm32 : t0.regs.rsp.toBitVec + (-32 : Int64).toBitVec = t0.regs.rsp.toBitVec - 32#64 := by
    rw [show (-32 : Int64).toBitVec = -32#64 from rfl, BitVec.sub_eq_add_neg]
  have hm24 : t0.regs.rsp.toBitVec + (-24 : Int64).toBitVec = t0.regs.rsp.toBitVec - 24#64 := by
    rw [show (-24 : Int64).toBitVec = -24#64 from rfl, BitVec.sub_eq_add_neg]
  have hm16 : t0.regs.rsp.toBitVec + (-16 : Int64).toBitVec = t0.regs.rsp.toBitVec - 16#64 := by
    rw [show (-16 : Int64).toBitVec = -16#64 from rfl, BitVec.sub_eq_add_neg]
  have hm8  : t0.regs.rsp.toBitVec + (-8  : Int64).toBitVec = t0.regs.rsp.toBitVec - 8#64  := by
    rw [show (-8  : Int64).toBitVec = -8#64  from rfl, BitVec.sub_eq_add_neg]
  have hmem_s : s.dmem =⋆ Saved6At t0.regs.rsp.toBitVec
        t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
        t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆
        (RetCell ra t0.regs.rsp.toBitVec ⋆ R) := sep_mp (by ac_rfl) hmem
  rw [show k = k + 0 from rfl]
  refine step_mov_rm (get_step hk (by simp [restore6AndRetProg]) rfl) (val := t0.regs.r15.toBitVec)
    (by dsimp only [Reg64s.get64]; rw [hrsi, hm48]; exact saved6_p15 hmem_s) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by simp [restore6AndRetProg]) rfl) (val := t0.regs.r14.toBitVec)
    (by dsimp only [Reg64s.get64]; rw [hrsi, hm40]; exact saved6_p14 hmem_s) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by simp [restore6AndRetProg]) rfl) (val := t0.regs.r13.toBitVec)
    (by dsimp only [Reg64s.get64]; rw [hrsi, hm32]; exact saved6_p13 hmem_s) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by simp [restore6AndRetProg]) rfl) (val := t0.regs.r12.toBitVec)
    (by dsimp only [Reg64s.get64]; rw [hrsi, hm24]; exact saved6_p12 hmem_s) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by simp [restore6AndRetProg]) rfl) (val := t0.regs.rbx.toBitVec)
    (by dsimp only [Reg64s.get64]; rw [hrsi, hm16]; exact saved6_pbx hmem_s) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by simp [restore6AndRetProg]) rfl) (val := t0.regs.rbp.toBitVec)
    (by dsimp only [Reg64s.get64]; rw [hrsi, hm8]; exact saved6_pbp hmem_s) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_lea_disp (get_step hk (by simp [restore6AndRetProg]) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_label (get_step hk (by simp [restore6AndRetProg]) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_ret (get_step hk (by simp [restore6AndRetProg]) rfl) (ra := ra)
    (R := Saved6At t0.regs.rsp.toBitVec
            t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
            t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hrsi, norm_off0]; exact sep_mp (by ac_rfl) hmem) ?_
  refine ⟨rfl, ?_, hdf, ?_, ?_⟩
  · simp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hrsi, norm_off0]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Reg64s.set64, UInt64.ofBitVec_toBitVec]
  · have hret := retcell_to_owned (ra := ra) (a := t0.regs.rsp.toBitVec)
      (R := Saved6At t0.regs.rsp.toBitVec
              t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
              t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆ R)
      (sep_mp (by ac_rfl) hmem)
    have h48 := saved6_to_owned48 (sp := t0.regs.rsp.toBitVec)
      (a := t0.regs.rbp.toBitVec) (b := t0.regs.rbx.toBitVec) (c := t0.regs.r12.toBitVec)
      (d := t0.regs.r13.toBitVec) (e := t0.regs.r14.toBitVec) (f := t0.regs.r15.toBitVec)
      (R := Owned 8 t0.regs.rsp.toBitVec ⋆ R) (sep_mp (by ac_rfl) hret)
    exact sep_mp (by ac_rfl) h48

end P384.MontCommon
