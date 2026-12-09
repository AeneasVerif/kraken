import P384.PointCommon

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.AvxRules
open P384.PointCommon

namespace P384.PointDouble

def ValidMulReg (v : FieldVariant) : Prop :=
  v.mulArgReg ≠ .rsp ∧ v.mulArgReg ≠ .rsi ∧ v.mulArgReg ≠ .rbp ∧ v.mulArgReg ≠ .rdi

theorem abstract_zmms {prog : Program} [WellFormedLayout prog] {pc : Int64} {r : Reg64s} {z : RegZmms} {st : StatusFlags}
    {df : Bool} {dm : DataMem} {post : @Post MachineState}
    (hk : ∀ z' : RegZmms, z' = z →
      Eventually (step1 prog.toExecutable) post ⟨⟨r, z', st, df, dm⟩, pc⟩) :
    Eventually (step1 prog.toExecutable) post ⟨⟨r, z, st, df, dm⟩, pc⟩ :=
  hk z rfl

theorem validMulReg_nohw : ValidMulReg variantNohw := ⟨by decide, by decide, by decide, by decide⟩
theorem validMulReg_adx  : ValidMulReg variantAdx  := ⟨by decide, by decide, by decide, by decide⟩

theorem step_mul_mont_stack_in {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {lpoly llone : Int64}
    {oa ob : Int64} {oabv obbv : BitVec 64}
    (ops : AffineFieldOps (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    (hoa : oa.toBitVec = oabv) (hob : ob.toBitVec = obbv)
    (h0 : prog[k + 0]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 ob⟩))))))
    (h1 : prog[k + 1]? = some (.instr (.regular .W64 .W64 (.lea (.low .rbp .W64) ⟨some (.reg .rsp), none, .int64 ob⟩))))
    (h2 : prog[k + 2]? = some (.instr (.regular .W64 .W64 (.lea (.low .rsi .W64) ⟨some (.reg .rsp), none, .int64 oa⟩))))
    (h3 : prog[k + 3]? = some (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) ⟨some (.reg .rsp), none, .int64 oa⟩))))
    (h4 : prog[k + 4]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))))
    {s : MachineData} {a b : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (ha : a.Canonical) (hb : b.Canonical)
    (hmem : s.dmem =⋆
      Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ Owned 48 s.regs.rsp.toBitVec ⋆
      LpolyAt lpoly.toBitVec ⋆
      Limbs6At (s.regs.rsp.toBitVec + oabv) a ⋆
      Limbs6At (s.regs.rsp.toBitVec + obbv) b ⋆ R)
    (hk : ∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont * b.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp →
      st.regs.rdi.toBitVec = s.regs.rsp.toBitVec + oabv →
      st.regs.rbp.toBitVec = s.regs.rsp.toBitVec + obbv →
      st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆
        Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ Owned 48 s.regs.rsp.toBitVec ⋆
        LpolyAt lpoly.toBitVec ⋆
        Limbs6At (s.regs.rsp.toBitVec + oabv) res ⋆
        Limbs6At (s.regs.rsp.toBitVec + obbv) b ⋆ R) →
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 5)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  rcases hv with ⟨hnsp, hnsi, hnbp, hndi⟩
  let sp := s.regs.rsp.toBitVec
  have hbl0 : s.dmem =⋆ Word64At (sp + obbv) b.l0 ⋆
      (Word64At (sp + obbv + 8#64) b.l1 ⋆ Word64At (sp + obbv + 16#64) b.l2 ⋆
       Word64At (sp + obbv + 24#64) b.l3 ⋆ Word64At (sp + obbv + 32#64) b.l4 ⋆
       Word64At (sp + obbv + 40#64) b.l5 ⋆
       Owned 8 (sp - 8#64) ⋆ Owned 48 sp ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + oabv) a ⋆ R) := by
    have h1' : s.dmem =⋆ Limbs6At (sp + obbv) b ⋆
        (Owned 8 (sp - 8#64) ⋆ Owned 48 sp ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + oabv) a ⋆ R) :=
      sep_mp (by dsimp only [sp]; sep_ac) hmem
    rw [Limbs6At] at h1'; exact sep_mp (by sep_ac) h1'
  refine step_mov_rm h0 (val := b.l0)
    (by dsimp only [Reg64s.get64]; rw [hob]; exact hbl0) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp h1 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp h2 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp h3 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hsp1 : (s.regs.set64 v.mulArgReg b.l0).get64 .rsp = sp := by
    rw [get64_set64_ne _ hnsp]; rfl
  have hsp_eq : ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
      ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
      (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).set64 .rdi
      ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
        (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
          ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).get64 .rsp +
        oa.toBitVec)).rsp = s.regs.rsp := by
    apply UInt64.eq_of_toBitVec_eq
    change ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rsp = sp
    rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), hsp1]
  have hsi_eq : ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
      ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
      (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).set64 .rdi
      ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
        (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
          ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).get64 .rsp +
        oa.toBitVec)).rsi.toBitVec = sp + oabv := by
    change ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rsi = sp + oabv
    rw [get64_set64_ne _ (by decide), get64_set64_self, get64_set64_ne _ (by decide), hsp1, hoa]
  have hbp_eq : ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
      ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
      (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).set64 .rdi
      ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
        (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
          ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).get64 .rsp +
        oa.toBitVec)).rbp.toBitVec = sp + obbv := by
    change ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rbp = sp + obbv
    rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_self, hsp1, hob]
  have hdi_eq : ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
      ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
      (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).set64 .rdi
      ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
        (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
          ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).get64 .rsp +
        oa.toBitVec)).rdi.toBitVec = sp + oabv := by
    change ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rdi = sp + oabv
    rw [get64_set64_self, get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), hsp1, hoa]
  refine ops.call_mul_mont h4 ha hb
    (by dsimp only; rw [get64_set64_ne _ hndi.symm, get64_set64_ne _ hnsi.symm,
          get64_set64_ne _ hnbp.symm, get64_set64_self])
    (P := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + oabv) a ⋆ Limbs6At (sp + obbv) b ⋆ R)
    (R_poly := Limbs6At (sp + oabv) a ⋆ Limbs6At (sp + obbv) b ⋆ R)
    (R_a := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + obbv) b ⋆ R)
    (R_b := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + oabv) a ⋆ R)
    (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + obbv) b ⋆ R)
    (by dsimp only; rw [hsp_eq]; exact sep_mp (by dsimp only [sp]; sep_ac) hmem)
    (fun _ h => sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hsi_eq]; exact sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hbp_eq]; exact sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hdi_eq]; exact sep_mp (by sep_ac) h)
    fun res st hrc hrm hrl hrsp' hrdi' hrbp' hdf' hzmms' hm' => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hsp_eq, hdi_eq] at hm'
  exact hk res st hrc hrm hrl (hrsp'.trans hsp_eq)
    ((congrArg UInt64.toBitVec hrdi').trans hdi_eq)
    ((congrArg UInt64.toBitVec hrbp').trans hbp_eq)
    hdf' hzmms' (sep_mp (by sep_ac) hm')

theorem step_mul_mont_stack_out {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {lpoly llone : Int64}
    {oa ob od : Int64} {oabv obbv odbv : BitVec 64}
    (ops : AffineFieldOps (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    (hoa : oa.toBitVec = oabv) (hob : ob.toBitVec = obbv) (hod : od.toBitVec = odbv)
    (h0 : prog[k + 0]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 ob⟩))))))
    (h1 : prog[k + 1]? = some (.instr (.regular .W64 .W64 (.lea (.low .rbp .W64) ⟨some (.reg .rsp), none, .int64 ob⟩))))
    (h2 : prog[k + 2]? = some (.instr (.regular .W64 .W64 (.lea (.low .rsi .W64) ⟨some (.reg .rsp), none, .int64 oa⟩))))
    (h3 : prog[k + 3]? = some (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) ⟨some (.reg .rsp), none, .int64 od⟩))))
    (h4 : prog[k + 4]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))))
    {s : MachineData} {a b old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (ha : a.Canonical) (hb : b.Canonical)
    (hmem : s.dmem =⋆
      Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ Owned 48 s.regs.rsp.toBitVec ⋆
      LpolyAt lpoly.toBitVec ⋆
      Limbs6At (s.regs.rsp.toBitVec + oabv) a ⋆
      Limbs6At (s.regs.rsp.toBitVec + obbv) b ⋆
      Limbs6At (s.regs.rsp.toBitVec + odbv) old ⋆ R)
    (hk : ∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont * b.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp →
      st.regs.rdi.toBitVec = s.regs.rsp.toBitVec + odbv →
      st.regs.rbp.toBitVec = s.regs.rsp.toBitVec + obbv →
      st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆
        Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ Owned 48 s.regs.rsp.toBitVec ⋆
        LpolyAt lpoly.toBitVec ⋆
        Limbs6At (s.regs.rsp.toBitVec + oabv) a ⋆
        Limbs6At (s.regs.rsp.toBitVec + obbv) b ⋆
        Limbs6At (s.regs.rsp.toBitVec + odbv) res ⋆ R) →
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 5)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  rcases hv with ⟨hnsp, hnsi, hnbp, hndi⟩
  let sp := s.regs.rsp.toBitVec
  have hbl0 : s.dmem =⋆ Word64At (sp + obbv) b.l0 ⋆
      (Word64At (sp + obbv + 8#64) b.l1 ⋆ Word64At (sp + obbv + 16#64) b.l2 ⋆
       Word64At (sp + obbv + 24#64) b.l3 ⋆ Word64At (sp + obbv + 32#64) b.l4 ⋆
       Word64At (sp + obbv + 40#64) b.l5 ⋆
       Owned 8 (sp - 8#64) ⋆ Owned 48 sp ⋆ LpolyAt lpoly.toBitVec ⋆
       Limbs6At (sp + oabv) a ⋆ Limbs6At (sp + odbv) old ⋆ R) := by
    have h1' : s.dmem =⋆ Limbs6At (sp + obbv) b ⋆
        (Owned 8 (sp - 8#64) ⋆ Owned 48 sp ⋆ LpolyAt lpoly.toBitVec ⋆
         Limbs6At (sp + oabv) a ⋆ Limbs6At (sp + odbv) old ⋆ R) :=
      sep_mp (by dsimp only [sp]; sep_ac) hmem
    rw [Limbs6At] at h1'; exact sep_mp (by sep_ac) h1'
  refine step_mov_rm h0 (val := b.l0)
    (by dsimp only [Reg64s.get64]; rw [hob]; exact hbl0) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp h1 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp h2 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp h3 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hsp1 : (s.regs.set64 v.mulArgReg b.l0).get64 .rsp = sp := by
    rw [get64_set64_ne _ hnsp]; rfl
  have hsp_eq : ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
      ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
      (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).set64 .rdi
      ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
        (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
          ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).get64 .rsp +
        od.toBitVec)).rsp = s.regs.rsp := by
    apply UInt64.eq_of_toBitVec_eq
    change ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rsp = sp
    rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), hsp1]
  have hsi_eq : ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
      ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
      (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).set64 .rdi
      ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
        (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
          ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).get64 .rsp +
        od.toBitVec)).rsi.toBitVec = sp + oabv := by
    change ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rsi = sp + oabv
    rw [get64_set64_ne _ (by decide), get64_set64_self, get64_set64_ne _ (by decide), hsp1, hoa]
  have hbp_eq : ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
      ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
      (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).set64 .rdi
      ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
        (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
          ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).get64 .rsp +
        od.toBitVec)).rbp.toBitVec = sp + obbv := by
    change ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rbp = sp + obbv
    rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_self, hsp1, hob]
  have hdi_eq : ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
      ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
      (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).set64 .rdi
      ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
        (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
          ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).get64 .rsp +
        od.toBitVec)).rdi.toBitVec = sp + odbv := by
    change ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rdi = sp + odbv
    rw [get64_set64_self, get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), hsp1, hod]
  refine ops.call_mul_mont h4 ha hb
    (by dsimp only; rw [get64_set64_ne _ hndi.symm, get64_set64_ne _ hnsi.symm,
          get64_set64_ne _ hnbp.symm, get64_set64_self])
    (P := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + oabv) a ⋆ Limbs6At (sp + obbv) b ⋆ Limbs6At (sp + odbv) old ⋆ R)
    (R_poly := Limbs6At (sp + oabv) a ⋆ Limbs6At (sp + obbv) b ⋆ Limbs6At (sp + odbv) old ⋆ R)
    (R_a := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + obbv) b ⋆ Limbs6At (sp + odbv) old ⋆ R)
    (R_b := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + oabv) a ⋆ Limbs6At (sp + odbv) old ⋆ R)
    (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + oabv) a ⋆ Limbs6At (sp + obbv) b ⋆ R)
    (by dsimp only; rw [hsp_eq]; exact sep_mp (by dsimp only [sp]; sep_ac) hmem)
    (fun _ h => sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hsi_eq]; exact sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hbp_eq]; exact sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hdi_eq]; exact sep_mp (by sep_ac) h)
    fun res st hrc hrm hrl hrsp' hrdi' hrbp' hdf' hzmms' hm' => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hsp_eq, hdi_eq] at hm'
  exact hk res st hrc hrm hrl (hrsp'.trans hsp_eq)
    ((congrArg UInt64.toBitVec hrdi').trans hdi_eq)
    ((congrArg UInt64.toBitVec hrbp').trans hbp_eq)
    hdf' hzmms' (sep_mp (by sep_ac) hm')

theorem reserve400_eq (sp : BitVec 64) :
    let sp_b := sp - 392#64
    Reserve 400 sp =
      Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
      Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
      Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 8 (sp_b + 336#64) ⋆
      Owned 48 (sp - 48#64) := by
  dsimp only
  generalize hsp_b : sp - 392#64 = sp_b
  have h1 : sp - 400#64 = sp_b - 8#64 := by rw [← hsp_b, BitVec.sub_sub]; rfl
  have h2 : sp_b - 8#64 + 8#64 = sp_b := BitVec.sub_add_cancel _ _
  have h3 : sp_b + 344#64 = sp - 48#64 := by rw [← hsp_b]; bv_omega
  rw [Reserve, show BitVec.ofNat 64 400 = 400#64 from rfl, h1]
  rw [show (400 : Nat) = 8 + 392 from rfl, Owned.split 8 392 _ (by omega),
      show BitVec.ofNat 64 8 = 8#64 from rfl, h2]
  rw [show (392 : Nat) = 48 + 344 from rfl, Owned.split 48 344 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl]
  rw [show (344 : Nat) = 48 + 296 from rfl, Owned.split 48 296 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 48#64 + 48#64 = sp_b + 96#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (296 : Nat) = 48 + 248 from rfl, Owned.split 48 248 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 96#64 + 48#64 = sp_b + 144#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (248 : Nat) = 48 + 200 from rfl, Owned.split 48 200 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 144#64 + 48#64 = sp_b + 192#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (200 : Nat) = 48 + 152 from rfl, Owned.split 48 152 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 192#64 + 48#64 = sp_b + 240#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (152 : Nat) = 48 + 104 from rfl, Owned.split 48 104 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 240#64 + 48#64 = sp_b + 288#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (104 : Nat) = 48 + 56 from rfl, Owned.split 48 56 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 288#64 + 48#64 = sp_b + 336#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (56 : Nat) = 8 + 48 from rfl, Owned.split 8 48 _ (by omega),
      show BitVec.ofNat 64 8 = 8#64 from rfl,
      show sp_b + 336#64 + 8#64 = sp_b + 344#64 by rw [BitVec.add_assoc]; rfl, h3]
  ac_rfl

def pointDoubleDir (v : FieldVariant) (lblEntry lblBody lblShort lblEpi : Label)
    (i : Nat) (d : Directive) : Directive :=
  match i with
  | 0   => .label lblEntry
  | 8   => .label lblBody
  | 9   => .label lblShort
  | 29  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulBy2) .after_current_instruction))))
  | 38  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))
  | 46  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))
  | 48  => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rbp), none, .int64 48⟩))))
  | 52  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 53  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulBy2) .after_current_instruction))))
  | 62  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblAddTo) .after_current_instruction))))
  | 71  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))
  | 79  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))
  | 115 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 192⟩))))
  | 119 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 121 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulBy2) .after_current_instruction))))
  | 124 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblAddTo) .after_current_instruction))))
  | 125 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 240⟩))))
  | 129 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 131 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulBy2) .after_current_instruction))))
  | 139 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))
  | 141 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))
  | 144 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSub) .after_current_instruction))))
  | 145 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.reg (.low .r14 .W64)))))
  | 149 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 152 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))
  | 161 => .label lblEpi
  | _   => d

def pointDoubleProg (v : FieldVariant) (lblEntry lblBody lblShort lblEpi : Label) : Program :=
  AsmE.point_double_nohw.zipIdx.map fun (d, i) => pointDoubleDir v lblEntry lblBody lblShort lblEpi i d

theorem pointDoubleProg_nohw_eq :
    pointDoubleProg variantNohw
      "ecp_nistz384_point_double_nohw" ".Lpoint_doubleq_body"
      ".Lpoint_double_shortcutq" ".Lpoint_doubleq_epilogue" = AsmE.point_double_nohw := rfl

theorem pointDoubleProg_adx_eq :
    pointDoubleProg variantAdx
      "ecp_nistz384_point_double_adx" ".Lpoint_doublex_body"
      ".Lpoint_double_shortcutx" ".Lpoint_doublex_epilogue" = AsmE.point_double_adx := rfl

private theorem pointDoubleProg_len (v : FieldVariant) (l0 l1 l2 l3 : Label) :
    (pointDoubleProg v l0 l1 l2 l3).length = 163 := rfl

theorem pointDoubleProg_get {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {l0 l1 l2 l3 : Label}
    (hk : (pointDoubleProg v l0 l1 l2 l3).IsInfixAt prog k)
    (i : Nat) (hi : i < 163) :
    prog[k + i]? = some (pointDoubleDir v l0 l1 l2 l3 i (AsmE.point_double_nohw[i]'hi)) := by
  have hlen : (pointDoubleProg v l0 l1 l2 l3).length = 163 := pointDoubleProg_len v l0 l1 l2 l3
  have h1 := List.IsInfixAt.getElem?_eq hk (i := i) (by rw [hlen]; exact hi) rfl
  rw [h1]
  simp only [pointDoubleProg, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]; rfl

private theorem pointDoubleProg_div2 {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {l0 l1 l2 l3 : Label}
    (hk : (pointDoubleProg v l0 l1 l2 l3).IsInfixAt prog k) :
    inlineDivBy2Prog.IsInfixAt prog (k + 80) := by
  have hsub : ((pointDoubleProg v l0 l1 l2 l3).drop 80).take 35 = inlineDivBy2Prog := rfl
  exact isInfixAt_slice (m := 80) (len := 35) (by rw [pointDoubleProg_len]; omega) hsub hk

private theorem pointDoubleProg_push6 {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {l0 l1 l2 l3 : Label}
    (hk : (pointDoubleProg v l0 l1 l2 l3).IsInfixAt prog k) :
    push6CalleeSavedProg.IsInfixAt prog (k + 1) := by
  have hsub : ((pointDoubleProg v l0 l1 l2 l3).drop 1).take 6 = push6CalleeSavedProg := rfl
  exact isInfixAt_slice (m := 1) (len := 6) (by rw [pointDoubleProg_len]; omega) hsub hk

private theorem pointDoubleProg_rest6 {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {l0 l1 l2 l3 : Label}
    (hk : (pointDoubleProg v l0 l1 l2 l3).IsInfixAt prog k) :
    (restore6AndRetProg l3).IsInfixAt prog (k + 154) := by
  have hsub : (pointDoubleProg v l0 l1 l2 l3).drop 154 = restore6AndRetProg l3 := rfl
  exact hsub ▸ isInfixAt_split_drop (m := 154) (by rw [pointDoubleProg_len]; omega) hk

private theorem point_double_phase2 {prog : Program} [WellFormedLayout prog] [Fact p.Prime] {k : Nat}
    {v : FieldVariant} {l0 l1 l2 l3 : Label} {lpoly llone ra : Int64}
    (hk : (pointDoubleProg v l0 l1 l2 l3).IsInfixAt prog k)
    (ops : FieldOps (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    {s t0 : MachineData} {raw1 : RawJacobianPoint} {P : JacobianPoint}
    {Y4 XpZ2 XmZ2 Y16 Z3 oldX loc288 : Limbs6} {out_ptr : BitVec 64}
    {R_out : DataMem → Prop}
    (hrep1 : JacobianRep raw1 P)
    (hY4c : Y4.Canonical) (hXpZ2c : XpZ2.Canonical) (hXmZ2c : XmZ2.Canonical)
    (hY16c : Y16.Canonical) (hZ3c : Z3.Canonical)
    (hY4m   : Y4.toFpMont = (2 * raw1.Y.toFpMont) * (2 * raw1.Y.toFpMont))
    (hXpZ2m : XpZ2.toFpMont = raw1.X.toFpMont + raw1.Z.toFpMont * raw1.Z.toFpMont)
    (hXmZ2m : XmZ2.toFpMont = raw1.X.toFpMont - raw1.Z.toFpMont * raw1.Z.toFpMont)
    (hY16m  : Y16.toFpMont = Y4.toFpMont * Y4.toFpMont)
    (hZ3m   : Z3.toFpMont = 2 * (raw1.Y.toFpMont * raw1.Z.toFpMont))
    (hreg : RegLimbs s.regs = Y16)
    (hrsp : s.regs.rsp.toBitVec = t0.regs.rsp.toBitVec - 392#64)
    (hrdi : s.regs.rdi.toBitVec = out_ptr + 48#64)
    (hdf  : s.df = false)
    (hzp0 : (s.zmms.get (.xmm .mm0)).take 64 = out_ptr)
    (hzp1 : (s.zmms.get (.xmm .mm1)).take 64 = out_ptr + 48#64)
    (hmem : s.dmem =⋆
      RetCell ra t0.regs.rsp.toBitVec ⋆
      Saved6At t0.regs.rsp.toBitVec
        t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
        t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆
      Owned 8 ((t0.regs.rsp.toBitVec - 392#64) - 8#64) ⋆
      Owned 48 (t0.regs.rsp.toBitVec - 392#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 48#64) ⋆
      LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 392#64) + 96#64) Y4 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 392#64) + 144#64) XpZ2 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 392#64) + 192#64) XmZ2 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 392#64) + 240#64) raw1.X ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 392#64) + 288#64) loc288 ⋆
      Limbs6At out_ptr oldX ⋆
      Limbs6At (out_ptr + 48#64) Y16 ⋆
      Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : RawJacobianPoint,
          JacobianRep res (P + P) ∧
          st.data.regs.rsp.toBitVec = t0.regs.rsp.toBitVec + 8#64 ∧
          st.data.df = false ∧
          SysV.SavedRegs t0 st.data ∧
          st.data.dmem =⋆ Owned 8 t0.regs.rsp.toBitVec ⋆
            Owned 48 (t0.regs.rsp.toBitVec - 48#64) ⋆
            Owned 8 ((t0.regs.rsp.toBitVec - 392#64) - 8#64) ⋆
            Owned 48 (t0.regs.rsp.toBitVec - 392#64) ⋆
            Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 48#64) ⋆
            Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 96#64) ⋆
            Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 144#64) ⋆
            Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 192#64) ⋆
            Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 240#64) ⋆
            Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 288#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
            JacAt out_ptr res ⋆ R_out)
      ⟨s, prog.toExecutable.addrOf (k + 80)⟩ := by
  let sp := t0.regs.rsp.toBitVec
  let sp_b := sp - 392#64
  let sv := Saved6At sp t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
              t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec
  have hX1c : raw1.X.Canonical := hrep1.1
  have hstep := pointDoubleProg_get hk
  rcases hv with ⟨hnsp, hnsi, hnbp, hndi⟩
  refine step_inline_div_by_2_store (pointDoubleProg_div2 hk) ops.hlpoly hY16c hreg
    (R := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
      LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) Y4 ⋆ Limbs6At (sp_b + 144#64) XpZ2 ⋆
      Limbs6At (sp_b + 192#64) XmZ2 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆
      Limbs6At (sp_b + 288#64) loc288 ⋆ Limbs6At out_ptr oldX ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by rw [hrdi]; exact sep_mp (by dsimp only [sv, sp, sp_b]; sep_ac) hmem)
    fun Y8 g1 _ m1 hY8c _ hY8m _ hg1_sp _ hm1 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrdi] at hm1
  have hg1_sp_bv : g1.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hg1_sp).trans hrsp
  refine step_mul_mont_stack_in (k := k + 115) ops.toAffineFieldOps ⟨hnsp, hnsi, hnbp, hndi⟩
    (oa := 144) (ob := 192) (oabv := 144#64) (obbv := 192#64) rfl rfl
    (hstep 115 (by omega)) (by rw [Nat.add_assoc]; exact hstep 116 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 117 (by omega)) (by rw [Nat.add_assoc]; exact hstep 118 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 119 (by omega))
    hXpZ2c hXmZ2c
    (R := RetCell ra sp ⋆ sv ⋆ Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 96#64) Y4 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) loc288 ⋆
      Limbs6At out_ptr oldX ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by dsimp only; rw [hg1_sp_bv]; exact sep_mp (by sep_ac) hm1)
    fun M1 s2 hM1c hM1m hM1_rl hs2_sp _ _ hs2_df hs2_z hm2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs2_sp_bv : s2.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs2_sp).trans hg1_sp_bv
  rw [hg1_sp_bv] at hm2
  refine step_lea_disp (hstep 120 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine ops.call_mul_by_2 (hstep 121 (by omega)) hM1c hM1_rl
    (R := RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 96#64) Y4 ⋆ Limbs6At (sp_b + 144#64) M1 ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At out_ptr oldX ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆
      Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hs2_sp_bv, show (288 : Int64).toBitVec = 288#64 from rfl]; exact sep_mp (by sep_ac) hm2)
    fun M2 s3 hM2c hM2m hM2_rl hs3_sp _ _ hs3_df hs3_z hm3 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs3_sp_bv : s3.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs3_sp).trans hs2_sp_bv
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm3
  rw [hs2_sp_bv, show (288 : Int64).toBitVec = 288#64 from rfl] at hm3
  refine step_lea_disp (hstep 122 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 123 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine ops.call_add_to_inplace (hstep 124 (by omega)) hM2c hM1c hM2_rl rfl
    (R := RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 96#64) Y4 ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆
      Limbs6At (sp_b + 288#64) M2 ⋆ Limbs6At out_ptr oldX ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆
      Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hs3_sp_bv, show (144 : Int64).toBitVec = 144#64 from rfl]; exact sep_mp (by sep_ac) hm3)
    fun M s4 hMc hMm _ hs4_sp _ _ hs4_df hs4_z hm4 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs4_sp_bv : s4.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs4_sp).trans hs3_sp_bv
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm4
  rw [hs3_sp_bv, show (144 : Int64).toBitVec = 144#64 from rfl] at hm4
  refine step_mul_mont_stack_in (k := k + 125) ops.toAffineFieldOps ⟨hnsp, hnsi, hnbp, hndi⟩
    (oa := 96) (ob := 240) (oabv := 96#64) (obbv := 240#64) rfl rfl
    (hstep 125 (by omega)) (by rw [Nat.add_assoc]; exact hstep 126 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 127 (by omega)) (by rw [Nat.add_assoc]; exact hstep 128 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 129 (by omega))
    hY4c hX1c
    (R := RetCell ra sp ⋆ sv ⋆ Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 144#64) M ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆ Limbs6At (sp_b + 288#64) M2 ⋆
      Limbs6At out_ptr oldX ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by rw [hs4_sp_bv]; exact sep_mp (by sep_ac) hm4)
    fun S s5 hSc hSm hS_rl hs5_sp _ _ hs5_df hs5_z hm5 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs5_sp_bv : s5.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs5_sp).trans hs4_sp_bv
  rw [hs4_sp_bv] at hm5
  refine step_lea_disp (hstep 130 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine ops.call_mul_by_2 (hstep 131 (by omega)) hSc hS_rl
    (R := RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 96#64) S ⋆ Limbs6At (sp_b + 144#64) M ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At out_ptr oldX ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆
      Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hs5_sp_bv, show (288 : Int64).toBitVec = 288#64 from rfl]; exact sep_mp (by sep_ac) hm5)
    fun S2 s6 hS2c hS2m _ hs6_sp _ _ hs6_df hs6_z hm6 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs6_sp_bv : s6.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs6_sp).trans hs5_sp_bv
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm6
  rw [hs5_sp_bv, show (288 : Int64).toBitVec = 288#64 from rfl] at hm6
  have hs6_z_eq : s6.zmms = s.zmms := hs6_z.trans (hs5_z.trans (hs4_z.trans (hs3_z.trans hs2_z)))
  refine step_load6_add_l (k := k + 132)
    (hstep 132 (by omega)) (by rw [Nat.add_assoc]; exact hstep 133 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 134 (by omega)) (by rw [Nat.add_assoc]; exact hstep 135 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 136 (by omega)) (by rw [Nat.add_assoc]; exact hstep 137 (by omega))
    (by decide) (x := M)
    (R := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
      LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) S ⋆
      Limbs6At (sp_b + 192#64) XmZ2 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆
      Limbs6At (sp_b + 288#64) S2 ⋆ Limbs6At out_ptr oldX ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆
      Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by dsimp only [Reg64s.get64]; rw [hs6_sp_bv, show (144 : Int64).toBitVec = 144#64 from rfl]; exact sep_mp (by sep_ac) hm6) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movq_xmm_r64 (hstep 138 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hdi_139 : (s6.zmms.get (.xmm .mm0)).take 64 = out_ptr := by rw [hs6_z_eq]; exact hzp0
  refine ops.call_sqr_mont (hstep 139 (by omega)) hMc rfl
    (R := RetCell ra sp ⋆ sv ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) S ⋆
      Limbs6At (sp_b + 144#64) M ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆
      Limbs6At (sp_b + 288#64) S2 ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hs6_sp_bv, hdi_139]; exact sep_mp (by sep_ac) hm6)
    fun Msq s7 hMsqc hMsqm hMsq_rl hs7_sp hs7_di _ hs7_df hs7_z hm7 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs7_sp_bv : s7.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs7_sp).trans hs6_sp_bv
  have hs7_di_bv : s7.regs.rdi.toBitVec = out_ptr := (congrArg UInt64.toBitVec hs7_di).trans hdi_139
  dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hm7; rw [hs6_sp_bv, hdi_139] at hm7
  refine step_lea_disp (hstep 140 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine ops.call_sub_from (hstep 141 (by omega)) hMsqc hS2c hMsq_rl
    (R := RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (sp_b + 96#64) S ⋆ Limbs6At (sp_b + 144#64) M ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hs7_sp_bv, hs7_di_bv, show (288 : Int64).toBitVec = 288#64 from rfl]; exact sep_mp (by sep_ac) hm7)
    fun X3 s8 hX3c hX3m hX3_rl hs8_sp _ _ hs8_df hs8_z hm8 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs8_sp_bv : s8.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs8_sp).trans hs7_sp_bv
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm8
  rw [hs7_sp_bv, hs7_di_bv, show (288 : Int64).toBitVec = 288#64 from rfl] at hm8
  refine step_lea_disp (hstep 142 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 143 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine ops.call_sub_inplace (hstep 144 (by omega)) hSc hX3c hX3_rl rfl
    (R := RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (sp_b + 144#64) M ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆
      Limbs6At (sp_b + 288#64) S2 ⋆ Limbs6At out_ptr X3 ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆
      Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hs8_sp_bv, show (96 : Int64).toBitVec = 96#64 from rfl]; exact sep_mp (by sep_ac) hm8)
    fun SmX3 s9 hSmX3c hSmX3m hSmX3_rl hs9_sp _ _ hs9_df hs9_z hm9 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs9_sp_bv : s9.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs9_sp).trans hs8_sp_bv
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm9
  rw [hs8_sp_bv, show (96 : Int64).toBitVec = 96#64 from rfl] at hm9
  refine step_mov_rr (hstep 145 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 146 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 147 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 148 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs9_r14 : s9.regs.get64 .r14 = SmX3.l0 := by rw [← hSmX3_rl]; rfl
  have hsp1_9 : (s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp = sp_b := by
    rw [get64_set64_ne _ hnsp]; exact hs9_sp_bv
  have hsp_149 (v1 v2 v3 : BitVec 64) :
      ((((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp v1).set64 .rsi v2).set64 .rdi v3).rsp = s9.regs.rsp := by
    apply UInt64.eq_of_toBitVec_eq
    change ((((s9.regs.set64 v.mulArgReg _).set64 .rbp v1).set64 .rsi v2).set64 .rdi v3).get64 .rsp = s9.regs.rsp.toBitVec
    rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
        hsp1_9, hs9_sp_bv]
  have hsi_149 : ((((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp
      ((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp + (96 : Int64).toBitVec)).set64 .rsi
      (((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp
        ((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp + (96 : Int64).toBitVec)).get64 .rsp + (144 : Int64).toBitVec)).set64 .rdi
      ((((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp
        ((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp + (96 : Int64).toBitVec)).set64 .rsi
        (((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp
          ((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp + (96 : Int64).toBitVec)).get64 .rsp + (144 : Int64).toBitVec)).get64 .rsp +
        (96 : Int64).toBitVec)).rsi.toBitVec = sp_b + 144#64 := by
    change ((((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rsi = sp_b + 144#64
    rw [get64_set64_ne _ (by decide), get64_set64_self, get64_set64_ne _ (by decide), hsp1_9]; rfl
  have hbp_149 : ((((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp
      ((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp + (96 : Int64).toBitVec)).set64 .rsi
      (((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp
        ((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp + (96 : Int64).toBitVec)).get64 .rsp + (144 : Int64).toBitVec)).set64 .rdi
      ((((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp
        ((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp + (96 : Int64).toBitVec)).set64 .rsi
        (((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp
          ((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp + (96 : Int64).toBitVec)).get64 .rsp + (144 : Int64).toBitVec)).get64 .rsp +
        (96 : Int64).toBitVec)).rbp.toBitVec = sp_b + 96#64 := by
    change ((((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rbp = sp_b + 96#64
    rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_self, hsp1_9]; rfl
  have hdi_149 : ((((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp
      ((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp + (96 : Int64).toBitVec)).set64 .rsi
      (((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp
        ((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp + (96 : Int64).toBitVec)).get64 .rsp + (144 : Int64).toBitVec)).set64 .rdi
      ((((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp
        ((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp + (96 : Int64).toBitVec)).set64 .rsi
        (((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp
          ((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).get64 .rsp + (96 : Int64).toBitVec)).get64 .rsp + (144 : Int64).toBitVec)).get64 .rsp +
        (96 : Int64).toBitVec)).rdi.toBitVec = sp_b + 96#64 := by
    change ((((s9.regs.set64 v.mulArgReg (s9.regs.get64 .r14)).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rdi = sp_b + 96#64
    rw [get64_set64_self, get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), hsp1_9]; rfl
  refine ops.call_mul_mont (hstep 149 (by omega)) hMc hSmX3c
    (by dsimp only; rw [get64_set64_ne _ hndi.symm, get64_set64_ne _ hnsi.symm,
          get64_set64_ne _ hnbp.symm, get64_set64_self, hs9_r14])
    (P := RetCell ra sp ⋆ sv ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 96#64) SmX3 ⋆ Limbs6At (sp_b + 144#64) M ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) S2 ⋆
      Limbs6At out_ptr X3 ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (R_poly := RetCell ra sp ⋆ sv ⋆ Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 96#64) SmX3 ⋆ Limbs6At (sp_b + 144#64) M ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) S2 ⋆
      Limbs6At out_ptr X3 ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (R_a := RetCell ra sp ⋆ sv ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 96#64) SmX3 ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) S2 ⋆
      Limbs6At out_ptr X3 ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (R_b := RetCell ra sp ⋆ sv ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 144#64) M ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) S2 ⋆
      Limbs6At out_ptr X3 ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (R_write := RetCell ra sp ⋆ sv ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 144#64) M ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) S2 ⋆
      Limbs6At out_ptr X3 ⋆ Limbs6At (out_ptr + 48#64) Y8 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by dsimp only; rw [hsp_149, hs9_sp_bv]; exact sep_mp (by sep_ac) hm9)
    (fun _ h => sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hsi_149]; exact sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hbp_149]; exact sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hdi_149]; exact sep_mp (by sep_ac) h)
    fun MSmX3 s10 hMSmc hMSmm hMSm_rl hs10_sp _ _ hs10_df hs10_z hm10 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs10_sp_bv : s10.regs.rsp.toBitVec = sp_b := ((congrArg UInt64.toBitVec hs10_sp).trans (congrArg UInt64.toBitVec (hsp_149 _ _ _))).trans hs9_sp_bv
  rw [hsp_149, hs9_sp_bv, hdi_149] at hm10
  have hs10_z_eq : s10.zmms = s.zmms := hs10_z.trans (hs9_z.trans (hs8_z.trans (hs7_z.trans hs6_z_eq)))
  refine step_movq_xmm_r64 (hstep 150 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movq_xmm_r64 (hstep 151 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hy_ptr : (s10.zmms.get (.xmm .mm1)).take 64 = out_ptr + 48#64 := by rw [hs10_z_eq]; exact hzp1
  refine ops.call_sub_from_inplace (hstep 152 (by omega)) hMSmc hY8c hMSm_rl rfl
    (R := RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (sp_b + 96#64) MSmX3 ⋆ Limbs6At (sp_b + 144#64) M ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) S2 ⋆
      Limbs6At out_ptr X3 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hs10_sp_bv, hy_ptr]; exact sep_mp (by sep_ac) hm10)
    fun Y3 s11 hY3c hY3m _ hs11_sp _ _ hs11_df _ hm11 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs11_sp_bv : s11.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs11_sp).trans hs10_sp_bv
  dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hm11; rw [hs10_sp_bv, hy_ptr] at hm11
  refine step_lea_disp (hstep 153 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let res : RawJacobianPoint := ⟨X3, Y3, Z3⟩
  have hrep_res : JacobianRep res (P + P) := by
    refine EccAlgebra.point_double_algebra hrep1 hX3c hY3c hZ3c (Y8 := Y8.toFpMont) ?_ hZ3m ?_ ?_
    · rw [hY8m, hY16m, hY4m]
    · dsimp only [res]; rw [hX3m, hMsqm, hS2m, hSm, hMm, hM2m, hM1m, hXpZ2m, hXmZ2m, hY4m]; ring
    · dsimp only [res]; rw [hY3m, hMSmm, hSmX3m, hSm, hMm, hM2m, hM1m, hXpZ2m, hXmZ2m, hY4m]; ring
  have hm11_jac : s11.dmem =⋆ RetCell ra sp ⋆ sv ⋆
      (Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
       Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
       Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆
       LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ JacAt out_ptr res ⋆ R_out) := by
    have h1 := limbs6_to_owned48 (a := sp_b + 96#64) (x := MSmX3)
      (R := Owned 8 (sp_b - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (out_ptr + 48#64) Y3 ⋆
        RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
        Limbs6At (sp_b + 144#64) M ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆
        Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) S2 ⋆
        Limbs6At out_ptr X3 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
      (sep_mp (by sep_ac) hm11)
    have h2 := limbs6_to_owned48 (a := sp_b + 144#64) (x := M)
      (R := Owned 48 (sp_b + 96#64) ⋆ Owned 8 (sp_b - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At (out_ptr + 48#64) Y3 ⋆ RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆
        Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆
        Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) S2 ⋆
        Limbs6At out_ptr X3 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
      (sep_mp (by sep_ac) h1)
    have h3 := limbs6_to_owned48 (a := sp_b + 192#64) (x := XmZ2)
      (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 8 (sp_b - 8#64) ⋆
        LONE_montAt llone.toBitVec ⋆ Limbs6At (out_ptr + 48#64) Y3 ⋆ RetCell ra sp ⋆ sv ⋆
        Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
        Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) S2 ⋆
        Limbs6At out_ptr X3 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
      (sep_mp (by sep_ac) h2)
    have h4 := limbs6_to_owned48 (a := sp_b + 240#64) (x := raw1.X)
      (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
        Owned 8 (sp_b - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (out_ptr + 48#64) Y3 ⋆
        RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
        Limbs6At (sp_b + 288#64) S2 ⋆ Limbs6At out_ptr X3 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
      (sep_mp (by sep_ac) h3)
    have h5 := limbs6_to_owned48 (a := sp_b + 288#64) (x := S2)
      (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
        Owned 48 (sp_b + 240#64) ⋆ Owned 8 (sp_b - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At (out_ptr + 48#64) Y3 ⋆ RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆
        Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
        Limbs6At out_ptr X3 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
      (sep_mp (by sep_ac) h4)
    dsimp only [JacAt, res]
    exact sep_mp (by sep_ac) h5
  have hdf11 : s11.df = false :=
    hs11_df.trans (hs10_df.trans (hs9_df.trans (hs8_df.trans (hs7_df.trans
      (hs6_df.trans (hs5_df.trans (hs4_df.trans (hs3_df.trans (hs2_df.trans hdf)))))))))
  refine eventually_weaken _ _ _ _ ?_
    (step_restore6_and_ret (pointDoubleProg_rest6 hk) (t0 := t0) (ra := ra)
      (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
          rw [hs11_sp_bv, show (392 : Int64).toBitVec = 392#64 from rfl, BitVec.sub_add_cancel])
      hdf11 hm11_jac)
  rintro st ⟨hpc', hrsp', hdf', hsaved', hm'⟩
  exact ⟨hpc', res, hrep_res, hrsp', hdf', hsaved', sep_mp (by dsimp only [sp, sp_b]; sep_ac) hm'⟩

theorem point_double_shortcut_core {prog : Program} [WellFormedLayout prog] [Fact p.Prime] {k : Nat}
    {v : FieldVariant} {l0 l1 l2 l3 : Label} {lpoly llone ra : Int64}
    (hk : (pointDoubleProg v l0 l1 l2 l3).IsInfixAt prog k)
    (ops : FieldOps (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    {s t0 : MachineData} {raw1 old : RawJacobianPoint} {P : JacobianPoint}
    {P_io R_in R_out : DataMem → Prop}
    (hrep1 : JacobianRep raw1 P)
    (hrsp : s.regs.rsp.toBitVec = t0.regs.rsp.toBitVec - 392#64)
    (halign : (t0.regs.rsp.toBitVec - 392#64).toNat % 16 = 0)
    (hdf : s.df = false)
    (hmem : s.dmem =⋆
      RetCell ra t0.regs.rsp.toBitVec ⋆
      Saved6At t0.regs.rsp.toBitVec
        t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
        t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆
      Owned 8 ((t0.regs.rsp.toBitVec - 392#64) - 8#64) ⋆
      Owned 48 (t0.regs.rsp.toBitVec - 392#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 48#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 96#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 144#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 192#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 240#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 288#64) ⋆
      LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ P_io)
    (hp_in  : ∀ m0, P_io m0 → m0 =⋆ JacAt s.regs.rsi.toBitVec raw1 ⋆ R_in)
    (hp_out : ∀ m0, P_io m0 → m0 =⋆ JacAt s.regs.rdi.toBitVec old ⋆ R_out) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : RawJacobianPoint,
          JacobianRep res (P + P) ∧
          st.data.regs.rsp.toBitVec = t0.regs.rsp.toBitVec + 8#64 ∧
          st.data.df = false ∧
          SysV.SavedRegs t0 st.data ∧
          st.data.dmem =⋆ Owned 8 t0.regs.rsp.toBitVec ⋆
            Owned 48 (t0.regs.rsp.toBitVec - 48#64) ⋆
            Owned 8 ((t0.regs.rsp.toBitVec - 392#64) - 8#64) ⋆
            Owned 48 (t0.regs.rsp.toBitVec - 392#64) ⋆
            Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 48#64) ⋆
            Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 96#64) ⋆
            Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 144#64) ⋆
            Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 192#64) ⋆
            Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 240#64) ⋆
            Owned 48 ((t0.regs.rsp.toBitVec - 392#64) + 288#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
            JacAt s.regs.rdi.toBitVec res ⋆ R_out)
      ⟨s, prog.toExecutable.addrOf (k + 9)⟩ := by
  let sp := t0.regs.rsp.toBitVec
  let sp_b := sp - 392#64
  let in_ptr := s.regs.rsi.toBitVec
  let out_ptr := s.regs.rdi.toBitVec
  let sv := Saved6At sp t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
              t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec
  have hX1c : raw1.X.Canonical := hrep1.1
  have hY1c : raw1.Y.Canonical := hrep1.2.1
  have hZ1c : raw1.Z.Canonical := hrep1.2.2.1
  rcases hv with ⟨hnsp, hnsi, hnbp, hndi⟩
  let F_fix := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆
               Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec
  rcases owned48_to_limbs6 (a := sp_b + 96#64)
    (R := F_fix ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
      Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ P_io)
    (sep_mp (by dsimp only [F_fix, sv, sp, sp_b]; sep_ac) hmem) with ⟨loc96_0, hm_a⟩
  rcases owned48_to_limbs6 (a := sp_b + 144#64)
    (R := F_fix ⋆ Limbs6At (sp_b + 96#64) loc96_0 ⋆ Owned 48 (sp_b + 192#64) ⋆
      Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ P_io)
    (sep_mp (by sep_ac) hm_a) with ⟨loc144_0, hm_b⟩
  rcases owned48_to_limbs6 (a := sp_b + 192#64)
    (R := F_fix ⋆ Limbs6At (sp_b + 96#64) loc96_0 ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
      Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ P_io)
    (sep_mp (by sep_ac) hm_b) with ⟨loc192_0, hm_c⟩
  rcases owned48_to_limbs6 (a := sp_b + 240#64)
    (R := F_fix ⋆ Limbs6At (sp_b + 96#64) loc96_0 ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
      Limbs6At (sp_b + 192#64) loc192_0 ⋆ Owned 48 (sp_b + 288#64) ⋆ P_io)
    (sep_mp (by sep_ac) hm_c) with ⟨loc240_0, hm_d⟩
  rcases owned48_to_limbs6 (a := sp_b + 288#64)
    (R := F_fix ⋆ Limbs6At (sp_b + 96#64) loc96_0 ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
      Limbs6At (sp_b + 192#64) loc192_0 ⋆ Limbs6At (sp_b + 240#64) loc240_0 ⋆ P_io)
    (sep_mp (by sep_ac) hm_d) with ⟨loc288_0, hm0⟩
  have hstep := pointDoubleProg_get hk
  refine step_label (hstep 9 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hm_in0 : s.dmem =⋆ Word128At in_ptr (raw1.X.l1 ++ raw1.X.l0) ⋆
      Word128At (in_ptr + 16#64) (raw1.X.l3 ++ raw1.X.l2) ⋆
      Word128At (in_ptr + 32#64) (raw1.X.l5 ++ raw1.X.l4) ⋆
      Limbs6At (in_ptr + 48#64) raw1.Y ⋆ Limbs6At (in_ptr + 96#64) raw1.Z ⋆
      (F_fix ⋆ Limbs6At (sp_b + 96#64) loc96_0 ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
       Limbs6At (sp_b + 192#64) loc192_0 ⋆ Limbs6At (sp_b + 240#64) loc240_0 ⋆
       Limbs6At (sp_b + 288#64) loc288_0 ⋆ R_in) := by
    have h1 := sep_lift_right
      (R := F_fix ⋆ Limbs6At (sp_b + 96#64) loc96_0 ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
        Limbs6At (sp_b + 192#64) loc192_0 ⋆ Limbs6At (sp_b + 240#64) loc240_0 ⋆
        Limbs6At (sp_b + 288#64) loc288_0) hp_in (sep_mp (by sep_ac) hm0)
    dsimp only [JacAt] at h1
    rw [limbs6At_eq_word128x3 in_ptr raw1.X] at h1
    exact sep_mp (by sep_ac) h1
  refine step_movdqu_rm (hstep 10 (by omega)) (val := raw1.X.l1 ++ raw1.X.l0)
    (R := Word128At (in_ptr + 16#64) (raw1.X.l3 ++ raw1.X.l2) ⋆
      Word128At (in_ptr + 32#64) (raw1.X.l5 ++ raw1.X.l4) ⋆
      Limbs6At (in_ptr + 48#64) raw1.Y ⋆ Limbs6At (in_ptr + 96#64) raw1.Z ⋆
      (F_fix ⋆ Limbs6At (sp_b + 96#64) loc96_0 ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
       Limbs6At (sp_b + 192#64) loc192_0 ⋆ Limbs6At (sp_b + 240#64) loc240_0 ⋆
       Limbs6At (sp_b + 288#64) loc288_0 ⋆ R_in))
    (by dsimp only [Reg64s.get64, in_ptr]; rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact sep_mp (by sep_ac) hm_in0) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_rm (hstep 11 (by omega)) (val := raw1.X.l3 ++ raw1.X.l2)
    (R := Word128At in_ptr (raw1.X.l1 ++ raw1.X.l0) ⋆
      Word128At (in_ptr + 32#64) (raw1.X.l5 ++ raw1.X.l4) ⋆
      Limbs6At (in_ptr + 48#64) raw1.Y ⋆ Limbs6At (in_ptr + 96#64) raw1.Z ⋆
      (F_fix ⋆ Limbs6At (sp_b + 96#64) loc96_0 ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
       Limbs6At (sp_b + 192#64) loc192_0 ⋆ Limbs6At (sp_b + 240#64) loc240_0 ⋆
       Limbs6At (sp_b + 288#64) loc288_0 ⋆ R_in))
    (by dsimp only [Reg64s.get64, in_ptr]; rw [show (16 : Int64).toBitVec = 16#64 from rfl]
        exact sep_mp (by sep_ac) hm_in0) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_rm (hstep 12 (by omega)) (val := raw1.X.l5 ++ raw1.X.l4)
    (R := Word128At in_ptr (raw1.X.l1 ++ raw1.X.l0) ⋆
      Word128At (in_ptr + 16#64) (raw1.X.l3 ++ raw1.X.l2) ⋆
      Limbs6At (in_ptr + 48#64) raw1.Y ⋆ Limbs6At (in_ptr + 96#64) raw1.Z ⋆
      (F_fix ⋆ Limbs6At (sp_b + 96#64) loc96_0 ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
       Limbs6At (sp_b + 192#64) loc192_0 ⋆ Limbs6At (sp_b + 240#64) loc240_0 ⋆
       Limbs6At (sp_b + 288#64) loc288_0 ⋆ R_in))
    (by dsimp only [Reg64s.get64, in_ptr]; rw [show (32 : Int64).toBitVec = 32#64 from rfl]
        exact sep_mp (by sep_ac) hm_in0) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun z_x hzx => ?_
  have hzx0 : z_x.get (.xmm .mm0) = raw1.X.l1 ++ raw1.X.l0 := by
    rw [hzx, get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_self]
  have hzx1 : z_x.get (.xmm .mm1) = raw1.X.l3 ++ raw1.X.l2 := by
    rw [hzx, get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_self]
  have hzx2 : z_x.get (.xmm .mm2) = raw1.X.l5 ++ raw1.X.l4 := by
    rw [hzx, get_xmm_setLegacy_self]
  clear hzx
  refine step_load6_add_r (k := k + 13)
    (hstep 13 (by omega)) (by rw [Nat.add_assoc]; exact hstep 14 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 15 (by omega)) (by rw [Nat.add_assoc]; exact hstep 16 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 17 (by omega)) (by rw [Nat.add_assoc]; exact hstep 18 (by omega))
    (by decide) (x := raw1.Y)
    (R := Word128At in_ptr (raw1.X.l1 ++ raw1.X.l0) ⋆ Word128At (in_ptr + 16#64) (raw1.X.l3 ++ raw1.X.l2) ⋆
      Word128At (in_ptr + 32#64) (raw1.X.l5 ++ raw1.X.l4) ⋆ Limbs6At (in_ptr + 96#64) raw1.Z ⋆
      (F_fix ⋆ Limbs6At (sp_b + 96#64) loc96_0 ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
       Limbs6At (sp_b + 192#64) loc192_0 ⋆ Limbs6At (sp_b + 240#64) loc240_0 ⋆
       Limbs6At (sp_b + 288#64) loc288_0 ⋆ R_in))
    (by dsimp only [Reg64s.get64, in_ptr]; rw [show (48 : Int64).toBitVec = 48#64 from rfl]
        exact sep_mp (by sep_ac) hm_in0) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let F_240 := F_fix ⋆ Limbs6At (sp_b + 96#64) loc96_0 ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
               Limbs6At (sp_b + 192#64) loc192_0 ⋆ Limbs6At (sp_b + 288#64) loc288_0 ⋆ P_io
  have hm_240 : s.dmem =⋆
      Word128At (sp_b + 240#64) (loc240_0.l1 ++ loc240_0.l0) ⋆
      Word128At (sp_b + 256#64) (loc240_0.l3 ++ loc240_0.l2) ⋆
      Word128At (sp_b + 272#64) (loc240_0.l5 ++ loc240_0.l4) ⋆ F_240 := by
    have h1 : s.dmem =⋆ Limbs6At (sp_b + 240#64) loc240_0 ⋆ F_240 :=
      sep_mp (by dsimp only [F_240, F_fix, sv, sp, sp_b]; sep_ac) hm0
    rw [limbs6At_eq_word128x3,
        show sp_b + 240#64 + 16#64 = sp_b + 256#64 by rw [BitVec.add_assoc]; rfl,
        show sp_b + 240#64 + 32#64 = sp_b + 272#64 by rw [BitVec.add_assoc]; rfl] at h1
    exact sep_mp (by sep_ac) h1
  have hrsp_y : ((((((s.regs.set64 .r14 raw1.Y.l0).set64 .r15 raw1.Y.l1).set64 .r8 raw1.Y.l2).set64
      .r9 raw1.Y.l3).set64 .r10 raw1.Y.l4).set64 .r11 raw1.Y.l5).get64 .rsp = sp_b := hrsp
  refine step_movdqa_mr (hstep 19 (by omega)) (old := loc240_0.l1 ++ loc240_0.l0)
    (R := Word128At (sp_b + 256#64) (loc240_0.l3 ++ loc240_0.l2) ⋆
          Word128At (sp_b + 272#64) (loc240_0.l5 ++ loc240_0.l4) ⋆ F_240)
    (by dsimp only; rw [hrsp_y, show (240 : Int64).toBitVec = 240#64 from rfl]; exact aligned16_add halign (by decide))
    (by dsimp only; rw [hrsp_y, show (240 : Int64).toBitVec = 240#64 from rfl]; exact sep_mp (by sep_ac) hm_240)
    fun m1 hm1 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_y, show (240 : Int64).toBitVec = 240#64 from rfl, hzx0] at hm1
  refine step_movdqa_mr_add (hstep 20 (by omega)) (old := loc240_0.l3 ++ loc240_0.l2)
    (R := Word128At (sp_b + 240#64) (raw1.X.l1 ++ raw1.X.l0) ⋆
          Word128At (sp_b + 272#64) (loc240_0.l5 ++ loc240_0.l4) ⋆ F_240)
    (by dsimp only; rw [hrsp_y, show ((240 : Int64) + 16).toBitVec = 256#64 from rfl]; exact aligned16_add halign (by decide))
    (by dsimp only; rw [hrsp_y, show ((240 : Int64) + 16).toBitVec = 256#64 from rfl]; exact sep_mp (by sep_ac) hm1)
    fun m2 hm2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_y, show ((240 : Int64) + 16).toBitVec = 256#64 from rfl, hzx1] at hm2
  refine step_movdqa_mr_add (hstep 21 (by omega)) (old := loc240_0.l5 ++ loc240_0.l4)
    (R := Word128At (sp_b + 240#64) (raw1.X.l1 ++ raw1.X.l0) ⋆
          Word128At (sp_b + 256#64) (raw1.X.l3 ++ raw1.X.l2) ⋆ F_240)
    (by dsimp only; rw [hrsp_y, show ((240 : Int64) + 32).toBitVec = 272#64 from rfl]; exact aligned16_add halign (by decide))
    (by dsimp only; rw [hrsp_y, show ((240 : Int64) + 32).toBitVec = 272#64 from rfl]; exact sep_mp (by sep_ac) hm2)
    fun m_x hm_x => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_y, show ((240 : Int64) + 32).toBitVec = 272#64 from rfl, hzx2] at hm_x
  have hm_x' : m_x =⋆ F_fix ⋆ Limbs6At (sp_b + 96#64) loc96_0 ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
      Limbs6At (sp_b + 192#64) loc192_0 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆
      Limbs6At (sp_b + 288#64) loc288_0 ⋆ P_io := by
    rw [limbs6At_eq_word128x3 (sp_b + 240#64) raw1.X,
        show sp_b + 240#64 + 16#64 = sp_b + 256#64 by rw [BitVec.add_assoc]; rfl,
        show sp_b + 240#64 + 32#64 = sp_b + 272#64 by rw [BitVec.add_assoc]; rfl]
    dsimp only [F_240] at hm_x
    exact sep_mp (by sep_ac) hm_x
  refine step_lea_disp (hstep 22 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 23 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movq_r64_xmm (hstep 24 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movq_r64_xmm (hstep 25 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movq_r64_xmm (hstep 26 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movq_r64_xmm (hstep 27 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun z_ptrs hzp => ?_
  have hzp0 : (z_ptrs.get (.xmm .mm0)).take 64 = out_ptr := by
    rw [hzp, get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_self, take64_zeroExtend64_128]
    rfl
  have hzp1 : (z_ptrs.get (.xmm .mm1)).take 64 = out_ptr + 48#64 := by
    rw [hzp, get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_self, take64_zeroExtend64_128]
    dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, out_ptr]; rfl
  have hzp2 : (z_ptrs.get (.xmm .mm2)).take 64 = out_ptr + 96#64 := by
    rw [hzp, get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_self, take64_zeroExtend64_128]
    dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, out_ptr]; rfl
  have hzp3 : (z_ptrs.get (.xmm .mm3)).take 64 = in_ptr := by
    rw [hzp, get_xmm_setLegacy_self, take64_zeroExtend64_128]; rfl
  clear hzp
  refine step_lea_disp (hstep 28 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine ops.call_mul_by_2 (hstep 29 (by omega)) hY1c rfl
    (R := RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 144#64) loc144_0 ⋆ Limbs6At (sp_b + 192#64) loc192_0 ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) loc288_0 ⋆ P_io)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hrsp, show (96 : Int64).toBitVec = 96#64 from rfl]
        dsimp only [F_fix] at hm_x'; exact sep_mp (by sep_ac) hm_x')
    fun Y2 s1 hY2c hY2m _ hs1_sp _ _ hs1_df hs1_z hm1 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs1_sp_bv : s1.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs1_sp).trans hrsp
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm1
  rw [hrsp, show (96 : Int64).toBitVec = 96#64 from rfl] at hm1
  refine step_movq_xmm_r64 (hstep 30 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hsi_31 : (s1.zmms.get (.xmm .mm3)).take 64 = in_ptr := by rw [hs1_z]; exact hzp3
  have hm1_in : s1.dmem =⋆ Limbs6At (in_ptr + 96#64) raw1.Z ⋆
      (Limbs6At in_ptr raw1.X ⋆ Limbs6At (in_ptr + 48#64) raw1.Y ⋆ R_in ⋆
       Owned 8 (sp_b - 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 96#64) Y2 ⋆
       RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆
       Limbs6At (sp_b + 144#64) loc144_0 ⋆ Limbs6At (sp_b + 192#64) loc192_0 ⋆
       Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) loc288_0) := by
    have h1 := sep_lift_right
      (R := Owned 8 (sp_b - 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 96#64) Y2 ⋆
        RetCell ra sp ⋆ sv ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At (sp_b + 144#64) loc144_0 ⋆ Limbs6At (sp_b + 192#64) loc192_0 ⋆
        Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) loc288_0)
      hp_in (sep_mp (by dsimp only [sp_b, sp]; sep_ac) hm1)
    dsimp only [JacAt] at h1; exact sep_mp (by sep_ac) h1
  refine step_load6_add_l (k := k + 31)
    (hstep 31 (by omega)) (by rw [Nat.add_assoc]; exact hstep 32 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 33 (by omega)) (by rw [Nat.add_assoc]; exact hstep 34 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 35 (by omega)) (by rw [Nat.add_assoc]; exact hstep 36 (by omega))
    (by decide) (x := raw1.Z)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hsi_31, show (96 : Int64).toBitVec = 96#64 from rfl]; exact hm1_in) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 37 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine ops.call_sqr_mont (hstep 38 (by omega)) hZ1c rfl
    (R := RetCell ra sp ⋆ sv ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) Y2 ⋆
      Limbs6At (sp_b + 144#64) loc144_0 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆
      Limbs6At (sp_b + 288#64) loc288_0 ⋆ P_io)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hs1_sp_bv, show (192 : Int64).toBitVec = 192#64 from rfl]; exact sep_mp (by sep_ac) hm1)
    fun Z2 s2 hZ2c hZ2m _ hs2_sp _ _ hs2_df hs2_z hm2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs2_sp_bv : s2.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs2_sp).trans hs1_sp_bv
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm2
  rw [hs1_sp_bv, show (192 : Int64).toBitVec = 192#64 from rfl] at hm2
  refine step_load6_add_l (k := k + 39)
    (hstep 39 (by omega)) (by rw [Nat.add_assoc]; exact hstep 40 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 41 (by omega)) (by rw [Nat.add_assoc]; exact hstep 42 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 43 (by omega)) (by rw [Nat.add_assoc]; exact hstep 44 (by omega))
    (by decide) (x := Y2)
    (R := Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (sp_b + 192#64) Z2 ⋆ RetCell ra sp ⋆ sv ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 144#64) loc144_0 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆
      Limbs6At (sp_b + 288#64) loc288_0 ⋆ P_io)
    (by dsimp only [Reg64s.get64]; rw [hs2_sp_bv, show (96 : Int64).toBitVec = 96#64 from rfl]; exact sep_mp (by sep_ac) hm2) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 45 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine ops.call_sqr_mont (hstep 46 (by omega)) hY2c rfl
    (R := RetCell ra sp ⋆ sv ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
      Limbs6At (sp_b + 192#64) Z2 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆
      Limbs6At (sp_b + 288#64) loc288_0 ⋆ P_io)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hs2_sp_bv, show (96 : Int64).toBitVec = 96#64 from rfl]; exact sep_mp (by sep_ac) hm2)
    fun Y4 s3 hY4c hY4m _ hs3_sp _ _ hs3_df hs3_z hm3 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs3_sp_bv : s3.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs3_sp).trans hs2_sp_bv
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm3
  rw [hs2_sp_bv, show (96 : Int64).toBitVec = 96#64 from rfl] at hm3
  have hs3_z_eq : s3.zmms = z_ptrs := hs3_z.trans (hs2_z.trans hs1_z)
  refine step_movq_xmm_r64 (hstep 47 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hbp_48 : (s3.zmms.get (.xmm .mm3)).take 64 = in_ptr := by rw [hs3_z_eq]; exact hzp3
  have hdi_52 : (s3.zmms.get (.xmm .mm2)).take 64 = out_ptr + 96#64 := by rw [hs3_z_eq]; exact hzp2
  have hm3_yl0 : s3.dmem =⋆ Word64At (in_ptr + 48#64) raw1.Y.l0 ⋆
      (Word64At (in_ptr + 48#64 + 8#64) raw1.Y.l1 ⋆ Word64At (in_ptr + 48#64 + 16#64) raw1.Y.l2 ⋆
       Word64At (in_ptr + 48#64 + 24#64) raw1.Y.l3 ⋆ Word64At (in_ptr + 48#64 + 32#64) raw1.Y.l4 ⋆
       Word64At (in_ptr + 48#64 + 40#64) raw1.Y.l5 ⋆
       Limbs6At in_ptr raw1.X ⋆ Limbs6At (in_ptr + 96#64) raw1.Z ⋆ R_in ⋆
       Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
       Limbs6At (sp_b + 96#64) Y4 ⋆ RetCell ra sp ⋆ sv ⋆ LONE_montAt llone.toBitVec ⋆
       Limbs6At (sp_b + 144#64) loc144_0 ⋆ Limbs6At (sp_b + 192#64) Z2 ⋆
       Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) loc288_0) := by
    have h1 := sep_lift_right
      (R := Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
        Limbs6At (sp_b + 96#64) Y4 ⋆ RetCell ra sp ⋆ sv ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At (sp_b + 144#64) loc144_0 ⋆ Limbs6At (sp_b + 192#64) Z2 ⋆
        Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) loc288_0)
      hp_in (sep_mp (by sep_ac) hm3)
    dsimp only [JacAt] at h1
    have h2 : s3.dmem =⋆ Limbs6At (in_ptr + 48#64) raw1.Y ⋆
        (Limbs6At in_ptr raw1.X ⋆ Limbs6At (in_ptr + 96#64) raw1.Z ⋆ R_in ⋆
         Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
         Limbs6At (sp_b + 96#64) Y4 ⋆ RetCell ra sp ⋆ sv ⋆ LONE_montAt llone.toBitVec ⋆
         Limbs6At (sp_b + 144#64) loc144_0 ⋆ Limbs6At (sp_b + 192#64) Z2 ⋆
         Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) loc288_0) :=
      sep_mp (by sep_ac) h1
    rw [Limbs6At] at h2; exact sep_mp (by sep_ac) h2
  refine step_mov_rm (hstep 48 (by omega)) (val := raw1.Y.l0)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hbp_48, show (48 : Int64).toBitVec = 48#64 from rfl]; exact hm3_yl0) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 49 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 50 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movq_xmm_r64 (hstep 51 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hbp1_49 : ((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).get64 .rbp = in_ptr := by
    rw [get64_set64_ne _ hnbp, get64_set64_self, hbp_48]
  have hsp_52 (v0 v1 v2 v3 : BitVec 64) :
      (((((s3.regs.set64 .rbp v0).set64 v.mulArgReg raw1.Y.l0).set64 .rsi v1).set64 .rbp v2).set64 .rdi v3).rsp = s3.regs.rsp := by
    apply UInt64.eq_of_toBitVec_eq
    change (((((s3.regs.set64 .rbp v0).set64 v.mulArgReg raw1.Y.l0).set64 .rsi v1).set64 .rbp v2).set64 .rdi v3).get64 .rsp = s3.regs.rsp.toBitVec
    rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
        get64_set64_ne _ hnsp, get64_set64_ne _ (by decide)]; rfl
  have hsi_52 : (((((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).set64 .rsi
      (((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).get64 .rbp + (96 : Int64).toBitVec)).set64 .rbp
      ((((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).set64 .rsi
        (((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).get64 .rbp + (96 : Int64).toBitVec)).get64 .rbp +
        (48 : Int64).toBitVec)).set64 .rdi ((s3.zmms.get (.xmm .mm2)).take 64)).rsi.toBitVec = in_ptr + 96#64 := by
    change (((((s3.regs.set64 .rbp _).set64 v.mulArgReg raw1.Y.l0).set64 .rsi _).set64 .rbp _).set64 .rdi _).get64 .rsi = in_ptr + 96#64
    rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_self, hbp1_49]; rfl
  have hbp_52 : (((((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).set64 .rsi
      (((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).get64 .rbp + (96 : Int64).toBitVec)).set64 .rbp
      ((((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).set64 .rsi
        (((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).get64 .rbp + (96 : Int64).toBitVec)).get64 .rbp +
        (48 : Int64).toBitVec)).set64 .rdi ((s3.zmms.get (.xmm .mm2)).take 64)).rbp.toBitVec = in_ptr + 48#64 := by
    change (((((s3.regs.set64 .rbp _).set64 v.mulArgReg raw1.Y.l0).set64 .rsi _).set64 .rbp _).set64 .rdi _).get64 .rbp = in_ptr + 48#64
    rw [get64_set64_ne _ (by decide), get64_set64_self, get64_set64_ne _ (by decide), hbp1_49]; rfl
  have hdi_52' : (((((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).set64 .rsi
      (((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).get64 .rbp + (96 : Int64).toBitVec)).set64 .rbp
      ((((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).set64 .rsi
        (((s3.regs.set64 .rbp ((s3.zmms.get (.xmm .mm3)).take 64)).set64 v.mulArgReg raw1.Y.l0).get64 .rbp + (96 : Int64).toBitVec)).get64 .rbp +
        (48 : Int64).toBitVec)).set64 .rdi ((s3.zmms.get (.xmm .mm2)).take 64)).rdi.toBitVec = out_ptr + 96#64 := by
    change (((((s3.regs.set64 .rbp _).set64 v.mulArgReg raw1.Y.l0).set64 .rsi _).set64 .rbp _).set64 .rdi _).get64 .rdi = out_ptr + 96#64
    rw [get64_set64_self, hdi_52]
  let S_52 := Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 96#64) Y4 ⋆
              RetCell ra sp ⋆ sv ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
              Limbs6At (sp_b + 192#64) Z2 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆
              Limbs6At (sp_b + 288#64) loc288_0
  refine ops.call_mul_mont (hstep 52 (by omega)) hZ1c hY1c
    (by dsimp only; rw [get64_set64_ne _ hndi.symm, get64_set64_ne _ hnbp.symm,
          get64_set64_ne _ hnsi.symm, get64_set64_self])
    (P := S_52 ⋆ P_io)
    (R_poly := Owned 48 (sp_b + 48#64) ⋆ Limbs6At (sp_b + 96#64) Y4 ⋆
      RetCell ra sp ⋆ sv ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
      Limbs6At (sp_b + 192#64) Z2 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆
      Limbs6At (sp_b + 288#64) loc288_0 ⋆ P_io)
    (R_a := S_52 ⋆ Limbs6At in_ptr raw1.X ⋆ Limbs6At (in_ptr + 48#64) raw1.Y ⋆ R_in)
    (R_b := S_52 ⋆ Limbs6At in_ptr raw1.X ⋆ Limbs6At (in_ptr + 96#64) raw1.Z ⋆ R_in)
    (R_write := S_52 ⋆ Limbs6At out_ptr old.X ⋆ Limbs6At (out_ptr + 48#64) old.Y ⋆ R_out)
    (by dsimp only; rw [hsp_52, hs3_sp_bv]; dsimp only [S_52]; exact sep_mp (by sep_ac) hm3)
    (fun _ h => by dsimp only [S_52] at h; exact sep_mp (by sep_ac) h)
    (fun _ h => by
      have h1 := sep_lift_right hp_in (sep_mp (by sep_ac) h); dsimp only [JacAt] at h1
      dsimp only; rw [hsi_52]; exact sep_mp (by sep_ac) h1)
    (fun _ h => by
      have h1 := sep_lift_right hp_in (sep_mp (by sep_ac) h); dsimp only [JacAt] at h1
      dsimp only; rw [hbp_52]; exact sep_mp (by sep_ac) h1)
    (fun _ h => by
      have h1 := sep_lift_right hp_out (sep_mp (by sep_ac) h); dsimp only [JacAt] at h1
      dsimp only; rw [hdi_52']; exact sep_mp (by sep_ac) h1)
    fun Z3h s4 hZ3hc hZ3hm hZ3h_rl hs4_sp hs4_di _ hs4_df hs4_z hm4 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs4_sp_bv : s4.regs.rsp.toBitVec = sp_b := ((congrArg UInt64.toBitVec hs4_sp).trans (congrArg UInt64.toBitVec (hsp_52 _ _ _ _))).trans hs3_sp_bv
  have hs4_di_bv : s4.regs.rdi.toBitVec = out_ptr + 96#64 := (congrArg UInt64.toBitVec hs4_di).trans hdi_52'
  rw [hsp_52, hs3_sp_bv, hdi_52'] at hm4
  refine ops.call_mul_by_2 (hstep 53 (by omega)) hZ3hc hZ3h_rl
    (R := Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ Limbs6At (sp_b + 96#64) Y4 ⋆
      RetCell ra sp ⋆ sv ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
      Limbs6At (sp_b + 192#64) Z2 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆
      Limbs6At (sp_b + 288#64) loc288_0 ⋆ Limbs6At out_ptr old.X ⋆ Limbs6At (out_ptr + 48#64) old.Y ⋆ R_out)
    (by rw [hs4_sp_bv, hs4_di_bv]; dsimp only [S_52] at hm4; exact sep_mp (by sep_ac) hm4)
    fun Z3 s5 hZ3c hZ3m _ hs5_sp _ _ hs5_df hs5_z hm5 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs5_sp_bv : s5.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs5_sp).trans hs4_sp_bv
  rw [hs4_sp_bv, hs4_di_bv] at hm5
  refine step_load6_add_l (k := k + 54)
    (hstep 54 (by omega)) (by rw [Nat.add_assoc]; exact hstep 55 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 56 (by omega)) (by rw [Nat.add_assoc]; exact hstep 57 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 58 (by omega)) (by rw [Nat.add_assoc]; exact hstep 59 (by omega))
    (by decide) (x := raw1.X)
    (R := Owned 8 (sp_b - 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆
      Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ Limbs6At (sp_b + 96#64) Y4 ⋆
      RetCell ra sp ⋆ sv ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 144#64) loc144_0 ⋆
      Limbs6At (sp_b + 192#64) Z2 ⋆ Limbs6At (sp_b + 288#64) loc288_0 ⋆
      Limbs6At out_ptr old.X ⋆ Limbs6At (out_ptr + 48#64) old.Y ⋆ R_out)
    (by dsimp only [Reg64s.get64]; rw [hs5_sp_bv, show (240 : Int64).toBitVec = 240#64 from rfl]; exact sep_mp (by sep_ac) hm5) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 60 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 61 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine ops.call_add_to (hstep 62 (by omega)) hX1c hZ2c rfl
    (R := Limbs6At (out_ptr + 96#64) Z3 ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
      Limbs6At (sp_b + 96#64) Y4 ⋆ RetCell ra sp ⋆ sv ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) loc288_0 ⋆
      Limbs6At out_ptr old.X ⋆ Limbs6At (out_ptr + 48#64) old.Y ⋆ R_out)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hs5_sp_bv, show (192 : Int64).toBitVec = 192#64 from rfl, show (144 : Int64).toBitVec = 144#64 from rfl]
        exact sep_mp (by sep_ac) hm5)
    fun XpZ2 s6 hXpZ2c hXpZ2m _ hs6_sp _ _ hs6_df hs6_z hm6 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs6_sp_bv : s6.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs6_sp).trans hs5_sp_bv
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm6
  rw [hs5_sp_bv, show (192 : Int64).toBitVec = 192#64 from rfl, show (144 : Int64).toBitVec = 144#64 from rfl] at hm6
  refine step_load6_add_l (k := k + 63)
    (hstep 63 (by omega)) (by rw [Nat.add_assoc]; exact hstep 64 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 65 (by omega)) (by rw [Nat.add_assoc]; exact hstep 66 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 67 (by omega)) (by rw [Nat.add_assoc]; exact hstep 68 (by omega))
    (by decide) (x := raw1.X)
    (R := Owned 8 (sp_b - 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 192#64) Z2 ⋆
      Limbs6At (sp_b + 144#64) XpZ2 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ Owned 48 sp_b ⋆
      Owned 48 (sp_b + 48#64) ⋆ Limbs6At (sp_b + 96#64) Y4 ⋆ RetCell ra sp ⋆ sv ⋆
      LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 288#64) loc288_0 ⋆
      Limbs6At out_ptr old.X ⋆ Limbs6At (out_ptr + 48#64) old.Y ⋆ R_out)
    (by dsimp only [Reg64s.get64]; rw [hs6_sp_bv, show (240 : Int64).toBitVec = 240#64 from rfl]; exact sep_mp (by sep_ac) hm6) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 69 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 70 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine ops.call_sub_from_inplace (hstep 71 (by omega)) hX1c hZ2c rfl rfl
    (R := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 144#64) XpZ2 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆
      Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ Limbs6At (sp_b + 96#64) Y4 ⋆ RetCell ra sp ⋆ sv ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) loc288_0 ⋆
      Limbs6At out_ptr old.X ⋆ Limbs6At (out_ptr + 48#64) old.Y ⋆ R_out)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hs6_sp_bv, show (192 : Int64).toBitVec = 192#64 from rfl]; exact sep_mp (by sep_ac) hm6)
    fun XmZ2 s7 hXmZ2c hXmZ2m _ hs7_sp _ _ hs7_df hs7_z hm7 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs7_sp_bv : s7.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs7_sp).trans hs6_sp_bv
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm7
  rw [hs6_sp_bv, show (192 : Int64).toBitVec = 192#64 from rfl] at hm7
  have hs7_z_eq : s7.zmms = z_ptrs := hs7_z.trans (hs6_z.trans (hs5_z.trans (hs4_z.trans hs3_z_eq)))
  refine step_load6_add_l (k := k + 72)
    (hstep 72 (by omega)) (by rw [Nat.add_assoc]; exact hstep 73 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 74 (by omega)) (by rw [Nat.add_assoc]; exact hstep 75 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 76 (by omega)) (by rw [Nat.add_assoc]; exact hstep 77 (by omega))
    (by decide) (x := Y4)
    (R := Owned 8 (sp_b - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 192#64) XmZ2 ⋆
      LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 144#64) XpZ2 ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆
      Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ RetCell ra sp ⋆ sv ⋆
      Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) loc288_0 ⋆
      Limbs6At out_ptr old.X ⋆ Limbs6At (out_ptr + 48#64) old.Y ⋆ R_out)
    (by dsimp only [Reg64s.get64]; rw [hs7_sp_bv, show (96 : Int64).toBitVec = 96#64 from rfl]; exact sep_mp (by sep_ac) hm7) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movq_xmm_r64 (hstep 78 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hy_79 : (s7.zmms.get (.xmm .mm1)).take 64 = out_ptr + 48#64 := by rw [hs7_z_eq]; exact hzp1
  refine ops.call_sqr_mont (hstep 79 (by omega)) hY4c rfl
    (R := LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) Y4 ⋆ Limbs6At (sp_b + 144#64) XpZ2 ⋆
      Limbs6At (sp_b + 192#64) XmZ2 ⋆ Limbs6At (sp_b + 240#64) raw1.X ⋆ Limbs6At (sp_b + 288#64) loc288_0 ⋆
      RetCell ra sp ⋆ sv ⋆ Limbs6At out_ptr old.X ⋆ Limbs6At (out_ptr + 96#64) Z3 ⋆ R_out)
    (by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hs7_sp_bv, hy_79]; exact sep_mp (by sep_ac) hm7)
    fun Y16 s8 hY16c hY16m hY16_rl hs8_sp hs8_di _ hs8_df hs8_z hm8 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs8_sp_bv : s8.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs8_sp).trans hs7_sp_bv
  have hs8_di_bv : s8.regs.rdi.toBitVec = out_ptr + 48#64 := (congrArg UInt64.toBitVec hs8_di).trans hy_79
  dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hm8; rw [hs7_sp_bv, hy_79] at hm8
  have hs8_z_eq : s8.zmms = z_ptrs := hs8_z.trans hs7_z_eq
  have hdf8 : s8.df = false :=
    hs8_df.trans (hs7_df.trans (hs6_df.trans (hs5_df.trans (hs4_df.trans
      (hs3_df.trans (hs2_df.trans (hs1_df.trans hdf)))))))
  exact point_double_phase2 hk ops ⟨hnsp, hnsi, hnbp, hndi⟩ hrep1
    hY4c hXpZ2c hXmZ2c hY16c hZ3c
    (by rw [hY4m, hY2m]) (by rw [hXpZ2m, hZ2m]) (by rw [hXmZ2m, hZ2m]) hY16m
    (by rw [hZ3m, hZ3hm]; ring)
    hY16_rl hs8_sp_bv hs8_di_bv hdf8
    (by rw [hs8_z_eq]; exact hzp0) (by rw [hs8_z_eq]; exact hzp1)
    (sep_mp (by dsimp only [sv, sp, sp_b]; sep_ac) hm8)

private theorem point_double_core {prog : Program} [WellFormedLayout prog] [Fact p.Prime] {k : Nat}
    {v : FieldVariant} {l0 l1 l2 l3 : Label} {lpoly llone ra : Int64}
    (hk : (pointDoubleProg v l0 l1 l2 l3).IsInfixAt prog k)
    (ops : FieldOps (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    {t : MachineData} {raw1 old : RawJacobianPoint} {P : JacobianPoint}
    {P_io R_in R_out : DataMem → Prop}
    (hrep1 : JacobianRep raw1 P)
    (haligned : EntryAligned t) (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 400 t.regs.rsp.toBitVec ⋆ (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ P_io)))
    (hp_in  : ∀ m0, P_io m0 → m0 =⋆ JacAt t.regs.rsi.toBitVec raw1 ⋆ R_in)
    (hp_out : ∀ m0, P_io m0 → m0 =⋆ JacAt t.regs.rdi.toBitVec old ⋆ R_out) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : RawJacobianPoint,
          JacobianRep res (P + P) ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.df = false ∧
          SysV.SavedRegs t st.data ∧
          st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
            (Reserve 400 t.regs.rsp.toBitVec ⋆
              (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
                JacAt t.regs.rdi.toBitVec res ⋆ R_out)))
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  let sp := t.regs.rsp.toBitVec
  let sp_b := sp - 392#64
  have hstep := pointDoubleProg_get hk
  rw [reserve400_eq sp] at hmem
  rw [show k = k + 0 from rfl]
  refine step_label (hstep 0 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_push6_callee_saved (pointDoubleProg_push6 hk)
    (R := RetCell ra sp ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
      Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
      Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 8 (sp_b + 336#64) ⋆
      LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ P_io)
    (sep_mp (by dsimp only [sp, sp_b]; sep_ac) hmem) fun m_p hm_p => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sub_ri (hstep 7 (by omega)) ?_; intro _
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_label (hstep 8 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hsp_sub : (t.regs.set64 .rsp (t.regs.rsp.toBitVec - 48#64)).get64 .rsp - (344 : Int64).toBitVec = sp_b := by
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, sp_b, sp]
    rw [show (344 : Int64).toBitVec = 344#64 from rfl, BitVec.sub_sub]; rfl
  have halign_b : sp_b.toNat % 16 = 0 := aligned16_of_sub (n := 392) haligned (by decide) (by decide)
  refine eventually_weaken _ _ _ _ ?_
    (point_double_shortcut_core hk ops hv hrep1 (t0 := t) (ra := ra) (old := old)
      (P_io := Owned 8 (sp_b + 336#64) ⋆ P_io)
      (R_in := Owned 8 (sp_b + 336#64) ⋆ R_in)
      (R_out := Owned 8 (sp_b + 336#64) ⋆ R_out)
      (by dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; exact hsp_sub)
      halign_b hdf
      (sep_mp (by dsimp only [sp, sp_b]; sep_ac) hm_p)
      (fun _ h => by
        dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]
        exact sep_mp (by sep_ac) (sep_lift_right hp_in (sep_mp (by sep_ac) h)))
      (fun _ h => by
        dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]
        exact sep_mp (by sep_ac) (sep_lift_right hp_out (sep_mp (by sep_ac) h))))
  rintro st ⟨hpc', res, hrep', hrsp', hdf', hsaved', hm'⟩
  refine ⟨hpc', res, hrep', hrsp', hdf', hsaved', ?_⟩
  rw [reserve400_eq sp]
  dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec] at hm'
  exact sep_mp (by dsimp only [sp, sp_b]; sep_ac) hm'

theorem ecp_nistz384_point_double_nohw_spec {prog : Program} [WellFormedLayout prog] [Fact p.Prime]
    {k k_m2 k_add k_sf k_sub k_mul k_sqr : Nat}
    (hk     : AsmE.point_double_nohw.IsInfixAt prog k)
    (hk_m2  : Asm.mul_by_2q.IsInfixAt prog k_m2)
    (hk_add : Asm.add_toq.IsInfixAt prog k_add)
    (hk_sf  : Asm.sub_fromq.IsInfixAt prog k_sf)
    (hk_sub : Asm.subq.IsInfixAt prog k_sub)
    (hk_mul : AsmB.mul_montq.IsInfixAt prog k_mul)
    (hk_sqr : AsmB.sqr_montq.IsInfixAt prog k_sqr)
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (lpoly llone ra : Int64)
    (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "ecp_nistz384_point_double_nohw" ra
      (fun t => JacobianRep raw1 P ∧
        SysV.Call 400 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 400 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hrep1, halign, hdf, hmem⟩
  let ops := fieldOpsNohw hk_m2 hk_add hk_sf hk_sub hk_mul hk_sqr hlpoly hllone
  refine eventually_weaken _ _ _ _ ?_
    (point_double_core (pointDoubleProg_nohw_eq.symm ▸ hk) ops validMulReg_nohw
      hrep1 halign hdf (sep_mp (by sep_ac) hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in := JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_out := JacAt t.regs.rsi.toBitVec raw1 ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h) (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_point_double_nohw_inplace_spec {prog : Program} [WellFormedLayout prog] [Fact p.Prime]
    {k k_m2 k_add k_sf k_sub k_mul k_sqr : Nat}
    (hk     : AsmE.point_double_nohw.IsInfixAt prog k)
    (hk_m2  : Asm.mul_by_2q.IsInfixAt prog k_m2)
    (hk_add : Asm.add_toq.IsInfixAt prog k_add)
    (hk_sf  : Asm.sub_fromq.IsInfixAt prog k_sf)
    (hk_sub : Asm.subq.IsInfixAt prog k_sub)
    (hk_mul : AsmB.mul_montq.IsInfixAt prog k_mul)
    (hk_sqr : AsmB.sqr_montq.IsInfixAt prog k_sqr)
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (lpoly llone ra : Int64)
    (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "ecp_nistz384_point_double_nohw" ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 400 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 400 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hrep1, heq, halign, hdf, hmem⟩
  let ops := fieldOpsNohw hk_m2 hk_add hk_sf hk_sub hk_mul hk_sqr hlpoly hllone
  refine eventually_weaken _ _ _ _ ?_
    (point_double_core (pointDoubleProg_nohw_eq.symm ▸ hk) ops validMulReg_nohw
      hrep1 halign hdf (sep_mp (by sep_ac) hmem)
      (P_io := JacAt t.regs.rdi.toBitVec raw1 ⋆ R)
      (R_in := R) (R_out := R)
      (fun _ h => by rw [← heq]; exact h) (fun _ h => h))
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_point_double_adx_spec {prog : Program} [WellFormedLayout prog] [Fact p.Prime]
    {k k_m2 k_add k_sf k_sub k_mul k_sqr : Nat}
    (hk     : AsmE.point_double_adx.IsInfixAt prog k)
    (hk_m2  : Asm.mul_by_2x.IsInfixAt prog k_m2)
    (hk_add : Asm.add_tox.IsInfixAt prog k_add)
    (hk_sf  : Asm.sub_fromx.IsInfixAt prog k_sf)
    (hk_sub : Asm.subx.IsInfixAt prog k_sub)
    (hk_mul : AsmB.mul_montx.IsInfixAt prog k_mul)
    (hk_sqr : AsmB.sqr_montx.IsInfixAt prog k_sqr)
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (lpoly llone ra : Int64)
    (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "ecp_nistz384_point_double_adx" ra
      (fun t => JacobianRep raw1 P ∧
        SysV.Call 400 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 400 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hrep1, halign, hdf, hmem⟩
  let ops := fieldOpsAdx hk_m2 hk_add hk_sf hk_sub hk_mul hk_sqr hlpoly hllone
  refine eventually_weaken _ _ _ _ ?_
    (point_double_core (pointDoubleProg_adx_eq.symm ▸ hk) ops validMulReg_adx
      hrep1 halign hdf (sep_mp (by sep_ac) hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in := JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_out := JacAt t.regs.rsi.toBitVec raw1 ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h) (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_point_double_adx_inplace_spec {prog : Program} [WellFormedLayout prog] [Fact p.Prime]
    {k k_m2 k_add k_sf k_sub k_mul k_sqr : Nat}
    (hk     : AsmE.point_double_adx.IsInfixAt prog k)
    (hk_m2  : Asm.mul_by_2x.IsInfixAt prog k_m2)
    (hk_add : Asm.add_tox.IsInfixAt prog k_add)
    (hk_sf  : Asm.sub_fromx.IsInfixAt prog k_sf)
    (hk_sub : Asm.subx.IsInfixAt prog k_sub)
    (hk_mul : AsmB.mul_montx.IsInfixAt prog k_mul)
    (hk_sqr : AsmB.sqr_montx.IsInfixAt prog k_sqr)
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (lpoly llone ra : Int64)
    (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "ecp_nistz384_point_double_adx" ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 400 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 400 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hrep1, heq, halign, hdf, hmem⟩
  let ops := fieldOpsAdx hk_m2 hk_add hk_sf hk_sub hk_mul hk_sqr hlpoly hllone
  refine eventually_weaken _ _ _ _ ?_
    (point_double_core (pointDoubleProg_adx_eq.symm ▸ hk) ops validMulReg_adx
      hrep1 halign hdf (sep_mp (by sep_ac) hmem)
      (P_io := JacAt t.regs.rdi.toBitVec raw1 ⋆ R)
      (R_in := R) (R_out := R)
      (fun _ h => by rw [← heq]; exact h) (fun _ h => h))
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

end P384.PointDouble
