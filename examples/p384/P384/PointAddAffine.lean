import P384.PointDouble

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.AvxRules
open P384.PointCommon
open P384.PointDouble

namespace P384.PointAddAffine

theorem bv128_or_eq_zero_iff {w : Nat} (a b : BitVec w) :
    (a ||| b = 0#w) ↔ (a = 0#w ∧ b = 0#w) := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hb := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp [hb.1]
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hb := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp [hb.2]
  · rintro ⟨rfl, rfl⟩
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp

theorem aff_or_w128_eq_zero_iff (x y : Limbs6) :
    (((((x.l1 ++ x.l0) ||| (x.l3 ++ x.l2)) ||| (x.l5 ++ x.l4)) |||
      (y.l1 ++ y.l0)) ||| (y.l3 ++ y.l2)) ||| (y.l5 ++ y.l4) = 0#128 ↔
      (x = .zero ∧ y = .zero) := by
  rw [← EccAlgebra.limbs6_or_w128_eq_zero_iff x, ← EccAlgebra.limbs6_or_w128_eq_zero_iff y]
  generalize ((x.l1 ++ x.l0) ||| (x.l3 ++ x.l2)) ||| (x.l5 ++ x.l4) = X
  rw [bv128_or_eq_zero_iff, bv128_or_eq_zero_iff, bv128_or_eq_zero_iff,
      bv128_or_eq_zero_iff, bv128_or_eq_zero_iff]
  exact ⟨fun ⟨⟨⟨hX, hy0⟩, hy1⟩, hy2⟩ => ⟨hX, ⟨hy0, hy1⟩, hy2⟩,
         fun ⟨hX, ⟨hy0, hy1⟩, hy2⟩ => ⟨⟨⟨hX, hy0⟩, hy1⟩, hy2⟩⟩

theorem step_copy48_u_to_a_ro {prog : Program} [WellFormedLayout prog] {k : Nat} {src : Reg64} {so db doff : Int64}
    (h0 : prog[k + 0]? = some (.instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm0)) (.mem ⟨some (.reg src), none, .int64 so⟩)))))
    (h1 : prog[k + 1]? = some (.instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm1)) (.mem ⟨some (.reg src), none, .int64 (so + 16)⟩)))))
    (h2 : prog[k + 2]? = some (.instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm2)) (.mem ⟨some (.reg src), none, .int64 (so + 32)⟩)))))
    (h3 : prog[k + 3]? = some (.instr (.avx .W64 .W128 (.movdqa (.mem ⟨some (.reg .rsp), none, .add (.int64 db) (.int64 doff)⟩) (.avx (.xmm .mm0))))))
    (h4 : prog[k + 4]? = some (.instr (.avx .W64 .W128 (.movdqa (.mem ⟨some (.reg .rsp), none, .add (.int64 db) (.int64 (doff + 16))⟩) (.avx (.xmm .mm1))))))
    (h5 : prog[k + 5]? = some (.instr (.avx .W64 .W128 (.movdqa (.mem ⟨some (.reg .rsp), none, .add (.int64 db) (.int64 (doff + 32))⟩) (.avx (.xmm .mm2))))))
    {s : MachineData} {x old : Limbs6} {P_io R_src R : DataMem → Prop} {post : @Post MachineState}
    (halign : (s.regs.rsp.toBitVec + (db + doff).toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Limbs6At (s.regs.rsp.toBitVec + (db + doff).toBitVec) old ⋆ P_io ⋆ R)
    (hp_src : ∀ m0, P_io m0 → m0 =⋆ Limbs6At (s.regs.get64 src + so.toBitVec) x ⋆ R_src)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Limbs6At (s.regs.rsp.toBitVec + (db + doff).toBitVec) x ⋆ P_io ⋆ R) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with
            zmms := ((s.zmms.setLegacy (.xmm .mm0) (x.l1 ++ x.l0)).setLegacy
              (.xmm .mm1) (x.l3 ++ x.l2)).setLegacy (.xmm .mm2) (x.l5 ++ x.l4),
            dmem := m' },
         prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let sa := s.regs.get64 src + so.toBitVec
  let da := s.regs.rsp.toBitVec + (db + doff).toBitVec
  have hsa16 : s.regs.get64 src + (so + 16).toBitVec = sa + 16#64 := by
    simp only [sa, Int64.toBitVec_add, BitVec.add_assoc]; rfl
  have hsa32 : s.regs.get64 src + (so + 32).toBitVec = sa + 32#64 := by
    simp only [sa, Int64.toBitVec_add, BitVec.add_assoc]; rfl
  have hda16 : s.regs.rsp.toBitVec + (db + (doff + 16)).toBitVec = da + 16#64 := by
    simp only [da, Int64.toBitVec_add, BitVec.add_assoc]; rfl
  have hda32 : s.regs.rsp.toBitVec + (db + (doff + 32)).toBitVec = da + 32#64 := by
    simp only [da, Int64.toBitVec_add, BitVec.add_assoc]; rfl
  have hm_src : s.dmem =⋆ Word128At sa (x.l1 ++ x.l0) ⋆ Word128At (sa + 16#64) (x.l3 ++ x.l2) ⋆
      Word128At (sa + 32#64) (x.l5 ++ x.l4) ⋆ (R_src ⋆ Limbs6At da old ⋆ R) := by
    have h1 := sep_lift_right (R := Limbs6At da old ⋆ R) hp_src (sep_mp (by dsimp only [da]; sep_ac) hmem)
    rw [limbs6At_eq_word128x3 sa x] at h1
    exact sep_mp (by sep_ac) h1
  refine step_movdqu_rm h0 (val := x.l1 ++ x.l0)
    (R := Word128At (sa + 16#64) (x.l3 ++ x.l2) ⋆ Word128At (sa + 32#64) (x.l5 ++ x.l4) ⋆
      (R_src ⋆ Limbs6At da old ⋆ R))
    (sep_mp (by sep_ac) hm_src) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_rm h1 (val := x.l3 ++ x.l2)
    (R := Word128At sa (x.l1 ++ x.l0) ⋆ Word128At (sa + 32#64) (x.l5 ++ x.l4) ⋆
      (R_src ⋆ Limbs6At da old ⋆ R))
    (by dsimp only; rw [hsa16]; exact sep_mp (by sep_ac) hm_src) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_rm h2 (val := x.l5 ++ x.l4)
    (R := Word128At sa (x.l1 ++ x.l0) ⋆ Word128At (sa + 16#64) (x.l3 ++ x.l2) ⋆
      (R_src ⋆ Limbs6At da old ⋆ R))
    (by dsimp only; rw [hsa32]; exact sep_mp (by sep_ac) hm_src) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [limbs6At_eq_word128x3 da old] at hmem
  have hz0 : (((s.zmms.setLegacy (.xmm .mm0) (x.l1 ++ x.l0)).setLegacy
      (.xmm .mm1) (x.l3 ++ x.l2)).setLegacy (.xmm .mm2) (x.l5 ++ x.l4)).get (.xmm .mm0) =
      x.l1 ++ x.l0 := by
    rw [get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_self]
  have hz1 : (((s.zmms.setLegacy (.xmm .mm0) (x.l1 ++ x.l0)).setLegacy
      (.xmm .mm1) (x.l3 ++ x.l2)).setLegacy (.xmm .mm2) (x.l5 ++ x.l4)).get (.xmm .mm1) =
      x.l3 ++ x.l2 := by
    rw [get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_self]
  have hz2 : (((s.zmms.setLegacy (.xmm .mm0) (x.l1 ++ x.l0)).setLegacy
      (.xmm .mm1) (x.l3 ++ x.l2)).setLegacy (.xmm .mm2) (x.l5 ++ x.l4)).get (.xmm .mm2) =
      x.l5 ++ x.l4 := get_xmm_setLegacy_self _ _ _
  refine step_movdqa_mr_add h3 (old := old.l1 ++ old.l0)
    (R := Word128At (da + 16#64) (old.l3 ++ old.l2) ⋆ Word128At (da + 32#64) (old.l5 ++ old.l4) ⋆ P_io ⋆ R)
    halign (by dsimp only [Reg64s.get64, da]; exact sep_mp (by sep_ac) hmem) fun m0 hm0 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm0 ⊢
  rw [hz0] at hm0
  refine step_movdqa_mr_add h4 (old := old.l3 ++ old.l2)
    (R := Word128At da (x.l1 ++ x.l0) ⋆ Word128At (da + 32#64) (old.l5 ++ old.l4) ⋆ P_io ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hda16]; exact aligned16_add halign (by decide))
    (by dsimp only [Reg64s.get64]; rw [hda16]; exact sep_mp (by dsimp only [da]; sep_ac) hm0) fun m1 hm1 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm1 ⊢
  rw [hda16, hz1] at hm1
  refine step_movdqa_mr_add h5 (old := old.l5 ++ old.l4)
    (R := Word128At da (x.l1 ++ x.l0) ⋆ Word128At (da + 16#64) (x.l3 ++ x.l2) ⋆ P_io ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hda32]; exact aligned16_add halign (by decide))
    (by dsimp only [Reg64s.get64]; rw [hda32]; exact sep_mp (by dsimp only [da]; sep_ac) hm1) fun m2 hm2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd, Reg64s.get64] at hm2 ⊢
  rw [hda32, hz2] at hm2
  refine hk m2 ?_
  rw [limbs6At_eq_word128x3 da x]
  exact sep_mp (by dsimp only [da]; sep_ac) hm2

theorem step_load_sqr_stack_out {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {lpoly llone : Int64}
    {oa od : Int64} {oabv odbv : BitVec 64}
    (ops : AffineFieldOps (prog := prog) v lpoly llone)
    (hoa : oa.toBitVec = oabv) (hod : od.toBitVec = odbv)
    (h0 : prog[k + 0]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .add (.int64 0)  (.int64 oa)⟩))))))
    (h1 : prog[k + 1]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .add (.int64 8)  (.int64 oa)⟩))))))
    (h2 : prog[k + 2]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8  .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .add (.int64 16) (.int64 oa)⟩))))))
    (h3 : prog[k + 3]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9  .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .add (.int64 24) (.int64 oa)⟩))))))
    (h4 : prog[k + 4]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .add (.int64 32) (.int64 oa)⟩))))))
    (h5 : prog[k + 5]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .add (.int64 40) (.int64 oa)⟩))))))
    (h6 : prog[k + 6]? = some (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) ⟨some (.reg .rsp), none, .int64 od⟩))))
    (h7 : prog[k + 7]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))))
    {s : MachineData} {a old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (ha : a.Canonical)
    (hmem : s.dmem =⋆
      Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ Owned 48 s.regs.rsp.toBitVec ⋆
      Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (s.regs.rsp.toBitVec + oabv) a ⋆
      Limbs6At (s.regs.rsp.toBitVec + odbv) old ⋆ R)
    (hk : ∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont * a.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆
        Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ Owned 48 s.regs.rsp.toBitVec ⋆
        Owned 48 (s.regs.rsp.toBitVec + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
        Limbs6At (s.regs.rsp.toBitVec + oabv) a ⋆
        Limbs6At (s.regs.rsp.toBitVec + odbv) res ⋆ R) →
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 8)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let sp := s.regs.rsp.toBitVec
  refine step_load6_add_l h0 h1 h2 h3 h4 h5 (by decide) (x := a)
    (R := Owned 8 (sp - 8#64) ⋆ Owned 48 sp ⋆ Owned 48 (sp + 48#64) ⋆
      LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + odbv) old ⋆ R)
    (by dsimp only [Reg64s.get64]; rw [hoa]; exact sep_mp (by dsimp only [sp]; sep_ac) hmem) ?_
  refine step_lea_disp h6 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have h1' : ∀ (g1 : Reg64s),
      g1 = (((((s.regs.set64 .r14 a.l0).set64 .r15 a.l1).set64 .r8 a.l2).set64 .r9 a.l3).set64 .r10 a.l4).set64 .r11 a.l5 →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := g1.set64 .rdi (g1.get64 .rsp + od.toBitVec) }, prog.toExecutable.addrOf (k + 7)⟩ := by
    intro g1 hg1
    have hg1_sp : g1.get64 .rsp = sp := by
      rw [hg1, get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
          get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide)]; rfl
    have hg1_rsp : g1.rsp = s.regs.rsp := UInt64.eq_of_toBitVec_eq hg1_sp
    have hg1_rl : RegLimbs g1 = a := by rw [hg1]; exact regLimbs_set6 s.regs a
    have h2_sp : (g1.set64 .rdi (g1.get64 .rsp + od.toBitVec)).rsp = s.regs.rsp := hg1_rsp
    have h2_di : (g1.set64 .rdi (g1.get64 .rsp + od.toBitVec)).rdi.toBitVec = sp + odbv := by
      change (g1.set64 .rdi (g1.get64 .rsp + od.toBitVec)).get64 .rdi = sp + odbv
      rw [get64_set64_self, hg1_sp, hod]
    have h2_rl : RegLimbs (g1.set64 .rdi (g1.get64 .rsp + od.toBitVec)) = a := by
      change RegLimbs g1 = a; exact hg1_rl
    refine ops.call_sqr_mont h7 ha h2_rl
      (R := Limbs6At (sp + oabv) a ⋆ R)
      (by dsimp only; rw [h2_sp, h2_di]; exact sep_mp (by dsimp only [sp]; sep_ac) hmem)
      fun res st hrc hrm hrl hrsp' _ _ hdf' hzmms' hm' => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    dsimp only at hm'; rw [h2_sp, h2_di] at hm'
    exact hk res st hrc hrm hrl (hrsp'.trans h2_sp) hdf' hzmms' (sep_mp (by dsimp only [sp]; sep_ac) hm')
  exact h1' _ rfl

theorem step_sub_from_stack_out {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {lpoly llone : Int64}
    {ob od : Int64} {obbv odbv : BitVec 64}
    (ops : AffineFieldOps (prog := prog) v lpoly llone)
    (hob : ob.toBitVec = obbv) (hod : od.toBitVec = odbv)
    (h0 : prog[k + 0]? = some (.instr (.regular .W64 .W64 (.lea (.low .rbp .W64) ⟨some (.reg .rsp), none, .int64 ob⟩))))
    (h1 : prog[k + 1]? = some (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) ⟨some (.reg .rsp), none, .int64 od⟩))))
    (h2 : prog[k + 2]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))))
    {s : MachineData} {a b old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (ha : a.Canonical) (hb : b.Canonical) (hreg : RegLimbs s.regs = a)
    (hmem : s.dmem =⋆
      Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (s.regs.rsp.toBitVec + obbv) b ⋆
      Limbs6At (s.regs.rsp.toBitVec + odbv) old ⋆ R)
    (hk : ∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont - b.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆
        Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At (s.regs.rsp.toBitVec + obbv) b ⋆
        Limbs6At (s.regs.rsp.toBitVec + odbv) res ⋆ R) →
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 3)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  refine step_lea_disp h0 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp h1 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine ops.call_sub_from h2 ha hb hreg (R := R)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hob, hod]; exact hmem)
    fun res st hrc hrm hrl hrsp' _ _ hdf' hzmms' hm' => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm'
  rw [hob, hod] at hm'
  exact hk res st hrc hrm hrl hrsp' hdf' hzmms' hm'

theorem step_sub_stack_out {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {lpoly llone : Int64}
    {oa od : Int64} {oabv odbv : BitVec 64}
    (ops : AffineFieldOps (prog := prog) v lpoly llone)
    (hoa : oa.toBitVec = oabv) (hod : od.toBitVec = odbv)
    (h0 : prog[k + 0]? = some (.instr (.regular .W64 .W64 (.lea (.low .rbp .W64) ⟨some (.reg .rsp), none, .int64 oa⟩))))
    (h1 : prog[k + 1]? = some (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) ⟨some (.reg .rsp), none, .int64 od⟩))))
    (h2 : prog[k + 2]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSub) .after_current_instruction))))))
    {s : MachineData} {a b old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (ha : a.Canonical) (hb : b.Canonical) (hreg : RegLimbs s.regs = b)
    (hmem : s.dmem =⋆
      Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (s.regs.rsp.toBitVec + oabv) a ⋆
      Limbs6At (s.regs.rsp.toBitVec + odbv) old ⋆ R)
    (hk : ∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont - b.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆
        Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At (s.regs.rsp.toBitVec + oabv) a ⋆
        Limbs6At (s.regs.rsp.toBitVec + odbv) res ⋆ R) →
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 3)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  refine step_lea_disp h0 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp h1 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine ops.call_sub h2 ha hb hreg (R := R)
    (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hoa, hod]; exact hmem)
    fun res st hrc hrm hrl hrsp' _ _ hdf' hzmms' hm' => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm'
  rw [hoa, hod] at hm'
  exact hk res st hrc hrm hrl hrsp' hdf' hzmms' hm'

theorem owned48_to_limbs6_5 {m : DataMem} {a1 a2 a3 a4 a5 : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Owned 48 a1 ⋆ Owned 48 a2 ⋆ Owned 48 a3 ⋆ Owned 48 a4 ⋆ Owned 48 a5 ⋆ R) :
    ∃ x1 x2 x3 x4 x5 : Limbs6,
      m =⋆ Limbs6At a1 x1 ⋆ Limbs6At a2 x2 ⋆ Limbs6At a3 x3 ⋆ Limbs6At a4 x4 ⋆ Limbs6At a5 x5 ⋆ R := by
  rcases owned48_to_limbs6 (a := a1) (R := Owned 48 a2 ⋆ Owned 48 a3 ⋆ Owned 48 a4 ⋆ Owned 48 a5 ⋆ R)
    (sep_mp (by sep_ac) h) with ⟨x1, h1⟩
  rcases owned48_to_limbs6 (a := a2) (R := Limbs6At a1 x1 ⋆ Owned 48 a3 ⋆ Owned 48 a4 ⋆ Owned 48 a5 ⋆ R)
    (sep_mp (by sep_ac) h1) with ⟨x2, h2⟩
  rcases owned48_to_limbs6 (a := a3) (R := Limbs6At a1 x1 ⋆ Limbs6At a2 x2 ⋆ Owned 48 a4 ⋆ Owned 48 a5 ⋆ R)
    (sep_mp (by sep_ac) h2) with ⟨x3, h3⟩
  rcases owned48_to_limbs6 (a := a4) (R := Limbs6At a1 x1 ⋆ Limbs6At a2 x2 ⋆ Limbs6At a3 x3 ⋆ Owned 48 a5 ⋆ R)
    (sep_mp (by sep_ac) h3) with ⟨x4, h4⟩
  rcases owned48_to_limbs6 (a := a5) (R := Limbs6At a1 x1 ⋆ Limbs6At a2 x2 ⋆ Limbs6At a3 x3 ⋆ Limbs6At a4 x4 ⋆ R)
    (sep_mp (by sep_ac) h4) with ⟨x5, h5⟩
  exact ⟨x1, x2, x3, x4, x5, sep_mp (by sep_ac) h5⟩

theorem limbs6_to_owned48_5 {m : DataMem} {a1 a2 a3 a4 a5 : BitVec 64}
    {x1 x2 x3 x4 x5 : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a1 x1 ⋆ Limbs6At a2 x2 ⋆ Limbs6At a3 x3 ⋆ Limbs6At a4 x4 ⋆ Limbs6At a5 x5 ⋆ R) :
    m =⋆ Owned 48 a1 ⋆ Owned 48 a2 ⋆ Owned 48 a3 ⋆ Owned 48 a4 ⋆ Owned 48 a5 ⋆ R := by
  have h1 := limbs6_to_owned48 (a := a1) (x := x1)
    (R := Limbs6At a2 x2 ⋆ Limbs6At a3 x3 ⋆ Limbs6At a4 x4 ⋆ Limbs6At a5 x5 ⋆ R) (sep_mp (by sep_ac) h)
  have h2 := limbs6_to_owned48 (a := a2) (x := x2)
    (R := Owned 48 a1 ⋆ Limbs6At a3 x3 ⋆ Limbs6At a4 x4 ⋆ Limbs6At a5 x5 ⋆ R) (sep_mp (by sep_ac) h1)
  have h3 := limbs6_to_owned48 (a := a3) (x := x3)
    (R := Owned 48 a1 ⋆ Owned 48 a2 ⋆ Limbs6At a4 x4 ⋆ Limbs6At a5 x5 ⋆ R) (sep_mp (by sep_ac) h2)
  have h4 := limbs6_to_owned48 (a := a4) (x := x4)
    (R := Owned 48 a1 ⋆ Owned 48 a2 ⋆ Owned 48 a3 ⋆ Limbs6At a5 x5 ⋆ R) (sep_mp (by sep_ac) h3)
  have h5 := limbs6_to_owned48 (a := a5) (x := x5)
    (R := Owned 48 a1 ⋆ Owned 48 a2 ⋆ Owned 48 a3 ⋆ Owned 48 a4 ⋆ R) (sep_mp (by sep_ac) h4)
  exact sep_mp (by sep_ac) h5

private theorem reserve880_eq (sp : BitVec 64) :
    let sp_b := sp - 872#64
    Reserve 880 sp =
      Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
      Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
      Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
      Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
      Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
      Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
      Owned 8 (sp_b + 816#64) ⋆ Owned 48 (sp - 48#64) := by
  dsimp only
  generalize hsp_b : sp - 872#64 = sp_b
  have h1 : sp - 880#64 = sp_b - 8#64 := by rw [← hsp_b, BitVec.sub_sub]; rfl
  have h2 : sp_b - 8#64 + 8#64 = sp_b := BitVec.sub_add_cancel _ _
  have h3 : sp_b + 824#64 = sp - 48#64 := by rw [← hsp_b]; bv_omega
  rw [Reserve, show BitVec.ofNat 64 880 = 880#64 from rfl, h1]
  rw [show (880 : Nat) = 8 + 872 from rfl, Owned.split 8 872 _ (by omega),
      show BitVec.ofNat 64 8 = 8#64 from rfl, h2]
  rw [show (872 : Nat) = 48 + 824 from rfl, Owned.split 48 824 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl]
  rw [show (824 : Nat) = 48 + 776 from rfl, Owned.split 48 776 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 48#64 + 48#64 = sp_b + 96#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (776 : Nat) = 48 + 728 from rfl, Owned.split 48 728 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 96#64 + 48#64 = sp_b + 144#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (728 : Nat) = 48 + 680 from rfl, Owned.split 48 680 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 144#64 + 48#64 = sp_b + 192#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (680 : Nat) = 48 + 632 from rfl, Owned.split 48 632 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 192#64 + 48#64 = sp_b + 240#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (632 : Nat) = 48 + 584 from rfl, Owned.split 48 584 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 240#64 + 48#64 = sp_b + 288#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (584 : Nat) = 48 + 536 from rfl, Owned.split 48 536 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 288#64 + 48#64 = sp_b + 336#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (536 : Nat) = 48 + 488 from rfl, Owned.split 48 488 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 336#64 + 48#64 = sp_b + 384#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (488 : Nat) = 48 + 440 from rfl, Owned.split 48 440 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 384#64 + 48#64 = sp_b + 432#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (440 : Nat) = 48 + 392 from rfl, Owned.split 48 392 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 432#64 + 48#64 = sp_b + 480#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (392 : Nat) = 48 + 344 from rfl, Owned.split 48 344 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 480#64 + 48#64 = sp_b + 528#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (344 : Nat) = 48 + 296 from rfl, Owned.split 48 296 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 528#64 + 48#64 = sp_b + 576#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (296 : Nat) = 48 + 248 from rfl, Owned.split 48 248 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 576#64 + 48#64 = sp_b + 624#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (248 : Nat) = 48 + 200 from rfl, Owned.split 48 200 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 624#64 + 48#64 = sp_b + 672#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (200 : Nat) = 48 + 152 from rfl, Owned.split 48 152 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 672#64 + 48#64 = sp_b + 720#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (152 : Nat) = 48 + 104 from rfl, Owned.split 48 104 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 720#64 + 48#64 = sp_b + 768#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (104 : Nat) = 48 + 56 from rfl, Owned.split 48 56 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 768#64 + 48#64 = sp_b + 816#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (56 : Nat) = 8 + 48 from rfl, Owned.split 8 48 _ (by omega),
      show BitVec.ofNat 64 8 = 8#64 from rfl,
      show sp_b + 816#64 + 8#64 = sp_b + 824#64 by rw [BitVec.add_assoc]; rfl, h3]
  ac_rfl

def pointAddAffineDir (v : FieldVariant) (lblEntry lblBody lblEpi : Label)
    (i : Nat) (d : Directive) : Directive :=
  match i with
  | 0   => .label lblEntry
  | 8   => .label lblBody
  | 70  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))
  | 71  => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.reg (.low .r14 .W64)))))
  | 75  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 78  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))
  | 79  => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 672⟩))))
  | 83  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 84  => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 672⟩))))
  | 88  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 89  => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 768⟩))))
  | 93  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 96  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))
  | 104 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))
  | 112 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))
  | 113 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 288⟩))))
  | 117 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 118 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 576⟩))))
  | 122 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 152 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSub) .after_current_instruction))))
  | 155 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))
  | 158 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSub) .after_current_instruction))))
  | 159 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 624⟩))))
  | 163 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 164 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 240⟩))))
  | 168 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 171 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))
  | 280 => .label lblEpi
  | _   => d

def pointAddAffineProg (v : FieldVariant) (lblEntry lblBody lblEpi : Label) : Program :=
  AsmE.point_add_affine_nohw.zipIdx.map fun (d, i) =>
    pointAddAffineDir v lblEntry lblBody lblEpi i d

theorem pointAddAffineProg_nohw_eq :
    pointAddAffineProg variantNohw
      "ecp_nistz384_point_add_affine_nohw" ".Ladd_affineq_body" ".Ladd_affineq_epilogue" =
    AsmE.point_add_affine_nohw := rfl

theorem pointAddAffineProg_adx_eq :
    pointAddAffineProg variantAdx
      "ecp_nistz384_point_add_affine_adx" ".Ladd_affinex_body" ".Ladd_affinex_epilogue" =
    AsmE.point_add_affine_adx := rfl

private theorem pointAddAffineProg_len (v : FieldVariant) (l0 l1 l2 : Label) :
    (pointAddAffineProg v l0 l1 l2).length = 282 := rfl

private theorem pointAddAffineProg_get {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {l0 l1 l2 : Label}
    (hk : (pointAddAffineProg v l0 l1 l2).IsInfixAt prog k)
    (i : Nat) (hi : i < 282) :
    prog[k + i]? = some (pointAddAffineDir v l0 l1 l2 i (AsmE.point_add_affine_nohw[i]'hi)) := by
  have hlen : (pointAddAffineProg v l0 l1 l2).length = 282 := pointAddAffineProg_len v l0 l1 l2
  have h1 := List.IsInfixAt.getElem?_eq hk (i := i) (by rw [hlen]; exact hi) rfl
  rw [h1]
  simp only [pointAddAffineProg, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]; rfl

private theorem pointAddAffineProg_push6 {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {l0 l1 l2 : Label}
    (hk : (pointAddAffineProg v l0 l1 l2).IsInfixAt prog k) :
    push6CalleeSavedProg.IsInfixAt prog (k + 1) := by
  have hsub : ((pointAddAffineProg v l0 l1 l2).drop 1).take 6 = push6CalleeSavedProg := rfl
  exact isInfixAt_slice (m := 1) (len := 6) (by rw [pointAddAffineProg_len]; omega) hsub hk

private theorem pointAddAffineProg_mul2 {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {l0 l1 l2 : Label}
    (hk : (pointAddAffineProg v l0 l1 l2).IsInfixAt prog k) :
    inlineMulBy2Prog.IsInfixAt prog (k + 123) := by
  have hsub : ((pointAddAffineProg v l0 l1 l2).drop 123).take 27 = inlineMulBy2Prog := rfl
  exact isInfixAt_slice (m := 123) (len := 27) (by rw [pointAddAffineProg_len]; omega) hsub hk

private theorem pointAddAffineProg_rest6 {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {l0 l1 l2 : Label}
    (hk : (pointAddAffineProg v l0 l1 l2).IsInfixAt prog k) :
    (restore6AndRetProg l2).IsInfixAt prog (k + 273) := by
  have hsub : (pointAddAffineProg v l0 l1 l2).drop 273 = restore6AndRetProg l2 := rfl
  exact hsub ▸ isInfixAt_split_drop (m := 273) (by rw [pointAddAffineProg_len]; omega) hk

private theorem point_add_affine_phase2 {prog : Program} [WellFormedLayout prog] [Fact p.Prime] {k : Nat}
    {v : FieldVariant} {l0 l1 l2 : Label} {lpoly llone ra : Int64}
    (hk : (pointAddAffineProg v l0 l1 l2).IsInfixAt prog k)
    (ops : AffineFieldOps (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    {s t0 : MachineData} {raw1 old : RawJacobianPoint} {raw2 : RawAffinePoint}
    {P : JacobianPoint} {Q : AffinePoint}
    {U1H2 S2 H R_v H2 H3 R2 loc432 loc480 Z3 : Limbs6}
    {R_out : DataMem → Prop}
    (hrep1 : JacobianRep raw1 P) (hrep2 : AffineRep raw2 Q)
    (hpre : P = Q.toJacobian → P = 0 ∨ P + P = 0)
    (hlone_align : llone.toBitVec.toNat % 16 = 0)
    (hU1H2c : U1H2.Canonical) (hRc : R_v.Canonical) (hH3c : H3.Canonical)
    (hR2c : R2.Canonical) (hZ3c : Z3.Canonical)
    (hHm : H.toFpMont = raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) - raw1.X.toFpMont)
    (hRm : R_v.toFpMont = raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) - raw1.Y.toFpMont)
    (hH2m : H2.toFpMont = H.toFpMont * H.toFpMont)
    (hH3m : H3.toFpMont = H.toFpMont * H2.toFpMont)
    (hR2m : R2.toFpMont = R_v.toFpMont * R_v.toFpMont)
    (hU1H2m : U1H2.toFpMont = raw1.X.toFpMont * H2.toFpMont)
    (hZ3m : Z3.toFpMont = raw1.Z.toFpMont * H.toFpMont)
    (hreg : RegLimbs s.regs = U1H2)
    (hrsp : s.regs.rsp.toBitVec = t0.regs.rsp.toBitVec - 872#64)
    (halign : (t0.regs.rsp.toBitVec - 872#64).toNat % 16 = 0)
    (hdf : s.df = false)
    (hz0 : (s.zmms.get (.xmm .mm0)).take 64 = t0.regs.rdi.toBitVec)
    (hz5 : s.zmms.get (.xmm .mm5) = if decide (raw1.Z = .zero) then BitVec.allOnes 128 else 0#128)
    (hz4 : s.zmms.get (.xmm .mm4) = if decide (raw2.X = .zero ∧ raw2.Y = .zero) then BitVec.allOnes 128 else 0#128)
    (hmem : s.dmem =⋆
      RetCell ra t0.regs.rsp.toBitVec ⋆
      Saved6At t0.regs.rsp.toBitVec
        t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
        t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆
      Owned 8 ((t0.regs.rsp.toBitVec - 872#64) - 8#64) ⋆
      Owned 48 (t0.regs.rsp.toBitVec - 872#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 872#64) + 48#64) ⋆
      Owned 8 ((t0.regs.rsp.toBitVec - 872#64) + 816#64) ⋆
      LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 96#64) U1H2 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 144#64) S2 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 192#64) H ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 240#64) R_v ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 288#64) H2 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 336#64) H3 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 384#64) R2 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 432#64) loc432 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 480#64) loc480 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 528#64) Z3 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 576#64) raw1.X ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 624#64) raw1.Y ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 672#64) raw1.Z ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 720#64) raw2.X ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 872#64) + 768#64) raw2.Y ⋆
      JacAt t0.regs.rdi.toBitVec old ⋆ R_out) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : RawJacobianPoint,
          JacobianRep res (P + Q.toJacobian) ∧
          st.data.regs.rsp.toBitVec = t0.regs.rsp.toBitVec + 8#64 ∧
          st.data.df = false ∧
          SysV.SavedRegs t0 st.data ∧
          st.data.dmem =⋆ Owned 8 t0.regs.rsp.toBitVec ⋆
            Reserve 880 t0.regs.rsp.toBitVec ⋆
            LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
            JacAt t0.regs.rdi.toBitVec res ⋆ R_out)
      ⟨s, prog.toExecutable.addrOf (k + 123)⟩ := by
  let sp := t0.regs.rsp.toBitVec
  let sp_b := sp - 872#64
  let out_ptr := t0.regs.rdi.toBitVec
  let sv := Saved6At sp t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
              t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec
  let F_base := RetCell ra sp ⋆ sv ⋆ Owned 48 (sp_b + 48#64) ⋆ Owned 8 (sp_b + 816#64) ⋆
                Limbs6At (sp_b + 288#64) H2 ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆
                Limbs6At (sp_b + 672#64) raw1.Z ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆
                Limbs6At (sp_b + 768#64) raw2.Y ⋆ JacAt out_ptr old ⋆ R_out
  have hY1c : raw1.Y.Canonical := hrep1.2.1
  have hstep := pointAddAffineProg_get hk
  refine step_inline_mul_by_2 (pointAddAffineProg_mul2 hk) ops.hlpoly hU1H2c hreg
    (R := Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 96#64) U1H2 ⋆ Limbs6At (sp_b + 144#64) S2 ⋆ Limbs6At (sp_b + 192#64) H ⋆
      Limbs6At (sp_b + 240#64) R_v ⋆ Limbs6At (sp_b + 336#64) H3 ⋆ Limbs6At (sp_b + 384#64) R2 ⋆
      Limbs6At (sp_b + 432#64) loc432 ⋆ Limbs6At (sp_b + 480#64) loc480 ⋆
      Limbs6At (sp_b + 528#64) Z3 ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆ F_base)
    (sep_mp (by dsimp only [F_base, sv, sp, sp_b, out_ptr]; sep_ac) hmem)
    fun twoU1H2 g1 _ h2Uc _ h2Um h2U_rl hg1_sp => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hg1_sp_bv : g1.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hg1_sp).trans hrsp
  refine step_sub_stack_out (k := k + 150) ops (oa := 384) (od := 432) (oabv := 384#64) (odbv := 432#64) rfl rfl
    (hstep 150 (by omega)) (by rw [Nat.add_assoc]; exact hstep 151 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 152 (by omega))
    hR2c h2Uc h2U_rl
    (R := Owned 48 sp_b ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 96#64) U1H2 ⋆
      Limbs6At (sp_b + 144#64) S2 ⋆ Limbs6At (sp_b + 192#64) H ⋆ Limbs6At (sp_b + 240#64) R_v ⋆
      Limbs6At (sp_b + 336#64) H3 ⋆ Limbs6At (sp_b + 480#64) loc480 ⋆
      Limbs6At (sp_b + 528#64) Z3 ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆ F_base)
    (by dsimp only; rw [hg1_sp_bv]; exact sep_mp (by dsimp only [F_base, sv, sp, sp_b, out_ptr]; sep_ac) hmem)
    fun X3t s2 hX3tc hX3tm hX3t_rl hs2_sp hs2_df hs2_z hm2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs2_sp_bv : s2.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs2_sp).trans hg1_sp_bv
  rw [hg1_sp_bv] at hm2
  refine step_sub_from_stack_out (k := k + 153) ops (ob := 336) (od := 432) (obbv := 336#64) (odbv := 432#64) rfl rfl
    (hstep 153 (by omega)) (by rw [Nat.add_assoc]; exact hstep 154 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 155 (by omega))
    hX3tc hH3c hX3t_rl
    (R := Owned 48 sp_b ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 96#64) U1H2 ⋆
      Limbs6At (sp_b + 144#64) S2 ⋆ Limbs6At (sp_b + 192#64) H ⋆ Limbs6At (sp_b + 240#64) R_v ⋆
      Limbs6At (sp_b + 384#64) R2 ⋆ Limbs6At (sp_b + 480#64) loc480 ⋆
      Limbs6At (sp_b + 528#64) Z3 ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆ F_base)
    (by rw [hs2_sp_bv]; exact sep_mp (by sep_ac) hm2)
    fun X3 s3 hX3c hX3m hX3_rl hs3_sp hs3_df hs3_z hm3 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs3_sp_bv : s3.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs3_sp).trans hs2_sp_bv
  rw [hs2_sp_bv] at hm3
  refine step_sub_stack_out (k := k + 156) ops (oa := 96) (od := 192) (oabv := 96#64) (odbv := 192#64) rfl rfl
    (hstep 156 (by omega)) (by rw [Nat.add_assoc]; exact hstep 157 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 158 (by omega))
    hU1H2c hX3c hX3_rl
    (R := Owned 48 sp_b ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 144#64) S2 ⋆
      Limbs6At (sp_b + 240#64) R_v ⋆ Limbs6At (sp_b + 336#64) H3 ⋆ Limbs6At (sp_b + 384#64) R2 ⋆
      Limbs6At (sp_b + 432#64) X3 ⋆ Limbs6At (sp_b + 480#64) loc480 ⋆
      Limbs6At (sp_b + 528#64) Z3 ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆ F_base)
    (by rw [hs3_sp_bv]; exact sep_mp (by sep_ac) hm3)
    fun UmX s4 hUmXc hUmXm _ hs4_sp hs4_df hs4_z hm4 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs4_sp_bv : s4.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs4_sp).trans hs3_sp_bv
  rw [hs3_sp_bv] at hm4
  refine step_mul_mont_stack_out (k := k + 159) ops hv (oa := 336) (ob := 624) (od := 144)
    (oabv := 336#64) (obbv := 624#64) (odbv := 144#64) rfl rfl rfl
    (hstep 159 (by omega)) (by rw [Nat.add_assoc]; exact hstep 160 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 161 (by omega)) (by rw [Nat.add_assoc]; exact hstep 162 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 163 (by omega))
    hH3c hY1c
    (R := LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) U1H2 ⋆ Limbs6At (sp_b + 192#64) UmX ⋆
      Limbs6At (sp_b + 240#64) R_v ⋆ Limbs6At (sp_b + 384#64) R2 ⋆ Limbs6At (sp_b + 432#64) X3 ⋆
      Limbs6At (sp_b + 480#64) loc480 ⋆ Limbs6At (sp_b + 528#64) Z3 ⋆ F_base)
    (by rw [hs4_sp_bv]; exact sep_mp (by sep_ac) hm4)
    fun Y1H3 s5 hY1H3c hY1H3m _ hs5_sp _ _ hs5_df hs5_z hm5 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs5_sp_bv : s5.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs5_sp).trans hs4_sp_bv
  rw [hs4_sp_bv] at hm5
  refine step_mul_mont_stack_in (k := k + 164) ops hv (oa := 192) (ob := 240) (oabv := 192#64) (obbv := 240#64) rfl rfl
    (hstep 164 (by omega)) (by rw [Nat.add_assoc]; exact hstep 165 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 166 (by omega)) (by rw [Nat.add_assoc]; exact hstep 167 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 168 (by omega))
    hUmXc hRc
    (R := LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) U1H2 ⋆ Limbs6At (sp_b + 144#64) Y1H3 ⋆
      Limbs6At (sp_b + 336#64) H3 ⋆ Limbs6At (sp_b + 384#64) R2 ⋆ Limbs6At (sp_b + 432#64) X3 ⋆
      Limbs6At (sp_b + 480#64) loc480 ⋆ Limbs6At (sp_b + 528#64) Z3 ⋆
      Limbs6At (sp_b + 624#64) raw1.Y ⋆ F_base)
    (by rw [hs5_sp_bv]; exact sep_mp (by sep_ac) hm5)
    fun Rm s6 hRmc hRmm hRm_rl hs6_sp _ _ hs6_df hs6_z hm6 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs6_sp_bv : s6.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs6_sp).trans hs5_sp_bv
  rw [hs5_sp_bv] at hm6
  refine step_sub_from_stack_out (k := k + 169) ops (ob := 144) (od := 480) (obbv := 144#64) (odbv := 480#64) rfl rfl
    (hstep 169 (by omega)) (by rw [Nat.add_assoc]; exact hstep 170 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 171 (by omega))
    hRmc hY1H3c hRm_rl
    (R := Owned 48 sp_b ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 96#64) U1H2 ⋆
      Limbs6At (sp_b + 192#64) Rm ⋆ Limbs6At (sp_b + 240#64) R_v ⋆ Limbs6At (sp_b + 336#64) H3 ⋆
      Limbs6At (sp_b + 384#64) R2 ⋆ Limbs6At (sp_b + 432#64) X3 ⋆ Limbs6At (sp_b + 528#64) Z3 ⋆
      Limbs6At (sp_b + 624#64) raw1.Y ⋆ F_base)
    (by rw [hs6_sp_bv]; exact sep_mp (by sep_ac) hm6)
    fun Y3 s7 hY3c hY3m _ hs7_sp hs7_df hs7_z hm7 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs7_sp_bv : s7.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs7_sp).trans hs6_sp_bv
  rw [hs6_sp_bv] at hm7
  have hs7_z_eq : s7.zmms = s.zmms :=
    hs7_z.trans (hs6_z.trans (hs5_z.trans (hs4_z.trans (hs3_z.trans hs2_z))))
  refine step_movq_xmm_r64 (hstep 172 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hdi_173 : (s7.regs.set64 .rdi ((s7.zmms.get (.xmm .mm0)).take 64)).rdi.toBitVec = out_ptr := by
    dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hs7_z_eq]; exact hz0
  have hrsp_173 : (s7.regs.set64 .rdi ((s7.zmms.get (.xmm .mm0)).take 64)).rsp.toBitVec = sp_b := hs7_sp_bv
  let c1 := decide (raw1.Z = .zero)
  let c2 := decide (raw2.X = .zero ∧ raw2.Y = .zero)
  let F_ct := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆
              Owned 48 (sp_b + 48#64) ⋆ Owned 8 (sp_b + 816#64) ⋆ LpolyAt lpoly.toBitVec ⋆
              Limbs6At (sp_b + 96#64) U1H2 ⋆ Limbs6At (sp_b + 144#64) Y1H3 ⋆
              Limbs6At (sp_b + 192#64) Rm ⋆ Limbs6At (sp_b + 240#64) R_v ⋆
              Limbs6At (sp_b + 288#64) H2 ⋆ Limbs6At (sp_b + 336#64) H3 ⋆
              Limbs6At (sp_b + 384#64) R2 ⋆ R_out
  refine step_ct_select48_rip (k := k + 173) (lbl := ".LONE_mont") (laddr := llone)
    (d3 := 528) (d1 := 672) (dout := 96) ops.hllone
    (hstep 173 (by omega)) (by rw [Nat.add_assoc]; exact hstep 174 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 175 (by omega)) (by rw [Nat.add_assoc]; exact hstep 176 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 177 (by omega)) (by rw [Nat.add_assoc]; exact hstep 178 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 179 (by omega)) (by rw [Nat.add_assoc]; exact hstep 180 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 181 (by omega)) (by rw [Nat.add_assoc]; exact hstep 182 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 183 (by omega)) (by rw [Nat.add_assoc]; exact hstep 184 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 185 (by omega)) (by rw [Nat.add_assoc]; exact hstep 186 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 187 (by omega)) (by rw [Nat.add_assoc]; exact hstep 188 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 189 (by omega)) (by rw [Nat.add_assoc]; exact hstep 190 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 191 (by omega)) (by rw [Nat.add_assoc]; exact hstep 192 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 193 (by omega)) (by rw [Nat.add_assoc]; exact hstep 194 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 195 (by omega)) (by rw [Nat.add_assoc]; exact hstep 196 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 197 (by omega)) (by rw [Nat.add_assoc]; exact hstep 198 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 199 (by omega)) (by rw [Nat.add_assoc]; exact hstep 200 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 201 (by omega)) (by rw [Nat.add_assoc]; exact hstep 202 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 203 (by omega)) (by rw [Nat.add_assoc]; exact hstep 204 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 205 (by omega))
    (c1 := c1) (c2 := c2) (x3 := Z3) (x2 := Limbs6.LONE_mont) (x1 := raw1.Z) (old := old.Z)
    (R := Limbs6At (sp_b + 432#64) X3 ⋆ Limbs6At (sp_b + 480#64) Y3 ⋆
      Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆
      Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆
      Limbs6At out_ptr old.X ⋆ Limbs6At (out_ptr + 48#64) old.Y ⋆ F_ct)
    (by rw [hs7_z_eq]; exact hz5) (by rw [hs7_z_eq]; exact hz4)
    (by rw [hrsp_173, show (528 : Int64).toBitVec = 528#64 from rfl]; exact aligned16_add halign (by decide))
    hlone_align
    (by rw [hrsp_173, show (672 : Int64).toBitVec = 672#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, hdi_173, show (528 : Int64).toBitVec = 528#64 from rfl,
            show (672 : Int64).toBitVec = 672#64 from rfl, show (96 : Int64).toBitVec = 96#64 from rfl]
        dsimp only [F_base, JacAt] at hm7; dsimp only [F_ct, LONE_montAt] at hm7 ⊢
        exact sep_mp (by sep_ac) hm7)
    fun z8 m8 hz8_5 hz8_4 hm8 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_173, hdi_173, show (528 : Int64).toBitVec = 528#64 from rfl,
      show (672 : Int64).toBitVec = 672#64 from rfl, show (96 : Int64).toBitVec = 96#64 from rfl] at hm8
  let resZ := if c2 then raw1.Z else if c1 then Limbs6.LONE_mont else Z3
  refine step_ct_select48_mem (k := k + 206) (d3 := 432) (d2 := 720) (d1 := 576) (dout := 0)
    (hstep 206 (by omega)) (by rw [Nat.add_assoc]; exact hstep 207 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 208 (by omega)) (by rw [Nat.add_assoc]; exact hstep 209 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 210 (by omega)) (by rw [Nat.add_assoc]; exact hstep 211 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 212 (by omega)) (by rw [Nat.add_assoc]; exact hstep 213 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 214 (by omega)) (by rw [Nat.add_assoc]; exact hstep 215 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 216 (by omega)) (by rw [Nat.add_assoc]; exact hstep 217 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 218 (by omega)) (by rw [Nat.add_assoc]; exact hstep 219 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 220 (by omega)) (by rw [Nat.add_assoc]; exact hstep 221 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 222 (by omega)) (by rw [Nat.add_assoc]; exact hstep 223 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 224 (by omega)) (by rw [Nat.add_assoc]; exact hstep 225 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 226 (by omega)) (by rw [Nat.add_assoc]; exact hstep 227 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 228 (by omega)) (by rw [Nat.add_assoc]; exact hstep 229 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 230 (by omega)) (by rw [Nat.add_assoc]; exact hstep 231 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 232 (by omega)) (by rw [Nat.add_assoc]; exact hstep 233 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 234 (by omega)) (by rw [Nat.add_assoc]; exact hstep 235 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 236 (by omega)) (by rw [Nat.add_assoc]; exact hstep 237 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 238 (by omega))
    (c1 := c1) (c2 := c2) (x3 := X3) (x2 := raw2.X) (x1 := raw1.X) (old := old.X)
    (R := Limbs6At (sp_b + 528#64) Z3 ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 672#64) raw1.Z ⋆ Limbs6At (sp_b + 480#64) Y3 ⋆
      Limbs6At (sp_b + 624#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆
      Limbs6At (out_ptr + 48#64) old.Y ⋆ Limbs6At (out_ptr + 96#64) resZ ⋆ F_ct)
    hz8_5 hz8_4
    (by rw [hrsp_173, show (432 : Int64).toBitVec = 432#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, show (720 : Int64).toBitVec = 720#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, show (576 : Int64).toBitVec = 576#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, hdi_173, show (432 : Int64).toBitVec = 432#64 from rfl,
            show (720 : Int64).toBitVec = 720#64 from rfl, show (576 : Int64).toBitVec = 576#64 from rfl,
            show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        dsimp only [LONE_montAt, resZ]; exact sep_mp (by sep_ac) hm8)
    fun z9 m9 hz9_5 hz9_4 hm9 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_173, hdi_173, show (432 : Int64).toBitVec = 432#64 from rfl,
      show (720 : Int64).toBitVec = 720#64 from rfl, show (576 : Int64).toBitVec = 576#64 from rfl,
      show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at hm9
  let resX := if c2 then raw1.X else if c1 then raw2.X else X3
  refine step_ct_select48_mem (k := k + 239) (d3 := 480) (d2 := 768) (d1 := 624) (dout := 48)
    (hstep 239 (by omega)) (by rw [Nat.add_assoc]; exact hstep 240 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 241 (by omega)) (by rw [Nat.add_assoc]; exact hstep 242 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 243 (by omega)) (by rw [Nat.add_assoc]; exact hstep 244 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 245 (by omega)) (by rw [Nat.add_assoc]; exact hstep 246 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 247 (by omega)) (by rw [Nat.add_assoc]; exact hstep 248 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 249 (by omega)) (by rw [Nat.add_assoc]; exact hstep 250 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 251 (by omega)) (by rw [Nat.add_assoc]; exact hstep 252 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 253 (by omega)) (by rw [Nat.add_assoc]; exact hstep 254 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 255 (by omega)) (by rw [Nat.add_assoc]; exact hstep 256 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 257 (by omega)) (by rw [Nat.add_assoc]; exact hstep 258 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 259 (by omega)) (by rw [Nat.add_assoc]; exact hstep 260 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 261 (by omega)) (by rw [Nat.add_assoc]; exact hstep 262 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 263 (by omega)) (by rw [Nat.add_assoc]; exact hstep 264 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 265 (by omega)) (by rw [Nat.add_assoc]; exact hstep 266 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 267 (by omega)) (by rw [Nat.add_assoc]; exact hstep 268 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 269 (by omega)) (by rw [Nat.add_assoc]; exact hstep 270 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 271 (by omega))
    (c1 := c1) (c2 := c2) (x3 := Y3) (x2 := raw2.Y) (x1 := raw1.Y) (old := old.Y)
    (R := Limbs6At (sp_b + 432#64) X3 ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆
      Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 528#64) Z3 ⋆
      LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 672#64) raw1.Z ⋆
      Limbs6At out_ptr resX ⋆ Limbs6At (out_ptr + 96#64) resZ ⋆ F_ct)
    hz9_5 hz9_4
    (by rw [hrsp_173, show (480 : Int64).toBitVec = 480#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, show (768 : Int64).toBitVec = 768#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, show (624 : Int64).toBitVec = 624#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, hdi_173, show (480 : Int64).toBitVec = 480#64 from rfl,
            show (768 : Int64).toBitVec = 768#64 from rfl, show (624 : Int64).toBitVec = 624#64 from rfl,
            show (48 : Int64).toBitVec = 48#64 from rfl]
        dsimp only [resX]; exact sep_mp (by sep_ac) hm9)
    fun z10 m10 _ _ hm10 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_173, hdi_173, show (480 : Int64).toBitVec = 480#64 from rfl,
      show (768 : Int64).toBitVec = 768#64 from rfl, show (624 : Int64).toBitVec = 624#64 from rfl,
      show (48 : Int64).toBitVec = 48#64 from rfl] at hm10
  let resY := if c2 then raw1.Y else if c1 then raw2.Y else Y3
  refine step_lea_disp (hstep 272 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let res : RawJacobianPoint := ⟨resX, resY, resZ⟩
  have hres_eq : res =
      if raw2.X = .zero ∧ raw2.Y = .zero then raw1
      else if raw1.Z = .zero then ⟨raw2.X, raw2.Y, .LONE_mont⟩
      else ⟨X3, Y3, Z3⟩ := by
    dsimp only [res, resX, resY, resZ, c1, c2]
    by_cases h2 : raw2.X = .zero ∧ raw2.Y = .zero
    · simp [h2]
    · by_cases h1 : raw1.Z = .zero <;> simp [h2, h1]
  have hrep_res : JacobianRep res (P + Q.toJacobian) := by
    rw [hres_eq]
    refine EccAlgebra.point_add_affine_algebra hrep1 hrep2 hpre hX3c hY3c hZ3c
      (by rw [hZ3m, hHm])
      (by rw [hX3m, hX3tm, h2Um, hR2m, hU1H2m, hH3m, hH2m, hHm, hRm])
      (by rw [hY3m, hRmm, hUmXm, hY1H3m, hU1H2m, hH3m, hH2m, hHm, hRm]; ring)
  have hm10_res : m10 =⋆ RetCell ra sp ⋆ sv ⋆
      (Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
       Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
       Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
       Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
       Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
       Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
       Owned 8 (sp_b + 816#64) ⋆
       LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ JacAt out_ptr res ⋆ R_out) := by
    dsimp only [F_ct] at hm10
    have h05 := limbs6_to_owned48_5
      (a1 := sp_b + 96#64) (a2 := sp_b + 144#64) (a3 := sp_b + 192#64) (a4 := sp_b + 240#64) (a5 := sp_b + 288#64)
      (x1 := U1H2) (x2 := Y1H3) (x3 := Rm) (x4 := R_v) (x5 := H2)
      (R := Limbs6At (sp_b + 336#64) H3 ⋆ Limbs6At (sp_b + 384#64) R2 ⋆
        Limbs6At (sp_b + 432#64) X3 ⋆ Limbs6At (sp_b + 480#64) Y3 ⋆ Limbs6At (sp_b + 528#64) Z3 ⋆
        Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆ Limbs6At (sp_b + 672#64) raw1.Z ⋆
        Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆
        RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
        Owned 8 (sp_b + 816#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At out_ptr resX ⋆ Limbs6At (out_ptr + 48#64) resY ⋆ Limbs6At (out_ptr + 96#64) resZ ⋆ R_out)
      (by dsimp only [resY]; exact sep_mp (by sep_ac) hm10)
    have h10 := limbs6_to_owned48_5
      (a1 := sp_b + 336#64) (a2 := sp_b + 384#64) (a3 := sp_b + 432#64) (a4 := sp_b + 480#64) (a5 := sp_b + 528#64)
      (x1 := H3) (x2 := R2) (x3 := X3) (x4 := Y3) (x5 := Z3)
      (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
        Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆
        Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆ Limbs6At (sp_b + 672#64) raw1.Z ⋆
        Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆
        RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
        Owned 8 (sp_b + 816#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At out_ptr resX ⋆ Limbs6At (out_ptr + 48#64) resY ⋆ Limbs6At (out_ptr + 96#64) resZ ⋆ R_out)
      (sep_mp (by sep_ac) h05)
    have h15 := limbs6_to_owned48_5
      (a1 := sp_b + 576#64) (a2 := sp_b + 624#64) (a3 := sp_b + 672#64) (a4 := sp_b + 720#64) (a5 := sp_b + 768#64)
      (x1 := raw1.X) (x2 := raw1.Y) (x3 := raw1.Z) (x4 := raw2.X) (x5 := raw2.Y)
      (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
        Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆
        Owned 48 (sp_b + 336#64) ⋆ Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆
        Owned 48 (sp_b + 480#64) ⋆ Owned 48 (sp_b + 528#64) ⋆
        RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
        Owned 8 (sp_b + 816#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
        Limbs6At out_ptr resX ⋆ Limbs6At (out_ptr + 48#64) resY ⋆ Limbs6At (out_ptr + 96#64) resZ ⋆ R_out)
      (sep_mp (by sep_ac) h10)
    dsimp only [JacAt, res]
    exact sep_mp (by sep_ac) h15
  have hdf7 : s7.df = false :=
    hs7_df.trans (hs6_df.trans (hs5_df.trans (hs4_df.trans (hs3_df.trans (hs2_df.trans hdf)))))
  refine eventually_weaken _ _ _ _ ?_
    (step_restore6_and_ret (pointAddAffineProg_rest6 hk) (t0 := t0) (ra := ra)
      (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
          rw [hs7_sp_bv, show (872 : Int64).toBitVec = 872#64 from rfl, BitVec.sub_add_cancel])
      hdf7 hm10_res)
  rintro st ⟨hpc', hrsp', hdf', hsaved', hm'⟩
  refine ⟨hpc', res, hrep_res, hrsp', hdf', hsaved', ?_⟩
  rw [reserve880_eq sp]
  exact sep_mp (by dsimp only [sp, sp_b, out_ptr]; sep_ac) hm'

private theorem point_add_affine_core {prog : Program} [WellFormedLayout prog] [Fact p.Prime] {k : Nat}
    {v : FieldVariant} {l0 l1 l2 : Label} {lpoly llone ra : Int64}
    (hk : (pointAddAffineProg v l0 l1 l2).IsInfixAt prog k)
    (ops : AffineFieldOps (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    {t : MachineData} {raw1 old : RawJacobianPoint} {raw2 : RawAffinePoint}
    {P : JacobianPoint} {Q : AffinePoint}
    {P_io R_in1 R_in2 R_out : DataMem → Prop}
    (hrep1 : JacobianRep raw1 P) (hrep2 : AffineRep raw2 Q)
    (hpre : P = Q.toJacobian → P = 0 ∨ P + P = 0)
    (hlone_align : llone.toBitVec.toNat % 16 = 0)
    (haligned : EntryAligned t) (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 880 t.regs.rsp.toBitVec ⋆ (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ P_io)))
    (hp_in1 : ∀ m0, P_io m0 → m0 =⋆ JacAt t.regs.rsi.toBitVec raw1 ⋆ R_in1)
    (hp_in2 : ∀ m0, P_io m0 → m0 =⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R_in2)
    (hp_out : ∀ m0, P_io m0 → m0 =⋆ JacAt t.regs.rdi.toBitVec old ⋆ R_out) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : RawJacobianPoint,
          JacobianRep res (P + Q.toJacobian) ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.df = false ∧
          SysV.SavedRegs t st.data ∧
          st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
            (Reserve 880 t.regs.rsp.toBitVec ⋆
              (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
                JacAt t.regs.rdi.toBitVec res ⋆ R_out)))
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  let sp := t.regs.rsp.toBitVec
  let sp_b := sp - 872#64
  let sv := Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec
  have hX1c : raw1.X.Canonical := hrep1.1
  have hY1c : raw1.Y.Canonical := hrep1.2.1
  have hZ1c : raw1.Z.Canonical := hrep1.2.2.1
  have hX2c : raw2.X.Canonical := hrep2.1
  have hY2c : raw2.Y.Canonical := hrep2.2.1
  have hstep := pointAddAffineProg_get hk
  have halign_b : sp_b.toNat % 16 = 0 := aligned16_of_sub (n := 872) haligned (by decide) (by decide)
  rw [reserve880_eq sp] at hmem
  rw [show k = k + 0 from rfl]
  refine step_label (hstep 0 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_push6_callee_saved (pointAddAffineProg_push6 hk)
    (R := RetCell ra sp ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
      Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
      Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
      Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
      Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
      Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
      Owned 8 (sp_b + 816#64) ⋆ LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ P_io)
    (sep_mp (by dsimp only [sp, sp_b]; sep_ac) hmem) fun m_p hm_p => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sub_ri (hstep 7 (by omega)) ?_; intro _
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_label (hstep 8 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hrsp_b : ((t.regs.set64 .rsp (t.regs.rsp.toBitVec - 48#64)).set64 .rsp
      ((t.regs.set64 .rsp (t.regs.rsp.toBitVec - 48#64)).get64 .rsp - (824 : Int64).toBitVec)).rsp.toBitVec = sp_b := by
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, sp_b, sp]
    rw [show (824 : Int64).toBitVec = 824#64 from rfl, BitVec.sub_sub]; rfl
  let F_hdr := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆
               Owned 48 (sp_b + 48#64) ⋆ Owned 8 (sp_b + 816#64) ⋆
               LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec
  rcases owned48_to_limbs6_5
    (a1 := sp_b + 96#64) (a2 := sp_b + 144#64) (a3 := sp_b + 192#64) (a4 := sp_b + 240#64) (a5 := sp_b + 288#64)
    (R := F_hdr ⋆ Owned 48 (sp_b + 336#64) ⋆ Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆
      Owned 48 (sp_b + 480#64) ⋆ Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆
      Owned 48 (sp_b + 624#64) ⋆ Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆
      Owned 48 (sp_b + 768#64) ⋆ P_io)
    (sep_mp (by dsimp only [F_hdr, sv, sp, sp_b]; sep_ac) hm_p) with ⟨s96, s144, s192, s240, s288, hm_p1⟩
  rcases owned48_to_limbs6_5
    (a1 := sp_b + 336#64) (a2 := sp_b + 384#64) (a3 := sp_b + 432#64) (a4 := sp_b + 480#64) (a5 := sp_b + 528#64)
    (R := F_hdr ⋆ Limbs6At (sp_b + 96#64) s96 ⋆ Limbs6At (sp_b + 144#64) s144 ⋆
      Limbs6At (sp_b + 192#64) s192 ⋆ Limbs6At (sp_b + 240#64) s240 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆
      Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆ Owned 48 (sp_b + 672#64) ⋆
      Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆ P_io)
    (sep_mp (by sep_ac) hm_p1) with ⟨s336, s384, s432, s480, s528, hm_p2⟩
  rcases owned48_to_limbs6_5
    (a1 := sp_b + 576#64) (a2 := sp_b + 624#64) (a3 := sp_b + 672#64) (a4 := sp_b + 720#64) (a5 := sp_b + 768#64)
    (R := F_hdr ⋆ Limbs6At (sp_b + 96#64) s96 ⋆ Limbs6At (sp_b + 144#64) s144 ⋆
      Limbs6At (sp_b + 192#64) s192 ⋆ Limbs6At (sp_b + 240#64) s240 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆
      Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 432#64) s432 ⋆
      Limbs6At (sp_b + 480#64) s480 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆ P_io)
    (sep_mp (by sep_ac) hm_p2) with ⟨s576, s624, s672, s720, s768, hm0⟩
  let F_wrk := F_hdr ⋆
               Limbs6At (sp_b + 96#64) s96 ⋆ Limbs6At (sp_b + 144#64) s144 ⋆
               Limbs6At (sp_b + 192#64) s192 ⋆ Limbs6At (sp_b + 240#64) s240 ⋆
               Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 336#64) s336 ⋆
               Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 432#64) s432 ⋆
               Limbs6At (sp_b + 480#64) s480 ⋆ Limbs6At (sp_b + 528#64) s528
  refine step_copy48_u_to_a_ro (k := k + 9) (src := .rsi) (so := 0) (db := 576) (doff := 0)
    (hstep 9 (by omega)) (by rw [Nat.add_assoc]; exact hstep 10 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 11 (by omega)) (by rw [Nat.add_assoc]; exact hstep 12 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 13 (by omega)) (by rw [Nat.add_assoc]; exact hstep 14 (by omega))
    (x := raw1.X) (old := s576) (P_io := P_io)
    (R_src := Limbs6At (t.regs.rsi.toBitVec + 48#64) raw1.Y ⋆ Limbs6At (t.regs.rsi.toBitVec + 96#64) raw1.Z ⋆ R_in1)
    (R := F_wrk ⋆ Limbs6At (sp_b + 624#64) s624 ⋆ Limbs6At (sp_b + 672#64) s672 ⋆
      Limbs6At (sp_b + 720#64) s720 ⋆ Limbs6At (sp_b + 768#64) s768)
    (by dsimp only; rw [hrsp_b, show ((576 : Int64) + 0).toBitVec = 576#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((576 : Int64) + 0).toBitVec = 576#64 from rfl]
        dsimp only [F_wrk]; exact sep_mp (by sep_ac) hm0)
    (fun _ h => by
      dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
      rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
      have h1 := hp_in1 _ h; dsimp only [JacAt] at h1; exact sep_mp (by sep_ac) h1)
    fun mc1 hmc1 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_b, show ((576 : Int64) + 0).toBitVec = 576#64 from rfl] at hmc1
  refine step_copy48_u_to_a_ro (k := k + 15) (src := .rsi) (so := 48) (db := 576) (doff := 48)
    (hstep 15 (by omega)) (by rw [Nat.add_assoc]; exact hstep 16 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 17 (by omega)) (by rw [Nat.add_assoc]; exact hstep 18 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 19 (by omega)) (by rw [Nat.add_assoc]; exact hstep 20 (by omega))
    (x := raw1.Y) (old := s624) (P_io := P_io)
    (R_src := Limbs6At t.regs.rsi.toBitVec raw1.X ⋆ Limbs6At (t.regs.rsi.toBitVec + 96#64) raw1.Z ⋆ R_in1)
    (R := F_wrk ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 672#64) s672 ⋆
      Limbs6At (sp_b + 720#64) s720 ⋆ Limbs6At (sp_b + 768#64) s768)
    (by dsimp only; rw [hrsp_b, show ((576 : Int64) + 48).toBitVec = 624#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((576 : Int64) + 48).toBitVec = 624#64 from rfl]; exact sep_mp (by sep_ac) hmc1)
    (fun _ h => by
      dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
      rw [show (48 : Int64).toBitVec = 48#64 from rfl]
      have h1 := hp_in1 _ h; dsimp only [JacAt] at h1; exact sep_mp (by sep_ac) h1)
    fun mc2 hmc2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_b, show ((576 : Int64) + 48).toBitVec = 624#64 from rfl] at hmc2
  refine step_copy48_u_to_a_ro (k := k + 21) (src := .rsi) (so := 96) (db := 576) (doff := 96)
    (hstep 21 (by omega)) (by rw [Nat.add_assoc]; exact hstep 22 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 23 (by omega)) (by rw [Nat.add_assoc]; exact hstep 24 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 25 (by omega)) (by rw [Nat.add_assoc]; exact hstep 26 (by omega))
    (x := raw1.Z) (old := s672) (P_io := P_io)
    (R_src := Limbs6At t.regs.rsi.toBitVec raw1.X ⋆ Limbs6At (t.regs.rsi.toBitVec + 48#64) raw1.Y ⋆ R_in1)
    (R := F_wrk ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆
      Limbs6At (sp_b + 720#64) s720 ⋆ Limbs6At (sp_b + 768#64) s768)
    (by dsimp only; rw [hrsp_b, show ((576 : Int64) + 96).toBitVec = 672#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((576 : Int64) + 96).toBitVec = 672#64 from rfl]; exact sep_mp (by sep_ac) hmc2)
    (fun _ h => by
      dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
      rw [show (96 : Int64).toBitVec = 96#64 from rfl]
      have h1 := hp_in1 _ h; dsimp only [JacAt] at h1; exact sep_mp (by sep_ac) h1)
    fun mc3 hmc3 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_b, show ((576 : Int64) + 96).toBitVec = 672#64 from rfl] at hmc3
  refine step_movdqa_rr (hstep 27 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr (hstep 28 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr (hstep 29 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let z1_or := ((raw1.Z.l1 ++ raw1.Z.l0) ||| (raw1.Z.l3 ++ raw1.Z.l2)) ||| (raw1.Z.l5 ++ raw1.Z.l4)
  refine abstract_zmms fun zm1 hzm1 => ?_
  have hzm1_5 : zm1.get (.xmm .mm5) = z1_or := by
    dsimp only [z1_or]
    rw [hzm1, get_xmm_setLegacy_self, get_xmm_setLegacy_self, get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm5 ≠ .mm2),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm5 ≠ .mm2),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm5 ≠ .mm1),
        get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm2 ≠ .mm1), get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm2 ≠ .mm0),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm1 ≠ .mm0), get_xmm_setLegacy_self]
  clear hzm1
  refine step_copy48_u_to_a_ro (k := k + 30) (src := .rdx) (so := 0) (db := 720) (doff := 0)
    (hstep 30 (by omega)) (by rw [Nat.add_assoc]; exact hstep 31 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 32 (by omega)) (by rw [Nat.add_assoc]; exact hstep 33 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 34 (by omega)) (by rw [Nat.add_assoc]; exact hstep 35 (by omega))
    (x := raw2.X) (old := s720) (P_io := P_io)
    (R_src := Limbs6At (t.regs.rdx.toBitVec + 48#64) raw2.Y ⋆ R_in2)
    (R := F_wrk ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆
      Limbs6At (sp_b + 672#64) raw1.Z ⋆ Limbs6At (sp_b + 768#64) s768)
    (by dsimp only; rw [hrsp_b, show ((720 : Int64) + 0).toBitVec = 720#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((720 : Int64) + 0).toBitVec = 720#64 from rfl]; exact sep_mp (by sep_ac) hmc3)
    (fun _ h => by
      dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
      rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
      have h1 := hp_in2 _ h; dsimp only [AffAt] at h1; exact sep_mp (by sep_ac) h1)
    fun mc4 hmc4 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_b, show ((720 : Int64) + 0).toBitVec = 720#64 from rfl] at hmc4
  refine step_movdqa_rr (hstep 36 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr (hstep 37 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr (hstep 38 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let x2_or := ((raw2.X.l1 ++ raw2.X.l0) ||| (raw2.X.l3 ++ raw2.X.l2)) ||| (raw2.X.l5 ++ raw2.X.l4)
  refine abstract_zmms fun zm2 hzm2 => ?_
  have hzm2_5 : zm2.get (.xmm .mm5) = z1_or := by
    rw [hzm2, get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide), hzm1_5]
  have hzm2_4 : zm2.get (.xmm .mm4) = x2_or := by
    dsimp only [x2_or]
    rw [hzm2, get_xmm_setLegacy_self, get_xmm_setLegacy_self, get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm4 ≠ .mm2),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm4 ≠ .mm2),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm4 ≠ .mm1),
        get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm2 ≠ .mm1), get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm2 ≠ .mm0),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm1 ≠ .mm0), get_xmm_setLegacy_self]
  clear hzm2
  refine step_copy48_u_to_a_ro (k := k + 39) (src := .rdx) (so := 48) (db := 720) (doff := 48)
    (hstep 39 (by omega)) (by rw [Nat.add_assoc]; exact hstep 40 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 41 (by omega)) (by rw [Nat.add_assoc]; exact hstep 42 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 43 (by omega)) (by rw [Nat.add_assoc]; exact hstep 44 (by omega))
    (x := raw2.Y) (old := s768) (P_io := P_io)
    (R_src := Limbs6At t.regs.rdx.toBitVec raw2.X ⋆ R_in2)
    (R := F_wrk ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆
      Limbs6At (sp_b + 672#64) raw1.Z ⋆ Limbs6At (sp_b + 720#64) raw2.X)
    (by dsimp only; rw [hrsp_b, show ((720 : Int64) + 48).toBitVec = 768#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((720 : Int64) + 48).toBitVec = 768#64 from rfl]; exact sep_mp (by sep_ac) hmc4)
    (fun _ h => by
      dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
      rw [show (48 : Int64).toBitVec = 48#64 from rfl]
      have h1 := hp_in2 _ h; dsimp only [AffAt] at h1; exact sep_mp (by sep_ac) h1)
    fun mc5 hmc5 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_b, show ((720 : Int64) + 48).toBitVec = 768#64 from rfl] at hmc5
  have hmc5_out : mc5 =⋆ F_wrk ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆
      Limbs6At (sp_b + 672#64) raw1.Z ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆
      Limbs6At (sp_b + 768#64) raw2.Y ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R_out := by
    have h1 := sep_lift_right
      (R := F_wrk ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆
        Limbs6At (sp_b + 672#64) raw1.Z ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆
        Limbs6At (sp_b + 768#64) raw2.Y) hp_out (sep_mp (by sep_ac) hmc5)
    exact sep_mp (by sep_ac) h1
  refine step_por_rr (hstep 45 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr (hstep 46 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr (hstep 47 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  let q_or := ((x2_or ||| (raw2.Y.l1 ++ raw2.Y.l0)) ||| (raw2.Y.l3 ++ raw2.Y.l2)) ||| (raw2.Y.l5 ++ raw2.Y.l4)
  refine abstract_zmms fun zm3 hzm3 => ?_
  have hzm3_5 : zm3.get (.xmm .mm5) = z1_or := by
    rw [hzm3, get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide),
        get_xmm_setLegacy_ne' _ (by decide), get_xmm_setLegacy_ne' _ (by decide), hzm2_5]
  have hzm3_4 : zm3.get (.xmm .mm4) = q_or := by
    dsimp only [q_or]
    rw [hzm3, get_xmm_setLegacy_self, get_xmm_setLegacy_self, get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm4 ≠ .mm2),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm4 ≠ .mm2),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm4 ≠ .mm1),
        get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm2 ≠ .mm1), get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm2 ≠ .mm0),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm1 ≠ .mm0), get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm2 ≠ .mm4),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm1 ≠ .mm4),
        get_xmm_setLegacy_ne' _ (by decide : RegMm.mm0 ≠ .mm4), hzm2_4]
  clear hzm3
  refine step_sse_is_zero_mask (k := k + 48) (Or.inr rfl)
    (hstep 48 (by omega)) (by rw [Nat.add_assoc]; exact hstep 49 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 50 (by omega)) (by rw [Nat.add_assoc]; exact hstep 51 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 52 (by omega)) (by rw [Nat.add_assoc]; exact hstep 53 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 54 (by omega))
    hzm3_5 fun zm4 hzm4_5 hzm4_o => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hzm4_4 : zm4.get (.xmm .mm4) = q_or := (hzm4_o .mm4 (by decide) (by decide)).trans hzm3_4
  refine step_sse_is_zero_mask (k := k + 55) (Or.inl rfl)
    (hstep 55 (by omega)) (by rw [Nat.add_assoc]; exact hstep 56 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 57 (by omega)) (by rw [Nat.add_assoc]; exact hstep 58 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 59 (by omega)) (by rw [Nat.add_assoc]; exact hstep 60 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 61 (by omega))
    hzm4_4 fun zm5 hzm5_4 hzm5_o => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hzm5_5 : zm5.get (.xmm .mm5) = if (z1_or == 0#128) then BitVec.allOnes 128 else 0#128 :=
    (hzm5_o .mm5 (by decide) (by decide)).trans hzm4_5
  refine step_movq_r64_xmm (hstep 62 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun zm_saved hzm_s => ?_
  have hz_out : (zm_saved.get (.xmm .mm0)).take 64 = t.regs.rdi.toBitVec := by
    rw [hzm_s, get_xmm_setLegacy_self, take64_zeroExtend64_128]; rfl
  have hz_c1 : zm_saved.get (.xmm .mm5) = if decide (raw1.Z = .zero) then BitVec.allOnes 128 else 0#128 := by
    rw [hzm_s, get_xmm_setLegacy_ne' _ (by decide), hzm5_5]
    have hiff : (z1_or == 0#128) = decide (raw1.Z = .zero) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact EccAlgebra.limbs6_or_w128_eq_zero_iff raw1.Z
    rw [hiff]
  have hz_c2 : zm_saved.get (.xmm .mm4) = if decide (raw2.X = .zero ∧ raw2.Y = .zero) then BitVec.allOnes 128 else 0#128 := by
    rw [hzm_s, get_xmm_setLegacy_ne' _ (by decide), hzm5_4]
    have hiff : (q_or == 0#128) = decide (raw2.X = .zero ∧ raw2.Y = .zero) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact aff_or_w128_eq_zero_iff raw2.X raw2.Y
    rw [hiff]
  clear hzm_s
  let F_top := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b + 816#64) ⋆
               Limbs6At (sp_b + 432#64) s432 ⋆ Limbs6At (sp_b + 480#64) s480 ⋆
               JacAt t.regs.rdi.toBitVec old ⋆ R_out
  refine step_load_sqr_stack_out (k := k + 63) ops (oa := 672) (od := 144) (oabv := 672#64) (odbv := 144#64) rfl rfl
    (hstep 63 (by omega)) (by rw [Nat.add_assoc]; exact hstep 64 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 65 (by omega)) (by rw [Nat.add_assoc]; exact hstep 66 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 67 (by omega)) (by rw [Nat.add_assoc]; exact hstep 68 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 69 (by omega)) (by rw [Nat.add_assoc]; exact hstep 70 (by omega))
    hZ1c
    (R := LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) s96 ⋆ Limbs6At (sp_b + 192#64) s192 ⋆
      Limbs6At (sp_b + 240#64) s240 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 336#64) s336 ⋆
      Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆
      Limbs6At (sp_b + 624#64) raw1.Y ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆ F_top)
    (by dsimp only; rw [hrsp_b]; dsimp only [F_wrk, F_hdr] at hmc5_out; dsimp only [F_top]; exact sep_mp (by sep_ac) hmc5_out)
    fun Z1Z1 s1 hZ1Z1c hZ1Z1m hZ1Z1_rl hs1_sp hs1_df hs1_z hm1 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs1_sp_bv : s1.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs1_sp).trans hrsp_b
  rw [hrsp_b] at hm1
  rcases hv with ⟨hnsp, hnsi, hnbp, hndi⟩
  refine step_mov_rr (hstep 71 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 72 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 73 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 74 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs1_r14 : s1.regs.get64 .r14 = Z1Z1.l0 := by rw [← hZ1Z1_rl]; rfl
  have hsp1_71 : (s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp = sp_b := by
    rw [get64_set64_ne _ hnsp]; exact hs1_sp_bv
  have hsp_75 (v1 v2 v3 : BitVec 64) :
      ((((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp v1).set64 .rsi v2).set64 .rdi v3).rsp = s1.regs.rsp := by
    apply UInt64.eq_of_toBitVec_eq
    change ((((s1.regs.set64 v.mulArgReg _).set64 .rbp v1).set64 .rsi v2).set64 .rdi v3).get64 .rsp = s1.regs.rsp.toBitVec
    rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), hsp1_71, hs1_sp_bv]
  have hsi_75 : ((((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp
      ((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp + (144 : Int64).toBitVec)).set64 .rsi
      (((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp
        ((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp + (144 : Int64).toBitVec)).get64 .rsp + (720 : Int64).toBitVec)).set64 .rdi
      ((((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp
        ((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp + (144 : Int64).toBitVec)).set64 .rsi
        (((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp
          ((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp + (144 : Int64).toBitVec)).get64 .rsp + (720 : Int64).toBitVec)).get64 .rsp +
        (96 : Int64).toBitVec)).rsi.toBitVec = sp_b + 720#64 := by
    change ((((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rsi = sp_b + 720#64
    rw [get64_set64_ne _ (by decide), get64_set64_self, get64_set64_ne _ (by decide), hsp1_71]; rfl
  have hbp_75 : ((((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp
      ((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp + (144 : Int64).toBitVec)).set64 .rsi
      (((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp
        ((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp + (144 : Int64).toBitVec)).get64 .rsp + (720 : Int64).toBitVec)).set64 .rdi
      ((((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp
        ((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp + (144 : Int64).toBitVec)).set64 .rsi
        (((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp
          ((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp + (144 : Int64).toBitVec)).get64 .rsp + (720 : Int64).toBitVec)).get64 .rsp +
        (96 : Int64).toBitVec)).rbp.toBitVec = sp_b + 144#64 := by
    change ((((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rbp = sp_b + 144#64
    rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_self, hsp1_71]; rfl
  have hdi_75 : ((((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp
      ((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp + (144 : Int64).toBitVec)).set64 .rsi
      (((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp
        ((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp + (144 : Int64).toBitVec)).get64 .rsp + (720 : Int64).toBitVec)).set64 .rdi
      ((((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp
        ((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp + (144 : Int64).toBitVec)).set64 .rsi
        (((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp
          ((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp + (144 : Int64).toBitVec)).get64 .rsp + (720 : Int64).toBitVec)).get64 .rsp +
        (96 : Int64).toBitVec)).rdi.toBitVec = sp_b + 96#64 := by
    change ((((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rdi = sp_b + 96#64
    rw [get64_set64_self, get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), hsp1_71]; rfl
  let F_75 := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 192#64) s192 ⋆
              Limbs6At (sp_b + 240#64) s240 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 336#64) s336 ⋆
              Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆
              Limbs6At (sp_b + 624#64) raw1.Y ⋆ Limbs6At (sp_b + 672#64) raw1.Z ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆ F_top
  refine ops.call_mul_mont (hstep 75 (by omega)) hX2c hZ1Z1c
    (by dsimp only; rw [get64_set64_ne _ hndi.symm, get64_set64_ne _ hnsi.symm,
          get64_set64_ne _ hnbp.symm, get64_set64_self, hs1_r14])
    (P := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 96#64) s96 ⋆ F_75)
    (R_poly := Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 96#64) s96 ⋆ F_75)
    (R_a := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 96#64) s96 ⋆ F_75)
    (R_b := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 96#64) s96 ⋆ F_75)
    (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 144#64) Z1Z1 ⋆ F_75)
    (by dsimp only; rw [hsp_75, hs1_sp_bv]; dsimp only [F_75]; exact sep_mp (by sep_ac) hm1)
    (fun _ h => sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hsi_75]; exact sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hbp_75]; exact sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hdi_75]; exact sep_mp (by sep_ac) h)
    fun U2 s2 hU2c hU2m hU2_rl hs2_sp _ _ hs2_df hs2_z hm2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs2_sp_bv : s2.regs.rsp.toBitVec = sp_b := ((congrArg UInt64.toBitVec hs2_sp).trans (congrArg UInt64.toBitVec (hsp_75 _ _ _))).trans hs1_sp_bv
  rw [hsp_75, hs1_sp_bv, hdi_75] at hm2
  refine step_sub_from_stack_out (k := k + 76) ops (ob := 576) (od := 192) (obbv := 576#64) (odbv := 192#64) rfl rfl
    (hstep 76 (by omega)) (by rw [Nat.add_assoc]; exact hstep 77 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 78 (by omega))
    hU2c hX1c hU2_rl
    (R := Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (sp_b + 96#64) U2 ⋆ Limbs6At (sp_b + 144#64) Z1Z1 ⋆ Limbs6At (sp_b + 240#64) s240 ⋆
      Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆
      Limbs6At (sp_b + 528#64) s528 ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆ Limbs6At (sp_b + 672#64) raw1.Z ⋆
      Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆ F_top)
    (by rw [hs2_sp_bv]; dsimp only [F_75] at hm2; exact sep_mp (by sep_ac) hm2)
    fun H s3 hHc hHm _ hs3_sp hs3_df hs3_z hm3 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs3_sp_bv : s3.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs3_sp).trans hs2_sp_bv
  rw [hs2_sp_bv] at hm3
  refine step_mul_mont_stack_in (k := k + 79) ops ⟨hnsp, hnsi, hnbp, hndi⟩ (oa := 144) (ob := 672) (oabv := 144#64) (obbv := 672#64) rfl rfl
    (hstep 79 (by omega)) (by rw [Nat.add_assoc]; exact hstep 80 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 81 (by omega)) (by rw [Nat.add_assoc]; exact hstep 82 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 83 (by omega))
    hZ1Z1c hZ1c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) U2 ⋆
      Limbs6At (sp_b + 192#64) H ⋆ Limbs6At (sp_b + 240#64) s240 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆
      Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆
      Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆
      Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆ F_top)
    (by rw [hs3_sp_bv]; exact sep_mp (by sep_ac) hm3)
    fun Z1Z1Z1 s4 hZ1Z1Z1c hZ1Z1Z1m _ hs4_sp _ _ hs4_df hs4_z hm4 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs4_sp_bv : s4.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs4_sp).trans hs3_sp_bv
  rw [hs3_sp_bv] at hm4
  refine step_mul_mont_stack_out (k := k + 84) ops ⟨hnsp, hnsi, hnbp, hndi⟩ (oa := 192) (ob := 672) (od := 528)
    (oabv := 192#64) (obbv := 672#64) (odbv := 528#64) rfl rfl rfl
    (hstep 84 (by omega)) (by rw [Nat.add_assoc]; exact hstep 85 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 86 (by omega)) (by rw [Nat.add_assoc]; exact hstep 87 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 88 (by omega))
    hHc hZ1c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) U2 ⋆
      Limbs6At (sp_b + 144#64) Z1Z1Z1 ⋆ Limbs6At (sp_b + 240#64) s240 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆
      Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆
      Limbs6At (sp_b + 624#64) raw1.Y ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆ F_top)
    (by rw [hs4_sp_bv]; exact sep_mp (by sep_ac) hm4)
    fun Z3 s5 hZ3c hZ3m _ hs5_sp _ _ hs5_df hs5_z hm5 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs5_sp_bv : s5.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs5_sp).trans hs4_sp_bv
  rw [hs4_sp_bv] at hm5
  refine step_mul_mont_stack_in (k := k + 89) ops ⟨hnsp, hnsi, hnbp, hndi⟩ (oa := 144) (ob := 768) (oabv := 144#64) (obbv := 768#64) rfl rfl
    (hstep 89 (by omega)) (by rw [Nat.add_assoc]; exact hstep 90 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 91 (by omega)) (by rw [Nat.add_assoc]; exact hstep 92 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 93 (by omega))
    hZ1Z1Z1c hY2c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) U2 ⋆
      Limbs6At (sp_b + 192#64) H ⋆ Limbs6At (sp_b + 240#64) s240 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆
      Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆ Limbs6At (sp_b + 528#64) Z3 ⋆
      Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆
      Limbs6At (sp_b + 672#64) raw1.Z ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆ F_top)
    (by rw [hs5_sp_bv]; exact sep_mp (by sep_ac) hm5)
    fun S2 s6 hS2c hS2m hS2_rl hs6_sp _ _ hs6_df hs6_z hm6 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs6_sp_bv : s6.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs6_sp).trans hs5_sp_bv
  rw [hs5_sp_bv] at hm6
  refine step_sub_from_stack_out (k := k + 94) ops (ob := 624) (od := 240) (obbv := 624#64) (odbv := 240#64) rfl rfl
    (hstep 94 (by omega)) (by rw [Nat.add_assoc]; exact hstep 95 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 96 (by omega))
    hS2c hY1c hS2_rl
    (R := Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (sp_b + 96#64) U2 ⋆ Limbs6At (sp_b + 144#64) S2 ⋆ Limbs6At (sp_b + 192#64) H ⋆
      Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆
      Limbs6At (sp_b + 528#64) Z3 ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 672#64) raw1.Z ⋆
      Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆ F_top)
    (by rw [hs6_sp_bv]; exact sep_mp (by sep_ac) hm6)
    fun R_v s7 hRc hRm _ hs7_sp hs7_df hs7_z hm7 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs7_sp_bv : s7.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs7_sp).trans hs6_sp_bv
  rw [hs6_sp_bv] at hm7
  refine step_load_sqr_stack_out (k := k + 97) ops (oa := 192) (od := 288) (oabv := 192#64) (odbv := 288#64) rfl rfl
    (hstep 97 (by omega)) (by rw [Nat.add_assoc]; exact hstep 98 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 99 (by omega)) (by rw [Nat.add_assoc]; exact hstep 100 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 101 (by omega)) (by rw [Nat.add_assoc]; exact hstep 102 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 103 (by omega)) (by rw [Nat.add_assoc]; exact hstep 104 (by omega))
    hHc
    (R := LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) U2 ⋆ Limbs6At (sp_b + 144#64) S2 ⋆
      Limbs6At (sp_b + 240#64) R_v ⋆ Limbs6At (sp_b + 336#64) s336 ⋆ Limbs6At (sp_b + 384#64) s384 ⋆
      Limbs6At (sp_b + 528#64) Z3 ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆
      Limbs6At (sp_b + 672#64) raw1.Z ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆ F_top)
    (by rw [hs7_sp_bv]; exact sep_mp (by sep_ac) hm7)
    fun H2 s8 hH2c hH2m _ hs8_sp hs8_df hs8_z hm8 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs8_sp_bv : s8.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs8_sp).trans hs7_sp_bv
  rw [hs7_sp_bv] at hm8
  refine step_load_sqr_stack_out (k := k + 105) ops (oa := 240) (od := 384) (oabv := 240#64) (odbv := 384#64) rfl rfl
    (hstep 105 (by omega)) (by rw [Nat.add_assoc]; exact hstep 106 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 107 (by omega)) (by rw [Nat.add_assoc]; exact hstep 108 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 109 (by omega)) (by rw [Nat.add_assoc]; exact hstep 110 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 111 (by omega)) (by rw [Nat.add_assoc]; exact hstep 112 (by omega))
    hRc
    (R := LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) U2 ⋆ Limbs6At (sp_b + 144#64) S2 ⋆
      Limbs6At (sp_b + 192#64) H ⋆ Limbs6At (sp_b + 288#64) H2 ⋆ Limbs6At (sp_b + 336#64) s336 ⋆
      Limbs6At (sp_b + 528#64) Z3 ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆
      Limbs6At (sp_b + 672#64) raw1.Z ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆ F_top)
    (by rw [hs8_sp_bv]; exact sep_mp (by sep_ac) hm8)
    fun R2 s9 hR2c hR2m _ hs9_sp hs9_df hs9_z hm9 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs9_sp_bv : s9.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs9_sp).trans hs8_sp_bv
  rw [hs8_sp_bv] at hm9
  refine step_mul_mont_stack_out (k := k + 113) ops ⟨hnsp, hnsi, hnbp, hndi⟩ (oa := 192) (ob := 288) (od := 336)
    (oabv := 192#64) (obbv := 288#64) (odbv := 336#64) rfl rfl rfl
    (hstep 113 (by omega)) (by rw [Nat.add_assoc]; exact hstep 114 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 115 (by omega)) (by rw [Nat.add_assoc]; exact hstep 116 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 117 (by omega))
    hHc hH2c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) U2 ⋆
      Limbs6At (sp_b + 144#64) S2 ⋆ Limbs6At (sp_b + 240#64) R_v ⋆ Limbs6At (sp_b + 384#64) R2 ⋆
      Limbs6At (sp_b + 528#64) Z3 ⋆ Limbs6At (sp_b + 576#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆
      Limbs6At (sp_b + 672#64) raw1.Z ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆ F_top)
    (by rw [hs9_sp_bv]; exact sep_mp (by sep_ac) hm9)
    fun H3 s10 hH3c hH3m _ hs10_sp _ _ hs10_df hs10_z hm10 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs10_sp_bv : s10.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs10_sp).trans hs9_sp_bv
  rw [hs9_sp_bv] at hm10
  refine step_mul_mont_stack_out (k := k + 118) ops ⟨hnsp, hnsi, hnbp, hndi⟩ (oa := 288) (ob := 576) (od := 96)
    (oabv := 288#64) (obbv := 576#64) (odbv := 96#64) rfl rfl rfl
    (hstep 118 (by omega)) (by rw [Nat.add_assoc]; exact hstep 119 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 120 (by omega)) (by rw [Nat.add_assoc]; exact hstep 121 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 122 (by omega))
    hH2c hX1c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 144#64) S2 ⋆
      Limbs6At (sp_b + 192#64) H ⋆ Limbs6At (sp_b + 240#64) R_v ⋆ Limbs6At (sp_b + 336#64) H3 ⋆
      Limbs6At (sp_b + 384#64) R2 ⋆ Limbs6At (sp_b + 528#64) Z3 ⋆ Limbs6At (sp_b + 624#64) raw1.Y ⋆
      Limbs6At (sp_b + 672#64) raw1.Z ⋆ Limbs6At (sp_b + 720#64) raw2.X ⋆ Limbs6At (sp_b + 768#64) raw2.Y ⋆ F_top)
    (by rw [hs10_sp_bv]; exact sep_mp (by sep_ac) hm10)
    fun U1H2 s11 hU1H2c hU1H2m hU1H2_rl hs11_sp _ _ hs11_df hs11_z hm11 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs11_sp_bv : s11.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs11_sp).trans hs10_sp_bv
  rw [hs10_sp_bv] at hm11
  have hs11_z_eq : s11.zmms = zm_saved :=
    hs11_z.trans (hs10_z.trans (hs9_z.trans (hs8_z.trans (hs7_z.trans
      (hs6_z.trans (hs5_z.trans (hs4_z.trans (hs3_z.trans (hs2_z.trans hs1_z)))))))))
  have hs11_df_eq : s11.df = false :=
    hs11_df.trans (hs10_df.trans (hs9_df.trans (hs8_df.trans (hs7_df.trans
      (hs6_df.trans (hs5_df.trans (hs4_df.trans (hs3_df.trans (hs2_df.trans (hs1_df.trans hdf))))))))))
  refine eventually_weaken _ _ _ _ ?_
    (point_add_affine_phase2 hk ops ⟨hnsp, hnsi, hnbp, hndi⟩ (t0 := t) (ra := ra)
      hrep1 hrep2 hpre hlone_align hU1H2c hRc hH3c hR2c hZ3c
      (by rw [hHm, hU2m, hZ1Z1m])
      (by rw [hRm, hS2m, hZ1Z1Z1m, hZ1Z1m]; ring)
      hH2m hH3m hR2m (by rw [hU1H2m]; ring) (by rw [hZ3m]; ring)
      hU1H2_rl hs11_sp_bv halign_b hs11_df_eq
      (by rw [hs11_z_eq]; exact hz_out)
      (by rw [hs11_z_eq]; exact hz_c1)
      (by rw [hs11_z_eq]; exact hz_c2)
      (by dsimp only [F_top] at hm11; exact sep_mp (by dsimp only [sv, sp, sp_b]; sep_ac) hm11))
  rintro st ⟨hpc', res, hrep', hrsp', hdf', hsaved', hm'⟩
  exact ⟨hpc', res, hrep', hrsp', hdf', hsaved', sep_mp (by sep_ac) hm'⟩

theorem ecp_nistz384_point_add_affine_nohw_spec {prog : Program} [WellFormedLayout prog] [Fact p.Prime]
    {k k_sf k_sub k_mul k_sqr : Nat}
    (hk     : AsmE.point_add_affine_nohw.IsInfixAt prog k)
    (hk_sf  : Asm.sub_fromq.IsInfixAt prog k_sf)
    (hk_sub : Asm.subq.IsInfixAt prog k_sub)
    (hk_mul : AsmB.mul_montq.IsInfixAt prog k_mul)
    (hk_sqr : AsmB.sqr_montq.IsInfixAt prog k_sqr)
    (raw1 old : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (lpoly llone ra : Int64)
    (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "ecp_nistz384_point_add_affine_nohw" ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        llone.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hrep1, hrep2, hpre, hlone_al, halign, hdf, hmem⟩
  let ops := affineFieldOpsNohw hk_sf hk_sub hk_mul hk_sqr hlpoly hllone
  refine eventually_weaken _ _ _ _ ?_
    (point_add_affine_core (pointAddAffineProg_nohw_eq.symm ▸ hk) ops validMulReg_nohw
      hrep1 hrep2 hpre hlone_al halign hdf (sep_mp (by sep_ac) hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in1 := AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in2 := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_out := JacAt t.regs.rsi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h) (fun _ h => sep_mp (by sep_ac) h) (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_point_add_affine_nohw_inplace_spec {prog : Program} [WellFormedLayout prog] [Fact p.Prime]
    {k k_sf k_sub k_mul k_sqr : Nat}
    (hk     : AsmE.point_add_affine_nohw.IsInfixAt prog k)
    (hk_sf  : Asm.sub_fromq.IsInfixAt prog k_sf)
    (hk_sub : Asm.subq.IsInfixAt prog k_sub)
    (hk_mul : AsmB.mul_montq.IsInfixAt prog k_mul)
    (hk_sqr : AsmB.sqr_montq.IsInfixAt prog k_sqr)
    (raw1 : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (lpoly llone ra : Int64)
    (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "ecp_nistz384_point_add_affine_nohw" ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        llone.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hrep1, hrep2, heq, hpre, hlone_al, halign, hdf, hmem⟩
  let ops := affineFieldOpsNohw hk_sf hk_sub hk_mul hk_sqr hlpoly hllone
  refine eventually_weaken _ _ _ _ ?_
    (point_add_affine_core (pointAddAffineProg_nohw_eq.symm ▸ hk) ops validMulReg_nohw
      hrep1 hrep2 hpre hlone_al halign hdf (sep_mp (by sep_ac) hmem)
      (P_io := JacAt t.regs.rdi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (R_in1 := AffAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (R_in2 := JacAt t.regs.rdi.toBitVec raw1 ⋆ R)
      (R_out := AffAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (fun _ h => by rw [← heq]; exact sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_point_add_affine_adx_spec {prog : Program} [WellFormedLayout prog] [Fact p.Prime]
    {k k_sf k_sub k_mul k_sqr : Nat}
    (hk     : AsmE.point_add_affine_adx.IsInfixAt prog k)
    (hk_sf  : Asm.sub_fromx.IsInfixAt prog k_sf)
    (hk_sub : Asm.subx.IsInfixAt prog k_sub)
    (hk_mul : AsmB.mul_montx.IsInfixAt prog k_mul)
    (hk_sqr : AsmB.sqr_montx.IsInfixAt prog k_sqr)
    (raw1 old : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (lpoly llone ra : Int64)
    (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "ecp_nistz384_point_add_affine_adx" ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        llone.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hrep1, hrep2, hpre, hlone_al, halign, hdf, hmem⟩
  let ops := affineFieldOpsAdx hk_sf hk_sub hk_mul hk_sqr hlpoly hllone
  refine eventually_weaken _ _ _ _ ?_
    (point_add_affine_core (pointAddAffineProg_adx_eq.symm ▸ hk) ops validMulReg_adx
      hrep1 hrep2 hpre hlone_al halign hdf (sep_mp (by sep_ac) hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in1 := AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_in2 := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_out := JacAt t.regs.rsi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h) (fun _ h => sep_mp (by sep_ac) h) (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

theorem ecp_nistz384_point_add_affine_adx_inplace_spec {prog : Program} [WellFormedLayout prog] [Fact p.Prime]
    {k k_sf k_sub k_mul k_sqr : Nat}
    (hk     : AsmE.point_add_affine_adx.IsInfixAt prog k)
    (hk_sf  : Asm.sub_fromx.IsInfixAt prog k_sf)
    (hk_sub : Asm.subx.IsInfixAt prog k_sub)
    (hk_mul : AsmB.mul_montx.IsInfixAt prog k_mul)
    (hk_sqr : AsmB.sqr_montx.IsInfixAt prog k_sqr)
    (raw1 : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (lpoly llone ra : Int64)
    (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "ecp_nistz384_point_add_affine_adx" ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        llone.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hrep1, hrep2, heq, hpre, hlone_al, halign, hdf, hmem⟩
  let ops := affineFieldOpsAdx hk_sf hk_sub hk_mul hk_sqr hlpoly hllone
  refine eventually_weaken _ _ _ _ ?_
    (point_add_affine_core (pointAddAffineProg_adx_eq.symm ▸ hk) ops validMulReg_adx
      hrep1 hrep2 hpre hlone_al halign hdf (sep_mp (by sep_ac) hmem)
      (P_io := JacAt t.regs.rdi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (R_in1 := AffAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (R_in2 := JacAt t.regs.rdi.toBitVec raw1 ⋆ R)
      (R_out := AffAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (fun _ h => by rw [← heq]; exact sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

end P384.PointAddAffine
