import P384.PointDouble

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.AvxRules
open P384.PointCommon
open P384.PointDouble

namespace P384.PointAddAffine

private theorem aff_or_w128_eq_zero_iff (x y : Limbs6) :
    (((((x.l1 ++ x.l0) ||| (x.l3 ++ x.l2)) ||| (x.l5 ++ x.l4)) |||
      (y.l1 ++ y.l0)) ||| (y.l3 ++ y.l2)) ||| (y.l5 ++ y.l4) = 0#128 ↔
      (x = .zero ∧ y = .zero) := by
  rw [← EccAlgebra.limbs6_or_w128_eq_zero_iff x, ← EccAlgebra.limbs6_or_w128_eq_zero_iff y]
  simp [and_assoc]

theorem step_copy48_u_to_a_ro {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {src : Reg64} {so db doff : Int64}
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
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with
            zmms := ((s.zmms.setLegacy (.xmm .mm0) (x.l1 ++ x.l0)).setLegacy
              (.xmm .mm1) (x.l3 ++ x.l2)).setLegacy (.xmm .mm2) (x.l5 ++ x.l4),
            dmem := m' },
         prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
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
  have hm_src := sep_lift_right hp_src (by ecancel using hmem)
  rw [limbs6At_eq_word128x3 sa x] at hm_src
  refine step_movdqu_rm h0 (val := x.l1 ++ x.l0) (by ecancel using hm_src) ?_
  step_next
  refine step_movdqu_rm h1 (val := x.l3 ++ x.l2) (by dsimp only; rw [hsa16]; ecancel using hm_src) ?_
  step_next
  refine step_movdqu_rm h2 (val := x.l5 ++ x.l4) (by dsimp only; rw [hsa32]; ecancel using hm_src) ?_
  step_next
  rw [limbs6At_eq_word128x3 da old] at hmem
  refine step_movdqa_mr_add h3 (old := old.l1 ++ old.l0) halign
    (by dsimp only [Reg64s.get64, da]; ecancel using hmem) ?_
  intro m0 hm0
  step_next
  dsimp only [Reg64s.get64] at hm0
  xmm_rw at hm0
  refine step_movdqa_mr_add h4 (old := old.l3 ++ old.l2)
    (by dsimp only [Reg64s.get64]; rw [hda16]; exact aligned16_add halign (by decide))
    (by dsimp only [Reg64s.get64]; rw [hda16]; dsimp only [da]; ecancel using hm0) ?_
  intro m1 hm1
  step_next
  dsimp only [Reg64s.get64] at hm1
  rw [hda16] at hm1
  xmm_rw at hm1
  refine step_movdqa_mr_add h5 (old := old.l5 ++ old.l4)
    (by dsimp only [Reg64s.get64]; rw [hda32]; exact aligned16_add halign (by decide))
    (by dsimp only [Reg64s.get64]; rw [hda32]; dsimp only [da]; ecancel using hm1) ?_
  intro m2 hm2
  step_next
  dsimp only [Reg64s.get64] at hm2
  rw [hda32] at hm2
  xmm_rw at hm2
  refine hk m2 ?_
  rw [limbs6At_eq_word128x3 da x]
  dsimp only [da]
  ecancel using hm2

theorem step_load_sqr_stack_out {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {lpoly llone : Int64}
    {oa od : Int64} {oabv odbv : BitVec 64}
    (ops : AffineFieldOps (L := L) (prog := prog) v lpoly llone)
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
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 8)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let sp := s.regs.rsp.toBitVec
  refine step_load6_add_l h0 h1 h2 h3 h4 h5 (by decide) (x := a)
    (by dsimp only [Reg64s.get64]; rw [hoa]; ecancel using hmem) ?_
  refine step_lea_disp h6 ?_
  step_next
  set g1 := (((((s.regs.set64 .r14 a.l0).set64 .r15 a.l1).set64 .r8 a.l2).set64 .r9 a.l3).set64 .r10 a.l4).set64 .r11 a.l5
  have h2_sp : (g1.set64 .rdi (g1.get64 .rsp + od.toBitVec)).rsp = s.regs.rsp :=
    UInt64.eq_of_toBitVec_eq (by dsimp only [g1]; reg64_rw; rfl)
  have h2_di : (g1.set64 .rdi (g1.get64 .rsp + od.toBitVec)).rdi.toBitVec = sp + odbv := by
    dsimp_regs; rw [show g1.rsp = s.regs.rsp from h2_sp, hod]
  refine ops.call_sqr_mont h7 ha (regLimbs_set6 s.regs a)
    (by dsimp only; rw [h2_sp, h2_di]; dsimp only [sp]; ecancel using hmem) ?_
  intro res st hrc hrm hrl hrsp' _ _ hdf' hzmms' hm'
  step_next
  dsimp only at hm'
  rw [h2_sp, h2_di] at hm'
  exact hk res st hrc hrm hrl (hrsp'.trans h2_sp) hdf' hzmms' (by ecancel using hm')

theorem step_sub_from_stack_out {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {lpoly llone : Int64}
    {ob od : Int64} {obbv odbv : BitVec 64}
    (ops : AffineFieldOps (L := L) (prog := prog) v lpoly llone)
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
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 3)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  refine step_lea_disp h0 ?_; step_next
  refine step_lea_disp h1 ?_; step_next
  refine ops.call_sub_from h2 ha hb hreg (by dsimp_regs; rw [hob, hod]; exact hmem) ?_
  intro res st hrc hrm hrl hrsp' _ _ hdf' hzmms' hm'
  step_next
  dsimp_regs at hm'
  rw [hob, hod] at hm'
  exact hk res st hrc hrm hrl hrsp' hdf' hzmms' hm'

theorem step_sub_stack_out {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {lpoly llone : Int64}
    {oa od : Int64} {oabv odbv : BitVec 64}
    (ops : AffineFieldOps (L := L) (prog := prog) v lpoly llone)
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
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 3)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  refine step_lea_disp h0 ?_; step_next
  refine step_lea_disp h1 ?_; step_next
  refine ops.call_sub h2 ha hb hreg (by dsimp_regs; rw [hoa, hod]; exact hmem) ?_
  intro res st hrc hrm hrl hrsp' _ _ hdf' hzmms' hm'
  step_next
  dsimp_regs at hm'
  rw [hoa, hod] at hm'
  exact hk res st hrc hrm hrl hrsp' hdf' hzmms' hm'

theorem owned48_to_limbs6_5 {m : DataMem} {a1 a2 a3 a4 a5 : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Owned 48 a1 ⋆ Owned 48 a2 ⋆ Owned 48 a3 ⋆ Owned 48 a4 ⋆ Owned 48 a5 ⋆ R) :
    ∃ x1 x2 x3 x4 x5 : Limbs6,
      m =⋆ Limbs6At a1 x1 ⋆ Limbs6At a2 x2 ⋆ Limbs6At a3 x3 ⋆ Limbs6At a4 x4 ⋆ Limbs6At a5 x5 ⋆ R := by
  rcases owned48_to_limbs6 (a := a1) (by ecancel using h) with ⟨x1, h1⟩
  rcases owned48_to_limbs6 (a := a2) (by ecancel using h1) with ⟨x2, h2⟩
  rcases owned48_to_limbs6 (a := a3) (by ecancel using h2) with ⟨x3, h3⟩
  rcases owned48_to_limbs6 (a := a4) (by ecancel using h3) with ⟨x4, h4⟩
  rcases owned48_to_limbs6 (a := a5) (by ecancel using h4) with ⟨x5, h5⟩
  exact ⟨x1, x2, x3, x4, x5, by ecancel using h5⟩

theorem limbs6_to_owned48_5 {m : DataMem} {a1 a2 a3 a4 a5 : BitVec 64}
    {x1 x2 x3 x4 x5 : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a1 x1 ⋆ Limbs6At a2 x2 ⋆ Limbs6At a3 x3 ⋆ Limbs6At a4 x4 ⋆ Limbs6At a5 x5 ⋆ R) :
    m =⋆ Owned 48 a1 ⋆ Owned 48 a2 ⋆ Owned 48 a3 ⋆ Owned 48 a4 ⋆ Owned 48 a5 ⋆ R := by
  have h1 := limbs6_to_owned48 (a := a1) (x := x1) (by ecancel using h)
  have h2 := limbs6_to_owned48 (a := a2) (x := x2) (by ecancel using h1)
  have h3 := limbs6_to_owned48 (a := a3) (x := x3) (by ecancel using h2)
  have h4 := limbs6_to_owned48 (a := a4) (x := x4) (by ecancel using h3)
  have h5 := limbs6_to_owned48 (a := a5) (x := x5) (by ecancel using h4)
  ecancel using h5

private theorem owned_split48 {n : Nat} (sp off : BitVec 64) (hn : 56 < n) (hb : n ≤ 2 ^ 64) :
    Owned n (sp + off) = Owned 48 (sp + off) ⋆ Owned (n - 48) (sp + (off + 48#64)) := by
  have h := Owned.split 48 (n - 48) (sp + off) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at h
  rw [h, BitVec.add_assoc]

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
  rw [Reserve, show BitVec.ofNat 64 880 = 880#64 from rfl,
      show sp - 880#64 = sp_b - 8#64 by rw [← hsp_b, BitVec.sub_sub]; rfl,
      show (880 : Nat) = 8 + 872 from rfl, Owned.split 8 872 _ (by omega),
      show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.sub_add_cancel,
      show (872 : Nat) = 48 + 824 from rfl, Owned.split 48 824 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl]
  simp (disch := omega) only [owned_split48, Nat.reduceSub, BitVec.reduceAdd]
  rw [show (56 : Nat) = 8 + 48 from rfl, Owned.split 8 48 _ (by omega),
      show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.add_assoc,
      show sp_b + (816#64 + 8#64) = sp - 48#64 by rw [← hsp_b]; bv_omega]
  ac_rfl

private def pointAddAffineDir (v : FieldVariant) (lblEntry lblBody lblEpi : Label)
    (i : Nat) (d : Directive) : Directive :=
  let call (l : Label) : Directive :=
    ⸨dir| call ❰.rel (.sub (.label l) .after_current_instruction)❱ ⸩
  match i with
  | 0   => .label lblEntry
  | 8   => .label lblBody
  | 70  | 104 | 112 => call v.lblSqrMont
  | 71  => ⸨dir| movq %r14, %❰.low v.mulArgReg .W64❱ ⸩
  | 75  | 83  | 88  | 93  | 117 | 122 | 163 | 168 => call v.lblMulMont
  | 78  | 96  | 155 | 171 => call v.lblSubFrom
  | 79  | 84  => ⸨dir| movq 672(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 89  => ⸨dir| movq 768(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 113 => ⸨dir| movq 288(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 118 => ⸨dir| movq 576(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 152 | 158 => call v.lblSub
  | 159 => ⸨dir| movq 624(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 164 => ⸨dir| movq 240(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 280 => .label lblEpi
  | _   => d

private def pointAddAffineProg (v : FieldVariant) (lblEntry lblBody lblEpi : Label) : Program :=
  AsmE.point_add_affine_nohw.zipIdx.map fun (d, i) =>
    pointAddAffineDir v lblEntry lblBody lblEpi i d

private theorem pointAddAffineProg_nohw_eq :
    pointAddAffineProg variantNohw
      "ecp_nistz384_point_add_affine_nohw" ".Ladd_affineq_body" ".Ladd_affineq_epilogue" =
    AsmE.point_add_affine_nohw := rfl

private theorem pointAddAffineProg_adx_eq :
    pointAddAffineProg variantAdx
      "ecp_nistz384_point_add_affine_adx" ".Ladd_affinex_body" ".Ladd_affinex_epilogue" =
    AsmE.point_add_affine_adx := rfl

private theorem pointAddAffineProg_len (v : FieldVariant) (l0 l1 l2 : Label) :
    (pointAddAffineProg v l0 l1 l2).length = 282 := rfl

private theorem pointAddAffineProg_get {prog : Program} {k : Nat} {v : FieldVariant} {l0 l1 l2 : Label}
    (hk : (prog.drop k).take (pointAddAffineProg v l0 l1 l2).length = pointAddAffineProg v l0 l1 l2)
    (a b : Nat) (hi : a + b < 282 := by omega) :
    prog[k + a + b]? = some (pointAddAffineDir v l0 l1 l2 (a + b) (AsmE.point_add_affine_nohw[a + b]'hi)) := by
  have h1 : ((prog.drop k).take (pointAddAffineProg v l0 l1 l2).length)[a + b]? =
      (pointAddAffineProg v l0 l1 l2)[a + b]? := congrArg (·[a + b]?) hk
  rw [List.getElem?_take_of_lt (by rw [pointAddAffineProg_len]; exact hi), List.getElem?_drop,
      ← Nat.add_assoc] at h1
  rw [h1, List.getElem?_eq_getElem (by rw [pointAddAffineProg_len]; exact hi)]
  simp only [pointAddAffineProg, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]; rfl

private theorem point_add_affine_phase2 {L : Labels} {prog : Program} [WellFormedLayout prog] [Fact p.Prime] {k : Nat}
    {v : FieldVariant} {l0 l1 l2 : Label} {lpoly llone ra : Int64}
    (hk : (prog.drop k).take (pointAddAffineProg v l0 l1 l2).length = pointAddAffineProg v l0 l1 l2)
    (ops : AffineFieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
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
    Eventually (step1 prog.toExecutable L)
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
  have hY1c : raw1.Y.Canonical := hrep1.2.1
  let hstep (a b : Nat) (hi : a + b < 282 := by omega) := pointAddAffineProg_get hk a b hi
  refine step_fragment_slice (sub := inlineMulBy2Prog) (k := k + 123) (k' := k + 150)
    (inlineMulBy2_spec U1H2 lpoly _ ops.hlpoly)
    ⟨hU1H2c, hreg, by ecancel using hmem⟩ ?_
    (by rw [show inlineMulBy2Prog.length = 27 from rfl])
    (slice_of_slice hk (sub := inlineMulBy2Prog) (off := 123) rfl (by rw [pointAddAffineProg_len]; decide))
  rintro s1 ⟨twoU1H2, h2Uc, h2Um, h2U_rl, hs1_sp, _, _, hs1_df, hs1_z, hs1_m⟩
  have hs1_sp_bv : s1.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs1_sp).trans hrsp
  refine step_sub_stack_out (k := k + 150) ops (oa := 384) (od := 432) (oabv := 384#64) (odbv := 432#64) rfl rfl
    (hstep 150 0) (hstep 150 1) (hstep 150 2) hR2c h2Uc h2U_rl
    (by rw [hs1_sp_bv, hs1_m]; dsimp only [sp, sp_b]; ecancel using hmem) ?_
  intro X3t s2 hX3tc hX3tm hX3t_rl hs2_sp hs2_df hs2_z hm2
  step_rsp hs2_sp_bv hs2_sp hs1_sp_bv hm2
  refine step_sub_from_stack_out (k := k + 153) ops (ob := 336) (od := 432) (obbv := 336#64) (odbv := 432#64) rfl rfl
    (hstep 153 0) (hstep 153 1) (hstep 153 2) hX3tc hH3c hX3t_rl
    (by rw [hs2_sp_bv]; ecancel using hm2) ?_
  intro X3 s3 hX3c hX3m hX3_rl hs3_sp hs3_df hs3_z hm3
  step_rsp hs3_sp_bv hs3_sp hs2_sp_bv hm3
  refine step_sub_stack_out (k := k + 156) ops (oa := 96) (od := 192) (oabv := 96#64) (odbv := 192#64) rfl rfl
    (hstep 156 0) (hstep 156 1) (hstep 156 2) hU1H2c hX3c hX3_rl
    (by rw [hs3_sp_bv]; ecancel using hm3) ?_
  intro UmX s4 hUmXc hUmXm _ hs4_sp hs4_df hs4_z hm4
  step_rsp hs4_sp_bv hs4_sp hs3_sp_bv hm4
  refine step_mul_mont_stack_out (k := k + 159) ops hv (oa := 336) (ob := 624) (od := 144)
    (oabv := 336#64) (obbv := 624#64) (odbv := 144#64) rfl rfl rfl
    (hstep 159 0) (hstep 159 1) (hstep 159 2) (hstep 159 3) (hstep 159 4) hH3c hY1c
    (by rw [hs4_sp_bv]; ecancel using hm4) ?_
  intro Y1H3 s5 hY1H3c hY1H3m _ hs5_sp _ _ hs5_df hs5_z hm5
  step_rsp hs5_sp_bv hs5_sp hs4_sp_bv hm5
  refine step_mul_mont_stack_in (k := k + 164) ops hv (oa := 192) (ob := 240) (oabv := 192#64) (obbv := 240#64) rfl rfl
    (hstep 164 0) (hstep 164 1) (hstep 164 2) (hstep 164 3) (hstep 164 4) hUmXc hRc
    (by rw [hs5_sp_bv]; ecancel using hm5) ?_
  intro Rm s6 hRmc hRmm hRm_rl hs6_sp _ _ hs6_df hs6_z hm6
  step_rsp hs6_sp_bv hs6_sp hs5_sp_bv hm6
  refine step_sub_from_stack_out (k := k + 169) ops (ob := 144) (od := 480) (obbv := 144#64) (odbv := 480#64) rfl rfl
    (hstep 169 0) (hstep 169 1) (hstep 169 2) hRmc hY1H3c hRm_rl
    (by rw [hs6_sp_bv]; ecancel using hm6) ?_
  intro Y3 s7 hY3c hY3m _ hs7_sp hs7_df hs7_z hm7
  step_rsp hs7_sp_bv hs7_sp hs6_sp_bv hm7
  have hs7_z_eq : s7.zmms = s.zmms := by rw [hs7_z, hs6_z, hs5_z, hs4_z, hs3_z, hs2_z, hs1_z]
  refine step_movq_xmm_r64 (hstep 172 0) ?_; step_next
  have hdi_173 : (s7.regs.set64 .rdi ((s7.zmms.get (.xmm .mm0)).take 64)).rdi.toBitVec = out_ptr := by
    dsimp_regs; rw [hs7_z_eq]; exact hz0
  have hrsp_173 : (s7.regs.set64 .rdi ((s7.zmms.get (.xmm .mm0)).take 64)).rsp.toBitVec = sp_b := hs7_sp_bv
  let c1 := decide (raw1.Z = .zero)
  let c2 := decide (raw2.X = .zero ∧ raw2.Y = .zero)
  refine step_ct_select48_rip (k := k + 173) (lbl := ".LONE_mont") (laddr := llone)
    (d3 := 528) (d1 := 672) (dout := 96) ops.hllone
    (hstep 173 0) (hstep 173 1) (hstep 173 2) (hstep 173 3) (hstep 173 4) (hstep 173 5)
    (hstep 173 6) (hstep 173 7) (hstep 173 8) (hstep 173 9) (hstep 173 10) (hstep 173 11)
    (hstep 173 12) (hstep 173 13) (hstep 173 14) (hstep 173 15) (hstep 173 16) (hstep 173 17)
    (hstep 173 18) (hstep 173 19) (hstep 173 20) (hstep 173 21) (hstep 173 22) (hstep 173 23)
    (hstep 173 24) (hstep 173 25) (hstep 173 26) (hstep 173 27) (hstep 173 28) (hstep 173 29)
    (hstep 173 30) (hstep 173 31) (hstep 173 32)
    (c1 := c1) (c2 := c2) (x3 := Z3) (x2 := Limbs6.LONE_mont) (x1 := raw1.Z) (old := old.Z)
    (by rw [hs7_z_eq]; exact hz5) (by rw [hs7_z_eq]; exact hz4)
    (by rw [hrsp_173, show (528 : Int64).toBitVec = 528#64 from rfl]; exact aligned16_add halign (by decide))
    hlone_align
    (by rw [hrsp_173, show (672 : Int64).toBitVec = 672#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, hdi_173, show (528 : Int64).toBitVec = 528#64 from rfl,
            show (672 : Int64).toBitVec = 672#64 from rfl, show (96 : Int64).toBitVec = 96#64 from rfl]
        dsimp only [JacAt, LONE_montAt, out_ptr] at hm7 ⊢
        ecancel using hm7) ?_
  intro z8 m8 hz8_5 hz8_4 hm8
  step_next
  rw [hrsp_173, hdi_173, show (528 : Int64).toBitVec = 528#64 from rfl,
      show (672 : Int64).toBitVec = 672#64 from rfl, show (96 : Int64).toBitVec = 96#64 from rfl] at hm8
  let resZ := if c2 then raw1.Z else if c1 then Limbs6.LONE_mont else Z3
  refine step_ct_select48_mem (k := k + 206) (d3 := 432) (d2 := 720) (d1 := 576) (dout := 0)
    (hstep 206 0) (hstep 206 1) (hstep 206 2) (hstep 206 3) (hstep 206 4) (hstep 206 5)
    (hstep 206 6) (hstep 206 7) (hstep 206 8) (hstep 206 9) (hstep 206 10) (hstep 206 11)
    (hstep 206 12) (hstep 206 13) (hstep 206 14) (hstep 206 15) (hstep 206 16) (hstep 206 17)
    (hstep 206 18) (hstep 206 19) (hstep 206 20) (hstep 206 21) (hstep 206 22) (hstep 206 23)
    (hstep 206 24) (hstep 206 25) (hstep 206 26) (hstep 206 27) (hstep 206 28) (hstep 206 29)
    (hstep 206 30) (hstep 206 31) (hstep 206 32)
    (c1 := c1) (c2 := c2) (x3 := X3) (x2 := raw2.X) (x1 := raw1.X) (old := old.X)
    hz8_5 hz8_4
    (by rw [hrsp_173, show (432 : Int64).toBitVec = 432#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, show (720 : Int64).toBitVec = 720#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, show (576 : Int64).toBitVec = 576#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, hdi_173, show (432 : Int64).toBitVec = 432#64 from rfl,
            show (720 : Int64).toBitVec = 720#64 from rfl, show (576 : Int64).toBitVec = 576#64 from rfl,
            show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        ecancel using hm8) ?_
  intro z9 m9 hz9_5 hz9_4 hm9
  step_next
  rw [hrsp_173, hdi_173, show (432 : Int64).toBitVec = 432#64 from rfl,
      show (720 : Int64).toBitVec = 720#64 from rfl, show (576 : Int64).toBitVec = 576#64 from rfl,
      show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at hm9
  let resX := if c2 then raw1.X else if c1 then raw2.X else X3
  refine step_ct_select48_mem (k := k + 239) (d3 := 480) (d2 := 768) (d1 := 624) (dout := 48)
    (hstep 239 0) (hstep 239 1) (hstep 239 2) (hstep 239 3) (hstep 239 4) (hstep 239 5)
    (hstep 239 6) (hstep 239 7) (hstep 239 8) (hstep 239 9) (hstep 239 10) (hstep 239 11)
    (hstep 239 12) (hstep 239 13) (hstep 239 14) (hstep 239 15) (hstep 239 16) (hstep 239 17)
    (hstep 239 18) (hstep 239 19) (hstep 239 20) (hstep 239 21) (hstep 239 22) (hstep 239 23)
    (hstep 239 24) (hstep 239 25) (hstep 239 26) (hstep 239 27) (hstep 239 28) (hstep 239 29)
    (hstep 239 30) (hstep 239 31) (hstep 239 32)
    (c1 := c1) (c2 := c2) (x3 := Y3) (x2 := raw2.Y) (x1 := raw1.Y) (old := old.Y)
    hz9_5 hz9_4
    (by rw [hrsp_173, show (480 : Int64).toBitVec = 480#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, show (768 : Int64).toBitVec = 768#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, show (624 : Int64).toBitVec = 624#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_173, hdi_173, show (480 : Int64).toBitVec = 480#64 from rfl,
            show (768 : Int64).toBitVec = 768#64 from rfl, show (624 : Int64).toBitVec = 624#64 from rfl,
            show (48 : Int64).toBitVec = 48#64 from rfl]
        ecancel using hm9) ?_
  intro z10 m10 _ _ hm10
  step_next
  rw [hrsp_173, hdi_173, show (480 : Int64).toBitVec = 480#64 from rfl,
      show (768 : Int64).toBitVec = 768#64 from rfl, show (624 : Int64).toBitVec = 624#64 from rfl,
      show (48 : Int64).toBitVec = 48#64 from rfl] at hm10
  let resY := if c2 then raw1.Y else if c1 then raw2.Y else Y3
  refine step_lea_disp (hstep 272 0) ?_; step_next
  let res : RawJacobianPoint := ⟨resX, resY, resZ⟩
  have hres_eq : res =
      if raw2.X = .zero ∧ raw2.Y = .zero then raw1
      else if raw1.Z = .zero then ⟨raw2.X, raw2.Y, .LONE_mont⟩
      else ⟨X3, Y3, Z3⟩ := by
    dsimp only [res, resX, resY, resZ, c1, c2]
    split_ifs <;> simp_all
  have hrep_res : JacobianRep res (P + Q.toJacobian) := by
    rw [hres_eq]
    refine EccAlgebra.point_add_affine_algebra hrep1 hrep2 hpre hX3c hY3c hZ3c
      (by rw [hZ3m, hHm])
      (by rw [hX3m, hX3tm, h2Um, hR2m, hU1H2m, hH3m, hH2m, hHm, hRm])
      (by rw [hY3m, hRmm, hUmXm, hY1H3m, hU1H2m, hH3m, hH2m, hHm, hRm]; ring)
  have h05 := limbs6_to_owned48_5
    (a1 := sp_b + 96#64) (a2 := sp_b + 144#64) (a3 := sp_b + 192#64) (a4 := sp_b + 240#64) (a5 := sp_b + 288#64)
    (by ecancel using hm10)
  have h10 := limbs6_to_owned48_5
    (a1 := sp_b + 336#64) (a2 := sp_b + 384#64) (a3 := sp_b + 432#64) (a4 := sp_b + 480#64) (a5 := sp_b + 528#64)
    (by ecancel using h05)
  have h15 := limbs6_to_owned48_5
    (a1 := sp_b + 576#64) (a2 := sp_b + 624#64) (a3 := sp_b + 672#64) (a4 := sp_b + 720#64) (a5 := sp_b + 768#64)
    (by ecancel using h10)
  have hdf7 : s7.df = false := by rw [hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
  refine step_call_slice (sub := restore6AndRetProg l2) (k := k + 273)
    (restore6_and_ret_spec (t0 := t0) (ra := ra))
    ⟨by dsimp_regs; rw [hs7_sp_bv, show (872 : Int64).toBitVec = 872#64 from rfl, BitVec.sub_add_cancel],
     hdf7, by ecancel using h15⟩ ?_
    (slice_of_slice hk (sub := restore6AndRetProg l2) (off := 273) rfl
      (by rw [pointAddAffineProg_len]; exact Nat.le_refl 282))
  rintro s' ⟨hrsp', hdf', hsaved', hm'⟩
  refine ⟨rfl, res, hrep_res, hrsp', hdf', hsaved', ?_⟩
  rw [reserve880_eq sp]
  dsimp only [JacAt, LONE_montAt, res, resX, resY, resZ, sp, sp_b, out_ptr] at hm' ⊢
  ecancel using hm'

private theorem point_add_affine_core {L : Labels} {prog : Program} [WellFormedLayout prog] [Fact p.Prime] {k : Nat}
    {v : FieldVariant} {l0 l1 l2 : Label} {lpoly llone ra : Int64}
    (hk : (prog.drop k).take (pointAddAffineProg v l0 l1 l2).length = pointAddAffineProg v l0 l1 l2)
    (ops : AffineFieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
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
    Eventually (step1 prog.toExecutable L)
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
  have hX1c : raw1.X.Canonical := hrep1.1
  have hY1c : raw1.Y.Canonical := hrep1.2.1
  have hZ1c : raw1.Z.Canonical := hrep1.2.2.1
  have hX2c : raw2.X.Canonical := hrep2.1
  have hY2c : raw2.Y.Canonical := hrep2.2.1
  let hstep (a b : Nat) (hi : a + b < 282 := by omega) := pointAddAffineProg_get hk a b hi
  have halign_b : sp_b.toNat % 16 = 0 := aligned16_of_sub (n := 872) haligned (by decide) (by decide)
  rw [reserve880_eq sp] at hmem
  rw [show k = k + 0 from rfl]
  refine step_label (hstep 0 0) ?_; step_next
  refine step_fragment_slice (sub := push6CalleeSavedProg) (k := k + 1) (k' := k + 7)
    push6_callee_saved_spec (by ecancel using hmem) ?_
    (by rw [show push6CalleeSavedProg.length = 6 from rfl])
    (slice_of_slice hk (sub := push6CalleeSavedProg) (off := 1) rfl (by rw [pointAddAffineProg_len]; decide))
  rintro s_p ⟨m_p, rfl, hm_p⟩
  refine step_sub_ri (hstep 7 0) ?_; intro _; step_next
  refine step_label (hstep 8 0) ?_; step_next
  have hrsp_b : ((t.regs.set64 .rsp (t.regs.rsp.toBitVec - 48#64)).set64 .rsp
      ((t.regs.set64 .rsp (t.regs.rsp.toBitVec - 48#64)).get64 .rsp - (824 : Int64).toBitVec)).rsp.toBitVec = sp_b := by
    dsimp_regs; dsimp only [sp_b, sp]
    rw [show (824 : Int64).toBitVec = 824#64 from rfl, BitVec.sub_sub]; rfl
  rcases owned48_to_limbs6_5
    (a1 := sp_b + 96#64) (a2 := sp_b + 144#64) (a3 := sp_b + 192#64) (a4 := sp_b + 240#64) (a5 := sp_b + 288#64)
    (by ecancel using hm_p) with ⟨s96, s144, s192, s240, s288, hm_p1⟩
  rcases owned48_to_limbs6_5
    (a1 := sp_b + 336#64) (a2 := sp_b + 384#64) (a3 := sp_b + 432#64) (a4 := sp_b + 480#64) (a5 := sp_b + 528#64)
    (by ecancel using hm_p1) with ⟨s336, s384, s432, s480, s528, hm_p2⟩
  rcases owned48_to_limbs6_5
    (a1 := sp_b + 576#64) (a2 := sp_b + 624#64) (a3 := sp_b + 672#64) (a4 := sp_b + 720#64) (a5 := sp_b + 768#64)
    (by ecancel using hm_p2) with ⟨s576, s624, s672, s720, s768, hm0⟩
  refine step_copy48_u_to_a_ro (k := k + 9) (src := .rsi) (so := 0) (db := 576) (doff := 0)
    (hstep 9 0) (hstep 9 1) (hstep 9 2) (hstep 9 3) (hstep 9 4) (hstep 9 5)
    (x := raw1.X) (old := s576) (P_io := P_io)
    (by dsimp only; rw [hrsp_b, show ((576 : Int64) + 0).toBitVec = 576#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((576 : Int64) + 0).toBitVec = 576#64 from rfl]; ecancel using hm0)
    (fun _ h => by
      dsimp_regs; rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
      have h1 := hp_in1 _ h; dsimp only [JacAt] at h1; ecancel using h1) ?_
  intro mc1 hmc1
  step_next
  rw [hrsp_b, show ((576 : Int64) + 0).toBitVec = 576#64 from rfl] at hmc1
  refine step_copy48_u_to_a_ro (k := k + 15) (src := .rsi) (so := 48) (db := 576) (doff := 48)
    (hstep 15 0) (hstep 15 1) (hstep 15 2) (hstep 15 3) (hstep 15 4) (hstep 15 5)
    (x := raw1.Y) (old := s624) (P_io := P_io)
    (by dsimp only; rw [hrsp_b, show ((576 : Int64) + 48).toBitVec = 624#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((576 : Int64) + 48).toBitVec = 624#64 from rfl]; ecancel using hmc1)
    (fun _ h => by
      dsimp_regs; rw [show (48 : Int64).toBitVec = 48#64 from rfl]
      have h1 := hp_in1 _ h; dsimp only [JacAt] at h1; ecancel using h1) ?_
  intro mc2 hmc2
  step_next
  rw [hrsp_b, show ((576 : Int64) + 48).toBitVec = 624#64 from rfl] at hmc2
  refine step_copy48_u_to_a_ro (k := k + 21) (src := .rsi) (so := 96) (db := 576) (doff := 96)
    (hstep 21 0) (hstep 21 1) (hstep 21 2) (hstep 21 3) (hstep 21 4) (hstep 21 5)
    (x := raw1.Z) (old := s672) (P_io := P_io)
    (by dsimp only; rw [hrsp_b, show ((576 : Int64) + 96).toBitVec = 672#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((576 : Int64) + 96).toBitVec = 672#64 from rfl]; ecancel using hmc2)
    (fun _ h => by
      dsimp_regs; rw [show (96 : Int64).toBitVec = 96#64 from rfl]
      have h1 := hp_in1 _ h; dsimp only [JacAt] at h1; ecancel using h1) ?_
  intro mc3 hmc3
  step_next
  rw [hrsp_b, show ((576 : Int64) + 96).toBitVec = 672#64 from rfl] at hmc3
  refine step_movdqa_rr (hstep 27 0) ?_; step_next
  refine step_por_rr (hstep 28 0) ?_; step_next
  refine step_por_rr (hstep 29 0) ?_; step_next
  let z1_or := ((raw1.Z.l1 ++ raw1.Z.l0) ||| (raw1.Z.l3 ++ raw1.Z.l2)) ||| (raw1.Z.l5 ++ raw1.Z.l4)
  refine abstract_zmms fun zm1 hzm1 => ?_
  have hzm1_5 : zm1.get (.xmm .mm5) = z1_or := by dsimp only [z1_or]; rw [hzm1]; xmm_rw
  clear hzm1
  refine step_copy48_u_to_a_ro (k := k + 30) (src := .rdx) (so := 0) (db := 720) (doff := 0)
    (hstep 30 0) (hstep 30 1) (hstep 30 2) (hstep 30 3) (hstep 30 4) (hstep 30 5)
    (x := raw2.X) (old := s720) (P_io := P_io)
    (by dsimp only; rw [hrsp_b, show ((720 : Int64) + 0).toBitVec = 720#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((720 : Int64) + 0).toBitVec = 720#64 from rfl]; ecancel using hmc3)
    (fun _ h => by
      dsimp_regs; rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
      have h1 := hp_in2 _ h; dsimp only [AffAt] at h1; ecancel using h1) ?_
  intro mc4 hmc4
  step_next
  rw [hrsp_b, show ((720 : Int64) + 0).toBitVec = 720#64 from rfl] at hmc4
  refine step_movdqa_rr (hstep 36 0) ?_; step_next
  refine step_por_rr (hstep 37 0) ?_; step_next
  refine step_por_rr (hstep 38 0) ?_; step_next
  let x2_or := ((raw2.X.l1 ++ raw2.X.l0) ||| (raw2.X.l3 ++ raw2.X.l2)) ||| (raw2.X.l5 ++ raw2.X.l4)
  refine abstract_zmms fun zm2 hzm2 => ?_
  have hzm2_5 : zm2.get (.xmm .mm5) = z1_or := by rw [hzm2]; xmm_rw; exact hzm1_5
  have hzm2_4 : zm2.get (.xmm .mm4) = x2_or := by dsimp only [x2_or]; rw [hzm2]; xmm_rw
  clear hzm2
  refine step_copy48_u_to_a_ro (k := k + 39) (src := .rdx) (so := 48) (db := 720) (doff := 48)
    (hstep 39 0) (hstep 39 1) (hstep 39 2) (hstep 39 3) (hstep 39 4) (hstep 39 5)
    (x := raw2.Y) (old := s768) (P_io := P_io)
    (by dsimp only; rw [hrsp_b, show ((720 : Int64) + 48).toBitVec = 768#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((720 : Int64) + 48).toBitVec = 768#64 from rfl]; ecancel using hmc4)
    (fun _ h => by
      dsimp_regs; rw [show (48 : Int64).toBitVec = 48#64 from rfl]
      have h1 := hp_in2 _ h; dsimp only [AffAt] at h1; ecancel using h1) ?_
  intro mc5 hmc5
  step_next
  rw [hrsp_b, show ((720 : Int64) + 48).toBitVec = 768#64 from rfl] at hmc5
  have hmc5_out := sep_lift_right hp_out (by ecancel using hmc5)
  refine step_por_rr (hstep 45 0) ?_; step_next
  refine step_por_rr (hstep 46 0) ?_; step_next
  refine step_por_rr (hstep 47 0) ?_; step_next
  let q_or := ((x2_or ||| (raw2.Y.l1 ++ raw2.Y.l0)) ||| (raw2.Y.l3 ++ raw2.Y.l2)) ||| (raw2.Y.l5 ++ raw2.Y.l4)
  refine abstract_zmms fun zm3 hzm3 => ?_
  have hzm3_5 : zm3.get (.xmm .mm5) = z1_or := by rw [hzm3]; xmm_rw; exact hzm2_5
  have hzm3_4 : zm3.get (.xmm .mm4) = q_or := by dsimp only [q_or]; rw [hzm3]; xmm_rw; rw [hzm2_4]
  clear hzm3
  refine step_sse_is_zero_mask (k := k + 48) (Or.inr rfl)
    (hstep 48 0) (hstep 48 1) (hstep 48 2) (hstep 48 3) (hstep 48 4) (hstep 48 5) (hstep 48 6)
    hzm3_5 ?_
  intro zm4 hzm4_5 hzm4_o
  step_next
  have hzm4_4 : zm4.get (.xmm .mm4) = q_or := (hzm4_o .mm4 (by decide) (by decide)).trans hzm3_4
  refine step_sse_is_zero_mask (k := k + 55) (Or.inl rfl)
    (hstep 55 0) (hstep 55 1) (hstep 55 2) (hstep 55 3) (hstep 55 4) (hstep 55 5) (hstep 55 6)
    hzm4_4 ?_
  intro zm5 hzm5_4 hzm5_o
  step_next
  have hzm5_5 : zm5.get (.xmm .mm5) = if (z1_or == 0#128) then BitVec.allOnes 128 else 0#128 :=
    (hzm5_o .mm5 (by decide) (by decide)).trans hzm4_5
  refine step_movq_r64_xmm (hstep 62 0) ?_; step_next
  refine abstract_zmms fun zm_saved hzm_s => ?_
  have hz_out : (zm_saved.get (.xmm .mm0)).take 64 = t.regs.rdi.toBitVec := by
    rw [hzm_s, get_xmm_setLegacy_self, take64_zeroExtend64_128]; rfl
  have hz_c1 : zm_saved.get (.xmm .mm5) = if decide (raw1.Z = .zero) then BitVec.allOnes 128 else 0#128 := by
    rw [hzm_s, get_xmm_setLegacy_ne _ (by decide), hzm5_5,
      show (z1_or == 0#128) = decide (raw1.Z = .zero) by
        apply Bool.eq_iff_iff.mpr; simpa only [beq_iff_eq, decide_eq_true_eq] using EccAlgebra.limbs6_or_w128_eq_zero_iff raw1.Z]
  have hz_c2 : zm_saved.get (.xmm .mm4) = if decide (raw2.X = .zero ∧ raw2.Y = .zero) then BitVec.allOnes 128 else 0#128 := by
    rw [hzm_s, get_xmm_setLegacy_ne _ (by decide), hzm5_4,
      show (q_or == 0#128) = decide (raw2.X = .zero ∧ raw2.Y = .zero) by
        apply Bool.eq_iff_iff.mpr; simpa only [beq_iff_eq, decide_eq_true_eq] using aff_or_w128_eq_zero_iff raw2.X raw2.Y]
  clear hzm_s
  refine step_load_sqr_stack_out (k := k + 63) ops (oa := 672) (od := 144) (oabv := 672#64) (odbv := 144#64) rfl rfl
    (hstep 63 0) (hstep 63 1) (hstep 63 2) (hstep 63 3) (hstep 63 4) (hstep 63 5) (hstep 63 6) (hstep 63 7)
    hZ1c (by dsimp only; rw [hrsp_b]; ecancel using hmc5_out) ?_
  intro Z1Z1 s1 hZ1Z1c hZ1Z1m hZ1Z1_rl hs1_sp hs1_df hs1_z hm1
  step_rsp hs1_sp_bv hs1_sp hrsp_b hm1
  have ⟨hnsp, hnsi, hnbp, hndi⟩ := hv
  refine step_mov_rr (hstep 71 0) ?_; step_next
  refine step_lea_disp (hstep 72 0) ?_; step_next
  refine step_lea_disp (hstep 73 0) ?_; step_next
  refine step_lea_disp (hstep 74 0) ?_; step_next
  set g := (((s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).set64 .rbp _).set64 .rsi _).set64 .rdi _
  have hs1_r14 : s1.regs.get64 .r14 = Z1Z1.l0 := by rw [← hZ1Z1_rl]; rfl
  have hsp1_71 : (s1.regs.set64 v.mulArgReg (s1.regs.get64 .r14)).get64 .rsp = sp_b := by
    rw [get64_set64_ne _ hnsp]; exact hs1_sp_bv
  have hsp_75 : g.rsp = s1.regs.rsp := by
    apply UInt64.eq_of_toBitVec_eq; show g.get64 .rsp = s1.regs.rsp.toBitVec
    dsimp only [g]; reg64_rw; rw [hsp1_71, hs1_sp_bv]
  have hsi_75 : g.rsi.toBitVec = sp_b + 720#64 := by
    show g.get64 .rsi = sp_b + 720#64; dsimp only [g]; reg64_rw; rw [hsp1_71]; rfl
  have hbp_75 : g.rbp.toBitVec = sp_b + 144#64 := by
    show g.get64 .rbp = sp_b + 144#64; dsimp only [g]; reg64_rw; rw [hsp1_71]; rfl
  have hdi_75 : g.rdi.toBitVec = sp_b + 96#64 := by
    show g.get64 .rdi = sp_b + 96#64; dsimp only [g]; reg64_rw; rw [hsp1_71]; rfl
  refine ops.call_mul_mont (hstep 75 0) hX2c hZ1Z1c
    (by dsimp only [g]; rw [get64_set64_ne _ hndi.symm, get64_set64_ne _ hnsi.symm,
          get64_set64_ne _ hnbp.symm, get64_set64_self, hs1_r14])
    (by dsimp only; rw [hsp_75, hs1_sp_bv]; ecancel using hm1)
    (by intro _ h; ecancel using h)
    (by intro _ h; dsimp only; rw [hsi_75]; ecancel using h)
    (by intro _ h; dsimp only; rw [hbp_75]; ecancel using h)
    (by intro _ h; dsimp only; rw [hdi_75]; ecancel using h) ?_
  intro U2 s2 hU2c hU2m hU2_rl hs2_sp _ _ hs2_df hs2_z hm2
  step_next
  have hs2_sp_bv : s2.regs.rsp.toBitVec = sp_b :=
    ((congrArg UInt64.toBitVec hs2_sp).trans (congrArg UInt64.toBitVec hsp_75)).trans hs1_sp_bv
  rw [hsp_75, hs1_sp_bv, hdi_75] at hm2
  refine step_sub_from_stack_out (k := k + 76) ops (ob := 576) (od := 192) (obbv := 576#64) (odbv := 192#64) rfl rfl
    (hstep 76 0) (hstep 76 1) (hstep 76 2) hU2c hX1c hU2_rl
    (by rw [hs2_sp_bv]; ecancel using hm2) ?_
  intro H s3 hHc hHm _ hs3_sp hs3_df hs3_z hm3
  step_rsp hs3_sp_bv hs3_sp hs2_sp_bv hm3
  refine step_mul_mont_stack_in (k := k + 79) ops hv (oa := 144) (ob := 672) (oabv := 144#64) (obbv := 672#64) rfl rfl
    (hstep 79 0) (hstep 79 1) (hstep 79 2) (hstep 79 3) (hstep 79 4) hZ1Z1c hZ1c
    (by rw [hs3_sp_bv]; ecancel using hm3) ?_
  intro Z1Z1Z1 s4 hZ1Z1Z1c hZ1Z1Z1m _ hs4_sp _ _ hs4_df hs4_z hm4
  step_rsp hs4_sp_bv hs4_sp hs3_sp_bv hm4
  refine step_mul_mont_stack_out (k := k + 84) ops hv (oa := 192) (ob := 672) (od := 528)
    (oabv := 192#64) (obbv := 672#64) (odbv := 528#64) rfl rfl rfl
    (hstep 84 0) (hstep 84 1) (hstep 84 2) (hstep 84 3) (hstep 84 4) hHc hZ1c
    (by rw [hs4_sp_bv]; ecancel using hm4) ?_
  intro Z3 s5 hZ3c hZ3m _ hs5_sp _ _ hs5_df hs5_z hm5
  step_rsp hs5_sp_bv hs5_sp hs4_sp_bv hm5
  refine step_mul_mont_stack_in (k := k + 89) ops hv (oa := 144) (ob := 768) (oabv := 144#64) (obbv := 768#64) rfl rfl
    (hstep 89 0) (hstep 89 1) (hstep 89 2) (hstep 89 3) (hstep 89 4) hZ1Z1Z1c hY2c
    (by rw [hs5_sp_bv]; ecancel using hm5) ?_
  intro S2 s6 hS2c hS2m hS2_rl hs6_sp _ _ hs6_df hs6_z hm6
  step_rsp hs6_sp_bv hs6_sp hs5_sp_bv hm6
  refine step_sub_from_stack_out (k := k + 94) ops (ob := 624) (od := 240) (obbv := 624#64) (odbv := 240#64) rfl rfl
    (hstep 94 0) (hstep 94 1) (hstep 94 2) hS2c hY1c hS2_rl
    (by rw [hs6_sp_bv]; ecancel using hm6) ?_
  intro R_v s7 hRc hRm _ hs7_sp hs7_df hs7_z hm7
  step_rsp hs7_sp_bv hs7_sp hs6_sp_bv hm7
  refine step_load_sqr_stack_out (k := k + 97) ops (oa := 192) (od := 288) (oabv := 192#64) (odbv := 288#64) rfl rfl
    (hstep 97 0) (hstep 97 1) (hstep 97 2) (hstep 97 3) (hstep 97 4) (hstep 97 5) (hstep 97 6) (hstep 97 7)
    hHc (by rw [hs7_sp_bv]; ecancel using hm7) ?_
  intro H2 s8 hH2c hH2m _ hs8_sp hs8_df hs8_z hm8
  step_rsp hs8_sp_bv hs8_sp hs7_sp_bv hm8
  refine step_load_sqr_stack_out (k := k + 105) ops (oa := 240) (od := 384) (oabv := 240#64) (odbv := 384#64) rfl rfl
    (hstep 105 0) (hstep 105 1) (hstep 105 2) (hstep 105 3) (hstep 105 4) (hstep 105 5) (hstep 105 6) (hstep 105 7)
    hRc (by rw [hs8_sp_bv]; ecancel using hm8) ?_
  intro R2 s9 hR2c hR2m _ hs9_sp hs9_df hs9_z hm9
  step_rsp hs9_sp_bv hs9_sp hs8_sp_bv hm9
  refine step_mul_mont_stack_out (k := k + 113) ops hv (oa := 192) (ob := 288) (od := 336)
    (oabv := 192#64) (obbv := 288#64) (odbv := 336#64) rfl rfl rfl
    (hstep 113 0) (hstep 113 1) (hstep 113 2) (hstep 113 3) (hstep 113 4) hHc hH2c
    (by rw [hs9_sp_bv]; ecancel using hm9) ?_
  intro H3 s10 hH3c hH3m _ hs10_sp _ _ hs10_df hs10_z hm10
  step_rsp hs10_sp_bv hs10_sp hs9_sp_bv hm10
  refine step_mul_mont_stack_out (k := k + 118) ops hv (oa := 288) (ob := 576) (od := 96)
    (oabv := 288#64) (obbv := 576#64) (odbv := 96#64) rfl rfl rfl
    (hstep 118 0) (hstep 118 1) (hstep 118 2) (hstep 118 3) (hstep 118 4) hH2c hX1c
    (by rw [hs10_sp_bv]; ecancel using hm10) ?_
  intro U1H2 s11 hU1H2c hU1H2m hU1H2_rl hs11_sp _ _ hs11_df hs11_z hm11
  step_rsp hs11_sp_bv hs11_sp hs10_sp_bv hm11
  have hs11_z_eq : s11.zmms = zm_saved := by
    rw [hs11_z, hs10_z, hs9_z, hs8_z, hs7_z, hs6_z, hs5_z, hs4_z, hs3_z, hs2_z, hs1_z]
  have hs11_df_eq : s11.df = false := by
    rw [hs11_df, hs10_df, hs9_df, hs8_df, hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
  refine eventually_weaken _ _ _ _ ?_
    (point_add_affine_phase2 hk ops hv (t0 := t) (ra := ra)
      hrep1 hrep2 hpre hlone_align hU1H2c hRc hH3c hR2c hZ3c
      (by rw [hHm, hU2m, hZ1Z1m])
      (by rw [hRm, hS2m, hZ1Z1Z1m, hZ1Z1m]; ring)
      hH2m hH3m hR2m (by rw [hU1H2m]; ring) (by rw [hZ3m]; ring)
      hU1H2_rl hs11_sp_bv halign_b hs11_df_eq
      (by rw [hs11_z_eq]; exact hz_out)
      (by rw [hs11_z_eq]; exact hz_c1)
      (by rw [hs11_z_eq]; exact hz_c2)
      (by ecancel using hm11))
  rintro st ⟨hpc', res, hrep', hrsp', hdf', hsaved', hm'⟩
  exact ⟨hpc', res, hrep', hrsp', hdf', hsaved', by ecancel using hm'⟩

private theorem point_add_affine_spec_of_core {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k : Nat} {v : FieldVariant} {l0 l1 l2 : Label} {lpoly llone : Int64}
    (hk : (prog.drop k).take (pointAddAffineProg v l0 l1 l2).length = pointAddAffineProg v l0 l1 l2)
    (ops : AffineFieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    (raw1 old : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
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
      l0 (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, hrep2, hpre, hlone_al, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_affine_core hk ops hv hrep1 hrep2 hpre hlone_al halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (by intro _ h; ecancel using h) (by intro _ h; ecancel using h) (by intro _ h; ecancel using h))
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

private theorem point_add_affine_inplace_spec_of_core {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k : Nat} {v : FieldVariant} {l0 l1 l2 : Label} {lpoly llone : Int64}
    (hk : (prog.drop k).take (pointAddAffineProg v l0 l1 l2).length = pointAddAffineProg v l0 l1 l2)
    (ops : AffineFieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    (raw1 : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        llone.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t st)
      l0 (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, hrep2, heq, hpre, hlone_al, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_affine_core hk ops hv hrep1 hrep2 hpre hlone_al halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rdi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (by intro _ h; rw [← heq]; ecancel using h) (by intro _ h; ecancel using h) (by intro _ h; ecancel using h))
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

theorem ecp_nistz384_point_add_affine_nohw_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k : Nat} {lpoly llone : Int64}
    (hk : (prog.drop k).take AsmE.point_add_affine_nohw.length = AsmE.point_add_affine_nohw)
    (ops : AffineFieldOps (L := L) (prog := prog) variantNohw lpoly llone)
    (raw1 old : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64)
    (R : DataMem → Prop) :
    CallSpec prog ra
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
      "ecp_nistz384_point_add_affine_nohw"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_affine_spec_of_core (pointAddAffineProg_nohw_eq.symm ▸ hk) ops validMulReg_nohw
    raw1 old raw2 P Q ra R

theorem ecp_nistz384_point_add_affine_nohw_inplace_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k : Nat} {lpoly llone : Int64}
    (hk : (prog.drop k).take AsmE.point_add_affine_nohw.length = AsmE.point_add_affine_nohw)
    (ops : AffineFieldOps (L := L) (prog := prog) variantNohw lpoly llone)
    (raw1 : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64)
    (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        llone.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t st)
      "ecp_nistz384_point_add_affine_nohw"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_affine_inplace_spec_of_core (pointAddAffineProg_nohw_eq.symm ▸ hk) ops validMulReg_nohw
    raw1 raw2 P Q ra R

theorem ecp_nistz384_point_add_affine_adx_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k : Nat} {lpoly llone : Int64}
    (hk : (prog.drop k).take AsmE.point_add_affine_adx.length = AsmE.point_add_affine_adx)
    (ops : AffineFieldOps (L := L) (prog := prog) variantAdx lpoly llone)
    (raw1 old : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64)
    (R : DataMem → Prop) :
    CallSpec prog ra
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
      "ecp_nistz384_point_add_affine_adx"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_affine_spec_of_core (pointAddAffineProg_adx_eq.symm ▸ hk) ops validMulReg_adx
    raw1 old raw2 P Q ra R

theorem ecp_nistz384_point_add_affine_adx_inplace_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k : Nat} {lpoly llone : Int64}
    (hk : (prog.drop k).take AsmE.point_add_affine_adx.length = AsmE.point_add_affine_adx)
    (ops : AffineFieldOps (L := L) (prog := prog) variantAdx lpoly llone)
    (raw1 : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64)
    (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        llone.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ AffAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t st)
      "ecp_nistz384_point_add_affine_adx"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_affine_inplace_spec_of_core (pointAddAffineProg_adx_eq.symm ▸ hk) ops validMulReg_adx
    raw1 raw2 P Q ra R

end P384.PointAddAffine
