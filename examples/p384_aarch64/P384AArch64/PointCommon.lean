import P384AArch64.EccAlgebra
import P384AArch64.FieldAddSub
import P384AArch64.FieldMulMont
import P384AArch64.FieldSqrMont

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64
open P384.FragTactics
open P384.InstrRules
open P384.CommonFrags
open P384.FieldAddSub (step_bl_callSpec slice_getElem? slice_of_slice label?_eq_some_get)

namespace P384.PointCommon

/-! ### Reusable `FieldOps` call-rule bundle for all 6 internal field helpers -/

structure FieldOps {L : Labels} {prog : Program} [WellFormedLayout prog] where
  call_add_to : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr ⟨.W64, .BL (.label "__ecp_nistz384_add_to")⟩))
    {s : MachineData} {a b old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → b.Canonical → RegLimbs s.regs = a → AltLimbs s.regs = b →
    (s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont + b.toFpMont → RegLimbs st.regs = res →
      InternalCC.SavedAddSub { s with regs := s.regs.setXReg .X30 (prog.toExecutable.addrOf (k + 1)).toBitVec } st →
      (st.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩
  call_sub_from : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr ⟨.W64, .BL (.label "__ecp_nistz384_sub_from")⟩))
    {s : MachineData} {a b old : Limbs6} {P R_b R_out : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → b.Canonical → RegLimbs s.regs = a →
    P s.dmem →
    (∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b) →
    (∀ m, P m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont - b.toFpMont → RegLimbs st.regs = res →
      InternalCC.SavedAddSub { s with regs := s.regs.setXReg .X30 (prog.toExecutable.addrOf (k + 1)).toBitVec } st →
      (st.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩
  call_sub_morf : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr ⟨.W64, .BL (.label "__ecp_nistz384_sub_morf")⟩))
    {s : MachineData} {a b old : Limbs6} {P R_a R_out : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → b.Canonical → RegLimbs s.regs = b →
    P s.dmem →
    (∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec a ⋆ R_a) →
    (∀ m, P m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont - b.toFpMont → RegLimbs st.regs = res →
      InternalCC.SavedAddSub { s with regs := s.regs.setXReg .X30 (prog.toExecutable.addrOf (k + 1)).toBitVec } st →
      (st.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩
  call_div_by_2 : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr ⟨.W64, .BL (.label "__ecp_nistz384_div_by_2")⟩))
    {s : MachineData} {a old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → RegLimbs s.regs = a →
    (s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → 2 * res.toFpMont = a.toFpMont → RegLimbs st.regs = res →
      InternalCC.SavedAddSub { s with regs := s.regs.setXReg .X30 (prog.toExecutable.addrOf (k + 1)).toBitVec } st →
      (st.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩
  call_sqr_mont : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr ⟨.W64, .BL (.label "__ecp_nistz384_sqr_mont")⟩))
    {s : MachineData} {a old : Limbs6} {R : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → ArgLimbs s.regs = a →
    (s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont * a.toFpMont → RegLimbs st.regs = res →
      InternalCC.SavedSqr { s with regs := s.regs.setXReg .X30 (prog.toExecutable.addrOf (k + 1)).toBitVec } st →
      (st.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩
  call_mul_mont : ∀ {k : Nat}
    (_hd : prog[k]? = some (.instr ⟨.W64, .BL (.label "__ecp_nistz384_mul_mont")⟩))
    {s : MachineData} {a b old : Limbs6} {P R_b R_out : DataMem → Prop} {post : @Post MachineState},
    a.Canonical → b.Canonical → EntryAligned s →
    ArgLimbs s.regs = a → s.regs.X3.toBitVec = b.l0 →
    (s.dmem =⋆ Owned 48 s.regs.SP.toBitVec ⋆ P) →
    (∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b) →
    (∀ m, P m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out) →
    (∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont * b.toFpMont → RegLimbs st.regs = res →
      InternalCC.SavedMul { s with regs := s.regs.setXReg .X30 (prog.toExecutable.addrOf (k + 1)).toBitVec } st →
      (st.dmem =⋆ Owned 48 s.regs.SP.toBitVec ⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out) →
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 1)⟩) →
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩

/-- Build `FieldOps` for any ambient `prog` that contains all 6 internal field helpers. -/
theorem fieldOps_of_specs {L : Labels} {prog : Program} [WellFormedLayout prog]
    {hmem_add  : "__ecp_nistz384_add_to"   ∈ Kraken.Program.labels prog}
    {hmem_sf   : "__ecp_nistz384_sub_from" ∈ Kraken.Program.labels prog}
    {hmem_sm   : "__ecp_nistz384_sub_morf" ∈ Kraken.Program.labels prog}
    {hmem_div  : "__ecp_nistz384_div_by_2" ∈ Kraken.Program.labels prog}
    {hmem_sqr  : "__ecp_nistz384_sqr_mont" ∈ Kraken.Program.labels prog}
    {hmem_mul  : "__ecp_nistz384_mul_mont" ∈ Kraken.Program.labels prog}
    (hl_add  : L.label? "__ecp_nistz384_add_to"   = prog.toExecutable.labels.label? "__ecp_nistz384_add_to")
    (hl_sf   : L.label? "__ecp_nistz384_sub_from" = prog.toExecutable.labels.label? "__ecp_nistz384_sub_from")
    (hl_sm   : L.label? "__ecp_nistz384_sub_morf" = prog.toExecutable.labels.label? "__ecp_nistz384_sub_morf")
    (hl_div  : L.label? "__ecp_nistz384_div_by_2" = prog.toExecutable.labels.label? "__ecp_nistz384_div_by_2")
    (hl_sqr  : L.label? "__ecp_nistz384_sqr_mont" = prog.toExecutable.labels.label? "__ecp_nistz384_sqr_mont")
    (hl_mul  : L.label? "__ecp_nistz384_mul_mont" = prog.toExecutable.labels.label? "__ecp_nistz384_mul_mont")
    (h_add : ∀ (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop),
      CallSpec prog ra
        (fun s => a.Canonical ∧ b.Canonical ∧ RegLimbs s.regs = a ∧ AltLimbs s.regs = b ∧
          s.regs.X30.toBitVec = ra.toBitVec ∧ s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
        (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧
          RegLimbs s'.regs = res ∧ InternalCC.SavedAddSub s s' ∧
          s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
        "__ecp_nistz384_add_to" (L := L))
    (h_sf : ∀ (a b old : Limbs6) (ra : Int64) (P R_b R_out : DataMem → Prop),
      CallSpec prog ra
        (fun s => a.Canonical ∧ b.Canonical ∧ RegLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
          P s.dmem ∧ (∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b) ∧
          (∀ m, P m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out))
        (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
          RegLimbs s'.regs = res ∧ InternalCC.SavedAddSub s s' ∧
          s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out)
        "__ecp_nistz384_sub_from" (L := L))
    (h_sm : ∀ (a b old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop),
      CallSpec prog ra
        (fun s => a.Canonical ∧ b.Canonical ∧ RegLimbs s.regs = b ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
          P s.dmem ∧ (∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec a ⋆ R_a) ∧
          (∀ m, P m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out))
        (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
          RegLimbs s'.regs = res ∧ InternalCC.SavedAddSub s s' ∧
          s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out)
        "__ecp_nistz384_sub_morf" (L := L))
    (h_div : ∀ (a old : Limbs6) (ra : Int64) (R : DataMem → Prop),
      CallSpec prog ra
        (fun s => a.Canonical ∧ RegLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
          s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
        (fun s s' => ∃ res : Limbs6, res.Canonical ∧ 2 * res.toFp = a.toFp ∧
          RegLimbs s'.regs = res ∧ InternalCC.SavedAddSub s s' ∧
          s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
        "__ecp_nistz384_div_by_2" (L := L))
    (h_sqr : ∀ (a old : Limbs6) (ra : Int64) (R : DataMem → Prop),
      CallSpec prog ra
        (fun s => a.Canonical ∧ ArgLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
          s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
        (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFpMont = a.toFpMont * a.toFpMont ∧
          RegLimbs s'.regs = res ∧ InternalCC.SavedSqr s s' ∧
          s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
        "__ecp_nistz384_sqr_mont" (L := L))
    (h_mul : ∀ (a b old : Limbs6) (ra : Int64) (P R_b R_out : DataMem → Prop),
      CallSpec prog ra
        (fun s => a.Canonical ∧ b.Canonical ∧ EntryAligned s ∧
          ArgLimbs s.regs = a ∧ s.regs.X3.toBitVec = b.l0 ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
          (s.dmem =⋆ Owned 48 s.regs.SP.toBitVec ⋆ P) ∧
          (∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b) ∧
          (∀ m, P m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out))
        (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFpMont = a.toFpMont * b.toFpMont ∧
          RegLimbs s'.regs = res ∧ InternalCC.SavedMul s s' ∧
          s'.dmem =⋆ Owned 48 s.regs.SP.toBitVec ⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out)
        "__ecp_nistz384_mul_mont" (L := L)) :
    FieldOps (L := L) (prog := prog) where
  call_add_to := by
    intro k hd s a b old R post ha hb hra hrb hm hk
    refine step_bl_callSpec hd hl_add (h_add _ _ _ _ _)
      ⟨ha, hb, by dsimp only [RegLimbs]; simp_xreg_fast; exact hra,
       by dsimp only [AltLimbs]; simp_xreg_fast; exact hrb, by simp_xreg_fast,
       by simp_xreg_fast; exact hm⟩ ?_
    rintro st ⟨res, hcan, hfp, hreg, hsaved, hm'⟩
    simp_xreg_fast at hm'
    exact hk res st hcan (Limbs6.toFpMont_eq_add hfp) hreg hsaved hm'
  call_sub_from := by
    intro k hd s a b old P R_b R_out post ha hb hra hP hPb hPout hk
    refine step_bl_callSpec hd hl_sf (h_sf _ _ _ _ _ _ _)
      ⟨ha, hb, by dsimp only [RegLimbs]; simp_xreg_fast; exact hra, by simp_xreg_fast,
       hP, by intro m h; simp_xreg_fast; exact hPb m h,
       by intro m h; simp_xreg_fast; exact hPout m h⟩ ?_
    rintro st ⟨res, hcan, hfp, hreg, hsaved, hm'⟩
    simp_xreg_fast at hm'
    exact hk res st hcan (Limbs6.toFpMont_eq_sub hfp) hreg hsaved hm'
  call_sub_morf := by
    intro k hd s a b old P R_a R_out post ha hb hrb hP hPa hPout hk
    refine step_bl_callSpec hd hl_sm (h_sm _ _ _ _ _ _ _)
      ⟨ha, hb, by dsimp only [RegLimbs]; simp_xreg_fast; exact hrb, by simp_xreg_fast,
       hP, by intro m h; simp_xreg_fast; exact hPa m h,
       by intro m h; simp_xreg_fast; exact hPout m h⟩ ?_
    rintro st ⟨res, hcan, hfp, hreg, hsaved, hm'⟩
    simp_xreg_fast at hm'
    exact hk res st hcan (Limbs6.toFpMont_eq_sub hfp) hreg hsaved hm'
  call_div_by_2 := by
    intro k hd s a old R post ha hra hm hk
    refine step_bl_callSpec hd hl_div (h_div _ _ _ _)
      ⟨ha, by dsimp only [RegLimbs]; simp_xreg_fast; exact hra, by simp_xreg_fast,
       by simp_xreg_fast; exact hm⟩ ?_
    rintro st ⟨res, hcan, h2fp, hreg, hsaved, hm'⟩
    simp_xreg_fast at hm'
    exact hk res st hcan (Limbs6.toFpMont_eq_two_mul h2fp) hreg hsaved hm'
  call_sqr_mont := by
    intro k hd s a old R post ha harg hm hk
    refine step_bl_callSpec hd hl_sqr (h_sqr _ _ _ _)
      ⟨ha, by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg, by simp_xreg_fast,
       by simp_xreg_fast; exact hm⟩ ?_
    rintro st ⟨res, hcan, hfm, hreg, hsaved, hm'⟩
    simp_xreg_fast at hm'
    exact hk res st hcan hfm hreg hsaved hm'
  call_mul_mont := by
    intro k hd s a b old P R_b R_out post ha hb hsp harg hb0 hm hPb hPout hk
    refine step_bl_callSpec hd hl_mul (h_mul _ _ _ _ _ _ _)
      ⟨ha, hb, by dsimp only [EntryAligned]; simp_xreg_fast; exact hsp,
       by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg, by simp_xreg_fast; exact hb0,
       by simp_xreg_fast, by simp_xreg_fast; exact hm,
       by intro m h; simp_xreg_fast; exact hPb m h,
       by intro m h; simp_xreg_fast; exact hPout m h⟩ ?_
    rintro st ⟨res, hcan, hfm, hreg, hsaved, hm'⟩
    simp_xreg_fast at hm'
    exact hk res st hcan hfm hreg hsaved hm'

/-! ### Reusable 26-instruction constant-time coordinate selection block
    Shared 6 times across `ecp_nistz384_point_add` and `ecp_nistz384_point_add_affine`! -/

private theorem step_ct_select6_load {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {spOff coordOff : Int64}
    (h0  : prog[k]?      = some (.instr ⟨.W64, .LDP (.low (.reg .X4) .W64) (.low (.reg .X5) .W64) ⟨.low .SP .W64, .imm ⟨.int64 spOff, none⟩⟩⟩))
    (h1  : prog[k + 1]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X6) .W64) (.low (.reg .X7) .W64) ⟨.low .SP .W64, .imm ⟨.int64 (spOff + 16), none⟩⟩⟩))
    (h2  : prog[k + 2]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X8) .W64) (.low (.reg .X9) .W64) ⟨.low .SP .W64, .imm ⟨.int64 (spOff + 32), none⟩⟩⟩))
    (h3  : prog[k + 3]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X10) .W64) (.low (.reg .X11) .W64) ⟨.low (.reg .X26) .W64, .imm ⟨.int64 coordOff, none⟩⟩⟩))
    (h4  : prog[k + 4]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X12) .W64) (.low (.reg .X13) .W64) ⟨.low (.reg .X26) .W64, .imm ⟨.int64 (coordOff + 16), none⟩⟩⟩))
    (h5  : prog[k + 5]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X14) .W64) (.low (.reg .X15) .W64) ⟨.low (.reg .X26) .W64, .imm ⟨.int64 (coordOff + 32), none⟩⟩⟩))
    (h6  : prog[k + 6]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X16) .W64) (.low (.reg .X17) .W64) ⟨.low (.reg .X25) .W64, .imm ⟨.int64 coordOff, none⟩⟩⟩))
    (h7  : prog[k + 7]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X19) .W64) (.low (.reg .X20) .W64) ⟨.low (.reg .X25) .W64, .imm ⟨.int64 (coordOff + 16), none⟩⟩⟩))
    (h8  : prog[k + 8]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X21) .W64) (.low (.reg .X22) .W64) ⟨.low (.reg .X25) .W64, .imm ⟨.int64 (coordOff + 32), none⟩⟩⟩))
    {s : MachineData} {v3 v2 v1 : Limbs6}
    {P R_sp R_2 R_1 : DataMem → Prop} {post : @Post MachineState}
    (hsp : EntryAligned s)
    (hP : P s.dmem)
    (hPsp : ∀ m, P m → m =⋆ Limbs6At (s.regs.SP.toBitVec + spOff.toBitVec) v3 ⋆ R_sp)
    (hP2  : ∀ m, P m → m =⋆ Limbs6At (s.regs.X26.toBitVec + coordOff.toBitVec) v2 ⋆ R_2)
    (hP1  : ∀ m, P m → m =⋆ Limbs6At (s.regs.X25.toBitVec + coordOff.toBitVec) v1 ⋆ R_1)
    (hk : ∀ g : Reg64s,
      (g.getXReg .X4).toBitVec = v3.l0 → (g.getXReg .X5).toBitVec = v3.l1 → (g.getXReg .X6).toBitVec = v3.l2 →
      (g.getXReg .X7).toBitVec = v3.l3 → (g.getXReg .X8).toBitVec = v3.l4 → (g.getXReg .X9).toBitVec = v3.l5 →
      (g.getXReg .X10).toBitVec = v2.l0 → (g.getXReg .X11).toBitVec = v2.l1 → (g.getXReg .X12).toBitVec = v2.l2 →
      (g.getXReg .X13).toBitVec = v2.l3 → (g.getXReg .X14).toBitVec = v2.l4 → (g.getXReg .X15).toBitVec = v2.l5 →
      (g.getXReg .X16).toBitVec = v1.l0 → (g.getXReg .X17).toBitVec = v1.l1 → (g.getXReg .X19).toBitVec = v1.l2 →
      (g.getXReg .X20).toBitVec = v1.l3 → (g.getXReg .X21).toBitVec = v1.l4 → (g.getXReg .X22).toBitVec = v1.l5 →
      g.SP = s.regs.SP → g.X24 = s.regs.X24 → g.X25 = s.regs.X25 →
      g.X26 = s.regs.X26 → g.X27 = s.regs.X27 → g.X28 = s.regs.X28 → g.X29 = s.regs.X29 →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with regs := g }, prog.toExecutable.addrOf (k + 9)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_ldp6_sp h0 h1 h2 hsp (x := v3) (hPsp _ hP) ?_
  refine step_ldp6_reg h3 h4 h5 (by decide) (by decide) (by decide) (by decide) (x := v2)
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_ne]; exact hP2 _ hP) ?_
  refine step_ldp6_reg h6 h7 h8 (by decide) (by decide) (by decide) (by decide) (x := v1)
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_ne]; exact hP1 _ hP) ?_
  refine hk _
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp (disch := decide) only [setRegOrZr64_reg, getXReg_setXReg_self, getXReg_setXReg_ne, UInt64.toBitVec_ofBitVec])
    (by simp only [setRegOrZr64_reg, getXReg_setXReg_self, UInt64.toBitVec_ofBitVec])
    (by simp only [setRegOrZr64_reg, setXReg_SP])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X24_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X25_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X26_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X27_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X28_ne])
    (by simp (disch := decide) only [setRegOrZr64_reg, setXReg_X29_ne])

theorem step_ct_select6 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {spOff coordOff : Int64}
    (h0  : prog[k]?      = some (.instr ⟨.W64, .LDP (.low (.reg .X4) .W64) (.low (.reg .X5) .W64) ⟨.low .SP .W64, .imm ⟨.int64 spOff, none⟩⟩⟩))
    (h1  : prog[k + 1]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X6) .W64) (.low (.reg .X7) .W64) ⟨.low .SP .W64, .imm ⟨.int64 (spOff + 16), none⟩⟩⟩))
    (h2  : prog[k + 2]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X8) .W64) (.low (.reg .X9) .W64) ⟨.low .SP .W64, .imm ⟨.int64 (spOff + 32), none⟩⟩⟩))
    (h3  : prog[k + 3]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X10) .W64) (.low (.reg .X11) .W64) ⟨.low (.reg .X26) .W64, .imm ⟨.int64 coordOff, none⟩⟩⟩))
    (h4  : prog[k + 4]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X12) .W64) (.low (.reg .X13) .W64) ⟨.low (.reg .X26) .W64, .imm ⟨.int64 (coordOff + 16), none⟩⟩⟩))
    (h5  : prog[k + 5]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X14) .W64) (.low (.reg .X15) .W64) ⟨.low (.reg .X26) .W64, .imm ⟨.int64 (coordOff + 32), none⟩⟩⟩))
    (h6  : prog[k + 6]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X16) .W64) (.low (.reg .X17) .W64) ⟨.low (.reg .X25) .W64, .imm ⟨.int64 coordOff, none⟩⟩⟩))
    (h7  : prog[k + 7]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X19) .W64) (.low (.reg .X20) .W64) ⟨.low (.reg .X25) .W64, .imm ⟨.int64 (coordOff + 16), none⟩⟩⟩))
    (h8  : prog[k + 8]?  = some (.instr ⟨.W64, .LDP (.low (.reg .X21) .W64) (.low (.reg .X22) .W64) ⟨.low (.reg .X25) .W64, .imm ⟨.int64 (coordOff + 32), none⟩⟩⟩))
    (h9  : prog[k + 9]?  = some (.instr ⟨.W64, .SUBS_e (.low .XZR .W64) (.low (.reg .X27) .W64) (.imm ⟨.int64 0, .S0⟩)⟩))
    (h10 : prog[k + 10]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X10) .W64) (.low (.reg .X4) .W64) (.low (.reg .X10) .W64) .NE⟩))
    (h11 : prog[k + 11]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X11) .W64) (.low (.reg .X5) .W64) (.low (.reg .X11) .W64) .NE⟩))
    (h12 : prog[k + 12]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X12) .W64) (.low (.reg .X6) .W64) (.low (.reg .X12) .W64) .NE⟩))
    (h13 : prog[k + 13]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X13) .W64) (.low (.reg .X7) .W64) (.low (.reg .X13) .W64) .NE⟩))
    (h14 : prog[k + 14]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X14) .W64) (.low (.reg .X8) .W64) (.low (.reg .X14) .W64) .NE⟩))
    (h15 : prog[k + 15]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X15) .W64) (.low (.reg .X9) .W64) (.low (.reg .X15) .W64) .NE⟩))
    (h16 : prog[k + 16]? = some (.instr ⟨.W64, .SUBS_e (.low .XZR .W64) (.low (.reg .X28) .W64) (.imm ⟨.int64 0, .S0⟩)⟩))
    (h17 : prog[k + 17]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X16) .W64) (.low (.reg .X10) .W64) (.low (.reg .X16) .W64) .NE⟩))
    (h18 : prog[k + 18]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X17) .W64) (.low (.reg .X11) .W64) (.low (.reg .X17) .W64) .NE⟩))
    (h19 : prog[k + 19]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X19) .W64) (.low (.reg .X12) .W64) (.low (.reg .X19) .W64) .NE⟩))
    (h20 : prog[k + 20]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X20) .W64) (.low (.reg .X13) .W64) (.low (.reg .X20) .W64) .NE⟩))
    (h21 : prog[k + 21]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X21) .W64) (.low (.reg .X14) .W64) (.low (.reg .X21) .W64) .NE⟩))
    (h22 : prog[k + 22]? = some (.instr ⟨.W64, .CSEL (.low (.reg .X22) .W64) (.low (.reg .X15) .W64) (.low (.reg .X22) .W64) .NE⟩))
    (h23 : prog[k + 23]? = some (.instr ⟨.W64, .STP (.low (.reg .X16) .W64) (.low (.reg .X17) .W64) ⟨.low (.reg .X24) .W64, .imm ⟨.int64 coordOff, none⟩⟩⟩))
    (h24 : prog[k + 24]? = some (.instr ⟨.W64, .STP (.low (.reg .X19) .W64) (.low (.reg .X20) .W64) ⟨.low (.reg .X24) .W64, .imm ⟨.int64 (coordOff + 16), none⟩⟩⟩))
    (h25 : prog[k + 25]? = some (.instr ⟨.W64, .STP (.low (.reg .X21) .W64) (.low (.reg .X22) .W64) ⟨.low (.reg .X24) .W64, .imm ⟨.int64 (coordOff + 32), none⟩⟩⟩))
    {s : MachineData} {v3 v2 v1 old : Limbs6} {p1z p2z : Bool}
    {P R_sp R_2 R_1 R_out : DataMem → Prop} {post : @Post MachineState}
    (hsp : EntryAligned s)
    (h27 : s.regs.X27.toBitVec = if !p1z then 0xffffffffffffffff#64 else 0#64)
    (h28 : s.regs.X28.toBitVec = if !p2z then 0xffffffffffffffff#64 else 0#64)
    (hP : P s.dmem)
    (hPsp : ∀ m, P m → m =⋆ Limbs6At (s.regs.SP.toBitVec + spOff.toBitVec) v3 ⋆ R_sp)
    (hP2  : ∀ m, P m → m =⋆ Limbs6At (s.regs.X26.toBitVec + coordOff.toBitVec) v2 ⋆ R_2)
    (hP1  : ∀ m, P m → m =⋆ Limbs6At (s.regs.X25.toBitVec + coordOff.toBitVec) v1 ⋆ R_1)
    (hPout : ∀ m, P m → m =⋆ Limbs6At (s.regs.X24.toBitVec + coordOff.toBitVec) old ⋆ R_out)
    (hk : ∀ (g : Reg64s) (st : StatusFlags) (m' : DataMem),
      let sel := if p2z then v1 else if p1z then v2 else v3
      g.SP = s.regs.SP → g.X24 = s.regs.X24 → g.X25 = s.regs.X25 →
      g.X26 = s.regs.X26 → g.X27 = s.regs.X27 → g.X28 = s.regs.X28 → g.X29 = s.regs.X29 →
      (m' =⋆ Limbs6At (s.regs.X24.toBitVec + coordOff.toBitVec) sel ⋆ R_out) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st, dmem := m' }, prog.toExecutable.addrOf (k + 26)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_ct_select6_load h0 h1 h2 h3 h4 h5 h6 h7 h8 hsp hP hPsp hP2 hP1
    fun g0 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx19 hx20 hx21 hx22
      hg0_sp hg0_24 hg0_25 hg0_26 hg0_27 hg0_28 hg0_29 => ?_
  refine step_subs_imm h9 fun st1 hst1 => ?_
  refine step_csel h10 ?_; refine step_csel h11 ?_; refine step_csel h12 ?_
  refine step_csel h13 ?_; refine step_csel h14 ?_; refine step_csel h15 ?_
  refine step_subs_imm h16 fun st2 hst2 => ?_
  refine step_csel h17 ?_; refine step_csel h18 ?_; refine step_csel h19 ?_
  refine step_csel h20 ?_; refine step_csel h21 ?_; refine step_csel h22 ?_
  refine step_stp6_reg h23 h24 h25 (old := old)
    (by simp (disch := decide) only [setRegOrZr64_reg, setRegOrZr64_xzr, getXReg_setXReg_ne]
        dsimp only [Reg64s.getXReg]; rw [hg0_24]; exact hPout _ hP) fun m' hm' => ?_
  have hc1 : CondCode.NE.interp st1 = !p1z := by
    dsimp only [CondCode.interp]; rw [hst1]
    try simp_xreg_fast
    try dsimp only [Reg64s.getXReg]
    rw [hg0_27, h27, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.sub_zero]
    cases p1z <;> decide
  have hc2 : CondCode.NE.interp st2 = !p2z := by
    dsimp only [CondCode.interp]; rw [hst2]
    try simp_xreg_fast
    try dsimp only [Reg64s.getXReg]
    rw [hg0_28, h28, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.sub_zero]
    cases p2z <;> decide
  simp_xreg_fast at hm'
  rw [hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15,
      hx16, hx17, hx19, hx20, hx21, hx22, hc1, hc2] at hm'
  dsimp only [Reg64s.getXReg] at hm'
  rw [hg0_24] at hm'
  refine hk _ st2 m'
    (by simp only [setRegOrZr64_reg, setRegOrZr64_xzr, setXReg_SP]; exact hg0_sp)
    (by simp (disch := decide) only [setRegOrZr64_reg, setRegOrZr64_xzr, setXReg_X24_ne]; exact hg0_24)
    (by simp (disch := decide) only [setRegOrZr64_reg, setRegOrZr64_xzr, setXReg_X25_ne]; exact hg0_25)
    (by simp (disch := decide) only [setRegOrZr64_reg, setRegOrZr64_xzr, setXReg_X26_ne]; exact hg0_26)
    (by simp (disch := decide) only [setRegOrZr64_reg, setRegOrZr64_xzr, setXReg_X27_ne]; exact hg0_27)
    (by simp (disch := decide) only [setRegOrZr64_reg, setRegOrZr64_xzr, setXReg_X28_ne]; exact hg0_28)
    (by simp (disch := decide) only [setRegOrZr64_reg, setRegOrZr64_xzr, setXReg_X29_ne]; exact hg0_29) ?_
  cases p2z <;> cases p1z <;> exact hm'

/-! ### Reusable 6-limb zero-test mask (`orr×5; cmp #0; csetm ne`) -/

theorem step_nonzero_mask6 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : XReg}
    (h0 : prog[k]?     = some (.instr ⟨.W64, .ORR_s (.low (.reg .X10) .W64) (.low (.reg .X4) .W64) ⟨.low (.reg .X5) .W64, 0, .LSL⟩⟩))
    (h1 : prog[k + 1]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X12) .W64) (.low (.reg .X6) .W64) ⟨.low (.reg .X7) .W64, 0, .LSL⟩⟩))
    (h2 : prog[k + 2]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X14) .W64) (.low (.reg .X8) .W64) ⟨.low (.reg .X9) .W64, 0, .LSL⟩⟩))
    (h3 : prog[k + 3]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X10) .W64) (.low (.reg .X10) .W64) ⟨.low (.reg .X12) .W64, 0, .LSL⟩⟩))
    (h4 : prog[k + 4]? = some (.instr ⟨.W64, .ORR_s (.low (.reg dst) .W64) (.low (.reg .X10) .W64) ⟨.low (.reg .X14) .W64, 0, .LSL⟩⟩))
    (h5 : prog[k + 5]? = some (.instr ⟨.W64, .SUBS_e (.low .XZR .W64) (.low (.reg dst) .W64) (.imm ⟨.int64 0, .S0⟩)⟩))
    (h6 : prog[k + 6]? = some (.instr ⟨.W64, .CSINV (.low (.reg dst) .W64) (.low .XZR .W64) (.low .XZR .W64) .EQ⟩))
    (hdst : dst ∉ [.X4, .X5, .X6, .X7, .X8, .X9, .X10, .X12, .X14] := by simp)
    {s : MachineData} {x : Limbs6} {post : @Post MachineState}
    (harg : ArgLimbs s.regs = x)
    (hk : ∀ (g : Reg64s) (st : StatusFlags),
      (g.getXReg dst).toBitVec = (if !decide (x = .zero) then 0xffffffffffffffff#64 else 0#64) →
      ArgLimbs g = x → g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [dst, .X10, .X12, .X14] → g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post
        ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 7)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hdst
  rcases hdst with ⟨_, _, _, _, _, _, _, _, _⟩
  have h4' : s.regs.X4.toBitVec = x.l0 := by rw [← harg]; rfl
  have h5' : s.regs.X5.toBitVec = x.l1 := by rw [← harg]; rfl
  have h6' : s.regs.X6.toBitVec = x.l2 := by rw [← harg]; rfl
  have h7' : s.regs.X7.toBitVec = x.l3 := by rw [← harg]; rfl
  have h8' : s.regs.X8.toBitVec = x.l4 := by rw [← harg]; rfl
  have h9' : s.regs.X9.toBitVec = x.l5 := by rw [← harg]; rfl
  refine step_orr_rr h0 ?_; refine step_orr_rr h1 ?_; refine step_orr_rr h2 ?_
  refine step_orr_rr h3 ?_; refine step_orr_rr h4 ?_
  refine step_subs_imm h5 fun st hst => ?_
  refine step_csinv h6 ?_
  have hz : st.z = decide (x = .zero) := by
    rw [hst]; simp_xreg_fast; try dsimp only [Reg64s.getXReg]
    rw [h4', h5', h6', h7', h8', h9', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.sub_zero]
    have hor : ((x.l0 ||| x.l1) ||| (x.l2 ||| x.l3)) ||| (x.l4 ||| x.l5) =
        x.l0 ||| x.l1 ||| x.l2 ||| x.l3 ||| x.l4 ||| x.l5 := by simp only [BitVec.or_assoc]
    rw [hor]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, EccAlgebra.limbs6_or64_eq_zero_iff]
  refine hk _ st
    (by simp_xreg_fast; simp only [CondCode.interp, hz]
        cases decide (x = .zero) <;> decide)
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg)
    (by simp_xreg_fast)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨_, _, _, _⟩
        simp_xreg_fast)

/-! ### Reusable 6-register `mov` helpers (`orr dst, xzr, src`) -/

theorem step_mov6_reg_to_alt {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    (h0 : prog[k]?     = some (.instr ⟨.W64, .ORR_s (.low (.reg .X10) .W64) (.low .XZR .W64) ⟨.low (.reg .X16) .W64, 0, .LSL⟩⟩))
    (h1 : prog[k + 1]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X11) .W64) (.low .XZR .W64) ⟨.low (.reg .X17) .W64, 0, .LSL⟩⟩))
    (h2 : prog[k + 2]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X12) .W64) (.low .XZR .W64) ⟨.low (.reg .X19) .W64, 0, .LSL⟩⟩))
    (h3 : prog[k + 3]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X13) .W64) (.low .XZR .W64) ⟨.low (.reg .X20) .W64, 0, .LSL⟩⟩))
    (h4 : prog[k + 4]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X14) .W64) (.low .XZR .W64) ⟨.low (.reg .X21) .W64, 0, .LSL⟩⟩))
    (h5 : prog[k + 5]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X15) .W64) (.low .XZR .W64) ⟨.low (.reg .X22) .W64, 0, .LSL⟩⟩))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ g : Reg64s,
      AltLimbs g = RegLimbs s.regs → RegLimbs g = RegLimbs s.regs → g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [.X10, .X11, .X12, .X13, .X14, .X15] → g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with regs := g }, prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_orr_rr h0 ?_; refine step_orr_rr h1 ?_; refine step_orr_rr h2 ?_
  refine step_orr_rr h3 ?_; refine step_orr_rr h4 ?_; refine step_orr_rr h5 ?_
  refine hk _
    (by dsimp only [AltLimbs, RegLimbs]; simp_xreg_fast; simp only [BitVec.zero_or]; rfl)
    (by dsimp only [RegLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨_, _, _, _, _, _⟩
        simp_xreg_fast)

theorem step_mov6_reg_to_arg {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    (h0 : prog[k]?     = some (.instr ⟨.W64, .ORR_s (.low (.reg .X4) .W64) (.low .XZR .W64) ⟨.low (.reg .X16) .W64, 0, .LSL⟩⟩))
    (h1 : prog[k + 1]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X5) .W64) (.low .XZR .W64) ⟨.low (.reg .X17) .W64, 0, .LSL⟩⟩))
    (h2 : prog[k + 2]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X6) .W64) (.low .XZR .W64) ⟨.low (.reg .X19) .W64, 0, .LSL⟩⟩))
    (h3 : prog[k + 3]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X7) .W64) (.low .XZR .W64) ⟨.low (.reg .X20) .W64, 0, .LSL⟩⟩))
    (h4 : prog[k + 4]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X8) .W64) (.low .XZR .W64) ⟨.low (.reg .X21) .W64, 0, .LSL⟩⟩))
    (h5 : prog[k + 5]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X9) .W64) (.low .XZR .W64) ⟨.low (.reg .X22) .W64, 0, .LSL⟩⟩))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ g : Reg64s,
      ArgLimbs g = RegLimbs s.regs → RegLimbs g = RegLimbs s.regs → g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [.X4, .X5, .X6, .X7, .X8, .X9] → g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with regs := g }, prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_orr_rr h0 ?_; refine step_orr_rr h1 ?_; refine step_orr_rr h2 ?_
  refine step_orr_rr h3 ?_; refine step_orr_rr h4 ?_; refine step_orr_rr h5 ?_
  refine hk _
    (by dsimp only [ArgLimbs, RegLimbs]; simp_xreg_fast; simp only [BitVec.zero_or]; rfl)
    (by dsimp only [RegLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨_, _, _, _, _, _⟩
        simp_xreg_fast)

theorem step_mov6_arg_to_reg {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    (h0 : prog[k]?     = some (.instr ⟨.W64, .ORR_s (.low (.reg .X16) .W64) (.low .XZR .W64) ⟨.low (.reg .X4) .W64, 0, .LSL⟩⟩))
    (h1 : prog[k + 1]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X17) .W64) (.low .XZR .W64) ⟨.low (.reg .X5) .W64, 0, .LSL⟩⟩))
    (h2 : prog[k + 2]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X19) .W64) (.low .XZR .W64) ⟨.low (.reg .X6) .W64, 0, .LSL⟩⟩))
    (h3 : prog[k + 3]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X20) .W64) (.low .XZR .W64) ⟨.low (.reg .X7) .W64, 0, .LSL⟩⟩))
    (h4 : prog[k + 4]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X21) .W64) (.low .XZR .W64) ⟨.low (.reg .X8) .W64, 0, .LSL⟩⟩))
    (h5 : prog[k + 5]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X22) .W64) (.low .XZR .W64) ⟨.low (.reg .X9) .W64, 0, .LSL⟩⟩))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ g : Reg64s,
      RegLimbs g = ArgLimbs s.regs → g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [.X16, .X17, .X19, .X20, .X21, .X22] → g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with regs := g }, prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_orr_rr h0 ?_; refine step_orr_rr h1 ?_; refine step_orr_rr h2 ?_
  refine step_orr_rr h3 ?_; refine step_orr_rr h4 ?_; refine step_orr_rr h5 ?_
  refine hk _
    (by dsimp only [RegLimbs, ArgLimbs]; simp_xreg_fast; simp only [BitVec.zero_or]; rfl)
    (by simp_xreg_fast)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨_, _, _, _, _, _⟩
        simp_xreg_fast)

theorem step_mov6_arg_to_alt {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    (h0 : prog[k]?     = some (.instr ⟨.W64, .ORR_s (.low (.reg .X10) .W64) (.low .XZR .W64) ⟨.low (.reg .X4) .W64, 0, .LSL⟩⟩))
    (h1 : prog[k + 1]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X11) .W64) (.low .XZR .W64) ⟨.low (.reg .X5) .W64, 0, .LSL⟩⟩))
    (h2 : prog[k + 2]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X12) .W64) (.low .XZR .W64) ⟨.low (.reg .X6) .W64, 0, .LSL⟩⟩))
    (h3 : prog[k + 3]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X13) .W64) (.low .XZR .W64) ⟨.low (.reg .X7) .W64, 0, .LSL⟩⟩))
    (h4 : prog[k + 4]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X14) .W64) (.low .XZR .W64) ⟨.low (.reg .X8) .W64, 0, .LSL⟩⟩))
    (h5 : prog[k + 5]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X15) .W64) (.low .XZR .W64) ⟨.low (.reg .X9) .W64, 0, .LSL⟩⟩))
    {s : MachineData} {post : @Post MachineState}
    (hk : ∀ g : Reg64s,
      AltLimbs g = ArgLimbs s.regs → RegLimbs g = RegLimbs s.regs → g.SP = s.regs.SP →
      (∀ r : XReg, r ∉ [.X10, .X11, .X12, .X13, .X14, .X15] → g.getXReg r = s.regs.getXReg r) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with regs := g }, prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_orr_rr h0 ?_; refine step_orr_rr h1 ?_; refine step_orr_rr h2 ?_
  refine step_orr_rr h3 ?_; refine step_orr_rr h4 ?_; refine step_orr_rr h5 ?_
  refine hk _
    (by dsimp only [AltLimbs, ArgLimbs]; simp_xreg_fast; simp only [BitVec.zero_or]; rfl)
    (by dsimp only [RegLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨_, _, _, _, _, _⟩
        simp_xreg_fast)

theorem step_ldr6_sp {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {d0 d1 d2 d3 d4 d5 : XReg} {baseOff : Int64} {x : Limbs6} {R : DataMem → Prop}
    (h0 : prog[k]?     = some (.instr ⟨.W64, .LDR (.low (.reg d0) .W64) (.addr ⟨.low .SP .W64, .imm ⟨.int64 baseOff, none⟩⟩)⟩))
    (h1 : prog[k + 1]? = some (.instr ⟨.W64, .LDR (.low (.reg d1) .W64) (.addr ⟨.low .SP .W64, .imm ⟨.int64 (baseOff + 8), none⟩⟩)⟩))
    (h2 : prog[k + 2]? = some (.instr ⟨.W64, .LDR (.low (.reg d2) .W64) (.addr ⟨.low .SP .W64, .imm ⟨.int64 (baseOff + 16), none⟩⟩)⟩))
    (h3 : prog[k + 3]? = some (.instr ⟨.W64, .LDR (.low (.reg d3) .W64) (.addr ⟨.low .SP .W64, .imm ⟨.int64 (baseOff + 24), none⟩⟩)⟩))
    (h4 : prog[k + 4]? = some (.instr ⟨.W64, .LDR (.low (.reg d4) .W64) (.addr ⟨.low .SP .W64, .imm ⟨.int64 (baseOff + 32), none⟩⟩)⟩))
    (h5 : prog[k + 5]? = some (.instr ⟨.W64, .LDR (.low (.reg d5) .W64) (.addr ⟨.low .SP .W64, .imm ⟨.int64 (baseOff + 40), none⟩⟩)⟩))
    {s : MachineData} {post : @Post MachineState}
    (hsp : s.regs.SP.toBitVec.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Limbs6At (s.regs.SP.toBitVec + baseOff.toBitVec) x ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨{ s with regs := (((((s.regs.setXReg d0 x.l0).setXReg d1 x.l1).setXReg d2 x.l2).setXReg d3 x.l3).setXReg d4 x.l4).setXReg d5 x.l5 },
       prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  dsimp only [Limbs6At] at hmem
  refine step_ldr_sp h0 hsp (val := x.l0) (by ecancel using hmem) ?_
  refine step_ldr_sp h1 (by simp only [setXReg_SP]; exact hsp) (val := x.l1)
    (by simp only [setXReg_SP]
        rw [Int64.toBitVec_add, show (8 : Int64).toBitVec = 8#64 from rfl, ← BitVec.add_assoc]
        ecancel using hmem) ?_
  refine step_ldr_sp h2 (by simp only [setXReg_SP]; exact hsp) (val := x.l2)
    (by simp only [setXReg_SP]
        rw [Int64.toBitVec_add, show (16 : Int64).toBitVec = 16#64 from rfl, ← BitVec.add_assoc]
        ecancel using hmem) ?_
  refine step_ldr_sp h3 (by simp only [setXReg_SP]; exact hsp) (val := x.l3)
    (by simp only [setXReg_SP]
        rw [Int64.toBitVec_add, show (24 : Int64).toBitVec = 24#64 from rfl, ← BitVec.add_assoc]
        ecancel using hmem) ?_
  refine step_ldr_sp h4 (by simp only [setXReg_SP]; exact hsp) (val := x.l4)
    (by simp only [setXReg_SP]
        rw [Int64.toBitVec_add, show (32 : Int64).toBitVec = 32#64 from rfl, ← BitVec.add_assoc]
        ecancel using hmem) ?_
  refine step_ldr_sp h5 (by simp only [setXReg_SP]; exact hsp) (val := x.l5)
    (by simp only [setXReg_SP]
        rw [Int64.toBitVec_add, show (40 : Int64).toBitVec = 40#64 from rfl, ← BitVec.add_assoc]
        ecancel using hmem) ?_
  exact hk

/-! ### Stack scratch layout splits for 240B, 528B, and 624B frames -/

theorem owned_240_split (base : BitVec 64) :
    Owned 240 base =
      Owned 48 base ⋆ Owned 48 (base + 48#64) ⋆ Owned 48 (base + 96#64) ⋆
      Owned 48 (base + 144#64) ⋆ Owned 48 (base + 192#64) := by
  rw [show (240 : Nat) = 48 + 192 from rfl, Owned.split 48 192 base (by omega),
      show (192 : Nat) = 48 + 144 from rfl, Owned.split 48 144 _ (by omega),
      show (144 : Nat) = 48 + 96 from rfl, Owned.split 48 96 _ (by omega),
      show (96 : Nat) = 48 + 48 from rfl, Owned.split 48 48 _ (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sep_assoc]

theorem owned_528_split (base : BitVec 64) :
    Owned 528 base =
      Owned 48 base ⋆ Owned 48 (base + 48#64) ⋆ Owned 48 (base + 96#64) ⋆
      Owned 48 (base + 144#64) ⋆ Owned 48 (base + 192#64) ⋆ Owned 48 (base + 240#64) ⋆
      Owned 48 (base + 288#64) ⋆ Owned 48 (base + 336#64) ⋆ Owned 48 (base + 384#64) ⋆
      Owned 48 (base + 432#64) ⋆ Owned 48 (base + 480#64) := by
  rw [show (528 : Nat) = 240 + 288 from rfl, Owned.split 240 288 base (by omega),
      owned_240_split base,
      show (288 : Nat) = 240 + 48 from rfl, Owned.split 240 48 _ (by omega),
      owned_240_split (base + 240#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sep_assoc]

theorem owned_624_split (base : BitVec 64) :
    Owned 624 base =
      Owned 48 base ⋆ Owned 48 (base + 48#64) ⋆ Owned 48 (base + 96#64) ⋆
      Owned 48 (base + 144#64) ⋆ Owned 48 (base + 192#64) ⋆ Owned 48 (base + 240#64) ⋆
      Owned 48 (base + 288#64) ⋆ Owned 48 (base + 336#64) ⋆ Owned 48 (base + 384#64) ⋆
      Owned 48 (base + 432#64) ⋆ Owned 48 (base + 480#64) ⋆ Owned 48 (base + 528#64) ⋆
      Owned 48 (base + 576#64) := by
  rw [show (624 : Nat) = 528 + 96 from rfl, Owned.split 528 96 base (by omega),
      owned_528_split base,
      show (96 : Nat) = 48 + 48 from rfl, Owned.split 48 48 _ (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sep_assoc]

theorem owned_624_split_double (base : BitVec 64) :
    Owned 624 base = Owned 384 base ⋆ Owned 240 (base + 384#64) := by
  rw [show (624 : Nat) = 384 + 240 from rfl, Owned.split 384 240 base (by omega)]

end P384.PointCommon
