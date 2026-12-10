import Kraken.SeparationTactics
import P384.SqrMontADXSq
import P384.MontRed
import P384.FieldMontCommon

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.SqrMontADXSq
open P384.FieldMontCommon

namespace P384.FieldSqrMontADX

theorem sqr_montx_body_core (L : Labels) [WellFormedLayout AsmB.sqr_montx.tail]
    (a old : Limbs6) (lpoly ra : Int64)
    (P R_poly R_write : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hlt : a.toNat * a.toNat < p * 2 ^ 384) :
    CallSpec AsmB.sqr_montx.tail ra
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
            ra t s) (L := L) :=
  sqr_mont_body_core_of (prog := AsmB.sqr_montx.tail) (sqrProg := sqrAdxProg 8) (redProg := montRedAdxProg) rfl
    a old lpoly ra P R_poly R_write hlpoly hlt
    (fun {_} => sqrAdx_spec (L := L) (base := 8) a P)
    (fun {_ _ _ _ _ _} hnodup {_} => mont_red_adx_spec hnodup)

theorem sqr_montx_spec (L : Labels) [WellFormedLayout AsmB.sqr_montx]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.sqr_montx ra
      (fun t => InternalCC.Call a
        (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
          LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_sqr_montx" (L := L) :=
  sqr_mont_spec_of AsmB.sqr_montx_head a old lpoly ra R
    (fun {_} P R_poly R_write hlt => sqr_montx_body_core L a old lpoly ra P R_poly R_write hlpoly hlt)

private theorem sqr_mont_adx_mem_labels (pre post : Program) :
    "ecp_nistz384_sqr_mont_adx" ∈ Kraken.Program.labels ((pre ++ AsmB.sqr_mont_adx) ++ post) :=
  mem_labels_of_head_slice rfl pre post

theorem ecp_nistz384_sqr_mont_adx_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.sqr_mont_adx) ++ post)]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_sqr_montx" ∈ Kraken.Program.labels ((pre ++ AsmB.sqr_mont_adx) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_sqr_montx" =
      ((pre ++ AsmB.sqr_mont_adx) ++ post).toExecutable.labels.label? "__ecp_nistz384_sqr_montx")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.sqr_mont_adx) ++ post) ra'
        (fun t => InternalCC.Call a
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
              LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_sqr_montx" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.sqr_mont_adx) ++ post) ra
      (fun t => a.Canonical ∧
        SysV.Call 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_sqr_mont_adx" (sqr_mont_adx_mem_labels pre post) L := by
  rintro t ⟨ha, -, hdf, hmem⟩
  exact sqr_mont_sysv_core (fnProg := AsmB.sqr_mont_adx)
    (entryLbl := "ecp_nistz384_sqr_mont_adx") (bodyLbl := ".Lsqrx_body")
    (calleeLbl := "__ecp_nistz384_sqr_montx") (epilogueLbl := ".Lsqrx_epilogue")
    rfl (sqr_mont_adx_mem_labels pre post) (R_a := _) ha hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, ha', hreg, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi] at hm'; ecancel⟩)
        (hcallee ra' (Limbs6At t.regs.rsi.toBitVec a ⋆ R ⋆ R') s ⟨ha', hreg, by rw [hdi]; ecancel⟩))
    hdf hmem (fun _ _ => by ecancel)

theorem ecp_nistz384_sqr_mont_adx_inplace_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.sqr_mont_adx) ++ post)]
    (a : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_sqr_montx" ∈ Kraken.Program.labels ((pre ++ AsmB.sqr_mont_adx) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_sqr_montx" =
      ((pre ++ AsmB.sqr_mont_adx) ++ post).toExecutable.labels.label? "__ecp_nistz384_sqr_montx")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.sqr_mont_adx) ++ post) ra'
        (fun t => InternalCC.Call a
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
              LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_sqr_montx" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.sqr_mont_adx) ++ post) ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_sqr_mont_adx" (sqr_mont_adx_mem_labels pre post) L := by
  rintro t ⟨ha, heq, -, hdf, hmem⟩
  exact sqr_mont_sysv_core (fnProg := AsmB.sqr_mont_adx)
    (entryLbl := "ecp_nistz384_sqr_mont_adx") (bodyLbl := ".Lsqrx_body")
    (calleeLbl := "__ecp_nistz384_sqr_montx") (epilogueLbl := ".Lsqrx_epilogue")
    rfl (sqr_mont_adx_mem_labels pre post) (R_a := _) ha hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, ha', hreg, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha', hreg, by rw [hdi]; ecancel⟩))
    hdf hmem (fun _ _ => by rw [← heq]; ecancel)

end P384.FieldSqrMontADX
