import Kraken.SeparationTactics
import P384.SqrMontNohwSq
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
open P384.SqrMontNohw
open P384.FieldMontCommon

namespace P384.FieldSqrMontNohw

theorem sqr_montq_body_core (L : Labels) [WellFormedLayout AsmB.sqr_montq.tail]
    (a old : Limbs6) (lpoly ra : Int64)
    (P R_poly R_write : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (hlt : a.toNat * a.toNat < p * 2 ^ 384) :
    CallSpec AsmB.sqr_montq.tail ra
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
  sqr_mont_body_core_of (prog := AsmB.sqr_montq.tail) (sqrProg := sqrNohwProg 8) (redProg := montRedNohwProg) rfl
    a old lpoly ra P R_poly R_write hlpoly hlt
    (fun {_} => sqrNohw_spec (L := L) (base := 8) a P)
    (fun {_ _ _ _ _ _} hnodup {_} => mont_red_nohw_spec hnodup)

theorem sqr_montq_spec (L : Labels) [WellFormedLayout AsmB.sqr_montq]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec AsmB.sqr_montq ra
      (fun t => InternalCC.Call a
        (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
          LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        InternalCC.RetAdd res
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_sqr_montq" (L := L) :=
  sqr_mont_spec_of AsmB.sqr_montq_head a old lpoly ra R
    (fun {_} P R_poly R_write hlt => sqr_montq_body_core L a old lpoly ra P R_poly R_write hlpoly hlt)

private theorem sqr_mont_nohw_mem_labels (pre post : Program) :
    "ecp_nistz384_sqr_mont_nohw" ∈ Kraken.Program.labels ((pre ++ AsmB.sqr_mont_nohw) ++ post) :=
  mem_labels_of_head_slice rfl pre post

theorem ecp_nistz384_sqr_mont_nohw_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.sqr_mont_nohw) ++ post)]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_sqr_montq" ∈ Kraken.Program.labels ((pre ++ AsmB.sqr_mont_nohw) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_sqr_montq" =
      ((pre ++ AsmB.sqr_mont_nohw) ++ post).toExecutable.labels.label? "__ecp_nistz384_sqr_montq")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.sqr_mont_nohw) ++ post) ra'
        (fun t => InternalCC.Call a
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
              LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_sqr_montq" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.sqr_mont_nohw) ++ post) ra
      (fun t => a.Canonical ∧
        SysV.Call 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_sqr_mont_nohw" (sqr_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, -, hdf, hmem⟩
  exact sqr_mont_sysv_core (fnProg := AsmB.sqr_mont_nohw)
    (entryLbl := "ecp_nistz384_sqr_mont_nohw") (bodyLbl := ".Lsqrq_body")
    (calleeLbl := "__ecp_nistz384_sqr_montq") (epilogueLbl := ".Lsqrq_epilogue")
    rfl (sqr_mont_nohw_mem_labels pre post) (R_a := _) ha hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, ha', hreg, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi] at hm'; ecancel⟩)
        (hcallee ra' (Limbs6At t.regs.rsi.toBitVec a ⋆ R ⋆ R') s ⟨ha', hreg, by rw [hdi]; ecancel⟩))
    hdf hmem (fun _ _ => by ecancel)

theorem ecp_nistz384_sqr_mont_nohw_inplace_spec (L : Labels) (pre post : Program)
    [WellFormedLayout ((pre ++ AsmB.sqr_mont_nohw) ++ post)]
    (a : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hcallee_mem : "__ecp_nistz384_sqr_montq" ∈ Kraken.Program.labels ((pre ++ AsmB.sqr_mont_nohw) ++ post))
    (hcallee_lbl : L.label? "__ecp_nistz384_sqr_montq" =
      ((pre ++ AsmB.sqr_mont_nohw) ++ post).toExecutable.labels.label? "__ecp_nistz384_sqr_montq")
    (hcallee : ∀ (ra' : Int64) (R' : DataMem → Prop),
      CallSpec ((pre ++ AsmB.sqr_mont_nohw) ++ post) ra'
        (fun t => InternalCC.Call a
          (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
            LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R') ra' t)
        (fun t st => ∃ res : Limbs6,
          res.toFpMont = a.toFpMont * a.toFpMont ∧
          InternalCC.RetAdd res
            (Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ Owned 48 (t.regs.rsp.toBitVec + 56#64) ⋆
              LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R') ra' t st)
        "__ecp_nistz384_sqr_montq" hcallee_mem L) :
    CallSpec ((pre ++ AsmB.sqr_mont_nohw) ++ post) ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_sqr_mont_nohw" (sqr_mont_nohw_mem_labels pre post) L := by
  rintro t ⟨ha, heq, -, hdf, hmem⟩
  exact sqr_mont_sysv_core (fnProg := AsmB.sqr_mont_nohw)
    (entryLbl := "ecp_nistz384_sqr_mont_nohw") (bodyLbl := ".Lsqrq_body")
    (calleeLbl := "__ecp_nistz384_sqr_montq") (epilogueLbl := ".Lsqrq_epilogue")
    rfl (sqr_mont_nohw_mem_labels pre post) (R_a := _) ha hcallee_mem hcallee_lbl
    (fun ra' R' s ⟨hdi, ha', hreg, hm⟩ =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, hm'⟩ =>
          ⟨hpc, res, hfm, hcan, hrl, hrsp, hsaved, by rw [hdi] at hm'; ecancel⟩)
        (hcallee ra' (R ⋆ R') s ⟨ha', hreg, by rw [hdi]; ecancel⟩))
    hdf hmem (fun _ _ => by rw [← heq]; ecancel)

end P384.FieldSqrMontNohw
