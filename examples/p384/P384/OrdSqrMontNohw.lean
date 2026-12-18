import P384.AsmC
import P384.SqrMontNohwSq
import P384.OrdRed
import P384.OrdMontCommon

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.SqrMontNohw
open P384.OrdSpec
open P384.OrdRed
open P384.OrdMontCommon

namespace P384.OrdSqrMontNohw

theorem ord_sqr_mont_nohw_core {L : Labels} [WellFormedLayout AsmC.ord_sqr_mont_nohw]
    (hL : AsmC.ord_sqr_mont_nohw.toExecutable.labels ⊆ L)
    {t : MachineData} {a old : Limbs6} {rep : ℕ} {lord lordc lordk ra : Int64}
    {P R_ord R_c R_k R_a R_write : DataMem → Prop}
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk)
    (hrep_pos : 1 ≤ rep) (hrep_lt : rep < 2 ^ 64)
    (hrdx : t.regs.rdx.toBitVec = BitVec.ofNat 64 rep)
    (ha : a.CanonicalOrd)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 152 t.regs.rsp.toBitVec ⋆ P))
    (hp_ord   : ∀ m0, P m0 → m0 =⋆ LordAt  lord.toBitVec  ⋆ R_ord)
    (hp_c     : ∀ m0, P m0 → m0 =⋆ LordCAt lordc.toBitVec ⋆ R_c)
    (hp_k     : ∀ m0, P m0 → m0 =⋆ LordKAt lordk.toBitVec ⋆ R_k)
    (hp_a     : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a)
    (hp_write : ∀ m0, P m0 → m0 =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 AsmC.ord_sqr_mont_nohw.toExecutable L)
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
      ⟨t, AsmC.ord_sqr_mont_nohw.toExecutable.addrOf 0⟩ :=
  ord_sqr_mont_core_of (prog := AsmC.ord_sqr_mont_nohw)
    (entryLbl := "ecp_nistz384_ord_sqr_mont_nohw") (bodyLbl := ".Lord_sqrq_body")
    (loopLbl := ".Loop_ord_sqrq") (epilogueLbl := ".Lord_sqrq_epilogue")
    (sqrProg := sqrNohwProg 0) (redProg := ordRedNohwProg) rfl hL
    hlord hrep_pos hrep_lt hrdx ha hdf hmem hp_ord hp_c hp_k hp_a hp_write
    (fun x Q {_} => sqrNohw_spec (base := 0) x Q)
    (fun {_ _ _ _ _ _ _ _ _} hn {_ _} => ordRedNohwProg_spec hn hlordc hlordk)

theorem ecp_nistz384_ord_sqr_mont_nohw_spec (L : Labels) [WellFormedLayout AsmC.ord_sqr_mont_nohw]
    (hL : AsmC.ord_sqr_mont_nohw.toExecutable.labels ⊆ L)
    (a old : Limbs6) (rep : ℕ) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_sqr_mont_nohw ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧
        SysV.Call 152 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_sqr_mont_nohw" (L := L) := by
  refine ord_sqr_mont_call_spec_of (lbl := "ecp_nistz384_ord_sqr_mont_nohw") rfl (old := old)
    (fun t P R_ord R_c R_k R_a R_write hpos hlt hrdx ha hdf hmem hord hc hk ha' hwrite =>
      ord_sqr_mont_nohw_core hL hlord hlordc hlordk hpos hlt hrdx ha hdf hmem hord hc hk ha' hwrite)
    fun _ ⟨hpos, hlt, hrdx, ha, hcall⟩ => ?_
  exact ⟨hpos, hlt, hrdx, ha, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

theorem ecp_nistz384_ord_sqr_mont_nohw_inplace_spec (L : Labels) [WellFormedLayout AsmC.ord_sqr_mont_nohw]
    (hL : AsmC.ord_sqr_mont_nohw.toExecutable.labels ⊆ L)
    (a : Limbs6) (rep : ℕ) (lord lordc lordk ra : Int64) (R : DataMem → Prop)
    (hlord  : L.label? ".Lord"  = some lord)
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    CallSpec AsmC.ord_sqr_mont_nohw ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 152 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧
        res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (OrdConstsAt lord.toBitVec lordc.toBitVec lordk.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_sqr_mont_nohw" (L := L) := by
  refine ord_sqr_mont_call_spec_of (lbl := "ecp_nistz384_ord_sqr_mont_nohw") rfl (old := a)
    (fun t P R_ord R_c R_k R_a R_write hpos hlt hrdx ha hdf hmem hord hc hk ha' hwrite =>
      ord_sqr_mont_nohw_core hL hlord hlordc hlordk hpos hlt hrdx ha hdf hmem hord hc hk ha' hwrite)
    fun _ ⟨hpos, hlt, hrdx, ha, heq, hcall⟩ => ?_
  exact ⟨hpos, hlt, hrdx, ha, _, _, _, _, hcall,
    fun _ _ => by ecancel, fun _ _ => by rw [← heq]; ecancel, fun _ _ => by ecancel, fun _ _ _ => by ecancel⟩

end P384.OrdSqrMontNohw
