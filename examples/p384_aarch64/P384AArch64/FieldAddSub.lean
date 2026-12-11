import P384AArch64.CommonFrags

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

namespace P384.FieldAddSub

/-! ### Helper lemmas for `bl` composition and masking -/

theorem label?_eq_some_get {L : Labels} {prog : Program} [WellFormedLayout prog]
    {entry : Label} (h : entry ∈ Kraken.Program.labels prog)
    (hlbl : L.label? entry = prog.toExecutable.labels.label? entry) :
    L.label? entry = some ((prog.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem h)) :=
  hlbl.trans (Option.some_get (Kraken.label?_isSome_of_mem h)).symm

theorem step_bl_callSpec {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} {lbl : Label} {hmem_lbl : lbl ∈ Kraken.Program.labels prog}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .BL (.label lbl)⟩))
    (hlbl : L.label? lbl = prog.toExecutable.labels.label? lbl)
    (hspec : CallSpec prog (prog.toExecutable.addrOf (k + 1)) Pre Post (some lbl) hmem_lbl L)
    {s : MachineData} {post : MachineState → Prop}
    (hpre : Pre { s with regs := s.regs.setXReg .X30 (prog.toExecutable.addrOf (k + 1)).toBitVec })
    (hcont : ∀ s', Post { s with regs := s.regs.setXReg .X30 (prog.toExecutable.addrOf (k + 1)).toBitVec } s' →
      Eventually (step1 prog.toExecutable L) post ⟨s', prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_bl_label hd (label?_eq_some_get hmem_lbl hlbl) ?_
  refine eventually_trans _ _ _ _ (hspec _ hpre) ?_
  rintro ⟨s', pc'⟩ ⟨hpc', hpost⟩
  dsimp only at hpc' hpost
  rw [hpc']
  exact hcont s' hpost

theorem slice_getElem? {prog sub : Program} {k i : Nat} {d : Directive}
    (hk : (prog.drop k).take sub.length = sub) (hi : sub[i]? = some d) :
    prog[k + i]? = some d := by
  have hlt : i < sub.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi
  have h1 := congrArg (·[i]?) hk
  rw [List.getElem?_take_of_lt hlt, List.getElem?_drop] at h1
  exact h1.trans hi

theorem slice_of_slice {prog big sub : Program} {k off : Nat}
    (hk : (prog.drop k).take big.length = big)
    (hsub : (big.drop off).take sub.length = sub)
    (hbound : off + sub.length ≤ big.length) :
    (prog.drop (k + off)).take sub.length = sub := by
  have h : (((prog.drop k).take big.length).drop off).take sub.length = sub := by
    rw [hk]; exact hsub
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)] at h
  exact h

theorem callSpec_eq_of_getElem? {L : Labels} {prog : Program} [WellFormedLayout prog]
    {entry : Label} {k : Nat} {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {h : entry ∈ Kraken.Program.labels prog}
    (hd : prog[k]? = some (.label entry)) :
    CallSpec prog ra Pre Post (some entry) h L =
      (∀ s : MachineData, Pre s →
        Eventually (step1 prog.toExecutable L) (fun st => st.pc = ra ∧ Post s st.data)
          ⟨s, prog.toExecutable.addrOf k⟩) := by
  simp only [CallSpec, Kraken.CallSpec, Kraken.label?_of_getElem? hd, Option.get_some]

theorem and_mask64 (v : BitVec 64) (b : Bool) :
    v &&& (if b then 0xffffffffffffffff#64 else 0#64) = if b then v else 0#64 := by
  cases b
  · simp
  · simp only [↓reduceIte, show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

theorem mask64_and (v : BitVec 64) (b : Bool) :
    (if b then 0xffffffffffffffff#64 else 0#64) &&& v = if b then v else 0#64 := by
  cases b
  · simp
  · simp only [↓reduceIte, show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.allOnes_and]

theorem sbc_zero_zero_eq (c : Bool) :
    (0#64 : BitVec 64) - 0#64 - BitVec.ofNat 64 (!c).toNat =
      if !c then 0xffffffffffffffff#64 else 0#64 := by
  cases c <;> decide

/-! ### 1. `__ecp_nistz384_add_to` (27 directives) -/

theorem __ecp_nistz384_add_to_spec (L : Labels) [WellFormedLayout Asm.__ecp_nistz384_add_to]
    (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec Asm.__ecp_nistz384_add_to ra
      (fun s => a.Canonical ∧ b.Canonical ∧
        RegLimbs s.regs = a ∧ AltLimbs s.regs = b ∧
        s.regs.X30.toBitVec = ra.toBitVec ∧
        s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧
        RegLimbs s'.regs = res ∧
        InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
      "__ecp_nistz384_add_to" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro s ⟨ha, hb, hra, hrb, hlr, hmem⟩
  have ha0 : s.regs.X16.toBitVec = a.l0 := by rw [← hra]; rfl
  have ha1 : s.regs.X17.toBitVec = a.l1 := by rw [← hra]; rfl
  have ha2 : s.regs.X19.toBitVec = a.l2 := by rw [← hra]; rfl
  have ha3 : s.regs.X20.toBitVec = a.l3 := by rw [← hra]; rfl
  have ha4 : s.regs.X21.toBitVec = a.l4 := by rw [← hra]; rfl
  have ha5 : s.regs.X22.toBitVec = a.l5 := by rw [← hra]; rfl
  have hb0 : s.regs.X10.toBitVec = b.l0 := by rw [← hrb]; rfl
  have hb1 : s.regs.X11.toBitVec = b.l1 := by rw [← hrb]; rfl
  have hb2 : s.regs.X12.toBitVec = b.l2 := by rw [← hrb]; rfl
  have hb3 : s.regs.X13.toBitVec = b.l3 := by rw [← hrb]; rfl
  have hb4 : s.regs.X14.toBitVec = b.l4 := by rw [← hrb]; rfl
  have hb5 : s.regs.X15.toBitVec = b.l5 := by rw [← hrb]; rfl
  refine step_label (k := 0) rfl ?_
  refine step_adds_rr (k := 1) rfl fun u0 c0 st0 _ hst0 hu0 => ?_
  refine step_adcs_rr (k := 2) rfl fun u1 c1 st1 hst1 hu1 => ?_
  refine step_adcs_rr (k := 3) rfl fun u2 c2 st2 hst2 hu2 => ?_
  refine step_adcs_rr (k := 4) rfl fun u3 c3 st3 hst3 hu3 => ?_
  refine step_adcs_rr (k := 5) rfl fun u4 c4 st4 hst4 hu4 => ?_
  refine step_adcs_rr (k := 6) rfl fun u5 c5 st5 hst5 hu5 => ?_
  refine step_adc_rr (k := 7) rfl fun ctop _ hctop _ => ?_
  have hctop_eq : ctop = BitVec.ofNat 64 c5.toNat := by
    rw [hctop, hst5]; simp
  refine step_sub_p_cond_store_ret (k := 8)
    (s0 := .X16) (s1 := .X17) (s2 := .X19) (s3 := .X20) (s4 := .X21) (s5 := .X22)
    (ctop := .X1) (k1r := .X23)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
    (c1 := c5) (old := old) (ra := ra) (R := R)
    (by simp_xreg_fast; exact hctop_eq)
    (by simp_xreg_fast; exact hlr)
    (by simp_xreg_fast; exact hmem) ?_
  intro t cf stf m'
  dsimp only
  intro hsubp hm' s' hreg hbase h49 hm_eq
  simp_xreg_fast at hu0 hu1 hu2 hu3 hu4 hu5 hsubp hm' hreg
  try dsimp only [Reg64s.getXReg] at hu0 hu1 hu2 hu3 hu4 hu5 hsubp hm' hreg
  rw [ha0, hb0] at hu0
  rw [ha1, hb1, hst0] at hu1
  rw [ha2, hb2, hst1] at hu2
  rw [ha3, hb3, hst2] at hu3
  rw [ha4, hb4, hst3] at hu4
  rw [ha5, hb5, hst4] at hu5
  let u : Limbs6 := ⟨u0, u1, u2, u3, u4, u5⟩
  have hu_eq : (u.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ) :=
    add6_telescope hu0 hu1 hu2 hu3 hu4 hu5
  have hlt : (u.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ) := by
    have ha' : (a.toNat : ℤ) < p := Int.ofNat_lt.mpr ha
    have hb' : (b.toNat : ℤ) < p := Int.ofNat_lt.mpr hb
    omega
  have hspec := add_cond_sub_int ha hb u.toNat_lt t.toNat_lt c5 (!c5 && !cf) hu_eq
    (sub7_of_sub6 hsubp hlt)
  let res : Limbs6 := if (!c5 && !cf) then u else t
  have hres_nat : res.toNat = if (!c5 && !cf) then u.toNat else t.toNat := by
    dsimp only [res]; split_ifs <;> rfl
  refine ⟨rfl, res, by rw [Limbs6.Canonical, hres_nat]; exact hspec.1,
    by rw [Limbs6.toFp, hres_nat]; exact hspec.2, hreg, ?_, by rw [hm_eq]; exact hm'⟩
  rcases hbase with ⟨hx0, hsp, h24, h25, h26, h27, h28, h29, h30, hv⟩
  try dsimp only at hx0 hsp h24 h25 h26 h27 h28 h29 h30 hv
  simp_xreg_fast at hx0 hsp h24 h25 h26 h27 h28 h29 h30
  have h3 := h49 .X3 (by simp) (by decide)
  have h4 := h49 .X4 (by simp) (by decide)
  have h5 := h49 .X5 (by simp) (by decide)
  have h6 := h49 .X6 (by simp) (by decide)
  have h7 := h49 .X7 (by simp) (by decide)
  have h8 := h49 .X8 (by simp) (by decide)
  have h9 := h49 .X9 (by simp) (by decide)
  dsimp only [Reg64s.getXReg] at h3 h4 h5 h6 h7 h8 h9
  simp_xreg_fast at h3 h4 h5 h6 h7 h8 h9
  exact ⟨⟨hx0, hsp, h24, h25, h26, h27, h28, h29, h30, hv⟩, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### 2. Shared tail for `__ecp_nistz384_sub_from` & `__ecp_nistz384_sub_morf` -/

private def subMaskedCStoreRetFrag : Program := p384_slice 657 13

private theorem subMaskedCStoreRet_spec (L : Labels) [WellFormedLayout subMaskedCStoreRetFrag]
    (a b d old : Limbs6) (borrow : Bool) (ra : Int64) (R : DataMem → Prop) :
    CallSpec subMaskedCStoreRetFrag ra
      (fun s => a.Canonical ∧ b.Canonical ∧
        RegLimbs s.regs = d ∧
        s.regs.X1.toBitVec = (if borrow then 0xffffffffffffffff#64 else 0#64) ∧
        ((d.toNat : ℤ) - (if borrow then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ)) ∧
        s.regs.X30.toBitVec = ra.toBitVec ∧
        s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
        RegLimbs s'.regs = res ∧
        InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R) (L := L) := by
  rintro s ⟨ha, hb, hd, hx1, hdiff, hlr, hmem⟩
  dsimp only [CallSpec, Kraken.CallSpec]
  rw [show Kraken.Layout.start subMaskedCStoreRetFrag = subMaskedCStoreRetFrag.toExecutable.addrOf 0 from
    (Kraken.Executable.addrOf_zero (e := subMaskedCStoreRetFrag.toExecutable)).symm]
  have hd0 : s.regs.X16.toBitVec = d.l0 := by rw [← hd]; rfl
  have hd1 : s.regs.X17.toBitVec = d.l1 := by rw [← hd]; rfl
  have hd2 : s.regs.X19.toBitVec = d.l2 := by rw [← hd]; rfl
  have hd3 : s.regs.X20.toBitVec = d.l3 := by rw [← hd]; rfl
  have hd4 : s.regs.X21.toBitVec = d.l4 := by rw [← hd]; rfl
  have hd5 : s.regs.X22.toBitVec = d.l5 := by rw [← hd]; rfl
  refine step_and_ri (k := 0) rfl ?_
  refine step_and_ri (k := 1) rfl ?_
  refine step_and_ri (k := 2) rfl ?_
  refine step_subs_rr (k := 3) rfl fun r0 c0 st0 hst0 hr0 => ?_
  refine step_sbcs_rr (k := 4) rfl fun r1 c1 st1 hst1 _ hr1 => ?_
  refine step_sbcs_rr (k := 5) rfl fun r2 c2 st2 hst2 _ hr2 => ?_
  refine step_sbcs_rr (k := 6) rfl fun r3 c3 st3 hst3 _ hr3 => ?_
  refine step_sbcs_rr (k := 7) rfl fun r4 c4 st4 hst4 _ hr4 => ?_
  refine step_sbc_rr (k := 8) rfl fun r5 c5 _ hr5 => ?_
  refine step_stp6_reg (k := 9) rfl rfl rfl (old := old)
    (by simp_xreg_fast; dsimp only [Reg64s.getXReg]
        simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hmem)
    fun m' hm' => ?_
  refine step_ret (k := 12) rfl (ra := ra)
    (by simp_xreg_fast; exact hlr) ?_
  simp_xreg_fast at hr0 hr1 hr2 hr3 hr4 hr5 hm'
  try dsimp only [Reg64s.getXReg] at hr0 hr1 hr2 hr3 hr4 hr5 hm'
  rw [hd0, hx1] at hr0
  rw [hd1, hx1, hst0] at hr1
  rw [hd2, hx1, hst1] at hr2
  rw [hd3, hst2] at hr3
  rw [hd4, hst3] at hr4
  rw [hd5, hst4] at hr5
  let res : Limbs6 := ⟨r0, r1, r2, r3, r4, r5⟩
  let maskC : Limbs6 :=
    ⟨(if borrow then 0xffffffffffffffff#64 else 0#64) &&& (-4294967295 : Int64).toBitVec,
     (if borrow then 0xffffffffffffffff#64 else 0#64) &&& (4294967295 : Int64).toBitVec,
     (if borrow then 0xffffffffffffffff#64 else 0#64) &&& (1 : Int64).toBitVec,
     0#64, 0#64, 0#64⟩
  have hmaskC_nat : (maskC.toNat : ℤ) = if borrow then (C : ℤ) else 0 := by
    cases borrow
    · dsimp only [maskC, Limbs6.toNat]; decide
    · dsimp only [maskC, Limbs6.toNat]; unfold C p; norm_num
  have htel : (res.toNat : ℤ) - (if !c5 then (2 ^ 384 : ℤ) else 0) =
      (d.toNat : ℤ) - (if borrow then (C : ℤ) else 0) := by
    rw [← hmaskC_nat]
    exact sub6_telescope (a := d) (b := maskC) (d := res)
      (b0 := !c0) (b1 := !c1) (b2 := !c2) (b3 := !c3) (b4 := !c4) (b5 := !c5)
      hr0 hr1 hr2 hr3 hr4 hr5
  have hspec := sub_masked_C_int ha hb d.toNat_lt res.toNat_lt borrow (!c5) hdiff htel
  refine ⟨rfl, res, hspec.1, hspec.2,
    by dsimp only [RegLimbs]; simp_xreg_fast; rfl,
    ⟨⟨by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast,
      by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, mk_state_vregs _ _ _ _ _⟩,
     by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast⟩, ?_⟩
  simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hm'

/-! ### 3. `__ecp_nistz384_sub_from` (24 directives, disjoint & in-place) -/

theorem __ecp_nistz384_sub_from_spec_general (L : Labels) [WellFormedLayout Asm.__ecp_nistz384_sub_from]
    (a b old : Limbs6) (ra : Int64) (P R_b R_out : DataMem → Prop) :
    CallSpec Asm.__ecp_nistz384_sub_from ra
      (fun s => a.Canonical ∧ b.Canonical ∧
        RegLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        P s.dmem ∧
        (∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b) ∧
        (∀ m, P m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out))
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
        RegLimbs s'.regs = res ∧
        InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out)
      "__ecp_nistz384_sub_from" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro s ⟨ha, hb, hra, hlr, hP, hPb, hPout⟩
  have ha0 : s.regs.X16.toBitVec = a.l0 := by rw [← hra]; rfl
  have ha1 : s.regs.X17.toBitVec = a.l1 := by rw [← hra]; rfl
  have ha2 : s.regs.X19.toBitVec = a.l2 := by rw [← hra]; rfl
  have ha3 : s.regs.X20.toBitVec = a.l3 := by rw [← hra]; rfl
  have ha4 : s.regs.X21.toBitVec = a.l4 := by rw [← hra]; rfl
  have ha5 : s.regs.X22.toBitVec = a.l5 := by rw [← hra]; rfl
  refine step_label (k := 0) rfl ?_
  refine step_ldp6_reg (k := 1) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (x := b) (by dsimp only [Reg64s.getXReg]; simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hPb _ hP) ?_
  refine step_subs_rr (k := 4) rfl fun d0 c0 st0 hst0 hd0 => ?_
  refine step_sbcs_rr (k := 5) rfl fun d1 c1 st1 hst1 _ hd1 => ?_
  refine step_sbcs_rr (k := 6) rfl fun d2 c2 st2 hst2 _ hd2 => ?_
  refine step_sbcs_rr (k := 7) rfl fun d3 c3 st3 hst3 _ hd3 => ?_
  refine step_sbcs_rr (k := 8) rfl fun d4 c4 st4 hst4 _ hd4 => ?_
  refine step_sbcs_rr (k := 9) rfl fun d5 c5 st5 hst5 _ hd5 => ?_
  refine step_sbc_rr (k := 10) rfl fun x1v _ hx1v _ => ?_
  simp_xreg_fast at hd0 hd1 hd2 hd3 hd4 hd5 hx1v
  try dsimp only [Reg64s.getXReg] at hd0 hd1 hd2 hd3 hd4 hd5 hx1v
  rw [ha0] at hd0; rw [ha1, hst0] at hd1; rw [ha2, hst1] at hd2
  rw [ha3, hst2] at hd3; rw [ha4, hst3] at hd4; rw [ha5, hst4] at hd5
  let d : Limbs6 := ⟨d0, d1, d2, d3, d4, d5⟩
  have hdiff : (d.toNat : ℤ) - (if !c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ) :=
    sub6_telescope (b0 := !c0) (b1 := !c1) (b2 := !c2) (b3 := !c3) (b4 := !c4) (b5 := !c5)
      hd0 hd1 hd2 hd3 hd4 hd5
  have hx1_eq : x1v = if !c5 then 0xffffffffffffffff#64 else 0#64 := by
    rw [hx1v, hst5]; exact sbc_zero_zero_eq c5
  kret (subMaskedCStoreRet_spec L a b d old (!c5) ra R_out)
    (by refine ⟨ha, hb, ?_, ?_, hdiff, ?_, ?_⟩
        · dsimp only [RegLimbs]; simp_xreg_fast; rfl
        · simp_xreg_fast; exact hx1_eq
        · simp_xreg_fast; exact hlr
        · simp_xreg_fast; exact hPout _ hP)
  rintro s' ⟨res, hcan, hfp, hreg, hsaved, hm'⟩
  refine ⟨rfl, res, hcan, hfp, hreg, ?_, by simp_xreg_fast at hm'; exact hm'⟩
  rcases hsaved with ⟨⟨h0, hsp, h24, h25, h26, h27, h28, h29, h30, hv⟩, h3, h4, h5, h6, h7, h8, h9⟩
  simp_xreg_fast at h0 hsp h24 h25 h26 h27 h28 h29 h30 h3 h4 h5 h6 h7 h8 h9
  exact ⟨⟨h0, hsp, h24, h25, h26, h27, h28, h29, h30, hv⟩, h3, h4, h5, h6, h7, h8, h9⟩

theorem __ecp_nistz384_sub_from_spec (L : Labels) [WellFormedLayout Asm.__ecp_nistz384_sub_from]
    (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec Asm.__ecp_nistz384_sub_from ra
      (fun s => a.Canonical ∧ b.Canonical ∧
        RegLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        s.dmem =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
        RegLimbs s'.regs = res ∧
        InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
      "__ecp_nistz384_sub_from" (L := L) := by
  intro s ⟨ha, hb, hra, hlr, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (__ecp_nistz384_sub_from_spec_general L a b old ra
      (Limbs6At s.regs.X2.toBitVec b ⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (Limbs6At s.regs.X2.toBitVec b ⋆ R) s
      ⟨ha, hb, hra, hlr, hmem, fun _ h => by ecancel using h, fun _ h => by ecancel using h⟩)
  rintro ⟨s', pc'⟩ ⟨hpc, res, hcan, hfp, hreg, hsaved, hm'⟩
  exact ⟨hpc, res, hcan, hfp, hreg, hsaved, by ecancel using hm'⟩

theorem __ecp_nistz384_sub_from_inplace_spec (L : Labels) [WellFormedLayout Asm.__ecp_nistz384_sub_from]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec Asm.__ecp_nistz384_sub_from ra
      (fun s => a.Canonical ∧ b.Canonical ∧
        RegLimbs s.regs = a ∧ s.regs.X0 = s.regs.X2 ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        s.dmem =⋆ Limbs6At s.regs.X0.toBitVec b ⋆ R)
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
        RegLimbs s'.regs = res ∧
        InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
      "__ecp_nistz384_sub_from" (L := L) := by
  intro s ⟨ha, hb, hra, heq, hlr, hmem⟩
  exact __ecp_nistz384_sub_from_spec_general L a b b ra
    (Limbs6At s.regs.X0.toBitVec b ⋆ R) R R s
    ⟨ha, hb, hra, hlr, hmem, fun _ h => by rwa [← heq], fun _ h => h⟩

/-! ### 4. `__ecp_nistz384_sub_morf` (24 directives, disjoint & in-place) -/

theorem __ecp_nistz384_sub_morf_spec_general (L : Labels) [WellFormedLayout Asm.__ecp_nistz384_sub_morf]
    (a b old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec Asm.__ecp_nistz384_sub_morf ra
      (fun s => a.Canonical ∧ b.Canonical ∧
        RegLimbs s.regs = b ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        P s.dmem ∧
        (∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out))
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
        RegLimbs s'.regs = res ∧
        InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out)
      "__ecp_nistz384_sub_morf" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro s ⟨ha, hb, hrb, hlr, hP, hPa, hPout⟩
  have hb0 : s.regs.X16.toBitVec = b.l0 := by rw [← hrb]; rfl
  have hb1 : s.regs.X17.toBitVec = b.l1 := by rw [← hrb]; rfl
  have hb2 : s.regs.X19.toBitVec = b.l2 := by rw [← hrb]; rfl
  have hb3 : s.regs.X20.toBitVec = b.l3 := by rw [← hrb]; rfl
  have hb4 : s.regs.X21.toBitVec = b.l4 := by rw [← hrb]; rfl
  have hb5 : s.regs.X22.toBitVec = b.l5 := by rw [← hrb]; rfl
  refine step_label (k := 0) rfl ?_
  refine step_ldp6_reg (k := 1) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (x := a) (by dsimp only [Reg64s.getXReg]; simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hPa _ hP) ?_
  refine step_subs_rr (k := 4) rfl fun d0 c0 st0 hst0 hd0 => ?_
  refine step_sbcs_rr (k := 5) rfl fun d1 c1 st1 hst1 _ hd1 => ?_
  refine step_sbcs_rr (k := 6) rfl fun d2 c2 st2 hst2 _ hd2 => ?_
  refine step_sbcs_rr (k := 7) rfl fun d3 c3 st3 hst3 _ hd3 => ?_
  refine step_sbcs_rr (k := 8) rfl fun d4 c4 st4 hst4 _ hd4 => ?_
  refine step_sbcs_rr (k := 9) rfl fun d5 c5 st5 hst5 _ hd5 => ?_
  refine step_sbc_rr (k := 10) rfl fun x1v _ hx1v _ => ?_
  simp_xreg_fast at hd0 hd1 hd2 hd3 hd4 hd5 hx1v
  try dsimp only [Reg64s.getXReg] at hd0 hd1 hd2 hd3 hd4 hd5 hx1v
  rw [hb0] at hd0; rw [hb1, hst0] at hd1; rw [hb2, hst1] at hd2
  rw [hb3, hst2] at hd3; rw [hb4, hst3] at hd4; rw [hb5, hst4] at hd5
  let d : Limbs6 := ⟨d0, d1, d2, d3, d4, d5⟩
  have hdiff : (d.toNat : ℤ) - (if !c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ) :=
    sub6_telescope (b0 := !c0) (b1 := !c1) (b2 := !c2) (b3 := !c3) (b4 := !c4) (b5 := !c5)
      hd0 hd1 hd2 hd3 hd4 hd5
  have hx1_eq : x1v = if !c5 then 0xffffffffffffffff#64 else 0#64 := by
    rw [hx1v, hst5]; exact sbc_zero_zero_eq c5
  kret (subMaskedCStoreRet_spec L a b d old (!c5) ra R_out)
    (by refine ⟨ha, hb, ?_, ?_, hdiff, ?_, ?_⟩
        · dsimp only [RegLimbs]; simp_xreg_fast; rfl
        · simp_xreg_fast; exact hx1_eq
        · simp_xreg_fast; exact hlr
        · simp_xreg_fast; exact hPout _ hP)
  rintro s' ⟨res, hcan, hfp, hreg, hsaved, hm'⟩
  refine ⟨rfl, res, hcan, hfp, hreg, ?_, by simp_xreg_fast at hm'; exact hm'⟩
  rcases hsaved with ⟨⟨h0, hsp, h24, h25, h26, h27, h28, h29, h30, hv⟩, h3, h4, h5, h6, h7, h8, h9⟩
  simp_xreg_fast at h0 hsp h24 h25 h26 h27 h28 h29 h30 h3 h4 h5 h6 h7 h8 h9
  exact ⟨⟨h0, hsp, h24, h25, h26, h27, h28, h29, h30, hv⟩, h3, h4, h5, h6, h7, h8, h9⟩

theorem __ecp_nistz384_sub_morf_spec (L : Labels) [WellFormedLayout Asm.__ecp_nistz384_sub_morf]
    (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec Asm.__ecp_nistz384_sub_morf ra
      (fun s => a.Canonical ∧ b.Canonical ∧
        RegLimbs s.regs = b ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        s.dmem =⋆ Limbs6At s.regs.X2.toBitVec a ⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
        RegLimbs s'.regs = res ∧
        InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X2.toBitVec a ⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
      "__ecp_nistz384_sub_morf" (L := L) := by
  intro s ⟨ha, hb, hrb, hlr, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (__ecp_nistz384_sub_morf_spec_general L a b old ra
      (Limbs6At s.regs.X2.toBitVec a ⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (Limbs6At s.regs.X2.toBitVec a ⋆ R) s
      ⟨ha, hb, hrb, hlr, hmem, fun _ h => by ecancel using h, fun _ h => by ecancel using h⟩)
  rintro ⟨s', pc'⟩ ⟨hpc, res, hcan, hfp, hreg, hsaved, hm'⟩
  exact ⟨hpc, res, hcan, hfp, hreg, hsaved, by ecancel using hm'⟩

theorem __ecp_nistz384_sub_morf_inplace_spec (L : Labels) [WellFormedLayout Asm.__ecp_nistz384_sub_morf]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec Asm.__ecp_nistz384_sub_morf ra
      (fun s => a.Canonical ∧ b.Canonical ∧
        RegLimbs s.regs = b ∧ s.regs.X0 = s.regs.X2 ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        s.dmem =⋆ Limbs6At s.regs.X0.toBitVec a ⋆ R)
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
        RegLimbs s'.regs = res ∧
        InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
      "__ecp_nistz384_sub_morf" (L := L) := by
  intro s ⟨ha, hb, hrb, heq, hlr, hmem⟩
  exact __ecp_nistz384_sub_morf_spec_general L a b a ra
    (Limbs6At s.regs.X0.toBitVec a ⋆ R) R R s
    ⟨ha, hb, hrb, hlr, hmem, fun _ h => by rwa [← heq], fun _ h => h⟩

/-! ### 5. `__ecp_nistz384_div_by_2` (28 directives) -/

theorem __ecp_nistz384_div_by_2_spec (L : Labels) [WellFormedLayout Asm.__ecp_nistz384_div_by_2]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec Asm.__ecp_nistz384_div_by_2 ra
      (fun s => a.Canonical ∧
        RegLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ 2 * res.toFp = a.toFp ∧
        RegLimbs s'.regs = res ∧
        InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
      "__ecp_nistz384_div_by_2" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro s ⟨ha, hra, hlr, hmem⟩
  have ha0 : s.regs.X16.toBitVec = a.l0 := by rw [← hra]; rfl
  have ha1 : s.regs.X17.toBitVec = a.l1 := by rw [← hra]; rfl
  have ha2 : s.regs.X19.toBitVec = a.l2 := by rw [← hra]; rfl
  have ha3 : s.regs.X20.toBitVec = a.l3 := by rw [← hra]; rfl
  have ha4 : s.regs.X21.toBitVec = a.l4 := by rw [← hra]; rfl
  have ha5 : s.regs.X22.toBitVec = a.l5 := by rw [← hra]; rfl
  refine step_label (k := 0) rfl ?_
  refine step_orr_ri (k := 1) rfl ?_
  refine step_movz (k := 2) rfl ?_
  refine step_adds_rr (k := 3) rfl fun u0 c0 st0 _ hst0 hu0 => ?_
  refine step_sbcs_rr (k := 4) rfl fun u1 c1 st1 hst1 _ hu1 => ?_
  refine step_sbcs_rr (k := 5) rfl fun u2 c2 st2 hst2 _ hu2 => ?_
  refine step_sbcs_rr (k := 6) rfl fun u3 c3 st3 hst3 _ hu3 => ?_
  refine step_sbcs_rr (k := 7) rfl fun u4 c4 st4 hst4 _ hu4 => ?_
  refine step_sbcs_rr (k := 8) rfl fun u5 c5 st5 hst5 _ hu5 => ?_
  refine step_adc_rr (k := 9) rfl fun x1v _ hx1v _ => ?_
  refine step_ands_i (k := 10) rfl fun stz hstz => ?_
  refine step_csel (k := 11) rfl ?_
  refine step_csel (k := 12) rfl ?_
  refine step_csel (k := 13) rfl ?_
  refine step_csel (k := 14) rfl ?_
  refine step_csel (k := 15) rfl ?_
  refine step_csel (k := 16) rfl ?_
  refine step_csel (k := 17) rfl ?_
  refine step_extr1 (k := 18) rfl ?_
  refine step_extr1 (k := 19) rfl ?_
  refine step_extr1 (k := 20) rfl ?_
  refine step_extr1 (k := 21) rfl ?_
  refine step_extr1 (k := 22) rfl ?_
  refine step_extr1 (k := 23) rfl ?_
  refine step_stp6_reg (k := 24) rfl rfl rfl (old := old)
    (by simp_xreg_fast; dsimp only [Reg64s.getXReg]
        simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hmem)
    fun m' hm' => ?_
  refine step_ret (k := 27) rfl (ra := ra)
    (by simp_xreg_fast; exact hlr) ?_
  have hk2 : (0#64 ||| (4294967295 : Int64).toBitVec) = 0xffffffff#64 := by decide
  have hk1v : (((1 : Int64).toBitVec &&& 0xFFFF#64) <<< (MovShift.LSL0 (w := .W64)).toNat) = 1#64 := by decide
  simp_xreg_fast at hu0 hu1 hu2 hu3 hu4 hu5 hx1v hstz hm'
  try dsimp only [Reg64s.getXReg] at hu0 hu1 hu2 hu3 hu4 hu5 hx1v hstz hm'
  rw [ha0, hk2] at hu0
  rw [ha1, hk2, hst0] at hu1
  rw [ha2, hk1v, hst1] at hu2
  rw [ha3, hst2] at hu3
  rw [ha4, hst3] at hu4
  rw [ha5, hst4] at hu5
  rw [ha0] at hstz
  let u : Limbs6 := ⟨u0, u1, u2, u3, u4, u5⟩
  have hu_eq : (u.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (p : ℤ) :=
    add_p_aarch64_telescope hu0 hu1 hu2 hu3 hu4 hu5
  have hx1_eq : x1v = if c5 then 1#64 else 0#64 := by
    rw [hx1v, hst5]; cases c5 <;> decide
  have hev_iff : stz.z = decide (a.toNat % 2 = 0) := by
    rw [hstz]
    have hl0_mod : a.toNat % 2 = a.l0.toNat % 2 := by unfold Limbs6.toNat; omega
    rw [hl0_mod]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, show (1 : Int64).toBitVec = 1#64 from rfl]
    rw [BitVec.toNat_eq, BitVec.toNat_and, show (1#64).toNat = 1 from rfl,
        show (0#64).toNat = 0 from rfl, Nat.and_one_is_mod]
  let sel : Limbs6 := if stz.z then a else u
  let selc : Bool := if stz.z then false else c5
  let res : Limbs6 :=
    ⟨(sel.l1 <<< 63) ||| (sel.l0 >>> 1),
     (sel.l2 <<< 63) ||| (sel.l1 >>> 1),
     (sel.l3 <<< 63) ||| (sel.l2 >>> 1),
     (sel.l4 <<< 63) ||| (sel.l3 >>> 1),
     (sel.l5 <<< 63) ||| (sel.l4 >>> 1),
     ((if selc then 1#64 else 0#64) <<< 63) ||| (sel.l5 >>> 1)⟩
  have h2res : 2 * res.toNat = if a.toNat % 2 = 0 then a.toNat else a.toNat + p := by
    have hshr := extr6_shr1 sel selc
    by_cases hev : a.toNat % 2 = 0
    · have hz : stz.z = true := by rw [hev_iff]; simp [hev]
      have hsel : sel = a := by simp [sel, hz]
      have hselc : selc = false := by simp [selc, hz]
      have hal0 : a.l0.toNat % 2 = 0 := by unfold Limbs6.toNat at hev; omega
      simp only [hev, ↓reduceIte]
      simpa [res, hsel, hselc, hal0] using hshr
    · have hz : stz.z = false := by rw [hev_iff]; simp [hev]
      have hsel : sel = u := by simp [sel, hz]
      have hselc : selc = c5 := by simp [selc, hz]
      have hu0_even : u.l0.toNat % 2 = 0 := by
        dsimp only [u]
        have : a.l0.toNat % 2 = 1 := by unfold Limbs6.toNat at hev; omega
        have : (0xffffffff#64 : BitVec 64).toNat % 2 = 1 := by decide
        cases c0 <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hu0 <;> omega
      simp only [hev, ↓reduceIte]
      have hshr' : 2 * res.toNat = u.toNat + if c5 then 2 ^ 384 else 0 := by
        simpa [res, hsel, hselc, hu0_even] using hshr
      rw [hshr']
      exact_mod_cast hu_eq
  have hspec := div_by_2_mod_p_spec ha h2res
  refine ⟨rfl, res, hspec.1, hspec.2, ?_,
    ⟨⟨by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast,
      by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, mk_state_vregs _ _ _ _ _⟩,
     by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast⟩, ?_⟩
  · dsimp only [RegLimbs, CondCode.interp]
    simp_xreg_fast
    dsimp only [Reg64s.getXReg]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, hx1_eq]
    dsimp only [res, sel, selc, u]
    by_cases hz : stz.z = true <;> simp [hz]
  · rw [ha0, ha1, ha2, ha3, ha4, ha5, hx1_eq] at hm'
    simp only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, CondCode.interp] at hm'
    cases hz : stz.z <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at hm' <;>
      simpa [res, sel, selc, hz, u] using hm'

/-! ### 6. Exported leaf function: `ecp_nistz384_neg` (31 directives, 0B stack) -/

theorem ecp_nistz384_neg_spec_general (L : Labels) [WellFormedLayout Asm.ecp_nistz384_neg]
    (a old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec Asm.ecp_nistz384_neg ra
      (fun t => a.Canonical ∧
        AAPCS64.Call 0 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧
        FullRet 0 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      "ecp_nistz384_neg" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro t ⟨ha, ⟨hsp, hlr, hmem⟩, hPa, hPout⟩
  have hmem_a : t.dmem =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ (Reserve 0 t.regs.SP.toBitVec ⋆ R_a) := by
    have := sep_lift (fun _ h => hPa _ h) hmem
    ecancel using this
  have hmem_out : t.dmem =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ (Reserve 0 t.regs.SP.toBitVec ⋆ R_out) := by
    have := sep_lift (fun _ h => hPout _ h) hmem
    ecancel using this
  refine step_label (k := 0) rfl ?_
  refine step_ldp6_reg (k := 1) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (x := a) (by dsimp only [Reg64s.getXReg]; simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hmem_a) ?_
  refine step_orr_rr (k := 4) rfl ?_
  refine step_orr_rr (k := 5) rfl ?_
  refine step_orr_rr (k := 6) rfl ?_
  refine step_orr_rr (k := 7) rfl ?_
  refine step_orr_rr (k := 8) rfl ?_
  refine step_subs_imm (k := 9) rfl fun stz hstz => ?_
  refine step_csinv (k := 10) rfl ?_
  refine step_orr_ri (k := 11) rfl ?_
  refine step_orr_ri (k := 12) rfl ?_
  refine step_movn (k := 13) rfl ?_
  refine step_movn (k := 14) rfl ?_
  refine step_subs_rr (k := 15) rfl fun d0 c0 st0 hst0 hd0 => ?_
  refine step_sbcs_rr (k := 16) rfl fun d1 c1 st1 hst1 _ hd1 => ?_
  refine step_sbcs_rr (k := 17) rfl fun d2 c2 st2 hst2 _ hd2 => ?_
  refine step_sbcs_rr (k := 18) rfl fun d3 c3 st3 hst3 _ hd3 => ?_
  refine step_sbcs_rr (k := 19) rfl fun d4 c4 st4 hst4 _ hd4 => ?_
  refine step_sbc_rr (k := 20) rfl fun d5 c5 _ hd5 => ?_
  refine step_and_rr (k := 21) rfl ?_
  refine step_and_rr (k := 22) rfl ?_
  refine step_and_rr (k := 23) rfl ?_
  refine step_and_rr (k := 24) rfl ?_
  refine step_and_rr (k := 25) rfl ?_
  refine step_and_rr (k := 26) rfl ?_
  refine step_stp6_reg (k := 27) rfl rfl rfl (old := old)
    (by simp_xreg_fast; dsimp only [Reg64s.getXReg]
        simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hmem_out)
    fun m' hm' => ?_
  refine step_ret (k := 30) rfl (ra := ra)
    (by simp_xreg_fast; exact hlr) ?_
  -- Clean up arithmetic: `d = p - a`, `mask = (if a ≠ 0 then -1 else 0)`, `res = d &&& mask`
  have hlp0 : (0#64 ||| (4294967295 : Int64).toBitVec) = Limbs6.Lpoly.l0 := by decide
  have hlp1 : (0#64 ||| (-4294967296 : Int64).toBitVec) = Limbs6.Lpoly.l1 := by decide
  have hlp2 : (~~~(((1 : Int64).toBitVec &&& 0xFFFF#64) <<< (MovShift.LSL0 (w := .W64)).toNat)) = Limbs6.Lpoly.l2 := by decide
  have hlp3 : (~~~(((0 : Int64).toBitVec &&& 0xFFFF#64) <<< (MovShift.LSL0 (w := .W64)).toNat)) = Limbs6.Lpoly.l3 := by decide
  simp_xreg_fast at hstz hd0 hd1 hd2 hd3 hd4 hd5 hm'
  try dsimp only [Reg64s.getXReg] at hstz hd0 hd1 hd2 hd3 hd4 hd5 hm'
  rw [hlp0] at hd0
  rw [hlp1, hst0] at hd1
  rw [hlp2, hst1] at hd2
  rw [hlp3, hst2] at hd3
  rw [hlp3, hst3] at hd4
  rw [hlp3, hst4] at hd5
  let d : Limbs6 := ⟨d0, d1, d2, d3, d4, d5⟩
  have hd_tel : (d.toNat : ℤ) - (if !c5 then (2 ^ 384 : ℤ) else 0) = (p : ℤ) - (a.toNat : ℤ) := by
    rw [← Limbs6.Lpoly_toNat]
    exact sub6_telescope (b0 := !c0) (b1 := !c1) (b2 := !c2) (b3 := !c3) (b4 := !c4) (b5 := !c5)
      hd0 hd1 hd2 hd3 hd4 hd5
  have hd_eq : d.toNat = p - a.toNat := by
    have hdlt := d.toNat_lt
    have hpR := p_lt_R
    have ha' : a.toNat < p := ha
    cases hc5 : c5
    · simp only [hc5, Bool.not_false, ↓reduceIte] at hd_tel; omega
    · simp only [hc5, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sub_zero] at hd_tel; omega
  have hz_iff : stz.z = decide (a.toNat = 0) := by
    rw [hstz, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.sub_zero]
    have hor : ((a.l0 ||| a.l1) ||| (a.l2 ||| a.l3)) ||| (a.l4 ||| a.l5) =
        a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5 := by simp only [BitVec.or_assoc]
    rw [hor]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, Limbs6.or_all_eq_zero_iff]
  let res : Limbs6 := if a.toNat = 0 then .zero else d
  have hres_nat : res.toNat = if a.toNat = 0 then 0 else p - a.toNat := by
    dsimp only [res]; split_ifs <;> simp [hd_eq]
  have hspec := neg_mod_p_spec ha
  have hmask_eq : (if CondCode.EQ.interp stz then 0#64 else ~~~0#64) =
      if !decide (a.toNat = 0) then 0xffffffffffffffff#64 else 0#64 := by
    simp only [CondCode.interp, hz_iff]
    cases decide (a.toNat = 0) <;> decide
  refine ⟨rfl, res, by rw [Limbs6.Canonical, hres_nat]; exact hspec.1,
    by rw [Limbs6.toFp, hres_nat]; exact hspec.2,
    ⟨⟨by simp_xreg_fast, ⟨by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast,
      by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast, by simp_xreg_fast⟩, ?_⟩,
     by dsimp only [SavedVRegs]; rw [mk_data_vregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  rw [hmask_eq] at hm'
  simp only [and_mask64, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at hm'
  have hm_res : m' =⋆ Limbs6At t.regs.X0.toBitVec res ⋆ (Reserve 0 t.regs.SP.toBitVec ⋆ R_out) := by
    by_cases ha0 : a.toNat = 0
    · simp only [ha0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm'
      simpa [res, ha0, Limbs6.zero] using hm'
    · simp only [ha0, decide_false, Bool.not_false, ↓reduceIte] at hm'
      simpa [res, ha0, d] using hm'
  ecancel using hm_res

theorem ecp_nistz384_neg_spec (L : Labels) [WellFormedLayout Asm.ecp_nistz384_neg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec Asm.ecp_nistz384_neg ra
      (fun t => a.Canonical ∧
        AAPCS64.Call 0 (Limbs6At t.regs.X1.toBitVec a ⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧
        FullRet 0 (Limbs6At t.regs.X1.toBitVec a ⋆ Limbs6At t.regs.X0.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_neg" (L := L) := by
  intro t ⟨ha, hcall⟩
  refine eventually_weaken _ _ _ _ ?_
    (ecp_nistz384_neg_spec_general L a old ra
      (Limbs6At t.regs.X1.toBitVec a ⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R)
      (Limbs6At t.regs.X0.toBitVec old ⋆ R)
      (Limbs6At t.regs.X1.toBitVec a ⋆ R) t
      ⟨ha, hcall, fun _ h => by ecancel using h, fun _ h => by ecancel using h⟩)
  rintro ⟨st, pc⟩ ⟨hpc, res, hcan, hfp, ⟨hsp, hsr, hm⟩, hvr⟩
  exact ⟨hpc, res, hcan, hfp, ⟨⟨hsp, hsr, by ecancel using hm⟩, hvr⟩⟩

theorem ecp_nistz384_neg_inplace_spec (L : Labels) [WellFormedLayout Asm.ecp_nistz384_neg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec Asm.ecp_nistz384_neg ra
      (fun t => a.Canonical ∧ t.regs.X0 = t.regs.X1 ∧
        AAPCS64.Call 0 (Limbs6At t.regs.X0.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧
        FullRet 0 (Limbs6At t.regs.X0.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_neg" (L := L) := by
  intro t ⟨ha, heq, hcall⟩
  exact ecp_nistz384_neg_spec_general L a a ra
    (Limbs6At t.regs.X0.toBitVec a ⋆ R) R R t
    ⟨ha, hcall, fun _ h => by rwa [← heq], fun _ h => h⟩

/-! ### 7. Exported wrappers over any ambient `prog` containing the wrapper slice -/

theorem ecp_nistz384_div_by_2_spec_general {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_div_by_2.length = Asm.ecp_nistz384_div_by_2)
    {hmem_entry : "ecp_nistz384_div_by_2" ∈ Kraken.Program.labels prog}
    {hmem_callee : "__ecp_nistz384_div_by_2" ∈ Kraken.Program.labels prog}
    (hlbl_callee : L.label? "__ecp_nistz384_div_by_2" = prog.toExecutable.labels.label? "__ecp_nistz384_div_by_2")
    (hcallee : ∀ (a old : Limbs6) (ra' : Int64) (R' : DataMem → Prop),
      CallSpec prog ra'
        (fun s => a.Canonical ∧ RegLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra'.toBitVec ∧
          s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R')
        (fun s s' => ∃ res : Limbs6, res.Canonical ∧ 2 * res.toFp = a.toFp ∧
          RegLimbs s'.regs = res ∧ InternalCC.SavedAddSub s s' ∧
          s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R')
        "__ecp_nistz384_div_by_2" (L := L))
    (a old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec prog ra
      (fun t => a.Canonical ∧
        AAPCS64.Call 64 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ 2 * res.toFp = a.toFp ∧
        FullRet 64 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      "ecp_nistz384_div_by_2" (L := L) := by
  rw [callSpec_eq_of_getElem? (slice_getElem? hk (i := 0) rfl)]
  rintro t ⟨ha, ⟨hsp, hlr, hmem⟩, hPa, hPout⟩
  refine step_label (slice_getElem? hk (i := 0) rfl) ?_
  refine step_fragment_slice (k := k + 1) (k' := k + 6)
    (save64Prologue_spec L P) ⟨hsp, hmem⟩ ?_ rfl
    (slice_of_slice hk (off := 1) (sub := save64Prologue) rfl (by decide))
  rintro s1 ⟨hr1, hv1, hm1⟩
  have hm1_a : s1.dmem =⋆ Limbs6At (s1.regs.getXReg .X1).toBitVec a ⋆
      (Save64At (t.regs.SP.toBitVec - 64#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
        t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
        t.regs.X23.toBitVec t.regs.X24.toBitVec ⋆ R_a) := by
    have := sep_lift (fun _ h => hPa _ h) hm1
    rw [hr1]; simp_xreg_fast; dsimp only [Reg64s.getXReg]
    ecancel using this
  refine step_ldp6_reg (k := k + 6)
    (slice_getElem? hk (i := 6) rfl) (slice_getElem? hk (i := 7) rfl) (slice_getElem? hk (i := 8) rfl)
    (by decide) (by decide) (by decide) (by decide)
    (x := a) (by simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hm1_a) ?_
  have hm1_out : s1.dmem =⋆ Limbs6At t.regs.X0.toBitVec old ⋆
      (Save64At (t.regs.SP.toBitVec - 64#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
        t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
        t.regs.X23.toBitVec t.regs.X24.toBitVec ⋆ R_out) := by
    have := sep_lift (fun _ h => hPout _ h) hm1
    ecancel using this
  refine step_bl_callSpec (k := k + 9) (slice_getElem? hk (i := 9) rfl) hlbl_callee
    (hcallee a old (prog.toExecutable.addrOf (k + 10))
      (Save64At (t.regs.SP.toBitVec - 64#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
        t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
        t.regs.X23.toBitVec t.regs.X24.toBitVec ⋆ R_out))
    (by refine ⟨ha, by dsimp only [RegLimbs]; simp_xreg_fast, by simp_xreg_fast, ?_⟩
        try dsimp only; rw [hr1]; simp_xreg_fast; exact hm1_out) ?_
  rintro s2 ⟨res, hcan, h2fp, _, ⟨⟨_, hsp2, _, h25, h26, h27, h28, _, _, hv2⟩, _⟩, hm2⟩
  try dsimp only at hsp2 h25 h26 h27 h28 hv2 hm2
  rw [hr1] at hsp2 h25 h26 h27 h28 hm2
  simp_xreg_fast at hsp2 h25 h26 h27 h28 hm2
  have hsp2_bv : s2.regs.SP.toBitVec = t.regs.SP.toBitVec - 64#64 := by
    rw [hsp2]
  refine step_call_slice (k := k + 10)
    (restore64Epilogue_spec L ra t.regs.X29.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec
      t.regs.X22.toBitVec t.regs.X23.toBitVec t.regs.X24.toBitVec
      (Limbs6At t.regs.X0.toBitVec res ⋆ R_out))
    (by refine ⟨by dsimp only [EntryAligned]; rw [hsp2_bv]; exact aligned16_sub hsp (by decide), ?_⟩
        rw [hsp2_bv, ← hlr]; ecancel using hm2) ?_
    (slice_of_slice hk (off := 10) (sub := restore64Epilogue) rfl (by decide))
  rintro s3 ⟨hsp3, h19, h20, h21, h22, h23, h24, h25', h26', h27', h28', h29', hv3, hm3⟩
  refine ⟨rfl, res, hcan, h2fp,
    ⟨⟨by rw [hsp3, hsp2_bv]; bv_omega,
      ⟨UInt64.eq_of_toBitVec_eq h19, UInt64.eq_of_toBitVec_eq h20,
       UInt64.eq_of_toBitVec_eq h21, UInt64.eq_of_toBitVec_eq h22,
       UInt64.eq_of_toBitVec_eq h23, UInt64.eq_of_toBitVec_eq h24,
       h25'.trans h25, h26'.trans h26, h27'.trans h27, h28'.trans h28,
       UInt64.eq_of_toBitVec_eq h29'⟩,
      by rw [hsp2_bv] at hm3; dsimp only [Reserve]; ecancel using hm3⟩,
     by dsimp only [SavedVRegs]; rw [hv3, hv2, hv1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

theorem ecp_nistz384_mul_by_2_spec_general {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_mul_by_2.length = Asm.ecp_nistz384_mul_by_2)
    {hmem_entry : "ecp_nistz384_mul_by_2" ∈ Kraken.Program.labels prog}
    {hmem_callee : "__ecp_nistz384_add_to" ∈ Kraken.Program.labels prog}
    (hlbl_callee : L.label? "__ecp_nistz384_add_to" = prog.toExecutable.labels.label? "__ecp_nistz384_add_to")
    (hcallee : ∀ (a b old : Limbs6) (ra' : Int64) (R' : DataMem → Prop),
      CallSpec prog ra'
        (fun s => a.Canonical ∧ b.Canonical ∧ RegLimbs s.regs = a ∧ AltLimbs s.regs = b ∧
          s.regs.X30.toBitVec = ra'.toBitVec ∧ s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R')
        (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧
          RegLimbs s'.regs = res ∧ InternalCC.SavedAddSub s s' ∧
          s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R')
        "__ecp_nistz384_add_to" (L := L))
    (a old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec prog ra
      (fun t => a.Canonical ∧
        AAPCS64.Call 64 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = 2 * a.toFp ∧
        FullRet 64 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      "ecp_nistz384_mul_by_2" (L := L) := by
  rw [callSpec_eq_of_getElem? (slice_getElem? hk (i := 0) rfl)]
  rintro t ⟨ha, ⟨hsp, hlr, hmem⟩, hPa, hPout⟩
  refine step_label (slice_getElem? hk (i := 0) rfl) ?_
  refine step_fragment_slice (k := k + 1) (k' := k + 6)
    (save64Prologue_spec L P) ⟨hsp, hmem⟩ ?_ rfl
    (slice_of_slice hk (off := 1) (sub := save64Prologue) rfl (by decide))
  rintro s1 ⟨hr1, hv1, hm1⟩
  have hm1_a : s1.dmem =⋆ Limbs6At (s1.regs.getXReg .X1).toBitVec a ⋆
      (Save64At (t.regs.SP.toBitVec - 64#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
        t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
        t.regs.X23.toBitVec t.regs.X24.toBitVec ⋆ R_a) := by
    have := sep_lift (fun _ h => hPa _ h) hm1
    rw [hr1]; simp_xreg_fast; dsimp only [Reg64s.getXReg]; ecancel using this
  refine step_ldp6_reg (k := k + 6)
    (slice_getElem? hk (i := 6) rfl) (slice_getElem? hk (i := 7) rfl) (slice_getElem? hk (i := 8) rfl)
    (by decide) (by decide) (by decide) (by decide)
    (x := a) (by simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hm1_a) ?_
  refine step_orr_rr (k := k + 9)  (slice_getElem? hk (i := 9)  rfl) ?_
  refine step_orr_rr (k := k + 10) (slice_getElem? hk (i := 10) rfl) ?_
  refine step_orr_rr (k := k + 11) (slice_getElem? hk (i := 11) rfl) ?_
  refine step_orr_rr (k := k + 12) (slice_getElem? hk (i := 12) rfl) ?_
  refine step_orr_rr (k := k + 13) (slice_getElem? hk (i := 13) rfl) ?_
  refine step_orr_rr (k := k + 14) (slice_getElem? hk (i := 14) rfl) ?_
  have hm1_out : s1.dmem =⋆ Limbs6At t.regs.X0.toBitVec old ⋆
      (Save64At (t.regs.SP.toBitVec - 64#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
        t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
        t.regs.X23.toBitVec t.regs.X24.toBitVec ⋆ R_out) := by
    have := sep_lift (fun _ h => hPout _ h) hm1; ecancel using this
  refine step_bl_callSpec (k := k + 15) (slice_getElem? hk (i := 15) rfl) hlbl_callee
    (hcallee a a old (prog.toExecutable.addrOf (k + 16))
      (Save64At (t.regs.SP.toBitVec - 64#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
        t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
        t.regs.X23.toBitVec t.regs.X24.toBitVec ⋆ R_out))
    (by refine ⟨ha, ha,
          by dsimp only [RegLimbs]; simp_xreg_fast,
          by dsimp only [AltLimbs]; simp_xreg_fast; simp only [BitVec.zero_or],
          by simp_xreg_fast, ?_⟩
        try dsimp only; rw [hr1]; simp_xreg_fast; exact hm1_out) ?_
  rintro s2 ⟨res, hcan, hfp, _, ⟨⟨_, hsp2, _, h25, h26, h27, h28, _, _, hv2⟩, _⟩, hm2⟩
  try dsimp only at hsp2 h25 h26 h27 h28 hv2 hm2
  rw [hr1] at hsp2 h25 h26 h27 h28 hm2
  simp_xreg_fast at hsp2 h25 h26 h27 h28 hm2
  have hsp2_bv : s2.regs.SP.toBitVec = t.regs.SP.toBitVec - 64#64 := by rw [hsp2]
  refine step_call_slice (k := k + 16)
    (restore64Epilogue_spec L ra t.regs.X29.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec
      t.regs.X22.toBitVec t.regs.X23.toBitVec t.regs.X24.toBitVec
      (Limbs6At t.regs.X0.toBitVec res ⋆ R_out))
    (by refine ⟨by dsimp only [EntryAligned]; rw [hsp2_bv]; exact aligned16_sub hsp (by decide), ?_⟩
        rw [hsp2_bv, ← hlr]; ecancel using hm2) ?_
    (slice_of_slice hk (off := 16) (sub := restore64Epilogue) rfl (by decide))
  rintro s3 ⟨hsp3, h19, h20, h21, h22, h23, h24, h25', h26', h27', h28', h29', hv3, hm3⟩
  refine ⟨rfl, res, hcan, by rw [hfp, two_mul],
    ⟨⟨by rw [hsp3, hsp2_bv]; bv_omega,
      ⟨UInt64.eq_of_toBitVec_eq h19, UInt64.eq_of_toBitVec_eq h20,
       UInt64.eq_of_toBitVec_eq h21, UInt64.eq_of_toBitVec_eq h22,
       UInt64.eq_of_toBitVec_eq h23, UInt64.eq_of_toBitVec_eq h24,
       h25'.trans h25, h26'.trans h26, h27'.trans h27, h28'.trans h28,
       UInt64.eq_of_toBitVec_eq h29'⟩,
      by rw [hsp2_bv] at hm3; dsimp only [Reserve]; ecancel using hm3⟩,
     by dsimp only [SavedVRegs]; rw [hv3, hv2, hv1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

theorem ecp_nistz384_mul_by_3_spec_general {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_mul_by_3.length = Asm.ecp_nistz384_mul_by_3)
    {hmem_entry : "ecp_nistz384_mul_by_3" ∈ Kraken.Program.labels prog}
    {hmem_callee : "__ecp_nistz384_add_to" ∈ Kraken.Program.labels prog}
    (hlbl_callee : L.label? "__ecp_nistz384_add_to" = prog.toExecutable.labels.label? "__ecp_nistz384_add_to")
    (hcallee : ∀ (a b old : Limbs6) (ra' : Int64) (R' : DataMem → Prop),
      CallSpec prog ra'
        (fun s => a.Canonical ∧ b.Canonical ∧ RegLimbs s.regs = a ∧ AltLimbs s.regs = b ∧
          s.regs.X30.toBitVec = ra'.toBitVec ∧ s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R')
        (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧
          RegLimbs s'.regs = res ∧ InternalCC.SavedAddSub s s' ∧
          s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R')
        "__ecp_nistz384_add_to" (L := L))
    (a old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec prog ra
      (fun t => a.Canonical ∧
        AAPCS64.Call 64 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = 3 * a.toFp ∧
        FullRet 64 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      "ecp_nistz384_mul_by_3" (L := L) := by
  rw [callSpec_eq_of_getElem? (slice_getElem? hk (i := 0) rfl)]
  rintro t ⟨ha, ⟨hsp, hlr, hmem⟩, hPa, hPout⟩
  refine step_label (slice_getElem? hk (i := 0) rfl) ?_
  refine step_fragment_slice (k := k + 1) (k' := k + 6)
    (save64Prologue_spec L P) ⟨hsp, hmem⟩ ?_ rfl
    (slice_of_slice hk (off := 1) (sub := save64Prologue) rfl (by decide))
  rintro s1 ⟨hr1, hv1, hm1⟩
  have hm1_a : s1.dmem =⋆ Limbs6At (s1.regs.getXReg .X1).toBitVec a ⋆
      (Save64At (t.regs.SP.toBitVec - 64#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
        t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
        t.regs.X23.toBitVec t.regs.X24.toBitVec ⋆ R_a) := by
    have := sep_lift (fun _ h => hPa _ h) hm1
    rw [hr1]; simp_xreg_fast; dsimp only [Reg64s.getXReg]; ecancel using this
  refine step_ldp6_reg (k := k + 6)
    (slice_getElem? hk (i := 6) rfl) (slice_getElem? hk (i := 7) rfl) (slice_getElem? hk (i := 8) rfl)
    (by decide) (by decide) (by decide) (by decide)
    (x := a) (by simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hm1_a) ?_
  refine step_orr_rr (k := k + 9)  (slice_getElem? hk (i := 9)  rfl) ?_
  refine step_orr_rr (k := k + 10) (slice_getElem? hk (i := 10) rfl) ?_
  refine step_orr_rr (k := k + 11) (slice_getElem? hk (i := 11) rfl) ?_
  refine step_orr_rr (k := k + 12) (slice_getElem? hk (i := 12) rfl) ?_
  refine step_orr_rr (k := k + 13) (slice_getElem? hk (i := 13) rfl) ?_
  refine step_orr_rr (k := k + 14) (slice_getElem? hk (i := 14) rfl) ?_
  refine step_orr_rr (k := k + 15) (slice_getElem? hk (i := 15) rfl) ?_
  refine step_orr_rr (k := k + 16) (slice_getElem? hk (i := 16) rfl) ?_
  refine step_orr_rr (k := k + 17) (slice_getElem? hk (i := 17) rfl) ?_
  refine step_orr_rr (k := k + 18) (slice_getElem? hk (i := 18) rfl) ?_
  refine step_orr_rr (k := k + 19) (slice_getElem? hk (i := 19) rfl) ?_
  refine step_orr_rr (k := k + 20) (slice_getElem? hk (i := 20) rfl) ?_
  let Fsave := Save64At (t.regs.SP.toBitVec - 64#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
      t.regs.X23.toBitVec t.regs.X24.toBitVec ⋆ R_out
  have hm1_out : s1.dmem =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ Fsave := by
    have := sep_lift (fun _ h => hPout _ h) hm1; dsimp only [Fsave]; ecancel using this
  -- First call: `res2 = a + a`
  refine step_bl_callSpec (k := k + 21) (slice_getElem? hk (i := 21) rfl) hlbl_callee
    (hcallee a a old (prog.toExecutable.addrOf (k + 22)) Fsave)
    (by refine ⟨ha, ha,
          by dsimp only [RegLimbs]; simp_xreg_fast,
          by dsimp only [AltLimbs]; simp_xreg_fast; simp only [BitVec.zero_or],
          by simp_xreg_fast, ?_⟩
        try dsimp only; rw [hr1]; simp_xreg_fast; exact hm1_out) ?_
  rintro s2 ⟨res2, hcan2, hfp2, hreg2, ⟨⟨hx0_2, hsp2, _, h25_2, h26_2, h27_2, h28_2, _, _, hv2⟩,
      _, h4_2, h5_2, h6_2, h7_2, h8_2, h9_2⟩, hm2⟩
  try dsimp only at hx0_2 hsp2 h25_2 h26_2 h27_2 h28_2 hv2 h4_2 h5_2 h6_2 h7_2 h8_2 h9_2 hm2
  rw [hr1] at hx0_2 hsp2 h25_2 h26_2 h27_2 h28_2 hm2
  simp_xreg_fast at hx0_2 hsp2 h25_2 h26_2 h27_2 h28_2 h4_2 h5_2 h6_2 h7_2 h8_2 h9_2 hm2
  have ha4 : s2.regs.X4.toBitVec = a.l0 := by rw [h4_2]; simp
  have ha5 : s2.regs.X5.toBitVec = a.l1 := by rw [h5_2]; simp
  have ha6 : s2.regs.X6.toBitVec = a.l2 := by rw [h6_2]; simp
  have ha7 : s2.regs.X7.toBitVec = a.l3 := by rw [h7_2]; simp
  have ha8 : s2.regs.X8.toBitVec = a.l4 := by rw [h8_2]; simp
  have ha9 : s2.regs.X9.toBitVec = a.l5 := by rw [h9_2]; simp
  -- Copy `x4..x9` into `x10..x15` and call `__ecp_nistz384_add_to` again
  refine step_orr_rr (k := k + 22) (slice_getElem? hk (i := 22) rfl) ?_
  refine step_orr_rr (k := k + 23) (slice_getElem? hk (i := 23) rfl) ?_
  refine step_orr_rr (k := k + 24) (slice_getElem? hk (i := 24) rfl) ?_
  refine step_orr_rr (k := k + 25) (slice_getElem? hk (i := 25) rfl) ?_
  refine step_orr_rr (k := k + 26) (slice_getElem? hk (i := 26) rfl) ?_
  refine step_orr_rr (k := k + 27) (slice_getElem? hk (i := 27) rfl) ?_
  refine step_bl_callSpec (k := k + 28) (slice_getElem? hk (i := 28) rfl) hlbl_callee
    (hcallee res2 a res2 (prog.toExecutable.addrOf (k + 29)) Fsave)
    (by refine ⟨hcan2, ha,
          by dsimp only [RegLimbs]; simp_xreg_fast; exact hreg2,
          by dsimp only [AltLimbs]; simp_xreg_fast; dsimp only [Reg64s.getXReg]
             simp only [BitVec.zero_or, ha4, ha5, ha6, ha7, ha8, ha9],
          by simp_xreg_fast, ?_⟩
        try dsimp only; simp_xreg_fast; rw [hx0_2]; exact hm2) ?_
  rintro s3 ⟨res3, hcan3, hfp3, _, ⟨⟨_, hsp3, _, h25_3, h26_3, h27_3, h28_3, _, _, hv3⟩, _⟩, hm3⟩
  try dsimp only at hsp3 h25_3 h26_3 h27_3 h28_3 hv3 hm3
  simp_xreg_fast at hsp3 h25_3 h26_3 h27_3 h28_3 hm3
  have hsp3_bv : s3.regs.SP.toBitVec = t.regs.SP.toBitVec - 64#64 := by rw [hsp3, hsp2]
  refine step_call_slice (k := k + 29)
    (restore64Epilogue_spec L ra t.regs.X29.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec
      t.regs.X22.toBitVec t.regs.X23.toBitVec t.regs.X24.toBitVec
      (Limbs6At t.regs.X0.toBitVec res3 ⋆ R_out))
    (by refine ⟨by dsimp only [EntryAligned]; rw [hsp3_bv]; exact aligned16_sub hsp (by decide), ?_⟩
        rw [hsp3_bv, ← hlr]; dsimp only [Fsave] at hm3; rw [hx0_2] at hm3; ecancel using hm3) ?_
    (slice_of_slice hk (off := 29) (sub := restore64Epilogue) rfl (by decide))
  rintro s4 ⟨hsp4, h19, h20, h21, h22, h23, h24, h25', h26', h27', h28', h29', hv4, hm4⟩
  refine ⟨rfl, res3, hcan3, by rw [hfp3, hfp2]; ring,
    ⟨⟨by rw [hsp4, hsp3_bv]; bv_omega,
      ⟨UInt64.eq_of_toBitVec_eq h19, UInt64.eq_of_toBitVec_eq h20,
       UInt64.eq_of_toBitVec_eq h21, UInt64.eq_of_toBitVec_eq h22,
       UInt64.eq_of_toBitVec_eq h23, UInt64.eq_of_toBitVec_eq h24,
       (h25'.trans h25_3).trans h25_2, (h26'.trans h26_3).trans h26_2,
       (h27'.trans h27_3).trans h27_2, (h28'.trans h28_3).trans h28_2,
       UInt64.eq_of_toBitVec_eq h29'⟩,
      by rw [hsp3_bv] at hm4; dsimp only [Reserve]; ecancel using hm4⟩,
     by dsimp only [SavedVRegs]; rw [hv4, hv3, hv2, hv1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

theorem ecp_nistz384_sub_spec_general {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k : Nat} (hk : (prog.drop k).take Asm.ecp_nistz384_sub.length = Asm.ecp_nistz384_sub)
    {hmem_entry : "ecp_nistz384_sub" ∈ Kraken.Program.labels prog}
    {hmem_callee : "__ecp_nistz384_sub_from" ∈ Kraken.Program.labels prog}
    (hlbl_callee : L.label? "__ecp_nistz384_sub_from" = prog.toExecutable.labels.label? "__ecp_nistz384_sub_from")
    (hcallee : ∀ (a b old : Limbs6) (ra' : Int64) (P' R_b' R_out' : DataMem → Prop),
      CallSpec prog ra'
        (fun s => a.Canonical ∧ b.Canonical ∧ RegLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra'.toBitVec ∧
          P' s.dmem ∧ (∀ m, P' m → m =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b') ∧
          (∀ m, P' m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out'))
        (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
          RegLimbs s'.regs = res ∧ InternalCC.SavedAddSub s s' ∧
          s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out')
        "__ecp_nistz384_sub_from" (L := L))
    (a b old : Limbs6) (ra : Int64) (P R_a R_b R_out : DataMem → Prop) :
    CallSpec prog ra
      (fun t => a.Canonical ∧ b.Canonical ∧
        AAPCS64.Call 64 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X2.toBitVec b ⋆ R_b) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
        FullRet 64 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      "ecp_nistz384_sub" (L := L) := by
  rw [callSpec_eq_of_getElem? (slice_getElem? hk (i := 0) rfl)]
  rintro t ⟨ha, hb, ⟨hsp, hlr, hmem⟩, hPa, hPb, hPout⟩
  refine step_label (slice_getElem? hk (i := 0) rfl) ?_
  refine step_fragment_slice (k := k + 1) (k' := k + 6)
    (save64Prologue_spec L P) ⟨hsp, hmem⟩ ?_ rfl
    (slice_of_slice hk (off := 1) (sub := save64Prologue) rfl (by decide))
  rintro s1 ⟨hr1, hv1, hm1⟩
  let Ssave := Save64At (t.regs.SP.toBitVec - 64#64) t.regs.X29.toBitVec t.regs.X30.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
      t.regs.X23.toBitVec t.regs.X24.toBitVec
  have hm1_a : s1.dmem =⋆ Limbs6At (s1.regs.getXReg .X1).toBitVec a ⋆ (Ssave ⋆ R_a) := by
    have := sep_lift (fun _ h => hPa _ h) hm1
    rw [hr1]; simp_xreg_fast; dsimp only [Reg64s.getXReg, Ssave]; ecancel using this
  refine step_ldp6_reg (k := k + 6)
    (slice_getElem? hk (i := 6) rfl) (slice_getElem? hk (i := 7) rfl) (slice_getElem? hk (i := 8) rfl)
    (by decide) (by decide) (by decide) (by decide)
    (x := a) (by simpa only [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] using hm1_a) ?_
  refine step_bl_callSpec (k := k + 9) (slice_getElem? hk (i := 9) rfl) hlbl_callee
    (hcallee a b old (prog.toExecutable.addrOf (k + 10)) (Ssave ⋆ P) (Ssave ⋆ R_b) (Ssave ⋆ R_out))
    (by refine ⟨ha, hb, by dsimp only [RegLimbs]; simp_xreg_fast, by simp_xreg_fast, hm1, ?_, ?_⟩
        · intro m hm
          have := sep_lift (fun _ h => hPb _ h) hm
          rw [hr1]; simp_xreg_fast; ecancel using this
        · intro m hm
          have := sep_lift (fun _ h => hPout _ h) hm
          rw [hr1]; simp_xreg_fast; ecancel using this) ?_
  rintro s2 ⟨res, hcan, hfp, _, ⟨⟨_, hsp2, _, h25, h26, h27, h28, _, _, hv2⟩, _⟩, hm2⟩
  try dsimp only at hsp2 h25 h26 h27 h28 hv2 hm2
  rw [hr1] at hsp2 h25 h26 h27 h28 hm2
  simp_xreg_fast at hsp2 h25 h26 h27 h28 hm2
  have hsp2_bv : s2.regs.SP.toBitVec = t.regs.SP.toBitVec - 64#64 := by rw [hsp2]
  refine step_call_slice (k := k + 10)
    (restore64Epilogue_spec L ra t.regs.X29.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec
      t.regs.X22.toBitVec t.regs.X23.toBitVec t.regs.X24.toBitVec
      (Limbs6At t.regs.X0.toBitVec res ⋆ R_out))
    (by refine ⟨by dsimp only [EntryAligned]; rw [hsp2_bv]; exact aligned16_sub hsp (by decide), ?_⟩
        rw [hsp2_bv, ← hlr]; dsimp only [Ssave] at hm2; ecancel using hm2) ?_
    (slice_of_slice hk (off := 10) (sub := restore64Epilogue) rfl (by decide))
  rintro s3 ⟨hsp3, h19, h20, h21, h22, h23, h24, h25', h26', h27', h28', h29', hv3, hm3⟩
  refine ⟨rfl, res, hcan, hfp,
    ⟨⟨by rw [hsp3, hsp2_bv]; bv_omega,
      ⟨UInt64.eq_of_toBitVec_eq h19, UInt64.eq_of_toBitVec_eq h20,
       UInt64.eq_of_toBitVec_eq h21, UInt64.eq_of_toBitVec_eq h22,
       UInt64.eq_of_toBitVec_eq h23, UInt64.eq_of_toBitVec_eq h24,
       h25'.trans h25, h26'.trans h26, h27'.trans h27, h28'.trans h28,
       UInt64.eq_of_toBitVec_eq h29'⟩,
      by rw [hsp2_bv] at hm3; dsimp only [Reserve]; ecancel using hm3⟩,
     by dsimp only [SavedVRegs]; rw [hv3, hv2, hv1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

end P384.FieldAddSub
