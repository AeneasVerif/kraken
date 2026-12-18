import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import P384.Asm
import P384.FieldSpec
import P384.Mem

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack

namespace P384.FieldAddSub

private def mulBy2BodyAdd : Program := p384_slice 3147 8
private def addToBodyAdd : Program := p384_slice 3043 8
private def subPolyFrag : Program := p384_slice 3155 13
private def cmovPolyFrag : Program := p384_slice 3168 6
private def store6Frag : Program := p384_slice 3174 6
private def retFrag : Program := p384_slice 3180 1

private def subFromBodySub : Program := p384_slice 3079 6
private def subBodySub : Program := p384_slice 3107 18
private def reduceLoneFrag : Program := p384_slice 3085 13

private def negPrologueFrag : Program := p384_slice 50 3
private def negMaskFrag : Program := p384_slice 53 8
private def negSubAndFrag : Program := p384_slice 61 18
private def negStoreFrag : Program := p384_slice 79 6
private def negEpilogueFrag : Program := p384_slice 85 5

private theorem mul_by_2_body_split :
    Asm.mul_by_2q.tail = mulBy2BodyAdd ++ ((subPolyFrag ++ cmovPolyFrag) ++ (store6Frag ++ retFrag)) := rfl
private theorem add_to_body_split :
    Asm.add_toq.tail = addToBodyAdd ++ ((subPolyFrag ++ cmovPolyFrag) ++ (store6Frag ++ retFrag)) := rfl
private theorem sub_from_body_split :
    Asm.sub_fromq.tail = subFromBodySub ++ (reduceLoneFrag ++ (store6Frag ++ retFrag)) := rfl
private theorem sub_body_split :
    Asm.subq.tail = subBodySub ++ (reduceLoneFrag ++ (store6Frag ++ retFrag)) := rfl
private theorem neg_split :
    Asm.ecp_nistz384_neg = .label "ecp_nistz384_neg" ::
      (negPrologueFrag ++ ((negMaskFrag ++ negSubAndFrag) ++ (negStoreFrag ++ negEpilogueFrag))) := rfl

private def SavedSum (r : Reg64s) : Limbs6 :=
  ⟨r.rax.toBitVec, r.rcx.toBitVec, r.rdx.toBitVec,
   r.rbx.toBitVec, r.rsi.toBitVec, r.r13.toBitVec⟩

private def NegLimbs (r : Reg64s) : Limbs6 :=
  ⟨r.r8.toBitVec, r.r9.toBitVec, r.r10.toBitVec,
   r.r11.toBitVec, r.r12.toBitVec, r.r13.toBitVec⟩

private def nonzeroMask (a : Limbs6) : BitVec 64 :=
  if (a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) != 0#64
  then 0xffffffffffffffff#64 else 0#64

private theorem and_mask64 (v : BitVec 64) (b : Bool) :
    v &&& (if b then 0xffffffffffffffff#64 else 0#64) = if b then v else 0#64 := by
  cases b
  · simp
  · rw [ite_eq_left rfl, ite_eq_left rfl, show (0xffffffffffffffff#64) = BitVec.allOnes 64 from rfl]
    exact BitVec.and_allOnes

private theorem mask64_and (v : BitVec 64) (b : Bool) :
    (if b then 0xffffffffffffffff#64 else 0#64) &&& v = if b then v else 0#64 := by
  rw [BitVec.and_comm]
  exact and_mask64 v b

private theorem mono_pre {p : Program} [WellFormedLayout p] {L : Labels}
    {Pre Pre' : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    (h : ∀ s, Pre' s → Pre s) (hs : FragmentSpec p Pre Post L) :
    FragmentSpec p Pre' Post L :=
  fun s hp => hs s (h s hp)

private theorem call_unpack {p : Program} [WellFormedLayout p] {L : Labels} {ra : Int64}
    {P : Prop} {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    (h : P → CallSpec p ra Pre Post (L := L)) :
    CallSpec p ra (fun s => P ∧ Pre s) Post (L := L) :=
  fun s ⟨hp, hpre⟩ => h hp s hpre

private theorem store6Frag_spec (L : Labels) [WellFormedLayout store6Frag]
    (old : Limbs6) (R : DataMem → Prop) :
    FragmentSpec store6Frag
      (fun s => s.dmem =⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
      (fun s s' =>
        s'.regs = s.regs ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.dmem =⋆ Limbs6At s.regs.rdi.toBitVec (RegLimbs s.regs) ⋆ R) L := by
  intro s hmem
  kprologue store6Frag with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [RegLimbs]
  ecancel

private theorem retFrag_spec (L : Labels) [WellFormedLayout retFrag] (ra : Int64) :
    CallSpec retFrag ra
      (fun s => ∃ R, s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ R)
      (fun s s' =>
        s'.regs = s.regs.set64 .rsp (s.regs.rsp.toBitVec + 8#64) ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) (L := L) := by
  rintro s ⟨R, hmem⟩
  kprologue retFrag with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl⟩
  simp (config := { zetaDelta := true })

private theorem store6Ret_spec (L : Labels) [WellFormedLayout (store6Frag ++ retFrag)]
    (old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec (store6Frag ++ retFrag) ra
      (fun s => s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
      (fun s s' =>
        s'.regs = s.regs.set64 .rsp (s.regs.rsp.toBitVec + 8#64) ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
          Limbs6At s.regs.rdi.toBitVec (RegLimbs s.regs) ⋆ R) (L := L) :=
  CallSpec.append
    (Post₁ := fun s s' => s'.regs = s.regs ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
      s'.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec (RegLimbs s.regs) ⋆ R)
    (fun s hmem =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, hr, hdf, hzmms, hm⟩ => ⟨hpc, hr, hdf, hzmms, by ecancel⟩)
        (store6Frag_spec L old (RetCell ra s.regs.rsp.toBitVec ⋆ R) s (by dsimp only; ecancel)))
    (retFrag_spec L ra)
    (hmid := fun s _ _ ⟨hr, _, _, hm⟩ =>
      ⟨Limbs6At s.regs.rdi.toBitVec (RegLimbs s.regs) ⋆ R, by rw [hr]; ecancel⟩)
    (hpost := fun _ _ _ _ ⟨hr, hdf, hzmms, hm⟩ ⟨hr', hdf', hzmms', hm'⟩ =>
      ⟨by rw [hr', hr], hdf'.trans hdf, hzmms'.trans hzmms, by rwa [hm']⟩)

private theorem subPolyFrag_spec (L : Labels) [WellFormedLayout subPolyFrag]
    (c1 : Bool) (lpoly : Int64) (hlpoly : L.label? ".Lpoly" = some lpoly) :
    FragmentSpec subPolyFrag
      (fun s => s.regs.r12.toBitVec = BitVec.ofNat 64 c1.toNat ∧
        ∃ R_poly, s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
      (fun s s' => ∃ b5 : Bool,
        SavedSum s'.regs = RegLimbs s.regs ∧
        s'.status.cf = (!c1 && b5) ∧
        s'.regs.rsp = s.regs.rsp ∧
        InternalCC.SavedAddRegs s s' ∧
        s'.dmem = s.dmem ∧
        ((RegLimbs s'.regs).toNat : ℤ) - (if b5 then (2 ^ 384 : ℤ) else 0) =
          ((RegLimbs s.regs).toNat : ℤ) - (p : ℤ)) L := by
  rintro s ⟨hr12, R_poly, hpoly⟩
  kprologue subPolyFrag with s
  have hr12' : r12.toBitVec = BitVec.ofNat 64 c1.toNat := hr12
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  rename_i d0 st0 b0 d1 st1 b1 d2 st2 b2 d3 st3 b3 d4 st4 b4 d5 st5 b5 d6 st6
  refine ⟨b5, rfl, ?_, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  · simpa only [st6, d6, hr12', bv64_ofNat_toNat_shr0] using sbb64_bit_zero_cf c1 b5
  · rw [← Limbs6.Lpoly_toNat]
    apply sub6_telescope (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) (b5 := b5)
    · simpa only [RegLimbs, d0, b0, bv64_ofNat_toNat_shr0] using sub64_cf_eq r14.toBitVec Limbs6.Lpoly.l0
    · simpa only [RegLimbs, d1, b1, st0, bv64_ofNat_toNat_shr0] using sbb64_cf_eq r15.toBitVec Limbs6.Lpoly.l1 b0
    · simpa only [RegLimbs, d2, b2, st1, bv64_ofNat_toNat_shr0] using sbb64_cf_eq r8.toBitVec Limbs6.Lpoly.l2 b1
    · simpa [RegLimbs, d3, b3, st2, Limbs6.Lpoly] using sbb64_cf_eq r9.toBitVec Limbs6.Lpoly.l3 b2
    · simpa [RegLimbs, d4, b4, st3, Limbs6.Lpoly] using sbb64_cf_eq r10.toBitVec Limbs6.Lpoly.l4 b3
    · simpa [RegLimbs, d5, b5, st4, Limbs6.Lpoly] using sbb64_cf_eq r11.toBitVec Limbs6.Lpoly.l5 b4

private theorem cmovPolyFrag_spec (L : Labels) [WellFormedLayout cmovPolyFrag] :
    FragmentSpec cmovPolyFrag
      (fun _ => True)
      (fun s s' =>
        RegLimbs s'.regs = (if s.status.cf then SavedSum s.regs else RegLimbs s.regs) ∧
        s'.regs.rsp = s.regs.rsp ∧
        InternalCC.SavedAddRegs s s' ∧
        s'.dmem = s.dmem) L := by
  intro s _
  kprologue cmovPolyFrag with s
  cases flags with | mk cf_f pf_f af_f zf_f sf_f of_f =>
  cases cf_f
  · sym => kstep; tactic =>
    refine .done _ ⟨rfl, ?_, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    simp (config := { zetaDelta := true }) [RegLimbs]
  · sym => kstep; tactic =>
    refine .done _ ⟨rfl, ?_, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    simp (config := { zetaDelta := true }) [RegLimbs, SavedSum]

private theorem reducePolyRet_spec (L : Labels)
    [WellFormedLayout ((subPolyFrag ++ cmovPolyFrag) ++ (store6Frag ++ retFrag))]
    (a b old : Limbs6) (lpoly ra : Int64) (R_write : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (ha : a.Canonical) (hb : b.Canonical) :
    CallSpec ((subPolyFrag ++ cmovPolyFrag) ++ (store6Frag ++ retFrag)) ra
      (fun s =>
        (∃ c1 : Bool,
          s.regs.r12.toBitVec = BitVec.ofNat 64 c1.toNat ∧
          ((RegLimbs s.regs).toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ)) ∧
        (∃ R_poly, s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write))
      (fun s s' => ∃ res : Limbs6,
        res.toFp = a.toFp + b.toFp ∧
        InternalCC.RetAdd res (Limbs6At s.regs.rdi.toBitVec res ⋆ R_write) ra s s') (L := L) := by
  have hred : ∀ [WellFormedLayout (subPolyFrag ++ cmovPolyFrag)],
      FragmentSpec (subPolyFrag ++ cmovPolyFrag)
        (fun s =>
          (∃ c1 : Bool,
            s.regs.r12.toBitVec = BitVec.ofNat 64 c1.toNat ∧
            ((RegLimbs s.regs).toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ)) ∧
          ∃ R_poly, s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
        (fun s s' => ∃ res : Limbs6,
          res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧
          RegLimbs s'.regs = res ∧
          s'.regs.rsp = s.regs.rsp ∧ InternalCC.SavedAddRegs s s' ∧ s'.dmem = s.dmem) L := by
    rintro _ s ⟨⟨c1, hr12, hsum⟩, hpoly⟩
    refine FragmentSpec.append
      (Pre₁ := fun s => s.regs.r12.toBitVec = BitVec.ofNat 64 c1.toNat ∧
        ((RegLimbs s.regs).toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ) ∧
        ∃ R_poly, s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
      (Post := fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧
        RegLimbs s'.regs = res ∧
        s'.regs.rsp = s.regs.rsp ∧ InternalCC.SavedAddRegs s s' ∧ s'.dmem = s.dmem)
      (mono_pre (fun _ ⟨hr12, _, hpoly⟩ => ⟨hr12, hpoly⟩) (subPolyFrag_spec L c1 lpoly hlpoly))
      (cmovPolyFrag_spec L)
      (hmid := fun _ _ _ _ => trivial)
      (hpost := ?_) s ⟨hr12, hsum, hpoly⟩
    rintro s s₁ s₂ ⟨_, hsum, _⟩ ⟨b5, hsaved, hcf, hrsp, ⟨hrdi, hrbp, hdf, hzmms⟩, hdmem, hsub⟩
      ⟨hreg', hrsp', ⟨hrdi', hrbp', hdf', hzmms'⟩, hdmem'⟩
    have hsum_lt : ((RegLimbs s.regs).toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ) := by
      rw [hsum]
      dsimp only [Limbs6.Canonical] at ha hb
      omega
    have hspec := add_cond_sub_int ha hb (RegLimbs s.regs).toNat_lt (RegLimbs s₁.regs).toNat_lt
      c1 (!c1 && b5) hsum (sub7_of_sub6 hsub hsum_lt)
    let res := if !c1 && b5 then RegLimbs s.regs else RegLimbs s₁.regs
    have hres_nat : res.toNat = if !c1 && b5 then (RegLimbs s.regs).toNat else (RegLimbs s₁.regs).toNat := by
      dsimp only [res]; split_ifs <;> rfl
    have hcan : res.Canonical := by rw [Limbs6.Canonical, hres_nat]; exact hspec.1
    have hfp : res.toFp = a.toFp + b.toFp := by simp only [Limbs6.toFp, hres_nat]; exact hspec.2
    exact ⟨res, hcan, hfp, by rw [hreg', hcf, hsaved],
      hrsp'.trans hrsp, ⟨hrdi'.trans hrdi, hrbp'.trans hrbp, hdf'.trans hdf, hzmms'.trans hzmms⟩,
      hdmem'.trans hdmem⟩
  exact CallSpec.append
    (mono_pre (fun _ ⟨hc, hpoly, _⟩ => ⟨hc, hpoly⟩) hred)
    (store6Ret_spec L old ra R_write)
    (hmid := fun _ _ ⟨_, _, hw⟩ ⟨_, _, _, _, hrsp, ⟨hrdi, _, _, _⟩, hdmem⟩ => by rwa [hdmem, hrsp, hrdi])
    (hpost := fun _ _ _ _ ⟨res, hcan, hfp, hreg, hrsp, ⟨hrdi, hrbp, hdf, hzmms⟩, _⟩ ⟨hr, hdf', hzmms', hm⟩ =>
      ⟨res, hfp, hcan, by rw [hr]; exact hreg,
        by rw [hr, Reg64s.set64, UInt64.toBitVec_ofBitVec, hrsp],
        ⟨by rw [hr]; exact hrdi, by rw [hr]; exact hrbp, hdf'.trans hdf, hzmms'.trans hzmms⟩,
        by rw [hreg, hrsp, hrdi] at hm; ecancel⟩)

private theorem mulBy2BodyAdd_spec (L : Labels) [WellFormedLayout mulBy2BodyAdd] :
    FragmentSpec mulBy2BodyAdd
      (fun _ => True)
      (fun t s => ∃ c5 : Bool,
        s.regs.r12.toBitVec = BitVec.ofNat 64 c5.toNat ∧
        s.regs.rsp = t.regs.rsp ∧ InternalCC.SavedAddRegs t s ∧ s.dmem = t.dmem ∧
        ((RegLimbs s.regs).toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) =
          ((RegLimbs t.regs).toNat : ℤ) + ((RegLimbs t.regs).toNat : ℤ)) L := by
  intro t _
  kprologue mulBy2BodyAdd with t
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  rename_i _vx _stx v0 st0 c0 v1 st1 c1 v2 st2 c2 v3 st3 c3 v4 st4 c4 v5 st5 c5 v6 st6
  refine ⟨c5, by dsimp only [v6, _vx]; simp, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  apply add6_telescope (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (c5 := c5)
  · simpa only [RegLimbs, v0, c0, bv64_ofNat_toNat_shr0] using add64_cf_eq r14.toBitVec r14.toBitVec
  · simpa only [RegLimbs, v1, c1, st0, bv64_ofNat_toNat_shr0] using adc64_cf_eq r15.toBitVec r15.toBitVec c0
  · simpa only [RegLimbs, v2, c2, st1, bv64_ofNat_toNat_shr0] using adc64_cf_eq r8.toBitVec r8.toBitVec c1
  · simpa only [RegLimbs, v3, c3, st2, bv64_ofNat_toNat_shr0] using adc64_cf_eq r9.toBitVec r9.toBitVec c2
  · simpa only [RegLimbs, v4, c4, st3, bv64_ofNat_toNat_shr0] using adc64_cf_eq r10.toBitVec r10.toBitVec c3
  · simpa only [RegLimbs, v5, c5, st4, bv64_ofNat_toNat_shr0] using adc64_cf_eq r11.toBitVec r11.toBitVec c4

private theorem mul_by_2_body_spec (L : Labels) [WellFormedLayout Asm.mul_by_2q.tail]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.mul_by_2q.tail ra
      (fun t => InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t s => ∃ res : Limbs6,
        res.toFp = 2 * a.toFp ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t s) (L := L) := by
  refine CallSpec.cast mul_by_2_body_split.symm ?_
  intro _
  refine call_unpack fun ha => CallSpec.append
    (mono_pre (fun _ _ => trivial) (mulBy2BodyAdd_spec L))
    (reducePolyRet_spec L a a old lpoly ra (LpolyAt lpoly.toBitVec ⋆ R) hlpoly ha ha)
    (hmid := fun s _ ⟨hreg, hm⟩ ⟨c5, hr12, hrsp, ⟨hrdi, _, _, _⟩, hdmem, hsum⟩ =>
      ⟨⟨c5, hr12, by rw [← hreg]; exact hsum⟩,
       ⟨RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R, by rw [hdmem]; ecancel⟩,
       by rw [hdmem, hrsp, hrdi]; ecancel⟩)
    (hpost := fun _ _ _ _ ⟨_, _, hrsp, ⟨hrdi, hrbp, hdf, hzmms⟩, _, _⟩
        ⟨res, hfp, hcan, hreg', hrsp', ⟨hrdi', hrbp', hdf', hzmms'⟩, hm⟩ =>
      ⟨res, by rw [hfp, two_mul], hcan, hreg',
        by rw [hrsp', hrsp], ⟨hrdi'.trans hrdi, hrbp'.trans hrbp, hdf'.trans hdf, hzmms'.trans hzmms⟩,
        by rw [hrsp, hrdi] at hm; ecancel⟩)

private theorem mul_by_2_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.mul_by_2q.tail)
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec p ra
      (fun t => InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = 2 * a.toFp ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L :=
  CallSpec.cast heq.symm (CallSpec.of_label_cons (mul_by_2_body_spec L a old lpoly ra R hlpoly))

theorem mul_by_2q_spec (L : Labels) [WellFormedLayout Asm.mul_by_2q]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.mul_by_2q ra
      (fun t => InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = 2 * a.toFp ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_by_2q" (L := L) :=
  mul_by_2_callSpec L "__ecp_nistz384_mul_by_2q" Asm.mul_by_2q Asm.mul_by_2q_eq a old lpoly ra R hlpoly

theorem mul_by_2x_spec (L : Labels) [WellFormedLayout Asm.mul_by_2x]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.mul_by_2x ra
      (fun t => InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = 2 * a.toFp ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_by_2x" (L := L) :=
  mul_by_2_callSpec L "__ecp_nistz384_mul_by_2x" Asm.mul_by_2x Asm.mul_by_2x_eq a old lpoly ra R hlpoly

private theorem addToBodyAdd_spec (L : Labels) [WellFormedLayout addToBodyAdd] (b : Limbs6) :
    FragmentSpec addToBodyAdd
      (fun t => ∃ R_b, t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b)
      (fun t s => ∃ c5 : Bool,
        s.regs.r12.toBitVec = BitVec.ofNat 64 c5.toNat ∧
        s.regs.rsp = t.regs.rsp ∧ InternalCC.SavedAddRegs t s ∧ s.dmem = t.dmem ∧
        ((RegLimbs s.regs).toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) =
          ((RegLimbs t.regs).toNat : ℤ) + (b.toNat : ℤ)) L := by
  rintro t ⟨R_b, hmem_b⟩
  kprologue addToBodyAdd with t
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  rename_i _vx _stx v0 st0 c0 v1 st1 c1 v2 st2 c2 v3 st3 c3 v4 st4 c4 v5 st5 c5 v6 st6
  refine ⟨c5, by dsimp only [v6, _vx]; simp, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  rw [add_comm ((RegLimbs _).toNat : ℤ) (b.toNat : ℤ)]
  apply add6_telescope (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (c5 := c5)
  · simpa only [RegLimbs, v0, c0, bv64_ofNat_toNat_shr0] using add64_cf_eq b.l0 r14.toBitVec
  · simpa only [RegLimbs, v1, c1, st0, bv64_ofNat_toNat_shr0] using adc64_cf_eq b.l1 r15.toBitVec c0
  · simpa only [RegLimbs, v2, c2, st1, bv64_ofNat_toNat_shr0] using adc64_cf_eq b.l2 r8.toBitVec c1
  · simpa only [RegLimbs, v3, c3, st2, bv64_ofNat_toNat_shr0] using adc64_cf_eq b.l3 r9.toBitVec c2
  · simpa only [RegLimbs, v4, c4, st3, bv64_ofNat_toNat_shr0] using adc64_cf_eq b.l4 r10.toBitVec c3
  · simpa only [RegLimbs, v5, c5, st4, bv64_ofNat_toNat_shr0] using adc64_cf_eq b.l5 r11.toBitVec c4

private theorem add_to_body_spec (L : Labels) [WellFormedLayout Asm.add_toq.tail]
    (a b old : Limbs6) (lpoly ra : Int64) (R_write : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.add_toq.tail ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
        (∃ R_poly, t.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (∃ R_b, t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b) ∧
        (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t s => ∃ res : Limbs6,
        res.toFp = a.toFp + b.toFp ∧
        InternalCC.RetAdd res (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) ra t s) (L := L) := by
  refine CallSpec.cast add_to_body_split.symm ?_
  intro _
  refine call_unpack fun ha => call_unpack fun hb => CallSpec.append
    (mono_pre (fun _ ⟨_, _, hmb, _⟩ => hmb) (addToBodyAdd_spec L b))
    (reducePolyRet_spec L a b old lpoly ra R_write hlpoly ha hb)
    (hmid := fun _ _ ⟨hreg, hp, _, hw⟩ ⟨c5, hr12, hrsp, ⟨hrdi, _, _, _⟩, hdmem, hsum⟩ =>
      ⟨⟨c5, hr12, by rw [← hreg]; exact hsum⟩, by rw [hdmem]; exact hp, by rw [hdmem, hrsp, hrdi]; exact hw⟩)
    (hpost := fun _ _ _ _ ⟨_, _, hrsp, ⟨hrdi, hrbp, hdf, hzmms⟩, _, _⟩
        ⟨res, hfp, hcan, hreg', hrsp', ⟨hrdi', hrbp', hdf', hzmms'⟩, hm⟩ =>
      ⟨res, hfp, hcan, hreg', by rw [hrsp', hrsp],
        ⟨hrdi'.trans hrdi, hrbp'.trans hrbp, hdf'.trans hdf, hzmms'.trans hzmms⟩,
        by rwa [hrsp, hrdi] at hm⟩)

private theorem add_to_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.add_toq.tail)
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec p ra
      (fun t => b.Canonical ∧
        InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp + b.toFp ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  refine CallSpec.cast heq.symm (CallSpec.of_label_cons fun t ⟨hb, ha, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hfp, hcan, hr, hrsp, hsaved, hm⟩ =>
      ⟨hpc, res, hfp, hcan, hr, hrsp, hsaved, by ecancel⟩)
    (add_to_body_spec L a b old lpoly ra (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R)
      hlpoly t ⟨ha, hb, hreg, ⟨_, by ecancel⟩, ⟨_, by ecancel⟩, by ecancel⟩)

private theorem add_to_inplace_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.add_toq.tail)
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec p ra
      (fun t => b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧
        InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp + b.toFp ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  refine CallSpec.cast heq.symm (CallSpec.of_label_cons fun t ⟨hb, hrdi, ha, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hfp, hcan, hr, hrsp, hsaved, hm⟩ =>
      ⟨hpc, res, hfp, hcan, hr, hrsp, hsaved, by ecancel⟩)
    (add_to_body_spec L a b b lpoly ra (LpolyAt lpoly.toBitVec ⋆ R)
      hlpoly t ⟨ha, hb, hreg, ⟨_, by ecancel⟩, ⟨_, by rw [← hrdi]; ecancel⟩, by ecancel⟩)

theorem add_toq_spec (L : Labels) [WellFormedLayout Asm.add_toq]
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.add_toq ra
      (fun t => b.Canonical ∧ InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6, res.toFp = a.toFp + b.toFp ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_add_toq" (L := L) :=
  add_to_callSpec L "__ecp_nistz384_add_toq" Asm.add_toq Asm.add_toq_eq a b old lpoly ra R hlpoly

theorem add_toq_inplace_spec (L : Labels) [WellFormedLayout Asm.add_toq]
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.add_toq ra
      (fun t => b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6, res.toFp = a.toFp + b.toFp ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_add_toq" (L := L) :=
  add_to_inplace_callSpec L "__ecp_nistz384_add_toq" Asm.add_toq Asm.add_toq_eq a b lpoly ra R hlpoly

theorem add_tox_spec (L : Labels) [WellFormedLayout Asm.add_tox]
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.add_tox ra
      (fun t => b.Canonical ∧ InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6, res.toFp = a.toFp + b.toFp ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_add_tox" (L := L) :=
  add_to_callSpec L "__ecp_nistz384_add_tox" Asm.add_tox Asm.add_tox_eq a b old lpoly ra R hlpoly

theorem add_tox_inplace_spec (L : Labels) [WellFormedLayout Asm.add_tox]
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.add_tox ra
      (fun t => b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6, res.toFp = a.toFp + b.toFp ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_add_tox" (L := L) :=
  add_to_inplace_callSpec L "__ecp_nistz384_add_tox" Asm.add_tox Asm.add_tox_eq a b lpoly ra R hlpoly

private theorem reduceLoneFrag_spec (L : Labels) [WellFormedLayout reduceLoneFrag]
    (a b : Limbs6) (llone : Int64)
    (hllone : L.label? ".LONE_mont" = some llone)
    (ha : a.Canonical) (hb : b.Canonical) :
    FragmentSpec reduceLoneFrag
      (fun s =>
        ((RegLimbs s.regs).toNat : ℤ) - (if s.status.cf then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ) ∧
        ∃ R_lone, s.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone)
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
        RegLimbs s'.regs = res ∧
        s'.regs.rsp = s.regs.rsp ∧ InternalCC.SavedSubRegs s s' ∧ s'.dmem = s.dmem) L := by
  rintro s ⟨hdiff, R_lone, hlone⟩
  kprologue reduceLoneFrag with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  rename_i m_cf m_v m_st a0 _st_a0 a1 _st_a1 a2 _st_a2 r0 st0 q0 r1 st1 q1 r2 st2 q2 r3 st3 q3 r4 st4 q4 r5 st5
  have hm : m_v = if flags.cf then 0xffffffffffffffff#64 else 0#64 := by
    simpa only [m_v, m_cf, bv64_ofNat_toNat_shr0] using sbb64_self_mask r12.toBitVec flags.cf
  let res : Limbs6 := ⟨r0, r1, r2, r3, r4, r5⟩
  let maskC : Limbs6 := if flags.cf then Limbs6.LONE_mont else Limbs6.zero
  have hmaskC_nat : (maskC.toNat : ℤ) = if flags.cf then (C : ℤ) else 0 := by
    cases hcf : flags.cf <;> simp [maskC, hcf, Limbs6.LONE_mont_toNat, Limbs6.zero_toNat]
  have hsub2 : (res.toNat : ℤ) - (if st5.cf then (2 ^ 384 : ℤ) else 0) =
      ((RegLimbs { rax, rbx, rcx, rdx, rsi, rdi, rsp, rbp, r8, r9, r10, r11, r12, r13, r14, r15 }).toNat : ℤ) -
        (if flags.cf then (C : ℤ) else 0) := by
    rw [← hmaskC_nat]
    apply sub6_telescope (b0 := q0) (b1 := q1) (b2 := q2) (b3 := q3) (b4 := q4) (b5 := st5.cf)
    · have ha0' : a0 = if flags.cf then Limbs6.LONE_mont.l0 else 0#64 := by
        simpa only [a0, hm, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using mask64_and Limbs6.LONE_mont.l0 flags.cf
      cases hcf : flags.cf <;> simpa only [RegLimbs, res, r0, q0, st0, ha0', maskC, Limbs6.zero, hcf,
        Bool.false_eq_true, ↓reduceIte, bv64_ofNat_toNat_shr0] using sub64_cf_eq r14.toBitVec maskC.l0
    · have ha1' : a1 = if flags.cf then Limbs6.LONE_mont.l1 else 0#64 := by
        simpa only [a1, hm, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using mask64_and Limbs6.LONE_mont.l1 flags.cf
      cases hcf : flags.cf <;> simpa only [RegLimbs, res, r1, q1, st1, ha1', maskC, Limbs6.zero, hcf,
        Bool.false_eq_true, ↓reduceIte, bv64_ofNat_toNat_shr0] using sbb64_cf_eq r15.toBitVec maskC.l1 q0
    · have ha2' : a2 = if flags.cf then Limbs6.LONE_mont.l2 else 0#64 := by
        simpa only [a2, hm, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using mask64_and Limbs6.LONE_mont.l2 flags.cf
      cases hcf : flags.cf <;> simpa only [RegLimbs, res, r2, q2, st2, ha2', maskC, Limbs6.zero, hcf,
        Bool.false_eq_true, ↓reduceIte, bv64_ofNat_toNat_shr0] using sbb64_cf_eq r8.toBitVec maskC.l2 q1
    · cases hcf : flags.cf <;> simpa only [RegLimbs, res, r3, q3, st3, maskC, Limbs6.LONE_mont, Limbs6.zero, hcf,
        Bool.false_eq_true, ↓reduceIte, bv64_ofNat_toNat_shr0] using sbb64_cf_eq r9.toBitVec maskC.l3 q2
    · cases hcf : flags.cf <;> simpa only [RegLimbs, res, r4, q4, st4, maskC, Limbs6.LONE_mont, Limbs6.zero, hcf,
        Bool.false_eq_true, ↓reduceIte, bv64_ofNat_toNat_shr0] using sbb64_cf_eq r10.toBitVec maskC.l4 q3
    · cases hcf : flags.cf <;> simpa only [RegLimbs, res, r5, st5, maskC, Limbs6.LONE_mont, Limbs6.zero, hcf,
        Bool.false_eq_true, ↓reduceIte, bv64_ofNat_toNat_shr0] using sbb64_cf_eq r11.toBitVec maskC.l5 q4
  have hspec := sub_masked_C_int ha hb
    (RegLimbs { rax, rbx, rcx, rdx, rsi, rdi, rsp, rbp, r8, r9, r10, r11, r12, r13, r14, r15 }).toNat_lt
    res.toNat_lt flags.cf st5.cf hdiff hsub2
  exact ⟨res, hspec.1, hspec.2, rfl,
    rfl, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

private theorem reduceLoneRet_spec (L : Labels)
    [WellFormedLayout (reduceLoneFrag ++ (store6Frag ++ retFrag))]
    (a b old : Limbs6) (llone ra : Int64) (R_write : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone)
    (ha : a.Canonical) (hb : b.Canonical) :
    CallSpec (reduceLoneFrag ++ (store6Frag ++ retFrag)) ra
      (fun s =>
        ((RegLimbs s.regs).toNat : ℤ) - (if s.status.cf then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ) ∧
        (∃ R_lone, s.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone) ∧
        (s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write))
      (fun s s' => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res (Limbs6At s.regs.rdi.toBitVec res ⋆ R_write) ra s s') (L := L) :=
  CallSpec.append
    (mono_pre (fun _ ⟨hdiff, hlone, _⟩ => ⟨hdiff, hlone⟩) (reduceLoneFrag_spec L a b llone hllone ha hb))
    (store6Ret_spec L old ra R_write)
    (hmid := fun _ _ ⟨_, _, hw⟩ ⟨_, _, _, _, hrsp, ⟨⟨hrdi, _, _, _⟩, _, _, _⟩, hdmem⟩ =>
      by rwa [hdmem, hrsp, hrdi])
    (hpost := fun _ _ _ _ ⟨res, hcan, hfp, hreg, hrsp, ⟨⟨hrdi, hrbp, hdf, hzmms⟩, hrbx, hrsi, hr13⟩, _⟩
        ⟨hr, hdf', hzmms', hm⟩ =>
      ⟨res, hfp, hcan, by rw [hr]; exact hreg,
        by rw [hr, Reg64s.set64, UInt64.toBitVec_ofBitVec, hrsp],
        ⟨⟨by rw [hr]; exact hrdi, by rw [hr]; exact hrbp, hdf'.trans hdf, hzmms'.trans hzmms⟩,
         by rw [hr]; exact hrbx, by rw [hr]; exact hrsi, by rw [hr]; exact hr13⟩,
        by rw [hreg, hrsp, hrdi] at hm; ecancel⟩)

private theorem subFromBodySub_spec (L : Labels) [WellFormedLayout subFromBodySub] (b : Limbs6) :
    FragmentSpec subFromBodySub
      (fun t => ∃ R_b, t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b)
      (fun t s =>
        s.regs.rsp = t.regs.rsp ∧ InternalCC.SavedSubRegs t s ∧ s.dmem = t.dmem ∧
        ((RegLimbs s.regs).toNat : ℤ) - (if s.status.cf then (2 ^ 384 : ℤ) else 0) =
          ((RegLimbs t.regs).toNat : ℤ) - (b.toNat : ℤ)) L := by
  rintro t ⟨R_b, hmem_b⟩
  kprologue subFromBodySub with t
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, rfl, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, ?_⟩
  rename_i d0 st0 b0 d1 st1 b1 d2 st2 b2 d3 st3 b3 d4 st4 b4 d5 st5
  apply sub6_telescope (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) (b5 := st5.cf)
  · simpa only [RegLimbs, d0, b0, st0, bv64_ofNat_toNat_shr0] using sub64_cf_eq r14.toBitVec b.l0
  · simpa only [RegLimbs, d1, b1, st1, bv64_ofNat_toNat_shr0] using sbb64_cf_eq r15.toBitVec b.l1 b0
  · simpa only [RegLimbs, d2, b2, st2, bv64_ofNat_toNat_shr0] using sbb64_cf_eq r8.toBitVec b.l2 b1
  · simpa only [RegLimbs, d3, b3, st3, bv64_ofNat_toNat_shr0] using sbb64_cf_eq r9.toBitVec b.l3 b2
  · simpa only [RegLimbs, d4, b4, st4, bv64_ofNat_toNat_shr0] using sbb64_cf_eq r10.toBitVec b.l4 b3
  · simpa only [RegLimbs, d5, st5, bv64_ofNat_toNat_shr0] using sbb64_cf_eq r11.toBitVec b.l5 b4

private theorem sub_from_body_spec (L : Labels) [WellFormedLayout Asm.sub_fromq.tail]
    (a b old : Limbs6) (llone ra : Int64) (R_write : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.sub_fromq.tail ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
        (∃ R_lone, t.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone) ∧
        (∃ R_b, t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b) ∧
        (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t s => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) ra t s) (L := L) := by
  refine CallSpec.cast sub_from_body_split.symm ?_
  intro _
  refine call_unpack fun ha => call_unpack fun hb => CallSpec.append
    (mono_pre (fun _ ⟨_, _, hmb, _⟩ => hmb) (subFromBodySub_spec L b))
    (reduceLoneRet_spec L a b old llone ra R_write hllone ha hb)
    (hmid := fun _ _ ⟨hreg, hl, _, hw⟩ ⟨hrsp, ⟨⟨hrdi, _, _, _⟩, _, _, _⟩, hdmem, hdiff⟩ =>
      ⟨by rw [← hreg]; exact hdiff, by rw [hdmem]; exact hl, by rw [hdmem, hrsp, hrdi]; exact hw⟩)
    (hpost := fun _ _ _ _ ⟨hrsp, ⟨⟨hrdi, hrbp, hdf, hzmms⟩, hrbx, hrsi, hr13⟩, _, _⟩
        ⟨res, hfp, hcan, hreg', hrsp', ⟨⟨hrdi', hrbp', hdf', hzmms'⟩, hrbx', hrsi', hr13'⟩, hm⟩ =>
      ⟨res, hfp, hcan, hreg', by rw [hrsp', hrsp],
        ⟨⟨hrdi'.trans hrdi, hrbp'.trans hrbp, hdf'.trans hdf, hzmms'.trans hzmms⟩,
         hrbx'.trans hrbx, hrsi'.trans hrsi, hr13'.trans hr13⟩,
        by rwa [hrsp, hrdi] at hm⟩)

private theorem sub_from_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.sub_fromq.tail)
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec p ra
      (fun t => b.Canonical ∧ InternalCC.Call a
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  refine CallSpec.cast heq.symm (CallSpec.of_label_cons fun t ⟨hb, ha, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hfp, hcan, hr, hrsp, hsaved, hm⟩ =>
      ⟨hpc, res, hfp, hcan, hr, hrsp, hsaved, by ecancel⟩)
    (sub_from_body_spec L a b old llone ra (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R)
      hllone t ⟨ha, hb, hreg, ⟨_, by ecancel⟩, ⟨_, by ecancel⟩, by ecancel⟩)

private theorem sub_from_inplace_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.sub_fromq.tail)
    (a b : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec p ra
      (fun t => b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call a
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  refine CallSpec.cast heq.symm (CallSpec.of_label_cons fun t ⟨hb, hrdi, ha, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hfp, hcan, hr, hrsp, hsaved, hm⟩ =>
      ⟨hpc, res, hfp, hcan, hr, hrsp, hsaved, by ecancel⟩)
    (sub_from_body_spec L a b b llone ra (LONE_montAt llone.toBitVec ⋆ R)
      hllone t ⟨ha, hb, hreg, ⟨_, by ecancel⟩, ⟨_, by rw [← hrdi]; ecancel⟩, by ecancel⟩)

theorem sub_fromq_spec (L : Labels) [WellFormedLayout Asm.sub_fromq]
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.sub_fromq ra
      (fun t => b.Canonical ∧ InternalCC.Call a
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_sub_fromq" (L := L) :=
  sub_from_callSpec L "__ecp_nistz384_sub_fromq" Asm.sub_fromq Asm.sub_fromq_eq a b old llone ra R hllone

theorem sub_fromq_inplace_spec (L : Labels) [WellFormedLayout Asm.sub_fromq]
    (a b : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.sub_fromq ra
      (fun t => b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call a
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_sub_fromq" (L := L) :=
  sub_from_inplace_callSpec L "__ecp_nistz384_sub_fromq" Asm.sub_fromq Asm.sub_fromq_eq a b llone ra R hllone

theorem sub_fromx_spec (L : Labels) [WellFormedLayout Asm.sub_fromx]
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.sub_fromx ra
      (fun t => b.Canonical ∧ InternalCC.Call a
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_sub_fromx" (L := L) :=
  sub_from_callSpec L "__ecp_nistz384_sub_fromx" Asm.sub_fromx Asm.sub_fromx_eq a b old llone ra R hllone

theorem sub_fromx_inplace_spec (L : Labels) [WellFormedLayout Asm.sub_fromx]
    (a b : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.sub_fromx ra
      (fun t => b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call a
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_sub_fromx" (L := L) :=
  sub_from_inplace_callSpec L "__ecp_nistz384_sub_fromx" Asm.sub_fromx Asm.sub_fromx_eq a b llone ra R hllone

private theorem subBodySub_spec (L : Labels) [WellFormedLayout subBodySub] (a : Limbs6) :
    FragmentSpec subBodySub
      (fun t => ∃ R_a, t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ R_a)
      (fun t s =>
        s.regs.rsp = t.regs.rsp ∧ InternalCC.SavedSubRegs t s ∧ s.dmem = t.dmem ∧
        ((RegLimbs s.regs).toNat : ℤ) - (if s.status.cf then (2 ^ 384 : ℤ) else 0) =
          (a.toNat : ℤ) - ((RegLimbs t.regs).toNat : ℤ)) L := by
  rintro t ⟨R_a, hmem_a⟩
  kprologue subBodySub with t
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, rfl, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, ?_⟩
  rename_i d0 st0 q0 d1 st1 q1 d2 st2 q2 d3 st3 q3 d4 st4 q4 d5 st5
  apply sub6_telescope (b0 := q0) (b1 := q1) (b2 := q2) (b3 := q3) (b4 := q4) (b5 := st5.cf)
  · simpa only [RegLimbs, d0, q0, st0, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using sub64_cf_eq a.l0 r14.toBitVec
  · simpa only [RegLimbs, d1, q1, st1, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l1 r15.toBitVec q0
  · simpa only [RegLimbs, d2, q2, st2, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l2 r8.toBitVec q1
  · simpa only [RegLimbs, d3, q3, st3, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l3 r9.toBitVec q2
  · simpa only [RegLimbs, d4, q4, st4, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l4 r10.toBitVec q3
  · simpa only [RegLimbs, d5, st5, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l5 r11.toBitVec q4

private theorem sub_body_spec (L : Labels) [WellFormedLayout Asm.subq.tail]
    (a b old : Limbs6) (llone ra : Int64) (R_write : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.subq.tail ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = b ∧
        (∃ R_lone, t.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone) ∧
        (∃ R_a, t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ R_a) ∧
        (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t s => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) ra t s) (L := L) := by
  refine CallSpec.cast sub_body_split.symm ?_
  intro _
  refine call_unpack fun ha => call_unpack fun hb => CallSpec.append
    (mono_pre (fun _ ⟨_, _, hma, _⟩ => hma) (subBodySub_spec L a))
    (reduceLoneRet_spec L a b old llone ra R_write hllone ha hb)
    (hmid := fun _ _ ⟨hreg, hl, _, hw⟩ ⟨hrsp, ⟨⟨hrdi, _, _, _⟩, _, _, _⟩, hdmem, hdiff⟩ =>
      ⟨by rw [← hreg]; exact hdiff, by rw [hdmem]; exact hl, by rw [hdmem, hrsp, hrdi]; exact hw⟩)
    (hpost := fun _ _ _ _ ⟨hrsp, ⟨⟨hrdi, hrbp, hdf, hzmms⟩, hrbx, hrsi, hr13⟩, _, _⟩
        ⟨res, hfp, hcan, hreg', hrsp', ⟨⟨hrdi', hrbp', hdf', hzmms'⟩, hrbx', hrsi', hr13'⟩, hm⟩ =>
      ⟨res, hfp, hcan, hreg', by rw [hrsp', hrsp],
        ⟨⟨hrdi'.trans hrdi, hrbp'.trans hrbp, hdf'.trans hdf, hzmms'.trans hzmms⟩,
         hrbx'.trans hrbx, hrsi'.trans hrsi, hr13'.trans hr13⟩,
        by rwa [hrsp, hrdi] at hm⟩)

private theorem sub_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.subq.tail)
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec p ra
      (fun t => a.Canonical ∧ InternalCC.Call b
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  refine CallSpec.cast heq.symm (CallSpec.of_label_cons fun t ⟨ha, hb, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hfp, hcan, hr, hrsp, hsaved, hm⟩ =>
      ⟨hpc, res, hfp, hcan, hr, hrsp, hsaved, by ecancel⟩)
    (sub_body_spec L a b old llone ra (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ R)
      hllone t ⟨ha, hb, hreg, ⟨_, by ecancel⟩, ⟨_, by ecancel⟩, by ecancel⟩)

private theorem sub_inplace_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.subq.tail)
    (a b : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec p ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call b
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  refine CallSpec.cast heq.symm (CallSpec.of_label_cons fun t ⟨ha, hrdi, hb, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hfp, hcan, hr, hrsp, hsaved, hm⟩ =>
      ⟨hpc, res, hfp, hcan, hr, hrsp, hsaved, by ecancel⟩)
    (sub_body_spec L a b a llone ra (LONE_montAt llone.toBitVec ⋆ R)
      hllone t ⟨ha, hb, hreg, ⟨_, by ecancel⟩, ⟨_, by rw [← hrdi]; ecancel⟩, by ecancel⟩)

theorem subq_spec (L : Labels) [WellFormedLayout Asm.subq]
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.subq ra
      (fun t => a.Canonical ∧ InternalCC.Call b
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_subq" (L := L) :=
  sub_callSpec L "__ecp_nistz384_subq" Asm.subq Asm.subq_eq a b old llone ra R hllone

theorem subq_inplace_spec (L : Labels) [WellFormedLayout Asm.subq]
    (a b : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.subq ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call b
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_subq" (L := L) :=
  sub_inplace_callSpec L "__ecp_nistz384_subq" Asm.subq Asm.subq_eq a b llone ra R hllone

theorem subx_spec (L : Labels) [WellFormedLayout Asm.subx]
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.subx ra
      (fun t => a.Canonical ∧ InternalCC.Call b
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_subx" (L := L) :=
  sub_callSpec L "__ecp_nistz384_subx" Asm.subx Asm.subx_eq a b old llone ra R hllone

theorem subx_inplace_spec (L : Labels) [WellFormedLayout Asm.subx]
    (a b : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.subx ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call b
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_subx" (L := L) :=
  sub_inplace_callSpec L "__ecp_nistz384_subx" Asm.subx Asm.subx_eq a b llone ra R hllone

private theorem negPrologueFrag_spec (L : Labels) [WellFormedLayout negPrologueFrag] :
    FragmentSpec negPrologueFrag
      (fun t => ∃ R, t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ R)
      (fun t s =>
        s.regs = t.regs.set64 .rsp (t.regs.rsp.toBitVec - 8#64 - 8#64) ∧
        s.df = t.df ∧ s.zmms = t.zmms ∧
        s.dmem = Mem.storeInt
          (Mem.storeInt t.dmem (t.regs.rsp.toBitVec - 8#64) 8 t.regs.r12.toBitVec.toInt)
          (t.regs.rsp.toBitVec - 8#64 - 8#64) 8 t.regs.r13.toBitVec.toInt) L := by
  rintro t ⟨R, hmem⟩
  kprologue negPrologueFrag with t
  rw [reserve16_eq] at hmem
  obtain ⟨bs1, hbs1, hmem1⟩ := Owned.elim (by ecancel :
    mem =⋆ Owned 8 (rsp.toBitVec - 8#64) ⋆ (Owned 8 (rsp.toBitVec - 8#64 - 8#64) ⋆ R))
  obtain ⟨bs2, hbs2, hmem2⟩ := Owned.elim (by ecancel :
    mem =⋆ Owned 8 (rsp.toBitVec - 8#64 - 8#64) ⋆ (Eq (bs1.At (rsp.toBitVec - 8#64)) ⋆ R))
  clear hmem hmem1
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl⟩
  simp (config := { zetaDelta := true })

private theorem negMaskFrag_spec (L : Labels) [WellFormedLayout negMaskFrag] (a : Limbs6) :
    FragmentSpec negMaskFrag
      (fun s => ∃ R_a, s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ R_a)
      (fun s s' =>
        s'.regs.rax.toBitVec = nonzeroMask a ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.regs.rsi = s.regs.rsi ∧ s'.regs.rdi = s.regs.rdi ∧
        s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) L := by
  rintro s ⟨R_a, hmem_a⟩
  kprologue negMaskFrag with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rename_i v1 _st1 v2 _st2 v3 _st3 v4 _st4 v5 _st5 vneg stneg vcf vsbb _stsbb
  have hv5 : v5 = a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5 := by
    simp only [v5, v4, v3, v2, v1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hz : (0 : BitVec 64) = 0#64 := rfl
  simpa only [nonzeroMask, vsbb, vcf, stneg, hv5, hz, bv64_ofNat_toNat_shr0] using
    sbb64_self_mask vneg ((a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) != 0#64)

private theorem negSubAndFrag_spec (L : Labels) [WellFormedLayout negSubAndFrag]
    (a : Limbs6) (lpoly : Int64)
    (hlpoly : L.label? ".Lpoly" = some lpoly) (ha : a.Canonical) :
    FragmentSpec negSubAndFrag
      (fun s =>
        s.regs.rax.toBitVec = nonzeroMask a ∧
        (∃ R_poly, s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (∃ R_a, s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ R_a))
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧
        NegLimbs s'.regs = res ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.regs.rdi = s.regs.rdi ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) L := by
  rintro s ⟨hrax, ⟨R_poly, hpoly⟩, ⟨R_a, hmem_a⟩⟩
  kprologue negSubAndFrag with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  rename_i d0 st0 b0 d1 st1 b1 d2 st2 b2 d3 st3 b3 d4 st4 b4 d5 st5 a0 _ a1 _ a2 _ a3 _ a4 _ a5 _
  let nz : Bool := (a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) != 0#64
  let diff : Limbs6 := ⟨d0, d1, d2, d3, d4, d5⟩
  let res : Limbs6 := if nz then diff else Limbs6.zero
  have hdiff : (diff.toNat : ℤ) - (if st5.cf then (2 ^ 384 : ℤ) else 0) = (p : ℤ) - (a.toNat : ℤ) := by
    rw [← Limbs6.Lpoly_toNat]
    apply sub6_telescope (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) (b5 := st5.cf)
    · simpa only [d0, b0, st0, bv64_ofNat_toNat_shr0] using sub64_cf_eq Limbs6.Lpoly.l0 a.l0
    · simpa only [d1, b1, st1, bv64_ofNat_toNat_shr0] using sbb64_cf_eq Limbs6.Lpoly.l1 a.l1 b0
    · simpa only [d2, b2, st2, bv64_ofNat_toNat_shr0] using sbb64_cf_eq Limbs6.Lpoly.l2 a.l2 b1
    · simpa only [diff, d3, b3, st3, show (18446744073709551615#64 : BitVec 64) = Limbs6.Lpoly.l3 from rfl,
        bv64_ofNat_toNat_shr0] using sbb64_cf_eq Limbs6.Lpoly.l3 a.l3 b2
    · simpa only [diff, d4, b4, st4, show (18446744073709551615#64 : BitVec 64) = Limbs6.Lpoly.l4 from rfl,
        bv64_ofNat_toNat_shr0] using sbb64_cf_eq Limbs6.Lpoly.l4 a.l4 b3
    · simpa only [diff, d5, st5, show (18446744073709551615#64 : BitVec 64) = Limbs6.Lpoly.l5 from rfl,
        bv64_ofNat_toNat_shr0] using sbb64_cf_eq Limbs6.Lpoly.l5 a.l5 b4
  have ha_lt : a.toNat < p := ha
  have hnz_iff : nz = true ↔ a.toNat ≠ 0 := by
    dsimp only [nz]
    rw [bne_iff_ne, ne_eq, Limbs6.or_all_eq_zero_iff]
  have hres_nat : res.toNat = if a.toNat = 0 then 0 else p - a.toNat := by
    by_cases h0 : a.toNat = 0
    · have hnz_f : nz = false := by cases h : nz with | false => rfl | true => exact absurd h0 (hnz_iff.mp h)
      simp [res, hnz_f, h0, Limbs6.zero_toNat]
    · have hnz_t : nz = true := hnz_iff.mpr h0
      have hb5_f : st5.cf = false := by
        cases hb5 : st5.cf with
        | false => rfl
        | true =>
          rw [hb5] at hdiff
          simp only [↓reduceIte] at hdiff
          have := p_lt_R
          have := diff.toNat_lt
          omega
      rw [hb5_f] at hdiff; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hdiff
      simp only [res, hnz_t, ↓reduceIte, h0]
      omega
  have hspec := neg_mod_p_spec ha_lt
  have hcan : res.Canonical := by rw [Limbs6.Canonical, hres_nat]; exact hspec.1
  have hfp : res.toFp = -a.toFp := by rw [Limbs6.toFp, hres_nat]; exact hspec.2
  have hmask : rax.toBitVec = if nz then 0xffffffffffffffff#64 else 0#64 := hrax
  refine ⟨res, hcan, hfp, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply Limbs6.ext <;>
    simp only [NegLimbs, res, diff, Limbs6.zero, a0, a1, a2, a3, a4, a5, hmask, and_mask64,
      bv64_ofNat_toNat_shr0] <;>
    cases nz <;> rfl

private theorem negStoreFrag_spec (L : Labels) [WellFormedLayout negStoreFrag]
    (old : Limbs6) (R : DataMem → Prop) :
    FragmentSpec negStoreFrag
      (fun s => s.dmem =⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
      (fun s s' =>
        s'.regs = s.regs ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.dmem =⋆ Limbs6At s.regs.rdi.toBitVec (NegLimbs s.regs) ⋆ R) L := by
  intro s hmem
  kprologue negStoreFrag with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [NegLimbs]
  ecancel

private abbrev NegFrame (rsp r13 r12 : BitVec 64) (ra : Int64) : DataMem → Prop :=
  Word64At rsp r13 ⋆ Word64At (rsp + 8#64) r12 ⋆ RetCell ra (rsp + 16#64)

private theorem negEpilogueFrag_spec (L : Labels) [WellFormedLayout negEpilogueFrag]
    (v13 v12 : UInt64) (ra : Int64) :
    CallSpec negEpilogueFrag ra
      (fun s => ∃ R, s.dmem =⋆ NegFrame s.regs.rsp.toBitVec v13.toBitVec v12.toBitVec ra ⋆ R)
      (fun s s' =>
        s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧
        s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.regs.r12 = v12 ∧ s'.regs.r13 = v13 ∧
        s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) (L := L) := by
  rintro s ⟨R, hmem⟩
  kprologue negEpilogueFrag with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, by simp, by simp, rfl, rfl, rfl, rfl, rfl⟩
  dsimp (config := { zetaDelta := true }) only
  bv_omega

private theorem push2_reserve16 {m : DataMem} {rsp v1 v2 : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Reserve 16 rsp ⋆ R) :
    Mem.storeInt (Mem.storeInt m (rsp - 8#64) 8 v1.toInt) (rsp - 8#64 - 8#64) 8 v2.toInt =⋆
      Word64At (rsp - 8#64 - 8#64) v2 ⋆ Word64At (rsp - 8#64) v1 ⋆ R := by
  rw [reserve16_eq] at h
  obtain ⟨bs1, hbs1, h⟩ := Owned.elim (by ecancel :
    m =⋆ Owned 8 (rsp - 8#64) ⋆ (Owned 8 (rsp - 8#64 - 8#64) ⋆ R))
  obtain ⟨bs2, hbs2, h⟩ := Owned.elim (by ecancel :
    m =⋆ Owned 8 (rsp - 8#64 - 8#64) ⋆ (Eq (bs1.At (rsp - 8#64)) ⋆ R))
  have h1 := Mem.storeInt_sep (rsp - 8#64) 8 bs1 (Eq (bs2.At (rsp - 8#64 - 8#64)) ⋆ R) m
    ⟨by ecancel, hbs1⟩ v1.toInt
  have h2 := Mem.storeInt_sep (rsp - 8#64 - 8#64) 8 bs2 (Word64At (rsp - 8#64) v1 ⋆ R) _
    ⟨by ecancel, hbs2⟩ v2.toInt
  rwa [← sep_assoc] at h2

private theorem pop2_reserve16 {m : DataMem} {rsp v1 v2 : BitVec 64} {ra : Int64} {R : DataMem → Prop}
    (h : m =⋆ Word64At (rsp - 8#64 - 8#64) v2 ⋆ Word64At (rsp - 8#64) v1 ⋆ RetCell ra rsp ⋆ R) :
    m =⋆ Owned 8 rsp ⋆ Reserve 16 rsp ⋆ R := by
  rw [reserve16_eq]
  have h1 := retcell_to_owned (by ecancel :
    m =⋆ RetCell ra rsp ⋆ (Word64At (rsp - 8#64 - 8#64) v2 ⋆ Word64At (rsp - 8#64) v1 ⋆ R))
  have h2 := word64_to_owned (by ecancel :
    m =⋆ Word64At (rsp - 8#64 - 8#64) v2 ⋆ (Owned 8 rsp ⋆ Word64At (rsp - 8#64) v1 ⋆ R))
  have h3 := word64_to_owned (by ecancel :
    m =⋆ Word64At (rsp - 8#64) v1 ⋆ (Owned 8 (rsp - 8#64 - 8#64) ⋆ Owned 8 rsp ⋆ R))
  ecancel

private theorem neg_core_spec (L : Labels) [WellFormedLayout Asm.ecp_nistz384_neg]
    (a old : Limbs6) (lpoly ra : Int64) (R_write : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.ecp_nistz384_neg ra
      (fun t => a.Canonical ∧ t.df = false ∧
        (∃ R_poly, t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (∃ R_a, t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
        (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 16 t.regs.rsp.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧
        SysV.Ret 16 (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) ra t st)
      "ecp_nistz384_neg" (L := L) := by
  refine CallSpec.cast neg_split.symm (CallSpec.of_label_cons fun t ⟨ha, hdf0, hpoly, hma, hwrite⟩ => ?_)
  have hmaskSub : ∀ [WellFormedLayout (negMaskFrag ++ negSubAndFrag)],
      FragmentSpec (negMaskFrag ++ negSubAndFrag)
        (fun s =>
          (∃ R_poly, s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
          (∃ R_a, s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ R_a))
        (fun s s' => ∃ res : Limbs6,
          res.Canonical ∧ res.toFp = -a.toFp ∧
          NegLimbs s'.regs = res ∧
          s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
          s'.regs.rdi = s.regs.rdi ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
          s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) L := by
    intro _
    exact FragmentSpec.append
      (mono_pre (fun _ ⟨_, hma⟩ => hma) (negMaskFrag_spec L a))
      (negSubAndFrag_spec L a lpoly hlpoly ha)
      (hmid := fun _ _ ⟨hp, hma⟩ ⟨hrax, _, _, _, hrsi, _, _, _, _, _, hdmem⟩ =>
        ⟨hrax, by rw [hdmem]; exact hp, by rw [hdmem, hrsi]; exact hma⟩)
  have hstoreEpi : ∀ [WellFormedLayout (negStoreFrag ++ negEpilogueFrag)],
      CallSpec (negStoreFrag ++ negEpilogueFrag) ra
        (fun s =>
          s.dmem =⋆ NegFrame s.regs.rsp.toBitVec t.regs.r13.toBitVec t.regs.r12.toBitVec ra ⋆
            Limbs6At s.regs.rdi.toBitVec old ⋆ R_write)
        (fun s s' =>
          s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧
          s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
          s'.regs.r12 = t.regs.r12 ∧ s'.regs.r13 = t.regs.r13 ∧
          s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
          s'.df = s.df ∧ s'.zmms = s.zmms ∧
          s'.dmem =⋆ NegFrame s.regs.rsp.toBitVec t.regs.r13.toBitVec t.regs.r12.toBitVec ra ⋆
            Limbs6At s.regs.rdi.toBitVec (NegLimbs s.regs) ⋆ R_write) (L := L) := by
    intro _
    exact CallSpec.append
      (Post₁ := fun s s' => s'.regs = s.regs ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.dmem =⋆ NegFrame s.regs.rsp.toBitVec t.regs.r13.toBitVec t.regs.r12.toBitVec ra ⋆
          Limbs6At s.regs.rdi.toBitVec (NegLimbs s.regs) ⋆ R_write)
      (fun s hm =>
        eventually_weaken _ _ _ _
          (fun st ⟨hpc, hr, hdf, hzmms, hm'⟩ => ⟨hpc, hr, hdf, hzmms, by ecancel⟩)
          (negStoreFrag_spec L old
            (NegFrame s.regs.rsp.toBitVec t.regs.r13.toBitVec t.regs.r12.toBitVec ra ⋆ R_write)
            s (by dsimp only; ecancel)))
      (negEpilogueFrag_spec L t.regs.r13 t.regs.r12 ra)
      (hmid := fun s _ _ ⟨hr, _, _, hm⟩ =>
        ⟨Limbs6At s.regs.rdi.toBitVec (NegLimbs s.regs) ⋆ R_write, by rw [hr]; ecancel⟩)
      (hpost := fun _ _ _ _ ⟨hr, hdf, hzmms, hm⟩ ⟨hrsp', hrbx', hrbp', hr12', hr13', hr14', hr15', hdf', hzmms', hdmem'⟩ =>
        ⟨by rw [hrsp', hr], by rw [hrbx', hr], by rw [hrbp', hr], hr12', hr13',
         by rw [hr14', hr], by rw [hr15', hr], hdf'.trans hdf, hzmms'.trans hzmms, by rw [hdmem']; ecancel⟩)
  have hbody : ∀ [WellFormedLayout ((negMaskFrag ++ negSubAndFrag) ++ (negStoreFrag ++ negEpilogueFrag))],
      CallSpec ((negMaskFrag ++ negSubAndFrag) ++ (negStoreFrag ++ negEpilogueFrag)) ra
        (fun s =>
          (∃ R_poly, s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
          (∃ R_a, s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ R_a) ∧
          s.dmem =⋆ NegFrame s.regs.rsp.toBitVec t.regs.r13.toBitVec t.regs.r12.toBitVec ra ⋆
            Limbs6At s.regs.rdi.toBitVec old ⋆ R_write)
        (fun s s' => ∃ res : Limbs6,
          res.Canonical ∧ res.toFp = -a.toFp ∧
          s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧
          s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
          s'.regs.r12 = t.regs.r12 ∧ s'.regs.r13 = t.regs.r13 ∧
          s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
          s'.df = s.df ∧ s'.zmms = s.zmms ∧
          s'.dmem =⋆ NegFrame s.regs.rsp.toBitVec t.regs.r13.toBitVec t.regs.r12.toBitVec ra ⋆
            Limbs6At s.regs.rdi.toBitVec res ⋆ R_write) (L := L) := by
    intro _
    exact CallSpec.append
      (mono_pre (fun _ ⟨hp, hma, _⟩ => ⟨hp, hma⟩) hmaskSub)
      hstoreEpi
      (hmid := fun _ _ ⟨_, _, hw⟩ ⟨_, _, _, _, hrsp, _, _, hrdi, _, _, _, _, hdmem⟩ =>
        by rwa [hdmem, hrsp, hrdi])
      (hpost := fun _ _ _ _ ⟨res, hcan, hfp, hneg, hrsp, hrbx, hrbp, hrdi, hr14, hr15, hdf, hzmms, _⟩
          ⟨hrsp', hrbx', hrbp', hr12', hr13', hr14', hr15', hdf', hzmms', hm⟩ =>
        ⟨res, hcan, hfp, by rw [hrsp', hrsp], hrbx'.trans hrbx, hrbp'.trans hrbp,
          hr12', hr13', hr14'.trans hr14, hr15'.trans hr15, hdf'.trans hdf, hzmms'.trans hzmms,
          by rwa [hneg, hrsp, hrdi] at hm⟩)
  have hfull : CallSpec (negPrologueFrag ++ ((negMaskFrag ++ negSubAndFrag) ++ (negStoreFrag ++ negEpilogueFrag))) ra
      (fun s => s = t ∧ a.Canonical ∧ s.df = false ∧
        (∃ R_poly, s.dmem =⋆ Reserve 16 s.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (∃ R_a, s.dmem =⋆ Reserve 16 s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ R_a) ∧
        (s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Reserve 16 s.regs.rsp.toBitVec ⋆
          Limbs6At s.regs.rdi.toBitVec old ⋆ R_write))
      (fun s st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧
        SysV.Ret 16 (Limbs6At s.regs.rdi.toBitVec res ⋆ R_write) ra s st) (L := L) :=
    CallSpec.append
      (mono_pre (fun s ⟨_, _, _, _, _, hw⟩ =>
        ⟨RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write, by ecancel⟩)
        (negPrologueFrag_spec L))
      hbody
      (hmid := fun s s₁ ⟨hs, _, _, ⟨Rp, hp⟩, ⟨Ra, ha'⟩, hw⟩ ⟨hregs, _, _, hdmem⟩ => by
        subst s
        have hsp1 : s₁.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 - 8#64 := by
          rw [hregs, Reg64s.set64, UInt64.toBitVec_ofBitVec]
        have hsp2 : s₁.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hsp1]; bv_omega
        have hsp3 : s₁.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec := by rw [hsp1]; bv_omega
        have := push2_reserve16 (v1 := t.regs.r12.toBitVec) (v2 := t.regs.r13.toBitVec)
          (by ecancel : t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ (LpolyAt lpoly.toBitVec ⋆ Rp))
        have := push2_reserve16 (v1 := t.regs.r12.toBitVec) (v2 := t.regs.r13.toBitVec)
          (by ecancel : t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆ Ra))
        have := push2_reserve16 (v1 := t.regs.r12.toBitVec) (v2 := t.regs.r13.toBitVec)
          (by ecancel : t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆
            (RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
        refine ⟨⟨Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
            Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ Rp, by rw [hdmem]; ecancel⟩,
          ⟨Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
            Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ Ra,
            by rw [hdmem, hregs]; dsimp only [Reg64s.set64]; ecancel⟩, ?_⟩
        dsimp only [NegFrame]
        rw [hdmem, hsp2, hsp3, hsp1, hregs]
        dsimp only [Reg64s.set64]
        ecancel)
      (hpost := fun s s₁ s₂ ⟨hs, _, hdf0, _, _, _⟩ ⟨hregs, hdf, _, _⟩
          ⟨res, hcan, hfp, hrsp', hrbx', hrbp', hr12', hr13', hr14', hr15', hdf', _, hm⟩ => by
        subst s
        have hsp1 : s₁.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 - 8#64 := by
          rw [hregs, Reg64s.set64, UInt64.toBitVec_ofBitVec]
        have hsp2 : s₁.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hsp1]; bv_omega
        have hsp3 : s₁.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec := by rw [hsp1]; bv_omega
        refine ⟨res, hcan, hfp, by rw [hrsp', hsp1]; bv_omega, hdf'.trans (hdf.trans hdf0),
          ⟨by rw [hrbx', hregs]; rfl, by rw [hrbp', hregs]; rfl, hr12', hr13',
           by rw [hr14', hregs]; rfl, by rw [hr15', hregs]; rfl⟩, ?_⟩
        dsimp only [NegFrame] at hm
        rw [hsp2, hsp3, hsp1, hregs] at hm
        dsimp only [Reg64s.set64] at hm
        have := pop2_reserve16 (R := Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) (by ecancel)
        ecancel)
  exact hfull t ⟨rfl, ha, hdf0, hpoly, hma, hwrite⟩

theorem ecp_nistz384_neg_spec (L : Labels) [WellFormedLayout Asm.ecp_nistz384_neg]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.ecp_nistz384_neg ra
      (fun t => a.Canonical ∧
        SysV.Call 16 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧
        SysV.Ret 16 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_neg" (L := L) := by
  rintro t ⟨ha, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hcan, hfp, hrsp, hdf', hsaved, hm⟩ =>
      ⟨hpc, res, hcan, hfp, hrsp, hdf', hsaved, by ecancel⟩)
    (neg_core_spec L a old lpoly ra (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R)
      hlpoly t ⟨ha, hdf, ⟨_, by ecancel⟩, ⟨_, by ecancel⟩, by ecancel⟩)

theorem ecp_nistz384_neg_inplace_spec (L : Labels) [WellFormedLayout Asm.ecp_nistz384_neg]
    (a : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.ecp_nistz384_neg ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 16 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧
        SysV.Ret 16 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_neg" (L := L) := by
  rintro t ⟨ha, heq, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hcan, hfp, hrsp, hdf', hsaved, hm⟩ =>
      ⟨hpc, res, hcan, hfp, hrsp, hdf', hsaved, by ecancel⟩)
    (neg_core_spec L a a lpoly ra (LpolyAt lpoly.toBitVec ⋆ R)
      hlpoly t ⟨ha, hdf, ⟨_, by ecancel⟩, ⟨_, by rw [← heq]; ecancel⟩, by ecancel⟩)

end P384.FieldAddSub
