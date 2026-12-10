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
    Asm.ecp_nistz384_neg = .label "ecp_nistz384_neg" :: ((((negPrologueFrag ++ negMaskFrag) ++ negSubAndFrag) ++ negStoreFrag) ++ negEpilogueFrag) := rfl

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

private theorem store6Frag_spec (L : Labels) [WellFormedLayout store6Frag]
    (x old : Limbs6) (R : DataMem → Prop) :
    FragmentSpec store6Frag
      (fun s => RegLimbs s.regs = x ∧ s.dmem =⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
      (fun s s' =>
        s'.regs = s.regs ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.dmem =⋆ Limbs6At s.regs.rdi.toBitVec x ⋆ R) L := by
  rintro s ⟨hreg, hmem⟩
  kprologue store6Frag with s
  have h0 : r14.toBitVec = x.l0 := by rw [← hreg]; rfl
  have h1 : r15.toBitVec = x.l1 := by rw [← hreg]; rfl
  have h2 : r8.toBitVec  = x.l2 := by rw [← hreg]; rfl
  have h3 : r9.toBitVec  = x.l3 := by rw [← hreg]; rfl
  have h4 : r10.toBitVec = x.l4 := by rw [← hreg]; rfl
  have h5 : r11.toBitVec = x.l5 := by rw [← hreg]; rfl
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp only [h0, h1, h2, h3, h4, h5] at *
  ecancel

private theorem retFrag_spec (L : Labels) [WellFormedLayout retFrag] (ra : Int64) (R : DataMem → Prop) :
    CallSpec retFrag ra
      (fun s => s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ R)
      (fun s s' =>
        s'.regs = s.regs.set64 .rsp (s.regs.rsp.toBitVec + 8#64) ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) (L := L) := by
  intro s hmem
  kprologue retFrag with s
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, rfl⟩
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
  CallSpec.append (L := L) (p₁ := store6Frag) (p₂ := retFrag)
    (Pre₁ := fun s => s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
    (Post₁ := fun s s' => s'.regs = s.regs ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
      s'.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec (RegLimbs s.regs) ⋆ R)
    (Pre₂ := fun s' => ∃ x, s'.dmem =⋆ RetCell ra s'.regs.rsp.toBitVec ⋆ (Limbs6At s'.regs.rdi.toBitVec x ⋆ R))
    (Post₂ := fun s' s'' => s''.regs = s'.regs.set64 .rsp (s'.regs.rsp.toBitVec + 8#64) ∧
      s''.df = s'.df ∧ s''.zmms = s'.zmms ∧ s''.dmem = s'.dmem)
    (fun s hmem =>
      eventually_weaken _ _ _ _
        (fun st ⟨hpc, hr, hdf, hzmms, hm⟩ => ⟨hpc, hr, hdf, hzmms, by ecancel⟩)
        (store6Frag_spec L (RegLimbs s.regs) old (RetCell ra s.regs.rsp.toBitVec ⋆ R) s ⟨rfl, by dsimp only at hmem ⊢; ecancel⟩))
    (fun s' ⟨x, hmem⟩ => retFrag_spec L ra (Limbs6At s'.regs.rdi.toBitVec x ⋆ R) s' hmem)
    (fun s s' _ ⟨hr, _, _, hm⟩ => ⟨RegLimbs s.regs, by rw [hr]; ecancel⟩)
    (fun s s' s'' _ ⟨hr, hdf, hzmms, hm⟩ ⟨hr', hdf', hzmms', hm'⟩ =>
      ⟨by rw [hr', hr], hdf'.trans hdf, hzmms'.trans hzmms, by rwa [hm']⟩)

private theorem subPolyFrag_spec (L : Labels) [WellFormedLayout subPolyFrag]
    (sum : Limbs6) (c1 : Bool) (lpoly : Int64) (R_poly : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    FragmentSpec subPolyFrag
      (fun s => RegLimbs s.regs = sum ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 c1.toNat ∧
        s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
      (fun s s' =>
        ∃ (diff : Limbs6) (b5 : Bool),
          s'.regs.rax.toBitVec = sum.l0 ∧ s'.regs.rcx.toBitVec = sum.l1 ∧
          s'.regs.rdx.toBitVec = sum.l2 ∧ s'.regs.rbx.toBitVec = sum.l3 ∧
          s'.regs.rsi.toBitVec = sum.l4 ∧ s'.regs.r13.toBitVec = sum.l5 ∧
          RegLimbs s'.regs = diff ∧ s'.status.cf = (!c1 && b5) ∧
          s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rbp = s.regs.rbp ∧
          s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem ∧
          (diff.toNat : ℤ) - (if b5 then (2 ^ 384 : ℤ) else 0) = (sum.toNat : ℤ) - (p : ℤ)) L := by
  rintro s ⟨hreg, hr12, hpoly⟩
  kprologue subPolyFrag with s
  have hs0 : r14.toBitVec = sum.l0 := by rw [← hreg]; rfl
  have hs1 : r15.toBitVec = sum.l1 := by rw [← hreg]; rfl
  have hs2 : r8.toBitVec  = sum.l2 := by rw [← hreg]; rfl
  have hs3 : r9.toBitVec  = sum.l3 := by rw [← hreg]; rfl
  have hs4 : r10.toBitVec = sum.l4 := by rw [← hreg]; rfl
  have hs5 : r11.toBitVec = sum.l5 := by rw [← hreg]; rfl
  have hr12' : r12.toBitVec = BitVec.ofNat 64 c1.toNat := hr12
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, ?_⟩
  rename_i d0 st0 b0 d1 st1 b1 d2 st2 b2 d3 st3 b3 d4 st4 b4 d5 st5 b5 d6 st6
  refine ⟨⟨d0, d1, d2, d3, d4, d5⟩, b5, hs0, hs1, hs2, hs3, hs4, hs5, rfl, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simpa only [st6, d6, hr12', bv64_ofNat_toNat_shr0] using sbb64_bit_zero_cf c1 b5
  · rw [← Limbs6.Lpoly_toNat]
    apply sub6_telescope (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) (b5 := b5)
    · simpa only [d0, b0, hs0, bv64_ofNat_toNat_shr0] using sub64_cf_eq sum.l0 Limbs6.Lpoly.l0
    · simpa only [d1, b1, hs1, st0, bv64_ofNat_toNat_shr0] using sbb64_cf_eq sum.l1 Limbs6.Lpoly.l1 b0
    · simpa only [d2, b2, hs2, st1, bv64_ofNat_toNat_shr0] using sbb64_cf_eq sum.l2 Limbs6.Lpoly.l2 b1
    · simpa [d3, b3, hs3, st2, Limbs6.Lpoly] using sbb64_cf_eq sum.l3 Limbs6.Lpoly.l3 b2
    · simpa [d4, b4, hs4, st3, Limbs6.Lpoly] using sbb64_cf_eq sum.l4 Limbs6.Lpoly.l4 b3
    · simpa [d5, b5, hs5, st4, Limbs6.Lpoly] using sbb64_cf_eq sum.l5 Limbs6.Lpoly.l5 b4

private theorem cmovPolyFrag_spec (L : Labels) [WellFormedLayout cmovPolyFrag]
    (sum diff : Limbs6) (cf : Bool) :
    FragmentSpec cmovPolyFrag
      (fun s => RegLimbs s.regs = diff ∧
        s.regs.rax.toBitVec = sum.l0 ∧ s.regs.rcx.toBitVec = sum.l1 ∧
        s.regs.rdx.toBitVec = sum.l2 ∧ s.regs.rbx.toBitVec = sum.l3 ∧
        s.regs.rsi.toBitVec = sum.l4 ∧ s.regs.r13.toBitVec = sum.l5 ∧
        s.status.cf = cf)
      (fun s s' => RegLimbs s'.regs = (if cf then sum else diff) ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) L := by
  rintro s ⟨hreg, h0, h1, h2, h3, h4, h5, hcf⟩
  kprologue cmovPolyFrag with s
  cases flags with | mk cf_f pf_f af_f zf_f sf_f of_f =>
  dsimp only at hcf; subst hcf
  cases cf_f
  · sym => kstep; tactic =>
    refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simpa (config := { zetaDelta := true }) only [RegLimbs, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_shr0] using hreg
  · sym => kstep; tactic =>
    refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only at h0 h1 h2 h3 h4 h5
    cases sum
    simp (config := { zetaDelta := true }) [RegLimbs, h0, h1, h2, h3, h4, h5]

private theorem reducePolyRet_spec (L : Labels)
    [WellFormedLayout ((subPolyFrag ++ cmovPolyFrag) ++ (store6Frag ++ retFrag))]
    (a b old : Limbs6) (lpoly ra : Int64) (R_poly R_write : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly)
    (ha : a.Canonical) (hb : b.Canonical) :
    CallSpec ((subPolyFrag ++ cmovPolyFrag) ++ (store6Frag ++ retFrag)) ra
      (fun s => ∃ c1 : Bool,
        s.regs.r12.toBitVec = BitVec.ofNat 64 c1.toNat ∧
        ((RegLimbs s.regs).toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ) ∧
        (s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write))
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧
        res.toFp = a.toFp + b.toFp ∧
        res.toFpMont = a.toFpMont + b.toFpMont ∧
        RegLimbs s'.regs = res ∧
        s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
        s'.regs.rdi = s.regs.rdi ∧
        s'.regs.rbp = s.regs.rbp ∧
        s'.df = s.df ∧
        s'.zmms = s.zmms ∧
        s'.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
          Limbs6At s.regs.rdi.toBitVec res ⋆ R_write) (L := L) := by
  have hred : ∀ [WellFormedLayout (subPolyFrag ++ cmovPolyFrag)],
      FragmentSpec (subPolyFrag ++ cmovPolyFrag)
        (fun s => ∃ c1 : Bool,
          s.regs.r12.toBitVec = BitVec.ofNat 64 c1.toNat ∧
          ((RegLimbs s.regs).toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ) ∧
          s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
        (fun s s' => ∃ res : Limbs6,
          res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
          RegLimbs s'.regs = res ∧
          s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rbp = s.regs.rbp ∧
          s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) L := by
    intro _
    refine FragmentSpec.append (L := L) (p₁ := subPolyFrag) (p₂ := cmovPolyFrag)
      (Pre₂ := fun _ => True)
      (Post₁ := fun s s₁ => ∀ c1 : Bool, s.regs.r12.toBitVec = BitVec.ofNat 64 c1.toNat →
        ∃ (diff : Limbs6) (b5 : Bool),
          s₁.regs.rax.toBitVec = (RegLimbs s.regs).l0 ∧ s₁.regs.rcx.toBitVec = (RegLimbs s.regs).l1 ∧
          s₁.regs.rdx.toBitVec = (RegLimbs s.regs).l2 ∧ s₁.regs.rbx.toBitVec = (RegLimbs s.regs).l3 ∧
          s₁.regs.rsi.toBitVec = (RegLimbs s.regs).l4 ∧ s₁.regs.r13.toBitVec = (RegLimbs s.regs).l5 ∧
          RegLimbs s₁.regs = diff ∧ s₁.status.cf = (!c1 && b5) ∧
          s₁.regs.rsp = s.regs.rsp ∧ s₁.regs.rdi = s.regs.rdi ∧ s₁.regs.rbp = s.regs.rbp ∧
          s₁.df = s.df ∧ s₁.zmms = s.zmms ∧ s₁.dmem = s.dmem ∧
          (diff.toNat : ℤ) - (if b5 then (2 ^ 384 : ℤ) else 0) = ((RegLimbs s.regs).toNat : ℤ) - (p : ℤ))
      (Post₂ := fun s₁ s₂ =>
        RegLimbs s₂.regs = (if s₁.status.cf then
          ⟨s₁.regs.rax.toBitVec, s₁.regs.rcx.toBitVec, s₁.regs.rdx.toBitVec,
           s₁.regs.rbx.toBitVec, s₁.regs.rsi.toBitVec, s₁.regs.r13.toBitVec⟩
          else RegLimbs s₁.regs) ∧
        s₂.regs.rsp = s₁.regs.rsp ∧ s₂.regs.rdi = s₁.regs.rdi ∧ s₂.regs.rbp = s₁.regs.rbp ∧
        s₂.df = s₁.df ∧ s₂.zmms = s₁.zmms ∧ s₂.dmem = s₁.dmem)
      ?_ ?_ (fun _ _ _ _ => trivial) ?_
    · intro _ s ⟨c1, hr12, _, hpoly⟩
      refine eventually_weaken _ _ _ _ ?_ (subPolyFrag_spec L (RegLimbs s.regs) c1 lpoly R_poly hlpoly s ⟨rfl, hr12, hpoly⟩)
      rintro st ⟨hpc, diff, b5, h⟩
      refine ⟨hpc, fun c1' hr12' => ?_⟩
      have hc : c1' = c1 := by cases c1 <;> cases c1' <;> simp_all
      subst hc; exact ⟨diff, b5, h⟩
    · intro _ s₁ _
      exact cmovPolyFrag_spec L
        ⟨s₁.regs.rax.toBitVec, s₁.regs.rcx.toBitVec, s₁.regs.rdx.toBitVec,
         s₁.regs.rbx.toBitVec, s₁.regs.rsi.toBitVec, s₁.regs.r13.toBitVec⟩
        (RegLimbs s₁.regs) s₁.status.cf s₁ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rintro s s₁ s₂ ⟨c1, hr12, hsum, _⟩ h1 ⟨hreg', hrsp', hrdi', hrbp', hdf', hzmms', hdmem'⟩
      obtain ⟨diff, b5, h0, h1', h2, h3, h4, h5, hreg, hcf, hrsp, hrdi, hrbp, hdf, hzmms, hdmem, hsub⟩ := h1 c1 hr12
      set sum := RegLimbs s.regs
      have hsum_eq : (⟨s₁.regs.rax.toBitVec, s₁.regs.rcx.toBitVec, s₁.regs.rdx.toBitVec,
          s₁.regs.rbx.toBitVec, s₁.regs.rsi.toBitVec, s₁.regs.r13.toBitVec⟩ : Limbs6) = sum := by
        cases h : sum
        simp_all [sum]
      have hsum_lt : (sum.toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ) := by
        rw [hsum]; dsimp only [Limbs6.Canonical] at ha hb; omega
      have hsub7 := sub7_of_sub6 hsub hsum_lt
      have hspec := add_cond_sub_int ha hb sum.toNat_lt diff.toNat_lt c1 (!c1 && b5) hsum hsub7
      let res := if !c1 && b5 then sum else diff
      have hres_nat : res.toNat = if !c1 && b5 then sum.toNat else diff.toNat := by
        dsimp only [res]; split_ifs <;> rfl
      have hcan : res.Canonical := by rw [Limbs6.Canonical, hres_nat]; exact hspec.1
      have hfp : res.toFp = a.toFp + b.toFp := by simp only [Limbs6.toFp, hres_nat]; exact hspec.2
      exact ⟨res, hcan, hfp, Limbs6.toFpMont_eq_add hfp, by rw [hreg', hcf, hreg, hsum_eq],
        hrsp'.trans hrsp, hrdi'.trans hrdi, hrbp'.trans hrbp, hdf'.trans hdf, hzmms'.trans hzmms,
        hdmem'.trans hdmem⟩
  exact CallSpec.append (L := L)
    (p₁ := subPolyFrag ++ cmovPolyFrag) (p₂ := store6Frag ++ retFrag)
    (Post₁ := fun s s' => ∃ res : Limbs6,
      res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
      RegLimbs s'.regs = res ∧
      s'.regs.rsp = s.regs.rsp ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rbp = s.regs.rbp ∧
      s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem)
    (fun s ⟨c1, hr12, hsum, hpoly, _⟩ => hred s ⟨c1, hr12, hsum, hpoly⟩)
    (store6Ret_spec L old ra R_write)
    (fun _ s₁ ⟨_, _, _, _, hw⟩ ⟨_, _, _, _, _, hrsp, hrdi, _, _, _, hdmem⟩ => by rwa [hdmem, hrsp, hrdi])
    (fun s s₁ s₂ _ ⟨res, hcan, hfp, hmont, hreg, hrsp, hrdi, hrbp, hdf, hzmms, _⟩ ⟨hr, hdf', hzmms', hm⟩ =>
      ⟨res, hcan, hfp, hmont, by rw [hr]; exact hreg,
        by rw [hr, Reg64s.set64, UInt64.toBitVec_ofBitVec, hrsp],
        by rw [hr]; exact hrdi, by rw [hr]; exact hrbp,
        hdf'.trans hdf, hzmms'.trans hzmms, by rwa [hreg, hrsp, hrdi] at hm⟩)

private theorem mulBy2BodyAdd_spec (L : Labels) [WellFormedLayout mulBy2BodyAdd] (a : Limbs6) :
    FragmentSpec mulBy2BodyAdd
      (fun t => RegLimbs t.regs = a)
      (fun t s => ∃ c5 : Bool,
        s.regs.r12.toBitVec = BitVec.ofNat 64 c5.toNat ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.rbp = t.regs.rbp ∧
        s.df = t.df ∧ s.zmms = t.zmms ∧ s.dmem = t.dmem ∧
        ((RegLimbs s.regs).toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (a.toNat : ℤ)) L := by
  intro t hreg
  kprologue mulBy2BodyAdd with t
  have ha0 : r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have ha1 : r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, ?_⟩
  rename_i _vx _stx v0 st0 c0 v1 st1 c1 v2 st2 c2 v3 st3 c3 v4 st4 c4 v5 st5 c5 v6 st6
  refine ⟨c5, by dsimp only [v6, _vx]; simp, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply add6_telescope (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (c5 := c5)
  · simpa only [RegLimbs, v0, c0, ha0, bv64_ofNat_toNat_shr0] using add64_cf_eq a.l0 a.l0
  · simpa only [RegLimbs, v1, c1, ha1, st0, bv64_ofNat_toNat_shr0] using adc64_cf_eq a.l1 a.l1 c0
  · simpa only [RegLimbs, v2, c2, ha2, st1, bv64_ofNat_toNat_shr0] using adc64_cf_eq a.l2 a.l2 c1
  · simpa only [RegLimbs, v3, c3, ha3, st2, bv64_ofNat_toNat_shr0] using adc64_cf_eq a.l3 a.l3 c2
  · simpa only [RegLimbs, v4, c4, ha4, st3, bv64_ofNat_toNat_shr0] using adc64_cf_eq a.l4 a.l4 c3
  · simpa only [RegLimbs, v5, c5, ha5, st4, bv64_ofNat_toNat_shr0] using adc64_cf_eq a.l5 a.l5 c4

private theorem mul_by_2_body_spec (L : Labels) [l : WellFormedLayout Asm.mul_by_2q.tail]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.mul_by_2q.tail ra
      (fun t => a.Canonical ∧ RegLimbs t.regs = a ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (fun t s => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = 2 * a.toFp ∧ res.toFpMont = 2 * a.toFpMont ∧
        RegLimbs s.regs = res ∧
        s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧
        s.df = t.df ∧ s.zmms = t.zmms ∧
        s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) (L := L) := by
  refine CallSpec.cast mul_by_2_body_split.symm ?_
  intro _ t ⟨ha, hreg, hmem⟩
  exact CallSpec.append (L := L)
    (p₁ := mulBy2BodyAdd) (p₂ := (subPolyFrag ++ cmovPolyFrag) ++ (store6Frag ++ retFrag))
    (Pre₁ := fun s => s = t ∧ a.Canonical ∧ RegLimbs s.regs = a ∧
      s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
        Limbs6At s.regs.rdi.toBitVec old ⋆ R)
    (Post₁ := fun s s' => ∃ c5 : Bool,
      s'.regs.r12.toBitVec = BitVec.ofNat 64 c5.toNat ∧
      s'.regs.rdi = s.regs.rdi ∧ s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbp = s.regs.rbp ∧
      s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem ∧
      ((RegLimbs s'.regs).toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (a.toNat : ℤ))
    (Post := fun s st => ∃ res : Limbs6,
      res.Canonical ∧ res.toFp = 2 * a.toFp ∧ res.toFpMont = 2 * a.toFpMont ∧
      RegLimbs st.regs = res ∧
      st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
      st.regs.rdi = s.regs.rdi ∧ st.regs.rbp = s.regs.rbp ∧
      st.df = s.df ∧ st.zmms = s.zmms ∧
      st.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
        Limbs6At s.regs.rdi.toBitVec res ⋆ R)
    (fun s ⟨_, _, hr, _⟩ => mulBy2BodyAdd_spec L a s hr)
    (reducePolyRet_spec L a a old lpoly ra
      (RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (LpolyAt lpoly.toBitVec ⋆ R) hlpoly ha ha)
    (fun s s₁ ⟨hs, _, _, hm⟩ ⟨c5, hr12, hrdi, hrsp, _, _, _, hdmem, hsum⟩ => by
      subst hs
      exact ⟨c5, hr12, hsum, by rw [hdmem]; ecancel, by rw [hdmem, hrsp, hrdi]; ecancel⟩)
    (fun s s₁ s₂ ⟨hs, _, _, _⟩ ⟨_, _, hrdi, hrsp, hrbp, hdf, hzmms, _, _⟩
        ⟨res, hcan, hfp, hmont, hreg', hrsp', hrdi', hrbp', hdf', hzmms', hm⟩ => by
      subst hs
      exact ⟨res, hcan, by rw [hfp, two_mul], by rw [hmont, two_mul], hreg',
        by rw [hrsp', hrsp], hrdi'.trans hrdi, hrbp'.trans hrbp,
        hdf'.trans hdf, hzmms'.trans hzmms, by rw [hrsp, hrdi] at hm; ecancel⟩)
    t ⟨rfl, ha, hreg, hmem⟩

theorem mul_by_2q_spec (L : Labels) [WellFormedLayout Asm.mul_by_2q]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.mul_by_2q ra
      (fun t => InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = 2 * a.toFp ∧ res.toFpMont = 2 * a.toFpMont ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_by_2q" (L := L) := by
  refine CallSpec.cast Asm.mul_by_2q_eq.symm (CallSpec.of_label_cons fun t ⟨ha, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _ ?_ (mul_by_2_body_spec L a old lpoly ra R hlpoly t ⟨ha, hreg, by ecancel⟩)
  rintro st ⟨hpc, res, hcan, hfp, hmont, hr, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hfp, hmont, hcan, hr, hrsp, ⟨hrdi, hrbp, hdf, hzmms⟩, by ecancel⟩

theorem mul_by_2x_spec (L : Labels) [WellFormedLayout Asm.mul_by_2x]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.mul_by_2x ra
      (fun t => InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = 2 * a.toFp ∧ res.toFpMont = 2 * a.toFpMont ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_mul_by_2x" (L := L) := by
  refine CallSpec.cast Asm.mul_by_2x_eq.symm (CallSpec.of_label_cons fun t ⟨ha, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _ ?_ (mul_by_2_body_spec L a old lpoly ra R hlpoly t ⟨ha, hreg, by ecancel⟩)
  rintro st ⟨hpc, res, hcan, hfp, hmont, hr, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hfp, hmont, hcan, hr, hrsp, ⟨hrdi, hrbp, hdf, hzmms⟩, by ecancel⟩

private theorem addToBodyAdd_spec (L : Labels) [WellFormedLayout addToBodyAdd]
    (a b : Limbs6) (R_b : DataMem → Prop) :
    FragmentSpec addToBodyAdd
      (fun t => RegLimbs t.regs = a ∧ t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b)
      (fun t s => ∃ c5 : Bool,
        s.regs.r12.toBitVec = BitVec.ofNat 64 c5.toNat ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.rbp = t.regs.rbp ∧
        s.df = t.df ∧ s.zmms = t.zmms ∧ s.dmem = t.dmem ∧
        ((RegLimbs s.regs).toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ)) L := by
  rintro t ⟨hreg, hmem_b⟩
  kprologue addToBodyAdd with t
  have ha0 : r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have ha1 : r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, ?_⟩
  rename_i _vx _stx v0 st0 c0 v1 st1 c1 v2 st2 c2 v3 st3 c3 v4 st4 c4 v5 st5 c5 v6 st6
  refine ⟨c5, by dsimp only [v6, _vx]; simp, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [add_comm (a.toNat : ℤ) (b.toNat : ℤ)]
  apply add6_telescope (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (c5 := c5)
  · simpa only [RegLimbs, v0, c0, ha0, bv64_ofNat_toNat_shr0] using add64_cf_eq b.l0 a.l0
  · simpa only [RegLimbs, v1, c1, ha1, st0, bv64_ofNat_toNat_shr0] using adc64_cf_eq b.l1 a.l1 c0
  · simpa only [RegLimbs, v2, c2, ha2, st1, bv64_ofNat_toNat_shr0] using adc64_cf_eq b.l2 a.l2 c1
  · simpa only [RegLimbs, v3, c3, ha3, st2, bv64_ofNat_toNat_shr0] using adc64_cf_eq b.l3 a.l3 c2
  · simpa only [RegLimbs, v4, c4, ha4, st3, bv64_ofNat_toNat_shr0] using adc64_cf_eq b.l4 a.l4 c3
  · simpa only [RegLimbs, v5, c5, ha5, st4, bv64_ofNat_toNat_shr0] using adc64_cf_eq b.l5 a.l5 c4

private theorem add_to_body_spec (L : Labels) [l : WellFormedLayout Asm.add_toq.tail]
    (a b old : Limbs6) (lpoly ra : Int64) {R_poly R_b R_write : DataMem → Prop}
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.add_toq.tail ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
        (t.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b) ∧
        (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t s => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
        RegLimbs s.regs = res ∧
        s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧
        s.df = t.df ∧ s.zmms = t.zmms ∧
        s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) (L := L) := by
  refine CallSpec.cast add_to_body_split.symm ?_
  intro _ t ⟨ha, hb, hreg, hpoly, hmem_b, hwrite⟩
  exact CallSpec.append (L := L)
    (p₁ := addToBodyAdd) (p₂ := (subPolyFrag ++ cmovPolyFrag) ++ (store6Frag ++ retFrag))
    (Pre₁ := fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
      (t.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
      (t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b) ∧
      (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
    (Post₁ := fun t s => ∃ c5 : Bool,
      s.regs.r12.toBitVec = BitVec.ofNat 64 c5.toNat ∧
      s.regs.rdi = t.regs.rdi ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.rbp = t.regs.rbp ∧
      s.df = t.df ∧ s.zmms = t.zmms ∧ s.dmem = t.dmem ∧
      ((RegLimbs s.regs).toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ))
    (Post := fun t s => ∃ res : Limbs6,
      res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
      RegLimbs s.regs = res ∧
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
      s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧
      s.df = t.df ∧ s.zmms = t.zmms ∧
      s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
    (fun s ⟨_, _, hr, _, hmb, _⟩ => addToBodyAdd_spec L a b R_b s ⟨hr, hmb⟩)
    (reducePolyRet_spec L a b old lpoly ra R_poly R_write hlpoly ha hb)
    (fun s s₁ ⟨_, _, _, hp, _, hw⟩ ⟨c5, hr12, hrdi, hrsp, _, _, _, hdmem, hsum⟩ =>
      ⟨c5, hr12, hsum, by rw [hdmem]; exact hp, by rw [hdmem, hrsp, hrdi]; exact hw⟩)
    (fun s s₁ s₂ _ ⟨_, _, hrdi, hrsp, hrbp, hdf, hzmms, _, _⟩
        ⟨res, hcan, hfp, hmont, hreg', hrsp', hrdi', hrbp', hdf', hzmms', hm⟩ =>
      ⟨res, hcan, hfp, hmont, hreg', by rw [hrsp', hrsp], hrdi'.trans hrdi, hrbp'.trans hrbp,
        hdf'.trans hdf, hzmms'.trans hzmms, by rw [hrsp, hrdi] at hm; exact hm⟩)
    t ⟨ha, hb, hreg, hpoly, hmem_b, hwrite⟩

private theorem add_to_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.add_toq.tail)
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec p ra
      (fun t => b.Canonical ∧
        InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  refine CallSpec.cast heq.symm (CallSpec.of_label_cons fun t ⟨hb, ha, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hcan, hfp, hmont, hr, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩ =>
      ⟨hpc, res, hfp, hmont, hcan, hr, hrsp, ⟨hrdi, hrbp, hdf, hzmms⟩, by ecancel⟩)
    (add_to_body_spec L a b old lpoly ra
      (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R)
      hlpoly t ⟨ha, hb, hreg, by ecancel, by ecancel, by ecancel⟩)

private theorem add_to_inplace_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.add_toq.tail)
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec p ra
      (fun t => b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧
        InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  refine CallSpec.cast heq.symm (CallSpec.of_label_cons fun t ⟨hb, hrdi, ha, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hcan, hfp, hmont, hr, hrsp, hrdi', hrbp, hdf, hzmms, hm⟩ =>
      ⟨hpc, res, hfp, hmont, hcan, hr, hrsp, ⟨hrdi', hrbp, hdf, hzmms⟩, by ecancel⟩)
    (add_to_body_spec L a b b lpoly ra
      (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ R)
      hlpoly t ⟨ha, hb, hreg, by ecancel, by rw [← hrdi]; ecancel, by ecancel⟩)

theorem add_toq_spec (L : Labels) [WellFormedLayout Asm.add_toq]
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.add_toq ra
      (fun t => b.Canonical ∧ InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6, res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_add_toq" (L := L) :=
  add_to_callSpec L "__ecp_nistz384_add_toq" Asm.add_toq Asm.add_toq_eq a b old lpoly ra R hlpoly

theorem add_toq_inplace_spec (L : Labels) [WellFormedLayout Asm.add_toq]
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.add_toq ra
      (fun t => b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6, res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_add_toq" (L := L) :=
  add_to_inplace_callSpec L "__ecp_nistz384_add_toq" Asm.add_toq Asm.add_toq_eq a b lpoly ra R hlpoly

theorem add_tox_spec (L : Labels) [WellFormedLayout Asm.add_tox]
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.add_tox ra
      (fun t => b.Canonical ∧ InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6, res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_add_tox" (L := L) :=
  add_to_callSpec L "__ecp_nistz384_add_tox" Asm.add_tox Asm.add_tox_eq a b old lpoly ra R hlpoly

theorem add_tox_inplace_spec (L : Labels) [WellFormedLayout Asm.add_tox]
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.add_tox ra
      (fun t => b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call a (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6, res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
        InternalCC.RetAdd res (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_add_tox" (L := L) :=
  add_to_inplace_callSpec L "__ecp_nistz384_add_tox" Asm.add_tox Asm.add_tox_eq a b lpoly ra R hlpoly

private theorem reduceLoneFrag_spec (L : Labels) [WellFormedLayout reduceLoneFrag]
    (a b diff : Limbs6) (borrow1 : Bool) (llone : Int64) (R_lone : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone)
    (ha : a.Canonical) (hb : b.Canonical)
    (hdiff : (diff.toNat : ℤ) - (if borrow1 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ)) :
    FragmentSpec reduceLoneFrag
      (fun s => RegLimbs s.regs = diff ∧ s.status.cf = borrow1 ∧
        s.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone)
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        RegLimbs s'.regs = res ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.regs.rsi = s.regs.rsi ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.r13 = s.regs.r13 ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) L := by
  rintro s ⟨hreg, hcf, hlone⟩
  kprologue reduceLoneFrag with s
  have hd0 : r14.toBitVec = diff.l0 := by rw [← hreg]; rfl
  have hd1 : r15.toBitVec = diff.l1 := by rw [← hreg]; rfl
  have hd2 : r8.toBitVec  = diff.l2 := by rw [← hreg]; rfl
  have hd3 : r9.toBitVec  = diff.l3 := by rw [← hreg]; rfl
  have hd4 : r10.toBitVec = diff.l4 := by rw [← hreg]; rfl
  have hd5 : r11.toBitVec = diff.l5 := by rw [← hreg]; rfl
  have hcf' : flags.cf = borrow1 := hcf
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, ?_⟩
  rename_i m_cf m_v m_st a0 _st_a0 a1 _st_a1 a2 _st_a2 r0 st0 q0 r1 st1 q1 r2 st2 q2 r3 st3 q3 r4 st4 q4 r5 st5
  have hm : m_v = if borrow1 then 0xffffffffffffffff#64 else 0#64 := by
    simpa only [m_v, m_cf, hcf', bv64_ofNat_toNat_shr0] using sbb64_self_mask r12.toBitVec borrow1
  let res : Limbs6 := ⟨r0, r1, r2, r3, r4, r5⟩
  let maskC : Limbs6 := if borrow1 then Limbs6.LONE_mont else Limbs6.zero
  have hmaskC_nat : (maskC.toNat : ℤ) = if borrow1 then (C : ℤ) else 0 := by
    cases borrow1 <;> simp [maskC, Limbs6.LONE_mont_toNat, Limbs6.zero_toNat]
  have hsub2 : (res.toNat : ℤ) - (if st5.cf then (2 ^ 384 : ℤ) else 0) =
      (diff.toNat : ℤ) - (if borrow1 then (C : ℤ) else 0) := by
    rw [← hmaskC_nat]
    apply sub6_telescope (b0 := q0) (b1 := q1) (b2 := q2) (b3 := q3) (b4 := q4) (b5 := st5.cf)
    · have ha0' : a0 = if borrow1 then Limbs6.LONE_mont.l0 else 0#64 := by
        simpa only [a0, hm, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using mask64_and Limbs6.LONE_mont.l0 borrow1
      cases borrow1 <;> simpa only [res, r0, q0, st0, hd0, ha0', maskC, Limbs6.zero,
        Bool.false_eq_true, ↓reduceIte, bv64_ofNat_toNat_shr0] using sub64_cf_eq diff.l0 maskC.l0
    · have ha1' : a1 = if borrow1 then Limbs6.LONE_mont.l1 else 0#64 := by
        simpa only [a1, hm, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using mask64_and Limbs6.LONE_mont.l1 borrow1
      cases borrow1 <;> simpa only [res, r1, q1, st1, hd1, ha1', maskC, Limbs6.zero,
        Bool.false_eq_true, ↓reduceIte, bv64_ofNat_toNat_shr0] using sbb64_cf_eq diff.l1 maskC.l1 q0
    · have ha2' : a2 = if borrow1 then Limbs6.LONE_mont.l2 else 0#64 := by
        simpa only [a2, hm, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using mask64_and Limbs6.LONE_mont.l2 borrow1
      cases borrow1 <;> simpa only [res, r2, q2, st2, hd2, ha2', maskC, Limbs6.zero,
        Bool.false_eq_true, ↓reduceIte, bv64_ofNat_toNat_shr0] using sbb64_cf_eq diff.l2 maskC.l2 q1
    · cases borrow1 <;> simpa only [res, r3, q3, st3, hd3, maskC, Limbs6.LONE_mont, Limbs6.zero,
        Bool.false_eq_true, ↓reduceIte, bv64_ofNat_toNat_shr0] using sbb64_cf_eq diff.l3 maskC.l3 q2
    · cases borrow1 <;> simpa only [res, r4, q4, st4, hd4, maskC, Limbs6.LONE_mont, Limbs6.zero,
        Bool.false_eq_true, ↓reduceIte, bv64_ofNat_toNat_shr0] using sbb64_cf_eq diff.l4 maskC.l4 q3
    · cases borrow1 <;> simpa only [res, r5, st5, hd5, maskC, Limbs6.LONE_mont, Limbs6.zero,
        Bool.false_eq_true, ↓reduceIte, bv64_ofNat_toNat_shr0] using sbb64_cf_eq diff.l5 maskC.l5 q4
  have hspec := sub_masked_C_int ha hb diff.toNat_lt res.toNat_lt borrow1 st5.cf hdiff hsub2
  exact ⟨res, hspec.1, hspec.2, Limbs6.toFpMont_eq_sub hspec.2, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem reduceLoneRet_spec (L : Labels)
    [WellFormedLayout (reduceLoneFrag ++ (store6Frag ++ retFrag))]
    (a b old : Limbs6) (llone ra : Int64) (R_lone R_write : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone)
    (ha : a.Canonical) (hb : b.Canonical) :
    CallSpec (reduceLoneFrag ++ (store6Frag ++ retFrag)) ra
      (fun s => ((RegLimbs s.regs).toNat : ℤ) - (if s.status.cf then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ) ∧
        (s.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone) ∧
        (s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write))
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        RegLimbs s'.regs = res ∧
        s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
        s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.regs.rsi = s.regs.rsi ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.r13 = s.regs.r13 ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec res ⋆ R_write) (L := L) :=
  CallSpec.append (L := L) (p₁ := reduceLoneFrag) (p₂ := store6Frag ++ retFrag)
    (Post₁ := fun s s' => ∃ res : Limbs6,
      res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
      RegLimbs s'.regs = res ∧
      s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
      s'.regs.rsi = s.regs.rsi ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.r13 = s.regs.r13 ∧
      s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem)
    (fun s ⟨hdiff, hlone, _⟩ =>
      reduceLoneFrag_spec L a b (RegLimbs s.regs) s.status.cf llone R_lone hllone ha hb hdiff s ⟨rfl, rfl, hlone⟩)
    (store6Ret_spec L old ra R_write)
    (fun _ s₁ ⟨_, _, hw⟩ ⟨_, _, _, _, _, hrsp, _, _, _, hrdi, _, _, _, hdmem⟩ => by rwa [hdmem, hrsp, hrdi])
    (fun s s₁ s₂ _ ⟨res, hcan, hfp, hmont, hreg, hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, _⟩
        ⟨hr, hdf', hzmms', hm⟩ =>
      ⟨res, hcan, hfp, hmont, by rw [hr]; exact hreg,
        by rw [hr, Reg64s.set64, UInt64.toBitVec_ofBitVec, hrsp],
        by rw [hr]; exact hrbx, by rw [hr]; exact hrbp, by rw [hr]; exact hrsi,
        by rw [hr]; exact hrdi, by rw [hr]; exact hr13,
        hdf'.trans hdf, hzmms'.trans hzmms, by rwa [hreg, hrsp, hrdi] at hm⟩)

private theorem subFromBodySub_spec (L : Labels) [WellFormedLayout subFromBodySub]
    (a b : Limbs6) (R_b : DataMem → Prop) :
    FragmentSpec subFromBodySub
      (fun t => RegLimbs t.regs = a ∧ t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b)
      (fun t s =>
        s.regs.rsp = t.regs.rsp ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
        s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r13 = t.regs.r13 ∧
        s.df = t.df ∧ s.zmms = t.zmms ∧ s.dmem = t.dmem ∧
        ((RegLimbs s.regs).toNat : ℤ) - (if s.status.cf then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ)) L := by
  rintro t ⟨hreg, hmem_b⟩
  kprologue subFromBodySub with t
  have ha0 : r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have ha1 : r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rename_i d0 st0 b0 d1 st1 b1 d2 st2 b2 d3 st3 b3 d4 st4 b4 d5 st5
  apply sub6_telescope (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) (b5 := st5.cf)
  · simpa only [RegLimbs, d0, b0, st0, ha0, bv64_ofNat_toNat_shr0] using sub64_cf_eq a.l0 b.l0
  · simpa only [RegLimbs, d1, b1, st1, ha1, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l1 b.l1 b0
  · simpa only [RegLimbs, d2, b2, st2, ha2, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l2 b.l2 b1
  · simpa only [RegLimbs, d3, b3, st3, ha3, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l3 b.l3 b2
  · simpa only [RegLimbs, d4, b4, st4, ha4, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l4 b.l4 b3
  · simpa only [RegLimbs, d5, st5, ha5, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l5 b.l5 b4

private theorem sub_from_body_spec (L : Labels) [l : WellFormedLayout Asm.sub_fromq.tail]
    (a b old : Limbs6) (llone ra : Int64) {R_lone R_b R_write : DataMem → Prop}
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.sub_fromq.tail ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
        (t.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone) ∧
        (t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b) ∧
        (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t s => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        RegLimbs s.regs = res ∧
        s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
        s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r13 = t.regs.r13 ∧
        s.df = t.df ∧ s.zmms = t.zmms ∧
        s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) (L := L) := by
  refine CallSpec.cast sub_from_body_split.symm ?_
  intro _ t ⟨ha, hb, hreg, hlone, hmem_b, hwrite⟩
  exact CallSpec.append (L := L)
    (p₁ := subFromBodySub) (p₂ := reduceLoneFrag ++ (store6Frag ++ retFrag))
    (Pre₁ := fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
      (t.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone) ∧
      (t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b) ∧
      (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
    (Post₁ := fun t s =>
      s.regs.rsp = t.regs.rsp ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
      s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r13 = t.regs.r13 ∧
      s.df = t.df ∧ s.zmms = t.zmms ∧ s.dmem = t.dmem ∧
      ((RegLimbs s.regs).toNat : ℤ) - (if s.status.cf then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ))
    (Post := fun t s => ∃ res : Limbs6,
      res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
      RegLimbs s.regs = res ∧
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
      s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
      s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r13 = t.regs.r13 ∧
      s.df = t.df ∧ s.zmms = t.zmms ∧
      s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
    (fun s ⟨_, _, hr, _, hmb, _⟩ => subFromBodySub_spec L a b R_b s ⟨hr, hmb⟩)
    (reduceLoneRet_spec L a b old llone ra R_lone R_write hllone ha hb)
    (fun _ s₁ ⟨_, _, _, hl, _, hw⟩ ⟨hrsp, _, _, _, hrdi, _, _, _, hdmem, hdiff⟩ =>
      ⟨hdiff, by rw [hdmem]; exact hl, by rw [hdmem, hrsp, hrdi]; exact hw⟩)
    (fun _ s₁ s₂ _ ⟨hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, _, _⟩
        ⟨res, hcan, hfp, hmont, hreg', hrsp', hrbx', hrbp', hrsi', hrdi', hr13', hdf', hzmms', hm⟩ =>
      ⟨res, hcan, hfp, hmont, hreg', by rw [hrsp', hrsp], hrbx'.trans hrbx, hrbp'.trans hrbp,
        hrsi'.trans hrsi, hrdi'.trans hrdi, hr13'.trans hr13, hdf'.trans hdf, hzmms'.trans hzmms,
        by rw [hrsp, hrdi] at hm; exact hm⟩)
    t ⟨ha, hb, hreg, hlone, hmem_b, hwrite⟩

private theorem sub_from_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.sub_fromq.tail)
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec p ra
      (fun t => b.Canonical ∧ InternalCC.Call a
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  refine CallSpec.cast heq.symm (CallSpec.of_label_cons fun t ⟨hb, ha, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hcan, hfp, hmont, hr, hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, hm⟩ =>
      ⟨hpc, res, hfp, hmont, hcan, hr, hrsp, ⟨⟨hrdi, hrbp, hdf, hzmms⟩, hrbx, hrsi, hr13⟩, by ecancel⟩)
    (sub_from_body_spec L a b old llone ra
      (R_lone := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R)
      hllone t ⟨ha, hb, hreg, by ecancel, by ecancel, by ecancel⟩)

private theorem sub_from_inplace_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.sub_fromq.tail)
    (a b : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec p ra
      (fun t => b.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call a
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  refine CallSpec.cast heq.symm (CallSpec.of_label_cons fun t ⟨hb, hrdi, ha, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hcan, hfp, hmont, hr, hrsp, hrbx, hrbp, hrsi, hrdi', hr13, hdf, hzmms, hm⟩ =>
      ⟨hpc, res, hfp, hmont, hcan, hr, hrsp, ⟨⟨hrdi', hrbp, hdf, hzmms⟩, hrbx, hrsi, hr13⟩, by ecancel⟩)
    (sub_from_body_spec L a b b llone ra
      (R_lone := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ R)
      (R_write := LONE_montAt llone.toBitVec ⋆ R)
      hllone t ⟨ha, hb, hreg, by ecancel, by rw [← hrdi]; ecancel, by ecancel⟩)

theorem sub_fromq_spec (L : Labels) [WellFormedLayout Asm.sub_fromq]
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.sub_fromq ra
      (fun t => b.Canonical ∧ InternalCC.Call a
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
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
        res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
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
        res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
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
        res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_sub_fromx" (L := L) :=
  sub_from_inplace_callSpec L "__ecp_nistz384_sub_fromx" Asm.sub_fromx Asm.sub_fromx_eq a b llone ra R hllone

private theorem subBodySub_spec (L : Labels) [WellFormedLayout subBodySub]
    (a b : Limbs6) (R_a : DataMem → Prop) :
    FragmentSpec subBodySub
      (fun t => RegLimbs t.regs = b ∧ t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ R_a)
      (fun t s =>
        s.regs.rsp = t.regs.rsp ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
        s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r13 = t.regs.r13 ∧
        s.df = t.df ∧ s.zmms = t.zmms ∧ s.dmem = t.dmem ∧
        ((RegLimbs s.regs).toNat : ℤ) - (if s.status.cf then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ)) L := by
  rintro t ⟨hreg, hmem_a⟩
  kprologue subBodySub with t
  have hb0 : r14.toBitVec = b.l0 := by rw [← hreg]; rfl
  have hb1 : r15.toBitVec = b.l1 := by rw [← hreg]; rfl
  have hb2 : r8.toBitVec  = b.l2 := by rw [← hreg]; rfl
  have hb3 : r9.toBitVec  = b.l3 := by rw [← hreg]; rfl
  have hb4 : r10.toBitVec = b.l4 := by rw [← hreg]; rfl
  have hb5 : r11.toBitVec = b.l5 := by rw [← hreg]; rfl
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rename_i d0 st0 q0 d1 st1 q1 d2 st2 q2 d3 st3 q3 d4 st4 q4 d5 st5
  apply sub6_telescope (b0 := q0) (b1 := q1) (b2 := q2) (b3 := q3) (b4 := q4) (b5 := st5.cf)
  · simpa only [RegLimbs, d0, q0, st0, hb0, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using sub64_cf_eq a.l0 b.l0
  · simpa only [RegLimbs, d1, q1, st1, hb1, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l1 b.l1 q0
  · simpa only [RegLimbs, d2, q2, st2, hb2, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l2 b.l2 q1
  · simpa only [RegLimbs, d3, q3, st3, hb3, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l3 b.l3 q2
  · simpa only [RegLimbs, d4, q4, st4, hb4, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l4 b.l4 q3
  · simpa only [RegLimbs, d5, st5, hb5, BitVec.setWidth_eq, BitVec.ofNat_toNat, bv64_ofNat_toNat_shr0] using sbb64_cf_eq a.l5 b.l5 q4

private theorem sub_body_spec (L : Labels) [l : WellFormedLayout Asm.subq.tail]
    (a b old : Limbs6) (llone ra : Int64) {R_lone R_a R_write : DataMem → Prop}
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.subq.tail ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = b ∧
        (t.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone) ∧
        (t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ R_a) ∧
        (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t s => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        RegLimbs s.regs = res ∧
        s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
        s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r13 = t.regs.r13 ∧
        s.df = t.df ∧ s.zmms = t.zmms ∧
        s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) (L := L) := by
  refine CallSpec.cast sub_body_split.symm ?_
  intro _ t ⟨ha, hb, hreg, hlone, hmem_a, hwrite⟩
  exact CallSpec.append (L := L)
    (p₁ := subBodySub) (p₂ := reduceLoneFrag ++ (store6Frag ++ retFrag))
    (Pre₁ := fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = b ∧
      (t.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone) ∧
      (t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ R_a) ∧
      (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
    (Post₁ := fun t s =>
      s.regs.rsp = t.regs.rsp ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
      s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r13 = t.regs.r13 ∧
      s.df = t.df ∧ s.zmms = t.zmms ∧ s.dmem = t.dmem ∧
      ((RegLimbs s.regs).toNat : ℤ) - (if s.status.cf then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ))
    (Post := fun t s => ∃ res : Limbs6,
      res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
      RegLimbs s.regs = res ∧
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
      s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
      s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r13 = t.regs.r13 ∧
      s.df = t.df ∧ s.zmms = t.zmms ∧
      s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
    (fun s ⟨_, _, hr, _, hma, _⟩ => subBodySub_spec L a b R_a s ⟨hr, hma⟩)
    (reduceLoneRet_spec L a b old llone ra R_lone R_write hllone ha hb)
    (fun _ s₁ ⟨_, _, _, hl, _, hw⟩ ⟨hrsp, _, _, _, hrdi, _, _, _, hdmem, hdiff⟩ =>
      ⟨hdiff, by rw [hdmem]; exact hl, by rw [hdmem, hrsp, hrdi]; exact hw⟩)
    (fun _ s₁ s₂ _ ⟨hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, _, _⟩
        ⟨res, hcan, hfp, hmont, hreg', hrsp', hrbx', hrbp', hrsi', hrdi', hr13', hdf', hzmms', hm⟩ =>
      ⟨res, hcan, hfp, hmont, hreg', by rw [hrsp', hrsp], hrbx'.trans hrbx, hrbp'.trans hrbp,
        hrsi'.trans hrsi, hrdi'.trans hrdi, hr13'.trans hr13, hdf'.trans hdf, hzmms'.trans hzmms,
        by rw [hrsp, hrdi] at hm; exact hm⟩)
    t ⟨ha, hb, hreg, hlone, hmem_a, hwrite⟩

private theorem sub_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.subq.tail)
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec p ra
      (fun t => a.Canonical ∧ InternalCC.Call b
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  refine CallSpec.cast heq.symm (CallSpec.of_label_cons fun t ⟨ha, hb, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hcan, hfp, hmont, hr, hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, hm⟩ =>
      ⟨hpc, res, hfp, hmont, hcan, hr, hrsp, ⟨⟨hrdi, hrbp, hdf, hzmms⟩, hrbx, hrsi, hr13⟩, by ecancel⟩)
    (sub_body_spec L a b old llone ra
      (R_lone := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_a := RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ R)
      hllone t ⟨ha, hb, hreg, by ecancel, by ecancel, by ecancel⟩)

private theorem sub_inplace_callSpec (L : Labels) (entry : Label) (p : Program) [WellFormedLayout p]
    (heq : p = .label entry :: Asm.subq.tail)
    (a b : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec p ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rbp ∧ InternalCC.Call b
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      entry (by rw [heq]; exact Kraken.Program.mem_labels_of_getElem? (j := 0) rfl) L := by
  refine CallSpec.cast heq.symm (CallSpec.of_label_cons fun t ⟨ha, hrdi, hb, hreg, hmem⟩ => ?_)
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hcan, hfp, hmont, hr, hrsp, hrbx, hrbp, hrsi, hrdi', hr13, hdf, hzmms, hm⟩ =>
      ⟨hpc, res, hfp, hmont, hcan, hr, hrsp, ⟨⟨hrdi', hrbp, hdf, hzmms⟩, hrbx, hrsi, hr13⟩, by ecancel⟩)
    (sub_body_spec L a b a llone ra
      (R_lone := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_a := RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ R)
      (R_write := LONE_montAt llone.toBitVec ⋆ R)
      hllone t ⟨ha, hb, hreg, by ecancel, by rw [← hrdi]; ecancel, by ecancel⟩)

theorem subq_spec (L : Labels) [WellFormedLayout Asm.subq]
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : L.label? ".LONE_mont" = some llone) :
    CallSpec Asm.subq ra
      (fun t => a.Canonical ∧ InternalCC.Call b
        (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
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
        res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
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
        res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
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
        res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        InternalCC.RetSub res
          (LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "__ecp_nistz384_subx" (L := L) :=
  sub_inplace_callSpec L "__ecp_nistz384_subx" Asm.subx Asm.subx_eq a b llone ra R hllone

private theorem negPrologueFrag_spec (L : Labels) [WellFormedLayout negPrologueFrag]
    (R : DataMem → Prop) :
    FragmentSpec negPrologueFrag
      (fun t => t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ R)
      (fun t s =>
        s.regs = t.regs.set64 .rsp (t.regs.rsp.toBitVec - 8#64 - 8#64) ∧
        s.df = t.df ∧ s.zmms = t.zmms ∧
        s.dmem = Mem.storeInt
          (Mem.storeInt t.dmem (t.regs.rsp.toBitVec - 8#64) 8 t.regs.r12.toBitVec.toInt)
          (t.regs.rsp.toBitVec - 8#64 - 8#64) 8 t.regs.r13.toBitVec.toInt) L := by
  intro t hmem
  kprologue negPrologueFrag with t
  rw [reserve16_eq] at hmem
  obtain ⟨bs1, hbs1, hmem1⟩ := Owned.elim (by ecancel :
    mem =⋆ Owned 8 (rsp.toBitVec - 8#64) ⋆ (Owned 8 (rsp.toBitVec - 8#64 - 8#64) ⋆ R))
  obtain ⟨bs2, hbs2, hmem2⟩ := Owned.elim (by ecancel :
    mem =⋆ Owned 8 (rsp.toBitVec - 8#64 - 8#64) ⋆ (Eq (bs1.At (rsp.toBitVec - 8#64)) ⋆ R))
  clear hmem hmem1
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, rfl⟩
  simp (config := { zetaDelta := true }) [Reg64s.set64]

private theorem negMaskFrag_spec (L : Labels) [WellFormedLayout negMaskFrag]
    (a : Limbs6) (R_a : DataMem → Prop) :
    FragmentSpec negMaskFrag
      (fun s => s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ R_a)
      (fun s s' =>
        s'.regs.rax.toBitVec = (if (a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) != 0#64
          then 0xffffffffffffffff#64 else 0#64) ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.regs.rsi = s.regs.rsi ∧ s'.regs.rdi = s.regs.rdi ∧
        s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) L := by
  intro s hmem_a
  kprologue negMaskFrag with s
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rename_i v1 _st1 v2 _st2 v3 _st3 v4 _st4 v5 _st5 vneg stneg vcf vsbb _stsbb
  have hv5 : v5 = a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5 := by
    simp only [v5, v4, v3, v2, v1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hz : (0 : BitVec 64) = 0#64 := rfl
  simpa only [vsbb, vcf, stneg, hv5, hz, bv64_ofNat_toNat_shr0] using
    sbb64_self_mask vneg ((a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) != 0#64)

private theorem negSubAndFrag_spec (L : Labels) [WellFormedLayout negSubAndFrag]
    (a : Limbs6) (lpoly : Int64) (R_poly R_a : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) (ha : a.Canonical) :
    FragmentSpec negSubAndFrag
      (fun s =>
        s.regs.rax.toBitVec = (if (a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) != 0#64
          then 0xffffffffffffffff#64 else 0#64) ∧
        (s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (s.dmem =⋆ Limbs6At s.regs.rsi.toBitVec a ⋆ R_a))
      (fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
        s'.regs.r8.toBitVec = res.l0 ∧ s'.regs.r9.toBitVec = res.l1 ∧
        s'.regs.r10.toBitVec = res.l2 ∧ s'.regs.r11.toBitVec = res.l3 ∧
        s'.regs.r12.toBitVec = res.l4 ∧ s'.regs.r13.toBitVec = res.l5 ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.regs.rdi = s.regs.rdi ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) L := by
  rintro s ⟨hrax, hpoly, hmem_a⟩
  kprologue negSubAndFrag with s
  have hrax' : rax.toBitVec = (if (a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) != 0#64
      then 0xffffffffffffffff#64 else 0#64) := hrax
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, ?_⟩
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
    · have hff : (18446744073709551615#64 : BitVec 64) = Limbs6.Lpoly.l3 := rfl
      simpa only [diff, d3, b3, st3, hff, bv64_ofNat_toNat_shr0] using sbb64_cf_eq Limbs6.Lpoly.l3 a.l3 b2
    · have hff : (18446744073709551615#64 : BitVec 64) = Limbs6.Lpoly.l4 := rfl
      simpa only [diff, d4, b4, st4, hff, bv64_ofNat_toNat_shr0] using sbb64_cf_eq Limbs6.Lpoly.l4 a.l4 b3
    · have hff : (18446744073709551615#64 : BitVec 64) = Limbs6.Lpoly.l5 := rfl
      simpa only [diff, d5, st5, hff, bv64_ofNat_toNat_shr0] using sbb64_cf_eq Limbs6.Lpoly.l5 a.l5 b4
  have ha_lt : a.toNat < p := ha
  have hdiff_lt : diff.toNat < 2 ^ 384 := diff.toNat_lt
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
        | true => rw [hb5] at hdiff; simp only [↓reduceIte] at hdiff; have := p_lt_R; omega
      rw [hb5_f] at hdiff; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hdiff
      simp only [res, hnz_t, ↓reduceIte, h0]
      omega
  have hspec := neg_mod_p_spec ha_lt
  have hcan : res.Canonical := by rw [Limbs6.Canonical, hres_nat]; exact hspec.1
  have hfp : res.toFp = -a.toFp := by rw [Limbs6.toFp, hres_nat]; exact hspec.2
  change rax.toBitVec = if nz then 0xffffffffffffffff#64 else 0#64 at hrax'
  have hand_true : ∀ v : BitVec 64, v &&& 0xffffffffffffffff#64 = v := fun v => by
    change v &&& BitVec.allOnes 64 = v; exact BitVec.and_allOnes
  have ha0 : a0 = res.l0 := by dsimp only [a0, res]; rw [hrax']; cases nz with | false => simp [Limbs6.zero, bv64_ofNat_toNat_shr0] | true => simp only [↓reduceIte, diff, bv64_ofNat_toNat_shr0]; exact hand_true d0
  have ha1 : a1 = res.l1 := by dsimp only [a1, res]; rw [hrax']; cases nz with | false => simp [Limbs6.zero, bv64_ofNat_toNat_shr0] | true => simp only [↓reduceIte, diff, bv64_ofNat_toNat_shr0]; exact hand_true d1
  have ha2 : a2 = res.l2 := by dsimp only [a2, res]; rw [hrax']; cases nz with | false => simp [Limbs6.zero, bv64_ofNat_toNat_shr0] | true => simp only [↓reduceIte, diff, bv64_ofNat_toNat_shr0]; exact hand_true d2
  have ha3 : a3 = res.l3 := by dsimp only [a3, res]; rw [hrax']; cases nz with | false => simp [Limbs6.zero, bv64_ofNat_toNat_shr0] | true => simp only [↓reduceIte, diff, bv64_ofNat_toNat_shr0]; exact hand_true d3
  have ha4 : a4 = res.l4 := by dsimp only [a4, res]; rw [hrax']; cases nz with | false => simp [Limbs6.zero, bv64_ofNat_toNat_shr0] | true => simp only [↓reduceIte, diff, bv64_ofNat_toNat_shr0]; exact hand_true d4
  have ha5 : a5 = res.l5 := by dsimp only [a5, res]; rw [hrax']; cases nz with | false => simp [Limbs6.zero, bv64_ofNat_toNat_shr0] | true => simp only [↓reduceIte, diff, bv64_ofNat_toNat_shr0]; exact hand_true d5
  exact ⟨res, hcan, hfp, Limbs6.toFpMont_eq_neg hfp, ha0, ha1, ha2, ha3, ha4, ha5,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem negStoreFrag_spec (L : Labels) [WellFormedLayout negStoreFrag]
    (x old : Limbs6) (R : DataMem → Prop) :
    FragmentSpec negStoreFrag
      (fun s =>
        s.regs.r8.toBitVec = x.l0 ∧ s.regs.r9.toBitVec = x.l1 ∧
        s.regs.r10.toBitVec = x.l2 ∧ s.regs.r11.toBitVec = x.l3 ∧
        s.regs.r12.toBitVec = x.l4 ∧ s.regs.r13.toBitVec = x.l5 ∧
        s.dmem =⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R)
      (fun s s' =>
        s'.regs = s.regs ∧ s'.df = s.df ∧ s'.zmms = s.zmms ∧
        s'.dmem =⋆ Limbs6At s.regs.rdi.toBitVec x ⋆ R) L := by
  rintro s ⟨h0, h1, h2, h3, h4, h5, hmem⟩
  kprologue negStoreFrag with s
  dsimp only at h0 h1 h2 h3 h4 h5
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp only [h0, h1, h2, h3, h4, h5] at *
  ecancel

private theorem negEpilogueFrag_spec (L : Labels) [WellFormedLayout negEpilogueFrag]
    (v13 v12 : BitVec 64) (ra : Int64) (R : DataMem → Prop) :
    CallSpec negEpilogueFrag ra
      (fun s => s.dmem =⋆ Word64At s.regs.rsp.toBitVec v13 ⋆
        Word64At (s.regs.rsp.toBitVec + 8#64) v12 ⋆
        RetCell ra (s.regs.rsp.toBitVec + 16#64) ⋆ R)
      (fun s s' =>
        s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧
        s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.regs.r12 = UInt64.ofBitVec v12 ∧ s'.regs.r13 = UInt64.ofBitVec v13 ∧
        s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem) (L := L) := by
  intro s hmem
  kprologue negEpilogueFrag with s
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp (config := { zetaDelta := true }); bv_omega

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

private theorem neg_core_spec (L : Labels) [l : WellFormedLayout Asm.ecp_nistz384_neg]
    (a old : Limbs6) (lpoly ra : Int64) {R_poly R_a R_write : DataMem → Prop}
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.ecp_nistz384_neg ra
      (fun t => a.Canonical ∧ t.df = false ∧
        (t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
        (t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
        (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 16 t.regs.rsp.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
        SysV.Ret 16 (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) ra t st)
      "ecp_nistz384_neg" (L := L) := by
  refine CallSpec.cast neg_split.symm (CallSpec.of_label_cons fun t hpre => ?_)
  have h12 : ∀ [WellFormedLayout (negPrologueFrag ++ negMaskFrag)],
      FragmentSpec (negPrologueFrag ++ negMaskFrag)
        (fun t => a.Canonical ∧ t.df = false ∧
          (t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
          (t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
          (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 16 t.regs.rsp.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
        (fun t s =>
          s.regs.rax.toBitVec = (if (a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) != 0#64
            then 0xffffffffffffffff#64 else 0#64) ∧
          s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 - 8#64 ∧
          s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
          s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧
          s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
          s.df = t.df ∧ s.zmms = t.zmms ∧
          (s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ (Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
            Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ R_poly)) ∧
          (s.dmem =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ (Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
            Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ R_a)) ∧
          (s.dmem =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ (Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
            Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R_write))) L := by
    intro _
    refine FragmentSpec.append (L := L) (p₁ := negPrologueFrag) (p₂ := negMaskFrag)
      (Post₁ := fun t s =>
        s.regs = t.regs.set64 .rsp (t.regs.rsp.toBitVec - 8#64 - 8#64) ∧
        s.df = t.df ∧ s.zmms = t.zmms ∧
        s.dmem = Mem.storeInt
          (Mem.storeInt t.dmem (t.regs.rsp.toBitVec - 8#64) 8 t.regs.r12.toBitVec.toInt)
          (t.regs.rsp.toBitVec - 8#64 - 8#64) 8 t.regs.r13.toBitVec.toInt)
      (Pre₂ := fun s₁ => ∃ R', s₁.dmem =⋆ Limbs6At s₁.regs.rsi.toBitVec a ⋆ R')
      (Post₂ := fun s s' =>
        s'.regs.rax.toBitVec = (if (a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) != 0#64
          then 0xffffffffffffffff#64 else 0#64) ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.regs.rsi = s.regs.rsi ∧ s'.regs.rdi = s.regs.rdi ∧
        s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem)
      (fun t' ⟨_, _, _, _, hw⟩ => negPrologueFrag_spec L (RetCell ra t'.regs.rsp.toBitVec ⋆ Limbs6At t'.regs.rdi.toBitVec old ⋆ R_write) t' (by dsimp only; ecancel))
      (fun s₁ ⟨R', hma⟩ => negMaskFrag_spec L a R' s₁ hma)
      (fun t' s₁ ⟨_, _, _, hma, _⟩ ⟨hregs, _, _, hdmem⟩ =>
        ⟨Word64At (t'.regs.rsp.toBitVec - 8#64 - 8#64) t'.regs.r13.toBitVec ⋆
          Word64At (t'.regs.rsp.toBitVec - 8#64) t'.regs.r12.toBitVec ⋆ R_a,
         by rw [hdmem, hregs]; dsimp only [Reg64s.set64]
            have hpush := push2_reserve16 (v1 := t'.regs.r12.toBitVec) (v2 := t'.regs.r13.toBitVec)
              (by ecancel : t'.dmem =⋆ Reserve 16 t'.regs.rsp.toBitVec ⋆ (Limbs6At t'.regs.rsi.toBitVec a ⋆ R_a))
            exact Eq.mp (congrFun (by ac_rfl) _) hpush⟩)
      (fun t' s₁ s₂ ⟨_, _, hp, hma, hw⟩ ⟨hregs, hdf, hzmms, hdmem⟩
          ⟨hrax', hrsp', hrbx', hrbp', hrsi', hrdi', hr14', hr15', hdf', hzmms', hdmem'⟩ =>
        ⟨hrax', by rw [hrsp', hregs, Reg64s.set64, UInt64.toBitVec_ofBitVec],
          by rw [hrbx', hregs]; rfl, by rw [hrbp', hregs]; rfl,
          by rw [hrsi', hregs]; rfl, by rw [hrdi', hregs]; rfl,
          by rw [hr14', hregs]; rfl, by rw [hr15', hregs]; rfl,
          hdf'.trans hdf, hzmms'.trans hzmms,
          by rw [hdmem', hdmem]
             have hpush := push2_reserve16 (v1 := t'.regs.r12.toBitVec) (v2 := t'.regs.r13.toBitVec)
               (by ecancel : t'.dmem =⋆ Reserve 16 t'.regs.rsp.toBitVec ⋆ (LpolyAt lpoly.toBitVec ⋆ R_poly))
             exact Eq.mp (congrFun (by ac_rfl) _) hpush,
          by rw [hdmem', hdmem]
             have hpush := push2_reserve16 (v1 := t'.regs.r12.toBitVec) (v2 := t'.regs.r13.toBitVec)
               (by ecancel : t'.dmem =⋆ Reserve 16 t'.regs.rsp.toBitVec ⋆ (Limbs6At t'.regs.rsi.toBitVec a ⋆ R_a))
             exact Eq.mp (congrFun (by ac_rfl) _) hpush,
          by rw [hdmem', hdmem]
             have hpush := push2_reserve16 (v1 := t'.regs.r12.toBitVec) (v2 := t'.regs.r13.toBitVec)
               (by ecancel : t'.dmem =⋆ Reserve 16 t'.regs.rsp.toBitVec ⋆ (RetCell ra t'.regs.rsp.toBitVec ⋆ Limbs6At t'.regs.rdi.toBitVec old ⋆ R_write))
             exact Eq.mp (congrFun (by ac_rfl) _) hpush⟩)
  have h123 : ∀ [WellFormedLayout ((negPrologueFrag ++ negMaskFrag) ++ negSubAndFrag)],
      FragmentSpec ((negPrologueFrag ++ negMaskFrag) ++ negSubAndFrag)
        (fun t => a.Canonical ∧ t.df = false ∧
          (t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
          (t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a) ∧
          (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 16 t.regs.rsp.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
        (fun t s => ∃ res : Limbs6,
          res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
          s.regs.r8.toBitVec = res.l0 ∧ s.regs.r9.toBitVec = res.l1 ∧
          s.regs.r10.toBitVec = res.l2 ∧ s.regs.r11.toBitVec = res.l3 ∧
          s.regs.r12.toBitVec = res.l4 ∧ s.regs.r13.toBitVec = res.l5 ∧
          s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 - 8#64 ∧
          s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
          s.regs.rdi = t.regs.rdi ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
          s.df = t.df ∧ s.zmms = t.zmms ∧
          (s.dmem =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ (Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
            Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R_write))) L := by
    intro _
    refine FragmentSpec.append (L := L) (p₁ := negPrologueFrag ++ negMaskFrag) (p₂ := negSubAndFrag)
      (Pre₂ := fun s₁ => a.Canonical ∧
        s₁.regs.rax.toBitVec = (if (a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) != 0#64
          then 0xffffffffffffffff#64 else 0#64) ∧
        (∃ R1, s₁.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R1) ∧
        (∃ R2, s₁.dmem =⋆ Limbs6At s₁.regs.rsi.toBitVec a ⋆ R2))
      (Post₂ := fun s s' => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
        s'.regs.r8.toBitVec = res.l0 ∧ s'.regs.r9.toBitVec = res.l1 ∧
        s'.regs.r10.toBitVec = res.l2 ∧ s'.regs.r11.toBitVec = res.l3 ∧
        s'.regs.r12.toBitVec = res.l4 ∧ s'.regs.r13.toBitVec = res.l5 ∧
        s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
        s'.regs.rdi = s.regs.rdi ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
        s'.df = s.df ∧ s'.zmms = s.zmms ∧ s'.dmem = s.dmem)
      h12
      (fun s₁ ⟨ha, hrax, ⟨R1, hp⟩, ⟨R2, hma⟩⟩ => negSubAndFrag_spec L a lpoly R1 R2 hlpoly ha s₁ ⟨hrax, hp, hma⟩)
      (fun t' s₁ ⟨ha, _, _, _, _⟩ ⟨hrax, _, _, _, hrsi, _, _, _, _, _, hp, hma, _⟩ =>
        ⟨ha, hrax,
         ⟨Word64At (t'.regs.rsp.toBitVec - 8#64 - 8#64) t'.regs.r13.toBitVec ⋆
            Word64At (t'.regs.rsp.toBitVec - 8#64) t'.regs.r12.toBitVec ⋆ R_poly, hp⟩,
         ⟨Word64At (t'.regs.rsp.toBitVec - 8#64 - 8#64) t'.regs.r13.toBitVec ⋆
            Word64At (t'.regs.rsp.toBitVec - 8#64) t'.regs.r12.toBitVec ⋆ R_a, by rw [hrsi]; exact hma⟩⟩)
      (fun _ s₁ s₂ _ ⟨_, hrsp, hrbx, hrbp, _, hrdi, hr14, hr15, hdf, hzmms, _, _, hw⟩
          ⟨res, hcan, hfp, hmont, h0, h1, h2, h3, h4, h5, hrsp', hrbx', hrbp', hrdi', hr14', hr15', hdf', hzmms', hdmem'⟩ =>
        ⟨res, hcan, hfp, hmont, h0, h1, h2, h3, h4, h5, by rw [hrsp', hrsp],
          hrbx'.trans hrbx, hrbp'.trans hrbp, hrdi'.trans hrdi, hr14'.trans hr14, hr15'.trans hr15,
          hdf'.trans hdf, hzmms'.trans hzmms, by rw [hdmem']; exact hw⟩)
  let Fstore : DataMem → Prop :=
    Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
    Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R_write
  have h1234 : ∀ [WellFormedLayout (((negPrologueFrag ++ negMaskFrag) ++ negSubAndFrag) ++ negStoreFrag)],
      FragmentSpec (((negPrologueFrag ++ negMaskFrag) ++ negSubAndFrag) ++ negStoreFrag)
        (fun t' => t' = t ∧ a.Canonical ∧ t'.df = false ∧
          (t'.dmem =⋆ Reserve 16 t'.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R_poly) ∧
          (t'.dmem =⋆ Reserve 16 t'.regs.rsp.toBitVec ⋆ Limbs6At t'.regs.rsi.toBitVec a ⋆ R_a) ∧
          (t'.dmem =⋆ RetCell ra t'.regs.rsp.toBitVec ⋆ Reserve 16 t'.regs.rsp.toBitVec ⋆
            Limbs6At t'.regs.rdi.toBitVec old ⋆ R_write))
        (fun t' s => ∃ res : Limbs6,
          res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
          s.regs.rsp.toBitVec = t'.regs.rsp.toBitVec - 8#64 - 8#64 ∧
          s.regs.rbx = t'.regs.rbx ∧ s.regs.rbp = t'.regs.rbp ∧
          s.regs.rdi = t'.regs.rdi ∧ s.regs.r14 = t'.regs.r14 ∧ s.regs.r15 = t'.regs.r15 ∧
          s.df = t'.df ∧ s.zmms = t'.zmms ∧
          (s.dmem =⋆ Limbs6At t'.regs.rdi.toBitVec res ⋆ Fstore)) L := by
    intro _
    refine FragmentSpec.append (L := L)
      (p₁ := (negPrologueFrag ++ negMaskFrag) ++ negSubAndFrag) (p₂ := negStoreFrag)
      (Post₁ := fun t s => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
        s.regs.r8.toBitVec = res.l0 ∧ s.regs.r9.toBitVec = res.l1 ∧
        s.regs.r10.toBitVec = res.l2 ∧ s.regs.r11.toBitVec = res.l3 ∧
        s.regs.r12.toBitVec = res.l4 ∧ s.regs.r13.toBitVec = res.l5 ∧
        s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 - 8#64 ∧
        s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
        s.df = t.df ∧ s.zmms = t.zmms ∧
        (s.dmem =⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ (Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
          Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R_write)))
      (Pre₂ := fun s₁ => s₁.dmem =⋆ Limbs6At s₁.regs.rdi.toBitVec old ⋆ Fstore)
      (Post₂ := fun s₁ s₂ =>
        s₂.regs = s₁.regs ∧ s₂.df = s₁.df ∧ s₂.zmms = s₁.zmms ∧
        (s₂.dmem =⋆ Limbs6At s₁.regs.rdi.toBitVec
          ⟨s₁.regs.r8.toBitVec, s₁.regs.r9.toBitVec, s₁.regs.r10.toBitVec,
           s₁.regs.r11.toBitVec, s₁.regs.r12.toBitVec, s₁.regs.r13.toBitVec⟩ ⋆ Fstore))
      (fun t' ⟨_, h⟩ => h123 t' h)
      (fun s₁ h => negStoreFrag_spec L
        ⟨s₁.regs.r8.toBitVec, s₁.regs.r9.toBitVec, s₁.regs.r10.toBitVec,
         s₁.regs.r11.toBitVec, s₁.regs.r12.toBitVec, s₁.regs.r13.toBitVec⟩
        old Fstore s₁ ⟨rfl, rfl, rfl, rfl, rfl, rfl, h⟩)
      (fun t' s₁ ⟨ht', _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrdi, _, _, _, _, hw⟩ => by
        subst t'; rw [hrdi]; exact hw)
      (fun t' s₁ s₂ ⟨ht', _⟩ ⟨res, hcan, hfp, hmont, h0, h1, h2, h3, h4, h5, hrsp, hrbx, hrbp, hrdi, hr14, hr15, hdf, hzmms, _⟩
          ⟨hregs', hdf', hzmms', hm'⟩ => by
        have hres : (⟨s₁.regs.r8.toBitVec, s₁.regs.r9.toBitVec, s₁.regs.r10.toBitVec,
            s₁.regs.r11.toBitVec, s₁.regs.r12.toBitVec, s₁.regs.r13.toBitVec⟩ : Limbs6) = res := by
          cases res; simp_all
        rw [hres, hrdi] at hm'
        exact ⟨res, hcan, hfp, hmont, by rw [hregs', hrsp], by rw [hregs', hrbx], by rw [hregs', hrbp],
          by rw [hregs', hrdi], by rw [hregs', hr14], by rw [hregs', hr15],
          hdf'.trans hdf, hzmms'.trans hzmms, hm'⟩)
  exact CallSpec.append (L := L)
    (p₁ := ((negPrologueFrag ++ negMaskFrag) ++ negSubAndFrag) ++ negStoreFrag) (p₂ := negEpilogueFrag)
    (Post := fun t st => ∃ res : Limbs6,
      res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
      SysV.Ret 16 (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) ra t st)
    (Pre₂ := fun s₁ => ∃ res : Limbs6,
      s₁.dmem =⋆ Word64At s₁.regs.rsp.toBitVec t.regs.r13.toBitVec ⋆
        Word64At (s₁.regs.rsp.toBitVec + 8#64) t.regs.r12.toBitVec ⋆
        RetCell ra (s₁.regs.rsp.toBitVec + 16#64) ⋆ (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write))
    (Post₂ := fun s₁ s₂ =>
      s₂.regs.rsp.toBitVec = s₁.regs.rsp.toBitVec + 24#64 ∧
      s₂.regs.rbx = s₁.regs.rbx ∧ s₂.regs.rbp = s₁.regs.rbp ∧
      s₂.regs.r12 = t.regs.r12 ∧ s₂.regs.r13 = t.regs.r13 ∧
      s₂.regs.r14 = s₁.regs.r14 ∧ s₂.regs.r15 = s₁.regs.r15 ∧
      s₂.df = s₁.df ∧ s₂.zmms = s₁.zmms ∧ s₂.dmem = s₁.dmem)
    h1234
    (fun s₁ ⟨res, hm⟩ => eventually_weaken _ _ _ _
      (fun st ⟨hpc, hrsp', hrbx', hrbp', hr12', hr13', hr14', hr15', hdf', hzmms', hdmem'⟩ =>
        ⟨hpc, hrsp', hrbx', hrbp', by simpa using hr12', by simpa using hr13',
         hr14', hr15', hdf', hzmms', hdmem'⟩)
      (negEpilogueFrag_spec L t.regs.r13.toBitVec t.regs.r12.toBitVec ra
        (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) s₁ hm))
    (fun t' s₁ ⟨ht', _⟩ ⟨res, _, _, _, hrsp, _, _, _, _, _, _, _, hm⟩ => by
      subst t'
      refine ⟨res, ?_⟩
      have h1 : s₁.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hrsp]; bv_omega
      have h2 : s₁.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec := by rw [hrsp]; bv_omega
      rw [h1, h2, hrsp]
      dsimp only [Fstore] at hm
      exact Eq.mp (congrFun (by ac_rfl) _) hm)
    (fun t' s₁ s₂ ⟨ht', _, hdf0, _, _, _⟩ ⟨res, hcan, hfp, hmont, hrsp, hrbx, hrbp, _, hr14, hr15, hdf, hzmms, hm⟩
        ⟨hrsp', hrbx', hrbp', hr12', hr13', hr14', hr15', hdf', _, hdmem'⟩ => by
      subst t'
      refine ⟨res, hcan, hfp, hmont, by rw [hrsp', hrsp]; bv_omega,
        hdf'.trans (hdf.trans hdf0),
        ⟨hrbx'.trans hrbx, hrbp'.trans hrbp, hr12', hr13',
         hr14'.trans hr14, hr15'.trans hr15⟩, ?_⟩
      show s₂.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 16 t.regs.rsp.toBitVec ⋆ (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write))
      rw [reserve16_eq, hdmem']
      dsimp only [Fstore] at hm
      have h1' := retcell_to_owned (by ecancel : s₁.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
        (Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
         Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆
         Limbs6At t.regs.rdi.toBitVec res ⋆ R_write))
      have h2' := word64_to_owned (by ecancel : s₁.dmem =⋆
        Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
        (Owned 8 t.regs.rsp.toBitVec ⋆ Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆
         Limbs6At t.regs.rdi.toBitVec res ⋆ R_write))
      have h3' := word64_to_owned (by ecancel : s₁.dmem =⋆
        Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆
        (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ Owned 8 t.regs.rsp.toBitVec ⋆
         Limbs6At t.regs.rdi.toBitVec res ⋆ R_write))
      exact Eq.mp (congrFun (by ac_rfl) _) h3')
    t ⟨rfl, hpre⟩

theorem ecp_nistz384_neg_spec (L : Labels) [WellFormedLayout Asm.ecp_nistz384_neg]
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.ecp_nistz384_neg ra
      (fun t => a.Canonical ∧
        SysV.Call 16 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
        SysV.Ret 16 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_neg" (L := L) := by
  rintro t ⟨ha, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hcan, hfp, hmont, hrsp, hdf', hsaved, hm⟩ =>
      ⟨hpc, res, hcan, hfp, hmont, hrsp, hdf', hsaved, by ecancel⟩)
    (neg_core_spec L a old lpoly ra
      (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_a := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R)
      hlpoly t ⟨ha, hdf, by ecancel, by ecancel, by ecancel⟩)

theorem ecp_nistz384_neg_inplace_spec (L : Labels) [WellFormedLayout Asm.ecp_nistz384_neg]
    (a : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : L.label? ".Lpoly" = some lpoly) :
    CallSpec Asm.ecp_nistz384_neg ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 16 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
        SysV.Ret 16 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_neg" (L := L) := by
  rintro t ⟨ha, heq, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _
    (fun st ⟨hpc, res, hcan, hfp, hmont, hrsp, hdf', hsaved, hm⟩ =>
      ⟨hpc, res, hcan, hfp, hmont, hrsp, hdf', hsaved, by ecancel⟩)
    (neg_core_spec L a a lpoly ra
      (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_a := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ R)
      hlpoly t ⟨ha, hdf, by ecancel, by rw [← heq]; ecancel, by ecancel⟩)

end P384.FieldAddSub
