/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_check_equiv_sat
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_read_cone
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Examples.Cec.Proofs.Common.ConeGate
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# WP Soundness Proof for `cec_check_equiv_sat` (`Cec.Proofs.ConeSat.cec_check_equiv_sat`)

Proves `cec_check_equiv_sat_wp` (`Γ`-parametric `Func.wp` soundness for `cec_check_equiv_sat`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Pure `SubstInv` & `SubstOk` Preservation Helpers -/

private theorem substInv_set_target {s s' : CecCtxState} {sub : List (BitVec 32)}
    {target rwLit : BitVec 32}
    (hs : s' = { s with hints_pos := s'.hints_pos, kissat_hdr := s'.kissat_hdr,
                        kitten_ok := s'.kitten_ok, kitten_max_v := s'.kitten_max_v })
    (hinv : SubstInv s sub)
    (hnpi : s.n_pi.toNat < target.toNat) (hcur : target.toNat < s.cur.toNat)
    (hrw : (rwLit >>> 1).toNat < s.new_len.toNat) :
    SubstInv s' (sub.set target.toNat rwLit) := by
  rcases hinv with ⟨hlen, hge, hle, h0, hpis, hbd⟩
  have hnpi_eq : s'.n_pi = s.n_pi := by rw [hs]
  have hcur_eq : s'.cur = s.cur := by rw [hs]
  have horig_eq : s'.orig_len = s.orig_len := by rw [hs]
  have hnew_eq : s'.new_len = s.new_len := by rw [hs]
  have ht_len : target.toNat < sub.length := by omega
  refine ⟨by rw [List.length_set, hlen, horig_eq],
    by rw [hnpi_eq, hcur_eq]; exact hge,
    by rw [hcur_eq, horig_eq]; exact hle,
    ?_, ?_, ?_⟩
  · rw [List.getElem?_set_ne (by omega : target.toNat ≠ 0)]; exact h0
  · intro i hi1 hi2
    rw [hnpi_eq] at hi2
    rw [List.getElem?_set_ne (by omega : target.toNat ≠ i)]
    exact hpis i hi1 hi2
  · intro i hi
    rw [hcur_eq] at hi
    by_cases heq : target.toNat = i
    · subst heq
      rw [List.getElem?_set_self ht_len]
      exact ⟨rwLit, rfl, by rw [hnew_eq]; exact hrw⟩
    · rw [List.getElem?_set_ne heq]
      obtain ⟨v, hv, hvb⟩ := hbd i hi
      exact ⟨v, hv, by rw [hnew_eq]; exact hvb⟩

private theorem substOk_set_target {orig ng : Aig} {s : CecCtxState}
    {sub : List (BitVec 32)} {newW : List (BitVec 64)} {target tw rwLit : BitVec 32}
    (haig : NewAigInv s newW ng)
    (hsok : SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat)
    (hcur_le : s.cur.toNat ≤ s.orig_len.toNat) (hlen : sub.length = s.orig_len.toNat)
    (ht_lt : target.toNat < s.cur.toNat)
    (htw : sub[target.toNat]? = some tw)
    (hrw_bd : (rwLit >>> 1).toNat < s.new_len.toNat)
    (heq : ∀ ρ : Nat → Bool,
      ng.evalLit ρ (UInt32.ofBitVec tw) = ng.evalLit ρ (UInt32.ofBitVec rwLit)) :
    SubstOk orig ng ((sub.set target.toNat rwLit).map UInt32.ofBitVec).toArray s.cur.toNat := by
  have hnew_len : s.new_len.toNat = ng.A + 1 + ng.nodes.size := haig.2.2.1
  have ht_sub : target.toNat < sub.length := by omega
  have hmap_sz : ((sub.set target.toNat rwLit).map UInt32.ofBitVec).toArray.size =
      orig.A + 1 + orig.nodes.size := by
    simp only [List.size_toArray, List.length_map, List.length_set]
    simpa [List.size_toArray, List.length_map] using hsok.subst_sz
  have hget_set : ∀ n,
      ((sub.set target.toNat rwLit).map UInt32.ofBitVec).toArray.getD n 0 =
        if target.toNat = n then UInt32.ofBitVec rwLit
        else (sub.map UInt32.ofBitVec).toArray.getD n 0 := by
    intro n
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.map_set,
      List.getElem?_map]
    by_cases h : target.toNat = n
    · subst h
      rw [List.getElem?_set_self (by simp; exact ht_sub)]
      simp
    · rw [List.getElem?_set_ne h]
      simp [h]
  refine ⟨hsok.orig_wf, hsok.new_wf, hsok.atoms_eq, hsok.cur_ge, hsok.cur_le,
    hmap_sz, ?_, ?_⟩
  · intro n hn
    rw [hget_set n]
    split
    · show (rwLit >>> 1).toNat < ng.A + 1 + ng.nodes.size
      omega
    · exact hsok.subst_bd n hn
  · intro n hn ρ
    rw [hget_set n]
    split
    · next htn =>
      subst htn
      have hsub_t : (sub.map UInt32.ofBitVec).toArray.getD target.toNat 0 =
          UInt32.ofBitVec tw := by
        simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, htw]
        rfl
      rw [← heq ρ, ← hsub_t]
      exact hsok.subst_ok target.toNat ht_lt ρ
    · exact hsok.subst_ok n hn ρ

/-! ## Closed Spatial & Pure Helpers -/

private def satOuterRest (s : CecCtxState) (kOk : Bool) (kHdr : BitVec 64) (kMv : Nat)
    (newW : List (BitVec 64)) (n2l l2n cone lits : List (BitVec 32))
    (dimBs hintsBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
  array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
  array (t := i32) s.lits_buf lits ⋆ bytesMem s.dimacs_buf dimBs ⋆
  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat) kOk kHdr kMv ⋆
  bytesMem s.hints_ptr hintsBs ⋆ R

private def satReadConeRest (s : CecCtxState) (newW : List (BitVec 64))
    (sub n2l l2n lits : List (BitVec 32)) (dimBs : List UInt8)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
  array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.lits_buf lits ⋆
  bytesMem s.dimacs_buf dimBs ⋆
  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
    (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
  array (t := i32) s.subst sub ⋆ R

private theorem ces_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem sat_unpack_coneSatMem {s s' : CecCtxState} {newW : List (BitVec 64)}
    {sub n2l l2n cone lits : List (BitVec 32)} {dimBs hintsBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : s' = { s with hints_pos := s'.hints_pos, kissat_hdr := s'.kissat_hdr,
                        kitten_ok := s'.kitten_ok, kitten_max_v := s'.kitten_max_v })
    (hm : (coneSatMem s' newW n2l l2n cone lits dimBs ⋆
      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m) :
    (Eq ((toCecCtx s').toBytes.At s.work_base) ⋆ array (t := i32) s.subst sub ⋆
      satOuterRest s (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat
        newW n2l l2n cone lits dimBs hintsBs R) m := by
  unfold coneSatMem at hm; rw [cecCtxMem_eq_At] at hm
  rw [hs] at hm ⊢; unfold satOuterRest; exact ces_sep_of_eq hm (by ac_rfl)

private theorem sat_pack_coneSatMem {s s' : CecCtxState} {newW : List (BitVec 64)}
    {sub n2l l2n cone lits : List (BitVec 32)} {dimBs hintsBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : s' = { s with hints_pos := s'.hints_pos, kissat_hdr := s'.kissat_hdr,
                        kitten_ok := s'.kitten_ok, kitten_max_v := s'.kitten_max_v })
    (hm : (Eq ((toCecCtx s').toBytes.At s.work_base) ⋆ array (t := i32) s.subst sub ⋆
      satOuterRest s (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat
        newW n2l l2n cone lits dimBs hintsBs R) m) :
    (coneSatMem s' newW n2l l2n cone lits dimBs ⋆
      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m := by
  unfold coneSatMem; rw [cecCtxMem_eq_At]
  unfold satOuterRest at hm; rw [hs] at hm ⊢; exact ces_sep_of_eq hm (by ac_rfl)

private theorem sat_unpack_for_readCone {s : CecCtxState} {newW : List (BitVec 64)}
    {sub n2l l2n cone lits : List (BitVec 32)} {dimBs hintsBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (coneSatMem s newW n2l l2n cone lits dimBs ⋆
      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m) :
    (cecCtxMem s.work_base s ⋆ array (t := i32) s.cone_buf cone ⋆
      bytesMem s.hints_ptr hintsBs ⋆ satReadConeRest s newW sub n2l l2n lits dimBs R) m := by
  unfold coneSatMem at hm; unfold satReadConeRest; exact ces_sep_of_eq hm (by ac_rfl)

private theorem sat_readCone_to_outer {s s1 : CecCtxState} {newW : List (BitVec 64)}
    {sub n2l l2n cone1 lits : List (BitVec 32)} {dimBs hintsBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : { s with hints_pos := s1.hints_pos } = s1)
    (hm : (cecCtxMem s.work_base s1 ⋆ array (t := i32) s.cone_buf cone1 ⋆
      bytesMem s.hints_ptr hintsBs ⋆ satReadConeRest s newW sub n2l l2n lits dimBs R) m) :
    (Eq ((toCecCtx s1).toBytes.At s.work_base) ⋆ array (t := i32) s.subst sub ⋆
      satOuterRest s (s1.kitten_ok != 0#32) s1.kissat_hdr s1.kitten_max_v.toNat
        newW n2l l2n cone1 lits dimBs hintsBs R) m := by
  rw [cecCtxMem_eq_At] at hm
  unfold satReadConeRest at hm; unfold satOuterRest; rw [← hs] at hm ⊢
  exact ces_sep_of_eq hm (by ac_rfl)

private theorem sat_readCone_to_coneSatMem {s s1 : CecCtxState} {newW : List (BitVec 64)}
    {sub n2l l2n cone1 lits : List (BitVec 32)} {dimBs hintsBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : { s with hints_pos := s1.hints_pos } = s1)
    (hm : (cecCtxMem s.work_base s1 ⋆ array (t := i32) s.cone_buf cone1 ⋆
      bytesMem s.hints_ptr hintsBs ⋆ satReadConeRest s newW sub n2l l2n lits dimBs R) m) :
    (coneSatMem s1 newW n2l l2n cone1 lits dimBs ⋆
      array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m := by
  unfold coneSatMem; unfold satReadConeRest at hm; rw [← hs] at hm ⊢
  exact ces_sep_of_eq hm (by ac_rfl)

private theorem sat_substInv_of_hints {s s1 : CecCtxState} {sub : List (BitVec 32)}
    (hs : { s with hints_pos := s1.hints_pos } = s1) (h : SubstInv s sub) :
    SubstInv s1 sub := by
  rw [← hs]; exact h

private theorem sat_substInv_of_refute {s1 s2 : CecCtxState} {sub : List (BitVec 32)}
    (hs : s2 = { s1 with kissat_hdr := s2.kissat_hdr, kitten_ok := s2.kitten_ok,
                         kitten_max_v := s2.kitten_max_v })
    (h : SubstInv s1 sub) : SubstInv s2 sub := by
  rw [hs]; exact h

private theorem sat_coneSatBufsOk_of_hints {s s1 : CecCtxState}
    {l2n cone cone1 lits : List (BitVec 32)} {dimBs : List UInt8}
    (hs : { s with hints_pos := s1.hints_pos } = s1)
    (hcl : cone1.length = cone.length) (hb : ConeSatBufsOk s l2n cone lits dimBs) :
    ConeSatBufsOk s1 l2n cone1 lits dimBs := by
  rw [← hs]; exact ⟨hb.1, hcl.trans hb.2.1, hb.2.2⟩

private theorem sat_coneSatBufsOk_of_refute {s s1 s2 : CecCtxState}
    {l2n l2n2 cone cone1 lits lits2 : List (BitVec 32)} {dimBs dimBs2 : List UInt8}
    (hs1 : { s with hints_pos := s1.hints_pos } = s1)
    (hs2 : s2 = { s1 with kissat_hdr := s2.kissat_hdr, kitten_ok := s2.kitten_ok,
                          kitten_max_v := s2.kitten_max_v })
    (hl2n2 : l2n2.length = s1.new_cap.toNat) (hcl : cone1.length = cone.length)
    (hlits2 : lits2.length = 4) (hdim2 : dimBs2.length = s1.dimacs_cap.toNat)
    (hb : ConeSatBufsOk s l2n cone lits dimBs) :
    ConeSatBufsOk s2 l2n2 cone1 lits2 dimBs2 := by
  rw [← hs1] at hl2n2 hdim2
  rw [hs2, ← hs1]
  exact ⟨hl2n2, hcl.trans hb.2.1, hlits2, hb.2.2.2.1, hb.2.2.2.2.1, hdim2, hb.2.2.2.2.2.2⟩

private theorem sat_streamReadable_after_readCone {s s1 : CecCtxState} {nCone : BitVec 32}
    {hintsBs : List UInt8}
    (hs : { s with hints_pos := s1.hints_pos } = s1)
    (hpos : s1.hints_pos = s.hints_pos + BitVec.ofNat 64 (4 * nCone.toNat))
    (hstr : StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs)
    (hbound : s.hints_pos.toNat - s.hints_ptr.toNat + 4 * nCone.toNat ≤ hintsBs.length) :
    StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs := by
  rw [← hs]; dsimp only
  have h1 := hstr.1; have h2 := hstr.2.1; have h3 := hstr.2.2; have hlt := s.hints_end.isLt
  have hpos_to : s1.hints_pos.toNat = s.hints_pos.toNat + 4 * nCone.toNat := by
    rw [hpos, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * nCone.toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : s.hints_pos.toNat + 4 * nCone.toNat < 2 ^ 64)
  exact ⟨by omega, by omega, h3⟩

private theorem sat_gt_of_not_le {a b : BitVec 32} (h : ¬ b.toNat ≤ a.toNat) :
    a.toNat < b.toNat := Nat.lt_of_not_le h

private theorem sat_lt_of_not_le {a b : BitVec 32} (h : ¬ b.toNat ≤ a.toNat) :
    a.toNat < b.toNat := Nat.lt_of_not_le h

private theorem sat_lt_of_lt_le {a b c d : Nat} (h1 : a < b) (h2 : b ≤ c) (h3 : d = c) :
    a < d := by omega

private theorem sat_ushr1_lt {x n : BitVec 32} (h : ¬ n.toNat ≤ (x >>> 1#32).toNat) :
    (x >>> 1).toNat < n.toNat := by
  rw [BitVec.ushiftRight_eq'] at h
  exact Nat.lt_of_not_le h

private theorem sat_flags_and1_eq1 {flags : BitVec 32} (hne : ¬ (flags &&& 1#32) = 0#32) :
    (flags &&& 1#32) = 1#32 := by
  apply BitVec.eq_of_toNat_eq
  have hle : (flags &&& 1#32).toNat ≤ 1 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact Nat.and_le_right
  have hne0 : (flags &&& 1#32).toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
  change (flags &&& 1#32).toNat = 1; omega

/-! ## `cec_check_equiv_sat_wp` -/

/-- WP soundness proof for `cec_check_equiv_sat` against `cecCheckEquivSatSpec`. -/
public theorem cec_check_equiv_sat_wp (Γ : Env)
    (hSubstLit : Γ.Has "cec_subst_lit" cecSubstLitSpec)
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    (hRefute : Γ.Has "cec_cone_refute" cecConeRefuteSpec) :
    ∀ xs m Q X, cecCheckEquivSatSpec xs m Q X →
      Func.wp Γ cec_check_equiv_sat_body xs m Q X := by
  rintro ⟨cxPtr, target, refLit, flags, nCone, ⟨⟩⟩ m Q X
    ⟨s, newW, sub, n2l, l2n, cone, lits, dimBs, hintsBs, orig, ng, R,
      hcx, haig, hsub_inv, hsok, hclr, hbufs, hstr, hm, hQ⟩
  subst hcx
  have hm_at := sat_unpack_coneSatMem (s := s) (s' := s) rfl hm
  unfold Func.wp cec_check_equiv_sat_body
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hQ false s sub n2l l2n cone lits dimBs m rfl hsub_inv hsok hclr hbufs hstr hm
          (fun h => False.elim (Bool.noConfusion h))
    · tactic =>
        exact hQ false s sub n2l l2n cone lits dimBs m rfl hsub_inv hsok hclr hbufs hstr hm
          (fun h => False.elim (Bool.noConfusion h))
    · tactic =>
        have htarget_gt : s.n_pi.toNat < target.toNat :=
          sat_gt_of_not_le ‹¬ target.toNat ≤ s.n_pi.toNat›
        have htarget_lt : target.toNat < s.cur.toNat :=
          sat_lt_of_not_le ‹¬ s.cur.toNat ≤ target.toNat›
        fjoin (fun (_tickLim, ()) ml0 => ml0 = m)
        · rename_i _tickLim ml0 hml0
          symm at hml0; subst hml0
          sym =>
            fsteps_nogrp
            tactic =>
              fjoin (fun (rwLit, ()) ml =>
                (rwLit >>> 1).toNat < s.new_len.toNat ∧
                (((flags &&& 1#32) = 0#32 ∧ (refLit >>> 1).toNat < s.new_len.toNat) ∨
                 ((flags &&& 1#32) = 1#32 ∧ (refLit >>> 1).toNat < s.cur.toNat)) ∧
                ml = m)
              · rename_i rwLit ml hrw_bd hflg hml_eq
                symm at hml_eq; subst hml_eq
                have hrc_pre := sat_unpack_for_readCone hm
                clear hm hm_at
                sym =>
                  fsteps
                  tactic =>
                    refine LeanQbe.T.wp_call_of_spec _ _ (hReadCone _ _ _ _ ?_)
                    dsimp only [vals, Arg.val]
                    have hcone_le : s.new_len.toNat ≤ cone.length := by
                      rw [hbufs.2.1]; exact haig.2.2.2.1
                    refine ⟨s, hintsBs, cone, _, hstr, hcone_le, hrc_pre, ?_⟩
                    intro okRc s1 cone1 m1 hm1 hcone1_len hrc_ok hrc_fail
                    sym =>
                      fsteps
                      · tactic =>
                          obtain ⟨hpos1, hs1_eq, hread1⟩ := hrc_ok ‹okRc = true›
                          have hs1_eq' : s1 =
                              { s with hints_pos := s1.hints_pos, kissat_hdr := s1.kissat_hdr,
                                       kitten_ok := s1.kitten_ok,
                                       kitten_max_v := s1.kitten_max_v } := by
                            rw [← hs1_eq]
                          have hs1_inv : SubstInv s1 sub :=
                            sat_substInv_of_hints hs1_eq hsub_inv
                          have hs1_str : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end
                              hintsBs :=
                            sat_streamReadable_after_readCone hs1_eq hpos1 hstr hread1.2.1
                          have hs1_bufs : ConeSatBufsOk s1 l2n cone1 lits dimBs :=
                            sat_coneSatBufsOk_of_hints hs1_eq hcone1_len hbufs
                          have ht_sub : target.toNat < sub.length :=
                            sat_lt_of_lt_le htarget_lt hsub_inv.2.2.1 hsub_inv.1
                          obtain ⟨tw, htw, htw_bd⟩ :=
                            hsub_inv.2.2.2.2.2 target.toNat htarget_lt
                          have htw_get : sub[target.toNat]'ht_sub = tw :=
                            Option.some.inj (by rw [← List.getElem?_eq_getElem ht_sub, htw])
                          have hs1_wb : s1.work_base = s.work_base := by rw [← hs1_eq]
                          have hs1_sub : s1.subst = s.subst := by rw [← hs1_eq]
                          have hm1_at := sat_readCone_to_outer hs1_eq hm1
                          clear hm1
                          sym =>
                            fsteps
                            tactic =>
                              have hm1_ref : (coneSatMem s1 newW n2l l2n cone1 lits dimBs ⋆
                                  (array (t := i32) s.subst sub ⋆
                                    bytesMem s.hints_ptr hintsBs ⋆ R)) m1 := by
                                simpa only [← sep_assoc] using sat_pack_coneSatMem hs1_eq' hm1_at
                              clear hm1_at
                              refine LeanQbe.T.wp_call_of_spec _ _ (hRefute _ _ _ _ ?_)
                              dsimp only [vals, Arg.val]
                              have hs1_aig : NewAigInv s1 newW ng := by
                                rw [← hs1_eq]; exact haig
                              have hs1_clr : LocalClearInv s1.new_cap.toNat n2l := by
                                rw [← hs1_eq]; exact hclr
                              have hs1_cbv : ConeBufValid s1.n_pi.toNat s1.new_len.toNat
                                  nCone.toNat cone1 := by
                                rw [← hs1_eq]; exact hread1.2.2.1
                              refine ⟨s1, newW, n2l, l2n, cone1, lits, dimBs, ng, _,
                                hs1_wb.symm, hs1_aig, hs1_clr, hs1_bufs.1, hs1_bufs.2.2.1,
                                hs1_bufs.2.2.2.1, hs1_bufs.2.2.2.2.1, hs1_bufs.2.2.2.2.2.1,
                                hs1_bufs.2.2.2.2.2.2, hs1_cbv, hm1_ref, ?_⟩
                              intro okRef s2 n2l2 l2n2 lits2 dimBs2 m2
                                hs2_eq hclr2 hl2n2 hlits2 hdim2 hm2 href_ok
                              have hs2_eq' : s2 =
                                  { s with hints_pos := s2.hints_pos,
                                           kissat_hdr := s2.kissat_hdr,
                                           kitten_ok := s2.kitten_ok,
                                           kitten_max_v := s2.kitten_max_v } := by
                                rw [hs2_eq, ← hs1_eq]
                              have hs2_inv : SubstInv s2 sub :=
                                sat_substInv_of_refute hs2_eq hs1_inv
                              have hs2_clr : LocalClearInv s.new_cap.toNat n2l2 := by
                                rw [← hs1_eq] at hclr2; exact hclr2
                              have hs2_bufs : ConeSatBufsOk s2 l2n2 cone1 lits2 dimBs2 :=
                                sat_coneSatBufsOk_of_refute hs1_eq hs2_eq hl2n2 hcone1_len
                                  hlits2 hdim2 hbufs
                              have hs2_str :
                                  StreamReadable s2.hints_ptr s2.hints_pos s2.hints_end
                                  hintsBs := by
                                rw [hs2_eq]; exact hs1_str
                              sym =>
                                fsteps
                                · tactic =>
                                    have heq_tw := href_ok ‹okRef = true›
                                    rw [htw_get] at heq_tw
                                    have hs2_cur : s2.cur = s.cur := by rw [hs2_eq']
                                    have hs2_sub : s2.subst = s.subst := by rw [hs2_eq']
                                    have hm2_st := sat_unpack_coneSatMem hs2_eq'
                                      (by simpa only [sep_assoc] using hm2)
                                    clear hm2
                                    sym =>
                                      fsteps
                                      tactic =>
                                        rename_i m3 pk hpk _ hm3
                                        rw [hpk] at hm3
                                        have hs2_inv' :
                                            SubstInv s2 (sub.set target.toNat rwLit) :=
                                          substInv_set_target (hs := hs2_eq') hsub_inv
                                            htarget_gt htarget_lt hrw_bd
                                        have hs2_sok' : SubstOk orig ng
                                            ((sub.set target.toNat rwLit).map
                                              UInt32.ofBitVec).toArray s2.cur.toNat := by
                                          rw [hs2_cur]
                                          exact substOk_set_target haig hsok hsub_inv.2.2.1
                                            hsub_inv.1 htarget_lt htw hrw_bd heq_tw
                                        have hm3_ret :
                                            (coneSatMem s2 newW n2l2 l2n2 cone1 lits2 dimBs2 ⋆
                                            array (t := i32) s.subst
                                              (sub.set target.toNat rwLit) ⋆
                                            bytesMem s.hints_ptr hintsBs ⋆ R) m3 := by
                                          simpa only [sep_assoc] using hm3
                                        exact hQ true s2 (sub.set target.toNat rwLit) n2l2
                                          l2n2 cone1 lits2 dimBs2 m3 hs2_eq' hs2_inv' hs2_sok'
                                          hs2_clr hs2_bufs hs2_str hm3_ret
                                          (fun _ => ⟨htarget_gt, htarget_lt,
                                            by rcases hflg with ⟨hf0, h⟩ | ⟨hf1, h⟩
                                               · left; exact ⟨hf0, h⟩
                                               · right; exact ⟨hf1, h⟩,
                                            hread1.2.2.1⟩)
                                · tactic =>
                                    have hsok2 : SubstOk orig ng
                                        (sub.map UInt32.ofBitVec).toArray s2.cur.toNat := by
                                      rw [hs2_eq']; exact hsok
                                    have hm2_ret :
                                        (coneSatMem s2 newW n2l2 l2n2 cone1 lits2 dimBs2 ⋆
                                        array (t := i32) s.subst sub ⋆
                                        bytesMem s.hints_ptr hintsBs ⋆ R) m2 :=
                                      by simpa only [sep_assoc] using hm2
                                    exact hQ false s2 sub n2l2 l2n2 cone1 lits2 dimBs2 m2
                                      hs2_eq' hs2_inv hsok2 hs2_clr hs2_bufs hs2_str hm2_ret
                                      (fun h => False.elim (Bool.noConfusion h))
                      · tactic =>
                          obtain ⟨hs1_eq, hlo, hhi⟩ := hrc_fail ‹okRc = false›
                          have hs1_eq' : s1 =
                              { s with hints_pos := s1.hints_pos, kissat_hdr := s1.kissat_hdr,
                                       kitten_ok := s1.kitten_ok,
                                       kitten_max_v := s1.kitten_max_v } := by
                            rw [← hs1_eq]
                          have hs1_inv : SubstInv s1 sub :=
                            sat_substInv_of_hints hs1_eq hsub_inv
                          have hs1_sok : SubstOk orig ng
                              (sub.map UInt32.ofBitVec).toArray s1.cur.toNat := by
                            rw [← hs1_eq]; exact hsok
                          have hs1_str : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end
                              hintsBs := by
                            rw [← hs1_eq]; exact ⟨hlo, hhi, hstr.2.2⟩
                          have hs1_bufs : ConeSatBufsOk s1 l2n cone1 lits dimBs :=
                            sat_coneSatBufsOk_of_hints hs1_eq hcone1_len hbufs
                          have hm1_ret := sat_readCone_to_coneSatMem hs1_eq hm1
                          exact hQ false s1 sub n2l l2n cone1 lits dimBs m1 hs1_eq' hs1_inv
                            hs1_sok hclr hs1_bufs hs1_str hm1_ret
                            (fun h => False.elim (Bool.noConfusion h))
              · sym =>
                  fsteps
                  · tactic =>
                      exact hQ false s sub n2l l2n cone lits dimBs m rfl hsub_inv hsok hclr
                        hbufs hstr hm (fun h => False.elim (Bool.noConfusion h))
                  · tactic =>
                      have hlt : (refLit >>> 1).toNat < s.new_len.toNat :=
                        sat_ushr1_lt ‹¬ s.new_len.toNat ≤ (refLit >>> 1#32).toNat›
                      exact ⟨hlt, Or.inl ⟨‹(flags &&& 1#32) = 0#32›, hlt⟩, rfl⟩
                  · tactic =>
                      exact hQ false s sub n2l l2n cone lits dimBs m rfl hsub_inv hsok hclr
                        hbufs hstr hm (fun h => False.elim (Bool.noConfusion h))
                  · tactic =>
                      have href_cur : (refLit >>> 1).toNat < s.cur.toNat :=
                        sat_ushr1_lt ‹¬ s.cur.toNat ≤ (refLit >>> 1#32).toNat›
                      have href_sub : (refLit >>> 1).toNat < sub.length :=
                        sat_lt_of_lt_le href_cur hsub_inv.2.2.1 hsub_inv.1
                      obtain ⟨w, hw, hw_bd⟩ := hsub_inv.2.2.2.2.2 _ href_cur
                      refine LeanQbe.T.wp_call_of_spec _ _ (hSubstLit _ _ _ _ ?_)
                      dsimp only [vals, Arg.val]
                      refine ⟨sub, w,
                        Eq ((toCecCtx s).toBytes.At s.work_base) ⋆
                          satOuterRest s (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat
                            newW n2l l2n cone lits dimBs hintsBs R,
                        href_sub, hw, ces_sep_of_eq hm_at (by ac_rfl), ?_⟩
                      have hrw_nat :
                          ((w ^^^ (refLit &&& 1#32)) >>> 1).toNat < s.new_len.toNat :=
                        bv32_xor_and1_ushr1_lt hw_bd
                      have hflg1 : (flags &&& 1#32) = 1#32 :=
                        sat_flags_and1_eq1 ‹¬ (flags &&& 1#32) = 0#32›
                      dsimp only [vals, Arg.val]
                      sym =>
                        fsteps
                        tactic =>
                          refine ⟨hrw_nat, Or.inr ⟨hflg1, href_cur⟩, rfl⟩
        · sym =>
            fsteps_nogrp
            · tactic => rfl
            · tactic =>
                fjoin (fun (_t2, ()) m2 => m2 = m)
                · rename_i _t2 _m2 hm2
                  subst hm2
                  sym =>
                    fsteps
                    tactic => rfl
                · sym =>
                    fsteps_nogrp
                    · tactic => rfl
                    · tactic => rfl

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
