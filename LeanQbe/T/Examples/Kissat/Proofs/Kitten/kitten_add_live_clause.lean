/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_live_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_watch_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_propagate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Watch
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kitten_add_live_clause` (`Proofs.Kitten.kitten_add_live_clause`)

Proves `Func.wp Γ kitten_add_live_clause_body` against `kittenAddLiveClauseSpec` under
`framecalc.check true` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Compact `kittenLiveMem` View & Pointer Helpers -/

private def kittenLiveRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kittenInterleave ks.wnext ks.wblit)

private def K2LiveMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (Rfr : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
  (kittenLiveRest E kPtr ks ⋆ Rfr)))))

private theorem kittenMem_eq_live_fr (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (Rfr : Mem 64 → Prop) :
    (kittenMem E kPtr ks ⋆ Rfr) = K2LiveMem E kPtr ks Rfr := by
  unfold kittenMem K2LiveMem kittenLiveRest
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem k2_live_ptr_clOff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64
      ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat)) +
        (E.mc32 <<< (2 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have hev := kittenSub_effV_bounds hE; have hmc_b := kittenSub_maxCl_bounds hE
  have hmv := kittenSub_mv32_toNat hE; have hmc := kittenSub_mc32_toNat hE
  have hs1 : (E.mv32 >>> (1 : Nat)).toNat = E.effV / 2 := by rw [k1_bv32_lshr_1, hmv]
  have hs2 : (E.mc32 <<< (2 : Nat)).toNat = 4 * E.maxCl := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hmc]; omega
  have hm12 : ((12 : BitVec 32) * E.mv32).toNat = 12 * E.effV := by
    simp only [BitVec.toNat_mul, hmv, show (12 : BitVec 32).toNat = 12 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hov : E.oClOff = 32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl := rfl
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    hm12, hs1, hs2, show (32 : BitVec 32).toNat = 32 from rfl,
    show (4 : BitVec 64).toNat = 4 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : 32 + 12 * E.effV < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 12 * E.effV + E.effV / 2 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl) * 4 < 2 ^ 64),
    hov, Nat.mod_eq_of_lt (by omega : 4 * (32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl) < 2 ^ 64)]
  omega

private theorem k2_live_ptr_clOff_c0 (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64
      ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> OfNat.ofNat 1) +
        (E.mc32 <<< OfNat.ofNat 2)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) :=
  k2_live_ptr_clOff kPtr hE

/-! ## 2. Frame Bundle, Postcondition Bridge, & Binary-Clause Facts -/

private structure K2LiveInv (L : KittenLayout) (P : (Nat → Bool) → Prop)
    (ks0 ks : KittenState) : Prop where
  inv : KittenInv L P ks
  sync : KittenTrailSynced ks
  nv : ks.nv = ks0.nv
  tail : kittenTailEq L ks0 ks
  nassump : ks.nassump = ks0.nassump
  assump : ks.assump = ks0.assump
  neq : ks.neq = ks0.neq

private theorem K2LiveInv.setStatus {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks0 ks : KittenState} (h : K2LiveInv L P ks0 ks) (st : BitVec 32) :
    K2LiveInv L P ks0 { ks with status := st } :=
  ⟨kittenSetStatus_preserves_inv h.inv st, kittenTrailSynced_cast h.sync, h.nv,
   kittenTailEq_trans h.tail ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
   h.nassump, h.assump, h.neq⟩

private theorem K2LiveInv.setInconsStatus {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks0 ks : KittenState} (h : K2LiveInv L P ks0 ks) (hunsat : ∀ β, ¬ P β) :
    K2LiveInv L P ks0 { ks with incons := 1#32, status := 20#32 } :=
  (K2LiveInv.mk (kittenSetIncons_preserves_inv h.inv hunsat) (kittenTrailSynced_cast h.sync) h.nv
    (kittenTailEq_trans h.tail ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
    h.nassump h.assump h.neq).setStatus 20#32

private theorem K2LiveInv.ofProp {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks0 ksW ksP : KittenState} (hW : K2LiveInv L P ks0 ksW) (hinvP : KittenInv L P ksP)
    (hsyncP : KittenTrailSynced ksP) (hpp : KittenPropPreserved ksW ksP)
    (htlP : kittenTailEq L ksW ksP) : K2LiveInv L P ks0 ksP :=
  ⟨hinvP, hsyncP, hpp.nv.trans hW.nv, kittenTailEq_trans hW.tail htlP,
   hpp.nassump.trans hW.nassump, hpp.assump.trans hW.assump, hpp.neq.trans hW.neq⟩

private theorem k2_live_finish {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {avail maxV : Nat} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post []}
    (hhdr : KittenHdrOk h hp avail maxV) (hscr_len : scr.length = h.scratch_cap.toNat)
    (hQ : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      KittenAddLiveClausePost P h scr scr' →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks0 := kittenStateOfScratch L scr
    let E := kittenSubOf L ks0.max_v.toNat
    ∀ {ks' : KittenState} {m' : Mem 64},
      K2LiveInv L P ks0 ks' → ks'.max_v = E.mv32 →
      (kittenMem E (L.kPtr h.scratch_buf) ks' ⋆
        (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R))) m' →
      Q () m' := by
  intro L ks0 E ks' m' hL' hmv' hmK
  have hL : L.Valid := kittenLayoutOfCap_valid hhdr.scr_ge hhdr.scratch_cap_lt
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hinvE : KittenInv E.cap P ks' := by rw [kittenSubOf_cap]; exact hL'.inv
  have hsh' : ks'.ShapesOk E := kittenInv_shapes_at hE hinvE hmv'
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hhdr.scr_ge
  have hkb_le : L.k6Base ≤ scr.length := by
    rw [hscr_len, ← hL_scr]; unfold KittenLayout.scrLen; omega
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkb_le
  let scr' := scr.take L.k6Base ++ kittenToSlab ks'
  have hscr'_len : scr'.length = h.scratch_cap.toNat := by
    dsimp only [scr']
    rw [List.length_append, htk_len, kittenToSlab_length hE hsh', kittenSubOf_cap]
    unfold KittenLayout.scrLen at hL_scr; unfold KittenLayout.slabLen; omega
  have hpre : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [List.getElem?_append_left (by rw [htk_len]; exact hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    have hdrop_eq : (scr.take L.k6Base ++ kittenToSlab ks').drop L.k6Base = kittenToSlab ks' := by
      rw [List.drop_append_of_le_length (by rw [htk_len]; exact Nat.le_refl _)]; simp
    rw [hdrop_eq, ← kittenSubOf_cap L ks0.max_v.toNat]
    exact kittenOfSlab_toSlab hE hsh' hmv'
  have hm_arr : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' := by
    rw [k1_flip_post_sep_out] at hmK
    have hEcap : E.cap = L := kittenSubOf_cap L ks0.max_v.toNat
    rw [← kitten_append_eq_array_scratch hE (by rw [hEcap]; exact htk_len) hsh', hEcap]
    exact hmK
  exact hQ scr' m'
    ⟨hscr'_len, hpre, by rw [hof]; exact hL'.inv, by rw [hof]; exact hL'.sync,
      by rw [hof]; exact hL'.nv, by rw [hof]; exact hL'.tail, by rw [hof]; exact hL'.nassump,
      by unfold kittenAssumpLits; rw [hof, hL'.nassump, hL'.assump],
      by rw [hof]; exact hL'.neq⟩ hm_arr

private theorem k2_live_bin_facts {E : KittenSub} (hE : E.Valid) {P : (Nat → Bool) → Prop}
    {ks0 ks1 stM ks2 : KittenState} {a b : BitVec 32}
    (hstM : stM = { ks1 with
      arena := (ks1.arena.set ks1.alen.toNat a).set (ks1.alen.toNat + 1) b
      alen := ks1.alen + 2#32
      clOff := ks1.clOff.set ks1.nc.toNat ks1.alen
      clSz := ks1.clSz.set ks1.nc.toNat 2#32
      nc := ks1.nc + 1#32 })
    (hks2 : ks2 = kittenWatchStep stM ks1.nc a b) (hL1 : K2LiveInv E.cap P ks0 ks1)
    (hmv1 : ks1.max_v = E.mv32) (hlvl1 : ks1.lvl = 0#32)
    (ha_lt1 : a.toNat < 2 * ks1.nv.toNat) (hb_lt1 : b.toNat < 2 * ks1.nv.toNat)
    (hnc_lt : ks1.nc.toNat < E.maxCl) (hoff_fit : ks1.alen.toNat + 2 ≤ E.acap)
    (har_len : ((ks1.arena.set ks1.alen.toNat a).set (ks1.alen.toNat + 1) b).length = E.acap)
    (hent_ab : kittenSemEntails P [a.toNat, b.toNat]) :
    stM.ShapesOk E ∧ stM.max_v = E.mv32 ∧ stM.max_cl = E.mc32 ∧
    K2LiveInv E.cap P ks0 ks2 ∧ ks2.lvl = 0#32 ∧
    ks2.nv.toNat ≤ E.effV ∧ ks2.max_v = E.mv32 ∧ a.toNat < 2 * ks2.nv.toNat ∧
    b.toNat < 2 * ks2.nv.toNat ∧ kittenClauseLits ks2 ks1.nc.toNat = [a.toNat, b.toNat] ∧
    ks1.nc.toNat < ks2.nc.toNat := by
  have hac_b := kittenSub_acap_bounds hE; have hmc_b := kittenSub_maxCl_bounds hE
  have hsh1 := kittenInv_shapes_at hE hL1.inv hmv1
  have hcl1 := kittenInv_clauses_at hE hL1.inv hmv1
  have hsh_stM : stM.ShapesOk E := by
    rw [hstM]
    exact { hsh1 with
      clOff_len := by simp [hsh1.clOff_len]
      clSz_len := by simp [hsh1.clSz_len]
      arena_len := har_len }
  have hsub : ∀ j < 2, ([a, b][j]?.getD 0#32).toNat < 2 * ks1.nv.toNat := fun j hj => by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simpa
  have hpres := kittenAddClause_ge2_preserves hE (xs := [a, b]) (sz := 2#32)
    (ar := (ks1.arena.set ks1.alen.toNat a).set (ks1.alen.toNat + 1) b) hL1.inv hmv1 hL1.sync
    hnc_lt (by decide) (by decide) (by simp) hoff_fit har_len
    (fun j hj => by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
    (fun j hj => by
      have hj2 : j < 2 := by change j < (2#32 : BitVec 32).toNat at hj; simp at hj; exact hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [List.getElem?_set_ne (by omega), Nat.add_zero,
          List.getElem?_set_self (by rw [hsh1.arena_len]; omega)]; rfl
      · rw [List.getElem?_set_self (by simp [hsh1.arena_len]; omega)]; rfl)
    hsub (by simpa using hent_ab)
  dsimp only at hpres
  rw [← hstM, show ([a, b][0]'(by simp)) = a from rfl,
    show ([a, b][1]'(by simp)) = b from rfl, ← hks2] at hpres
  have hstM_nv : stM.nv = ks1.nv := by rw [hstM]
  have hstM_mv : stM.max_v = E.mv32 := by rw [hstM]; exact hmv1
  have hstM_mc : stM.max_cl = E.mc32 := by rw [hstM]; exact hcl1.max_cl_eq
  have hks2_mv : ks2.max_v = E.mv32 := by
    rw [hks2]; dsimp only [kittenWatchStep, kittenWatchStep0]; exact hstM_mv
  have hneq2 : ks2.neq = ks0.neq := by
    have : ks2.neq = stM.neq := by rw [hks2]; dsimp only [kittenWatchStep, kittenWatchStep0]
    rw [this, hstM]; exact hL1.neq
  have htl2 : kittenTailEq E.cap ks0 ks2 := by
    rw [hks2]
    exact kittenTailEq_trans (kittenTailEq_trans hL1.tail
        (by rw [hstM]; exact ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
      (kittenTailEq_of_watchStep ks1.nc a b (by rw [hstM_nv]; exact ha_lt1)
        (by rw [hstM_nv]; exact hb_lt1))
  have hcl_nc : kittenClauseLits ks2 ks1.nc.toNat = [a.toNat, b.toNat] := by
    have hoff : kittenClauseOff ks2 ks1.nc.toNat = ks1.alen.toNat := by
      unfold kittenClauseOff; rw [hks2]; dsimp only [kittenWatchStep, kittenWatchStep0]; rw [hstM]
      rw [List.getElem?_set_self (by rw [hsh1.clOff_len]; exact hnc_lt), Option.getD_some]
    have hsz : kittenClauseSize ks2 ks1.nc.toNat = 2 := by
      unfold kittenClauseSize; rw [hks2]; dsimp only [kittenWatchStep, kittenWatchStep0]; rw [hstM]
      rw [List.getElem?_set_self (by rw [hsh1.clSz_len]; exact hnc_lt), Option.getD_some]; rfl
    have har_eq : ks2.arena = (ks1.arena.set ks1.alen.toNat a).set (ks1.alen.toNat + 1) b := by
      rw [hks2]; dsimp only [kittenWatchStep, kittenWatchStep0]; rw [hstM]
    unfold kittenClauseLits; rw [hoff, hsz, har_eq]
    exact kitten_arena_take2 hsh1.arena_len (by omega)
  have hnc_lt2 : ks1.nc.toNat < ks2.nc.toNat := by
    have : ks2.nc = ks1.nc + 1#32 := by
      rw [hks2]; dsimp only [kittenWatchStep, kittenWatchStep0]; rw [hstM]
    rw [this]; bv_omega
  exact ⟨hsh_stM, hstM_mv, hstM_mc,
    ⟨hpres.1, hpres.2.1, hpres.2.2.2.1.trans hL1.nv, htl2,
     hpres.2.2.2.2.1.trans hL1.nassump, hpres.2.2.2.2.2.1.trans hL1.assump, hneq2⟩,
    hpres.2.2.1.trans hlvl1, (kittenInv_clauses_at hE hpres.1 hks2_mv).nv_le, hks2_mv,
    by rw [hpres.2.2.2.1]; exact ha_lt1, by rw [hpres.2.2.2.1]; exact hb_lt1, hcl_nc, hnc_lt2⟩

private theorem k2_hdr_set_st (ks : KittenState) (v : BitVec 32) {pk : List (BitVec 32)}
    (h1 : pk = (kittenHdrWords ks).set (72 / 4) v) :
    pk = kittenHdrWords { ks with status := v } := by subst h1; rfl

private theorem k2_hdr_set_inc_st (ks : KittenState) {pk1 pk2 : List (BitVec 32)}
    (h1 : pk1 = (kittenHdrWords ks).set (24 / 4) 1#32)
    (h2 : pk2 = pk1.set (72 / 4) 20#32) :
    pk2 = kittenHdrWords { ks with incons := 1#32, status := 20#32 } := by subst h2 h1; rfl

private theorem k2_hdr_set_alen_nc (ks : KittenState) (al' nc' : BitVec 32)
    {pk1 pk2 : List (BitVec 32)}
    (h1 : pk1 = (kittenHdrWords ks).set (52 / 4) al')
    (h2 : pk2 = pk1.set (4 / 4) nc') :
    pk2 = kittenHdrWords { ks with alen := al', nc := nc' } := by subst h2 h1; rfl

private theorem k2_live_hdr_cast {E : KittenSub} {kPtr : BitVec 64} {ks ks' : KittenState}
    {pk : List (BitVec 32)} {Rfr : Mem 64 → Prop} {m : Mem 64}
    (hpk : pk = kittenHdrWords ks') (hva : ks'.vals = ks.vals) (hco : ks'.clOff = ks.clOff)
    (hcs : ks'.clSz = ks.clSz) (har : ks'.arena = ks.arena)
    (hrest : kittenLiveRest E kPtr ks' = kittenLiveRest E kPtr ks)
    (hm : (array (t := i32) kPtr pk ⋆
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
      (kittenLiveRest E kPtr ks ⋆ Rfr)))))) m) :
    (kittenMem E kPtr ks' ⋆ Rfr) m := by
  rw [kittenMem_eq_live_fr]; dsimp only [K2LiveMem]
  rw [← hpk, hva, hco, hcs, har, hrest]; exact hm

private theorem k2_live_bin_cast {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {a b : BitVec 32} {pk pco pcs par1 par2 : List (BitVec 32)} {Rfr : Mem 64 → Prop} {m : Mem 64}
    (hpk : pk = kittenHdrWords { ks with alen := ks.alen + 2#32, nc := ks.nc + 1#32 })
    (hco : pco = ks.clOff.set ks.nc.toNat ks.alen)
    (hcs : pcs = ks.clSz.set ks.nc.toNat 2#32)
    (har1 : par1 = ks.arena.set ks.alen.toNat a)
    (har2 : par2 = par1.set (ks.alen + 1#32).toNat b)
    (h1_eq : (ks.alen + 1#32).toNat = ks.alen.toNat + 1)
    (hm : (array (t := i32) kPtr pk ⋆
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) pco ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) pcs ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) par2 ⋆
      (kittenLiveRest E kPtr ks ⋆ Rfr)))))) m) :
    (kittenMem E kPtr { ks with
      arena := (ks.arena.set ks.alen.toNat a).set (ks.alen.toNat + 1) b
      alen := ks.alen + 2#32
      clOff := ks.clOff.set ks.nc.toNat ks.alen
      clSz := ks.clSz.set ks.nc.toNat 2#32
      nc := ks.nc + 1#32 } ⋆ Rfr) m := by
  rw [kittenMem_eq_live_fr]; dsimp only [K2LiveMem]
  have hpk' : pk = kittenHdrWords { ks with
      arena := (ks.arena.set ks.alen.toNat a).set (ks.alen.toNat + 1) b
      alen := ks.alen + 2#32
      clOff := ks.clOff.set ks.nc.toNat ks.alen
      clSz := ks.clSz.set ks.nc.toNat 2#32
      nc := ks.nc + 1#32 } := hpk
  rw [← hpk', ← hco, ← hcs, ← h1_eq, ← har1, ← har2]; exact hm

/-! ## 3. Propagate Tail, Binary Post-Watch Helper, & `kitten_add_live_clause_wp` -/

private theorem k2_live_prop_tail {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks0 ksW : KittenState}
    {Rfr : Mem 64 → Prop} {mW : Mem 64}
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    (hE : E.Valid) (hmv0 : ks0.max_v = E.mv32) (hLW : K2LiveInv E.cap P ks0 ksW)
    (hlW : ksW.lvl = 0#32) (hmW : (kittenMem E kPtr ksW ⋆ Rfr) mW)
    (hfin : ∀ {ks' : KittenState} {m' : Mem 64},
      K2LiveInv E.cap P ks0 ks' → (kittenMem E kPtr ks' ⋆ Rfr) m' → Q () m') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _Js => Blocks.cons (fun _ => Expr.ret ()) Blocks.nil)
        (fun Js =>
          Expr.call (V := Val) (as := [i64]) (bs := [i32]) "kitten_propagate" (Arg.var kPtr, ())
            fun r =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                  args := (Arg.var r.fst, Arg.imm 4294967295, ()) } fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 6, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                Expr.store (t := i32) (Arg.imm 1) (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                  Expr.store (t := i32) (Arg.imm 20) (Arg.var p.fst) (Expr.jump Js.fst ())))
                (Expr.jump Js.fst ()))) mW := by
  refine wp_unroll_group fun _ _ => ?_
  c0_hcall hProp
  refine ⟨E, P, ksW, Rfr, ⟨hE, hLW.inv, hLW.tail.2.1.trans hmv0, hLW.sync⟩, hmW,
    fun confl ksP mP hpost hmP => ?_⟩
  dsimp only
  have hLP := hLW.ofProp hpost.inv hpost.sync hpost.pres hpost.tail
  have hmvP : ksP.max_v = E.mv32 := hLP.tail.2.1.trans hmv0
  have hshP := kittenInv_shapes_at hE hLP.inv hmvP
  have hkhP : (kittenHdrWords ksP).length = 32 := kittenHdrWords_length hshP.hdrTail_len
  rw [kittenMem_eq_hdr_tail, sep_assoc] at hmP
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcf : confl ≠ 0xFFFFFFFF#32 := by assumption
        have hcok := hpost.confl_ok hcf
        have hlP : ksP.lvl = 0#32 := hpost.pres.lvl.trans hlW
        have hunsat := kitten_conflict_unsat_lvl0 hLP.inv hlP hcok.1 hcok.2
        exact hfin (hLP.setInconsStatus hunsat) (by
          rw [kittenMem_eq_hdr_tail, sep_assoc]
          exact sep_cast ‹_› (by congr 1; congr 1; exact k2_hdr_set_inc_st ksP ‹_› ‹_›))
    · ftactic =>
        rw [← sep_assoc, ← kittenMem_eq_hdr_tail] at hmP
        exact hfin hLP hmP

private theorem k2_live_assign_step {E : KittenSub} (hE : E.Valid) {P : (Nat → Bool) → Prop}
    {kPtr : BitVec 64} {ks0 ksW : KittenState} {lit rsn : BitVec 32} {Rfr : Mem 64 → Prop}
    {mW : Mem 64} {Q : Post []} {X : XPost} {Γ : Env} {k1 : Tup Val [] → Expr Val Cont []}
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hmv0 : ks0.max_v = E.mv32) (hLW : K2LiveInv E.cap P ks0 ksW) (hlW : ksW.lvl = 0#32)
    (hlit : lit.toNat < 2 * ksW.nv.toNat) (hun : ksW.vals[lit.toNat]? = some 0#8)
    (hent : kittenSemEntails P [lit.toNat])
    (hrsn : rsn = 0xFFFFFFFF#32 ∨ (rsn.toNat < ksW.nc.toNat ∧
      lit.toNat ∈ kittenClauseLits ksW rsn.toNat ∧
      ∀ x ∈ kittenClauseLits ksW rsn.toNat, x ≠ lit.toNat →
        ∃ j < ksW.trl_end.toNat, (ksW.trl[j]?.getD 0#32).toNat = x ^^^ 1))
    (hmW : (kittenMem E kPtr ksW ⋆ Rfr) mW)
    (hk1 : ∀ {ksN : KittenState} {mN : Mem 64}, K2LiveInv E.cap P ks0 ksN → ksN.lvl = 0#32 →
      (kittenMem E kPtr ksN ⋆ Rfr) mN → wp Γ Q X (k1 ()) mN) :
    wp Γ Q X
      (Expr.call (V := Val) (as := [i64, i32, i32]) (bs := []) "kitten_assign"
        (Arg.var kPtr, Arg.var lit, Arg.var rsn, ()) k1) mW := by
  have hmvW : ksW.max_v = E.mv32 := hLW.tail.2.1.trans hmv0
  have hshW := kittenInv_shapes_at hE hLW.inv hmvW
  have hnvW_le := (kittenInv_clauses_at hE hLW.inv hmvW).nv_le
  have hte_lt := kitten_trl_end_lt_of_unassigned hshW hnvW_le hLW.inv.assign hlit (by simp [hun])
  obtain ⟨hinvN, hsyncN⟩ := kittenAssignStep_preserves_inv hE.1 hLW.inv hLW.sync hlit hun
    (fun _ => hent) (fun hpos => by rw [hlW] at hpos; simp at hpos) hrsn
  have hLN : K2LiveInv E.cap P ks0 (kittenAssignStep ksW lit rsn) :=
    ⟨hinvN, hsyncN, hLW.nv,
     kittenTailEq_trans hLW.tail (kittenTailEq_of_assignStep lit rsn hlit),
     hLW.nassump, hLW.assump, hLW.neq⟩
  c0_hcall hAssign
  exact ⟨E, ksW, Rfr, hE, hshW, hmvW, by omega, Nat.lt_of_lt_of_le hte_lt hnvW_le, hmW,
    fun mN hmN => hk1 hLN hlW hmN⟩

private theorem k2_live_bin_after_watch {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks0 ks2 : KittenState}
    {a b nc : BitVec 32} {Rfr : Mem 64 → Prop} {m2 : Mem 64}
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    (hE : E.Valid) (hmv0 : ks0.max_v = E.mv32) (hL2 : K2LiveInv E.cap P ks0 ks2)
    (hlvl2 : ks2.lvl = 0#32) (hmv2 : ks2.max_v = E.mv32)
    (ha_lt2 : a.toNat < 2 * ks2.nv.toNat) (hb_lt2 : b.toNat < 2 * ks2.nv.toNat)
    (hnc_lt2 : nc.toNat < ks2.nc.toNat)
    (hcl_nc : kittenClauseLits ks2 nc.toNat = [a.toNat, b.toNat])
    (hent_ab : kittenSemEntails P [a.toNat, b.toNat])
    (hm2 : (kittenMem E kPtr ks2 ⋆ Rfr) m2)
    (hfin : ∀ {ks' : KittenState} {m' : Mem 64},
      K2LiveInv E.cap P ks0 ks' → (kittenMem E kPtr ks' ⋆ Rfr) m' → Q () m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var a, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p.fst, ()) } fun p =>
      Expr.load i8 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var b, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p.fst, ()) } fun p =>
      Expr.load i8 (Arg.var p.fst) fun ld_1 =>
      Expr.group (sig := [[]])
        (fun _Js => Blocks.cons (fun _ =>
          Expr.group (sig := [[]])
            (fun _Js => Blocks.cons (fun _ => Expr.ret ()) Blocks.nil)
            (fun Js =>
              Expr.call (V := Val) (as := [i64]) (bs := [i32]) "kitten_propagate"
                (Arg.var kPtr, ()) fun r =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                  args := (Arg.var r.fst, Arg.imm 4294967295, ()) } fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 6, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                Expr.store (t := i32) (Arg.imm 1) (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                  Expr.store (t := i32) (Arg.imm 20) (Arg.var p.fst) (Expr.jump Js.fst ())))
                (Expr.jump Js.fst ()))) Blocks.nil)
        (fun Jp =>
          Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) } fun p =>
          Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p1 =>
          Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) } fun p =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
              args := (Arg.var p1.fst, Arg.var p.fst, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) } fun p =>
            Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_1, ()) }
              fun p1 =>
            Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) }
              fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var p1.fst, Arg.var p.fst, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 6, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
              Expr.store (t := i32) (Arg.imm 1) (Arg.var p.fst)
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                Expr.store (t := i32) (Arg.imm 20) (Arg.var p.fst) (Expr.ret ())))
              (Expr.group (sig := [[]])
                (fun _Jq => Blocks.cons (fun _ => Expr.jump Jp.fst ()) Blocks.nil)
                (fun Jq =>
                  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                    fun p =>
                  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_1, ()) }
                    fun p1 =>
                  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) }
                    fun p =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var p1.fst, Arg.var p.fst, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.call (V := Val) (as := [i64, i32, i32]) (bs := []) "kitten_assign"
                      (Arg.var kPtr, Arg.var b, Arg.var nc, ()) fun _ => Expr.jump Jq.fst ())
                    (Expr.jump Jq.fst ()))))
            (Expr.group (sig := [[]])
              (fun _Jq => Blocks.cons (fun _ => Expr.jump Jp.fst ()) Blocks.nil)
              (fun Jq =>
                Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) }
                  fun p =>
                Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_1, ()) }
                  fun p1 =>
                Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) }
                  fun p =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var p1.fst, Arg.var p.fst, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                    fun p =>
                  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) }
                    fun p1 =>
                  Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) }
                    fun p =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var p1.fst, Arg.var p.fst, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.call (V := Val) (as := [i64, i32, i32]) (bs := []) "kitten_assign"
                      (Arg.var kPtr, Arg.var a, Arg.var nc, ()) fun _ => Expr.jump Jq.fst ())
                    (Expr.jump Jq.fst ()))
                  (Expr.jump Jq.fst ()))))) m2 := by
  have hsh2 := kittenInv_shapes_at hE hL2.inv hmv2
  have hnv2 := (kittenInv_clauses_at hE hL2.inv hmv2).nv_le
  have hkh2 : (kittenHdrWords ks2).length = 32 := kittenHdrWords_length hsh2.hdrTail_len
  have ha_vl2 : a.toNat < ks2.vals.length := by rw [hsh2.vals_len]; omega
  have hb_vl2 : b.toNat < ks2.vals.length := by rw [hsh2.vals_len]; omega
  have hmL2 : K2LiveMem E kPtr ks2 Rfr m2 :=
    Eq.mp (congrFun (kittenMem_eq_live_fr E kPtr ks2 Rfr) m2) hm2
  dsimp only [K2LiveMem] at hmL2
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_unroll_group fun Jp hJp => ?_
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hfals_a : ks2.vals[a.toNat]? = some 2#8 := by
              rw [List.getElem?_eq_getElem ha_vl2]
              exact congrArg some (k1_u8_of_sw32 (by decide) ‹_›)
            have hfals_b : ks2.vals[b.toNat]? = some 2#8 := by
              rw [List.getElem?_eq_getElem hb_vl2]
              exact congrArg some (k1_u8_of_sw32 (by decide) ‹_›)
            have hent_na := (kitten_falsified_lvl0_entails hL2.inv hlvl2 ha_lt2 hfals_a).2
            have hent_nb := (kitten_falsified_lvl0_entails hL2.inv hlvl2 hb_lt2 hfals_b).2
            have hunsat : ∀ β, ¬ P β :=
              kittenSemEntails_unsat_of_falsified hent_ab fun x hx => by
                simp at hx; rcases hx with rfl | rfl <;> assumption
            have hpk := k2_hdr_set_inc_st ks2 ‹_› ‹_›
            exact hfin (hL2.setInconsStatus hunsat)
              (k2_live_hdr_cast hpk rfl rfl rfl rfl rfl ‹_›)
        · ftactic =>
            have hfals_a : ks2.vals[a.toNat]? = some 2#8 := by
              rw [List.getElem?_eq_getElem ha_vl2]
              exact congrArg some (k1_u8_of_sw32 (by decide) ‹_›)
            obtain ⟨⟨ja, hja, hja_eq⟩, hent_na⟩ :=
              kitten_falsified_lvl0_entails hL2.inv hlvl2 ha_lt2 hfals_a
            refine wp_unroll_group fun Jq hJq => ?_
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hun_b : ks2.vals[b.toNat]? = some 0#8 := by
                    rw [List.getElem?_eq_getElem hb_vl2]
                    exact congrArg some (k1_u8_of_sw32 (by decide) ‹_›)
                  have hent_b : kittenSemEntails P [b.toNat] :=
                    kittenSemEntails_unit_of_falsified hent_ab fun x hx hne => by
                      simp at hx; rcases hx with rfl | rfl
                      · exact hent_na
                      · exact absurd rfl hne
                  exact k2_live_assign_step hE hAssign hmv0 hL2 hlvl2 hb_lt2 hun_b hent_b
                    (Or.inr ⟨hnc_lt2, by rw [hcl_nc]; simp, fun x hx hne => by
                      rw [hcl_nc] at hx; simp at hx; rcases hx with rfl | rfl
                      · exact ⟨ja, hja, hja_eq⟩
                      · exact absurd rfl hne⟩) hm2 fun hLN hlN hmN => by
                    refine head_wp_jump rfl rfl (hJq () _ ?_); rw [Blocks.get_here]
                    refine head_wp_jump rfl rfl (hJp () _ ?_); rw [Blocks.get_here]
                    exact k2_live_prop_tail hProp hE hmv0 hLN hlN hmN hfin
              · ftactic =>
                  rw [Blocks.get_here]
                  exact k2_live_prop_tail hProp hE hmv0 hL2 hlvl2 hm2 hfin
        · ftactic =>
            refine wp_unroll_group fun Jq hJq => ?_
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hfals_b : ks2.vals[b.toNat]? = some 2#8 := by
                    rw [List.getElem?_eq_getElem hb_vl2]
                    exact congrArg some (k1_u8_of_sw32 (by decide) ‹_›)
                  have hun_a : ks2.vals[a.toNat]? = some 0#8 := by
                    rw [List.getElem?_eq_getElem ha_vl2]
                    exact congrArg some (k1_u8_of_sw32 (by decide) ‹_›)
                  obtain ⟨⟨jb, hjb, hjb_eq⟩, hent_nb⟩ :=
                    kitten_falsified_lvl0_entails hL2.inv hlvl2 hb_lt2 hfals_b
                  have hent_a : kittenSemEntails P [a.toNat] :=
                    kittenSemEntails_unit_of_falsified hent_ab fun x hx hne => by
                      simp at hx; rcases hx with rfl | rfl
                      · exact absurd rfl hne
                      · exact hent_nb
                  exact k2_live_assign_step hE hAssign hmv0 hL2 hlvl2 ha_lt2 hun_a hent_a
                    (Or.inr ⟨hnc_lt2, by rw [hcl_nc]; simp, fun x hx hne => by
                      rw [hcl_nc] at hx; simp at hx; rcases hx with rfl | rfl
                      · exact absurd rfl hne
                      · exact ⟨jb, hjb, hjb_eq⟩⟩) hm2 fun hLN hlN hmN => by
                    refine head_wp_jump rfl rfl (hJq () _ ?_); rw [Blocks.get_here]
                    refine head_wp_jump rfl rfl (hJp () _ ?_); rw [Blocks.get_here]
                    exact k2_live_prop_tail hProp hE hmv0 hLN hlN hmN hfin
              · ftactic =>
                  rw [Blocks.get_here]
                  exact k2_live_prop_tail hProp hE hmv0 hL2 hlvl2 hm2 hfin
              · ftactic =>
                  rw [Blocks.get_here]
                  exact k2_live_prop_tail hProp hE hmv0 hL2 hlvl2 hm2 hfin

/-- FrameCalc `Func.wp` proof for `kitten_add_live_clause`. -/
public theorem kitten_add_live_clause_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec) :
    ∀ args m Q X, kittenAddLiveClauseSpec args m Q X →
      Func.wp Γ kitten_add_live_clause_body args m Q X := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X
    ⟨P, h, avail, maxV, scr, R, ⟨hhdr, hscr_len, hinv0, ha_lt, hb_unit, hb_bin⟩, hm, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks0 := kittenStateOfScratch L scr
  let E := kittenSubOf L ks0.max_v.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hhdr.scr_ge hhdr.scratch_cap_lt
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hEcap : E.cap = L := kittenSubOf_cap L ks0.max_v.toNat
  have hev := kittenSub_effV_bounds hE; have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hinvE0 : KittenInv E.cap P ks0 := by rwa [hEcap]
  have hsh0 : ks0.ShapesOk E := hinv0.shapes
  have hcl0 : KittenClausesOk E P ks0 := hinv0.clauses
  have hmv0 : ks0.max_v = E.mv32 := hcl0.max_v_eq
  have hmc0 : ks0.max_cl = E.mc32 := hcl0.max_cl_eq
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hhdr.scr_ge
  have hscr_len' : scr.length = L.scrLen := hscr_len.trans hL_scr.symm
  let kPtr := L.kPtr h.scratch_buf
  let Rfr := array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R)
  have hfin : ∀ {ks' : KittenState} {m' : Mem 64},
      K2LiveInv E.cap P ks0 ks' → (kittenMem E kPtr ks' ⋆ Rfr) m' → Q () m' := by
    intro ks' m' h' hm'
    have hL' : K2LiveInv L P ks0 ks' := by rw [← hEcap]; exact h'
    exact k2_live_finish hhdr hscr_len hQ hL' (h'.tail.2.1.trans hmv0) hm'
  have hmv32_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    kittenHdr_mv32_eq hhdr.scr_ge
  unfold Func.wp kitten_add_live_clause_body
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        · ftactic =>
            exfalso
            have h0 : BitVec.setWidth 32
                (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) = 0#32 := by assumption
            rw [hmv32_eq] at h0
            have h0' := congrArg BitVec.toNat h0
            rw [kittenLayout_mv32_toNat hL, show (0#32 : BitVec 32).toNat = 0 from rfl] at h0'
            have := hL.1; omega
        · ftactic =>
            rw [hmv32_eq]; dsimp only
            rw [k1_flip_kPtr_eq_c0 L hL h.scratch_buf]
            have hm0 : (kittenMem E kPtr ks0 ⋆ Rfr) m := by
              rw [array_scratch_eq_kitten hL hscr_len'] at hm
              exact Eq.mp (congrFun (k1_flip_post_sep_in (Eq (h.At hp))
                (array (t := i32) h.scratch_buf (scr.take L.k6Base))
                (kittenMem E kPtr ks0) R) m) hm
            clear hm
            have hkh0 : (kittenHdrWords ks0).length = 32 := kittenHdrWords_length hsh0.hdrTail_len
            rw [kittenMem_eq_hdr_tail, sep_assoc] at hm0
            sym =>
              fsteps_nogrp
              ftactic =>
                have hmv0' : (kittenHdrWords ks0)[84 / 4]'(by omega) = E.mv32 := hmv0
                have hmc0' : (kittenHdrWords ks0)[92 / 4]'(by omega) = E.mc32 := hmc0
                simp only [hmv0', hmc0']
                refine wp_join_state0 (α := KittenState)
                  (fun ks1 m1 => K2LiveInv E.cap P ks0 ks1 ∧ ks1.lvl = 0#32 ∧
                    (kittenMem E kPtr ks1 ⋆ Rfr) m1) ?_ ?_
                · intro _J0 ks1 m1 ⟨hL1, hlvl1, hm1⟩
                  have hmv1 : ks1.max_v = E.mv32 := hL1.tail.2.1.trans hmv0
                  have hsh1 := kittenInv_shapes_at hE hL1.inv hmv1
                  have hcl1 := kittenInv_clauses_at hE hL1.inv hmv1
                  have hkh1 : (kittenHdrWords ks1).length = 32 :=
                    kittenHdrWords_length hsh1.hdrTail_len
                  have hnv1 := hcl1.nv_le
                  have ha_lt1 : a.toNat < 2 * ks1.nv.toNat := by rw [hL1.nv]; exact ha_lt
                  have ha_vl1 : a.toNat < ks1.vals.length := by rw [hsh1.vals_len]; omega
                  have hmL1 : K2LiveMem E kPtr ks1 Rfr m1 :=
                    Eq.mp (congrFun (kittenMem_eq_live_fr E kPtr ks1 Rfr) m1) hm1
                  dsimp only [K2LiveMem] at hmL1
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hpk := k2_hdr_set_st ks1 20#32 ‹_›
                        exact hfin (hL1.setStatus 20#32)
                          (k2_live_hdr_cast hpk rfl rfl rfl rfl rfl ‹_›)
                    · ftactic =>
                        rw [k1_ptr_vals kPtr hE]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hb_ff : b = 0xFFFFFFFF#32 := by assumption
                              have hent_a := hb_unit hb_ff
                              have hva2 : ks1.vals[a.toNat]? = some 2#8 := by
                                rw [List.getElem?_eq_getElem ha_vl1]
                                exact congrArg some (k1_u8_of_sw32 (by decide) ‹_›)
                              have hunsat : ∀ β, ¬ P β :=
                                kittenSemEntails_unsat_of_falsified hent_a fun x hx => by
                                  simp at hx; subst hx
                                  exact (kitten_falsified_lvl0_entails hL1.inv hlvl1 ha_lt1 hva2).2
                              have hpk := k2_hdr_set_inc_st ks1 ‹_› ‹_›
                              exact hfin (hL1.setInconsStatus hunsat)
                                (k2_live_hdr_cast hpk rfl rfl rfl rfl rfl ‹_›)
                          · ftactic =>
                              have hb_ff : b = 0xFFFFFFFF#32 := by assumption
                              have hent_a := hb_unit hb_ff
                              refine wp_unroll_group fun Jp hJp => ?_
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hun0 : ks1.vals[a.toNat]? = some 0#8 := by
                                      rw [List.getElem?_eq_getElem ha_vl1]
                                      exact congrArg some (k1_u8_of_sw32 (by decide) ‹_›)
                                    exact k2_live_assign_step hE hAssign hmv0 hL1 hlvl1 ha_lt1 hun0
                                      hent_a (Or.inl rfl) hm1 fun hLN hlN hmN => by
                                        refine head_wp_jump rfl rfl (hJp () _ ?_)
                                        rw [Blocks.get_here]
                                        exact k2_live_prop_tail hProp hE hmv0 hLN hlN hmN hfin
                                · ftactic =>
                                    rw [Blocks.get_here]
                                    exact k2_live_prop_tail hProp hE hmv0 hL1 hlvl1 hm1 hfin
                    · ftactic => exact hfin hL1 hm1
                    · ftactic => exact hfin hL1 hm1
                    · ftactic =>
                        have hb_ne : b ≠ 0xFFFFFFFF#32 := by assumption
                        obtain ⟨hb_lt0, hent_ab⟩ := hb_bin hb_ne
                        have hb_lt1 : b.toNat < 2 * ks1.nv.toNat := by
                          rw [hL1.nv]; exact hb_lt0
                        have hca1 : ks1.acap.toNat = E.acap := by
                          unfold dimacsBound at hac_b
                          rw [hcl1.acap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        have hnc_lt : ks1.nc.toNat < E.maxCl := by
                          have hnl : ¬ ks1.nc ≥ E.mc32 := by assumption
                          have hmc_to := kittenSub_mc32_toNat hE
                          bv_omega
                        have hal_ks : ks1.alen.toNat ≤ ks1.acap.toNat := by
                          rw [hca1]; exact hcl1.alen_le
                        have hcap_lt : ks1.acap.toNat < 2 ^ 28 := by
                          rw [hca1]; unfold dimacsBound at hac_b; omega
                        have hoff_fit : ks1.alen.toNat + 2 ≤ E.acap := by
                          have hnot : ¬ ks1.alen + 2#32 > ks1.acap := by assumption
                          rw [← hca1]; bv_omega
                        have h1_eq : (ks1.alen + 1#32).toNat = ks1.alen.toNat + 1 := by
                          unfold dimacsBound at hac_b; bv_omega
                        have hnc_off_len : ks1.nc.toNat < ks1.clOff.length := by
                          rw [hsh1.clOff_len]; exact hnc_lt
                        have hnc_sz_len : ks1.nc.toNat < ks1.clSz.length := by
                          rw [hsh1.clSz_len]; exact hnc_lt
                        have hal0_len : ks1.alen.toNat < ks1.arena.length := by
                          rw [hsh1.arena_len]; omega
                        have hal1_len : (ks1.alen + 1#32).toNat < ks1.arena.length := by
                          rw [hsh1.arena_len, h1_eq]; omega
                        have hhdr_nc : (kittenHdrWords ks1)[4 / 4]'(by omega) = ks1.nc := rfl
                        have hhdr_al : (kittenHdrWords ks1)[52 / 4]'(by omega) = ks1.alen := rfl
                        have har_len :
                            ((ks1.arena.set ks1.alen.toNat a).set
                              (ks1.alen.toNat + 1) b).length = E.acap := by
                          simp [hsh1.arena_len]
                        let stM : KittenState :=
                          { ks1 with
                            arena := (ks1.arena.set ks1.alen.toNat a).set
                              (ks1.alen.toNat + 1) b
                            alen := ks1.alen + 2#32
                            clOff := ks1.clOff.set ks1.nc.toNat ks1.alen
                            clSz := ks1.clSz.set ks1.nc.toNat 2#32
                            nc := ks1.nc + 1#32 }
                        let ks2 := kittenWatchStep stM ks1.nc a b
                        obtain ⟨hsh_stM, hmv_stM, hmc_stM, hL2, hlvl2, hnv2, hmv2, ha_lt2,
                          hb_lt2, hcl_nc, hnc_lt2⟩ :=
                          k2_live_bin_facts hE rfl rfl hL1 hmv1 hlvl1 ha_lt1 hb_lt1 hnc_lt
                            hoff_fit har_len hent_ab
                        simp only [hhdr_nc, hhdr_al]
                        rw [k1_ptr_vals kPtr hE, k2_live_ptr_clOff_c0 kPtr hE,
                          k1_ptr_clsz_step kPtr hE, k1_ptr_arena_step kPtr hE]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            c0_hcall hWatch
                            refine ⟨E, stM, Rfr, hE, hsh_stM, hmv_stM, hmc_stM, hnc_lt,
                              by omega, by omega, ?_, fun m2 hm2 => ?_⟩
                            · have hpk := k2_hdr_set_alen_nc ks1 (ks1.alen + 2#32) (ks1.nc + 1#32)
                                ‹_› ‹_›
                              exact k2_live_bin_cast hpk ‹_› ‹_› ‹_› ‹_› h1_eq ‹_›
                            · dsimp only
                              exact k2_live_bin_after_watch hAssign hProp hE hmv0 hL2 hlvl2 hmv2
                                ha_lt2 hb_lt2 hnc_lt2 hcl_nc hent_ab hm2 hfin
                · intro _J0 hJ0
                  have hm0' : (kittenMem E kPtr ks0 ⋆ Rfr) m := by
                    rwa [kittenMem_eq_hdr_tail, sep_assoc]
                  refine wp_join0 (fun m1 => m1 = m) ?_ ?_
                  · intro _J1 m1 hm1_eq; subst hm1_eq
                    rw [Blocks.get_here]
                    c0_hcall hBt
                    refine ⟨E, P, ks0, Rfr, ⟨hE, hinvE0, hmv0, Or.inl rfl⟩, hm0',
                      fun ks1 m1 hpost hm1 => ?_⟩
                    dsimp only
                    have hmv1 : ks1.max_v = E.mv32 := hpost.tail.2.1.trans hmv0
                    have hsh1 := kittenInv_shapes_at hE hpost.inv hmv1
                    have hkh1 : (kittenHdrWords ks1).length = 32 :=
                      kittenHdrWords_length hsh1.hdrTail_len
                    rw [kittenMem_eq_hdr_tail, sep_assoc] at hm1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hL1 : K2LiveInv E.cap P ks0 { ks1 with status := 0#32 } :=
                          (K2LiveInv.mk hpost.inv hpost.sync hpost.pres.nv hpost.tail
                            hpost.pres.nassump hpost.pres.assump hpost.pres.neq).setStatus 0#32
                        exact hJ0 { ks1 with status := 0#32 } _ ⟨hL1, hpost.lvl_eq, by
                          rw [kittenMem_eq_hdr_tail, sep_assoc]
                          exact sep_cast ‹_› (by congr 1; congr 1)⟩
                  · intro _J1 hJ1
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact rfl
                      · ftactic => exact rfl
                      · ftactic =>
                          have hlvl0 : ks0.lvl = 0#32 := by assumption
                          exact hJ0 ks0 m
                            ⟨⟨hinvE0, kitten_trailSynced_of_lvl0 hinvE0 hlvl0, rfl,
                              kittenTailEq_refl E.cap ks0, rfl, rfl, rfl⟩, hlvl0, hm0'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
