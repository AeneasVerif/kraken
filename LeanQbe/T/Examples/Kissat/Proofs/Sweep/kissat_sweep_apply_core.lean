/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_apply_core
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Soundness of `kissat_sweep_apply_core` (`Proofs.Sweep.kissat_sweep_apply_core`)

Proves `kissat_sweep_apply_core_wp` against `sweepApplyCoreSpec`:
1. Unpacks `vs.scratch_buf` once into read-only Kitten header / `cl_off` / `cl_sz` / `arena` and
   `k_ext` arrays, keeping `ArrSet h' assignUnitArrs vs'` intact across the outer core-CID loop.
2. Uses `hinv.clauses.cl_wf` + `ConeModelSet` projection to prove that every Kitten clause `cid`
   in the core translates to a clause semantically entailed by `cnfOfClauses F_cur`.
3. Discharges empty-clause conflicts (`n_zero = 0`) via `SweepCoreInvW.witness.ext_sound` and
   level-0 units (`n_zero = 1`) via `kissat_assign_unit` (`assignUnitSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

/-! ## 1. Pure Semantic & Memory Helpers -/

private theorem applyCore_sepL_append :
    ∀ (xs ys : List (Mem 64 → Prop)),
      ArrSet.sepL (xs ++ ys) = (ArrSet.sepL xs ⋆ ArrSet.sepL ys)
  | [], ys => by simp [ArrSet.sepL, emp_sep]
  | x :: xs, ys => by
      simp only [List.cons_append, ArrSet.sepL, applyCore_sepL_append xs ys, sep_assoc]

private theorem applyCore_arr_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepApplyCoreArrs vs =
      (ArrSet h assignUnitArrs vs ⋆ array (t := i32) h.scratch_buf vs.scratch_buf) := by
  unfold sweepApplyCoreArrs ArrSet
  rw [List.map_append, applyCore_sepL_append]
  change (ArrSet h assignUnitArrs vs ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ emp)) = _
  rw [sep_emp]; rfl

private def applyCoreAuArrs (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  ArrSet h assignUnitArrs vs

private def applyCoreAuTail (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  ArrSet h assignUnitArrs.tail vs

private theorem applyCore_au_split (h : FullHdr) (vs : ArrVals) :
    applyCoreAuArrs h vs = (array (t := i8) h.values vs.values ⋆ applyCoreAuTail h vs) := rfl

private theorem applyCore_au_eq (h : FullHdr) (vs : ArrVals) :
    applyCoreAuArrs h vs = ArrSet h assignUnitArrs vs := rfl

private theorem applyCore_au_congr_hdr {h h' : FullHdr} (hcfg : h.CfgEq h') (vs : ArrVals) :
    applyCoreAuArrs h vs = applyCoreAuArrs h' vs := by
  unfold applyCoreAuArrs; exact ArrSet.congr_hdr hcfg

private theorem applyCore_perm_pre {H0 A0 P0 Kx Kh C1 C2 C3 Cr R0 : Mem 64 → Prop} :
    (H0 ⋆ A0 ⋆ P0 ⋆ Kx ⋆ Kh ⋆ C1 ⋆ C2 ⋆ C3 ⋆ Cr ⋆ R0) =
      (H0 ⋆ Kh ⋆ A0 ⋆ (Kx ⋆ C1 ⋆ C2 ⋆ C3) ⋆ (P0 ⋆ Cr ⋆ R0)) := by
  have ha : (H0 ⋆ A0 ⋆ P0) ⋆ (Kx ⋆ Kh) = (H0 ⋆ Kh ⋆ A0) ⋆ (P0 ⋆ Kx) := by ac_rfl
  have hb : ((H0 ⋆ Kh ⋆ A0) ⋆ (P0 ⋆ Kx)) ⋆ (C1 ⋆ C2 ⋆ C3) ⋆ (Cr ⋆ R0) =
      (H0 ⋆ Kh ⋆ A0) ⋆ (Kx ⋆ (C1 ⋆ C2 ⋆ C3)) ⋆ (P0 ⋆ (Cr ⋆ R0)) := by ac_rfl
  calc
    (H0 ⋆ A0 ⋆ P0 ⋆ Kx ⋆ Kh ⋆ C1 ⋆ C2 ⋆ C3 ⋆ Cr ⋆ R0)
      = ((H0 ⋆ A0 ⋆ P0) ⋆ (Kx ⋆ Kh)) ⋆ (C1 ⋆ C2 ⋆ C3) ⋆ (Cr ⋆ R0) := by simp only [sep_assoc]
    _ = ((H0 ⋆ Kh ⋆ A0) ⋆ (P0 ⋆ Kx)) ⋆ (C1 ⋆ C2 ⋆ C3) ⋆ (Cr ⋆ R0) := by rw [ha]
    _ = (H0 ⋆ Kh ⋆ A0) ⋆ (Kx ⋆ (C1 ⋆ C2 ⋆ C3)) ⋆ (P0 ⋆ (Cr ⋆ R0)) := hb
    _ = (H0 ⋆ Kh ⋆ A0 ⋆ (Kx ⋆ C1 ⋆ C2 ⋆ C3) ⋆ (P0 ⋆ Cr ⋆ R0)) := by simp only [sep_assoc]

private theorem applyCore_perm_post {H0 A0 P0 Kx Kh C1 C2 C3 Cr R0 : Mem 64 → Prop} :
    (H0 ⋆ A0 ⋆ (Kx ⋆ C1 ⋆ C2 ⋆ C3) ⋆ (P0 ⋆ Kh ⋆ Cr ⋆ R0)) =
      (H0 ⋆ A0 ⋆ ((P0 ⋆ Kx) ⋆ (Kh ⋆ C1 ⋆ C2 ⋆ C3 ⋆ Cr)) ⋆ R0) := by
  have h1 : (Kx ⋆ (C1 ⋆ C2 ⋆ C3)) ⋆ (P0 ⋆ Kh ⋆ (Cr ⋆ R0)) =
      ((P0 ⋆ Kx) ⋆ (Kh ⋆ (C1 ⋆ C2 ⋆ C3) ⋆ Cr)) ⋆ R0 := by ac_rfl
  calc
    (H0 ⋆ A0 ⋆ (Kx ⋆ C1 ⋆ C2 ⋆ C3) ⋆ (P0 ⋆ Kh ⋆ Cr ⋆ R0))
      = (H0 ⋆ A0) ⋆ ((Kx ⋆ (C1 ⋆ C2 ⋆ C3)) ⋆ (P0 ⋆ Kh ⋆ (Cr ⋆ R0))) := by simp only [sep_assoc]
    _ = (H0 ⋆ A0) ⋆ (((P0 ⋆ Kx) ⋆ (Kh ⋆ (C1 ⋆ C2 ⋆ C3) ⋆ Cr)) ⋆ R0) := by rw [h1]
    _ = (H0 ⋆ A0 ⋆ ((P0 ⋆ Kx) ⋆ (Kh ⋆ C1 ⋆ C2 ⋆ C3 ⋆ Cr)) ⋆ R0) := by simp only [sep_assoc]

private theorem applyCore_clause_global_sat {F_cur : List (List Nat)} {L : KittenLayout}
    {scr : List (BitVec 32)} {ks : KittenState} {cid : Nat}
    (hknv_le : ks.nv.toNat ≤ L.maxV)
    (hinv : KittenInv L (ConeModelSet F_cur (sweepKExt L scr) ks.nv.toNat) ks)
    (hcid : cid < ks.nc.toNat) (α : Nat → Bool) (hα : (cnfOfClauses F_cur).Sat α) :
    ∃ t < kittenClauseSize ks cid,
      let il := (ks.arena[kittenClauseOff ks cid + t]?.getD 0#32).toNat
      let gl := 2 * (scr[1280 + L.maxV + il / 2]?.getD 0#32).toNat + il % 2
      evalLitVal α gl = true := by
  have hwf := hinv.clauses.cl_wf cid hcid
  let kext := sweepKExt L scr
  let β : Nat → Bool := fun ki => α (kext[ki]?.getD 0#32).toNat
  have hβ : ConeModelSet F_cur kext ks.nv.toNat β := ⟨α, hα, fun _ _ => rfl⟩
  have hsat := (clause_sat_cnfClause_iff β _).mp (hwf.2.2.1 β hβ)
  rcases hsat with ⟨il, hil_mem, hil_true⟩
  have hcl_len : (kittenClauseLits ks cid).length = kittenClauseSize ks cid := by
    unfold kittenClauseLits
    rw [List.length_map, List.length_take, List.length_drop, hinv.shapes.arena_len]
    have := hwf.1; have := hinv.clauses.alen_le; omega
  obtain ⟨t, ht_lt, ht_eq⟩ := List.getElem_of_mem hil_mem
  have ht_sz : t < kittenClauseSize ks cid := by omega
  have hil_eq : il = (ks.arena[kittenClauseOff ks cid + t]?.getD 0#32).toNat := by
    have hget : (kittenClauseLits ks cid)[t]? = some il := by
      rw [List.getElem?_eq_getElem ht_lt, ht_eq]
    unfold kittenClauseLits at hget
    rw [List.getElem?_map, List.getElem?_take_of_lt ht_sz, List.getElem?_drop] at hget
    have hinb : kittenClauseOff ks cid + t < ks.arena.length := by
      rw [hinv.shapes.arena_len]; have := hwf.1; have := hinv.clauses.alen_le; omega
    rw [List.getElem?_eq_getElem hinb] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    rw [List.getElem?_eq_getElem hinb, Option.getD_some, ← hget]
  have hil_lt : il < 2 * ks.nv.toNat := hwf.2.1 il hil_mem
  have hki_lt : il / 2 < L.maxV := by omega
  have hkext_eq : kext[il / 2]?.getD 0#32 = scr[1280 + L.maxV + il / 2]?.getD 0#32 := by
    dsimp only [kext, sweepKExt]
    rw [List.getElem?_take_of_lt hki_lt, List.getElem?_drop]
  refine ⟨t, ht_sz, ?_⟩
  simp only [← hil_eq, evalLitVal]
  have hvar : litVar (2 * (scr[1280 + L.maxV + il / 2]?.getD 0#32).toNat + il % 2) =
      (scr[1280 + L.maxV + il / 2]?.getD 0#32).toNat := by
    unfold litVar; omega
  have hsgn : litSign (2 * (scr[1280 + L.maxV + il / 2]?.getD 0#32).toNat + il % 2) =
      litSign il := by
    unfold litSign; simp
  rw [hvar, hsgn, ← hkext_eq]
  change (β (litVar il) != litSign il) = true
  cases hv : β (litVar il) <;> cases hs : litSign il <;> simp_all

private theorem applyCore_val_false_not_sat {F_cur : List (List Nat)} {cv g : Nat}
    {vals : List (BitVec 8)} (hvs : SweepValsSound F_cur cv vals)
    (hg : g < 2 * cv) (hf : vals[g]?.getD 0#8 = 0xFF#8)
    {α : Nat → Bool} (hα : (cnfOfClauses F_cur).Sat α) : evalLitVal α g = false := by
  have hent := hvs.false_sound g hg hf
  have hsat := (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp hent α hα)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsat
  rcases hsat with ⟨_, rfl, h⟩
  have hneg : evalLitVal α (litNeg g) = true := by
    have hgn : g ^^^ 1 = litNeg g := rfl
    rw [hgn] at h
    unfold evalLitVal
    cases hv : α (litVar (litNeg g)) <;> cases hs : litSign (litNeg g) <;> simp_all
  rw [evalLitVal_litNeg] at hneg
  cases hv : evalLitVal α g <;> simp_all

private theorem applyCore_scan_done {F_cur : List (List Nat)} {L : KittenLayout}
    {scr : List (BitVec 32)} {ks : KittenState} {vals : List (BitVec 8)}
    {cid cv : Nat} {n_zero unit : BitVec 32}
    (hknv_le : ks.nv.toNat ≤ L.maxV)
    (hinv : KittenInv L (ConeModelSet F_cur (sweepKExt L scr) ks.nv.toNat) ks)
    (hvs : SweepValsSound F_cur cv vals) (hcid : cid < ks.nc.toNat)
    (hscan : ∀ t < kittenClauseSize ks cid,
      let il := (ks.arena[kittenClauseOff ks cid + t]?.getD 0#32).toNat
      let gl := 2 * (scr[1280 + L.maxV + il / 2]?.getD 0#32).toNat + il % 2
      gl < 2 * cv ∧
      (vals[gl]?.getD 0#8 = 0xFF#8 ∨
        (0 < n_zero.toNat ∧ (n_zero = 1#32 → gl = unit.toNat))))
    (hunit_lt : n_zero = 1#32 → unit.toNat < 2 * cv) :
    (n_zero = 0#32 → (cnfOfClauses F_cur).Unsat) ∧
    (n_zero = 1#32 → unit.toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [unit.toNat])) := by
  constructor
  · intro hz0
    rw [CNF.unsat_iff_not_sat]; intro α hα
    obtain ⟨t, ht_sz, ht_sat⟩ := applyCore_clause_global_sat hknv_le hinv hcid α hα
    obtain ⟨hg_lt, hg_st⟩ := hscan t ht_sz
    rcases hg_st with hf | ⟨hpos, _⟩
    · have := applyCore_val_false_not_sat hvs hg_lt hf hα; simp_all
    · subst hz0; simp at hpos
  · intro hz1
    refine ⟨hunit_lt hz1, ?_⟩
    rw [CNF.entails_clause_def]; intro α hα
    rw [clause_sat_cnfClause_iff]
    obtain ⟨t, ht_sz, ht_sat⟩ := applyCore_clause_global_sat hknv_le hinv hcid α hα
    obtain ⟨hg_lt, hg_st⟩ := hscan t ht_sz
    rcases hg_st with hf | ⟨_, heq⟩
    · have := applyCore_val_false_not_sat hvs hg_lt hf hα; simp_all
    · refine ⟨unit.toNat, List.mem_cons_self, ?_⟩
      rw [← heq hz1]
      dsimp only [evalLitVal] at ht_sat
      cases hv : α (litVar (2 * (scr[1280 + L.maxV + (ks.arena[kittenClauseOff ks cid + t]?.getD
          0#32).toNat / 2]?.getD 0#32).toNat +
          (ks.arena[kittenClauseOff ks cid + t]?.getD 0#32).toNat % 2)) <;>
        cases hs : litSign (2 * (scr[1280 + L.maxV + (ks.arena[kittenClauseOff ks cid + t]?.getD
          0#32).toNat / 2]?.getD 0#32).toNat +
          (ks.arena[kittenClauseOff ks cid + t]?.getD 0#32).toNat % 2) <;> simp_all

private theorem applyCore_unpack_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {F_cur : List (List Nat)} {R : Mem 64 → Prop} {m : Mem 64}
    {L : KittenLayout} {ks : KittenState} {E : KittenSub}
    (hL_eq : L = kittenLayoutOfCap h.scratch_cap.toNat)
    (hks_eq : ks = kittenStateOfScratch L vs.scratch_buf)
    (hE_eq : E = kittenSubOf L ks.max_v.toNat)
    (hk : SweepKittenHdr h hp) (hlen : ArrLensOk h sweepApplyCoreArrs vs)
    (hinv : KittenInv L (ConeModelSet F_cur (sweepKExt L vs.scratch_buf) ks.nv.toNat) ks)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepApplyCoreArrs vs ⋆ R) m) :
    let k_pre := (vs.scratch_buf.take L.k6Base).take (1280 + L.maxV)
    let k_ext_sl := (vs.scratch_buf.take L.k6Base).drop (1280 + L.maxV)
    let k_ext_ptr := h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + L.mv32) * 4#64
    let Rkc := array (t := i32) k_ext_ptr k_ext_sl ⋆
      array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
      array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
      array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oArena)) ks.arena
    let Ridle := array (t := i32) h.scratch_buf k_pre ⋆
      array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
      kittenCoreRest E (L.kPtr h.scratch_buf) ks ⋆ R
    L.Valid ∧ L.scrLen = h.scratch_cap.toNat ∧ E.Valid ∧ E.acap < dimacsBound ∧
    (kittenHdrWords ks).length = 32 ∧
    (∀ h32 : 21 < (kittenHdrWords ks).length, (kittenHdrWords ks)[21]'h32 = E.mv32) ∧
    (∀ h32 : 23 < (kittenHdrWords ks).length, (kittenHdrWords ks)[23]'h32 = E.mc32) ∧
    (∀ h32 : 1 < (kittenHdrWords ks).length, (kittenHdrWords ks)[1]'h32 = ks.nc) ∧
    k_ext_sl.length = L.maxV ∧
    (∀ ki < L.maxV, k_ext_sl[ki]?.getD 0#32 = vs.scratch_buf[1280 + L.maxV + ki]?.getD 0#32) ∧
    ks.nv.toNat ≤ L.maxV ∧ ks.nc.toNat ≤ E.maxCl ∧ ks.acap.toNat = E.acap ∧
    (Eq (h.At hp) ⋆ array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
      applyCoreAuArrs h vs ⋆ Rkc ⋆
      (array (t := i32) h.scratch_buf k_pre ⋆
        kittenCoreRest E (L.kPtr h.scratch_buf) ks ⋆ R)) m ∧
    (∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.CfgEq h → vs'.scratch_buf = vs.scratch_buf →
      (Eq (h'.At hp) ⋆ applyCoreAuArrs h' vs' ⋆ Rkc ⋆ Ridle) m' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepApplyCoreArrs vs' ⋆ R) m') := by
  subst hE_eq hks_eq hL_eq
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L vs.scratch_buf
  let E := kittenSubOf L ks.max_v.toNat
  intro k_pre k_ext_sl k_ext_ptr Rkc Ridle
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hL : L.Valid := kittenLayoutOfCap_valid hk.2 hk.1.scratch_cap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hk.2
  have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
  have hE_eff : E.effV = ks.max_v.toNat := kittenSubOf_effV hinv.heff
  have hE_mv : ks.max_v = E.mv32 := by dsimp only [E, KittenSub.mv32]; rw [hE_eff]; simp
  have hE_mc : ks.max_cl = E.mc32 := hinv.clauses.max_cl_eq
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hkh_len : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hinv.shapes.hdrTail_len
  have htk_len : (vs.scratch_buf.take L.k6Base).length = L.k6Base :=
    List.length_take_of_le (by rw [hscr_L]; unfold KittenLayout.scrLen; omega)
  have hkpre_len : k_pre.length = 1280 + L.maxV := by
    dsimp only [k_pre, L] at htk_len ⊢; rw [List.length_take, htk_len]; unfold KittenLayout.k6Base
    omega
  have hkext_len : k_ext_sl.length = L.maxV := by
    dsimp only [k_ext_sl, L] at htk_len ⊢; rw [List.length_drop, htk_len]
    unfold KittenLayout.k6Base; omega
  have hkext_get : ∀ ki < L.maxV,
      k_ext_sl[ki]?.getD 0#32 = vs.scratch_buf[1280 + L.maxV + ki]?.getD 0#32 := fun ki hki => by
    dsimp only [k_ext_sl, L] at hki ⊢
    rw [List.getElem?_drop, List.getElem?_take_of_lt (by unfold KittenLayout.k6Base; omega)]
  have hk_split : array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) =
      (array (t := i32) h.scratch_buf k_pre ⋆ array (t := i32) k_ext_ptr k_ext_sl) := by
    rw [← List.take_append_drop (1280 + L.maxV) (vs.scratch_buf.take L.k6Base),
      array_append, hkpre_len]
    have had : h.scratch_buf + BitVec.ofNat 64 ((i32 : Ty).bytes * (1280 + L.maxV)) =
        k_ext_ptr := by
      have := hL.2.1; have := kittenLayout_mv32_toNat hL; dsimp only [k_ext_ptr]
      change h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)) = _; congr 1; grind
    rw [had]
  have hE_eq : kittenSubOfSlab L (vs.scratch_buf.drop L.k6Base) = E := rfl
  have hknv_le : ks.nv.toNat ≤ L.maxV := by
    have h1 : ks.nv.toNat ≤ E.effV := hinv.clauses.nv_le
    have h2 : ks.max_v.toNat ≤ L.maxV := hinv.heff.2.1
    rw [hE_eff] at h1; omega
  have hE_acap_lt : E.acap < dimacsBound := by
    have h1 := hE.1.2.2.2.2.2
    change 1280 + 2 * E.cap.maxV + 32 + 40 * E.cap.maxV + E.cap.acap < dimacsBound at h1
    unfold KittenSub.acap KittenLayout.slabLen KittenLayout.k6Fixed; omega
  have hacap_eq : ks.acap.toNat = E.acap := by
    rw [hinv.clauses.acap_eq]; unfold dimacsBound at hE_acap_lt; grind
  have hks_eq : KittenState.ofSlab L (vs.scratch_buf.drop L.k6Base) = ks := rfl
  have hm_pre : (Eq (h.At hp) ⋆ array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
      applyCoreAuArrs h vs ⋆ Rkc ⋆
      (array (t := i32) h.scratch_buf k_pre ⋆
        kittenCoreRest E (L.kPtr h.scratch_buf) ks ⋆ R)) m := by
    rw [applyCore_arr_split, array_scratch_eq_kitten hL hscr_L, hE_eq, hks_eq, kittenMem_eq_core,
      hk_split] at hm
    dsimp only [Rkc, applyCoreAuArrs]
    have h1 : (Eq (h.At hp) ⋆ ArrSet h assignUnitArrs vs ⋆ array (t := i32) h.scratch_buf k_pre ⋆
        array (t := i32) k_ext_ptr k_ext_sl ⋆
        array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
        array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
        array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
        array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
        kittenCoreRest E (L.kPtr h.scratch_buf) ks ⋆ R) m :=
      sep_cast hm (by simp only [sep_assoc])
    exact sep_cast h1 applyCore_perm_pre
  have hrepack : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.CfgEq h → vs'.scratch_buf = vs.scratch_buf →
      (Eq (h'.At hp) ⋆ applyCoreAuArrs h' vs' ⋆ Rkc ⋆ Ridle) m' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepApplyCoreArrs vs' ⋆ R) m' := by
    intro h' vs' m' hcfg hscr' hm'
    have hpscr : h'.scratch_buf = h.scratch_buf := (congrArg FullHdrCfg.scratch_buf hcfg).symm
    rw [applyCore_arr_split, hpscr, hscr', array_scratch_eq_kitten hL hscr_L, hE_eq, hks_eq,
      kittenMem_eq_core, hk_split]
    dsimp only [Rkc, Ridle, applyCoreAuArrs] at hm'
    have h1 : (Eq (h'.At hp) ⋆ ArrSet h' assignUnitArrs vs' ⋆
        ((array (t := i32) h.scratch_buf k_pre ⋆ array (t := i32) k_ext_ptr k_ext_sl) ⋆
         (array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
          array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
          array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
          array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
          kittenCoreRest E (L.kPtr h.scratch_buf) ks)) ⋆ R) m' :=
      sep_cast hm' applyCore_perm_post
    exact sep_cast h1 (by simp only [sep_assoc])
  exact ⟨hL, hL_scr, hE, hE_acap_lt, hkh_len, fun _ => hE_mv, fun _ => hE_mc, fun _ => rfl,
    hkext_len, hkext_get, hknv_le, hinv.clauses.nc_le, hacap_eq, hm_pre, hrepack⟩

private theorem applyCore_pre_to_loop {H0 K0 A0 Kc0 P0 Cr0 R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : (H0 ⋆ K0 ⋆ A0 ⋆ Kc0 ⋆ (P0 ⋆ Cr0 ⋆ R0)) m) :
    (H0 ⋆ A0 ⋆ Kc0 ⋆ (P0 ⋆ K0 ⋆ Cr0 ⋆ R0)) m :=
  sep_cast hm (by ac_rfl)

private theorem applyCore_assignUnit_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h' : FullHdr} {vs' : ArrVals}
    (hb' : SweepHdrBounds h') (hw' : SweepCoreInvW F0 F_cur h' vs')
    (hlen' : ArrLensOk h' assignUnitArrs vs') :
    AssignUnitOk F0 F_cur h' vs' :=
  let w := hw'.witness
  { max_vars_lt := hb'.dense.max_vars_lt
    cur_vars_le := hb'.dense.cur_vars_le
    trail_end_le := hb'.dense.trail_end_le
    propagated_le := hb'.dense.propagated_le
    cur_level_lt := h'.cur_level.isLt
    arr_lens := hlen'
    trail_ok :=
      { ext_sound := w.ext_sound, cur_level_le := w.cur_level_le
        inconsistent_sound := w.inconsistent_sound, trail_lits_lt := w.trail_lits_lt
        trail_vars_nodup := w.trail_vars_nodup, vals_domain := w.vals_domain
        vals_neg_iff := w.vals_neg_iff, trail_vals_true := w.trail_vals_true
        vals_pos_on_trail := w.vals_pos_on_trail, vals_lvl_le := w.vals_lvl_le
        dec_earliest := w.dec_earliest, levels_inhabited := w.levels_inhabited
        vals_level0_sound := w.vals_level0_sound, trail_pos_inv := w.trail_pos_inv
        vals_level0_rsn_none := w.vals_level0_rsn_none, frame_trail_lt := w.frame_trail_lt
        frame_trail_mono := w.frame_trail_mono
        frame_trail_before_lt := w.frame_trail_before_lt } }

private theorem applyCore_assignUnit_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' vs'' : ArrVals} {u : BitVec 32} {ok : Bool}
    {te' pr' cl' ua' uf' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64}
    (hfr' : SweepDenseFrame h h') (hb' : SweepHdrBounds h')
    (hw' : SweepCoreInvW F0 F_cur h' vs') (hout' : ∀ a, a ∉ assignUnitArrs → vs' a = vs a)
    (hau : AssignUnitPost F0 F_cur h'
      (assignUnitHdr h' te' pr' cl' ua' uf' inc' ta' ba' hl' qsi' qss' qf' ql') vs' vs'' u ok) :
    let h'' := assignUnitHdr h' te' pr' cl' ua' uf' inc' ta' ba' hl' qsi' qss' qf' ql'
    SweepDenseFrame h h'' ∧ SweepHdrBounds h'' ∧ SweepCoreInvW F0 F_cur h'' vs'' ∧
    (∀ a, a ∉ assignUnitArrs → vs'' a = vs a) ∧ vs''.scratch_buf = vs.scratch_buf := by
  intro h''
  have hfr_au := sweepDenseFrame_of_assignUnitHdr (h := h') te' pr' cl' ua' uf' inc' ta' ba' hl'
    qsi' qss' qf' ql' hau.cur_level_zero
  have hout'' : ∀ a, a ∉ assignUnitArrs → vs'' a = vs a := fun a ha =>
    (hau.unowned_eq a ha).trans (hout' a ha)
  exact ⟨hfr'.trans hfr_au,
    sweepHdrBounds_of_assignUnitHdr hb' te' pr' cl' ua' uf' inc' ta' ba' hl' qsi' qss' qf' ql'
      hau.ok_post.trail_end_le hau.ok_post.propagated_le,
    sweepCoreInvW_of_assignUnit hw' ok hfr_au rfl rfl hau (hau.unowned_eq .arena (by decide))
      (hau.unowned_eq .watch_vec (by decide)) (hau.unowned_eq .watch_stk (by decide)),
    hout'', hout'' .scratch_buf (by decide)⟩

private theorem applyCore_gl_step {L : KittenLayout} {scr k_ext_sl : List (BitVec 32)}
    {ks : KittenState} {il : BitVec 32} {cv mv : Nat}
    (hknv_le : ks.nv.toNat ≤ L.maxV) (hcv_le : cv ≤ mv) (hmv_30 : mv < 2 ^ 30)
    (hkext_len : k_ext_sl.length = L.maxV)
    (hkext_get : ∀ ki < L.maxV, k_ext_sl[ki]?.getD 0#32 = scr[1280 + L.maxV + ki]?.getD 0#32)
    (hkext_lt : ∀ ki < ks.nv.toNat, (scr[1280 + L.maxV + ki]?.getD 0#32).toNat < cv)
    (hil_lt : il.toNat < 2 * ks.nv.toNat) :
    let ki := (il >>> (1 : Nat)).toNat
    have hki_inb : ki < k_ext_sl.length := by rw [hkext_len]; grind
    let gl := (k_ext_sl[ki]'hki_inb <<< (1 : Nat)) ||| (il &&& 1#32)
    ki = il.toNat / 2 ∧
    gl.toNat = 2 * (scr[1280 + L.maxV + il.toNat / 2]?.getD 0#32).toNat + il.toNat % 2 ∧
    gl.toNat < 2 * cv := by
  intro ki hki_inb gl
  have hki_eq : ki = il.toNat / 2 := by dsimp only [ki]; grind
  have hki_nv : il.toNat / 2 < ks.nv.toNat := by omega
  have hki_L : il.toNat / 2 < L.maxV := by omega
  have hget : k_ext_sl[ki]'hki_inb = scr[1280 + L.maxV + il.toNat / 2]?.getD 0#32 := by
    have h1 := hkext_get (il.toNat / 2) hki_L
    rw [← hki_eq, List.getElem?_eq_getElem hki_inb, Option.getD_some] at h1
    exact h1
  have hgv_lt : (k_ext_sl[ki]'hki_inb).toNat < cv := by rw [hget]; exact hkext_lt _ hki_nv
  have hgv_30 : (k_ext_sl[ki]'hki_inb).toNat < 2 ^ 30 := by omega
  have hgl_nat : gl.toNat = 2 * (k_ext_sl[ki]'hki_inb).toNat + il.toNat % 2 := by
    have hsh : ((k_ext_sl[ki]'hki_inb <<< (1 : Nat)) ||| (il &&& 1#32)).toNat =
        2 * (k_ext_sl[ki]'hki_inb).toNat + il.toNat % 2 := by
      generalize k_ext_sl[ki]'hki_inb = gv at hgv_30
      have hbit : (il &&& 1#32) = 0#32 ∨ (il &&& 1#32) = 1#32 := by grind
      have hmod : (il &&& 1#32).toNat = il.toNat % 2 := by grind
      rcases hbit with hb | hb
      · rw [hb] at hmod ⊢; grind
      · rw [hb] at hmod ⊢
        have h1 : (gv <<< (1 : Nat) ||| 1#32).toNat = (gv <<< (1 : Nat)).toNat + 1 := by
          rw [BitVec.toNat_or, BitVec.toNat_shiftLeft]
          have h2 : (gv.toNat <<< 1) % 2 ^ 32 = 2 * gv.toNat := by
            rw [Nat.shiftLeft_eq, Nat.pow_one]; omega
          rw [h2]; change (2 * gv.toNat ||| 1) = 2 * gv.toNat + 1
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_or]
          cases k with
          | zero => simp
          | succ k =>
            have hd : (2 * gv.toNat + 1) / 2 = gv.toNat := by omega
            have hd2 : (2 * gv.toNat) / 2 = gv.toNat := by omega
            simp [Nat.testBit_succ, hd, hd2]
        rw [h1, ← hmod]; grind
    exact hsh
  refine ⟨hki_eq, by rw [hgl_nat, hget], by omega⟩

private theorem applyCore_zext64_lt {x : BitVec 32} {n : Nat} (h : x.toNat < n) :
    (x.setWidth 64).toNat < n := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact h

private theorem applyCore_sub1_toNat {x : BitVec 32} (h : 0 < x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by
  have h1 : (1 : BitVec 32).toNat = 1 := rfl
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; omega), h1]

private theorem applyCore_add_toNat {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem applyCore_shr1_lt {x : BitVec 32} {n : Nat} (h : x.toNat < 2 * n) :
    (x >>> (1 : Nat)).toNat < n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega

private theorem applyCore_il_mem_lits {ks : KittenState} {cid : Nat} {off32 j : BitVec 32}
    {hoffj_nat : off32.toNat + j.toNat < ks.arena.length}
    (hoff_eq : off32.toNat = kittenClauseOff ks cid)
    (hj_sz : j.toNat < kittenClauseSize ks cid)
    (hlen_le : kittenClauseOff ks cid + kittenClauseSize ks cid ≤ ks.arena.length) :
    (ks.arena[off32.toNat + j.toNat]'hoffj_nat).toNat ∈ kittenClauseLits ks cid := by
  unfold kittenClauseLits
  rw [List.mem_map]
  refine ⟨ks.arena[off32.toNat + j.toNat]'hoffj_nat, ?_, rfl⟩
  have hlen_td : ((ks.arena.drop (kittenClauseOff ks cid)).take
      (kittenClauseSize ks cid)).length = kittenClauseSize ks cid := by
    rw [List.length_take, List.length_drop]; omega
  have hget_td : ((ks.arena.drop (kittenClauseOff ks cid)).take
      (kittenClauseSize ks cid))[j.toNat]'(by omega) =
      ks.arena[off32.toNat + j.toNat]'hoffj_nat := by
    simp only [List.getElem_take, List.getElem_drop, hoff_eq]
  rw [← hget_td]; exact List.getElem_mem _

private theorem applyCore_val_eq_ff {F_cur : List (List Nat)} {cv : Nat} {vals : List (BitVec 8)}
    {gl : BitVec 32} (hvs : SweepValsSound F_cur cv vals) (hgl_cv : gl.toNat < 2 * cv)
    (hgl_inb : gl.toNat < vals.length)
    (hne0 : ¬BitVec.signExtend 32 (vals[gl.toNat]'hgl_inb) = 0#32)
    (hngt : BitVec.slt 0#32 (BitVec.signExtend 32 (vals[gl.toNat]'hgl_inb)) = false) :
    vals[gl.toNat]?.getD 0#8 = 0xFF#8 := by
  have hdom := hvs.domain gl.toNat hgl_cv
  rw [List.getElem?_eq_getElem hgl_inb, Option.getD_some] at hdom ⊢
  rcases hdom with h0 | h1 | hff
  · rw [h0] at hne0; exact absurd (by decide) hne0
  · rw [h1] at hngt; exact absurd hngt (by decide)
  · exact hff

private theorem applyCore_scan_zero_step {L : KittenLayout} {ks : KittenState}
    {scr : List (BitVec 32)} {vals : List (BitVec 8)} {cv : Nat}
    {off32 sz32 nz u j gl32 : BitVec 32}
    (hj_lt : j.toNat < sz32.toNat) (hnz_le : nz.toNat ≤ j.toNat)
    (hj1 : (j + 1).toNat = j.toNat + 1) (hnz1 : (nz + 1).toNat = nz.toNat + 1)
    (hgl_nat : gl32.toNat =
      2 * (scr[1280 + L.maxV + (ks.arena[off32.toNat + j.toNat]?.getD 0#32).toNat / 2]?.getD
        0#32).toNat + (ks.arena[off32.toNat + j.toNat]?.getD 0#32).toNat % 2)
    (hgl_cv : gl32.toNat < 2 * cv)
    (hscan : ∀ t < j.toNat,
      let il := (ks.arena[off32.toNat + t]?.getD 0#32).toNat
      let gl := 2 * (scr[1280 + L.maxV + il / 2]?.getD 0#32).toNat + il % 2
      gl < 2 * cv ∧
      (vals[gl]?.getD 0#8 = 0xFF#8 ∨ (0 < nz.toNat ∧ (nz = 1#32 → gl = u.toNat)))) :
    (j + 1).toNat ≤ sz32.toNat ∧ (nz + 1).toNat ≤ (j + 1).toNat ∧
    (nz + 1 = 1#32 → gl32.toNat < 2 * cv) ∧
    ∀ t < (j + 1).toNat,
      let il := (ks.arena[off32.toNat + t]?.getD 0#32).toNat
      let gl := 2 * (scr[1280 + L.maxV + il / 2]?.getD 0#32).toNat + il % 2
      gl < 2 * cv ∧
      (vals[gl]?.getD 0#8 = 0xFF#8 ∨ (0 < (nz + 1).toNat ∧ (nz + 1 = 1#32 → gl = gl32.toNat))) := by
  refine ⟨by rw [hj1]; omega, by rw [hj1, hnz1]; omega, fun _ => hgl_cv, fun t ht => ?_⟩
  rw [hj1] at ht
  by_cases hte : t = j.toNat
  · subst hte; dsimp only; rw [← hgl_nat]
    exact ⟨hgl_cv, Or.inr ⟨by rw [hnz1]; omega, fun _ => rfl⟩⟩
  · obtain ⟨hg_t, hst_t⟩ := hscan t (by omega)
    refine ⟨hg_t, ?_⟩
    rcases hst_t with hf | ⟨hpos, _⟩
    · exact Or.inl hf
    · refine Or.inr ⟨by rw [hnz1]; omega, fun h1 => ?_⟩
      have h1n := congrArg BitVec.toNat h1; rw [hnz1] at h1n; change _ = 1 at h1n; omega

private theorem applyCore_scan_false_step {L : KittenLayout} {ks : KittenState}
    {scr : List (BitVec 32)} {vals : List (BitVec 8)} {cv : Nat}
    {off32 sz32 nz u j gl32 : BitVec 32}
    (hj_lt : j.toNat < sz32.toNat) (hnz_le : nz.toNat ≤ j.toNat)
    (hj1 : (j + 1).toNat = j.toNat + 1)
    (hgl_nat : gl32.toNat =
      2 * (scr[1280 + L.maxV + (ks.arena[off32.toNat + j.toNat]?.getD 0#32).toNat / 2]?.getD
        0#32).toNat + (ks.arena[off32.toNat + j.toNat]?.getD 0#32).toNat % 2)
    (hgl_cv : gl32.toNat < 2 * cv) (hv_ff : vals[gl32.toNat]?.getD 0#8 = 0xFF#8)
    (hscan : ∀ t < j.toNat,
      let il := (ks.arena[off32.toNat + t]?.getD 0#32).toNat
      let gl := 2 * (scr[1280 + L.maxV + il / 2]?.getD 0#32).toNat + il % 2
      gl < 2 * cv ∧
      (vals[gl]?.getD 0#8 = 0xFF#8 ∨ (0 < nz.toNat ∧ (nz = 1#32 → gl = u.toNat)))) :
    (j + 1).toNat ≤ sz32.toNat ∧ nz.toNat ≤ (j + 1).toNat ∧
    ∀ t < (j + 1).toNat,
      let il := (ks.arena[off32.toNat + t]?.getD 0#32).toNat
      let gl := 2 * (scr[1280 + L.maxV + il / 2]?.getD 0#32).toNat + il % 2
      gl < 2 * cv ∧
      (vals[gl]?.getD 0#8 = 0xFF#8 ∨ (0 < nz.toNat ∧ (nz = 1#32 → gl = u.toNat))) := by
  refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, fun t ht => ?_⟩
  rw [hj1] at ht
  by_cases hte : t = j.toNat
  · subst hte; dsimp only; rw [← hgl_nat]; exact ⟨hgl_cv, Or.inl hv_ff⟩
  · exact hscan t (by omega)

/-! ## 2. Inner Clause-Scan WP Lemma -/

private def applyCoreInnerExpr (pArena pExt pVals : BitVec 64)
    (learned : Bool) (sz32 off32 : BitVec 32)
    (Jexit : Cont [.bool, i32, i32, i32]) : Expr Val Cont [.bool] :=
  Expr.group (fun Js => Blocks.cons (fun p : Tup Val [i32, i32, i32] =>
    Expr.let_ (Op.mk (.cmp .ult i32 .bool rfl) (Arg.var p.snd.snd.fst, Arg.var sz32, ())) fun p6 =>
    Expr.jnz (Arg.var p6.fst)
      (Expr.let_ (Op.mk (.add i32) (Arg.var off32, Arg.var p.snd.snd.fst, ())) fun p7 =>
      Expr.let_ (Op.mk (.zext 32 64) (Arg.var p7.fst, ())) fun p8 =>
      Expr.let_ (Op.mk (.mul i64) (Arg.var p8.fst, Arg.imm 4, ())) fun p9 =>
      Expr.let_ (Op.mk (.add i64) (Arg.var pArena, Arg.var p9.fst, ())) fun p10 =>
      Expr.load i32 (Arg.var p10.fst) fun ld =>
      Expr.let_ (Op.mk (.lshr i32) (Arg.var ld, Arg.imm 1, ())) fun p11 =>
      Expr.let_ (Op.mk (.zext 32 64) (Arg.var p11.fst, ())) fun p12 =>
      Expr.let_ (Op.mk (.mul i64) (Arg.var p12.fst, Arg.imm 4, ())) fun p13 =>
      Expr.let_ (Op.mk (.add i64) (Arg.var pExt, Arg.var p13.fst, ())) fun p14 =>
      Expr.load i32 (Arg.var p14.fst) fun ld1 =>
      Expr.let_ (Op.mk (.shl i32) (Arg.var ld1, Arg.imm 1, ())) fun p15 =>
      Expr.let_ (Op.mk (.and i32) (Arg.var ld, Arg.imm 1, ())) fun p16 =>
      Expr.let_ (Op.mk (.or i32) (Arg.var p15.fst, Arg.var p16.fst, ())) fun pgl =>
      Expr.let_ (Op.mk (.zext 32 64) (Arg.var pgl.fst, ())) fun p2 =>
      Expr.let_ (Op.mk (.add i64) (Arg.var pVals, Arg.var p2.fst, ())) fun p3 =>
      Expr.load i8 (Arg.var p3.fst) fun v =>
      Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun p4 =>
      Expr.let_ (Op.mk (.sext 8 32) (Arg.var v, ())) fun p5 =>
      Expr.let_ (Op.mk (.sext 8 32) (Arg.var p4.fst, ())) fun p6' =>
      Expr.let_ (Op.mk (.cmp .sgt i32 .bool rfl) (Arg.var p5.fst, Arg.var p6'.fst, ())) fun p7' =>
      Expr.jnz (Arg.var p7'.fst)
        (Expr.jump Jexit (Arg.imm true, Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
          ()))
        (Expr.group (fun _ => Blocks.cons (fun q : Tup Val [.bool, i32, i32] =>
          Expr.let_ (Op.mk (.add i32) (Arg.var p.snd.snd.fst, Arg.imm 1, ())) fun p8' =>
          Expr.jump Js.fst (Arg.var q.snd.fst, Arg.var q.snd.snd.fst, Arg.var p8'.fst, ()))
          Blocks.nil) fun Jnext =>
        Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun p8' =>
        Expr.let_ (Op.mk (.sext 8 32) (Arg.var v, ())) fun p9' =>
        Expr.let_ (Op.mk (.sext 8 32) (Arg.var p8'.fst, ())) fun p10' =>
        Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var p9'.fst, Arg.var p10'.fst, ()))
          fun p11' =>
        Expr.jnz (Arg.var p11'.fst)
          (Expr.let_ (Op.mk (.add i32) (Arg.var p.fst, Arg.imm 1, ())) fun p12' =>
          Expr.jnz (Arg.var learned)
            (Expr.jump Jnext.fst (Arg.imm false, Arg.var p12'.fst, Arg.var pgl.fst, ()))
            (Expr.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (Arg.var p12'.fst, Arg.imm 1, ()))
              fun p13' =>
            Expr.jnz (Arg.var p13'.fst)
              (Expr.jump Jexit (Arg.imm true, Arg.var p12'.fst, Arg.var pgl.fst,
                Arg.var p.snd.snd.fst, ()))
              (Expr.jump Jnext.fst (Arg.imm false, Arg.var p12'.fst, Arg.var pgl.fst, ()))))
          (Expr.jump Jnext.fst (Arg.imm false, Arg.var p.fst, Arg.var p.snd.fst, ()))))
      (Expr.jump Jexit (Arg.imm false, Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
        ())))
    Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 4294967295, Arg.imm 0, ())

private theorem applyCore_inner_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F_cur : List (List Nat)} {L : KittenLayout} {ks : KittenState} {E : KittenSub}
    {scr k_ext_sl : List (BitVec 32)} {vals : List (BitVec 8)}
    {pArena pExt pVals : BitVec 64} {cv mv cid : Nat} {learned : Bool} {sz32 off32 : BitVec 32}
    {R_in : Mem 64 → Prop} {ml : Mem 64} {Jexit : Cont [.bool, i32, i32, i32]}
    (hE_eq : kittenSubOf L ks.max_v.toNat = E) (hE_acap_lt : E.acap < dimacsBound)
    (hmv_30 : mv < 2 ^ 30) (hcv_le : cv ≤ mv) (hval_len : vals.length = 2 * mv)
    (harena_len : ks.arena.length = E.acap) (hknv_le : ks.nv.toNat ≤ L.maxV)
    (hkext_len : k_ext_sl.length = L.maxV)
    (hkext_get : ∀ ki < L.maxV, k_ext_sl[ki]?.getD 0#32 = scr[1280 + L.maxV + ki]?.getD 0#32)
    (hkext_lt : ∀ ki < ks.nv.toNat, (scr[1280 + L.maxV + ki]?.getD 0#32).toNat < cv)
    (hinv : KittenInv L (ConeModelSet F_cur (sweepKExt L scr) ks.nv.toNat) ks)
    (hvs_snd : SweepValsSound F_cur cv vals)
    (hcid_lt : cid < ks.nc.toNat)
    (hcsz_eq : sz32.toNat = kittenClauseSize ks cid)
    (hoff_eq : off32.toNat = kittenClauseOff ks cid)
    (hml : (array (t := i32) pArena ks.arena ⋆ array (t := i32) pExt k_ext_sl ⋆
      array (t := i8) pVals vals ⋆ R_in) ml)
    (hJexit : ∀ (sat : Bool) (nz u j : BitVec 32),
      (sat = false →
        (nz = 0#32 → (cnfOfClauses F_cur).Unsat) ∧
        (nz = 1#32 → u.toNat < 2 * cv ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]))) →
      Jexit (sat, nz, u, j, ()) ml) :
    wp Γ Q X (applyCoreInnerExpr pArena pExt pVals learned sz32 off32 Jexit) ml := by
  have hwf := hinv.clauses.cl_wf cid hcid_lt
  have hwf1 : off32.toNat + sz32.toNat ≤ ks.alen.toNat := by rw [hoff_eq, hcsz_eq]; exact hwf.1
  have hal_le : ks.alen.toNat ≤ E.acap := hE_eq ▸ hinv.clauses.alen_le
  let InnerInv (nz u j : BitVec 32) (me : Mem 64) : Prop :=
    me = ml ∧ j.toNat ≤ sz32.toNat ∧ nz.toNat ≤ j.toNat ∧
    (nz = 1#32 → u.toNat < 2 * cv) ∧
    ∀ t < j.toNat,
      let il := (ks.arena[off32.toNat + t]?.getD 0#32).toNat
      let gl := 2 * (scr[1280 + L.maxV + il / 2]?.getD 0#32).toNat + il % 2
      gl < 2 * cv ∧ (vals[gl]?.getD 0#8 = 0xFF#8 ∨ (0 < nz.toNat ∧ (nz = 1#32 → gl = u.toNat)))
  unfold applyCoreInnerExpr
  refine wp_loop_inv (ts := [i32, i32, i32]) (fun (nz, u, j, ()) me => InnerInv nz u j me)
    (fun (_, _, j, ()) _ => sz32.toNat - j.toNat) ?_ ?_
  · intro _ hJi
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨rfl, Nat.zero_le _, Nat.le_refl _, fun hc => absurd hc (by decide),
          fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  · rintro _ ⟨nz, u, j, ⟨⟩⟩ me ⟨hme, hj_le, hnz_le, hu_lt, hscan⟩ hJi
    rw [Blocks.get_here]; subst me
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < sz32.toNat := by assumption
          have hoffj_eq : (off32 + j).toNat = off32.toNat + j.toNat :=
            applyCore_add_toNat (by unfold dimacsBound at hE_acap_lt; omega)
          have hoffj_nat : off32.toNat + j.toNat < ks.arena.length := by rw [harena_len]; omega
          have hoffj_lt : (off32 + j).toNat < ks.arena.length := by rw [hoffj_eq]; exact hoffj_nat
          have hoffj_inb64 := applyCore_zext64_lt hoffj_lt
          let il32 := ks.arena[off32.toNat + j.toNat]'hoffj_nat
          have hil_lt : il32.toNat < 2 * ks.nv.toNat :=
            hwf.2.1 _ (applyCore_il_mem_lits hoff_eq (by rw [← hcsz_eq]; exact hj_lt)
              (by rw [harena_len]; omega))
          have hki_inb : (il32 >>> (1 : Nat)).toNat < k_ext_sl.length := by
            rw [hkext_len]; exact applyCore_shr1_lt (by omega)
          let ki32 := il32 >>> (1#32 : BitVec 32)
          have hki_inb_bv : ki32.toNat < k_ext_sl.length := hki_inb
          have hki_inb64 := applyCore_zext64_lt hki_inb_bv
          obtain ⟨_, hgl_nat, hgl_cv⟩ :=
            applyCore_gl_step hknv_le hcv_le hmv_30 hkext_len hkext_get hkext_lt hil_lt
          let gl32 := (k_ext_sl[ki32.toNat]'hki_inb_bv <<< (1#32 : BitVec 32)) ||| (il32 &&& 1#32)
          have hgl_cv' : gl32.toNat < 2 * cv := hgl_cv
          have hgl_inb : gl32.toNat < vals.length := by rw [hval_len]; omega
          have hgl_inb64 := applyCore_zext64_lt hgl_inb
          have hj1 : (j + 1).toNat = j.toNat + 1 :=
            applyCore_add_toNat (by
              change j.toNat + 1 < 2 ^ 32; unfold dimacsBound at hE_acap_lt; omega)
          have hnz1 : (nz + 1).toNat = nz.toNat + 1 :=
            applyCore_add_toNat (by
              change nz.toNat + 1 < 2 ^ 32; unfold dimacsBound at hE_acap_lt; omega)
          have hil_get : (ks.arena[off32.toNat + j.toNat]?.getD 0#32).toNat = il32.toNat := by
            dsimp only [il32]; rw [List.getElem?_eq_getElem hoffj_nat, Option.getD_some]
          have hgl_nat' : gl32.toNat =
              2 * (scr[1280 + L.maxV + (ks.arena[off32.toNat + j.toNat]?.getD 0#32).toNat / 2]?.getD
                0#32).toNat + (ks.arena[off32.toNat + j.toNat]?.getD 0#32).toNat % 2 := by
            rw [hil_get]; exact hgl_nat
          dsimp only [ki32, il32] at hki_inb64
          dsimp only [gl32, ki32, il32] at hgl_inb64
          sym =>
            fsteps_nogrp
            · ftactic => exact fun hc => absurd hc (by decide)
            · ftactic =>
                refine wp_join_state
                  (fun x : Bool × BitVec 32 × BitVec 32 => (x.1, x.2.1, x.2.2, ()))
                  (fun (_, nz', u') mnext => InnerInv nz' u' (j + 1) mnext) ?_ ?_
                · rintro _ ⟨_, nz', u'⟩ mnext hinv'
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hj1]; omega
                    · ftactic => exact hinv'
                · intro Js hJs
                  have hnz1_inv : InnerInv (nz + 1) gl32 (j + 1) ml :=
                    ⟨rfl, applyCore_scan_zero_step hj_lt hnz_le hj1 hnz1 hgl_nat' hgl_cv' hscan⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hJs (false, nz + 1, gl32) ml hnz1_inv
                    · ftactic => exact fun hc => absurd hc (by decide)
                    · ftactic => exact hJs (false, nz + 1, gl32) ml hnz1_inv
                    · ftactic =>
                        have hv_ff := applyCore_val_eq_ff hvs_snd hgl_cv' hgl_inb (by assumption)
                          (by assumption)
                        obtain ⟨h1, h2, h3⟩ := applyCore_scan_false_step hj_lt hnz_le hj1 hgl_nat'
                          hgl_cv' hv_ff hscan
                        exact hJs (false, nz, u) ml ⟨rfl, h1, h2, hu_lt, h3⟩
      · ftactic =>
          have hj_ge : ¬(j.toNat < sz32.toNat) := by assumption
          have hj_eq : j.toNat = sz32.toNat := by omega
          rw [hj_eq, hcsz_eq] at hscan
          have hscan' : ∀ t < kittenClauseSize ks cid,
              let il := (ks.arena[kittenClauseOff ks cid + t]?.getD 0#32).toNat
              let gl := 2 * (scr[1280 + L.maxV + il / 2]?.getD 0#32).toNat + il % 2
              gl < 2 * cv ∧
              (vals[gl]?.getD 0#8 = 0xFF#8 ∨ (0 < nz.toNat ∧ (nz = 1#32 → gl = u.toNat))) := by
            simpa only [hoff_eq] using hscan
          exact fun _ => applyCore_scan_done hknv_le hinv hvs_snd hcid_lt hscan' hu_lt

private theorem applyCore_inner_mem_cast {H0 V0 T0 Kx C1 C2 Ar R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : (H0 ⋆ (V0 ⋆ T0) ⋆ (Kx ⋆ C1 ⋆ C2 ⋆ Ar) ⋆ R0) m) :
    (Ar ⋆ Kx ⋆ V0 ⋆ (H0 ⋆ T0 ⋆ C1 ⋆ C2 ⋆ R0)) m := by
  have h1 : (H0 ⋆ (V0 ⋆ T0)) ⋆ ((Kx ⋆ (C1 ⋆ C2)) ⋆ Ar) ⋆ R0 =
      (Ar ⋆ Kx ⋆ V0) ⋆ ((H0 ⋆ T0) ⋆ (C1 ⋆ C2) ⋆ R0) := by ac_rfl
  have heq : (H0 ⋆ (V0 ⋆ T0) ⋆ (Kx ⋆ C1 ⋆ C2 ⋆ Ar) ⋆ R0) =
      (Ar ⋆ Kx ⋆ V0 ⋆ (H0 ⋆ T0 ⋆ C1 ⋆ C2 ⋆ R0)) := by
    calc
      (H0 ⋆ (V0 ⋆ T0) ⋆ (Kx ⋆ C1 ⋆ C2 ⋆ Ar) ⋆ R0)
        = (H0 ⋆ (V0 ⋆ T0)) ⋆ ((Kx ⋆ (C1 ⋆ C2)) ⋆ Ar) ⋆ R0 := by simp only [sep_assoc]
      _ = (Ar ⋆ Kx ⋆ V0) ⋆ ((H0 ⋆ T0) ⋆ (C1 ⋆ C2) ⋆ R0) := h1
      _ = (Ar ⋆ Kx ⋆ V0 ⋆ (H0 ⋆ T0 ⋆ C1 ⋆ C2 ⋆ R0)) := by simp only [sep_assoc]
  exact sep_cast hm heq

/-! ## 3. WP Soundness Proof -/

/-- FrameCalc WP soundness proof for `kissat_sweep_apply_core`. -/
public theorem kissat_sweep_apply_core_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAssignU : Γ.Has "kissat_assign_unit" assignUnitSpec) :
    ∀ args m Q X, sweepApplyCoreSpec args m Q X →
      Func.wp Γ kissat_sweep_apply_core_body args m Q X := by
  rintro ⟨hp, start_off, core_cnt, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hk, hw, hlen, hinv, hkext_lt, hrange, hm, hQ⟩
  revert hinv hkext_lt hrange
  generalize hL_eq : kittenLayoutOfCap h.scratch_cap.toNat = L
  generalize hks_eq : kittenStateOfScratch L vs.scratch_buf = ks
  generalize hE_eq : kittenSubOf L ks.max_v.toNat = E
  intro hinv hkext_lt hrange
  have hmv_30 : h.max_vars.toNat < 2 ^ 30 := by
    have := hk.1.dense.max_vars_lt; unfold dimacsBound at this; omega
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hk.1.dense.cur_vars_le
  have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    hL_eq ▸ sim_mv32_eq hk.2
  have hfr0 : SweepDenseFrame h h := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
    hw.cur_level_zero⟩
  unfold Func.wp kissat_sweep_apply_core_body
  have hEarlyRet : ∀ (b : Bool), (b = true ↔ h.inconsistent = 0#64) → Q (b, ()) m := by
    intro b hb; cases b
    · have hinc : h.inconsistent ≠ 0#64 := fun h0 => by have := hb.mpr h0; cases this
      exact hQ false h vs m hfr0 rfl rfl hk.1 hw hlen (fun _ _ => rfl) rfl
        (fun _ => ⟨sweepCoreInvW_unsat_of_inconsistent hw hinc, hinc⟩)
        (fun hc => absurd hc (by decide)) hm
    · exact hQ true h vs m hfr0 rfl rfl hk.1 hw hlen (fun _ _ => rfl) rfl
        (fun hc => absurd hc (by decide)) (fun _ => hb.mp rfl) hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (fun _ : Unit => ()) (fun _ me => me = m) ?_ ?_
      · intro _ _ me hme; rw [Blocks.get_here]; subst hme; sym =>
          fsteps_nogrp; ftactic => exact hEarlyRet (h.inconsistent == 0#64) (by simp)
      · intro Jret hJret; sym =>
          fsteps_nogrp
          · ftactic => exact hJret () m rfl
          · ftactic => exact hJret () m rfl
          · ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMaxV
              dsimp only [kittenMaxVarsSpec]
              obtain ⟨hL, hL_scr, hE, hE_acap_lt, hkh_len, h21, h23, h1, hkext_len, hkext_get,
                hknv_le, hnc_le, hacap_eq, hm_pre, hrepack⟩ :=
                applyCore_unpack_scr hL_eq.symm hks_eq.symm hE_eq.symm hk hlen hinv hm
              clear hm
              let k_pre := (vs.scratch_buf.take L.k6Base).take (1280 + L.maxV)
              let k_ext_sl := (vs.scratch_buf.take L.k6Base).drop (1280 + L.maxV)
              let k_ext_ptr :=
                h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + L.mv32) * 4#64
              let Rcl : Mem 64 → Prop := array (t := i32) k_ext_ptr k_ext_sl ⋆
                array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz
              let Rkc : Mem 64 → Prop := Rcl ⋆
                array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oArena)) ks.arena
              have hclSz_len : ks.clSz.length = E.maxCl := hE_eq ▸ hinv.shapes.clSz_len
              have hclOff_len : ks.clOff.length = E.maxCl := hE_eq ▸ hinv.shapes.clOff_len
              have harena_len : ks.arena.length = E.acap := hE_eq ▸ hinv.shapes.arena_len
              let Ridle : Mem 64 → Prop := array (t := i32) h.scratch_buf k_pre ⋆
                array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
                kittenCoreRest E (L.kPtr h.scratch_buf) ks ⋆ R
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [hmv_eq, sim_kPtr_eq L hL h.scratch_buf]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [h21 (by rw [hkh_len]; omega), h23 (by rw [hkh_len]; omega),
                        h1 (by rw [hkh_len]; omega), swp_ptr_clOff (L.kPtr h.scratch_buf) hE,
                        swp_ptr_clSz_step (L.kPtr h.scratch_buf) hE,
                        swp_ptr_arena_step (L.kPtr h.scratch_buf) hE]
                      have hm_loop0 : (Eq (h.At hp) ⋆ applyCoreAuArrs h vs ⋆ Rkc ⋆ Ridle) m :=
                        applyCore_pre_to_loop hm_pre
                      clear hm_pre
                      let LoopInv (idx : BitVec 32) (ml : Mem 64) : Prop :=
                        idx.toNat ≤ core_cnt.toNat ∧
                        ∃ (h' : FullHdr) (vs' : ArrVals),
                          SweepDenseFrame h h' ∧ h'.cur_vars = h.cur_vars ∧ h'.fuel = h.fuel ∧
                          SweepHdrBounds h' ∧ SweepCoreInvW F0 F_cur h' vs' ∧
                          ArrLensOk h' assignUnitArrs vs' ∧
                          (∀ a, a ∉ assignUnitArrs → vs' a = vs a) ∧
                          (Eq (h'.At hp) ⋆ applyCoreAuArrs h' vs' ⋆ Rkc ⋆ Ridle) ml
                      refine wp_loop_inv (ts := [i32])
                        (fun (idx, ()) ml => LoopInv idx ml) (fun (idx, ()) _ => idx.toNat) ?_ ?_
                      · intro _ hJ
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨Nat.le_refl _, h, vs, hfr0, rfl, rfl, hk.1, hw,
                              arrLensOk_subset assignUnitArrs_sub_sweepApplyCore hlen,
                              fun _ _ => rfl, hm_loop0⟩
                      · rintro _ ⟨idx, ⟨⟩⟩ ml ⟨hidx_le, h', vs', hfr', hcv', hfl', hb', hw', hlen',
                          hout', hml⟩ hJ
                        rw [Blocks.get_here]
                        have hcfg' : h'.CfgEq h := hfr'.hdr.cfg.symm
                        have hscr'_eq : vs'.scratch_buf = vs.scratch_buf :=
                          hout' .scratch_buf (by decide)
                        have hlen_full' := arrLensOk_merge hfr'.hdr.cfg hlen hlen' hout'
                        have hout_full' : ∀ a, a ∉ sweepApplyCoreArrs → vs' a = vs a := fun a ha =>
                          hout' a (fun hm => ha (assignUnitArrs_sub_sweepApplyCore hm))
                        have hval_p' : h'.values = h.values :=
                          (congrArg FullHdrCfg.values hcfg').symm
                        have hval_len' : vs'.values.length = 2 * h.max_vars.toNat := by
                          have h1 : vs'.values.length = expectedArrLen h' .values :=
                            hlen' .values (by decide)
                          have hmv' : h'.max_vars = h.max_vars :=
                            (congrArg FullHdrCfg.max_vars hcfg').symm
                          simpa [expectedArrLen, hmv'] using h1
                        have hvs_snd' : SweepValsSound F_cur h.cur_vars.toNat vs'.values := by
                          rw [← hcv']; exact sweepValsSound_of_core hw'.witness hw'.cur_level_zero
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hidx_pos : 0 < idx.toNat := by assumption
                              have hidx1 := applyCore_sub1_toNat hidx_pos
                              have hpos_eq : (start_off + (idx - 1)).toNat =
                                  start_off.toNat + (idx.toNat - 1) := by
                                rw [applyCore_add_toNat (by
                                  unfold dimacsBound at hE_acap_lt; rw [hidx1]; omega), hidx1]
                              have hpos_lt : (start_off + (idx - 1)).toNat < ks.arena.length := by
                                rw [harena_len, hpos_eq]; omega
                              have hpos_inb64 := applyCore_zext64_lt hpos_lt
                              dsimp only [Rkc] at hml
                              sym =>
                                fsteps_nogrp
                                · ftactic => rw [hidx1]; omega
                                · ftactic => exact ⟨by rw [hidx1]; omega, h', vs', hfr', hcv',
                                    hfl', hb', hw', hlen', hout', hml⟩
                                · ftactic =>
                                    have hpos_nat : start_off.toNat + (idx.toNat - 1) <
                                        ks.arena.length := by rw [← hpos_eq]; exact hpos_lt
                                    let cid := ks.arena[start_off.toNat + (idx.toNat - 1)]'hpos_nat
                                    have hcid_lt : cid.toNat < ks.nc.toNat := by
                                      have hng : ¬(ks.nc.toNat ≤ cid.toNat) := by assumption
                                      omega
                                    have hcid_clSz : cid.toNat < ks.clSz.length := by
                                      rw [hclSz_len]; exact Nat.lt_of_lt_of_le hcid_lt hnc_le
                                    have hcid_clOff : cid.toNat < ks.clOff.length := by
                                      rw [hclOff_len]; exact Nat.lt_of_lt_of_le hcid_lt hnc_le
                                    have hcid_inb64_s : ((ks.arena[start_off.toNat +
                                        (idx.toNat - 1)]'hpos_nat).setWidth 64).toNat <
                                        ks.clSz.length := applyCore_zext64_lt hcid_clSz
                                    have hcid_inb64_o : ((ks.arena[start_off.toNat +
                                        (idx.toNat - 1)]'hpos_nat).setWidth 64).toNat <
                                        ks.clOff.length := applyCore_zext64_lt hcid_clOff
                                    have hwf := hinv.clauses.cl_wf cid.toNat hcid_lt
                                    have hcsz_eq :
                                        ((ks.clSz[cid.toNat]'hcid_clSz) &&& 0x3FFF#32).toNat =
                                          kittenClauseSize ks cid.toNat := by
                                      unfold kittenClauseSize
                                      rw [List.getElem?_eq_getElem hcid_clSz, Option.getD_some]
                                    have hoff_eq : (ks.clOff[cid.toNat]'hcid_clOff).toNat =
                                        kittenClauseOff ks cid.toNat := by
                                      unfold kittenClauseOff
                                      rw [List.getElem?_eq_getElem hcid_clOff, Option.getD_some]
                                    dsimp only [Rcl] at hml
                                    rw [applyCore_au_split, hval_p'] at hml
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        let PostInner (sat : Bool) (n_zero unit : BitVec 32)
                                            (me : Mem 64) : Prop :=
                                          me = ml ∧
                                          (sat = false →
                                            (n_zero = 0#32 → (cnfOfClauses F_cur).Unsat) ∧
                                            (n_zero = 1#32 → unit.toNat < 2 * h.cur_vars.toNat ∧
                                              (cnfOfClauses F_cur).EntailsClause
                                                (cnfClause [unit.toNat])))
                                        refine wp_join_state
                                          (fun x : Bool × BitVec 32 × BitVec 32 × BitVec 32 =>
                                            (x.1, x.2.1, x.2.2.1, x.2.2.2, ()))
                                          (fun (sat, nz, u, _) me => PostInner sat nz u me) ?_ ?_
                                        · rintro _ ⟨sat, nz, u, _⟩ me ⟨hme, hpost⟩
                                          rw [Blocks.get_here]; subst me
                                          have hml_k : (Eq (h'.At hp) ⋆ applyCoreAuArrs h' vs' ⋆
                                              Rkc ⋆ Ridle) ml := by
                                            rw [← hval_p', ← applyCore_au_split] at hml; exact hml
                                          clear hml
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => rw [hidx1]; omega
                                            · ftactic =>
                                                exact ⟨by rw [hidx1]; omega, h', vs', hfr', hcv',
                                                  hfl', hb', hw', hlen', hout', hml_k⟩
                                            · ftactic =>
                                                rename_i _ hm_inc
                                                rw [applyCore_au_congr_hdr (h := h')
                                                  (h' := h'.set_inconsistent 1#64) rfl] at hm_inc
                                                have hsat_f : sat = false := by assumption
                                                have hnz0 : nz = 0#32 := by assumption
                                                have hunsat_cur := (hpost hsat_f).1 hnz0
                                                exact hQ false (h'.set_inconsistent 1#64) vs' _
                                                  (hfr'.trans (sweepDenseFrame_set_inconsistent
                                                    hw'.cur_level_zero 1#64)) hcv' hfl'
                                                  (sweepHdrBounds_set_inconsistent hb' 1#64)
                                                  (sweepCoreInvW_congr hw' rfl rfl rfl rfl
                                                    hw'.cur_level_zero rfl (fun _ => hunsat_cur)
                                                    rfl rfl rfl rfl rfl rfl rfl rfl rfl)
                                                  (arrLensOk_congr_hdr (by rfl) hlen_full')
                                                  hout_full' hscr'_eq
                                                  (fun _ => ⟨hw'.witness.ext_sound.2 hunsat_cur,
                                                    by simp [FullHdr.set_inconsistent]⟩)
                                                  (fun hc => absurd hc (by decide))
                                                  (hrepack _ _ _ hcfg' hscr'_eq
                                                    (sep_cast hm_inc
                                                      (by dsimp only [Rkc, Rcl, Ridle, k_ext_ptr,
                                                            k_ext_sl, k_pre]
                                                          simp only [sep_assoc])))
                                            · ftactic =>
                                                refine wp_join_state (fun _ : Unit => ())
                                                  (fun _ mnext => LoopInv (idx - 1) mnext) ?_ ?_
                                                · intro _ _ mnext hnext
                                                  rw [Blocks.get_here]
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic => rw [hidx1]; omega
                                                · intro Jafter hJafter
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        have hsat_f : sat = false := by assumption
                                                        have hnz1 : nz = 1#32 := by assumption
                                                        obtain ⟨hu_lt, hu_ent⟩ :=
                                                          (hpost hsat_f).2 hnz1
                                                        apply wp_call_of_spec
                                                        dsimp only [vals, Arg.val]
                                                        apply hAssignU
                                                        refine ⟨F0, F_cur, h', vs', Rkc ⋆ Ridle,
                                                          applyCore_assignUnit_ok hb' hw' hlen',
                                                          fun _ => hu_ent,
                                                          by rw [applyCore_au_eq] at hml_k
                                                             exact sep_cast hml_k
                                                               (by simp only [sep_assoc]), ?_⟩
                                                        intro ok te' pr' cl' ua' uf' inc' ta' ba'
                                                          hl' qsi' qss' qf' ql' vs'' m'' h'' hau
                                                          hm''
                                                        obtain ⟨hfr'', hb'', hw'', hout'',
                                                          hscr''⟩ :=
                                                          applyCore_assignUnit_post hfr' hb' hw'
                                                            hout' hau
                                                        have hm''_s : (Eq (h''.At hp) ⋆
                                                            applyCoreAuArrs h'' vs'' ⋆
                                                            Rkc ⋆ Ridle) m'' := by
                                                          rw [applyCore_au_eq]
                                                          exact sep_cast hm''
                                                            (by simp only [sep_assoc])
                                                        clear hm''
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              rename_i _ hm_sc
                                                              rw [applyCore_au_congr_hdr (h := h'')
                                                                (h' := h''.set_sweep_cnt
                                                                  (h''.sweep_cnt + 1#64)) rfl]
                                                                at hm_sc
                                                              exact hJafter () _
                                                                ⟨by rw [hidx1]; omega,
                                                                 h''.set_sweep_cnt
                                                                  (h''.sweep_cnt + 1#64),
                                                                 vs'', hfr''.trans
                                                                  (sweepDenseFrame_set_sweep_cnt
                                                                    hw''.cur_level_zero _),
                                                                 hcv', hfl',
                                                                 sweepHdrBounds_set_sweep_cnt hb''
                                                                  _,
                                                                 sweepCoreInvW_congr hw'' rfl rfl
                                                                  rfl rfl hw''.cur_level_zero rfl
                                                                  hw''.witness.inconsistent_sound
                                                                  rfl rfl rfl rfl rfl rfl rfl rfl
                                                                  rfl,
                                                                 arrLensOk_congr_hdr (by rfl)
                                                                  hau.ok_post.arr_lens,
                                                                 hout'', sep_cast hm_sc
                                                                  (by simp only [sep_assoc])⟩
                                                          · ftactic =>
                                                              have hokf : ok = false := by
                                                                assumption
                                                              have hout_f : ∀ a,
                                                                  a ∉ sweepApplyCoreArrs →
                                                                    vs'' a = vs a := fun a ha =>
                                                                hout'' a (fun hma => ha
                                                                  (assignUnitArrs_sub_sweepApplyCore
                                                                    hma))
                                                              exact hQ false h'' vs'' m'' hfr'' hcv'
                                                                hfl' hb'' hw''
                                                                (arrLensOk_merge hfr''.hdr.cfg hlen
                                                                  hau.ok_post.arr_lens hout'')
                                                                hout_f hscr''
                                                                (fun _ => hau.on_false_lt
                                                                  (hcv' ▸ hu_lt) hokf)
                                                                (fun hc => absurd hc (by decide))
                                                                (hrepack _ _ _ hfr''.hdr.cfg.symm
                                                                  hscr'' hm''_s)
                                                    · ftactic =>
                                                        exact hJafter () ml
                                                          ⟨by rw [hidx1]; omega, h', vs', hfr',
                                                           hcv', hfl', hb', hw', hlen', hout',
                                                           hml_k⟩
                                        · intro Jexit hJexit
                                          dsimp only [k_ext_ptr] at hml
                                          exact applyCore_inner_wp hE_eq hE_acap_lt hmv_30 hcv_le
                                            hval_len' harena_len hknv_le hkext_len hkext_get
                                            hkext_lt hinv hvs_snd' hcid_lt hcsz_eq hoff_eq
                                            (applyCore_inner_mem_cast hml)
                                            (fun sat nz u j hpost =>
                                              hJexit (sat, nz, u, j) ml ⟨rfl, hpost⟩)
                          · ftactic =>
                              by_cases hinc : h'.inconsistent = 0#64
                              · rw [show (h'.inconsistent == 0) = true by simp [hinc]]
                                exact hQ true h' vs' ml hfr' hcv' hfl' hb' hw' hlen_full' hout_full'
                                  hscr'_eq (fun hc => absurd hc (by decide)) (fun _ => hinc)
                                  (hrepack _ _ _ hcfg' hscr'_eq hml)
                              · rw [show (h'.inconsistent == 0) = false by simp [hinc]]
                                exact hQ false h' vs' ml hfr' hcv' hfl' hb' hw' hlen_full'
                                  hout_full' hscr'_eq
                                  (fun _ => ⟨sweepCoreInvW_unsat_of_inconsistent hw' hinc, hinc⟩)
                                  (fun hc => absurd hc (by decide))
                                  (hrepack _ _ _ hcfg' hscr'_eq hml)

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
