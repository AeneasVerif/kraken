/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Soundness of `kissat_sweep_add_imported_clause`
(`Proofs.Sweep.kissat_sweep_add_imported_clause`)

Proves `kissat_sweep_add_imported_clause_wp` against `sweepAddImportedSpec`:
1. Checks Kitten clause/arena headroom (`nc < max_cl`, `alen + sz ≤ acap`) before mutating `k_imp`,
   `k_ext`, `glue_used[35]`, or `lits`.
2. In the `xi < sz` import loop, lazily assigns fresh Kitten indices `ki := n_imp` whenever
   `k_imp[ci] == 0xFFFFFFFF`, preserving `countP`, surjectivity, `k_ext` prefix & nodup, and
   rewriting `lits[xi] := (ki << 1) | (lin & 1)`.
3. Lifts `KittenInv` along `ConeModelSet` contravariance and calls `kitten_add_clause`
   (`sweepKittenAddClauseSpec`), re-establishing `KittenLitsBounded n_imp'` and HWM monotonicity.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

private c0_subexpr_slice! addImpHeadSlice from kissat_sweep_add_imported_clause_body at [] cut
  [kScr at [to_call "kitten_max_vars", callSkip, to_jnz, jnzF]]

private c0_subexpr_slice! addImpScrSlice from kissat_sweep_add_imported_clause_body at
  [to_call "kitten_max_vars", callSkip, to_jnz, jnzF] cut
  [kCap at [to_load, loadSkip]]

private c0_subexpr_slice! addImpCapSlice from kissat_sweep_add_imported_clause_body at
  [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_load, loadSkip] cut
  [kSetup at [to_group, body 0, to_group, body 0]]

private c0_subexpr_slice! addImpSetupSlice from kissat_sweep_add_imported_clause_body at
  [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_load, loadSkip,
   to_group, body 0, to_group, body 0] cut
  [kLoop at [to_group]]

private c0_subexpr_slice! addImpLoopSlice from kissat_sweep_add_imported_clause_body at
  [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_load, loadSkip,
   to_group, body 0, to_group, body 0, to_group] cut
  [kIter at [to_group, body 0, to_jnz, jnzT],
   kTail at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr! addImpIterSub from kissat_sweep_add_imported_clause_body at
  [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_load, loadSkip,
   to_group, body 0, to_group, body 0, to_group, to_group, body 0, to_jnz, jnzT]

private c0_subexpr! addImpTailSub from kissat_sweep_add_imported_clause_body at
  [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_load, loadSkip,
   to_group, body 0, to_group, body 0, to_group, to_group, body 0, to_jnz, jnzF]

private noncomputable def addImpTailAst (hp lits_ptr : Val i64) (sz : Val i32)
    (pGu : Val i64) (n_imp : Val i32) : Expr Val Cont [.bool] :=
  addImpTailSub hp lits_ptr sz pGu n_imp

private noncomputable def addImpIterAst (lits_ptr pImp pExt pCone : Val i64)
    (Js : Tup Cont [[i32, i32]]) (n_imp xi : Val i32) : Expr Val Cont [.bool] :=
  addImpIterSub lits_ptr pImp pExt pCone Js n_imp xi

private noncomputable def addImpLoopAst (hp lits_ptr : Val i64) (sz : Val i32)
    (pGu pImp pExt pCone : Val i64) (n0 : Val i32) : Expr Val Cont [.bool] :=
  addImpLoopSlice sz n0
    (fun Js n_imp xi => addImpIterAst lits_ptr pImp pExt pCone Js n_imp xi)
    (fun n_imp => addImpTailAst hp lits_ptr sz pGu n_imp)

private noncomputable def addImpSetupAst (hp lits_ptr : Val i64) (sz mv_cap : Val i32)
    (pScr : Val i64) : Expr Val Cont [.bool] :=
  addImpSetupSlice hp mv_cap pScr fun pGu pImp pExt pCone n0 =>
    addImpLoopAst hp lits_ptr sz pGu pImp pExt pCone n0

private noncomputable def addImpCapAst (hp lits_ptr : Val i64) (sz mv_cap : Val i32)
    (pScr : Val i64) : Expr Val Cont [.bool] :=
  addImpCapSlice sz mv_cap pScr (addImpSetupAst hp lits_ptr sz mv_cap pScr)

private noncomputable def addImpScrAst (hp lits_ptr : Val i64) (sz mv_cap : Val i32) :
    Expr Val Cont [.bool] :=
  addImpScrSlice hp fun pScr => addImpCapAst hp lits_ptr sz mv_cap pScr

private noncomputable def addImpTopAst (hp lits_ptr : Val i64) (sz : Val i32) :
    Expr Val Cont [.bool] :=
  addImpHeadSlice hp fun mv_cap => addImpScrAst hp lits_ptr sz mv_cap

private theorem addImpTopAst_eq (hp lits_ptr : Val i64) (sz : Val i32) :
    kissat_sweep_add_imported_clause_body Val Cont (hp, lits_ptr, sz, ()) =
      addImpTopAst hp lits_ptr sz :=
  rfl

attribute [irreducible] addImpTailAst addImpIterAst addImpLoopAst addImpSetupAst
  addImpCapAst addImpScrAst addImpTopAst

/-! ## 1. Pure Arithmetic, `countP`, & `ConeModelSet` Helpers -/

private theorem addImp_arr_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepAddImportedArrs vs =
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf) := by
  unfold sweepAddImportedArrs ArrSet
  simp only [List.map, ArrSet.sepL, arrset_simp, sep_emp]; fperm

private theorem addImp_arr_set_eq (h : FullHdr) (vs : ArrVals) (gu' scr' : List (BitVec 32)) :
    ArrSet h sweepAddImportedArrs ((vs.set .glue_used gu').set .scratch_buf scr') =
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.glue_used gu' ⋆
        array (t := i32) h.scratch_buf scr') := by
  rw [addImp_arr_eq]; rfl

private theorem addImp_zext64_lt {x : BitVec 32} {n : Nat} (h : x.toNat < n) :
    (x.setWidth 64).toNat < n := by
  rw [Common.bv32_setWidth64_toNat]; exact h

private theorem addImp_pack_lit_toNat {ki lin : BitVec 32} (hki : ki.toNat < 2 ^ 30) :
    ((ki <<< (1 : Nat)) ||| (lin &&& 1#32)).toNat = 2 * ki.toNat + lin.toNat % 2 :=
  cone_bv32_shl1_or_and1 ki lin (Nat.lt_trans hki (by decide))

private theorem addImp_pack_div2_mod2 (k b : Nat) :
    (2 * k + b % 2) / 2 = k ∧ (2 * k + b % 2) % 2 = b % 2 :=
  ⟨by rw [Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt (Nat.mod_lt b Nat.zero_lt_two),
        Nat.add_zero],
   by rw [Nat.mul_add_mod, Nat.mod_mod]⟩

private theorem addImp_le_of_countP {n nv : Nat} {p : Nat → Bool}
    (h : n = (List.range nv).countP p) : n ≤ nv := by
  have hle := List.countP_le_length (p := p) (l := List.range nv)
  rw [List.length_range] at hle; exact h ▸ hle

private theorem addImp_ne_ff_of_lt {x : BitVec 32} {L : KittenLayout}
    (hL : L.Valid) (hx : x.toNat < L.maxV) : x ≠ 0xFFFFFFFF#32 := fun heq =>
  absurd (heq ▸ Nat.lt_of_lt_of_le hx hL.2.1) (by decide)

private theorem addImp_ofNat32_toNat {k : Nat} {L : KittenLayout}
    (hL : L.Valid) (hk : k < L.maxV) : (BitVec.ofNat 32 k).toNat = k :=
  Common.bv32_ofNat_toNat (Nat.lt_trans (Nat.lt_of_lt_of_le hk hL.2.1) (by decide))

private theorem addImp_countP_set_fresh {xs : List (BitVec 32)} {nv ci : Nat} {v : BitVec 32}
    (hci : ci < nv) (hxs_len : nv ≤ xs.length)
    (hff : xs[ci]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) (hne : v ≠ 0xFFFFFFFF#32) :
    (List.range nv).countP (fun i => (xs.set ci v)[i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) =
      (List.range nv).countP (fun i => xs[i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) + 1 ∧
    (List.range nv).countP (fun i => xs[i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) < nv := by
  have hgo : ∀ m ≤ nv,
      (List.range m).countP (fun i => (xs.set ci v)[i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) =
        (List.range m).countP (fun i => xs[i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) +
          (if ci < m then 1 else 0) ∧
      (List.range m).countP (fun i => xs[i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) +
        (if ci < m then 1 else 0) ≤ m := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨heq, hle⟩ := ih (Nat.le_of_succ_le hm)
      rw [List.range_succ, List.countP_append, List.countP_append,
        List.countP_cons, List.countP_cons, List.countP_nil, List.countP_nil, heq]
      by_cases hcm : ci = m
      · subst hcm
        rw [List.getElem?_set_self (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hm) hxs_len),
          Option.getD_some, hff, bne_iff_ne.mpr hne,
          ite_eq_right (Nat.lt_irrefl ci), ite_eq_left (Nat.lt_succ_self ci)]
        rw [ite_eq_right (Nat.lt_irrefl ci), Nat.add_zero] at hle
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        exact ⟨trivial, Nat.add_le_add_right hle 1⟩
      · rw [List.getElem?_set_ne hcm]
        have hif : (if ci < m + 1 then 1 else 0) = (if ci < m then 1 else 0) := by
          by_cases hlt : ci < m
          · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
          · rw [ite_eq_right hlt,
              ite_eq_right fun h1 => hlt (sweep_lt_of_lt_succ_ne h1 hcm)]
        rw [hif]
        cases (xs[m]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ⟨trivial, Nat.le_succ_of_le hle⟩
        · simp only [↓reduceIte, Nat.zero_add]
          exact ⟨Nat.add_right_comm _ _ 1,
            by rw [← Nat.add_right_comm _ _ 1]; exact Nat.add_le_add_right hle 1⟩
  obtain ⟨h1, h2⟩ := hgo nv (Nat.le_refl nv)
  simp only [hci, ↓reduceIte] at h1 h2
  exact ⟨h1, h2⟩

private theorem addImp_kittenInv_mono_P {L : KittenLayout} {P1 P2 : (Nat → Bool) → Prop}
    {ks : KittenState} (himp : ∀ β, P2 β → P1 β) (hinv : KittenInv L P1 ks) :
    KittenInv L P2 ks :=
  { heff := hinv.heff
    shapes := hinv.shapes
    clauses :=
      { hinv.clauses with
        cl_wf := fun cid hcid =>
          let h := hinv.clauses.cl_wf cid hcid
          ⟨h.1, h.2.1, fun β hβ => h.2.2.1 β (himp β hβ), h.2.2.2.1, h.2.2.2.2⟩
        incons_ok := fun hinc β hβ => hinv.clauses.incons_ok hinc β (himp β hβ) }
    watches := hinv.watches
    assign :=
      { hinv.assign with
        lvl0_ok := fun i hi hl0 =>
          let h := hinv.assign.lvl0_ok i hi hl0
          ⟨h.1, h.2.1, fun β hβ => h.2.2 β (himp β hβ)⟩ }
    reasons := hinv.reasons }

private theorem addImp_coneModelSet_mono {F_cur : List (List Nat)}
    {k0 k1 : List (BitVec 32)} {n0 n1 : Nat} (hle : n0 ≤ n1)
    (hpre : ∀ ki < n0, k1[ki]? = k0[ki]?) :
    ∀ β, ConeModelSet F_cur k1 n1 β → ConeModelSet F_cur k0 n0 β := by
  intro β ⟨α, hα, hβ⟩
  refine ⟨α, hα, fun i hi => ?_⟩
  rw [hβ i (Nat.lt_of_lt_of_le hi hle), hpre i hi]

private theorem addImp_entails_rewritten {F_cur : List (List Nat)}
    {cone_v k_ext xs xs' : List (BitVec 32)} {sz n_imp : Nat}
    (hsz_le : sz ≤ xs.length) (hxs'_len : xs'.length = xs.length)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause ((xs.take sz).map fun l =>
      2 * (cone_v[l.toNat / 2]?.getD 0#32).toNat + l.toNat % 2)))
    (hmap : ∀ t < sz,
      (xs'[t]?.getD 0#32).toNat < 2 * n_imp ∧
      k_ext[(xs'[t]?.getD 0#32).toNat / 2]? = cone_v[(xs[t]?.getD 0#32).toNat / 2]? ∧
      (xs'[t]?.getD 0#32).toNat % 2 = (xs[t]?.getD 0#32).toNat % 2) :
    kittenSemEntails (ConeModelSet F_cur k_ext n_imp) ((xs'.take sz).map BitVec.toNat) := by
  intro β ⟨α, hα, hβ⟩
  have hsat := (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp hent α hα)
  rcases hsat with ⟨gl, hgl_mem, hgl_true⟩
  rw [List.mem_map] at hgl_mem
  rcases hgl_mem with ⟨lin, hlin_mem, rfl⟩
  obtain ⟨t, ht_lt, ht_eq⟩ := List.getElem_of_mem hlin_mem
  have ht_sz : t < sz := Nat.lt_of_lt_of_le ht_lt (List.length_take_le _ _)
  have ht_xs : t < xs.length := Nat.lt_of_lt_of_le ht_sz hsz_le
  have hlin_at : xs[t]?.getD 0#32 = lin := by
    have h1 : (xs.take sz)[t]'ht_lt = xs[t]'ht_xs := List.getElem_take
    rw [ht_eq] at h1; rw [List.getElem?_eq_getElem ht_xs, Option.getD_some, h1]
  obtain ⟨hlt, hkext_eq, hmod_eq⟩ := hmap t ht_sz
  rw [hlin_at] at hkext_eq hmod_eq
  rw [clause_sat_cnfClause_iff]
  have ht_inb' : t < xs'.length := hxs'_len ▸ ht_xs
  let lo := xs'[t]'ht_inb'
  have hlo_get : xs'[t]?.getD 0#32 = lo := by
    rw [List.getElem?_eq_getElem ht_inb', Option.getD_some]
  rw [hlo_get] at hlt hkext_eq hmod_eq
  refine ⟨lo.toNat, ?_, ?_⟩
  · rw [List.mem_map]
    refine ⟨lo, ?_, rfl⟩
    have hlen' : (xs'.take sz).length = sz := List.length_take_of_le (hxs'_len ▸ hsz_le)
    have hget' : (xs'.take sz)[t]'(hlen'.symm ▸ ht_sz) = lo := List.getElem_take
    rw [← hget']; exact List.getElem_mem _
  · have hvar_gl : litVar (2 * (cone_v[lin.toNat / 2]?.getD 0#32).toNat + lin.toNat % 2) =
        (cone_v[lin.toNat / 2]?.getD 0#32).toNat := (addImp_pack_div2_mod2 _ _).1
    have hsgn_gl : litSign (2 * (cone_v[lin.toNat / 2]?.getD 0#32).toNat + lin.toNat % 2) =
        litSign lo.toNat := by unfold litSign; simp [(addImp_pack_div2_mod2 _ _).2, hmod_eq]
    rw [hvar_gl, hsgn_gl] at hgl_true
    have hvar_lo : litVar lo.toNat = lo.toNat / 2 := rfl
    rw [hvar_lo, hβ (lo.toNat / 2) (sweep_div2_lt hlt), hkext_eq]
    exact hgl_true

private theorem addImp_litsBounded_mono {M1 M2 : Nat} {ks : KittenState}
    (hle : M1 ≤ M2) (hb : KittenLitsBounded M1 ks) : KittenLitsBounded M2 ks :=
  have h2 : 2 * M1 ≤ 2 * M2 := Nat.mul_le_mul_left 2 hle
  ⟨fun cid hcid l hl => Nat.lt_of_lt_of_le (hb.1 cid hcid l hl) h2,
   fun w hw h2w => Nat.lt_of_lt_of_le (hb.2 w hw h2w) h2⟩

/-! ## 2. Scratch-Buffer Split / Join Helpers -/

private theorem addImp_k6Base_eq (L : KittenLayout) : L.k6Base = 1280 + L.maxV + L.maxV := by
  unfold KittenLayout.k6Base; rw [Nat.two_mul, Nat.add_assoc]

private theorem addImp_scrLen_kb (L : KittenLayout) : L.scrLen = L.k6Base + L.slabLen :=
  Nat.add_assoc L.k6Base L.k6Fixed L.acap

private theorem addImp_scrLen_eq (L : KittenLayout) :
    L.scrLen = 1280 + L.maxV + L.maxV + L.slabLen := by
  rw [addImp_scrLen_kb, addImp_k6Base_eq]

private theorem addImp_ptr_eqs {L : KittenLayout} (hL : L.Valid) (pScr : BitVec 64) :
    pScr + BitVec.ofNat 64 (4 * (1280 + L.maxV)) =
      (pScr + BitVec.ofNat 64 (4 * 1280)) + BitVec.setWidth 64 L.mv32 * 4#64 ∧
    pScr + BitVec.ofNat 64 (4 * (1280 + L.maxV + L.maxV)) = L.kPtr pScr := by
  refine ⟨?_, congrArg (fun k => pScr + BitVec.ofNat 64 (4 * k)) (addImp_k6Base_eq L).symm⟩
  rw [sweep_addr_u32 _ L.mv32 (kittenLayout_mv32_toNat hL), BitVec.add_assoc]
  congr 1; apply BitVec.eq_of_toNat_eq
  simp [Nat.mul_add, BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem addImp_scr_split {h : FullHdr} {L : KittenLayout} {scr : List (BitVec 32)}
    (hL : L.Valid) (hL_scr : L.scrLen = h.scratch_cap.toNat)
    (hscr_len : scr.length = h.scratch_cap.toNat) :
    let scr_pre := scr.take 1280
    let k_imp := (scr.drop 1280).take L.maxV
    let k_ext := (scr.drop (1280 + L.maxV)).take L.maxV
    let k_slab := scr.drop L.k6Base
    let pImp := h.scratch_buf + BitVec.ofNat 64 (4 * 1280)
    let pExt := pImp + BitVec.setWidth 64 L.mv32 * 4#64
    scr_pre.length = 1280 ∧ k_imp.length = L.maxV ∧ k_ext.length = L.maxV ∧
    k_slab.length = L.slabLen ∧
    (∀ i < L.maxV, k_imp[i]? = scr[1280 + i]?) ∧
    (∀ i < L.maxV, k_ext[i]? = scr[1280 + L.maxV + i]?) ∧
    array (t := i32) h.scratch_buf scr =
      (array (t := i32) h.scratch_buf scr_pre ⋆ array (t := i32) pImp k_imp ⋆
       array (t := i32) pExt k_ext ⋆ array (t := i32) (L.kPtr h.scratch_buf) k_slab) := by
  intro scr_pre k_imp k_ext k_slab pImp pExt
  have hscr_L : scr.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hkb_le : 1280 + L.maxV + L.maxV ≤ scr.length := by
    rw [hscr_L, addImp_scrLen_eq]; exact Nat.le_add_right _ _
  have h1280_mv_le : 1280 + L.maxV ≤ scr.length :=
    Nat.le_trans (Nat.le_add_right _ _) hkb_le
  have hpre_len : scr_pre.length = 1280 :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) h1280_mv_le)
  have himp_len : k_imp.length = L.maxV :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h1280_mv_le)
  have hext_len : k_ext.length = L.maxV :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hkb_le)
  have hslab_len : k_slab.length = L.slabLen := by
    dsimp only [k_slab]
    rw [List.length_drop, hscr_L, addImp_scrLen_kb, Nat.add_sub_cancel_left]
  have hcat : scr = scr_pre ++ k_imp ++ k_ext ++ k_slab := by
    have h1 : scr = scr.take 1280 ++ scr.drop 1280 := (List.take_append_drop 1280 scr).symm
    have h2 : scr.drop 1280 = (scr.drop 1280).take L.maxV ++ (scr.drop 1280).drop L.maxV :=
      (List.take_append_drop L.maxV _).symm
    have h3 : (scr.drop 1280).drop L.maxV = scr.drop (1280 + L.maxV) := List.drop_drop
    have h4 : scr.drop (1280 + L.maxV) =
        (scr.drop (1280 + L.maxV)).take L.maxV ++ (scr.drop (1280 + L.maxV)).drop L.maxV :=
      (List.take_append_drop L.maxV _).symm
    have h5 : (scr.drop (1280 + L.maxV)).drop L.maxV = scr.drop L.k6Base := by
      rw [List.drop_drop, ← addImp_k6Base_eq]
    rw [h5] at h4; rw [h3, h4] at h2; rw [h2] at h1
    simpa only [List.append_assoc, scr_pre, k_imp, k_ext, k_slab] using h1
  obtain ⟨hpExt_eq, hpK_eq⟩ := addImp_ptr_eqs hL h.scratch_buf
  have harr : array (t := i32) h.scratch_buf scr =
      (array (t := i32) h.scratch_buf scr_pre ⋆ array (t := i32) pImp k_imp ⋆
       array (t := i32) pExt k_ext ⋆ array (t := i32) (L.kPtr h.scratch_buf) k_slab) := by
    conv => lhs; rw [hcat]
    rw [array_append, array_append, array_append, hpre_len, List.length_append, hpre_len,
      himp_len, List.length_append, List.length_append, hpre_len, himp_len, hext_len]
    change (array (t := i32) h.scratch_buf scr_pre ⋆
      array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * 1280)) k_imp ⋆
      array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV))) k_ext ⋆
      array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV + L.maxV))) k_slab) = _
    rw [hpExt_eq, hpK_eq]
  refine ⟨hpre_len, himp_len, hext_len, hslab_len,
    fun i hi => by dsimp only [k_imp]; rw [List.getElem?_take_of_lt hi, List.getElem?_drop],
    fun i hi => by dsimp only [k_ext]; rw [List.getElem?_take_of_lt hi, List.getElem?_drop],
    harr⟩

private theorem addImp_scr_join {h : FullHdr} {L : KittenLayout}
    {scr scr_pre k_imp' k_ext' k_slab : List (BitVec 32)}
    (hL : L.Valid) (hL_scr : L.scrLen = h.scratch_cap.toNat)
    (hpre_len : scr_pre.length = 1280) (himp_len : k_imp'.length = L.maxV)
    (hext_len : k_ext'.length = L.maxV) (hslab_eq : k_slab = scr.drop L.k6Base)
    (hslab_len : k_slab.length = L.slabLen) :
    let scr1 := scr_pre ++ k_imp' ++ k_ext' ++ k_slab
    let pImp := h.scratch_buf + BitVec.ofNat 64 (4 * 1280)
    let pExt := pImp + BitVec.setWidth 64 L.mv32 * 4#64
    scr1.length = h.scratch_cap.toNat ∧
    kittenStateOfScratch L scr1 = kittenStateOfScratch L scr ∧
    sweepKExt L scr1 = k_ext' ∧
    (∀ i < L.maxV, scr1[1280 + i]? = k_imp'[i]?) ∧
    (∀ i < L.maxV, scr1[1280 + L.maxV + i]? = k_ext'[i]?) ∧
    array (t := i32) h.scratch_buf scr1 =
      (array (t := i32) h.scratch_buf scr_pre ⋆ array (t := i32) pImp k_imp' ⋆
       array (t := i32) pExt k_ext' ⋆ array (t := i32) (L.kPtr h.scratch_buf) k_slab) := by
  intro scr1 pImp pExt
  have hlen1 : scr1.length = h.scratch_cap.toNat := by
    dsimp only [scr1]; simp only [List.length_append, hpre_len, himp_len, hext_len, hslab_len]
    rw [← addImp_scrLen_eq, hL_scr]
  have hbase_len : (scr_pre ++ k_imp' ++ k_ext').length = L.k6Base := by
    simp only [List.length_append, hpre_len, himp_len, hext_len, ← addImp_k6Base_eq]
  have hks1 : kittenStateOfScratch L scr1 = kittenStateOfScratch L scr := by
    unfold kittenStateOfScratch scr1
    rw [List.drop_append, List.drop_eq_nil_of_le (hbase_len ▸ Nat.le_refl _),
      hbase_len, Nat.sub_self, List.drop_zero, List.nil_append, hslab_eq]
  have himp_at : ∀ i < L.maxV, scr1[1280 + i]? = k_imp'[i]? := fun i hi => by
    have hlt1 : 1280 + i < 1280 + L.maxV := Nat.add_lt_add_left hi 1280
    dsimp only [scr1]
    rw [List.getElem?_append_left (by
          simp only [List.length_append, hpre_len, himp_len, hext_len]
          exact Nat.lt_of_lt_of_le hlt1 (Nat.le_add_right _ _)),
      List.getElem?_append_left (by simp only [List.length_append, hpre_len, himp_len]; exact hlt1),
      List.getElem?_append_right (by rw [hpre_len]; exact Nat.le_add_right 1280 i), hpre_len]
    simp
  have hext_at : ∀ i < L.maxV, scr1[1280 + L.maxV + i]? = k_ext'[i]? := fun i hi => by
    dsimp only [scr1]
    rw [List.getElem?_append_left (by
          simp only [List.length_append, hpre_len, himp_len, hext_len]
          exact Nat.add_lt_add_left hi _),
      List.getElem?_append_right (by
          simp only [List.length_append, hpre_len, himp_len]
          exact Nat.le_add_right _ i)]
    simp [hpre_len, himp_len]
  have hkext1 : sweepKExt L scr1 = k_ext' :=
    List.ext_getElem? fun i => by
      unfold sweepKExt
      by_cases hi : i < L.maxV
      · rw [List.getElem?_take_of_lt hi, List.getElem?_drop, hext_at i hi]
      · have hge := Nat.le_of_not_lt hi
        rw [List.getElem?_eq_none (Nat.le_trans (List.length_take_le _ _) hge),
          List.getElem?_eq_none (hext_len ▸ hge)]
  obtain ⟨hpExt_eq, hpK_eq⟩ := addImp_ptr_eqs hL h.scratch_buf
  have harr : array (t := i32) h.scratch_buf scr1 =
      (array (t := i32) h.scratch_buf scr_pre ⋆ array (t := i32) pImp k_imp' ⋆
       array (t := i32) pExt k_ext' ⋆ array (t := i32) (L.kPtr h.scratch_buf) k_slab) := by
    dsimp only [scr1]
    rw [array_append, array_append, array_append, hpre_len, List.length_append, hpre_len,
      himp_len, List.length_append, List.length_append, hpre_len, himp_len, hext_len]
    change (array (t := i32) h.scratch_buf scr_pre ⋆
      array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * 1280)) k_imp' ⋆
      array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV))) k_ext' ⋆
      array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV + L.maxV))) k_slab) = _
    rw [hpExt_eq, hpK_eq]
  exact ⟨hlen1, hks1, hkext1, himp_at, hext_at, harr⟩

private theorem addImp_map_getD_range (xs : List (BitVec 32)) :
    ∀ n ≤ xs.length, (List.range n).map (fun j => xs[j]?.getD 0#32) = xs.take n
  | 0, _ => rfl
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, addImp_map_getD_range xs n (Nat.le_of_succ_le hn),
      List.take_add_one]
    dsimp only [List.map]
    rw [List.getElem?_eq_getElem (Nat.lt_of_succ_le hn)]
    rfl

private theorem addImp_hdr_split {L : KittenLayout} {E : KittenSub} {pK : BitVec 64}
    {k_slab : List (BitVec 32)} {ks : KittenState}
    (hE : E.Valid) (hEc : E.cap = L) (hslab_len : k_slab.length = L.slabLen)
    (hks_eq : ks = KittenState.ofSlabAt E k_slab) :
    (kittenHdrWords ks).length = 32 ∧
    (∀ h32 : 1 < (kittenHdrWords ks).length, (kittenHdrWords ks)[1]'h32 = ks.nc) ∧
    (∀ h32 : 13 < (kittenHdrWords ks).length, (kittenHdrWords ks)[13]'h32 = ks.alen) ∧
    (∀ h32 : 14 < (kittenHdrWords ks).length, (kittenHdrWords ks)[14]'h32 = ks.acap) ∧
    (∀ h32 : 23 < (kittenHdrWords ks).length, (kittenHdrWords ks)[23]'h32 = ks.max_cl) ∧
    array (t := i32) pK k_slab =
      (array (t := i32) pK (kittenHdrWords ks) ⋆
       array (t := i32) (pK + BitVec.ofNat 64 (4 * 32)) (k_slab.drop 32)) := by
  have hsh : ks.ShapesOk E := by
    rw [hks_eq]; exact kittenShapesOk_ofSlabAt_eq hE (hEc ▸ hslab_len)
  have hkh_len : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h25_le : 25 ≤ k_slab.length := by
    rw [hslab_len]
    exact Nat.le_trans (by decide : 25 ≤ 32)
      (Nat.le_trans (Nat.le_add_right 32 (40 * L.maxV)) (Nat.le_add_right L.k6Fixed L.acap))
  have htake_eq : k_slab.take 32 = kittenHdrWords ks := by
    rw [hks_eq]
    have h25 := addImp_map_getD_range k_slab 25 h25_le
    have hcat : k_slab.take 32 = k_slab.take 25 ++ (k_slab.drop 25).take 7 := by
      simpa only [show 25 + 7 = 32 from rfl] using (List.take_add (l := k_slab) (i := 25) (j := 7))
    rw [hcat, ← h25]; rfl
  have harr : array (t := i32) pK k_slab =
      (array (t := i32) pK (kittenHdrWords ks) ⋆
       array (t := i32) (pK + BitVec.ofNat 64 (4 * 32)) (k_slab.drop 32)) := by
    conv => lhs; rw [← List.take_append_drop 32 k_slab, htake_eq]
    rw [array_append, hkh_len]; rfl
  exact ⟨hkh_len, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, harr⟩

/-! ## 3. Import-Loop Invariant & Step Lemmas -/

private def AddImpInv (h : FullHdr) (L : KittenLayout) (vs : ArrVals)
    (nv_cone n_imp0 : Nat) (k_ext0 xs : List (BitVec 32)) (sz xi n_imp : BitVec 32)
    (k_imp' k_ext' xs' : List (BitVec 32)) : Prop :=
  (xi.toNat ≤ sz.toNat ∧ n_imp0 ≤ n_imp.toNat ∧
    k_imp'.length = L.maxV ∧ k_ext'.length = L.maxV) ∧
  (xs'.length = xs.length ∧
    n_imp.toNat = (List.range nv_cone).countP
      (fun i => k_imp'[i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) ∧
    (∀ ki < n_imp.toNat, ∃ i < nv_cone, k_imp'[i]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 ki) ∧
    (∀ ki < n_imp0, k_ext'[ki]? = k_ext0[ki]?)) ∧
  ((∀ i < nv_cone,
      let ki := k_imp'[i]?.getD 0xFFFFFFFF#32
      ki = 0xFFFFFFFF#32 ∨ (ki.toNat < n_imp.toNat ∧ k_ext'[ki.toNat]? = vs.work_stk1[i]?)) ∧
    (∀ ki < n_imp.toNat, (k_ext'[ki]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
    (∀ a < n_imp.toNat, ∀ b < n_imp.toNat, a ≠ b → k_ext'[a]? ≠ k_ext'[b]?)) ∧
  ((∀ t, xi.toNat ≤ t → t < sz.toNat → xs'[t]? = xs[t]?) ∧
    (∀ t < xi.toNat,
      (xs'[t]?.getD 0#32).toNat < 2 * n_imp.toNat ∧
      k_ext'[(xs'[t]?.getD 0#32).toNat / 2]? = vs.work_stk1[(xs[t]?.getD 0#32).toNat / 2]? ∧
      (xs'[t]?.getD 0#32).toNat % 2 = (xs[t]?.getD 0#32).toNat % 2) ∧
    (∀ ki, n_imp0 ≤ ki → ki < n_imp.toNat →
      ∃ t < xi.toNat, (xs'[t]?.getD 0#32).toNat / 2 = ki))

namespace AddImpInv

private theorem xi_le {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') : xi.toNat ≤ sz.toNat := hi.1.1
private theorem n_imp_ge {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') : n0 ≤ n.toNat := hi.1.2.1
private theorem kimp_len {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') : ki.length = L.maxV := hi.1.2.2.1
private theorem kext_len {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') : ke.length = L.maxV := hi.1.2.2.2
private theorem xs'_len {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') : xs'.length = xs.length := hi.2.1.1
private theorem count_eq {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') :
    n.toNat = (List.range nv).countP (fun i => ki[i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) :=
  hi.2.1.2.1
private theorem surj {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') :
    ∀ k < n.toNat, ∃ i < nv, ki[i]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 k := hi.2.1.2.2.1
private theorem kext_pre {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') :
    ∀ k < n0, ke[k]? = ke0[k]? := hi.2.1.2.2.2
private theorem kimp_ok {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') :
    ∀ i < nv, let k := ki[i]?.getD 0xFFFFFFFF#32
      k = 0xFFFFFFFF#32 ∨ (k.toNat < n.toNat ∧ ke[k.toNat]? = vs.work_stk1[i]?) := hi.2.2.1.1
private theorem kext_lt {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') :
    ∀ k < n.toNat, (ke[k]?.getD 0#32).toNat < h.cur_vars.toNat := hi.2.2.1.2.1
private theorem kext_nodup {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') :
    ∀ a < n.toNat, ∀ b < n.toNat, a ≠ b → ke[a]? ≠ ke[b]? := hi.2.2.1.2.2
private theorem xs'_suf {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') :
    ∀ t, xi.toNat ≤ t → t < sz.toNat → xs'[t]? = xs[t]? := hi.2.2.2.1
private theorem xs'_pre {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') :
    ∀ t < xi.toNat, (xs'[t]?.getD 0#32).toNat < 2 * n.toNat ∧
      ke[(xs'[t]?.getD 0#32).toNat / 2]? = vs.work_stk1[(xs[t]?.getD 0#32).toNat / 2]? ∧
      (xs'[t]?.getD 0#32).toNat % 2 = (xs[t]?.getD 0#32).toNat % 2 := hi.2.2.2.2.1
private theorem fresh_seen {h L vs nv n0 ke0 xs sz xi n ki ke xs'}
    (hi : AddImpInv h L vs nv n0 ke0 xs sz xi n ki ke xs') :
    ∀ k, n0 ≤ k → k < n.toNat → ∃ t < xi.toNat, (xs'[t]?.getD 0#32).toNat / 2 = k := hi.2.2.2.2.2

end AddImpInv

private theorem addImp_ci_lt_ws {h : FullHdr} {L : KittenLayout} {vs : ArrVals}
    {nv_cone n_imp0 : Nat} {k_ext0 xs k_imp' k_ext' xs' : List (BitVec 32)}
    {sz xi n_imp : BitVec 32}
    (hnv_cv : nv_cone ≤ h.cur_vars.toNat) (hws1_len : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hxs_b : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * nv_cone)
    (hinv : AddImpInv h L vs nv_cone n_imp0 k_ext0 xs sz xi n_imp k_imp' k_ext' xs')
    (hxi_lt : xi.toNat < sz.toNat) (hxi_inb : xi.toNat < xs'.length) :
    ((xs'[xi.toNat]'hxi_inb) >>> (1 : Nat)).toNat < vs.work_stk1.length := by
  have h1 := hinv.xs'_suf xi.toNat (Nat.le_refl _) hxi_lt
  rw [List.getElem?_eq_getElem hxi_inb] at h1
  have h2 := hxs_b xi.toNat hxi_lt; rw [← h1, Option.getD_some] at h2
  rw [hws1_len, Common.bv32_shr1_toNat]
  exact sweep_lt_2mul (Nat.lt_of_lt_of_le (sweep_div2_lt h2) (Nat.le_trans hnv_cv hcv_le))

private theorem addImp_inv_step_alloc {h : FullHdr} {L : KittenLayout} {vs : ArrVals}
    {nv_cone n_imp0 : Nat} {k_ext0 xs k_imp' k_ext' xs' : List (BitVec 32)}
    {sz xi n_imp : BitVec 32}
    (hL : L.Valid) (hnv_L : nv_cone ≤ L.maxV) (hnv_cv : nv_cone ≤ h.cur_vars.toNat)
    (hws1_len : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hcone_lt : ∀ i < nv_cone, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hcone_nd : ∀ i < nv_cone, ∀ j < nv_cone, i ≠ j → vs.work_stk1[i]? ≠ vs.work_stk1[j]?)
    (_hsz_le : sz.toNat ≤ xs.length)
    (hxs_b : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * nv_cone)
    (hinv : AddImpInv h L vs nv_cone n_imp0 k_ext0 xs sz xi n_imp k_imp' k_ext' xs')
    (hxi_lt : xi.toNat < sz.toNat)
    (hxi_inb : xi.toNat < xs'.length)
    (hci_inb : ((xs'[xi.toNat]'hxi_inb) >>> (1 : Nat)).toNat < k_imp'.length)
    (hki_ff : k_imp'[((xs'[xi.toNat]'hxi_inb) >>> (1 : Nat)).toNat]'hci_inb = 0xFFFFFFFF#32) :
    let lin := xs'[xi.toNat]'hxi_inb
    let ci := (lin >>> (1 : Nat)).toNat
    have hci_ws : ci < vs.work_stk1.length :=
      addImp_ci_lt_ws hnv_cv hws1_len hcv_le hxs_b hinv hxi_lt hxi_inb
    let k_imp'' := k_imp'.set ci n_imp
    let k_ext'' := k_ext'.set n_imp.toNat (vs.work_stk1[ci]'hci_ws)
    let lo := (n_imp <<< (1 : Nat)) ||| (lin &&& 1#32)
    let xs'' := xs'.set xi.toNat lo
    n_imp.toNat < L.maxV ∧
    AddImpInv h L vs nv_cone n_imp0 k_ext0 xs sz (xi + 1) (n_imp + 1) k_imp'' k_ext'' xs'' := by
  intro lin ci hci_ws k_imp'' k_ext'' lo xs''
  have hlin_eq : xs[xi.toNat]?.getD 0#32 = lin := by
    have h1 := hinv.xs'_suf xi.toNat (Nat.le_refl _) hxi_lt
    rw [List.getElem?_eq_getElem hxi_inb] at h1; rw [← h1]; rfl
  have hci_eq : ci = lin.toNat / 2 := Common.bv32_shr1_toNat lin
  have hci_nv : ci < nv_cone := hci_eq ▸ sweep_div2_lt (hlin_eq ▸ hxs_b xi.toNat hxi_lt)
  have hff_get : k_imp'[ci]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem hci_inb, Option.getD_some]; exact hki_ff
  have hn_lt_nv : n_imp.toNat < nv_cone := by
    rw [hinv.count_eq]
    exact (addImp_countP_set_fresh hci_nv (hinv.kimp_len.symm ▸ hnv_L) hff_get
      (by decide : (0 : BitVec 32) ≠ 0xFFFFFFFF#32)).2
  have hn_lt_L : n_imp.toNat < L.maxV := Nat.lt_of_lt_of_le hn_lt_nv hnv_L
  have hn_ne_ff : n_imp ≠ 0xFFFFFFFF#32 := addImp_ne_ff_of_lt hL hn_lt_L
  have hcnt := (addImp_countP_set_fresh hci_nv (hinv.kimp_len.symm ▸ hnv_L) hff_get hn_ne_ff).1
  have hn1 : (n_imp + 1).toNat = n_imp.toNat + 1 :=
    Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.lt_of_lt_of_le hn_lt_L hL.2.1) (by decide))
  have hxi1 : (xi + 1).toNat = xi.toNat + 1 := sweep_bv32_add1_of_lt hxi_lt
  have hlo_nat : lo.toNat = 2 * n_imp.toNat + lin.toNat % 2 :=
    addImp_pack_lit_toNat (Nat.lt_trans (Nat.lt_of_lt_of_le hn_lt_L hL.2.1) (by decide))
  have hci_ws_get : some (vs.work_stk1[ci]'hci_ws) = vs.work_stk1[ci]? :=
    (List.getElem?_eq_getElem hci_ws).symm
  have hn_kext_lt : n_imp.toNat < k_ext'.length := hinv.kext_len.symm ▸ hn_lt_L
  have hfresh_ne : ∀ x < n_imp.toNat, k_ext''[n_imp.toNat]? ≠ k_ext''[x]? := fun x hx => by
    dsimp only [k_ext'']
    rw [List.getElem?_set_self hn_kext_lt, List.getElem?_set_ne (Nat.ne_of_gt hx), hci_ws_get]
    obtain ⟨j, hj_nv, hj_eq⟩ := hinv.surj x hx
    have hx_L : x < L.maxV := Nat.lt_trans hx hn_lt_L
    have hx_ne_ff : BitVec.ofNat 32 x ≠ 0xFFFFFFFF#32 :=
      addImp_ne_ff_of_lt hL (by rw [addImp_ofNat32_toNat hL hx_L]; exact hx_L)
    have hj_ne : j ≠ ci := fun heq => hx_ne_ff (by rw [← hj_eq, heq, hff_get])
    rcases hinv.kimp_ok j hj_nv with hff | ⟨_, hget⟩
    · exact absurd (hj_eq.symm.trans hff) hx_ne_ff
    · rw [hj_eq, addImp_ofNat32_toNat hL hx_L] at hget
      rw [hget]; exact hcone_nd ci hci_nv j hj_nv hj_ne.symm
  refine ⟨hn_lt_L,
    ⟨⟨by rw [hxi1]; exact hxi_lt,
      by rw [hn1]; exact Nat.le_succ_of_le hinv.n_imp_ge,
      by simp [k_imp'', hinv.kimp_len],
      by simp [k_ext'', hinv.kext_len]⟩,
    ⟨by simp [xs'', hinv.xs'_len],
      by rw [hn1, hinv.count_eq]; exact hcnt.symm,
      fun ki hki => ?_,
      fun ki hki => ?_⟩,
    ⟨fun i hi => ?_,
      fun ki hki => ?_,
      fun a ha b hb hab => ?_⟩,
    ⟨fun t ht1 ht2 => ?_,
      fun t ht => ?_,
      fun ki hki1 hki2 => ?_⟩⟩⟩
  · rw [hn1] at hki
    by_cases hke : ki = n_imp.toNat
    · subst hke; refine ⟨ci, hci_nv, ?_⟩
      dsimp only [k_imp'']; rw [List.getElem?_set_self hci_inb, Option.getD_some]; simp
    · have hki_lt := sweep_lt_of_lt_succ_ne hki hke
      obtain ⟨i, hi_nv, hi_eq⟩ := hinv.surj ki hki_lt
      have hki_L := Nat.lt_trans hki_lt hn_lt_L
      have hne_ci : i ≠ ci := fun heq =>
        addImp_ne_ff_of_lt hL (by rw [addImp_ofNat32_toNat hL hki_L]; exact hki_L)
          (by rw [← hi_eq, heq, hff_get])
      exact ⟨i, hi_nv, by dsimp only [k_imp'']; rw [List.getElem?_set_ne hne_ci.symm]; exact hi_eq⟩
  · dsimp only [k_ext'']
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hki hinv.n_imp_ge))]
    exact hinv.kext_pre ki hki
  · dsimp only [k_imp'', k_ext'']
    by_cases hic : i = ci
    · subst hic
      rw [List.getElem?_set_self hci_inb, Option.getD_some]
      exact Or.inr ⟨by rw [hn1]; exact Nat.lt_succ_self _,
        by rw [List.getElem?_set_self hn_kext_lt]; exact hci_ws_get⟩
    · rw [List.getElem?_set_ne (Ne.symm hic)]
      rcases hinv.kimp_ok i hi with hff | ⟨hlt, hget⟩
      · exact Or.inl hff
      · exact Or.inr ⟨by rw [hn1]; exact Nat.lt_succ_of_lt hlt,
          by rw [List.getElem?_set_ne (Nat.ne_of_gt hlt)]; exact hget⟩
  · rw [hn1] at hki; dsimp only [k_ext'']
    by_cases hke : ki = n_imp.toNat
    · subst hke
      rw [List.getElem?_set_self hn_kext_lt, Option.getD_some]
      have hc := hcone_lt ci hci_nv
      rwa [List.getElem?_eq_getElem hci_ws, Option.getD_some] at hc
    · rw [List.getElem?_set_ne (Ne.symm hke)]
      exact hinv.kext_lt ki (sweep_lt_of_lt_succ_ne hki hke)
  · rw [hn1] at ha hb
    by_cases han : a = n_imp.toNat
    · subst han; exact hfresh_ne b (sweep_lt_of_lt_succ_ne hb hab.symm)
    · by_cases hbn : b = n_imp.toNat
      · subst hbn; exact (hfresh_ne a (sweep_lt_of_lt_succ_ne ha hab)).symm
      · dsimp only [k_ext'']
        rw [List.getElem?_set_ne (Ne.symm han), List.getElem?_set_ne (Ne.symm hbn)]
        exact hinv.kext_nodup a (sweep_lt_of_lt_succ_ne ha han) b (sweep_lt_of_lt_succ_ne hb hbn)
          hab
  · rw [hxi1] at ht1; dsimp only [xs'']
    rw [List.getElem?_set_ne (Nat.ne_of_lt ht1)]
    exact hinv.xs'_suf t (Nat.le_of_succ_le ht1) ht2
  · rw [hxi1] at ht; dsimp only [xs'', k_ext'']
    by_cases hte : t = xi.toNat
    · subst hte
      rw [List.getElem?_set_self hxi_inb, Option.getD_some, hlo_nat, hlin_eq]
      obtain ⟨hdiv, hmod⟩ := addImp_pack_div2_mod2 n_imp.toNat lin.toNat
      rw [hdiv, hmod, List.getElem?_set_self hn_kext_lt, hci_ws_get, hci_eq]
      exact ⟨hn1 ▸ sweep_2mul_lt_of_lt (Nat.lt_succ_self _) _ (Nat.mod_lt _ Nat.zero_lt_two),
        rfl, rfl⟩
    · rw [List.getElem?_set_ne (Ne.symm hte)]
      obtain ⟨hlt, hget, hmod⟩ := hinv.xs'_pre t (sweep_lt_of_lt_succ_ne ht hte)
      rw [List.getElem?_set_ne (Nat.ne_of_gt (sweep_div2_lt hlt))]
      exact ⟨hn1 ▸ Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 (Nat.le_succ _)), hget, hmod⟩
  · rw [hn1] at hki2
    by_cases hke : ki = n_imp.toNat
    · subst hke
      refine ⟨xi.toNat, by rw [hxi1]; exact Nat.lt_succ_self _, ?_⟩
      dsimp only [xs'']
      rw [List.getElem?_set_self hxi_inb, Option.getD_some, hlo_nat]
      exact (addImp_pack_div2_mod2 _ _).1
    · obtain ⟨t, ht_lt, ht_eq⟩ := hinv.fresh_seen ki hki1 (sweep_lt_of_lt_succ_ne hki2 hke)
      refine ⟨t, by rw [hxi1]; exact Nat.lt_succ_of_lt ht_lt, ?_⟩
      dsimp only [xs'']; rw [List.getElem?_set_ne (Nat.ne_of_gt ht_lt)]; exact ht_eq

private theorem addImp_inv_step_reuse {h : FullHdr} {L : KittenLayout} {vs : ArrVals}
    {nv_cone n_imp0 : Nat} {k_ext0 xs k_imp' k_ext' xs' : List (BitVec 32)}
    {sz xi n_imp : BitVec 32}
    (hL : L.Valid) (hnv_L : nv_cone ≤ L.maxV)
    (hxs_b : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * nv_cone)
    (hinv : AddImpInv h L vs nv_cone n_imp0 k_ext0 xs sz xi n_imp k_imp' k_ext' xs')
    (hxi_lt : xi.toNat < sz.toNat) (hxi_inb : xi.toNat < xs'.length)
    (hci_inb : ((xs'[xi.toNat]'hxi_inb) >>> (1 : Nat)).toNat < k_imp'.length)
    (hki_ne : k_imp'[((xs'[xi.toNat]'hxi_inb) >>> (1 : Nat)).toNat]'hci_inb ≠ 0xFFFFFFFF#32) :
    let lin := xs'[xi.toNat]'hxi_inb
    let ki := k_imp'[(lin >>> (1 : Nat)).toNat]'hci_inb
    let lo := (ki <<< (1 : Nat)) ||| (lin &&& 1#32)
    AddImpInv h L vs nv_cone n_imp0 k_ext0 xs sz (xi + 1) n_imp k_imp' k_ext'
      (xs'.set xi.toNat lo) := by
  intro lin ki lo
  have hlin_eq : xs[xi.toNat]?.getD 0#32 = lin := by
    have h1 := hinv.xs'_suf xi.toNat (Nat.le_refl _) hxi_lt
    rw [List.getElem?_eq_getElem hxi_inb] at h1; rw [← h1]; rfl
  have hci_eq : (lin >>> (1 : Nat)).toNat = lin.toNat / 2 := Common.bv32_shr1_toNat lin
  have hci_nv : (lin >>> (1 : Nat)).toNat < nv_cone :=
    hci_eq ▸ sweep_div2_lt (hlin_eq ▸ hxs_b xi.toNat hxi_lt)
  have hki_get : k_imp'[(lin >>> (1 : Nat)).toNat]?.getD 0xFFFFFFFF#32 = ki := by
    rw [List.getElem?_eq_getElem hci_inb, Option.getD_some]
  have hki_ok := hinv.kimp_ok _ hci_nv
  rw [hki_get] at hki_ok
  rcases hki_ok with hff | ⟨hki_lt, hkext_eq⟩
  · exact absurd hff hki_ne
  have hn_le_L : n_imp.toNat ≤ L.maxV :=
    Nat.le_trans (addImp_le_of_countP hinv.count_eq) hnv_L
  have hlo_nat : lo.toNat = 2 * ki.toNat + lin.toNat % 2 :=
    addImp_pack_lit_toNat (Nat.lt_trans (Nat.lt_of_lt_of_le hki_lt
      (Nat.le_trans hn_le_L hL.2.1)) (by decide))
  have hxi1 : (xi + 1).toNat = xi.toNat + 1 := sweep_bv32_add1_of_lt hxi_lt
  refine ⟨⟨by rw [hxi1]; exact hxi_lt, hinv.n_imp_ge, hinv.kimp_len, hinv.kext_len⟩,
    ⟨by simp [hinv.xs'_len], hinv.count_eq, hinv.surj, hinv.kext_pre⟩,
    ⟨hinv.kimp_ok, hinv.kext_lt, hinv.kext_nodup⟩,
    ⟨fun t ht1 ht2 => ?_, fun t ht => ?_, fun k hk1 hk2 => ?_⟩⟩
  · rw [hxi1] at ht1
    rw [List.getElem?_set_ne (Nat.ne_of_lt ht1)]
    exact hinv.xs'_suf t (Nat.le_of_succ_le ht1) ht2
  · rw [hxi1] at ht
    by_cases hte : t = xi.toNat
    · subst hte
      rw [List.getElem?_set_self hxi_inb, Option.getD_some, hlo_nat, hlin_eq]
      obtain ⟨hdiv, hmod⟩ := addImp_pack_div2_mod2 ki.toNat lin.toNat
      rw [hdiv, hmod, hkext_eq, hci_eq]
      exact ⟨sweep_2mul_lt_of_lt hki_lt _ (Nat.mod_lt _ Nat.zero_lt_two), rfl, rfl⟩
    · rw [List.getElem?_set_ne (Ne.symm hte)]
      exact hinv.xs'_pre t (sweep_lt_of_lt_succ_ne ht hte)
  · obtain ⟨t, ht_lt, ht_eq⟩ := hinv.fresh_seen k hk1 hk2
    refine ⟨t, by rw [hxi1]; exact Nat.lt_succ_of_lt ht_lt, ?_⟩
    rw [List.getElem?_set_ne (Nat.ne_of_gt ht_lt)]; exact ht_eq

private theorem addImp_inv_init {h : FullHdr} {L : KittenLayout} {vs : ArrVals}
    {nv_cone : Nat} {k_imp0 k_ext0 xs : List (BitVec 32)} {sz n0_bv : BitVec 32}
    (hnv_L : nv_cone ≤ L.maxV) (himp_len : k_imp0.length = L.maxV)
    (hext_len : k_ext0.length = L.maxV)
    (himp0_get : ∀ i < L.maxV, k_imp0[i]? = vs.scratch_buf[1280 + i]?)
    (hext0_get : ∀ i < L.maxV, k_ext0[i]? = vs.scratch_buf[1280 + L.maxV + i]?)
    (hn0_eq : n0_bv.toNat = (vs.glue_used[swpGuImported]?.getD 0#32).toNat)
    (hcnt0 : (vs.glue_used[swpGuImported]?.getD 0#32).toNat = (List.range nv_cone).countP
      (fun i => vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32))
    (hsurj0 : ∀ ki < (vs.glue_used[swpGuImported]?.getD 0#32).toNat, ∃ i < nv_cone,
      vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 ki)
    (hkimp0 : ∀ i < nv_cone,
      let ki := vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32
      ki = 0xFFFFFFFF#32 ∨ (ki.toNat < (vs.glue_used[swpGuImported]?.getD 0#32).toNat ∧
        vs.scratch_buf[1280 + L.maxV + ki.toNat]? = vs.work_stk1[i]?))
    (hkext_lt0 : ∀ ki < (vs.glue_used[swpGuImported]?.getD 0#32).toNat,
      (vs.scratch_buf[1280 + L.maxV + ki]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hkext_nd0 : ∀ a < (vs.glue_used[swpGuImported]?.getD 0#32).toNat,
      ∀ b < (vs.glue_used[swpGuImported]?.getD 0#32).toNat, a ≠ b →
        vs.scratch_buf[1280 + L.maxV + a]? ≠ vs.scratch_buf[1280 + L.maxV + b]?) :
    AddImpInv h L vs nv_cone n0_bv.toNat k_ext0 xs sz 0#32 n0_bv k_imp0 k_ext0 xs := by
  have hle_L : (vs.glue_used[swpGuImported]?.getD 0#32).toNat ≤ L.maxV :=
    Nat.le_trans (addImp_le_of_countP hcnt0) hnv_L
  refine ⟨⟨Nat.zero_le _, Nat.le_refl _, himp_len, hext_len⟩,
    ⟨rfl,
      by rw [hn0_eq, hcnt0]; apply List.countP_congr; intro i hi
         rw [himp0_get i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hnv_L)],
      fun ki hki => by
        rw [hn0_eq] at hki
        obtain ⟨i, hi_nv, hi_eq⟩ := hsurj0 ki hki
        exact ⟨i, hi_nv, by rw [himp0_get i (Nat.lt_of_lt_of_le hi_nv hnv_L)]; exact hi_eq⟩,
      fun _ _ => rfl⟩,
    ⟨fun i hi => by
        rw [himp0_get i (Nat.lt_of_lt_of_le hi hnv_L), hn0_eq]
        rcases hkimp0 i hi with hff | ⟨hlt, hget⟩
        · exact Or.inl hff
        · exact Or.inr ⟨hlt, by rw [hext0_get _ (Nat.lt_of_lt_of_le hlt hle_L)]; exact hget⟩,
      fun ki hki => by
        rw [hn0_eq] at hki; rw [hext0_get ki (Nat.lt_of_lt_of_le hki hle_L)]
        exact hkext_lt0 ki hki,
      fun a ha b hb hab => by
        rw [hn0_eq] at ha hb
        rw [hext0_get a (Nat.lt_of_lt_of_le ha hle_L), hext0_get b (Nat.lt_of_lt_of_le hb hle_L)]
        exact hkext_nd0 a ha b hb hab⟩,
    ⟨fun _ _ _ => rfl,
      fun _ ht => absurd ht (Nat.not_lt_zero _),
      fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩⟩

/-! ## 4. WP Soundness Proof -/

private theorem addImp_mem_focus_pre {hp lits_ptr : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hL : (kittenLayoutOfCap h.scratch_cap.toNat).Valid)
    (hL_scr : (kittenLayoutOfCap h.scratch_cap.toNat).scrLen = h.scratch_cap.toNat)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepAddImportedArrs vs ⋆
      array (t := i32) lits_ptr xs ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks := kittenStateOfScratch L vs.scratch_buf
    let scr_pre := vs.scratch_buf.take 1280
    let k_imp0 := (vs.scratch_buf.drop 1280).take L.maxV
    let k_ext0 := (vs.scratch_buf.drop (1280 + L.maxV)).take L.maxV
    let k_slab := vs.scratch_buf.drop L.k6Base
    let pImp := h.scratch_buf + BitVec.ofNat 64 (4 * 1280)
    let pExt := pImp + BitVec.setWidth 64 L.mv32 * 4#64
    scr_pre.length = 1280 ∧ k_imp0.length = L.maxV ∧ k_ext0.length = L.maxV ∧
    k_slab.length = L.slabLen ∧
    (∀ i < L.maxV, k_imp0[i]? = vs.scratch_buf[1280 + i]?) ∧
    (∀ i < L.maxV, k_ext0[i]? = vs.scratch_buf[1280 + L.maxV + i]?) ∧
    (kittenHdrWords ks).length = 32 ∧
    (∀ h32 : 1 < (kittenHdrWords ks).length, (kittenHdrWords ks)[1]'h32 = ks.nc) ∧
    (∀ h32 : 13 < (kittenHdrWords ks).length, (kittenHdrWords ks)[13]'h32 = ks.alen) ∧
    (∀ h32 : 14 < (kittenHdrWords ks).length, (kittenHdrWords ks)[14]'h32 = ks.acap) ∧
    (∀ h32 : 23 < (kittenHdrWords ks).length, (kittenHdrWords ks)[23]'h32 = ks.max_cl) ∧
    array (t := i32) (L.kPtr h.scratch_buf) k_slab =
      (array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
        array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * 32)) (k_slab.drop 32)) ∧
    (Eq (h.At hp) ⋆ array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
      array (t := i32) h.glue_used vs.glue_used ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) pImp k_imp0 ⋆ array (t := i32) pExt k_ext0 ⋆
      array (t := i32) lits_ptr xs ⋆
      (array (t := i32) h.scratch_buf scr_pre ⋆
        array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * 32))
          (k_slab.drop 32) ⋆ R)) m := by
  intro L ks scr_pre k_imp0 k_ext0 k_slab pImp pExt
  let E := kittenSubOf L ks.max_v.toNat
  have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
  obtain ⟨hpre_len, himp_len, hext_len, hslab_len, himp0_get, hext0_get, hscr_sp⟩ :=
    addImp_scr_split hL hL_scr hscr_len
  have hEc : E.cap = L := kittenSubOf_cap L ks.max_v.toNat
  obtain ⟨hkh_len, h1, h13, h14, h23, hhdr_sp⟩ :=
    addImp_hdr_split hE hEc hslab_len (rfl : ks = KittenState.ofSlabAt E k_slab)
  refine ⟨hpre_len, himp_len, hext_len, hslab_len, himp0_get, hext0_get, hkh_len,
    h1, h13, h14, h23, hhdr_sp, ?_⟩
  rw [addImp_arr_eq, hscr_sp, hhdr_sp] at hm
  fperm [scr_pre, k_imp0, k_ext0, k_slab, pImp, pExt, L] hm

/-! ## 5. Sliced Sub-WPs & Main WP Proof -/

private theorem addImp_head_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R0 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    {kCap : Val i32 → Expr Val Cont [.bool]}
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hm : (Eq (h.At hp) ⋆ R0 ⋆ R1 ⋆ R2) m)
    (hRetFalse : Q (false, ()) m)
    (hk : ∀ mv_cap : BitVec 32,
      mv_cap = (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 →
      wp Γ Q X (kCap mv_cap) m) :
    wp Γ Q X (addImpHeadSlice hp kCap) m := by
  unfold addImpHeadSlice
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        ftactic => exact hk _ rfl

private theorem addImp_scr_load_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} (R1 : Mem 64 → Prop) {m : Mem 64}
    {kCap : Val i64 → Expr Val Cont [.bool]}
    (hm : (Eq (h.At hp) ⋆ R1) m)
    (hk : wp Γ Q X (kCap h.scratch_buf) m) :
    wp Γ Q X (addImpScrSlice hp kCap) m := by
  unfold addImpScrSlice
  sym =>
    fsteps_nogrp
    ftactic => exact hk

private theorem addImp_cap_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pScr : BitVec 64} {sz mv_cap : BitVec 32}
    {khdr : List (BitVec 32)} (R1 : Mem 64 → Prop) {m : Mem 64}
    {kSetup : Expr Val Cont [.bool]}
    (hkh_len : khdr.length = 32)
    (hm : (array (t := i32)
      (pScr + BitVec.setWidth 64 ((1280 : BitVec 32) + (mv_cap <<< OfNat.ofNat 1)) * 4) khdr ⋆
      R1) m)
    (hRetFalse : Q (false, ()) m)
    (hk : wp Γ Q X kSetup m) :
    wp Γ Q X (addImpCapSlice sz mv_cap pScr kSetup) m := by
  unfold addImpCapSlice
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (fun _ : Unit => ()) (fun _ me => me = m) ?_ ?_
      · intro _ _ me hme; rw [Blocks.get_here]; subst me
        refine wp_join_state (fun _ : Unit => ()) (fun _ me => me = m)
          (fun _ _ me hme => by rw [Blocks.get_here]; subst me; exact hk) ?_
        intro Jc2 hJc2
        sym =>
          fsteps_nogrp
          · ftactic => exact hJc2 () m rfl
          · ftactic => exact hJc2 () m rfl
      · intro Jc1 hJc1
        sym =>
          fsteps_nogrp
          · ftactic => exact hJc1 () m rfl
          · ftactic => exact hJc1 () m rfl

private theorem addImp_setup_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp pScr : BitVec 64} {mv_cap : BitVec 32}
    {h : FullHdr} {gu : List (BitVec 32)} (R1 : Mem 64 → Prop) {m : Mem 64}
    {kLoop : Val i64 → Val i64 → Val i64 → Val i64 → Val i32 → Expr Val Cont [.bool]}
    (hgu_len : gu.length = 64)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ R1) m)
    (hk : wp Γ Q X
      (kLoop h.glue_used (pScr + BitVec.ofNat 64 (4 * 1280))
        ((pScr + BitVec.ofNat 64 (4 * 1280)) + BitVec.setWidth 64 mv_cap * 4#64)
        h.work_stk1 (gu[35]'(hgu_len.symm ▸ (by decide)))) m) :
    wp Γ Q X (addImpSetupSlice hp mv_cap pScr kLoop) m := by
  unfold addImpSetupSlice
  sym =>
    fsteps_nogrp
    ftactic => exact hk

private theorem addImp_iter_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {lits_ptr pImp pExt pCone : BitVec 64} {sz n_imp xi : BitVec 32}
    {h : FullHdr} {L : KittenLayout} {vs : ArrVals} {nv_cone n0 : Nat}
    {k_ext0 xs k_imp' k_ext' xs' : List (BitVec 32)}
    (Rro1 : Mem 64 → Prop) {ml : Mem 64} {Js : Cont [i32, i32]}
    (hL : L.Valid) (hnv_L : nv_cone ≤ L.maxV) (hnv_cv : nv_cone ≤ h.cur_vars.toNat)
    (hws1_len : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hcone_lt : ∀ i < nv_cone, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hcone_nd : ∀ i < nv_cone, ∀ j < nv_cone, i ≠ j → vs.work_stk1[i]? ≠ vs.work_stk1[j]?)
    (hsz_le : sz.toNat ≤ xs.length)
    (hxs_b : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * nv_cone)
    (hpCone : pCone = h.work_stk1)
    (hli : AddImpInv h L vs nv_cone n0 k_ext0 xs sz xi n_imp k_imp' k_ext' xs')
    (hxi_lt : xi.toNat < sz.toNat)
    (hml : (array (t := i32) pImp k_imp' ⋆ array (t := i32) pExt k_ext' ⋆
      array (t := i32) lits_ptr xs' ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ Rro1)) ml)
    (hStep : ∀ n_imp1 k_imp1 k_ext1 xs1 m1,
      AddImpInv h L vs nv_cone n0 k_ext0 xs sz (xi + 1) n_imp1 k_imp1 k_ext1 xs1 →
      (array (t := i32) pImp k_imp1 ⋆ array (t := i32) pExt k_ext1 ⋆
        array (t := i32) lits_ptr xs1 ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ Rro1)) m1 →
      Js (n_imp1, xi + 1, ()) m1) :
    wp Γ Q X (addImpIterAst lits_ptr pImp pExt pCone (Js, ()) n_imp xi) ml := by
  unfold addImpIterAst; dsimp only [addImpIterSub]
  subst hpCone
  have hxi_inb : xi.toNat < xs'.length := hli.xs'_len.symm ▸ Nat.lt_of_lt_of_le hxi_lt hsz_le
  have hxi_inb64 := addImp_zext64_lt hxi_inb
  let lin := xs'[xi.toNat]'hxi_inb
  have hlin_eq : xs[xi.toNat]?.getD 0#32 = lin := by
    have h1 := hli.xs'_suf xi.toNat (Nat.le_refl _) hxi_lt
    rw [List.getElem?_eq_getElem hxi_inb] at h1; rw [← h1]; rfl
  have hci_nv : (lin >>> (1 : Nat)).toNat < nv_cone := by
    rw [Common.bv32_shr1_toNat]; exact sweep_div2_lt (hlin_eq ▸ hxs_b xi.toNat hxi_lt)
  let ci32 := lin >>> (1#32 : BitVec 32)
  have hci_inb : (lin >>> (1 : Nat)).toNat < k_imp'.length :=
    hli.kimp_len.symm ▸ Nat.lt_of_lt_of_le hci_nv hnv_L
  have hci_inb64 := addImp_zext64_lt (x := ci32) hci_inb
  have hci_ws : ci32.toNat < vs.work_stk1.length :=
    hws1_len.symm ▸ sweep_lt_2mul (Nat.lt_of_lt_of_le hci_nv (Nat.le_trans hnv_cv hcv_le))
  have hci_ws64 := addImp_zext64_lt hci_ws
  dsimp only [ci32, lin] at hci_inb64 hci_ws64
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state
        (fun x : BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32) =>
          (x.1, x.2.1, ()))
        (fun (n_imp1, ki, k_imp1, k_ext1) m1 =>
          AddImpInv h L vs nv_cone n0 k_ext0 xs sz (xi + 1) n_imp1 k_imp1 k_ext1
            (xs'.set xi.toNat ((ki <<< (1 : Nat)) ||| (lin &&& 1#32))) ∧
          (array (t := i32) pImp k_imp1 ⋆ array (t := i32) pExt k_ext1 ⋆
            array (t := i32) lits_ptr xs' ⋆
            (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ Rro1)) m1) ?_ ?_
      · rintro _ ⟨n_imp1, ki, k_imp1, k_ext1⟩ m1 ⟨hli1, hm1'⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ xs'' hxs'' _ hm2'
            rw [hxs''] at hm2'
            exact hStep n_imp1 k_imp1 k_ext1 _ _ hli1 (by fperm [lin] hm2')
      · intro Jk hJk
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i _ k_imp1 hk1 _ _
              have hki_ff : k_imp'[(lin >>> (1 : Nat)).toNat]'hci_inb = 0xFFFFFFFF#32 := by
                assumption
              obtain ⟨hn_lt_L, hli_alloc⟩ := addImp_inv_step_alloc hL hnv_L hnv_cv hws1_len
                hcv_le hcone_lt hcone_nd hsz_le hxs_b hli hxi_lt hxi_inb hci_inb hki_ff
              have hn_inb : n_imp.toNat < k_ext'.length := hli.kext_len.symm ▸ hn_lt_L
              have hn_inb64 := addImp_zext64_lt hn_inb
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ k_ext1 hk2 _ hm_al
                  have hki1_eq : k_imp1 =
                      k_imp'.set (xs'[xi.toNat] >>> (1 : Nat)).toNat n_imp := by
                    rw [hk1, Common.bv32_shr1_toNat]
                  have hke1_eq : k_ext1 =
                      k_ext'.set n_imp.toNat
                        (vs.work_stk1[(xs'[xi.toNat] >>> (1 : Nat)).toNat]'hci_ws) := by
                    rw [hk2]; congr 1
                  rw [hki1_eq, hke1_eq] at hm_al
                  exact hJk (n_imp + 1, n_imp, _, _) _ ⟨hli_alloc, by fperm hm_al⟩
          · ftactic =>
              have hki_ne : k_imp'[(lin >>> (1 : Nat)).toNat]'hci_inb ≠ 0xFFFFFFFF#32 := by
                assumption
              exact hJk (n_imp, k_imp'[(lin >>> (1 : Nat)).toNat]'hci_inb, k_imp', k_ext') ml
                ⟨addImp_inv_step_reuse hL hnv_L hxs_b hli hxi_lt hxi_inb hci_inb hki_ne, hml⟩

private theorem addImp_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {lits_ptr pImp pExt : BitVec 64} {sz n0_bv : BitVec 32}
    {h : FullHdr} {L : KittenLayout} {vs : ArrVals} {nv_cone : Nat}
    {k_imp0 k_ext0 xs : List (BitVec 32)}
    (Rro1 : Mem 64 → Prop) {m : Mem 64}
    {kTail : Val i32 → Expr Val Cont [.bool]}
    (hL : L.Valid) (hnv_L : nv_cone ≤ L.maxV) (hnv_cv : nv_cone ≤ h.cur_vars.toNat)
    (hws1_len : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hcone_lt : ∀ i < nv_cone, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hcone_nd : ∀ i < nv_cone, ∀ j < nv_cone, i ≠ j → vs.work_stk1[i]? ≠ vs.work_stk1[j]?)
    (hsz_le : sz.toNat ≤ xs.length)
    (hxs_b : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * nv_cone)
    (hinit : AddImpInv h L vs nv_cone n0_bv.toNat k_ext0 xs sz 0#32 n0_bv k_imp0 k_ext0 xs)
    (hm0 : (array (t := i32) pImp k_imp0 ⋆ array (t := i32) pExt k_ext0 ⋆
      array (t := i32) lits_ptr xs ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ Rro1)) m)
    (hDone : ∀ (n_imp xi : BitVec 32) k_imp' k_ext' xs' ml,
      AddImpInv h L vs nv_cone n0_bv.toNat k_ext0 xs sz xi n_imp k_imp' k_ext' xs' →
      xi.toNat = sz.toNat →
      (array (t := i32) pImp k_imp' ⋆ array (t := i32) pExt k_ext' ⋆
        array (t := i32) lits_ptr xs' ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ Rro1)) ml →
      wp Γ Q X (kTail n_imp) ml) :
    wp Γ Q X
      (addImpLoopSlice sz n0_bv
        (fun Js n_imp xi => addImpIterAst lits_ptr pImp pExt h.work_stk1 Js n_imp xi) kTail) m := by
  dsimp only [addImpLoopSlice]
  let Rro := array (t := i32) h.work_stk1 vs.work_stk1 ⋆ Rro1
  refine wp_loop_inv (ts := [i32, i32])
    (fun (n_imp, xi, ()) ml =>
      ∃ k_imp' k_ext' xs',
        AddImpInv h L vs nv_cone n0_bv.toNat k_ext0 xs sz xi n_imp k_imp' k_ext' xs' ∧
        (array (t := i32) pImp k_imp' ⋆ array (t := i32) pExt k_ext' ⋆
          array (t := i32) lits_ptr xs' ⋆ Rro) ml)
    (fun (_, xi, ()) _ => sz.toNat - xi.toNat) ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨k_imp0, k_ext0, xs, hinit, hm0⟩
  · rintro Js ⟨n_imp, xi, ⟨⟩⟩ ml ⟨k_imp', k_ext', xs', hli, hml⟩ hJ
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hxi_lt : xi.toNat < sz.toNat := by assumption
          have hxi1 : (xi + 1).toNat = xi.toNat + 1 := sweep_bv32_add1_of_lt hxi_lt
          exact addImp_iter_wp Rro1 hL hnv_L hnv_cv hws1_len hcv_le hcone_lt hcone_nd hsz_le
            hxs_b rfl hli hxi_lt hml fun n_imp1 k_imp1 k_ext1 xs1 m1 hli1 hm1 =>
              hJ (n_imp1, xi + 1, ()) m1
                (by dsimp only; rw [hxi1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hxi_lt)
                ⟨k_imp1, k_ext1, xs1, hli1, hm1⟩
      · ftactic =>
          have hxi_ge : ¬(xi.toNat < sz.toNat) := by assumption
          exact hDone n_imp xi k_imp' k_ext' xs' ml hli
            (Nat.le_antisymm hli.xi_le (Nat.le_of_not_lt hxi_ge)) hml

private theorem addImp_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp lits_ptr pGu : BitVec 64} {sz n_imp : BitVec 32}
    {gu : List (BitVec 32)} (R1 : Mem 64 → Prop) {ml : Mem 64}
    (hAddCl : Γ.Has "kitten_add_clause" sweepKittenAddClauseSpec)
    (hgu_len : gu.length = 64)
    (hml : (array (t := i32) pGu gu ⋆ R1) ml)
    (hCall : ∀ gu1 m_gu (Qret : Post [.bool]),
      gu1 = gu.set 35 n_imp →
      (array (t := i32) pGu gu1 ⋆ R1) m_gu →
      (∀ ok m', Q (ok, ()) m' → Qret (ok, ()) m') →
      sweepKittenAddClauseSpec (hp, lits_ptr, sz, ()) m_gu Qret X) :
    wp Γ Q X (addImpTailAst hp lits_ptr sz pGu n_imp) ml := by
  unfold addImpTailAst; dsimp only [addImpTailSub]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_gu gu1 hgu1 _ hm_gu
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddCl
      exact hCall gu1 m_gu _ hgu1 hm_gu (fun _ _ h => h)

/-- FrameCalc WP soundness proof for `kissat_sweep_add_imported_clause`. -/
public theorem kissat_sweep_add_imported_clause_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAddCl : Γ.Has "kitten_add_clause" sweepKittenAddClauseSpec) :
    ∀ args m Q X, sweepAddImportedSpec args m Q X →
      Func.wp Γ kissat_sweep_add_imported_clause_body args m Q X := by
  rintro ⟨hp, lits_ptr, sz, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, nv_cone, xs, R, hk, hlen, hnv_L, hnv_cv, hcone_lt, hcone_nd, hcnt0, hsurj0,
      hks_nv, hkimp0, hkext_lt0, hkext_nd0, hinv0, hsync0, hlvl0, hna0, hbdd0, htrl0, hhwm0,
      hn_hwm0, hsz_le, _hxs_61, hsz_28, hxs_b, hent0, hm, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L vs.scratch_buf
  have hws1_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hk.1.dense.cur_vars_le
  have hL : L.Valid := kittenLayoutOfCap_valid hk.2 hk.1.scratch_cap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hk.2
  have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    sim_mv32_eq hk.2
  have hRetFalse : Q (false, ()) m :=
    hQ false vs.glue_used vs.scratch_buf xs m hgu_len hscr_len rfl
      (fun _ _ _ _ _ => rfl) hcnt0 hsurj0 rfl hkimp0 hkext_lt0 hkext_nd0
      ⟨hinv0, hsync0, hlvl0, hna0, hbdd0, htrl0, hhwm0, hn_hwm0⟩ hm
  refine func_wp_eq (addImpTopAst_eq hp lits_ptr sz) ?_
  unfold addImpTopAst
  refine addImp_head_wp hMaxV hm hRetFalse ?_
  intro mv_cap hmv_def
  have hmv_L : mv_cap = L.mv32 := hmv_def.trans hmv_eq
  obtain ⟨hpre_len, himp_len, hext_len, hslab_len, himp0_get, hext0_get,
    hkh_len, _, _, _, _, hhdr_sp, hm1⟩ := addImp_mem_focus_pre hL hL_scr hscr_len hm
  clear hm
  have hkPtr : h.scratch_buf +
      BitVec.setWidth 64 ((1280 : BitVec 32) + (mv_cap <<< OfNat.ofNat 1)) * 4 =
      L.kPtr h.scratch_buf := by
    rw [hmv_L]; exact sim_kPtr_eq L hL h.scratch_buf
  unfold addImpScrAst
  refine addImp_scr_load_wp _ (by fperm hm1) ?_
  unfold addImpCapAst
  refine addImp_cap_wp _ hkh_len
    (by rw [hkPtr]; fperm hm1) hRetFalse ?_
  unfold addImpSetupAst
  refine addImp_setup_wp _ hgu_len (by fperm hm1) ?_
  rw [hmv_L]
  unfold addImpLoopAst
  let pImp := h.scratch_buf + BitVec.ofNat 64 (4 * 1280)
  let pExt := pImp + BitVec.setWidth 64 L.mv32 * 4#64
  have h35_gu : 35 < vs.glue_used.length := hgu_len.symm ▸ (by decide)
  let n0_bv := vs.glue_used[35]'h35_gu
  have hn0_eq : n0_bv.toNat = (vs.glue_used[swpGuImported]?.getD 0#32).toNat := by
    unfold swpGuImported n0_bv; rw [List.getElem?_eq_getElem h35_gu, Option.getD_some]
  let Rro1 := Eq (h.At hp) ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
    array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
    (array (t := i32) h.scratch_buf (vs.scratch_buf.take 1280) ⋆
      array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * 32))
        ((vs.scratch_buf.drop L.k6Base).drop 32) ⋆ R)
  refine addImp_loop_wp Rro1 hL hnv_L hnv_cv hws1_len hcv_le hcone_lt hcone_nd hsz_le hxs_b
    (addImp_inv_init hnv_L himp_len hext_len himp0_get hext0_get hn0_eq hcnt0 hsurj0 hkimp0
      hkext_lt0 hkext_nd0)
    (by fperm hm1) ?_
  intro n_imp xi k_imp' k_ext' xs' ml hli hxi_eq hml
  clear hm1
  refine addImp_tail_wp _ hAddCl hgu_len
    (by fperm [Rro1, pImp, pExt, L, ks] hml) ?_
  intro gu1 m_gu Qret hgu1 hm_gu hQret
  let scr_pre := vs.scratch_buf.take 1280
  let k_slab := vs.scratch_buf.drop L.k6Base
  let scr1 := scr_pre ++ k_imp' ++ k_ext' ++ k_slab
  obtain ⟨hscr1_len, hks1_eq, hkext1_eq, himp1_at, hext1_at, hscr1_arr⟩ :=
    addImp_scr_join hL hL_scr hpre_len hli.kimp_len hli.kext_len rfl hslab_len
  have hgu1_len : gu1.length = 64 := by rw [hgu1, List.length_set, hgu_len]
  have hm_call : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu1 ⋆
      array (t := i32) h.scratch_buf scr1 ⋆ array (t := i32) lits_ptr xs' ⋆
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R)) m_gu := by
    rw [hscr1_arr, hhdr_sp]
    fperm [Rro1, pImp, pExt, L, ks, scr_pre, k_slab, scr1] hm_gu
  have hn_le_nv : n_imp.toNat ≤ nv_cone := addImp_le_of_countP hli.count_eq
  have hn_le_L : n_imp.toNat ≤ L.maxV := Nat.le_trans hn_le_nv hnv_L
  have hP_mono : ∀ β, ConeModelSet F_cur (sweepKExt L scr1) n_imp.toNat β →
      ConeModelSet F_cur (sweepKExt L vs.scratch_buf)
        (vs.glue_used[swpGuImported]?.getD 0#32).toNat β := by
    rw [hkext1_eq, ← hn0_eq]
    exact addImp_coneModelSet_mono hli.n_imp_ge fun ki hki => hli.kext_pre ki hki
  have hinv1 : KittenInv L (ConeModelSet F_cur (sweepKExt L scr1) n_imp.toNat)
      (kittenStateOfScratch L scr1) := by
    rw [hks1_eq]; exact addImp_kittenInv_mono_P hP_mono hinv0
  have hxs'_lt_nv : ∀ i < sz.toNat,
      (xs'[i]?.getD 0#32).toNat < 2 * (kittenStateOfScratch L scr1).nv.toNat := fun i hi => by
    rw [hks1_eq]
    exact Nat.lt_of_lt_of_le (hli.xs'_pre i (hxi_eq.symm ▸ hi)).1
      (Nat.mul_le_mul_left 2 (Nat.le_trans hn_le_nv hks_nv))
  have hent1 : kittenSemEntails (ConeModelSet F_cur (sweepKExt L scr1) n_imp.toNat)
      ((xs'.take sz.toNat).map BitVec.toNat) := by
    rw [hkext1_eq]
    exact addImp_entails_rewritten hsz_le hli.xs'_len hent0
      fun t ht => hli.xs'_pre t (hxi_eq.symm ▸ ht)
  have hgu1_33 : gu1[33]? = vs.glue_used[33]? := by
    rw [hgu1, List.getElem?_set_ne (by decide)]
  refine ⟨h, ConeModelSet F_cur (sweepKExt L scr1) n_imp.toNat,
    gu1, scr1, xs', array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R,
    hk.2, hk.1.scratch_cap_lt, hgu1_len, hscr1_len, hinv1,
    by rw [hks1_eq]; exact hsync0, by rw [hks1_eq]; exact hlvl0,
    by rw [hli.xs'_len]; exact hsz_le, hsz_28, hxs'_lt_nv, hent1,
    by rw [hks1_eq]; unfold swpGuHwm at hhwm0; rwa [← hgu1_33] at hhwm0,
    hm_call, ?_⟩
  intro ok gu' scr' m' hpost hm'
  have hgu'_35 : gu'[swpGuImported]? = some n_imp := by
    unfold swpGuImported
    rw [hpost.gu_other 35 (by decide) (by decide) (by decide), hgu1,
      List.getElem?_set_self (hgu_len.symm ▸ (by decide))]
  have hn_imp'_eq : (gu'[swpGuImported]?.getD 0#32).toNat = n_imp.toNat := by
    rw [hgu'_35, Option.getD_some]
  have hpre_imp : ∀ i < L.maxV, scr'[1280 + i]? = k_imp'[i]? := fun i hi => by
    have hlt_b : 1280 + i < L.k6Base :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi 1280) (addImp_k6Base_eq L ▸ Nat.le_add_right _ _)
    rw [hpost.prefix_eq (1280 + i) hlt_b]; exact himp1_at i hi
  have hpre_ext : ∀ i < L.maxV, scr'[1280 + L.maxV + i]? = k_ext'[i]? := fun i hi => by
    rw [hpost.prefix_eq (1280 + L.maxV + i) (sweep_k6_sub_add_lt hi (Nat.le_refl L.k6Base))]
    exact hext1_at i hi
  have hkb_le : L.k6Base ≤ h.scratch_cap.toNat := by
    rw [← hL_scr, addImp_scrLen_kb]; exact Nat.le_add_right _ _
  have hkext'_eq : sweepKExt L scr' = sweepKExt L scr1 :=
    sweepKExt_eq_of_prefix (hscr1_len.symm ▸ hkb_le) (hpost.scr_len.symm ▸ hkb_le) hpost.prefix_eq
  obtain ⟨hbdd', htrl'⟩ := hpost.lits_bounded n_imp.toNat
    (fun i hi => (hli.xs'_pre i (hxi_eq.symm ▸ hi)).1)
    (by rw [hks1_eq]; exact addImp_litsBounded_mono (hn0_eq ▸ hli.n_imp_ge) hbdd0)
    (by rw [hks1_eq]; intro l hl
        exact Nat.lt_of_lt_of_le (hn0_eq ▸ htrl0 l hl) (Nat.mul_le_mul_left 2 hli.n_imp_ge))
  have hhwm_ge : gu'[swpGuHwm]? = some 0xFFFFFFFF#32 ∨
      (gu'[swpGuImported]?.getD 0#32).toNat ≤ (gu'[swpGuHwm]?.getD 0#32).toNat := by
    rw [hn_imp'_eq]; unfold swpGuHwm
    rcases hpost.hwm_mono with ⟨_, hff⟩ | ⟨hne1, _, hmono, _, hlit⟩
    · exact Or.inl hff
    · refine Or.inr ?_
      by_cases hgrow : n_imp.toNat = n0_bv.toNat
      · rw [hgrow, hn0_eq]
        rcases hn_hwm0 with hff0 | hle0
        · unfold swpGuHwm at hff0; rw [hgu1_33] at hne1; exact absurd hff0 hne1
        · unfold swpGuHwm at hle0; rw [hgu1_33] at hmono; exact Nat.le_trans hle0 hmono
      · have hgt : n0_bv.toNat < n_imp.toNat := Nat.lt_of_le_of_ne hli.n_imp_ge (Ne.symm hgrow)
        have hpos : 1 ≤ n_imp.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
        obtain ⟨t, ht_lt, ht_eq⟩ := hli.fresh_seen (n_imp.toNat - 1)
          (Nat.le_sub_one_of_lt hgt) (Nat.sub_lt hpos Nat.zero_lt_one)
        have hlt_hw := hlit t (hxi_eq ▸ ht_lt); rw [ht_eq] at hlt_hw
        rw [← Nat.sub_add_cancel hpos]; exact hlt_hw
  have hm_fin : (Eq (h.At hp) ⋆ ArrSet h sweepAddImportedArrs
      ((vs.set .glue_used gu').set .scratch_buf scr') ⋆
      array (t := i32) lits_ptr xs' ⋆ R) m' := by
    rw [addImp_arr_set_eq]; fperm hm'
  exact hQret ok m' (hQ ok gu' scr' xs' m' hpost.gu_len hpost.scr_len hli.xs'_len
    (fun i hi h5 h33 h35 => by
      unfold swpGuImported at h35
      rw [hpost.gu_other i hi h5 h33, hgu1, List.getElem?_set_ne (Ne.symm h35)])
    (by rw [hn_imp'_eq, hli.count_eq]; apply List.countP_congr; intro i hi
        rw [hpre_imp i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hnv_L)])
    (fun ki hki => by
      rw [hn_imp'_eq] at hki
      obtain ⟨i, hi_nv, hi_eq⟩ := hli.surj ki hki
      exact ⟨i, hi_nv, by rw [hpre_imp i (Nat.lt_of_lt_of_le hi_nv hnv_L)]; exact hi_eq⟩)
    (by rw [hpost.nv_eq, hks1_eq])
    (fun i hi => by
      rw [hpre_imp i (Nat.lt_of_lt_of_le hi hnv_L), hn_imp'_eq]
      rcases hli.kimp_ok i hi with hff | ⟨hlt, hget⟩
      · exact Or.inl hff
      · exact Or.inr ⟨hlt, by rw [hpre_ext _ (Nat.lt_of_lt_of_le hlt hn_le_L)]; exact hget⟩)
    (fun ki hki => by
      rw [hn_imp'_eq] at hki
      rw [hpre_ext ki (Nat.lt_of_lt_of_le hki hn_le_L)]; exact hli.kext_lt ki hki)
    (fun a ha b hb hab => by
      rw [hn_imp'_eq] at ha hb
      rw [hpre_ext a (Nat.lt_of_lt_of_le ha hn_le_L), hpre_ext b (Nat.lt_of_lt_of_le hb hn_le_L)]
      exact hli.kext_nodup a ha b hb hab)
    ⟨by rw [hn_imp'_eq, hkext'_eq]; exact hpost.inv,
     hpost.sync, hpost.lvl_zero,
     by rw [hpost.nassump_eq, hks1_eq]; exact hna0,
     by rw [hn_imp'_eq]; exact hbdd',
     by rw [hn_imp'_eq]; exact htrl',
     hpost.hwmClean, hhwm_ge⟩ hm_fin)

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
