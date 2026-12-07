/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCombineProofs

/-!
# `GrindCheckers.CommRing.IntMulLemmas`: Profile B Multiplication & Exponentiation Pure Lemmas
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.GrindCheckers.CommRing
open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
/-- Targeted split exposing `hdr`, `pool`, `tmon`, `tcoef` for `crp_int_mul_row`. -/
public theorem intWorkMem_split_hptc {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 3 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ bnPool.length = 4 * unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrPool work) pool ⋆
       array64 (intPtrTmon work unit) tmon ⋆ array64 (intPtrTcoef work unit) tcoef ⋆ Rrest) m ∧
      ∀ hdr' pool' tmon' tcoef' m', hdr'.length = 2048 → pool'.length = 3 * unit.toNat →
        tmon'.length = unit.toNat → tcoef'.length = unit.toNat →
        (array64 work hdr' ⋆ array64 (intPtrPool work) pool' ⋆
         array64 (intPtrTmon work unit) tmon' ⋆ array64 (intPtrTcoef work unit) tcoef' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩ := intWorkMem_to_sep hm
  refine ⟨h1, h2, h3, h4, h9, h13, h14,
    array64 (intPtrTmpMon work unit) tmpMon ⋆ array64 (intPtrTmpCoef work unit) tmpCoef ⋆
    array64 (intPtrIx work unit) ix ⋆ array64 (intPtrIx2 work unit) ix2 ⋆
    array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA ⋆
    array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆ R,
    by simp only [sep_assoc] at hsep ⊢; exact hsep,
    fun h' p' tm' tc' m' hh hp ht hc hm' => intWorkMem_of_sep hh hp ht hc h5 h6 h7 h8 h9 h10 h11
      h12 h13 h14 (by simp only [sep_assoc] at hm' ⊢; exact hm')⟩
/-- Targeted split exposing `hdr`, `tmon`, `tcoef` for `crp_int_mul_slices` / `crp_int_op_pow`. -/
public theorem intWorkMem_split_htmc {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 3 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ bnPool.length = 4 * unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrTmon work unit) tmon ⋆
       array64 (intPtrTcoef work unit) tcoef ⋆ Rrest) m ∧
      ∀ hdr' tmon' tcoef' m', hdr'.length = 2048 → tmon'.length = unit.toNat →
        tcoef'.length = unit.toNat →
        (array64 work hdr' ⋆ array64 (intPtrTmon work unit) tmon' ⋆
         array64 (intPtrTcoef work unit) tcoef' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h9, h13, h14, tP, hsep, hre⟩ := intWorkMem_split_hptc hm
  have hswap : ∀ (A B C D E : Mem 64 → Prop),
      (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) = (A ⋆ (C ⋆ (D ⋆ (B ⋆ E)))) := fun A B C D E => by
    congr 1; rw [← sep_assoc C D E, ← sep_assoc B (C ⋆ D) E, sep_comm B (C ⋆ D),
      sep_assoc (C ⋆ D) B E, sep_assoc C D (B ⋆ E)]
  refine ⟨h1, h2, h3, h4, h9, h13, h14, array64 (intPtrPool work) pool ⋆ tP, ?_,
    fun h' tm' tc' m' hh ht hc hm' => hre h' pool tm' tc' m' hh h2 ht hc ?_⟩
  · simp only [sep_assoc] at hsep ⊢; rwa [← hswap]
  · simp only [sep_assoc] at hm' ⊢; rwa [hswap]
private theorem intState_extend_pres {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)}
    (hpL : pool.length = 3 * unit) (hpL' : pool'.length = 3 * unit) (htmL : tmon.length = unit)
    (htmL' : tmon'.length = unit) (htcL : tcoef.length = unit) (htcL' : tcoef'.length = unit)
    (hbpL : bnPool.length = 4 * unit) (hbpL' : bnPool'.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ (hdr'.getD 0 0#64).toNat)
    (hmU : (hdr'.getD 0 0#64).toNat ≤ 3 * unit)
    (htLe : (hdr.getD 1 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat)
    (htU : (hdr'.getD 1 0#64).toNat ≤ unit)
    (hbLe : (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat)
    (hbU : (hdr'.getD 7 0#64).toNat ≤ 4 * unit)
    (hpPref : pool'.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (htmPref : tmon'.take (hdr.getD 1 0#64).toNat = tmon.take (hdr.getD 1 0#64).toNat)
    (htcPref : tcoef'.take (hdr.getD 1 0#64).toNat = tcoef.take (hdr.getD 1 0#64).toNat)
    (hbpPref : bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat)
    (hkeep : ∀ u, u = 2 ∨ u = 3 ∨ u = 4 ∨ 64 ≤ u → hdr'.getD u 0#64 = hdr.getD u 0#64)
    (hv' : ∀ k < (hdr'.getD 1 0#64).toNat, MonValid pool' (hdr'.getD 0 0#64).toNat
      (tmon'.getD k 0#64).toNat ∧ CoefValid bnPool' (hdr'.getD 7 0#64).toNat (tcoef'.getD k 0#64)) :
    IntStateWf unit hdr' pool' tmon' tcoef' bnPool' ∧ IntIdealSound hdr' pool' tmon' tcoef' bnPool'
        ∧
    IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' := by
  have ⟨hm1, hmU0, hp0, hb1, _, _, hspU, hnhU, hnsU, _, hsWf, hhWf, hstWf⟩ := hwf
  have h2 := hkeep 2 (by omega); have h3 := hkeep 3 (by omega); have h4 := hkeep 4 (by omega)
  have hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool' :=
    ⟨Nat.le_trans hm1 hmLe, hmU, by
        rw [list_getD_prefix 0#64 hpPref hm1 (by omega) (by omega)];
        exact hp0,
      Nat.le_trans hb1 hbLe, hbU, htU, by rw [h2]; exact hspU, by rw [h3]; exact hnhU, by
          rw [h4];
          exact hnsU, hv',
      fun s hs => by
          rw [h2] at hs; rw [hkeep (64 + s) (by omega), hkeep (128 + s) (by omega),
          hkeep (192 + s) (by omega)]; have h := hsWf s hs; exact ⟨by omega, h.2⟩,
      fun h hh => by
          rw [h3] at hh; rw [hkeep (256 + h) (by omega), hkeep (512 + h) (by omega)];
          have := hhWf h hh; omega,
      fun t ht => by
          rw [h4] at ht; rw [hkeep (768 + t) (by omega), hkeep (1280 + t) (by omega)];
          have := hstWf t ht; omega⟩
  have hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' :=
    ⟨hmLe, htLe, hbLe, hpPref, htmPref, htcPref, hbpPref, h3, by rw [h4]; exact Nat.le_refl _,
      fun h _ => ⟨hkeep (256 + h) (by omega), hkeep (512 + h) (by omega)⟩,
      fun t _ => ⟨hkeep (768 + t) (by omega), hkeep (1280 + t) (by omega)⟩⟩
  refine ⟨hwf', fun ctx hhyps => ?_, hext⟩
  have hb := hideal ctx fun h hh => by
    rw [← intExtends_hypDen hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL' hext hwf' hh ctx];
        exact hhyps h (by rw [h3]; exact hh)
  exact ⟨fun s hs hid => by
    rw [h2] at hs; rw [hkeep (192 + s) (by omega)] at hid
    rw [intExtends_stkDen hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL' hext hwf' hs (hkeep (64 + s)
        (by omega)) (hkeep (128 + s) (by omega)) ctx]; exact hb.1 s hs hid,
    fun t ht => by
        rw [h4] at ht; rw [intExtends_stepDen hwf hpL hpL' htmL htmL' htcL htcL' hbpL
        hbpL' hext hwf' ht ctx]; exact hb.2 t ht⟩

private theorem intState_hdr_scratch_pres {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' : List (BitVec 64)}
    (hpL : pool.length = 3 * unit) (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hbpL : bnPool.length = 4 * unit) (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool)
    (hpres : ∀ u, u < 5 ∨ u = 7 ∨ 64 ≤ u → hdr'.getD u 0#64 = hdr.getD u 0#64) :
    IntStateWf unit hdr' pool tmon tcoef bnPool ∧ IntIdealSound hdr' pool tmon tcoef bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool hdr' pool tmon tcoef bnPool :=
  intState_extend_pres hpL hpL htmL htmL htcL htcL hbpL hbpL hwf hideal
    (by rw [hpres 0 (by omega)]; exact Nat.le_refl _) (by rw [hpres 0 (by omega)]; exact hwf.2.1)
    (by rw [hpres 1 (by omega)]; exact Nat.le_refl _) (by
        rw [hpres 1 (by omega)];
        exact hwf.2.2.2.2.2.1)
    (by rw [hpres 7 (by omega)]; exact Nat.le_refl _) (by
        rw [hpres 7 (by omega)];
        exact hwf.2.2.2.2.1)
    rfl rfl rfl rfl (fun u hu => hpres u (by omega)) fun k hk => by
      rw [hpres 0 (by omega), hpres 7 (by omega)]; rw [hpres 1 (by omega)] at hk;
          exact hwf.2.2.2.2.2.2.2.2.2.1 k hk

public theorem int_mul_row_zero_den {α : Type} [CommRing α] (ctx : Context α)
    (pool tmon tcoef bnPool : List (BitVec 64)) (ma ca : BitVec 64)
    (bbase j : Nat) (hbm : bbase + j + 1 ≤ tmon.length) (hbc : bbase + j + 1 ≤ tcoef.length)
    (hz : coefVal bnPool ca * coefVal bnPool (tcoef.getD (bbase + j) 0#64) = 0) :
    (coefVal bnPool ca • monWordsDen ctx (monSlice pool ma.toNat)) *
      polyDenB ctx pool bnPool (polySlice tmon tcoef bbase (j + 1)) =
    (coefVal bnPool ca • monWordsDen ctx (monSlice pool ma.toNat)) *
      polyDenB ctx pool bnPool (polySlice tmon tcoef bbase j) := by
  rw [polySlice_succ _ _ _ _ hbm hbc, polyDenB_append, Semiring.left_distrib]
  have hterm : (coefVal bnPool ca • monWordsDen ctx (monSlice pool ma.toNat)) *
      polyDenB ctx pool bnPool [(tmon[bbase + j]'(by omega), tcoef[bbase + j]'(by omega))] = 0 := by
    simp only [polyDenB, AddCommMonoid.add_zero]
    rw [bv64_getElem_getD0 tcoef (by omega) rfl, zsmul_mul_zsmul, hz, zsmul_zero_eq]
  rw [hterm, AddCommMonoid.add_zero]

public theorem int_mul_row_nz_den {α : Type} [CommRing α] (ctx : Context α)
    {pool pool1 pool2 tmon tcoef tm1 tc1 tm2 tc2 bnPool bnPool1 bnPool2 : List (BitVec 64)}
    {mtop0 mtop mtop2 btop0 btop1 btop2 ttop cnt0 cnt bbase j unit : Nat} {ma ca c : BitVec 64}
    (_hpL : pool.length = 3 * unit) (hp1L : pool1.length = 3 * unit) (hp2L : pool2.length =
        3 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit) (htm1L : tm1.length = unit)
    (htc1L : tc1.length = unit) (_hbpL : bnPool.length = 4 * unit) (hbp1L : bnPool1.length =
        4 * unit)
    (hbp2L : bnPool2.length = 4 * unit) (hu58 : 2048 + 16 * unit < 2 ^ 58)
    (hmLe1 : mtop0 ≤ mtop) (hmLe2 : mtop ≤ mtop2) (hm2U : mtop2 ≤ 3 * unit)
    (hbLe1 : btop0 ≤ btop1) (hbLe2 : btop1 ≤ btop2) (hb2U : btop2 ≤ 4 * unit)
    (hp1Pref : pool1.take mtop0 = pool.take mtop0) (hp2Pref : pool2.take mtop = pool1.take mtop)
    (hbp1Pref : bnPool1.take btop0 = bnPool.take btop0) (hbp2Pref : bnPool2.take btop1 =
        bnPool1.take btop1)
    (hfit : ttop + cnt + 1 ≤ unit) (hbb : bbase + j + 1 ≤ ttop)
    (hmaV : MonValid pool mtop0 ma.toNat) (hmbV : MonValid pool mtop0 (tmon.getD (bbase +
        j) 0#64).toNat)
    (hcaV : CoefValid bnPool btop0 ca) (hcbV : CoefValid bnPool btop0 (tcoef.getD (bbase + j) 0#64))
    (hv1 : ∀ k < ttop + cnt, MonValid pool1 mtop (tm1.getD k 0#64).toNat ∧
      CoefValid bnPool1 btop1 (tc1.getD k 0#64))
    (htm2 : tm2 = tm1.set (ttop + cnt) (BitVec.ofNat 64 mtop)) (htc2 : tc2 = tc1.set (ttop + cnt) c)
    (hcEq : coefVal bnPool2 c = coefVal bnPool1 ca * coefVal bnPool1 (tcoef.getD (bbase + j) 0#64))
    (hmonEq : monWordsDen ctx (monSlice pool2 mtop) =
      monWordsDen ctx (monSlice pool1 ma.toNat) *
        monWordsDen ctx (monSlice pool1 (tmon.getD (bbase + j) 0#64).toNat))
    (hden1 : polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 ttop cnt) =
      polyDenB ctx pool bnPool (polySlice tmon tcoef ttop cnt0) +
        (coefVal bnPool ca • monWordsDen ctx (monSlice pool ma.toNat)) *
          polyDenB ctx pool bnPool (polySlice tmon tcoef bbase j)) :
    polyDenB ctx pool2 bnPool2 (polySlice tm2 tc2 ttop (cnt + 1)) =
      polyDenB ctx pool bnPool (polySlice tmon tcoef ttop cnt0) +
        (coefVal bnPool ca • monWordsDen ctx (monSlice pool ma.toNat)) *
          polyDenB ctx pool bnPool (polySlice tmon tcoef bbase (j + 1)) := by
  have htm2L : tm2.length = unit := by rw [htm2]; simp [htm1L]
  have htc2L : tc2.length = unit := by rw [htc2]; simp [htc1L]
  have hpref : polySlice tm2 tc2 ttop cnt = polySlice tm1 tc1 ttop cnt :=
    polySlice_prefix (by rw [htm2, bv64_take_set_ge _ _ _ _ (by omega)])
      (by rw [htc2, bv64_take_set_ge _ _ _ _ (by omega)]) (Nat.le_refl _) (by omega) (by omega)
          (by omega) (by omega)
  have htv : TermsValidB pool1 mtop bnPool1 btop1 (polySlice tm1 tc1 ttop cnt) := by
    intro t ht; rw [List.mem_iff_getElem] at ht; rcases ht with ⟨i, hi, rfl⟩
    have hlen := polySlice_length tm1 tc1 ttop cnt (by omega) (by omega)
    rw [polySlice_getElem _ _ _ _ i (by omega) (by omega) (by omega),
      bv64_getElem_getD0 tm1 (by omega) rfl, bv64_getElem_getD0 tc1 (by omega) rfl]
    exact hv1 (ttop + i) (by omega)
  rw [polySlice_succ _ _ _ _ (by omega) (by omega), polyDenB_append, hpref,
    (polyDenB_prefix ctx hp2Pref hmLe2 (by omega) hbp2Pref hbLe2 (by omega) htv).2, hden1,
    polySlice_succ _ _ _ _ (by omega) (by omega), polyDenB_append, Semiring.left_distrib,
        ← AddCommMonoid.add_assoc]
  congr 1; simp only [polyDenB, AddCommMonoid.add_zero,
    show tm2[ttop + cnt]'(by omega) = BitVec.ofNat 64 mtop by
      rw [bv64_getElem_getD0 tm2 (by omega) rfl, htm2, bv64_getD_set_self _ _ _ (by omega)],
    show tc2[ttop + cnt]'(by omega) = c by
      rw [bv64_getElem_getD0 tc2 (by omega) rfl, htc2, bv64_getD_set_self _ _ _ (by omega)],
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mtop < 2 ^ 64), hmonEq, hcEq,
    (monValid_prefix hp1Pref hmLe1 (by omega) hmaV).2, (monValid_prefix hp1Pref hmLe1
        (by omega) hmbV).2,
    (coefValid_prefix hbp1Pref hbLe1 (by omega) hcaV).2, (coefValid_prefix hbp1Pref hbLe1
        (by omega) hcbV).2]
  rw [bv64_getElem_getD0 tmon (by omega) rfl, bv64_getElem_getD0 tcoef (by omega) rfl,
      zsmul_mul_zsmul]

public theorem int_mul_slices_zero_post {unit : Nat}
    {hdr pool tmon tcoef bnPool pk2 : List (BitVec 64)} {abase alen bbase blen : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 3 * unit) (htmL : tmon.length = unit)
    (htcL : tcoef.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool) (hideal : IntIdealSound hdr pool tmon tcoef
        bnPool)
    (h0 : alen = 0#64 ∨ blen = 0#64) (hpk2' : pk2 = (hdr.set 5 (hdr.getD 1 0#64)).set 6 0#64) :
    IntStateWf unit pk2 pool tmon tcoef bnPool ∧ IntIdealSound pk2 pool tmon tcoef bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool pk2 pool tmon tcoef bnPool ∧
    pk2.getD 2 0#64 = hdr.getD 2 0#64 ∧ pk2.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat, pk2.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      pk2.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧ pk2.getD (192 + s) 0#64 =
          hdr.getD (192 + s) 0#64) ∧
    (∀ u, 10 ≤ u → u ≤ 13 → pk2.getD u 0#64 = hdr.getD u 0#64) ∧
    (pk2.getD 5 0#64).toNat + (pk2.getD 6 0#64).toNat ≤ (pk2.getD 1 0#64).toNat ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPool (polySlice tmon tcoef (pk2.getD 5 0#64).toNat
          (pk2.getD 6 0#64).toNat) =
      polyDenB ctx pool bnPool (polySlice tmon tcoef abase.toNat alen.toNat) *
        polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat)) := by
  have hgOth : ∀ u, (u ≠ 5 ∧ u ≠ 6) → pk2.getD u 0#64 = hdr.getD u 0#64 := fun u ⟨h5, h6⟩ => by
    rw [hpk2', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
  obtain ⟨hwf', hideal', hext⟩ := intState_hdr_scratch_pres hpL htmL htcL hbpL hwf hideal
      fun u hu => hgOth u (by omega)
  have hg5 : pk2.getD 5 0#64 = hdr.getD 1 0#64 := by
      rw [hpk2', bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp [hhL])]
  have hg6 : pk2.getD 6 0#64 = 0#64 := by rw [hpk2', bv64_getD_set_self _ _ _ (by simp [hhL])]
  exact ⟨hwf', hideal', hext, hgOth 2 (by omega), hgOth 4 (by omega),
    fun s _ => ⟨hgOth (64 + s) (by omega), hgOth (128 + s) (by omega), hgOth (192 + s) (by omega)⟩,
    fun u hu1 hu2 => hgOth u (by omega), by rw [hg5, hg6, hgOth 1 (by omega)]; simp,
    fun ctx => by
        rw [hg5, hg6]; rcases h0 with rfl | rfl <;> simp [polySlice_zero, polyDenB,
        Semiring.zero_mul, Semiring.mul_zero]⟩

public theorem int_mul_slices_step_den {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1
      hdr2 pool2 tm2 tc2 bnPool2 : List (BitVec 64)} {abase alen bbase blen ttop i : BitVec 64}
    (hp1L : pool1.length = 3 * unit) (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit) (hbp1L : bnPool1.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool) (httEq : ttop = hdr.getD 1 0#64)
    (habnd : abase.toNat + alen.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ (hdr.getD 1 0#64).toNat) (hilt : i.toNat < alen.toNat)
    (hh1_1 : hdr1.getD 1 0#64 = ttop) (hmLe : (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat)
    (hmU : (hdr1.getD 0 0#64).toNat ≤ 3 * unit)
    (hbLe : (hdr.getD 7 0#64).toNat ≤ (hdr1.getD 7 0#64).toNat) (hbU :
        (hdr1.getD 7 0#64).toNat ≤ 4 * unit)
    (hp1Pref : pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (hbp1Pref : bnPool1.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat)
    (htm1Pref : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htc1Pref : tc1.take ttop.toNat = tcoef.take ttop.toNat) (_hu58 : 2048 + 16 * unit < 2 ^ 58)
    (hden1 : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 ttop.toNat (hdr1.getD 14 0#64).toNat) =
        polyDenB ctx pool bnPool (polySlice tmon tcoef abase.toNat i.toNat) *
          polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat))
    (hrowDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool2 bnPool2 (polySlice tm2 tc2 (hdr1.getD 1 0#64).toNat
          (hdr2.getD 14 0#64).toNat) =
        polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 (hdr1.getD 1 0#64).toNat
            (hdr1.getD 14 0#64).toNat) +
          (coefVal bnPool1 (tcoef.getD (abase.toNat + i.toNat) 0#64) •
            monWordsDen ctx (monSlice pool1 (tmon.getD (abase.toNat + i.toNat) 0#64).toNat)) *
            polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 bbase.toNat blen.toNat)) :
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool2 bnPool2 (polySlice tm2 tc2 ttop.toNat (hdr2.getD 14 0#64).toNat) =
        polyDenB ctx pool bnPool (polySlice tmon tcoef abase.toNat (i + 1).toNat) *
          polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat) := by
  intro α _ ctx; have httU : (hdr.getD 1 0#64).toNat ≤ unit := hwf.2.2.2.2.2.1
  have hrd := hrowDen ctx; rw [hh1_1, hden1 ctx] at hrd
  have haiV := hwf.2.2.2.2.2.2.2.2.2.1 (abase.toNat + i.toNat) (by omega)
  have hbbDen : polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 bbase.toNat blen.toNat) =
      polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat) := by
    rw [polySlice_prefix htm1Pref htc1Pref (by rw [httEq]; exact hbbnd)
      (by rw [httEq]; omega) (by rw [httEq]; omega) (by rw [httEq]; omega) (by rw [httEq]; omega)]
    exact (polyDenB_prefix ctx hp1Pref hmLe (by omega) hbp1Pref hbLe (by omega) fun t ht => by
      rw [List.mem_iff_getElem] at ht; rcases ht with ⟨u, hu, rfl⟩
      have hlen := polySlice_length tmon tcoef bbase.toNat blen.toNat (by omega) (by omega)
      rw [polySlice_getElem _ _ _ _ u (by omega) (by omega) (by omega),
        bv64_getElem_getD0 tmon (by omega) rfl, bv64_getElem_getD0 tcoef (by omega) rfl]
      exact hwf.2.2.2.2.2.2.2.2.2.1 (bbase.toNat + u) (by omega)).2
  rw [hrd, (monValid_prefix hp1Pref hmLe (by omega) haiV.1).2,
      (coefValid_prefix hbp1Pref hbLe (by omega) haiV.2).2,
    hbbDen, bv64_add1_toNat i (by omega), polySlice_succ _ _ _ _ (by omega) (by omega),
        polyDenB_append,
    Semiring.right_distrib]
  congr 1; simp only [polyDenB, AddCommMonoid.add_zero]
  rw [bv64_getElem_getD0 tmon (by omega) rfl, bv64_getElem_getD0 tcoef (by omega) rfl]

public theorem int_mul_slices_post {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1
      hdr2 tm2 tc2 bnPool2 hdr' : List (BitVec 64)} {abase alen bbase blen ttop cnt k : BitVec 64}
    (_hhL : hdr.length = 2048) (hpL : pool.length = 3 * unit) (hp1L : pool1.length = 3 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit) (htm1L : tm1.length = unit)
    (htc1L : tc1.length = unit) (htm2L : tm2.length = unit) (htc2L : tc2.length = unit)
    (hbpL : bnPool.length = 4 * unit) (_hbp1L : bnPool1.length = 4 * unit) (hbp2L : bnPool2.length =
        4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool) (hideal : IntIdealSound hdr pool tmon tcoef
        bnPool)
    (httEq : ttop = hdr.getD 1 0#64) (hmLe : (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat)
    (hmU : (hdr1.getD 0 0#64).toNat ≤ 3 * unit) (hbLe1 : (hdr.getD 7 0#64).toNat ≤
        (hdr1.getD 7 0#64).toNat)
    (hbLe2 : (hdr1.getD 7 0#64).toNat ≤ (hdr2.getD 7 0#64).toNat) (hbU2 :
        (hdr2.getD 7 0#64).toNat ≤ 4 * unit)
    (hp1Pref : pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (hbp1Pref : bnPool1.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat)
    (hbp2Pref : bnPool2.take (hdr1.getD 7 0#64).toNat = bnPool1.take (hdr1.getD 7 0#64).toNat)
    (hfit : ttop.toNat + cnt.toNat ≤ unit) (hkLe : k.toNat ≤ cnt.toNat)
    (hh1Oth : ∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → hdr1.getD u 0#64 = hdr.getD u 0#64)
    (hh2Oth : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → hdr2.getD u 0#64 = hdr1.getD u 0#64)
    (hh2L : hdr2.length = 2048) (htm1Pref : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htc1Pref : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (htm2Pref : tm2.take ttop.toNat = tm1.take ttop.toNat) (htc2Pref : tc2.take ttop.toNat =
        tc1.take ttop.toNat)
    (hv1 : ∀ u < ttop.toNat + cnt.toNat, MonValid pool1 (hdr1.getD 0 0#64).toNat
        (tm1.getD u 0#64).toNat ∧
      CoefValid bnPool1 (hdr1.getD 7 0#64).toNat (tc1.getD u 0#64))
    (hv2 : ∀ u < k.toNat, MonValid pool1 (hdr1.getD 0 0#64).toNat (tm2.getD (ttop.toNat +
        u) 0#64).toNat ∧
      CoefValid bnPool2 (hdr2.getD 7 0#64).toNat (tc2.getD (ttop.toNat + u) 0#64))
    (hden1 : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 ttop.toNat cnt.toNat) =
        polyDenB ctx pool bnPool (polySlice tmon tcoef abase.toNat alen.toNat) *
          polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat))
    (hcombDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool1 bnPool2 (polySlice tm2 tc2 ttop.toNat k.toNat) =
        polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 ttop.toNat cnt.toNat))
    (hhdr' : hdr' = ((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k) (hu58 : 2048 + 16 *
        unit < 2 ^ 58) :
    IntStateWf unit hdr' pool1 tm2 tc2 bnPool2 ∧ IntIdealSound hdr' pool1 tm2 tc2 bnPool2 ∧
    IntExtends hdr pool tmon tcoef bnPool hdr' pool1 tm2 tc2 bnPool2 ∧
    hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧ hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat, hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧ hdr'.getD (192 + s) 0#64 =
          hdr.getD (192 + s) 0#64) ∧
    (∀ u, 10 ≤ u → u ≤ 13 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
    (hdr'.getD 5 0#64).toNat + (hdr'.getD 6 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool1 bnPool2 (polySlice tm2 tc2 (hdr'.getD 5 0#64).toNat
          (hdr'.getD 6 0#64).toNat) =
      polyDenB ctx pool bnPool (polySlice tmon tcoef abase.toNat alen.toNat) *
        polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat)) := by
  have hg1 : hdr'.getD 1 0#64 = ttop + k := by
      rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
  have hg5 : hdr'.getD 5 0#64 = ttop := by
      rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp [hh2L])]
  have hg6 : hdr'.getD 6 0#64 = k := by rw [hhdr', bv64_getD_set_self _ _ _ (by simp [hh2L])]
  have hg23 : ∀ u, (u ≠ 1 ∧ u ≠ 5 ∧ u ≠ 6) → hdr'.getD u 0#64 = hdr2.getD u 0#64 := fun u ⟨_, _,
      _⟩ => by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
        bv64_getD_set_ne _ _ _ _ (by omega)]
  have hg0 : hdr'.getD 0 0#64 = hdr1.getD 0 0#64 := (hg23 0 (by omega)).trans (hh2Oth 0 (by omega)
      (by omega) (by omega) (by omega) (by omega))
  have hg7 : hdr'.getD 7 0#64 = hdr2.getD 7 0#64 := hg23 7 (by omega)
  have hgOth : ∀ u, (u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 5 ∧ u ≠ 6 ∧ u ≠ 7 ∧ u ≠ 8 ∧ u ≠ 9 ∧ u ≠ 14 ∧ u ≠ 15) →
      hdr'.getD u 0#64 = hdr.getD u 0#64 :=
    fun u ⟨h0, h1, h5, h6, h7, h8, h9, h14, h15⟩ => (hg23 u ⟨h1, h5,
        h6⟩).trans ((hh2Oth u h7 h8 h9 h14 h15).trans (hh1Oth u h0 h7 h8 h9 h14))
  have httk : (ttop + k).toNat = ttop.toNat + k.toNat := bv64_add_toNat ttop k (by omega)
  have hbp2p : bnPool2.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat := by
    have h := congrArg (List.take (hdr.getD 7 0#64).toNat) hbp2Pref; rw [List.take_take,
        List.take_take, Nat.min_eq_left hbLe1] at h; exact h.trans hbp1Pref
  obtain ⟨hwf', hideal', hext⟩ := intState_extend_pres hpL hp1L htmL htm2L htcL htc2L hbpL hbp2L
    hwf hideal (by rw [hg0]; exact hmLe) (by rw [hg0]; exact hmU) (by
        rw [hg1, httk, ← httEq];
        omega)
    (by rw [hg1, httk]; omega) (by rw [hg7]; omega) (by rw [hg7]; exact hbU2) hp1Pref
    (by rw [← httEq]; exact htm2Pref.trans htm1Pref) (by
        rw [← httEq];
        exact htc2Pref.trans htc1Pref)
    hbp2p (fun u hu => hgOth u (by omega)) fun u hu => by
      rw [hg0, hg7]; rw [hg1, httk] at hu
      by_cases hlt : u < ttop.toNat
      · rw [list_getD_prefix 0#64 htm2Pref hlt (by omega) (by omega),
            list_getD_prefix 0#64 htc2Pref hlt (by omega) (by omega)]
        have h := hv1 u (by omega); exact ⟨h.1, (coefValid_prefix hbp2Pref hbLe2 (by omega) h.2).1⟩
      · rw [show u = ttop.toNat + (u - ttop.toNat) by omega]; exact hv2 (u - ttop.toNat) (by omega)
  exact ⟨hwf', hideal', hext, hgOth 2 (by omega), hgOth 4 (by omega),
    fun s _ => ⟨hgOth (64 + s) (by omega), hgOth (128 + s) (by omega), hgOth (192 + s) (by omega)⟩,
    fun u hu1 hu2 => hgOth u (by omega), by rw [hg5, hg6, hg1, httk]; exact Nat.le_refl _,
    fun ctx => by rw [hg5, hg6, hcombDen ctx, hden1 ctx]⟩

public theorem int_pow_update_pair {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' : List (BitVec 64)} {i1 i2 : Nat}
    (hhL : hdr.length = 2048) (hpL : pool.length = 3 * unit) (htmL : tmon.length = unit)
    (htcL : tcoef.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool) (hideal : IntIdealSound hdr pool tmon tcoef
        bnPool)
    (hi1 : i1 = 10 ∨ i1 = 12) (hi2 : i2 = i1 + 1)
    (_h56 : (hdr.getD 5 0#64).toNat + (hdr.getD 6 0#64).toNat ≤ (hdr.getD 1 0#64).toNat)
    (hhdr' : hdr' = (hdr.set i1 (hdr.getD 5 0#64)).set i2 (hdr.getD 6 0#64)) :
    IntStateWf unit hdr' pool tmon tcoef bnPool ∧ IntIdealSound hdr' pool tmon tcoef bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool hdr' pool tmon tcoef bnPool ∧
    hdr'.getD i1 0#64 = hdr.getD 5 0#64 ∧ hdr'.getD i2 0#64 = hdr.getD 6 0#64 ∧
    (∀ u, u ≠ i1 → u ≠ i2 → hdr'.getD u 0#64 = hdr.getD u 0#64) := by
  have hgOth : ∀ u, (u ≠ i1 ∧ u ≠ i2) → hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u ⟨_, _⟩ => by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
  obtain ⟨hwf', hideal', hext⟩ := intState_hdr_scratch_pres hpL htmL htcL hbpL hwf hideal
      fun u hu => hgOth u (by omega)
  exact ⟨hwf', hideal', hext,
    by rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)],
    by rw [hhdr', bv64_getD_set_self _ _ _ (by simp [hhL]; omega)], fun u h1 h2 => hgOth u ⟨h1, h2⟩⟩

public theorem int_op_pow_init_one {unit : Nat}
    {hdr pool tmon tcoef bnPool tm1 tc1 hdr1 : List (BitVec 64)} {ttop : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 3 * unit) (htmL : tmon.length = unit)
    (htcL : tcoef.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool) (hideal : IntIdealSound hdr pool tmon tcoef
        bnPool)
    (httEq : ttop = hdr.getD 1 0#64) (httLt : ttop.toNat < unit) (hu58 : 2048 + 16 * unit < 2 ^ 58)
    (htm1 : tm1 = tmon.set ttop.toNat 0#64) (htc1 : tc1 = tcoef.set ttop.toNat 3#64)
    (hhdr1 : hdr1 = hdr.set 1 (ttop + 1#64)) :
    IntStateWf unit hdr1 pool tm1 tc1 bnPool ∧ IntIdealSound hdr1 pool tm1 tc1 bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool hdr1 pool tm1 tc1 bnPool ∧
    ttop.toNat + 1 ≤ (hdr1.getD 1 0#64).toNat ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPool (polySlice tm1 tc1 ttop.toNat 1) = 1) := by
  have htm1L : tm1.length = unit := by rw [htm1]; simp [htmL]
  have htc1L : tc1.length = unit := by rw [htc1]; simp [htcL]
  have htt1 : (ttop + 1#64).toNat = ttop.toNat + 1 := bv64_add1_toNat ttop (by omega)
  have hg1 : hdr1.getD 1 0#64 = ttop + 1#64 := by rw [hhdr1, bv64_getD_set_self _ _ _ (by omega)]
  have hgOth : ∀ u, u ≠ 1 → hdr1.getD u 0#64 = hdr.getD u 0#64 := fun u _ => by
    rw [hhdr1, bv64_getD_set_ne _ _ _ _ (by omega)]
  obtain ⟨hwf1, hideal1, hext1⟩ := intState_extend_pres hpL hpL htmL htm1L htcL htc1L hbpL hbpL
    hwf hideal (by rw [hgOth 0 (by omega)]; exact Nat.le_refl _) (by
        rw [hgOth 0 (by omega)];
        exact hwf.2.1)
    (by rw [hg1, htt1, ← httEq]; omega) (by rw [hg1, htt1]; omega)
    (by rw [hgOth 7 (by omega)]; exact Nat.le_refl _) (by
        rw [hgOth 7 (by omega)];
        exact hwf.2.2.2.2.1)
    rfl (by rw [← httEq, htm1, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [← httEq, htc1, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)]) rfl (fun u hu =>
        hgOth u (by omega)) fun k hk => by
      rw [hgOth 0 (by omega), hgOth 7 (by omega)]; rw [hg1, htt1] at hk; rw [htm1, htc1]
      by_cases hlt : k < ttop.toNat
      · rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
        exact hwf.2.2.2.2.2.2.2.2.2.1 k (by rw [← httEq]; exact hlt)
      · rw [show k = ttop.toNat by omega, bv64_getD_set_self _ _ _ (by omega),
            bv64_getD_set_self _ _ _ (by omega)]
        have hm1 := hwf.1; have hp0' : (pool.getD 0 0#64).toNat = 0 := by rw [hwf.2.2.1]; rfl
        exact ⟨⟨by change 0 < _; omega, by rw [hpL]; exact hwf.2.1,
          by change 0 + 1 + (pool.getD 0 0#64).toNat ≤ _; omega⟩, Or.inl rfl⟩
  refine ⟨hwf1, hideal1, hext1, by rw [hg1, htt1]; exact Nat.le_refl _, fun ctx => ?_⟩
  rw [show (1 : Nat) = 0 + 1 from rfl, polySlice_succ _ _ _ _ (by omega) (by omega), polySlice_zero,
      List.nil_append,
    show tm1[ttop.toNat + 0]'(by omega) = 0#64 by
      rw [bv64_getElem_getD0 tm1 (by omega) (Nat.add_zero _), htm1,
          bv64_getD_set_self _ _ _ (by omega)],
    show tc1[ttop.toNat + 0]'(by omega) = 3#64 by
      rw [bv64_getElem_getD0 tc1 (by omega) (Nat.add_zero _), htc1,
          bv64_getD_set_self _ _ _ (by omega)],
    polyDenB_const ctx pool bnPool 3#64 hwf.2.2.1, show coefVal bnPool 3#64 = 1 from rfl]
  exact Ring.intCast_one

public theorem int_op_pow_finish {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1 hdr' : List (BitVec 64)}
    {rb rl newId : BitVec 64} {exp : Nat}
    (hh1L : hdr1.length = 2048) (hpL : pool.length = 3 * unit) (hp1L : pool1.length = 3 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit) (htm1L : tm1.length = unit)
    (htc1L : tc1.length = unit) (hbpL : bnPool.length = 4 * unit) (hbp1L : bnPool1.length =
        4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool) (hideal : IntIdealSound hdr pool tmon tcoef
        bnPool)
    (hwf1 : IntStateWf unit hdr1 pool1 tm1 tc1 bnPool1) (hideal1 : IntIdealSound hdr1 pool1 tm1 tc1
        bnPool1)
    (hext1 : IntExtends hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1)
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat) (hspEq1 : hdr1.getD 2 0#64 = hdr.getD 2 0#64)
    (hnsEq1 : hdr1.getD 4 0#64 = hdr.getD 4 0#64)
    (hstk1 : ∀ s < (hdr.getD 2 0#64).toNat, hdr1.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr1.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧ hdr1.getD (192 + s) 0#64 =
          hdr.getD (192 + s) 0#64)
    (hrBnd : rb.toNat + rl.toNat ≤ (hdr1.getD 1 0#64).toNat)
    (hnewId : newId = 0#64 ∨ (newId = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 ∧
        0 < exp))
    (hden : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 rb.toNat rl.toNat) =
        (intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)) ^ exp)
    (hhdr' : hdr' = ((hdr1.set (64 + ((hdr.getD 2 0#64).toNat - 1)) rb).set
        (128 + ((hdr.getD 2 0#64).toNat - 1)) rl).set (192 + ((hdr.getD 2 0#64).toNat - 1)) newId) :
    1 ≤ (hdr.getD 2 0#64).toNat ∧ IntStateWf unit hdr' pool1 tm1 tc1 bnPool1 ∧
    IntIdealSound hdr' pool1 tm1 tc1 bnPool1 ∧
    IntExtends hdr pool tmon tcoef bnPool hdr' pool1 tm1 tc1 bnPool1 ∧
    hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧ hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat - 1, hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧ hdr'.getD (192 + s) 0#64 =
          hdr.getD (192 + s) 0#64) ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx hdr' pool1 tm1 tc1 bnPool1 ((hdr.getD 2 0#64).toNat - 1) =
        (intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)) ^ exp) := by
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.2.2.1
  let top := (hdr.getD 2 0#64).toNat - 1
  have hgB : hdr'.getD (64 + top) 0#64 = rb := by
      rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
  have hgL : hdr'.getD (128 + top) 0#64 = rl := by
      rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by rw [List.length_set, hh1L]; omega)]
  have hgI : hdr'.getD (192 + top) 0#64 = newId := by
      rw [hhdr',
      bv64_getD_set_self _ _ _ (by rw [List.length_set, List.length_set, hh1L]; omega)]
  have hgOth : ∀ u, (u ≠ 64 + top ∧ u ≠ 128 + top ∧ u ≠ 192 + top) → hdr'.getD u 0#64 =
      hdr1.getD u 0#64 :=
    fun u ⟨_, _, _⟩ => by
        rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega),
        bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
  have hnid01 : newId = 0#64 ∨ newId = 1#64 := hnewId.elim Or.inl fun ⟨h,
      _⟩ => h ▸ (hwf.2.2.2.2.2.2.2.2.2.2.1 top (by omega)).2
  have ⟨hm1, hmU, hp0, hb1, hbU, httU, hspU, hnhU, hnsU, htWf, hsWf, hhWf, hstWf⟩ := hwf1
  have hwf' : IntStateWf unit hdr' pool1 tm1 tc1 bnPool1 :=
    ⟨by rw [hgOth 0 (by omega)]; exact hm1, by rw [hgOth 0 (by omega)]; exact hmU, hp0,
      by rw [hgOth 7 (by omega)]; exact hb1, by rw [hgOth 7 (by omega)]; exact hbU,
      by rw [hgOth 1 (by omega)]; exact httU, by rw [hgOth 2 (by omega)]; exact hspU,
      by rw [hgOth 3 (by omega)]; exact hnhU, by rw [hgOth 4 (by omega)]; exact hnsU,
      fun k hk => by
          rw [hgOth 0 (by omega), hgOth 7 (by omega)]; rw [hgOth 1 (by omega)] at hk;
          exact htWf k hk,
      fun s hs => by
        rw [hgOth 2 (by omega), hspEq1] at hs; rw [hgOth 1 (by omega)]
        by_cases hlt : s < top
        · rw [hgOth (64 + s) (by omega), hgOth (128 + s) (by omega), hgOth (192 + s) (by omega)];
              exact hsWf s (by rw [hspEq1]; exact hs)
        · rw [show s = top by omega, hgB, hgL, hgI]; exact ⟨hrBnd, hnid01⟩,
      fun h hh => by
          rw [hgOth 3 (by omega)] at hh; rw [hgOth (256 + h) (by omega),
          hgOth (512 + h) (by omega), hgOth 1 (by omega)]; exact hhWf h hh,
      fun t ht => by
          rw [hgOth 4 (by omega)] at ht; rw [hgOth (768 + t) (by omega),
          hgOth (1280 + t) (by omega), hgOth 1 (by omega)]; exact hstWf t ht⟩
  have hext1' : IntExtends hdr1 pool1 tm1 tc1 bnPool1 hdr' pool1 tm1 tc1 bnPool1 :=
    ⟨by rw [hgOth 0 (by omega)]; exact Nat.le_refl _, by
        rw [hgOth 1 (by omega)];
        exact Nat.le_refl _,
      by rw [hgOth 7 (by omega)]; exact Nat.le_refl _, rfl, rfl, rfl, rfl, hgOth 3 (by omega),
      by rw [hgOth 4 (by omega)]; exact Nat.le_refl _,
      fun h _ => ⟨hgOth (256 + h) (by omega), hgOth (512 + h) (by omega)⟩,
      fun t _ => ⟨hgOth (768 + t) (by omega), hgOth (1280 + t) (by omega)⟩⟩
  have htopDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx hdr' pool1 tm1 tc1 bnPool1 top = (intStkDen ctx hdr pool tmon tcoef bnPool top)
      ^ exp :=
    fun ctx => by unfold intStkDen; rw [hgB, hgL]; exact hden ctx
  have hideal' : IntIdealSound hdr' pool1 tm1 tc1 bnPool1 := fun ctx hhyps => by
    have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, intHypDen ctx hdr1 pool1 tm1 tc1 bnPool1 h = 0 :=
        fun h hh => by
      rw [← intExtends_hypDen hwf1 hp1L hp1L htm1L htm1L htc1L htc1L hbp1L hbp1L hext1' hwf' hh
          ctx]; exact hhyps h (by rw [hgOth 3 (by omega)]; exact hh)
    have hb1 := hideal1 ctx hhyps1
    have hb0 := hideal ctx fun h hh => by
      rw [← intExtends_hypDen hwf hpL hp1L htmL htm1L htcL htc1L hbpL hbp1L hext1 hwf1 hh ctx];
          exact hhyps1 h (by rw [hext1.2.2.2.2.2.2.2.1]; exact hh)
    refine ⟨fun s hs hid => ?_, fun t ht => by
      rw [hgOth 4 (by omega)] at ht; rw [intExtends_stepDen hwf1 hp1L hp1L htm1L htm1L htc1L htc1L
          hbp1L hbp1L hext1' hwf' ht ctx]; exact hb1.2 t ht⟩
    rw [hgOth 2 (by omega), hspEq1] at hs
    by_cases hlt : s < top
    · rw [hgOth (192 + s) (by omega)] at hid
      rw [intExtends_stkDen hwf1 hp1L hp1L htm1L htm1L htc1L htc1L hbp1L hbp1L hext1' hwf' (by
          rw
          [hspEq1]; exact hs) (hgOth (64 + s) (by omega)) (hgOth (128 + s) (by omega)) ctx]
      exact hb1.1 s (by rw [hspEq1]; exact hs) hid
    · have hse : s = top := by omega
      rw [hse, hgI] at hid; rw [hse]
      rcases hnewId with rfl | ⟨rfl, hexpPos⟩
      · exact absurd hid (by decide)
      · rw [htopDen ctx, hb0.1 top (by omega) hid]
        cases exp with | zero => omega | succ k => rw [Semiring.pow_succ, Semiring.mul_zero]
  exact ⟨hsp1, hwf', hideal', intExtends_trans hext1 hext1',
    by rw [hgOth 2 (by omega), hspEq1], by rw [hgOth 4 (by omega), hnsEq1],
    fun s hs => ⟨by rw [hgOth (64 + s) (by omega), (hstk1 s (by omega)).1],
      by rw [hgOth (128 + s) (by omega), (hstk1 s (by omega)).2.1],
      by rw [hgOth (192 + s) (by omega), (hstk1 s (by omega)).2.2]⟩, htopDen⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
