/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCombineProofs

/-!
# `GrindCheckers.CommRing.IntEvalLemmas`: Profile B Evaluator Pure Lemmas

Pure polymorphic (`[CommRing α]`) postcondition and workspace-split lemmas for
`crp_int_eval_step` and `crp_int_eval_rpn` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.GrindCheckers.CommRing
open Std.ExtHashMap Lean.Grind Lean.Grind.CommRing LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
/-- Targeted 4-array split exposing `hdr`, `pool`, `tmon`, `tcoef` for evaluator steps. -/
public theorem intWorkMem_split_hptc_eval {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 3 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ bnPool.length = 4 * unit.toNat ∧ 64 ≤ unit.toNat ∧
    2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrPool work) pool ⋆ array64 (intPtrTmon work unit) tmon ⋆
        array64 (intPtrTcoef work unit) tcoef ⋆ Rrest) m ∧
      ∀ hdr' pool' tmon' tcoef' m', hdr'.length = 2048 → pool'.length = 3 * unit.toNat →
        tmon'.length = unit.toNat → tcoef'.length = unit.toNat →
        (array64 work hdr' ⋆ array64 (intPtrPool work) pool' ⋆
          array64 (intPtrTmon work unit) tmon' ⋆ array64 (intPtrTcoef work unit) tcoef' ⋆
          Rrest) m' →
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩ :=
    intWorkMem_to_sep hm
  let tailP : Mem 64 → Prop :=
    array64 (intPtrTmpMon work unit) tmpMon ⋆ array64 (intPtrTmpCoef work unit) tmpCoef ⋆
    array64 (intPtrIx work unit) ix ⋆ array64 (intPtrIx2 work unit) ix2 ⋆
    array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA ⋆
    array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆ R
  exact ⟨h1, h2, h3, h4, h9, h13, h14, tailP,
    by simp only [tailP, sep_assoc] at hsep ⊢; exact hsep,
    fun _ _ _ _ _ hh' hp' htm' htc' hm' =>
      intWorkMem_of_sep hh' hp' htm' htc' h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
        (by simp only [tailP, sep_assoc] at hm' ⊢; exact hm')⟩
public theorem intStkList_ext {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)}
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hpL : pool.length = 3 * unit) (hpL' : pool'.length = 3 * unit)
    (htmL : tmon.length = unit) (htmL' : tmon'.length = unit)
    (htcL : tcoef.length = unit) (htcL' : tcoef'.length = unit)
    (hbpL : bnPool.length = 4 * unit) (hbpL' : bnPool'.length = 4 * unit)
    (hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool')
    (hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool')
    {α : Type} [CommRing α] (ctx : Context α) :
    ∀ k ≤ (hdr.getD 2 0#64).toNat,
      (∀ s < k, hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64) →
      intStkList ctx hdr' pool' tmon' tcoef' bnPool' k =
        intStkList ctx hdr pool tmon tcoef bnPool k
  | 0, _, _ => rfl
  | k + 1, hk, hstk => by
    simp only [intStkList]; have htop := hstk k (Nat.lt_succ_self k)
    rw [intExtends_stkDen hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL' hext hwf'
        (by omega) htop.1 htop.2 ctx,
      intStkList_ext hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL' hext hwf' ctx k (by omega)
        (fun s hs => hstk s (Nat.lt_succ_of_lt hs))]
public theorem int_denoteInt56K_eq (w : BitVec 64) :
    let sv := w.sshiftRight 8
    (-(2 ^ 55 : Int) ≤ sv.toInt ∧ sv.toInt < 2 ^ 55) ∧
    (∀ {α : Type} [CommRing α],
      denoteInt56K (α := α) (Nat.shiftRight w.toNat 8) = Int.cast sv.toInt) ∧
    (∀ (bnPool : List (BitVec 64)) (btop : Nat),
      CoefValid bnPool btop ((sv <<< 1#64) ||| 1#64) ∧
      coefVal bnPool ((sv <<< 1#64) ||| 1#64) = sv.toInt) := by
  intro sv; have hwlt := w.isLt; have harg := shiftRight8_lt_of_lt64 w.toNat hwlt
  have hsvInt : sv.toInt = w.toInt / (2 ^ 8 : Nat) := by
    dsimp only [sv]; rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hcoefEq :
      coef56K (Nat.shiftRight w.toNat 8) = sv.toInt ∧
      -(2 ^ 55 : Int) ≤ sv.toInt ∧ sv.toInt < 2 ^ 55 := by
    unfold coef56K
    rw [show Nat.shiftRight w.toNat 8 = w.toNat / 2 ^ 8 from Nat.shiftRight_eq_div_pow w.toNat 8,
      hsvInt]
    cases hb : Nat.blt (w.toNat / 2 ^ 8) 36028797018963968
    · have hge : 36028797018963968 ≤ w.toNat / 2 ^ 8 := by
        have : ¬ (w.toNat / 2 ^ 8 < 36028797018963968) := fun h => by
          have := Nat.blt_eq.mpr h; rw [hb] at this; cases this
        omega
      have htoInt : w.toInt = (w.toNat : Int) - 2 ^ 64 := by
        rw [BitVec.toInt_eq_msb_cond,
          show w.msb = true by rw [BitVec.msb_eq_decide]; simp only [decide_eq_true_eq]; omega]
        simp
      have hns : Int.negSucc (Nat.sub 72057594037927935 (w.toNat / 2 ^ 8)) =
          ((w.toNat / 2 ^ 8 : Nat) : Int) - 72057594037927936 := by
        rw [Int.negSucc_eq]
        change -(((72057594037927935 - w.toNat / 2 ^ 8 : Nat) : Int) + 1) = _; omega
      dsimp only; rw [hns, htoInt]; omega
    · have hlt := Nat.blt_eq.mp hb
      have htoInt : w.toInt = (w.toNat : Int) := by
        rw [BitVec.toInt_eq_msb_cond,
          show w.msb = false by
            rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not]; omega]
        simp
      dsimp only; rw [Int.ofNat_eq_natCast, htoInt]; omega
  refine ⟨hcoefEq.2, fun {α} _ => by rw [denoteInt56K_eq_intCast _ harg, hcoefEq.1],
    fun bnPool btop => ?_⟩
  have hsh : (BitVec.ofInt 64 sv.toInt <<< 1) = (sv <<< 1#64) := by rw [BitVec.ofInt_toInt]; rfl
  simpa only [hsh] using coefVal_small_tag bnPool btop sv.toInt (by omega) (by omega)
public theorem rpnStepK_op_ring {α : Type} [CommRing α] (ctx : Context α) (w : BitVec 64)
    (stk : List α) :
    let op := (w &&& 255#64).toNat; let arg := (w >>> 8#64).toNat
    (op = 0 → rpnStepK ctx w.toNat stk = ctx.get arg :: stk) ∧
    (op = 1 → rpnStepK ctx w.toNat stk = (Int.cast (w.sshiftRight 8).toInt : α) :: stk) ∧
    (op = 2 → ∀ b a t, stk = b :: a :: t → rpnStepK ctx w.toNat stk = (a + b) :: t) ∧
    (op = 3 → ∀ b a t, stk = b :: a :: t → rpnStepK ctx w.toNat stk = (a - b) :: t) ∧
    (op = 4 → ∀ a t, stk = a :: t → rpnStepK ctx w.toNat stk = (-a) :: t) ∧
    (op = 5 → ∀ b a t, stk = b :: a :: t → rpnStepK ctx w.toNat stk = (a * b) :: t) ∧
    (op = 6 → ∀ a t, stk = a :: t → rpnStepK ctx w.toNat stk = (a ^ arg) :: t) := by
  have hland : (w &&& 255#64).toNat = Nat.land w.toNat 255 := by rw [BitVec.toNat_and]; rfl
  have hushr : (w >>> 8#64).toNat = Nat.shiftRight w.toNat 8 := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]; rfl
  refine ⟨fun h => by unfold rpnStepK; rw [← hland, h, ← hushr]; rfl,
    fun h => by unfold rpnStepK; rw [← hland, h, ← (int_denoteInt56K_eq w).2.1]; rfl,
    fun h b a t hs => by subst hs; unfold rpnStepK; rw [← hland, h]; rfl,
    fun h b a t hs => by subst hs; unfold rpnStepK; rw [← hland, h]; rfl,
    fun h a t hs => by subst hs; unfold rpnStepK; rw [← hland, h]; rfl,
    fun h b a t hs => by subst hs; unfold rpnStepK; rw [← hland, h]; rfl,
    fun h a t hs => by subst hs; unfold rpnStepK; rw [← hland, h, ← hushr]; rfl⟩

/-! ## 2. Private Helpers & Pure Postcondition Lemmas for `crp_int_eval_step` -/
private theorem int_getD_set_ite (l : List (BitVec 64)) (i j : Nat) (v : BitVec 64)
    (hi : i < l.length) :
    (l.set i v).getD j 0#64 = if j = i then v else l.getD j 0#64 := by
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]; exact bv64_getD_set_self l j v hi
  · simp only [h, ↓reduceIte]; exact bv64_getD_set_ne l i j v (Ne.symm h)
public theorem int_set_self_noop (l : List (BitVec 64)) (k : Nat) (hk : k < l.length) :
    l.set k (l.getD k 0#64) = l := by
  apply List.ext_getElem (by simp); intro i _ _
  by_cases h : i = k
  · subst h; rw [List.getElem_set_self, bv64_getElem_getD0 l hk rfl]
  · rw [List.getElem_set_ne (Ne.symm h)]
private theorem int_sub1_toNat (x : BitVec 64) (hx : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega))]; rfl
private theorem int_polySlice_one_set {tm tc : List (BitVec 64)} {k : Nat} {m c : BitVec 64}
    (htm : k < tm.length) (htc : k < tc.length) :
    polySlice (tm.set k m) (tc.set k c) k 1 = [(m, c)] := by
  rw [show (1 : Nat) = 0 + 1 from rfl, polySlice_succ _ _ _ _ (by simp; omega) (by simp; omega),
    polySlice_zero, List.nil_append, bv64_getElem_getD0 _ (by simp; omega) (Nat.add_zero _),
    bv64_getElem_getD0 _ (by simp; omega) (Nat.add_zero _),
    bv64_getD_set_self _ _ _ htm, bv64_getD_set_self _ _ _ htc]

private theorem int_tcV_set_top {unit : Nat} {hdr pool pool' tmon tcoef bnPool : List (BitVec 64)}
    {mtop' ttop : BitVec 64} (m c : BitVec 64) (htmL : tmon.length = unit)
    (htcL : tcoef.length = unit) (hpL' : pool'.length = 3 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ mtop'.toNat) (hmU : mtop'.toNat ≤ 3 * unit)
    (hpPref : pool'.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (httLt : ttop.toNat < unit) (htEq : ttop = hdr.getD 1 0#64)
    (ht1 : (ttop + 1#64).toNat = ttop.toNat + 1)
    (hmNew : MonValid pool' mtop'.toNat m.toNat)
    (hcNew : CoefValid bnPool (hdr.getD 7 0#64).toNat c) :
    ∀ k < (ttop + 1#64).toNat,
      MonValid pool' mtop'.toNat ((tmon.set ttop.toNat m).getD k 0#64).toNat ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat ((tcoef.set ttop.toNat c).getD k 0#64) := by
  intro k hk; rw [ht1] at hk
  by_cases hlt : k < ttop.toNat
  · rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
    have h0 := hwf.2.2.2.2.2.2.2.2.2.1 k (by rw [← htEq]; exact hlt)
    exact ⟨(monValid_prefix hpPref hmLe (by omega) h0.1).1, h0.2⟩
  · have hke : k = ttop.toNat := by omega
    subst hke; rw [bv64_getD_set_self _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
    exact ⟨hmNew, hcNew⟩

private theorem int_stk_top_update {unit spK : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' : List (BitVec 64)}
    {base' len' id' : BitVec 64} (hpL : pool.length = 3 * unit) (hpL' : pool'.length = 3 * unit)
    (htmL : tmon.length = unit) (htmL' : tmon'.length = unit)
    (htcL : tcoef.length = unit) (htcL' : tcoef'.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool)
    (hspK : spK ≤ (hdr.getD 2 0#64).toNat) (hspKlt : spK < 64)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ (hdr'.getD 0 0#64).toNat)
    (hmU : (hdr'.getD 0 0#64).toNat ≤ 3 * unit)
    (hpPref : pool'.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (htLe : (hdr.getD 1 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat)
    (htU : (hdr'.getD 1 0#64).toNat ≤ unit)
    (htmPref : tmon'.take (hdr.getD 1 0#64).toNat = tmon.take (hdr.getD 1 0#64).toNat)
    (htcPref : tcoef'.take (hdr.getD 1 0#64).toNat = tcoef.take (hdr.getD 1 0#64).toNat)
    (hg2 : (hdr'.getD 2 0#64).toNat = spK + 1) (hgB : hdr'.getD (64 + spK) 0#64 = base')
    (hgL : hdr'.getD (128 + spK) 0#64 = len') (hgI : hdr'.getD (192 + spK) 0#64 = id')
    (hgOth : ∀ u, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 2 ∧ u ≠ 64 + spK ∧ u ≠ 128 + spK ∧ u ≠ 192 + spK →
      hdr'.getD u 0#64 = hdr.getD u 0#64)
    (htcV' : ∀ k < (hdr'.getD 1 0#64).toNat,
      MonValid pool' (hdr'.getD 0 0#64).toNat (tmon'.getD k 0#64).toNat ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat (tcoef'.getD k 0#64))
    (hbnd' : base'.toNat + len'.toNat ≤ (hdr'.getD 1 0#64).toNat) (hid01 : id' = 0#64 ∨ id' = 1#64)
    (hidSound : ∀ {α : Type} [CommRing α] (ctx : Context α),
      (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
      id' = 1#64 → polyDenB ctx pool' bnPool (polySlice tmon' tcoef' base'.toNat len'.toNat) = 0) :
    IntStateWf unit hdr' pool' tmon' tcoef' bnPool ∧
    IntIdealSound hdr' pool' tmon' tcoef' bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkList ctx hdr' pool' tmon' tcoef' bnPool (hdr'.getD 2 0#64).toNat =
        polyDenB ctx pool' bnPool (polySlice tmon' tcoef' base'.toNat len'.toNat) ::
          intStkList ctx hdr pool tmon tcoef bnPool spK) := by
  have ⟨hm1, _, hp0, hb1, hbU, _, _, hnhLe, hnsLe, _, hstkWf, hhypWf, hstepWf⟩ := hwf
  have hg3 := hgOth 3 (by omega); have hg4 := hgOth 4 (by omega); have hg7 := hgOth 7 (by omega)
  have hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool :=
    ⟨by omega, hmU, by rw [list_getD_prefix 0#64 hpPref hm1 (by omega) (by omega)]; exact hp0,
      by rw [hg7]; exact hb1, by rw [hg7]; exact hbU, htU, by omega, by rw [hg3]; exact hnhLe,
      by rw [hg4]; exact hnsLe, fun k hk => by rw [hg7]; exact htcV' k hk,
      fun s hs => by
        rw [hg2] at hs; by_cases hlt : s < spK
        · rw [hgOth (64 + s) (by omega), hgOth (128 + s) (by omega), hgOth (192 + s) (by omega)]
          have := hstkWf s (by omega); exact ⟨by omega, this.2⟩
        · have hse : s = spK := by omega
          subst hse; rw [hgB, hgL, hgI]; exact ⟨hbnd', hid01⟩,
      fun h hh => by
        rw [hg3] at hh; rw [hgOth (256 + h) (by omega), hgOth (512 + h) (by omega)]
        have := hhypWf h hh; omega,
      fun t ht => by
        rw [hg4] at ht; rw [hgOth (768 + t) (by omega), hgOth (1280 + t) (by omega)]
        have := hstepWf t ht; omega⟩
  have hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool :=
    ⟨hmLe, htLe, by rw [hg7]; exact Nat.le_refl _, hpPref, htmPref, htcPref, rfl, hg3,
      by rw [hg4]; exact Nat.le_refl _,
      fun h _ => ⟨hgOth (256 + h) (by omega), hgOth (512 + h) (by omega)⟩,
      fun t _ => ⟨hgOth (768 + t) (by omega), hgOth (1280 + t) (by omega)⟩⟩
  refine ⟨hwf', fun {α} _ ctx hhyps => ?_, hext, hg4, fun {α} _ ctx => ?_⟩
  · have hh0 : ∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0 :=
      fun h hh => by
        rw [← intExtends_hypDen hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL hext hwf' hh ctx]
        exact hhyps h (by rw [hg3]; exact hh)
    have hb := hideal ctx hh0
    refine ⟨fun s hs hid => ?_, fun t ht => by
      rw [hg4] at ht
      rw [intExtends_stepDen hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL hext hwf' ht ctx]
      exact hb.2 t ht⟩
    rw [hg2] at hs; by_cases hlt : s < spK
    · rw [hgOth (192 + s) (by omega)] at hid
      rw [intExtends_stkDen hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL hext hwf' (by omega)
        (hgOth (64 + s) (by omega)) (hgOth (128 + s) (by omega)) ctx]
      exact hb.1 s (by omega) hid
    · have hse : s = spK := by omega
      subst hse; rw [hgI] at hid; unfold intStkDen; rw [hgB, hgL]
      exact hidSound ctx hh0 hid
  · rw [hg2]; simp only [intStkList]; congr 1
    · unfold intStkDen; rw [hgB, hgL]
    · exact intStkList_ext hwf hpL hpL' htmL htmL' htcL htcL' hbpL hbpL hext hwf' ctx spK hspK
        (fun s hs => ⟨hgOth (64 + s) (by omega), hgOth (128 + s) (by omega)⟩)

public theorem int_eval_push_post {unit : Nat}
    {hdr pool tmon tcoef bnPool pool' tmon' tcoef' hdr' : List (BitVec 64)}
    {mtop' ttop' base' len' id' : BitVec 64} (hhL : hdr.length = 2048)
    (hpL : pool.length = 3 * unit) (hpL' : pool'.length = 3 * unit)
    (htmL : tmon.length = unit) (htmL' : tmon'.length = unit)
    (htcL : tcoef.length = unit) (htcL' : tcoef'.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool) (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ mtop'.toNat) (hmU : mtop'.toNat ≤ 3 * unit)
    (hpPref : pool'.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (htLe : (hdr.getD 1 0#64).toNat ≤ ttop'.toNat) (htU : ttop'.toNat ≤ unit)
    (htmPref : tmon'.take (hdr.getD 1 0#64).toNat = tmon.take (hdr.getD 1 0#64).toNat)
    (htcPref : tcoef'.take (hdr.getD 1 0#64).toNat = tcoef.take (hdr.getD 1 0#64).toNat)
    (htcV' : ∀ k < ttop'.toNat, MonValid pool' mtop'.toNat (tmon'.getD k 0#64).toNat ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat (tcoef'.getD k 0#64))
    (hbnd' : base'.toNat + len'.toNat ≤ ttop'.toNat) (hid01 : id' = 0#64 ∨ id' = 1#64)
    (hidSound : ∀ {α : Type} [CommRing α] (ctx : Context α),
      (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
      id' = 1#64 → polyDenB ctx pool' bnPool (polySlice tmon' tcoef' base'.toNat len'.toNat) = 0)
    (hhdr' : hdr' = (((((hdr.set 0 mtop').set 1 ttop').set (64 + (hdr.getD 2 0#64).toNat) base').set
      (128 + (hdr.getD 2 0#64).toNat) len').set (192 + (hdr.getD 2 0#64).toNat) id').set
      2 (hdr.getD 2 0#64 + 1#64)) :
    IntStateWf unit hdr' pool' tmon' tcoef' bnPool ∧
    IntIdealSound hdr' pool' tmon' tcoef' bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (hdr'.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat + 1 ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkList ctx hdr' pool' tmon' tcoef' bnPool (hdr'.getD 2 0#64).toNat =
        polyDenB ctx pool' bnPool (polySlice tmon' tcoef' base'.toNat len'.toNat) ::
          intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat) := by
  let sp := (hdr.getD 2 0#64).toNat
  have hg : ∀ u, hdr'.getD u 0#64 = if u = 2 then hdr.getD 2 0#64 + 1#64
      else if u = 192 + sp then id' else if u = 128 + sp then len' else if u = 64 + sp then base'
      else if u = 1 then ttop' else if u = 0 then mtop' else hdr.getD u 0#64 := fun u => by
    rw [hhdr']; repeat rw [int_getD_set_ite _ _ _ _ (by simp only [List.length_set, hhL]; omega)]
  have hg0 : hdr'.getD 0 0#64 = mtop' := by
    rw [hg]; simp [show (0 : Nat) ≠ 64 + sp by omega, show (0 : Nat) ≠ 128 + sp by omega,
      show (0 : Nat) ≠ 192 + sp by omega]
  have hg1 : hdr'.getD 1 0#64 = ttop' := by
    rw [hg]; simp [show (1 : Nat) ≠ 64 + sp by omega, show (1 : Nat) ≠ 128 + sp by omega,
      show (1 : Nat) ≠ 192 + sp by omega]
  have hg2 : (hdr'.getD 2 0#64).toNat = sp + 1 := by
    rw [hg]; simp only [↓reduceIte]; exact bv64_add1_toNat _ (by omega)
  have hres := int_stk_top_update (spK := sp) (base' := base') (len' := len') (id' := id')
    hpL hpL' htmL htmL' htcL htcL' hbpL hwf hideal (Nat.le_refl _) hspLt
    (by rw [hg0]; exact hmLe) (by rw [hg0]; exact hmU) hpPref (by rw [hg1]; exact htLe)
    (by rw [hg1]; exact htU) htmPref htcPref hg2
    (by rw [hg]; simp [show 64 + sp ≠ 2 by omega])
    (by rw [hg]; simp [show 128 + sp ≠ 2 by omega])
    (by rw [hg]; simp [show 192 + sp ≠ 2 by omega])
    (fun u h => by
      rw [hg]; simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
      ↓reduceIte])
    (fun k hk => by rw [hg0]; rw [hg1] at hk; exact htcV' k hk) (by rw [hg1]; exact hbnd')
    hid01 hidSound
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hg2, hres.2.2.2.2⟩

public theorem int_eval_op5_post {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1 hdr' : List (BitVec 64)}
    {aid bid : BitVec 64} (hh1L : hdr1.length = 2048) (hpL : pool.length = 3 * unit)
    (hp1L : pool1.length = 3 * unit) (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hbp1L : bnPool1.length = 4 * unit) (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool)
    (hwf1 : IntStateWf unit hdr1 pool1 tm1 tc1 bnPool1)
    (hideal1 : IntIdealSound hdr1 pool1 tm1 tc1 bnPool1)
    (hext1 : IntExtends hdr pool tmon tcoef bnPool hdr1 pool1 tm1 tc1 bnPool1)
    (hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat) (hspEq1 : hdr1.getD 2 0#64 = hdr.getD 2 0#64)
    (hnsEq1 : hdr1.getD 4 0#64 = hdr.getD 4 0#64)
    (hstk1 : ∀ s < (hdr.getD 2 0#64).toNat,
      hdr1.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr1.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr1.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64)
    (h56 : (hdr1.getD 5 0#64).toNat + (hdr1.getD 6 0#64).toNat ≤ (hdr1.getD 1 0#64).toNat)
    (haid : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (hbid : bid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (hden : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool1 bnPool1 (polySlice tm1 tc1 (hdr1.getD 5 0#64).toNat
        (hdr1.getD 6 0#64).toNat) =
        intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 2) *
          intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1))
    (hhdr' : hdr' = (((hdr1.set 2 (hdr.getD 2 0#64 - 1#64)).set
      (64 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 5 0#64)).set
      (128 + ((hdr.getD 2 0#64).toNat - 2)) (hdr1.getD 6 0#64)).set
      (192 + ((hdr.getD 2 0#64).toNat - 2)) (aid ||| bid)) :
    IntStateWf unit hdr' pool1 tm1 tc1 bnPool1 ∧ IntIdealSound hdr' pool1 tm1 tc1 bnPool1 ∧
    IntExtends hdr pool tmon tcoef bnPool hdr' pool1 tm1 tc1 bnPool1 ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkList ctx hdr' pool1 tm1 tc1 bnPool1 (hdr'.getD 2 0#64).toNat =
        (intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 2) *
          intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)) ::
          intStkList ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 2)) := by
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.2.2.1
  let sp2 := (hdr.getD 2 0#64).toNat - 2
  have hg : ∀ u, hdr'.getD u 0#64 = if u = 192 + sp2 then aid ||| bid
      else if u = 128 + sp2 then hdr1.getD 6 0#64 else if u = 64 + sp2 then hdr1.getD 5 0#64
      else if u = 2 then hdr.getD 2 0#64 - 1#64 else hdr1.getD u 0#64 := fun u => by
    rw [hhdr']; repeat rw [int_getD_set_ite _ _ _ _ (by simp only [List.length_set, hh1L]; omega)]
  have hg0 : hdr'.getD 0 0#64 = hdr1.getD 0 0#64 := by
    rw [hg]; simp [show (0 : Nat) ≠ 64 + sp2 by omega, show (0 : Nat) ≠ 128 + sp2 by omega,
      show (0 : Nat) ≠ 192 + sp2 by omega]
  have hg1 : hdr'.getD 1 0#64 = hdr1.getD 1 0#64 := by
    rw [hg]; simp [show (1 : Nat) ≠ 64 + sp2 by omega, show (1 : Nat) ≠ 128 + sp2 by omega,
      show (1 : Nat) ≠ 192 + sp2 by omega]
  have hg2 : (hdr'.getD 2 0#64).toNat = sp2 + 1 := by
    rw [hg]; simp only [show (2 : Nat) ≠ 64 + sp2 by omega, show (2 : Nat) ≠ 128 + sp2 by omega,
      show (2 : Nat) ≠ 192 + sp2 by omega, ↓reduceIte]
    rw [int_sub1_toNat _ (by omega)]; omega
  have ha01 : aid = 0#64 ∨ aid = 1#64 := by
    rw [haid]; exact (hwf.2.2.2.2.2.2.2.2.2.2.1 sp2 (by omega)).2
  have hb01 : bid = 0#64 ∨ bid = 1#64 := by
    rw [hbid]; exact (hwf.2.2.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) (by omega)).2
  have hres := int_stk_top_update (spK := sp2) (base' := hdr1.getD 5 0#64)
    (len' := hdr1.getD 6 0#64) (id' := aid ||| bid) hp1L hp1L htm1L htm1L htc1L htc1L hbp1L
    hwf1 hideal1 (by rw [hspEq1]; omega) (by omega) (by rw [hg0]; exact Nat.le_refl _)
    (by rw [hg0]; exact hwf1.2.1) rfl (by rw [hg1]; exact Nat.le_refl _)
    (by rw [hg1]; exact hwf1.2.2.2.2.2.1) rfl rfl hg2 (by rw [hg]; simp) (by rw [hg]; simp)
    (by rw [hg]; simp)
    (fun u h => by rw [hg]; simp only [h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, ↓reduceIte])
    (fun k hk => by rw [hg0]; rw [hg1] at hk; exact hwf1.2.2.2.2.2.2.2.2.2.1 k hk)
    (by rw [hg1]; exact h56) (by rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> simp)
    (fun ctx hh1 hid => by
      rw [hden ctx]
      have hb0s := (hideal ctx fun h hh => by
        rw [← intExtends_hypDen hwf hpL hp1L htmL htm1L htcL htc1L hbpL hbp1L hext1 hwf1 hh ctx]
        exact hh1 h (by rw [hext1.2.2.2.2.2.2.2.1]; exact hh)).1
      rcases ha01 with rfl | rfl
      · rcases hb01 with rfl | rfl
        · exact absurd hid (by decide)
        · rw [hb0s ((hdr.getD 2 0#64).toNat - 1) (by omega) (by rw [← hbid]), Semiring.mul_zero]
      · rw [hb0s sp2 (by omega) (by rw [← haid]), Semiring.zero_mul])
  refine ⟨hres.1, hres.2.1, intExtends_trans hext1 hres.2.2.1, hres.2.2.2.1.trans hnsEq1,
    fun {α} _ ctx => ?_⟩
  rw [hres.2.2.2.2 ctx, hden ctx, intStkList_ext hwf hpL hp1L htmL htm1L htcL htc1L hbpL hbp1L
    hext1 hwf1 ctx sp2 (by omega) fun s hs => ⟨(hstk1 s (by omega)).1, (hstk1 s (by omega)).2.1⟩]

public theorem int_eval_op9_post {unit : Nat} {hdr pool tmon tcoef bnPool hdr' : List (BitVec 64)}
    (hhL : hdr.length = 2048) (hpL : pool.length = 3 * unit) (htmL : tmon.length = unit)
    (htcL : tcoef.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool) (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat)
    (hnsLt : (hdr.getD 4 0#64).toNat < 512)
    (hid1 : hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 = 1#64)
    (hhdr' : hdr' = (((hdr.set (768 + (hdr.getD 4 0#64).toNat)
      (hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
      (1280 + (hdr.getD 4 0#64).toNat)
      (hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
      4 (hdr.getD 4 0#64 + 1#64)).set 2 (hdr.getD 2 0#64 - 1#64)) :
    IntStateWf unit hdr' pool tmon tcoef bnPool ∧ IntIdealSound hdr' pool tmon tcoef bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool hdr' pool tmon tcoef bnPool := by
  have ⟨hm1, hmU, hp0, hb1, hbU, htU, hspLe, hnhLe, _, htcV, hstkWf, hhypWf, hstepWf⟩ := hwf
  let sp := (hdr.getD 2 0#64).toNat; let ns := (hdr.getD 4 0#64).toNat
  have hns1 : (hdr.getD 4 0#64 + 1#64).toNat = ns + 1 := bv64_add1_toNat _ (by omega)
  have hspSub := int_sub1_toNat _ hsp1
  have hg : ∀ u, hdr'.getD u 0#64 = if u = 2 then hdr.getD 2 0#64 - 1#64
      else if u = 4 then hdr.getD 4 0#64 + 1#64
      else if u = 1280 + ns then hdr.getD (128 + (sp - 1)) 0#64
      else if u = 768 + ns then hdr.getD (64 + (sp - 1)) 0#64 else hdr.getD u 0#64 := fun u => by
    rw [hhdr']; repeat rw [int_getD_set_ite _ _ _ _ (by simp only [List.length_set, hhL]; omega)]
  have hgOth : ∀ u, u ≠ 2 ∧ u ≠ 4 ∧ u ≠ 768 + ns ∧ u ≠ 1280 + ns →
      hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u h => by
    rw [hg]; simp only [h.1, h.2.1, h.2.2.1, h.2.2.2, ↓reduceIte]
  have hg0 := hgOth 0 (by omega); have hg1 := hgOth 1 (by omega)
  have hg3 := hgOth 3 (by omega); have hg7 := hgOth 7 (by omega)
  have hg2 : hdr'.getD 2 0#64 = hdr.getD 2 0#64 - 1#64 := by rw [hg]; simp
  have hg4 : hdr'.getD 4 0#64 = hdr.getD 4 0#64 + 1#64 := by rw [hg]; simp
  have hgSB : hdr'.getD (768 + ns) 0#64 = hdr.getD (64 + (sp - 1)) 0#64 := by
    rw [hg]; simp [show 768 + ns ≠ 2 by omega, show 768 + ns ≠ 4 by omega]
  have hgSL : hdr'.getD (1280 + ns) 0#64 = hdr.getD (128 + (sp - 1)) 0#64 := by
    rw [hg]; simp [show 1280 + ns ≠ 2 by omega, show 1280 + ns ≠ 4 by omega]
  have hwf' : IntStateWf unit hdr' pool tmon tcoef bnPool :=
    ⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmU, hp0, by rw [hg7]; exact hb1,
      by rw [hg7]; exact hbU, by rw [hg1]; exact htU, by rw [hg2, hspSub]; omega,
      by rw [hg3]; exact hnhLe, by rw [hg4, hns1]; omega,
      fun k hk => by rw [hg0, hg7]; rw [hg1] at hk; exact htcV k hk,
      fun s hs => by
        rw [hg2, hspSub] at hs
        rw [hgOth (64 + s) (by omega), hgOth (128 + s) (by omega), hgOth (192 + s) (by omega), hg1]
        exact hstkWf s (by omega),
      fun h hh => by
        rw [hg3] at hh; rw [hgOth (256 + h) (by omega), hgOth (512 + h) (by omega), hg1]
        exact hhypWf h hh,
      fun t ht => by
        rw [hg4, hns1] at ht; rw [hg1]; by_cases hlt : t < ns
        · rw [hgOth (768 + t) (by omega), hgOth (1280 + t) (by omega)]; exact hstepWf t hlt
        · have hte : t = ns := by omega
          subst hte; rw [hgSB, hgSL]; exact (hstkWf (sp - 1) (by omega)).1⟩
  have hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool tmon tcoef bnPool :=
    ⟨by rw [hg0]; exact Nat.le_refl _, by rw [hg1]; exact Nat.le_refl _,
      by rw [hg7]; exact Nat.le_refl _, rfl, rfl, rfl, rfl, hg3, by rw [hg4, hns1]; omega,
      fun h _ => ⟨hgOth (256 + h) (by omega), hgOth (512 + h) (by omega)⟩,
      fun t _ => ⟨hgOth (768 + t) (by omega), hgOth (1280 + t) (by omega)⟩⟩
  refine ⟨hwf', fun {α} _ ctx hhyps => ?_, hext⟩
  have hb := hideal ctx fun h hh => by
    rw [← intExtends_hypDen hwf hpL hpL htmL htmL htcL htcL hbpL hbpL hext hwf' hh ctx]
    exact hhyps h (by rw [hg3]; exact hh)
  refine ⟨fun s hs hid => by
    rw [hg2, hspSub] at hs; rw [hgOth (192 + s) (by omega)] at hid
    rw [intExtends_stkDen hwf hpL hpL htmL htmL htcL htcL hbpL hbpL hext hwf' (by omega)
      (hgOth (64 + s) (by omega)) (hgOth (128 + s) (by omega)) ctx]
    exact hb.1 s (by omega) hid,
    fun t ht => by
      rw [hg4, hns1] at ht; by_cases hlt : t < ns
      · rw [intExtends_stepDen hwf hpL hpL htmL htmL htcL htcL hbpL hbpL hext hwf' hlt ctx]
        exact hb.2 t hlt
      · have hte : t = ns := by omega
        subst hte; unfold intStepDen; rw [hgSB, hgSL]
        exact hb.1 (sp - 1) (by omega) hid1⟩

public theorem int_eval_op0_finish {unit : Nat}
    {hdr pool tmon tcoef bnPool pkP2 pkM pkC pkH6 : List (BitVec 64)} {mtop ttop w : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 3 * unit) (htmL : tmon.length = unit)
    (htcL : tcoef.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool) (_hu58 : 2048 + 16 * unit < 2 ^ 58)
    (hop0 : (w &&& 255#64).toNat = 0) (hargLt : (w >>> 8#64).toNat < 2 ^ 32)
    (hspLt : (hdr.getD 2 0#64).toNat < 64) (hmtopFit : (hdr.getD 0 0#64).toNat + 2 ≤ 3 * unit)
    (httLt : (hdr.getD 1 0#64).toNat < unit) (hmEq : mtop = hdr.getD 0 0#64)
    (htEq : ttop = hdr.getD 1 0#64)
    (hpkP2 : pkP2 = (pool.set mtop.toNat 1#64).set (mtop.toNat + 1) (packMonWord (w >>> 8#64) 1#64))
    (hpkM : pkM = tmon.set ttop.toNat mtop) (hpkC : pkC = tcoef.set ttop.toNat 3#64)
    (hpkH6 : pkH6 = (((((hdr.set 0 (mtop + 2#64)).set 1 (ttop + 1#64)).set
      (64 + (hdr.getD 2 0#64).toNat) ttop).set (128 + (hdr.getD 2 0#64).toNat) 1#64).set
      (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64)) :
    IntStateWf unit pkH6 pkP2 pkM pkC bnPool ∧ IntIdealSound pkH6 pkP2 pkM pkC bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool pkH6 pkP2 pkM pkC bnPool ∧
    (pkH6.getD 4 0#64 = hdr.getD 4 0#64 ∧ ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkList ctx pkH6 pkP2 pkM pkC bnPool (pkH6.getD 2 0#64).toNat =
        rpnStepK ctx w.toNat
          (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat)) := by
  have hpkP2L : pkP2.length = 3 * unit := by rw [hpkP2]; simp [hpL]
  have hm2 : (mtop + 2#64).toNat = mtop.toNat + 2 := by
    rw [bv64_add_toNat mtop 2#64
      (by rw [hmEq, show (2#64 : BitVec 64).toNat = 2 from rfl]; omega)]; rfl
  have ht1 : (ttop + 1#64).toNat = ttop.toNat + 1 := bv64_add1_toNat ttop (by rw [htEq]; omega)
  have hpPref : pkP2.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat := by
    rw [hpkP2, ← hmEq, bv64_take_set_ge _ _ _ _ (by omega),
      bv64_take_set_ge _ _ _ _ (Nat.le_refl _)]
  have hpG0 : pkP2.getD mtop.toNat 0#64 = 1#64 := by
    rw [hpkP2, bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by rw [hpL, hmEq]; omega)]
  have htcV' := int_tcV_set_top mtop 3#64 htmL htcL hpkP2L hwf (by rw [hm2, hmEq]; omega)
    (by rw [hm2, hmEq]; omega) hpPref (by rw [htEq]; exact httLt) htEq ht1
    ⟨by rw [hm2]; omega, by rw [hpkP2L, hm2, hmEq]; omega, by rw [hpG0, hm2]; simp⟩
    (Or.inl (by decide))
  have hpost := int_eval_push_post (tmon' := pkM) (tcoef' := pkC) hhL hpL hpkP2L htmL
    (by rw [hpkM]; simp [htmL]) htcL (by rw [hpkC]; simp [htcL]) hbpL hwf hideal hspLt
    (by rw [hm2, hmEq]; omega) (by rw [hm2, hmEq]; omega) hpPref (by rw [ht1, htEq]; omega)
    (by rw [ht1, htEq]; omega)
    (by rw [hpkM, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [hpkC, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [hpkM, hpkC]; exact htcV') (by rw [ht1]; simp) (Or.inl rfl)
    (fun _ _ h => absurd h (by decide)) hpkH6
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, fun {α} _ ctx => ?_⟩
  rw [hpost.2.2.2.2.2 ctx, (rpnStepK_op_ring ctx w _).1 hop0]; congr 1
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hpkM, hpkC,
    int_polySlice_one_set (by rw [htmL, htEq]; omega) (by rw [htcL, htEq]; omega)]
  have hc3 : coefVal bnPool 3#64 = 1 := by unfold coefVal; rfl
  simp only [polyDenB, hc3, AddCommMonoid.add_zero]
  rw [Ring.zsmul_eq_intCast_mul, Ring.intCast_one, Semiring.one_mul]
  exact monWordsDen_single_var ctx pkP2 mtop.toNat (w >>> 8#64).toNat hargLt hpG0
    (by rw [hpkP2L, hmEq]; omega)
    (by
      rw [hpkP2, bv64_getD_set_self _ _ _ (by rw [List.length_set, hpL, hmEq]; omega),
      BitVec.ofNat_toNat]; rfl)

public theorem int_eval_op1z_finish {unit : Nat} {hdr pool tmon tcoef bnPool pkH4 : List
    (BitVec 64)}
    {ttop w : BitVec 64} (hhL : hdr.length = 2048) (hpL : pool.length = 3 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool) (hop1 : (w &&& 255#64).toNat = 1)
    (hcw : w.sshiftRight 8 = 0#64) (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (htEq : ttop = hdr.getD 1 0#64)
    (hpkH4 : pkH4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat) ttop).set
      (128 + (hdr.getD 2 0#64).toNat) 0#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set
      2 (hdr.getD 2 0#64 + 1#64)) :
    IntStateWf unit pkH4 pool tmon tcoef bnPool ∧ IntIdealSound pkH4 pool tmon tcoef bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool pkH4 pool tmon tcoef bnPool ∧
    (pkH4.getD 4 0#64 = hdr.getD 4 0#64 ∧ ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkList ctx pkH4 pool tmon tcoef bnPool (pkH4.getD 2 0#64).toNat =
        rpnStepK ctx w.toNat
          (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat)) := by
  have hpost := int_eval_push_post (mtop' := hdr.getD 0 0#64) (ttop' := hdr.getD 1 0#64)
    (hdr' := pkH4) (base' := ttop) (len' := 0#64) (id' := 0#64) hhL hpL hpL htmL htmL htcL htcL
    hbpL hwf hideal hspLt (Nat.le_refl _) hwf.2.1 rfl (Nat.le_refl _) hwf.2.2.2.2.2.1 rfl rfl
    hwf.2.2.2.2.2.2.2.2.2.1 (by rw [htEq]; simp) (Or.inl rfl) (fun _ _ h => absurd h (by decide))
    (by rw [int_set_self_noop hdr 0 (by omega), int_set_self_noop hdr 1 (by omega), hpkH4])
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, fun {α} _ ctx => ?_⟩
  rw [hpost.2.2.2.2.2 ctx, (rpnStepK_op_ring ctx w _).2.1 hop1, hcw]
  simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, show (0#64 : BitVec 64).toInt = 0 from rfl,
    polySlice_zero, polyDenB, Ring.intCast_zero]

public theorem int_eval_op1nz_finish {unit : Nat}
    {hdr pool tmon tcoef bnPool pkM pkC pkH5 : List (BitVec 64)} {ttop w : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 3 * unit) (htmL : tmon.length = unit)
    (htcL : tcoef.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool) (_hu58 : 2048 + 16 * unit < 2 ^ 58)
    (hop1 : (w &&& 255#64).toNat = 1) (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (httLt : (hdr.getD 1 0#64).toNat < unit) (htEq : ttop = hdr.getD 1 0#64)
    (hpkM : pkM = tmon.set ttop.toNat 0#64)
    (hpkC : pkC = tcoef.set ttop.toNat ((w.sshiftRight 8 <<< 1#64) ||| 1#64))
    (hpkH5 : pkH5 = ((((hdr.set 1 (ttop + 1#64)).set (64 + (hdr.getD 2 0#64).toNat) ttop).set
      (128 + (hdr.getD 2 0#64).toNat) 1#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set
      2 (hdr.getD 2 0#64 + 1#64)) :
    IntStateWf unit pkH5 pool pkM pkC bnPool ∧ IntIdealSound pkH5 pool pkM pkC bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool pkH5 pool pkM pkC bnPool ∧
    (pkH5.getD 4 0#64 = hdr.getD 4 0#64 ∧ ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkList ctx pkH5 pool pkM pkC bnPool (pkH5.getD 2 0#64).toNat =
        rpnStepK ctx w.toNat
          (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat)) := by
  have ht1 : (ttop + 1#64).toNat = ttop.toNat + 1 := bv64_add1_toNat ttop (by rw [htEq]; omega)
  have htag := (int_denoteInt56K_eq w).2.2 bnPool (hdr.getD 7 0#64).toNat
  have hm1 := hwf.1; have hp0' : (pool.getD 0 0#64).toNat = 0 := by rw [hwf.2.2.1]; rfl
  have htcV' := int_tcV_set_top 0#64 ((w.sshiftRight 8 <<< 1#64) ||| 1#64) htmL htcL hpL hwf
    (Nat.le_refl _) hwf.2.1 rfl (by rw [htEq]; exact httLt) htEq ht1
    ⟨by change 0 < _; omega, by rw [hpL]; exact hwf.2.1,
      by change 0 + 1 + (pool.getD 0 0#64).toNat ≤ _; omega⟩ htag.1
  have hpost := int_eval_push_post (tmon' := pkM) (tcoef' := pkC) (mtop' := hdr.getD 0 0#64)
    (ttop' := ttop + 1#64) (hdr' := pkH5) (base' := ttop) (len' := 1#64) (id' := 0#64)
    hhL hpL hpL htmL (by rw [hpkM]; simp [htmL]) htcL (by rw [hpkC]; simp [htcL]) hbpL hwf hideal
    hspLt (Nat.le_refl _) hwf.2.1 rfl (by rw [ht1, htEq]; omega) (by rw [ht1, htEq]; omega)
    (by rw [hpkM, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [hpkC, ← htEq, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
    (by rw [hpkM, hpkC]; exact htcV') (by rw [ht1]; simp) (Or.inl rfl)
    (fun _ _ h => absurd h (by decide)) (by rw [int_set_self_noop hdr 0 (by omega), hpkH5])
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, fun {α} _ ctx => ?_⟩
  rw [hpost.2.2.2.2.2 ctx, (rpnStepK_op_ring ctx w _).2.1 hop1]; congr 1
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hpkM, hpkC,
    int_polySlice_one_set (by rw [htmL, htEq]; omega) (by rw [htcL, htEq]; omega),
    polyDenB_const ctx pool bnPool _ hwf.2.2.1, htag.2]

end LeanQbe.T.Examples.GrindCheckers.CommRing
