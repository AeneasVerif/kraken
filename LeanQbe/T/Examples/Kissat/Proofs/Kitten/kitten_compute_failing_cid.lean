/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_compute_failing_cid
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2FailCid
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2FailCidJ
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Proof of `kitten_compute_failing_cid` (`Proofs.Kitten.kitten_compute_failing_cid`)

Proves `Func.wp Γ kitten_compute_failing_cid_body` against `kittenComputeFailingCidSpec` under
canonical `framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T LeanQbe.T.FC.Ext FC.HeadCore
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Src.Kitten

/-! ## 1. Array-Swap & Soundness Preservation Helpers -/

private theorem kcf_swap_trl_flags
    (A0 A1 A2 TR FL REST : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (TR ⋆ (FL ⋆ REST))))) =
    (TR ⋆ (FL ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ REST))))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem kcf_swap_rsn (A0 A1 RS REST : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (RS ⋆ REST))) = (RS ⋆ (A0 ⋆ (A1 ⋆ REST))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem kcf_swap_flags_ana_kl (A0 A1 A2 A3 FL AN KL REST : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (FL ⋆ (AN ⋆ (KL ⋆ REST))))))) =
    (FL ⋆ (AN ⋆ (KL ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ REST))))))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem kcf_pull1 {A0 A1 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ R)) = (A1 ⋆ (A0 ⋆ R)) := by
  rw [← sep_assoc, sep_comm A0 A1, sep_assoc]

private theorem kcf_pull2 {A0 A1 A2 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ R))) = (A2 ⋆ (A0 ⋆ (A1 ⋆ R))) := by
  rw [kcf_pull1 (A0 := A1), kcf_pull1]

private theorem kcf_rev3 {A0 A1 A2 R : Mem 64 → Prop} :
    (A2 ⋆ (A1 ⋆ (A0 ⋆ R))) = (A0 ⋆ (A1 ⋆ (A2 ⋆ R))) := by
  rw [kcf_pull1 (A0 := A1), ← kcf_pull2]

private theorem kcf_wp_load_i32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 32)} {i : Nat} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Val i32 → Expr Val Cont rs}
    (haddr : a.val = base + BitVec.ofNat 64 (4 * i)) (hi : i < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k xs[i]) m) :
    wp Γ Q X (Expr.load i32 a k) m :=
  ⟨xs[i], haddr ▸ loadVal_array (t := i32) (by decide) hi hm, hk⟩

private theorem kcf_wp_store_i32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 32)} {i : Nat} {v : Arg Val i32} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (haddr : a.val = base + BitVec.ofNat 64 (4 * i)) (hi : i < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) v a k) m := by
  obtain ⟨h1, h2⟩ := store_array (t := i32) v.val (by decide) hi hm
  change storeOk m i32 (base + BitVec.ofNat 64 (4 * i)) at h1
  change (array (t := i32) base (xs.set i v.val) ⋆ R)
    (storeMem m i32 (base + BitVec.ofNat 64 (4 * i)) v.val) at h2
  rw [← haddr] at h1 h2
  exact ⟨h1, hk _ h2⟩

private theorem kcf_addr_i32 (base : BitVec 64) (idx : BitVec 32) :
    base + BitVec.setWidth 64 idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have := idx.isLt; simp [BitVec.toNat_mul, BitVec.toNat_setWidth]; omega

private theorem kcf_evalLitVal_xor1 (β : Nat → Bool) (l : Nat) :
    evalLitVal β (l ^^^ 1) = !evalLitVal β l := by
  unfold evalLitVal litVar litSign
  rcases k1_nat_xor1_cases l with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hd : (l + 1) / 2 = l / 2 := by omega
    have hm : (l + 1) % 2 = 1 := by omega
    rw [h2, hd, hm, h1]; simp
  · have hd : (l - 1) / 2 = l / 2 := by omega
    have hm : (l - 1) % 2 = 0 := by omega
    rw [h2, hd, hm, h1]; simp

private theorem kcf_sound_init {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {fls0 kl0 : List (BitVec 32)} {failed : BitVec 32} {j_fv : Nat}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hf_lt : failed.toNat < 2 * ks.nv.toNat)
    (hj_lt : j_fv < ks.trl_end.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (hkl0_len : kl0.length = E.effV) (hkl0 : kl0[0]? = some (failed ^^^ 1#32))
    (hfl0_fv : (fls0[failed.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32) :
    KcfSoundInv P ks ks.trl_end fls0 kl0 1#32 := by
  have hev := kittenSub_effV_bounds hE
  have _hcl := kittenInv_clauses_at hE hinv hmv
  intro β _ hfal
  have hf1_eq : (failed ^^^ 1#32).toNat = failed.toNat ^^^ 1 := (k1_bv32_xor1_lt hf_lt).1
  have hmem : (failed.toNat ^^^ 1) ∈ (kl0.take (1#32 : BitVec 32).toNat).map BitVec.toNat := by
    rw [List.mem_map]
    refine ⟨failed ^^^ 1#32, List.mem_iff_getElem.mpr ⟨0, ?_, ?_⟩, hf1_eq⟩
    · simp [List.length_take, hkl0_len]; omega
    · simp only [List.getElem_take]
      have h0 : 0 < kl0.length := by rw [hkl0_len]; omega
      rw [← Option.some_inj, ← List.getElem?_eq_getElem h0]; exact hkl0
  have hev0 := hfal _ hmem
  refine ⟨j_fv, hj_lt, ?_, by rw [hj_eq]; exact hev0⟩
  simp only [KcfMarked, hj_eq, k1a_xor1_div2, decide_eq_true_eq]
  exact hfl0_fv

private theorem kcf_sound_resolve {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {fls0 fls' kl0 kl' : List (BitVec 32)} {tidx' r nkl0 nkl' : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (htidx'_lt : tidx'.toNat < ks.trl_end.toNat)
    (hr_eq : ks.rsn[(ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = r)
    (hr_lt : r.toNat < ks.nc.toNat)
    (hnk_le0 : nkl0.toNat ≤ E.effV) (hnk_le' : nkl'.toNat ≤ E.effV)
    (hkl0_len : kl0.length = E.effV) (hkl'_len : kl'.length = E.effV)
    (hkl_mono_n : nkl0.toNat ≤ nkl'.toNat) (hkl_mono : ∀ i < nkl0.toNat, kl'[i]? = kl0[i]?)
    (hfl_mono : ∀ w < ks.nv.toNat, (fls0[w]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hr_mk : ∀ k < kittenClauseSize ks r.toNat,
      (fls'[(ks.arena[kittenClauseOff ks r.toNat + k]?.getD 0#32).toNat / 2]?.getD 0#32 &&&
        2#32) ≠ 0#32)
    (hsnd : KcfSoundInv P ks (tidx' + 1#32) fls0 kl0 nkl0) :
    KcfSoundInv P ks tidx' fls' kl' nkl' := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have ht1 : (tidx' + 1#32).toNat = tidx'.toNat + 1 := by
    have := hinv.assign.trl_end_le; have := hcl.nv_le
    have : tidx'.toNat < 8192 := by omega
    bv_omega
  intro β hP hfal'
  have hfal0 : ∀ l ∈ (kl0.take nkl0.toNat).map BitVec.toNat, evalLitVal β l = false := by
    intro l hl
    apply hfal'
    rw [List.mem_map] at hl ⊢
    obtain ⟨x, hx, rfl⟩ := hl
    rw [List.mem_take_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi0 : i < nkl0.toNat := by omega
    have heq := hkl_mono i hi0
    have hi_k0 : i < kl0.length := by rw [hkl0_len]; omega
    have hi_k' : i < kl'.length := by rw [hkl'_len]; omega
    rw [List.getElem?_eq_getElem hi_k', List.getElem?_eq_getElem hi_k0, Option.some.injEq] at heq
    refine ⟨kl'[i]'hi_k', List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩, by rw [heq]⟩
  obtain ⟨j, hj_lt, hmk0, heval_j⟩ := hsnd β hP hfal0
  rw [ht1] at hj_lt
  by_cases hjeq : j = tidx'.toNat
  · subst hjeq
    have hsound_r := (hcl.cl_wf r.toNat hr_lt).2.2.1 β hP
    rw [← clauseEvalVal_iff, clauseEvalVal, List.any_eq_true] at hsound_r
    obtain ⟨x, hx_mem, hx_true⟩ := hsound_r
    have hx_ne : x ≠ (ks.trl[tidx'.toNat]?.getD 0#32).toNat := by
      intro heq; rw [heq, heval_j] at hx_true; cases hx_true
    have hhr := hinv.reasons tidx'.toNat htidx'_lt
    dsimp only at hhr; rw [hr_eq] at hhr
    rcases hhr with hff | ⟨_, _, hres⟩
    · exfalso; rw [hff] at hr_lt
      have hmc := kittenSub_maxCl_bounds hE; have := hcl.nc_le
      have : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
      omega
    · obtain ⟨k, hk_lt, hk_eq⟩ := hres x hx_mem hx_ne
      refine ⟨k, hk_lt, ?_, ?_⟩
      · unfold kittenClauseLits at hx_mem
        rw [List.mem_map] at hx_mem
        obtain ⟨bv, hbv_mem, rfl⟩ := hx_mem
        rw [List.mem_take_iff_getElem] at hbv_mem
        obtain ⟨idx, hidx_lt, rfl⟩ := hbv_mem
        have hcwf := hcl.cl_wf r.toNat hr_lt
        have hal_le := hcl.alen_le
        have hidx_sz : idx < kittenClauseSize ks r.toNat := by omega
        have har_lt : kittenClauseOff ks r.toNat + idx < ks.arena.length := by
          rw [hsh.arena_len]; omega
        have hmk_idx := hr_mk idx hidx_sz
        simp only [KcfMarked, hk_eq, k1a_xor1_div2, decide_eq_true_eq]
        rw [List.getElem?_eq_getElem har_lt, Option.getD_some] at hmk_idx
        simpa [List.getElem_drop] using hmk_idx
      · rw [hk_eq, kcf_evalLitVal_xor1, hx_true]; rfl
  · have hj_lt' : j < tidx'.toNat := by omega
    have hj_trl : (ks.trl[j]?.getD 0#32).toNat < 2 * ks.nv.toNat :=
      hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt (by omega)
        (by rw [hsh.trl_len]; have := hinv.assign.trl_end_le; have := hcl.nv_le; omega))
    refine ⟨j, hj_lt', ?_, heval_j⟩
    simp only [KcfMarked, decide_eq_true_eq] at hmk0 ⊢
    exact hfl_mono _ (by omega) hmk0

private theorem kcf_sound_decision {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {fls kl kl' : List (BitVec 32)} {tidx' nkl nkl' : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (htidx'_lt : tidx'.toNat < ks.trl_end.toNat)
    (hnkl1' : nkl'.toNat = nkl.toNat + 1) (hnk_le' : nkl'.toNat ≤ E.effV)
    (hkl_len : kl.length = E.effV) (hkl'_len : kl'.length = E.effV)
    (hkl_old : ∀ i < nkl.toNat, kl'[i]? = kl[i]?)
    (hdiv : (kl'[nkl.toNat]?.getD 0#32).toNat / 2 = (ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2)
    (hval2 : ks.vals[(kl'[nkl.toNat]?.getD 0#32).toNat]? = some 2#8)
    (hsnd : KcfSoundInv P ks (tidx' + 1#32) fls kl nkl) :
    KcfSoundInv P ks tidx' fls kl' nkl' := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have ht1 : (tidx' + 1#32).toNat = tidx'.toNat + 1 := by
    have := hinv.assign.trl_end_le; have := hcl.nv_le
    have : tidx'.toNat < 8192 := by omega
    bv_omega
  intro β hP hfal'
  have hfal0 : ∀ l ∈ (kl.take nkl.toNat).map BitVec.toNat, evalLitVal β l = false := by
    intro l hl
    apply hfal'
    rw [List.mem_map] at hl ⊢
    obtain ⟨x, hx, rfl⟩ := hl
    rw [List.mem_take_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi0 : i < nkl.toNat := by omega
    have heq := hkl_old i hi0
    have hi_k0 : i < kl.length := by rw [hkl_len]; omega
    have hi_k' : i < kl'.length := by rw [hkl'_len]; omega
    rw [List.getElem?_eq_getElem hi_k', List.getElem?_eq_getElem hi_k0, Option.some.injEq] at heq
    refine ⟨kl'[i]'hi_k', List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩, by rw [heq]⟩
  obtain ⟨j, hj_lt, hmk, heval_j⟩ := hsnd β hP hfal0
  rw [ht1] at hj_lt
  by_cases hjeq : j = tidx'.toNat
  · subst hjeq
    exfalso
    have htl_val1 : ks.vals[(ks.trl[tidx'.toNat]?.getD 0#32).toNat]? = some 1#8 :=
      (hsync tidx'.toNat htidx'_lt).1
    have hne : (kl'[nkl.toNat]?.getD 0#32).toNat ≠ (ks.trl[tidx'.toNat]?.getD 0#32).toNat := by
      intro heq; rw [heq, htl_val1] at hval2
      exact absurd (Option.some.inj hval2) (by decide)
    have hxor : (kl'[nkl.toNat]?.getD 0#32).toNat =
        (ks.trl[tidx'.toNat]?.getD 0#32).toNat ^^^ 1 := by
      rcases k1_nat_xor1_cases (ks.trl[tidx'.toNat]?.getD 0#32).toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hmem_new : (kl'[nkl.toNat]?.getD 0#32).toNat ∈
        (kl'.take nkl'.toNat).map BitVec.toNat := by
      rw [List.mem_map]
      have hn_lt : nkl.toNat < kl'.length := by rw [hkl'_len]; omega
      refine ⟨kl'[nkl.toNat]'hn_lt, List.mem_take_iff_getElem.mpr ⟨nkl.toNat, by omega, rfl⟩, ?_⟩
      rw [List.getElem?_eq_getElem hn_lt, Option.getD_some]
    have hfal_new := hfal' _ hmem_new
    rw [hxor, kcf_evalLitVal_xor1, heval_j] at hfal_new
    cases hfal_new
  · exact ⟨j, by omega, hmk, heval_j⟩

/-! ## 2. Open-Variable Resolution Invariant & Step Helpers -/

private structure KcfOpnInv (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState)
    (failed : BitVec 32) (j_fv : Nat)
    (na opn nkl nant tidx : BitVec 32) (fls ana kl ar : List (BitVec 32)) : Prop where
  htidx_le : tidx.toNat ≤ ks.trl_end.toNat
  hna_le : na.toNat ≤ E.effV
  hnk_le : nkl.toNat ≤ E.effV
  hnk_pos : 1 ≤ nkl.toNat
  hfl_len : fls.length = E.effV
  hana_len : ana.length = E.effV
  hkl_len : kl.length = E.effV
  har_len : ar.length = E.acap
  har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?
  hnant_le : ks.alen.toNat + nant.toNat ≤ E.acap
  hant_ok : ∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat
  hfl_tail : ∀ w, ks.nv.toNat ≤ w → w < E.effV → fls[w]? = ks.flags[w]?
  hana_lt : ∀ i < na.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat
  hana_mk : ∀ i < na.toNat, (fls[(ana[i]?.getD 0#32).toNat]?.getD 0#32 &&& 2#32) ≠ 0#32
  hana_nd : ((ana.take na.toNat).map BitVec.toNat).Nodup
  hseen : ∀ w < ks.nv.toNat, (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32 →
    ∃ i < na.toNat, (ana[i]?.getD 0#32).toNat = w
  hkl0 : kl[0]? = some (failed ^^^ 1#32)
  hkl_lt : ∀ k < nkl.toNat, (kl[k]?.getD 0#32).toNat < 2 * ks.nv.toNat
  hkl_nd : (opn ≠ 0#32 ∨ 0 < nant.toNat) →
    ((kl.take nkl.toNat).map (fun x => x.toNat / 2)).Nodup
  hkl_mk : ∀ i < nkl.toNat, (fls[(kl[i]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32
  hkl_src : ∀ i < nkl.toNat, (kl[i]?.getD 0#32).toNat / 2 = failed.toNat / 2 ∨
    ks.lvlArr[(kl[i]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 ∨
    ∃ p, tidx.toNat ≤ p ∧ p < ks.trl_end.toNat ∧
      (ks.trl[p]?.getD 0#32).toNat / 2 = (kl[i]?.getD 0#32).toNat / 2
  hbefore : j_fv < tidx.toNat →
    (∀ w < ks.nv.toNat, (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32 → w = failed.toNat / 2) ∧
    nkl = 1#32 ∧ nant = 0#32 ∧ opn = 1#32
  hopn_pos : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
    opn.toNat = (List.range tidx.toNat).countP (KcfPos ks fls)
  hopn_zero : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 →
    opn = if j_fv < tidx.toNat then 1#32 else 0#32
  hsnd : KcfSoundInv P ks tidx fls kl nkl

private theorem kcf_opn_v_not_kl {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {failed na opn nkl nant tidx tidx' v : BitVec 32} {j_fv : Nat}
    {fls ana kl ar : List (BitVec 32)}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hj_lt : j_fv < ks.trl_end.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (ht_sub : tidx'.toNat + 1 = tidx.toNat) (ht'_lt : tidx'.toNat < ks.trl_end.toNat)
    (ht'_lt_jf : tidx'.toNat < j_fv) (hopn_pos : 0 < opn.toNat)
    (hv_eq : v.toNat = (ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar) :
    v.toNat ∉ (kl.take nkl.toNat).map (fun x => x.toNat / 2) := by
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hopn_ne0 : opn ≠ 0#32 := fun hz => by rw [hz, BitVec.toNat_zero] at hopn_pos; omega
  have hfv_pos : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat := by
    by_cases hf0 : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32
    · exfalso; have h0 := hoi.hopn_zero hf0
      simp only [show ¬ j_fv < tidx.toNat by omega, ↓reduceIte] at h0
      exact hopn_ne0 h0
    · have : (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat ≠ 0 :=
        fun hz => hf0 (BitVec.eq_of_toNat_eq hz)
      omega
  have hcnt_pos : 0 < (List.range tidx.toNat).countP (KcfPos ks fls) := by
    rw [← hoi.hopn_pos hfv_pos]; exact hopn_pos
  have hex_pos : ∃ k < tidx.toNat, KcfPos ks fls k = true := by
    by_cases hex : ∃ k < tidx.toNat, KcfPos ks fls k = true
    · exact hex
    · exfalso
      have hcz : (List.range tidx.toNat).countP (KcfPos ks fls) = 0 := by
        rw [List.countP_eq_zero]
        intro k hk ht; rw [List.mem_range] at hk; exact hex ⟨k, hk, ht⟩
      omega
  obtain ⟨k, hk_lt, hk_pos⟩ := hex_pos
  simp only [KcfPos, Bool.and_eq_true, decide_eq_true_eq] at hk_pos
  have hm_lvl := hinv.assign.trl_lvl_mono k tidx'.toNat (by omega) ht'_lt
  have hv_lvl_pos : 0 < (ks.lvlArr[(ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2]?.getD
      0#32).toNat := by omega
  intro hmem
  rw [List.mem_map] at hmem; obtain ⟨x, hx, hxv⟩ := hmem
  rw [List.mem_take_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
  have hi_k : i < kl.length := by rw [hoi.hkl_len]; have := hoi.hnk_le; omega
  have hsrc := hoi.hkl_src i (by omega)
  rw [List.getElem?_eq_getElem hi_k, Option.getD_some, hxv, hv_eq] at hsrc
  rcases hsrc with h1 | h2 | ⟨p, hp1, hp2, hp3⟩
  · have hneq := kitten_trl_nodup_var_ne hsh hcl.nv_le hinv.assign ht'_lt hj_lt (by omega)
    rw [hj_eq, k1a_xor1_div2] at hneq; exact hneq h1
  · rw [h2, BitVec.toNat_zero] at hv_lvl_pos; omega
  · have hneq := kitten_trl_nodup_var_ne hsh hcl.nv_le hinv.assign ht'_lt hp2 (by omega)
    exact hneq hp3.symm

private theorem kcf_opn_step_dec {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {failed na opn nkl nant tidx tidx' v : BitVec 32} {j_fv : Nat}
    {fls ana kl ar : List (BitVec 32)} {Js_216 : Cont [i32, i32, i32, i32]}
    {R : Mem 64 → Prop} {m_i : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks)
    (hj_lt : j_fv < ks.trl_end.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (ht_sub : tidx'.toNat + 1 = tidx.toNat) (ht'_add : tidx' + 1#32 = tidx)
    (ht'_lt : tidx'.toNat < ks.trl_end.toNat) (ht'_le_jf : tidx'.toNat ≤ j_fv)
    (hopn_pos : 0 < opn.toNat) (hv_lt : v.toNat < ks.nv.toNat)
    (hv_eq : v.toNat = (ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2)
    (hfl_nz : (fls[(ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hopn'_pos : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
      (opn - 1#32).toNat = (List.range tidx'.toNat).countP (KcfPos ks fls))
    (hopn'_zero : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 → opn - 1#32 = 0#32)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar)
    (hm_i : K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl, arena := ar } R m_i)
    (hNext : ∀ nkl' kl' m1,
      KcfOpnInv E P ks failed j_fv na (opn - 1#32) nkl' nant tidx' fls ana kl' ar →
      K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl', arena := ar } R m1 →
      Js_216 (na, opn - 1#32, nkl', nant, ()) m1) :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun _Js_218 =>
          Blocks.cons
            (fun p_219 =>
              Expr.jump Js_216 (Arg.var na, Arg.var (opn - 1#32), Arg.var p_219.fst,
                Arg.var nant, ()))
            Blocks.nil)
        fun Js_220 => kcfAddLitExpr E kPtr v nkl Js_220.fst) m_i := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have hopn_ne0 : opn ≠ 0#32 := fun hz => by rw [hz, BitVec.toNat_zero] at hopn_pos; omega
  have hnkl_lt_eff : nkl.toNat < E.effV := by
    by_cases heq_jf : tidx'.toNat = j_fv
    · have h1 := (hoi.hbefore (by omega)).2.1
      rw [h1]; show (1 : Nat) < E.effV; omega
    · have hv_not := kcf_opn_v_not_kl hE hinv hmv hj_lt hj_eq ht_sub ht'_lt (by omega)
        hopn_pos hv_eq hoi
      have hnd' : (v.toNat :: (kl.take nkl.toNat).map (fun x => x.toNat / 2)).Nodup :=
        List.nodup_cons.mpr ⟨hv_not, hoi.hkl_nd (Or.inl hopn_ne0)⟩
      have hsub : ∀ w ∈ (v.toNat :: (kl.take nkl.toNat).map (fun x => x.toNat / 2)),
          w < ks.nv.toNat := by
        intro w hw; rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hv_lt
        · rw [List.mem_map] at hw; obtain ⟨x, hx, rfl⟩ := hw
          rw [List.mem_take_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
          have hi_k : i < kl.length := by rw [hoi.hkl_len]; have := hoi.hnk_le; omega
          have hlt := hoi.hkl_lt i (by omega)
          rw [List.getElem?_eq_getElem hi_k, Option.getD_some] at hlt; omega
      have hlen := kcf_nodup_subset_length hnd' hsub
      simp only [List.length_cons, List.length_map, List.length_take, hoi.hkl_len] at hlen
      have := hoi.hnk_le; omega
  refine wp_unroll_group fun JsA hJsA => ?_
  refine kcf_j_step_add_lit hE hinv hmv hv_lt hnkl_lt_eff hoi.hnk_pos hoi.hkl_len hm_i
    fun nkl' kl' m1 hnkl1' hnk_le' hnk_pos' hkl'_len hkl'_0 hkl'_old hkl'_self hkl'_div
      hkl'_val2 hm1 => ?_
  refine hJsA (nkl', ()) m1 ?_
  rw [Blocks.get_here]; dsimp only
  have hval_2v_nz : ks.vals[2 * v.toNat]? ≠ some 0#8 := by
    intro hz
    have hs := hsync tidx'.toNat ht'_lt
    by_cases hev_l : (ks.trl[tidx'.toNat]?.getD 0#32).toNat % 2 = 0
    · have heq2 : 2 * v.toNat = (ks.trl[tidx'.toNat]?.getD 0#32).toNat := by omega
      rw [heq2, hs.1] at hz; exact absurd (Option.some.inj hz) (by decide)
    · have heq2 : 2 * v.toNat = (ks.trl[tidx'.toNat]?.getD 0#32).toNat ^^^ 1 := by
        rcases k1_nat_xor1_cases (ks.trl[tidx'.toNat]?.getD 0#32).toNat with ⟨_, _⟩ | ⟨_, _⟩ <;>
          omega
      rw [heq2, hs.2] at hz; exact absurd (Option.some.inj hz) (by decide)
  have hdiv_new : (kl'[nkl.toNat]?.getD 0#32).toNat / 2 =
      (ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2 := by rw [hkl'_div, hv_eq]
  have hsnd' := kcf_sound_decision hE hinv hmv hsync ht'_lt hnkl1' hnk_le' hoi.hkl_len hkl'_len
    hkl'_old hdiv_new (hkl'_val2 hval_2v_nz) (by rw [ht'_add]; exact hoi.hsnd)
  have hkl'_nd : (opn - 1#32 ≠ 0#32 ∨ 0 < nant.toNat) →
      ((kl'.take nkl'.toNat).map (fun x => x.toNat / 2)).Nodup := by
    intro hor
    have hne_jf : tidx'.toNat ≠ j_fv := by
      intro heq; have hb := hoi.hbefore (by omega)
      rcases hor with ho1 | hn1
      · apply ho1; rw [hb.2.2.2]; rfl
      · rw [hb.2.2.1, BitVec.toNat_zero] at hn1; omega
    have hv_not := kcf_opn_v_not_kl hE hinv hmv hj_lt hj_eq ht_sub ht'_lt (by omega)
      hopn_pos hv_eq hoi
    have hkl'_tk : kl'.take nkl'.toNat = kl.take nkl.toNat ++ [kl'[nkl.toNat]?.getD 0#32] := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_append, List.length_singleton, hkl'_len,
          hoi.hkl_len, hnkl1']; omega
      · intro i hi1 _
        simp only [List.length_take, hkl'_len, hnkl1'] at hi1
        by_cases hin : i = nkl.toNat
        · subst hin
          rw [List.getElem_take, List.getElem_append_right
            (by simp [List.length_take, hoi.hkl_len]; omega)]
          have hlen_tk : (kl.take nkl.toNat).length = nkl.toNat := by
            simp [List.length_take, hoi.hkl_len, Nat.min_eq_left hoi.hnk_le]
          simp [hlen_tk,
            List.getElem?_eq_getElem (by rw [hkl'_len]; omega : nkl.toNat < kl'.length)]
        · have heq := hkl'_old i (by omega)
          rw [List.getElem?_eq_getElem (by rw [hkl'_len]; omega),
            List.getElem?_eq_getElem (by rw [hoi.hkl_len]; omega), Option.some.injEq] at heq
          rw [List.getElem_take, heq,
            List.getElem_append_left (by simp [List.length_take, hoi.hkl_len]; omega),
            List.getElem_take]
    rw [hkl'_tk, List.map_append, List.map_singleton, hkl'_div, List.nodup_append]
    refine ⟨hoi.hkl_nd (Or.inl hopn_ne0), List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy; intro hxy; subst hxy; exact hv_not hx
  c0_hstraight
  refine hNext nkl' kl' m1
    ⟨Nat.le_of_lt ht'_lt, hoi.hna_le, hnk_le', hnk_pos', hoi.hfl_len, hoi.hana_len, hkl'_len,
     hoi.har_len, hoi.har_old, hoi.hnant_le, hoi.hant_ok, hoi.hfl_tail, hoi.hana_lt,
     hoi.hana_mk, hoi.hana_nd, hoi.hseen, by rw [hkl'_0, hoi.hkl0],
     fun k hk => by
       rw [hnkl1'] at hk
       by_cases hkn : k = nkl.toNat
       · subst hkn; exact hkl'_self
       · rw [hkl'_old k (by omega)]; exact hoi.hkl_lt k (by omega),
     hkl'_nd,
     fun i hi => by
       rw [hnkl1'] at hi
       by_cases hin : i = nkl.toNat
       · subst hin; rw [hdiv_new]; exact hfl_nz
       · rw [hkl'_old i (by omega)]; exact hoi.hkl_mk i (by omega),
     fun i hi => by
       rw [hnkl1'] at hi
       by_cases hin : i = nkl.toNat
       · subst hin; right; right; exact ⟨tidx'.toNat, Nat.le_refl _, ht'_lt, hdiv_new.symm⟩
       · rw [hkl'_old i (by omega)]
         rcases hoi.hkl_src i (by omega) with h1 | h2 | ⟨p, hp1, hp2, hp3⟩
         · exact Or.inl h1
         · exact Or.inr (Or.inl h2)
         · exact Or.inr (Or.inr ⟨p, by omega, hp2, hp3⟩),
     fun hlt => absurd hlt (by omega), hopn'_pos,
     fun hf0 => by
       rw [hopn'_zero hf0]; simp only [show ¬ j_fv < tidx'.toNat by omega, ↓reduceIte],
     hsnd'⟩ hm1

private theorem kcf_opn_step_res {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {failed na opn nkl nant tidx tidx' r : BitVec 32} {j_fv : Nat}
    {fls ana kl ar : List (BitVec 32)} {Js_216 : Cont [i32, i32, i32, i32]}
    {R : Mem 64 → Prop} {m_i : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (ht_sub : tidx'.toNat + 1 = tidx.toNat) (ht'_add : tidx' + 1#32 = tidx)
    (ht'_lt : tidx'.toNat < ks.trl_end.toNat) (ht'_le_jf : tidx'.toNat ≤ j_fv)
    (hopn_ne0 : opn ≠ 0#32)
    (hr_eq : ks.rsn[(ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = r)
    (hr_lt : r.toNat < ks.nc.toNat)
    (hfl_nz : (fls[(ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hopn'_pos : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
      (opn - 1#32).toNat = (List.range tidx'.toNat).countP (KcfPos ks fls))
    (hopn'_zero : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 → opn - 1#32 = 0#32)
    (hoi : KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar)
    (hm_i : K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl, arena := ar } R m_i)
    (hNext : ∀ na' opn' nkl' nant' fls' ana' kl' ar' m2,
      KcfOpnInv E P ks failed j_fv na' opn' nkl' nant' tidx' fls' ana' kl' ar' →
      K2CfMem E kPtr { ks with flags := fls', ana := ana', kl := kl', arena := ar' } R m2 →
      Js_216 (na', opn', nkl', nant', ()) m2) :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun _Js_240 =>
          Blocks.cons
            (fun p_241 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var r, ()) }
                fun p_242 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_242.fst, Arg.imm 4, ()) } fun p_243 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)),
                    Arg.var p_243.fst, ()) } fun p_244 =>
              Expr.load i32 (Arg.var p_244.fst) fun ld_245 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var r, ()) }
                fun p_246 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_246.fst, Arg.imm 4, ()) } fun p_247 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)),
                    Arg.var p_247.fst, ()) } fun p_248 =>
              Expr.load i32 (Arg.var p_248.fst) fun ld_249 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var ld_249, Arg.imm 16383, ()) } fun p_250 =>
              kcfJLoopExpr E kPtr ks.alen ks.acap ld_245 p_250.fst na (opn - 1#32) nkl
                p_241.fst Js_216)
            Blocks.nil)
        fun Js_336 => kcfPushAntExpr E kPtr ks.alen ks.acap r nant Js_336.fst) m_i := by
  have hac := kittenSub_acap_bounds hE
  have hmc := kittenSub_maxCl_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hca_eq : ks.acap.toNat = E.acap := by
    rw [hcl.acap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold dimacsBound at hac; omega)]
  refine wp_unroll_group fun JsP hJsP => ?_
  dsimp only [K2CfMem] at hm_i
  rw [kcf_swap_arena] at hm_i
  refine kcf_push_ant_wp hac.2 hca_eq hoi.har_len hoi.har_old hoi.hnant_le hoi.hant_ok hr_lt hm_i
    fun nant1 ar1 m1 har1_len har1_old hnant1_le _ _ hant1_ok hm1 => ?_
  rw [← kcf_swap_arena] at hm1
  refine hJsP (nant1, ()) m1 ?_
  rw [Blocks.get_here]; dsimp only
  have hnc_le := hcl.nc_le
  have hr_co : r.toNat < ks.clOff.length := by rw [hsh.clOff_len]; omega
  have hr_cs : r.toNat < ks.clSz.length := by rw [hsh.clSz_len]; omega
  have hm1_co := hm1; rw [kcf_swap_cloff_clsz] at hm1_co
  c0_hstraight
  refine kcf_wp_load_i32 (kcf_addr_i32 _ r) hr_co hm1_co ?_
  have hm1_cs := sep_cast hm1_co (kcf_pull1 (A0 := array (t := i32) _ ks.clOff))
  clear hm1_co
  c0_hstraight
  refine kcf_wp_load_i32 (kcf_addr_i32 _ r) hr_cs hm1_cs ?_
  clear hm1_cs
  c0_hstraight
  have hcoff : (ks.clOff[r.toNat]'hr_co).toNat = kittenClauseOff ks r.toNat := by
    unfold kittenClauseOff; rw [List.getElem?_eq_getElem hr_co, Option.getD_some]
  have hcsz : ((ks.clSz[r.toNat]'hr_cs) &&& 16383#32).toNat = kittenClauseSize ks r.toNat := by
    unfold kittenClauseSize; rw [List.getElem?_eq_getElem hr_cs, Option.getD_some]
  have htidx_lvl0 : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 →
      ks.lvlArr[(ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 := by
    intro hf0
    have ho0 := hoi.hopn_zero hf0
    have hlt_jf : j_fv < tidx.toNat := by
      by_cases h : j_fv < tidx.toNat
      · exact h
      · simp only [h, ↓reduceIte] at ho0; exact absurd ho0 hopn_ne0
    have heq_jf : tidx'.toNat = j_fv := by omega
    rw [heq_jf, hj_eq, k1a_xor1_div2]; exact hf0
  have hji0 : KcfJInv E ks failed tidx' fls kl nkl na (opn - 1#32) nkl nant1 fls ana kl ar1 :=
    ⟨hoi.hna_le, hoi.hnk_le, hoi.hnk_pos, hoi.hfl_len, hoi.hana_len, hoi.hkl_len, har1_len,
     har1_old, hnant1_le, hant1_ok, hoi.hfl_tail, fun _ _ h => h, hoi.hana_lt, hoi.hana_mk,
     hoi.hana_nd, hoi.hseen, hoi.hkl0, hoi.hkl_lt, Nat.le_refl _, fun _ _ => rfl,
     hoi.hkl_nd (Or.inl hopn_ne0), hoi.hkl_mk,
     fun i hi => by
       rcases hoi.hkl_src i hi with h1 | h2 | ⟨p, hp1, hp2, hp3⟩
       · exact Or.inl h1
       · exact Or.inr (Or.inl h2)
       · exact Or.inr (Or.inr ⟨p, by omega, hp2, hp3⟩),
     hopn'_pos, hopn'_zero⟩
  refine kcf_j_loop_wp hE hinv hmv ht'_lt hr_eq hr_lt hcoff hcsz hfl_nz htidx_lvl0 hji0 hm1
    fun na' opn' nkl' nant' fls' ana' kl' ar' m2 hji' hr_mk hm2 => ?_
  have hsnd' := kcf_sound_resolve hE hinv hmv ht'_lt hr_eq hr_lt hoi.hnk_le hji'.hnk_le
    hoi.hkl_len hji'.hkl_len hji'.hkl_mono_n hji'.hkl_mono hji'.hfl_mono hr_mk
    (by rw [ht'_add]; exact hoi.hsnd)
  exact hNext na' opn' nkl' nant' fls' ana' kl' ar' m2
    ⟨Nat.le_of_lt ht'_lt, hji'.hna_le, hji'.hnk_le, hji'.hnk_pos, hji'.hfl_len, hji'.hana_len,
     hji'.hkl_len, hji'.har_len, hji'.har_old, hji'.hnant_le, hji'.hant_ok, hji'.hfl_tail,
     hji'.hana_lt, hji'.hana_mk, hji'.hana_nd, hji'.hseen, hji'.hkl0, hji'.hkl_lt,
     fun _ => hji'.hkl_nd, hji'.hkl_mk, hji'.hkl_src, fun hlt => absurd hlt (by omega),
     hji'.hopn_pos,
     fun hf0 => by
       rw [hji'.hopn_zero hf0]; simp only [show ¬ j_fv < tidx'.toNat by omega, ↓reduceIte],
     hsnd'⟩ hm2

/-! ## 3. Main Open-Variable Resolution Loop (`kcf_opn_loop_wp`) -/

private noncomputable def kcfOpnLoopShellExpr (E : KittenSub) (kPtr : BitVec 64)
    (trl_end : BitVec 32) (Js_exit : Cont [i32, i32, i32, i32, i32])
    (kDec : Cont [i32, i32, i32, i32] → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Expr Val Cont [i32])
    (kRes : Cont [i32, i32, i32, i32] → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32, i32, i32, i32]])
    (fun Js_193 =>
      Blocks.cons
        (fun p_194 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
              args := (Arg.var p_194.snd.fst, Arg.imm 0, ()) } fun p_195 =>
          Expr.jnz (Arg.var p_195.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var p_194.snd.snd.snd.snd.fst, Arg.imm 0, ()) } fun p_196 =>
            Expr.jnz (Arg.var p_196.fst)
              (Expr.jump Js_exit
                (Arg.var p_194.fst, Arg.var p_194.snd.fst, Arg.var p_194.snd.snd.fst,
                  Arg.var p_194.snd.snd.snd.fst, Arg.var p_194.snd.snd.snd.snd.fst, ()))
              (Expr.let_
                { sig := [i32, i32], code := OpCode.sub i32,
                  args := (Arg.var p_194.snd.snd.snd.snd.fst, Arg.imm 1, ()) } fun p_197 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_197.fst, ()) }
                fun p_198 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_198.fst, Arg.imm 4, ()) } fun p_199 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oTrl)), Arg.var p_199.fst, ()) }
                fun p_200 =>
              Expr.load i32 (Arg.var p_200.fst) fun ld_201 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.lshr i32,
                  args := (Arg.var ld_201, Arg.imm 1, ()) } fun p_202 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_202.fst, ()) }
                fun p_203 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_203.fst, Arg.imm 4, ()) } fun p_204 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                    Arg.var p_204.fst, ()) } fun p_205 =>
              Expr.load i32 (Arg.var p_205.fst) fun ld_206 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var ld_206, Arg.imm 2, ()) } fun p_207 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var p_207.fst, Arg.imm 0, ()) } fun p_208 =>
              Expr.jnz (Arg.var p_208.fst)
                (Expr.jump Js_193.fst
                  (Arg.var p_194.fst, Arg.var p_194.snd.fst, Arg.var p_194.snd.snd.fst,
                    Arg.var p_194.snd.snd.snd.fst, Arg.var p_197.fst, ()))
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.sub i32,
                    args := (Arg.var p_194.snd.fst, Arg.imm 1, ()) } fun p_209 =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_202.fst, ()) }
                  fun p_210 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_210.fst, Arg.imm 4, ()) } fun p_211 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oRsn)),
                      Arg.var p_211.fst, ()) } fun p_212 =>
                Expr.load i32 (Arg.var p_212.fst) fun ld_213 =>
                Expr.group (sig := [[i32, i32, i32, i32]])
                  (fun _Js_214 =>
                    Blocks.cons
                      (fun p_215 =>
                        Expr.jump Js_193.fst
                          (Arg.var p_215.fst, Arg.var p_215.snd.fst, Arg.var p_215.snd.snd.fst,
                            Arg.var p_215.snd.snd.snd.fst, Arg.var p_197.fst, ()))
                      Blocks.nil)
                  fun Js_216 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var ld_213, Arg.imm 4294967295, ()) } fun p_217 =>
                    Expr.jnz (Arg.var p_217.fst)
                      (kDec Js_216.fst p_194.fst p_209.fst p_194.snd.snd.fst p_194.snd.snd.snd.fst
                        p_202.fst)
                      (kRes Js_216.fst p_194.fst p_209.fst p_194.snd.snd.fst p_194.snd.snd.snd.fst
                        ld_213))))
            (Expr.jump Js_exit
              (Arg.var p_194.fst, Arg.var p_194.snd.fst, Arg.var p_194.snd.snd.fst,
                Arg.var p_194.snd.snd.snd.fst, Arg.var p_194.snd.snd.snd.snd.fst, ())))
        Blocks.nil)
    fun Js_344 =>
      Expr.jump Js_344.fst (Arg.imm 1, Arg.imm 1, Arg.imm 1, Arg.imm 0, Arg.var trl_end, ())

private noncomputable def kcfOpnLoopExpr (E : KittenSub) (kPtr : BitVec 64)
    (alen acap trl_end : BitVec 32) (Js_exit : Cont [i32, i32, i32, i32, i32]) :
    Expr Val Cont [i32] :=
  kcfOpnLoopShellExpr E kPtr trl_end Js_exit
    (fun Js_216 na opn1 nkl nant v =>
      Expr.group (sig := [[i32]])
        (fun _Js_218 =>
          Blocks.cons
            (fun p_219 =>
              Expr.jump Js_216 (Arg.var na, Arg.var opn1, Arg.var p_219.fst, Arg.var nant, ()))
            Blocks.nil)
        fun Js_220 => kcfAddLitExpr E kPtr v nkl Js_220.fst)
    (fun Js_216 na opn1 nkl nant r =>
      Expr.group (sig := [[i32]])
        (fun _Js_240 =>
          Blocks.cons
            (fun p_241 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var r, ()) }
                fun p_242 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_242.fst, Arg.imm 4, ()) } fun p_243 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)),
                    Arg.var p_243.fst, ()) } fun p_244 =>
              Expr.load i32 (Arg.var p_244.fst) fun ld_245 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var r, ()) }
                fun p_246 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_246.fst, Arg.imm 4, ()) } fun p_247 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)),
                    Arg.var p_247.fst, ()) } fun p_248 =>
              Expr.load i32 (Arg.var p_248.fst) fun ld_249 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var ld_249, Arg.imm 16383, ()) } fun p_250 =>
              kcfJLoopExpr E kPtr alen acap ld_245 p_250.fst na opn1 nkl p_241.fst Js_216)
            Blocks.nil)
        fun Js_336 => kcfPushAntExpr E kPtr alen acap r nant Js_336.fst)

private abbrev KcfOpnTup :=
  BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

private theorem kcf_opn_loop_shell_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {failed : BitVec 32} {j_fv : Nat}
    {fls0 ana0 kl0 ar0 : List (BitVec 32)}
    {Js_exit : Cont [i32, i32, i32, i32, i32]} {R : Mem 64 → Prop} {m0 : Mem 64}
    {kDec : Cont [i32, i32, i32, i32] → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Expr Val Cont [i32]}
    {kRes : Cont [i32, i32, i32, i32] → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Expr Val Cont [i32]}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks)
    (hf_lt : failed.toNat < 2 * ks.nv.toNat) (hf_val : ks.vals[failed.toNat]? = some 2#8)
    (hj_lt : j_fv < ks.trl_end.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (hoi0 : KcfOpnInv E P ks failed j_fv 1#32 1#32 1#32 0#32 ks.trl_end fls0 ana0 kl0 ar0)
    (hm0 : K2CfMem E kPtr { ks with flags := fls0, ana := ana0, kl := kl0, arena := ar0 } R m0)
    (hDec : ∀ (JsM : Cont [i32, i32, i32, i32]) (na opn nkl nant tidx v : BitVec 32)
        (fls ana kl ar : List (BitVec 32)) (m_i : Mem 64),
      (tidx - 1#32).toNat + 1 = tidx.toNat → (tidx - 1#32) + 1#32 = tidx →
      (tidx - 1#32).toNat < ks.trl_end.toNat → (tidx - 1#32).toNat ≤ j_fv →
      0 < opn.toNat → v.toNat < ks.nv.toNat →
      v.toNat = (ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2 →
      (fls[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
        (opn - 1#32).toNat = (List.range (tidx - 1#32).toNat).countP (KcfPos ks fls)) →
      (ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 → opn - 1#32 = 0#32) →
      KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar →
      K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl, arena := ar } R m_i →
      (∀ nkl' kl' m1,
        KcfOpnInv E P ks failed j_fv na (opn - 1#32) nkl' nant (tidx - 1#32) fls ana kl' ar →
        K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl', arena := ar } R m1 →
        JsM (na, opn - 1#32, nkl', nant, ()) m1) →
      wp Γ Q X (kDec JsM na (opn - 1#32) nkl nant v) m_i)
    (hRes : ∀ (JsM : Cont [i32, i32, i32, i32]) (na opn nkl nant tidx r : BitVec 32)
        (fls ana kl ar : List (BitVec 32)) (m_i : Mem 64),
      (tidx - 1#32).toNat + 1 = tidx.toNat → (tidx - 1#32) + 1#32 = tidx →
      (tidx - 1#32).toNat < ks.trl_end.toNat → (tidx - 1#32).toNat ≤ j_fv →
      opn ≠ 0#32 →
      ks.rsn[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = r →
      r.toNat < ks.nc.toNat →
      (fls[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
        (opn - 1#32).toNat = (List.range (tidx - 1#32).toNat).countP (KcfPos ks fls)) →
      (ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 → opn - 1#32 = 0#32) →
      KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar →
      K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl, arena := ar } R m_i →
      (∀ na' opn' nkl' nant' fls' ana' kl' ar' m2,
        KcfOpnInv E P ks failed j_fv na' opn' nkl' nant' (tidx - 1#32) fls' ana' kl' ar' →
        K2CfMem E kPtr { ks with flags := fls', ana := ana', kl := kl', arena := ar' } R m2 →
        JsM (na', opn', nkl', nant', ()) m2) →
      wp Γ Q X (kRes JsM na (opn - 1#32) nkl nant r) m_i)
    (hExit : ∀ na opn nkl nant tidx fls ana kl ar m',
      KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar →
      kittenSemEntails P ((kl.take nkl.toNat).map BitVec.toNat) →
      K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl, arena := ar } R m' →
      Js_exit (na, opn, nkl, nant, tidx, ()) m') :
    wp Γ Q X (kcfOpnLoopShellExpr E kPtr ks.trl_end Js_exit kDec kRes) m0 := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hnv := hcl.nv_le
  unfold kcfOpnLoopShellExpr
  refine wp_while_state (ts := [i32, i32, i32, i32, i32]) (α := KcfOpnTup)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
    (fun s => s.2.2.2.2.1.toNat)
    (fun s m =>
      KcfOpnInv E P ks failed j_fv s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
        s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2 ∧
      K2CfMem E kPtr
        { ks with
          flags := s.2.2.2.2.2.1, ana := s.2.2.2.2.2.2.1,
          kl := s.2.2.2.2.2.2.2.1, arena := s.2.2.2.2.2.2.2.2 } R m)
    (fun L hL =>
      wp_jump_state
        (proj := fun s : KcfOpnTup => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
        (1#32, 1#32, 1#32, 0#32, ks.trl_end, fls0, ana0, kl0, ar0) rfl
        (hL _ m0 ⟨hoi0, hm0⟩)) ?_
  rintro L ⟨na, opn, nkl, nant, tidx, fls, ana, kl, ar⟩ m_i ⟨hoi, hm_i⟩ ih
  rw [Blocks.get_here]
  dsimp only at hoi hm_i
  c0_hstraight; c0_hstep_np
  · have hopn_pos_nat : 0 < opn.toNat := by
      have hc : (0#32 : BitVec 32).toNat < opn.toNat := by assumption
      simpa using hc
    have hopn_ne0 : opn ≠ 0#32 := fun hz => by
      rw [hz, BitVec.toNat_zero] at hopn_pos_nat; omega
    c0_hstraight; c0_hstep_np
    · have ht0 : tidx = 0#32 := by assumption
      have hent := kcf_entails_of_exit hE hinv hmv hsync hf_lt hf_val hoi.hnk_pos
        hoi.htidx_le hoi.hkl0 hoi.hkl_len hoi.hopn_pos hoi.hsnd (Or.inr ht0)
      c0_hstraight; exact hExit na opn nkl nant tidx fls ana kl ar m_i hoi hent hm_i
    · have ht_ne0 : tidx ≠ 0#32 := by assumption
      have ht_pos : 0 < tidx.toNat := by
        have : tidx.toNat ≠ 0 := fun hz => ht_ne0 (BitVec.eq_of_toNat_eq hz)
        omega
      have ht_sub : (tidx - 1#32).toNat + 1 = tidx.toNat := by
        have := hinv.assign.trl_end_le
        have ht_le : tidx.toNat ≤ 8192 := by have := hoi.htidx_le; omega
        bv_omega
      have ht'_add : (tidx - 1#32) + 1#32 = tidx := by bv_omega
      have ht'_lt : (tidx - 1#32).toNat < ks.trl_end.toNat := by have := hoi.htidx_le; omega
      have ht'_trl : (tidx - 1#32).toNat < ks.trl.length := by
        rw [hsh.trl_len]; have := hinv.assign.trl_end_le; omega
      have htl_mem : (ks.trl[(tidx - 1#32).toNat]'ht'_trl).toNat ∈ kittenTrailLits ks := by
        have h := kitten_mem_trailLits_of_lt ht'_lt
          (by rw [hsh.trl_len]; have := hinv.assign.trl_end_le; omega)
        rwa [List.getElem?_eq_getElem ht'_trl, Option.getD_some] at h
      have htl_lt : (ks.trl[(tidx - 1#32).toNat]'ht'_trl).toNat < 2 * ks.nv.toNat :=
        hinv.assign.trl_lt _ htl_mem
      have hv_div : ((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> 1#32).toNat =
          (ks.trl[(tidx - 1#32).toNat]'ht'_trl).toNat / 2 := by
        show ((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> (1 : Nat)).toNat = _
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hv_eq : ((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> 1#32).toNat =
          (ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2 := by
        rw [hv_div, List.getElem?_eq_getElem ht'_trl, Option.getD_some]
      have hv_lt : ((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> 1#32).toNat <
          ks.nv.toNat := by rw [hv_div]; omega
      have hv_fl : ((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> 1#32).toNat <
          fls.length := by rw [hoi.hfl_len]; omega
      have hm_tf := hm_i; dsimp only [K2CfMem] at hm_tf; rw [kcf_swap_trl_flags] at hm_tf
      c0_hstraight
      refine kcf_wp_load_i32 (kcf_addr_i32 _ (tidx - 1#32)) ht'_trl hm_tf ?_
      have hm_fl := sep_cast hm_tf (kcf_pull1 (A0 := array (t := i32) _ ks.trl))
      clear hm_tf
      c0_hstraight
      refine kcf_wp_load_i32 (kcf_addr_i32 _ ((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> 1#32))
        hv_fl hm_fl ?_
      clear hm_fl
      c0_hstraight; c0_hstep_np
      · have hfl0 : (fls[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD
            0#32 &&& 2#32) = 0#32 := by
          have hc : (fls[((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> 1#32).toNat]'hv_fl
              &&& 2#32) = 0#32 := by assumption
          rw [← hv_eq, List.getElem?_eq_getElem hv_fl, Option.getD_some]; exact hc
        c0_hstraight
        refine ih (na, opn, nkl, nant, tidx - 1#32, fls, ana, kl, ar) m_i
          (by dsimp only; omega) ⟨?_, hm_i⟩
        dsimp only
        refine ⟨Nat.le_of_lt ht'_lt, hoi.hna_le, hoi.hnk_le, hoi.hnk_pos,
          hoi.hfl_len, hoi.hana_len, hoi.hkl_len, hoi.har_len, hoi.har_old,
          hoi.hnant_le, hoi.hant_ok, hoi.hfl_tail, hoi.hana_lt, hoi.hana_mk,
          hoi.hana_nd, hoi.hseen, hoi.hkl0, hoi.hkl_lt, hoi.hkl_nd, hoi.hkl_mk,
          ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rcases hoi.hkl_src i hi with h1 | h2 | ⟨p, hp1, hp2, hp3⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨p, by omega, hp2, hp3⟩)
        · intro hlt; exact hoi.hbefore (by omega)
        · intro hpos
          rw [hoi.hopn_pos hpos]
          have hrg : List.range tidx.toNat =
              List.range (tidx - 1#32).toNat ++ [(tidx - 1#32).toNat] := by
            rw [← ht_sub, List.range_succ]
          rw [hrg, List.countP_append, List.countP_singleton]
          have hcf0 : KcfPos ks fls (tidx - 1#32).toNat = false := by
            simp only [KcfPos, KcfMarked, hfl0, ne_eq, not_true_eq_false,
              decide_false, Bool.false_and]
          rw [hcf0]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        · intro hf0
          rw [hoi.hopn_zero hf0]
          have hne_jfv : (tidx - 1#32).toNat ≠ j_fv := by
            intro heq
            have hne0 := hoi.hkl_mk 0 hoi.hnk_pos
            simp only [hoi.hkl0, Option.getD_some, (k1_bv32_xor1_lt hf_lt).1] at hne0
            unfold litNeg at hne0
            rw [k1a_xor1_div2] at hne0
            rw [heq, hj_eq, k1a_xor1_div2] at hfl0
            exact hne0 hfl0
          by_cases h1 : j_fv < (tidx - 1#32).toNat
          · simp only [h1, show j_fv < tidx.toNat by omega, ↓reduceIte]
          · simp only [h1, show ¬ j_fv < tidx.toNat by omega, ↓reduceIte]
        · intro β hP hfal
          obtain ⟨j, hj_lt', hmkj, hevj⟩ := hoi.hsnd β hP hfal
          by_cases hje : j = (tidx - 1#32).toNat
          · subst hje; exfalso
            simp only [KcfMarked, hfl0, ne_eq, not_true_eq_false, decide_false] at hmkj
            cases hmkj
          · exact ⟨j, by omega, hmkj, hevj⟩
      · have hfl_nz : (fls[(ks.trl[(tidx - 1#32).toNat]?.getD 0#32).toNat / 2]?.getD
            0#32 &&& 2#32) ≠ 0#32 := by
          have hc : (fls[((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> 1#32).toNat]'hv_fl
              &&& 2#32) ≠ 0#32 := by assumption
          rw [← hv_eq, List.getElem?_eq_getElem hv_fl, Option.getD_some]; exact hc
        have ht'_le_jfv : (tidx - 1#32).toNat ≤ j_fv := by
          by_cases hle : (tidx - 1#32).toNat ≤ j_fv
          · exact hle
          · exfalso
            have hb := (hoi.hbefore (by omega)).1
            have hvar_eq := hb _ (by rw [hv_eq] at hv_lt; exact hv_lt) hfl_nz
            have hneq := kitten_trl_nodup_var_ne hsh hnv hinv.assign ht'_lt hj_lt (by omega)
            rw [hj_eq, k1a_xor1_div2] at hneq
            exact hneq hvar_eq
        have hopn_sub : (opn - 1#32).toNat = opn.toNat - 1 := by bv_omega
        have hopn'_pos : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
            (opn - 1#32).toNat =
              (List.range (tidx - 1#32).toNat).countP (KcfPos ks fls) := by
          intro hfv_pos
          have hopn_eq := hoi.hopn_pos hfv_pos
          have hcnt_pos : 0 < (List.range tidx.toNat).countP (KcfPos ks fls) := by omega
          have hex_pos : ∃ k < tidx.toNat, KcfPos ks fls k = true := by
            by_cases hex : ∃ k < tidx.toNat, KcfPos ks fls k = true
            · exact hex
            · exfalso
              have hcz : (List.range tidx.toNat).countP (KcfPos ks fls) = 0 := by
                rw [List.countP_eq_zero]
                intro k hk ht; rw [List.mem_range] at hk; exact hex ⟨k, hk, ht⟩
              omega
          obtain ⟨k, hk_lt, hk_pos⟩ := hex_pos
          simp only [KcfPos, Bool.and_eq_true, decide_eq_true_eq] at hk_pos
          have hm_lvl := hinv.assign.trl_lvl_mono k (tidx - 1#32).toNat (by omega) ht'_lt
          have hv_lvl_pos : 0 < (ks.lvlArr[(ks.trl[(tidx - 1#32).toNat]?.getD
              0#32).toNat / 2]?.getD 0#32).toNat := by omega
          have hrg : List.range tidx.toNat =
              List.range (tidx - 1#32).toNat ++ [(tidx - 1#32).toNat] := by
            rw [← ht_sub, List.range_succ]
          rw [hrg, List.countP_append, List.countP_singleton] at hopn_eq
          have hcp_t : KcfPos ks fls (tidx - 1#32).toNat = true := by
            simp only [KcfPos, KcfMarked, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hfl_nz, hv_lvl_pos⟩
          rw [hcp_t] at hopn_eq
          simp only [↓reduceIte] at hopn_eq; omega
        have hopn'_zero : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 →
            opn - 1#32 = 0#32 := by
          intro hf0
          have ho0 := hoi.hopn_zero hf0
          by_cases hlt : j_fv < tidx.toNat
          · simp only [hlt, ↓reduceIte] at ho0; rw [ho0]; rfl
          · simp only [hlt, ↓reduceIte] at ho0; exact absurd ho0 hopn_ne0
        have hv_rsn : ((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> 1#32).toNat <
            ks.rsn.length := by rw [hsh.rsn_len]; omega
        have hm_rs := hm_i; dsimp only [K2CfMem] at hm_rs; rw [kcf_swap_rsn] at hm_rs
        c0_hstraight
        refine kcf_wp_load_i32 (kcf_addr_i32 _ ((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> 1#32))
          hv_rsn hm_rs ?_
        clear hm_rs
        refine wp_unroll_group fun JsM hJsM => ?_
        have hJump : ∀ na' opn' nkl' nant' fls' ana' kl' ar' m2,
            KcfOpnInv E P ks failed j_fv na' opn' nkl' nant' (tidx - 1#32)
              fls' ana' kl' ar' →
            K2CfMem E kPtr
              { ks with flags := fls', ana := ana', kl := kl', arena := ar' } R m2 →
            JsM (na', opn', nkl', nant', ()) m2 := by
          intro na' opn' nkl' nant' fls' ana' kl' ar' m2 hoi' hm2
          refine hJsM (na', opn', nkl', nant', ()) m2 ?_
          rw [Blocks.get_here]; dsimp only
          c0_hstraight
          exact ih (na', opn', nkl', nant', tidx - 1#32, fls', ana', kl', ar')
            m2 (by dsimp only; omega) ⟨hoi', hm2⟩
        c0_hstraight; c0_hstep_np
        · exact hDec JsM na opn nkl nant tidx ((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> 1#32)
            fls ana kl ar m_i ht_sub ht'_add ht'_lt ht'_le_jfv hopn_pos_nat hv_lt hv_eq hfl_nz
            hopn'_pos hopn'_zero hoi hm_i
            (fun nkl' kl' m1 hoi' hm1 =>
              hJump na (opn - 1#32) nkl' nant fls ana kl' ar m1 hoi' hm1)
        · have hr_lt : (ks.rsn[((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>>
              1#32).toNat]'hv_rsn).toNat < ks.nc.toNat := by
            have hne : ks.rsn[((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>>
                1#32).toNat]'hv_rsn ≠ 0xFFFFFFFF#32 := by assumption
            have hrb := kcf_rsn_bound hE hinv hmv hv_lt
            rw [List.getElem?_eq_getElem hv_rsn, Option.getD_some] at hrb
            rcases hrb with h1 | h2
            · exact absurd h1 hne
            · exact h2
          have hr_eq' : ks.rsn[(ks.trl[(tidx - 1#32).toNat]?.getD
              0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
              ks.rsn[((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> 1#32).toNat]'hv_rsn := by
            rw [← hv_eq, List.getElem?_eq_getElem hv_rsn, Option.getD_some]
          exact hRes JsM na opn nkl nant tidx
            (ks.rsn[((ks.trl[(tidx - 1#32).toNat]'ht'_trl) >>> 1#32).toNat]'hv_rsn)
            fls ana kl ar m_i ht_sub ht'_add ht'_lt ht'_le_jfv hopn_ne0 hr_eq' hr_lt hfl_nz
            hopn'_pos hopn'_zero hoi hm_i hJump
  · have hopn0 : opn = 0#32 := by
      have hc : ¬ (0#32 : BitVec 32).toNat < opn.toNat := by assumption
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_zero] at hc ⊢; omega
    have hent := kcf_entails_of_exit hE hinv hmv hsync hf_lt hf_val hoi.hnk_pos
      hoi.htidx_le hoi.hkl0 hoi.hkl_len hoi.hopn_pos hoi.hsnd (Or.inl hopn0)
    c0_hstraight; exact hExit na opn nkl nant tidx fls ana kl ar m_i hoi hent hm_i

private theorem kcf_opn_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {failed : BitVec 32} {j_fv : Nat}
    {fls0 ana0 kl0 ar0 : List (BitVec 32)}
    {Js_exit : Cont [i32, i32, i32, i32, i32]} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks)
    (hf_lt : failed.toNat < 2 * ks.nv.toNat) (hf_val : ks.vals[failed.toNat]? = some 2#8)
    (hj_lt : j_fv < ks.trl_end.toNat)
    (hj_eq : (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1)
    (hoi0 : KcfOpnInv E P ks failed j_fv 1#32 1#32 1#32 0#32 ks.trl_end fls0 ana0 kl0 ar0)
    (hm0 : K2CfMem E kPtr { ks with flags := fls0, ana := ana0, kl := kl0, arena := ar0 } R m0)
    (hExit : ∀ na opn nkl nant tidx fls ana kl ar m',
      KcfOpnInv E P ks failed j_fv na opn nkl nant tidx fls ana kl ar →
      kittenSemEntails P ((kl.take nkl.toNat).map BitVec.toNat) →
      K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl, arena := ar } R m' →
      Js_exit (na, opn, nkl, nant, tidx, ()) m') :
    wp Γ Q X (kcfOpnLoopExpr E kPtr ks.alen ks.acap ks.trl_end Js_exit) m0 := by
  unfold kcfOpnLoopExpr
  refine kcf_opn_loop_shell_wp hE hinv hmv hsync hf_lt hf_val hj_lt hj_eq hoi0 hm0 ?_ ?_ hExit
  · intro JsM _ _ _ _ _ _ _ _ _ _ _ ht_sub ht'_add ht'_lt ht'_le_jfv hopn_pos hv_lt hv_eq
      hfl_nz hopn'_pos hopn'_zero hoi hm_i hNext
    exact kcf_opn_step_dec hE hinv hmv hsync hj_lt hj_eq ht_sub ht'_add ht'_lt ht'_le_jfv
      hopn_pos hv_lt hv_eq hfl_nz hopn'_pos hopn'_zero hoi hm_i hNext
  · intro JsM _ _ _ _ _ _ _ _ _ _ _ ht_sub ht'_add ht'_lt ht'_le_jfv hopn_ne0 hr_eq hr_lt
      hfl_nz hopn'_pos hopn'_zero hoi hm_i hNext
    exact kcf_opn_step_res hE hinv hmv hj_eq ht_sub ht'_add ht'_lt ht'_le_jfv hopn_ne0 hr_eq
      hr_lt hfl_nz hopn'_pos hopn'_zero hoi hm_i hNext

/-! ## 4. Sliced Phases & Main Theorem -/

private theorem kcfEntrySub_eq : True := trivial
private c0_subexpr_slice! kcfEntrySub from kitten_compute_failing_cid_body at []
  cut [cont at [to_group]]

private theorem kcfSelectSub_eq : True := trivial
private c0_subexpr_slice! kcfSelectSub from kitten_compute_failing_cid_body at [to_group]
  cut [kResolve at [body 0, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]]

private theorem kcfResProSub_eq : True := trivial
private c0_subexpr_slice! kcfResProSub from kitten_compute_failing_cid_body at
  [to_group, body 0, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]
  cut [cont at [to_group]]

private theorem kcfResTailSub_eq : True := trivial
private c0_subexpr! kcfResTailSub from kitten_compute_failing_cid_body at
  [to_group, body 0, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]

set_option maxRecDepth 8192 in
private theorem kcf_body_eq (kPtr : Val i64) (fail_lit : Val i32) :
    kitten_compute_failing_cid_body Val Cont (kPtr, fail_lit, ()) =
      kcfEntrySub kPtr
        (fun mv mc pLvl pRsn pTrl pFlags pAna pKl pAssump pVals pClOff pClSz pArena nass =>
          kcfSelectSub fail_lit pLvl pRsn pAssump pVals nass (fun failed =>
            kcfResProSub kPtr pFlags pAna pKl failed (fun nc alen acap trl_end =>
              kcfResTailSub kPtr mv mc pLvl pRsn pTrl pFlags pAna pKl pVals pClOff pClSz pArena
                nc alen acap trl_end))) := rfl

set_option maxRecDepth 8192 in
private theorem kcf_res_tail_eq (E : KittenSub) (kPtr : BitVec 64)
    (nc alen acap trl_end : BitVec 32) :
    kcfResTailSub kPtr E.mv32 E.mc32
        (kPtr + BitVec.ofNat 64 (4 * E.oLvl))
        (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
        (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
        (kPtr + BitVec.ofNat 64 (4 * E.oFlags))
        (kPtr + BitVec.ofNat 64 (4 * E.oAna))
        (kPtr + BitVec.ofNat 64 (4 * E.oKl))
        (kPtr + BitVec.ofNat 64 (4 * E.oVals))
        (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
        (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena))
        nc alen acap trl_end =
      Expr.group (sig := [[i32, i32, i32, i32, i32]])
        (fun _Js_115 =>
          Blocks.cons
            (fun p_116 =>
              kcfCleanupLearnExpr E kPtr p_116.fst p_116.snd.snd.fst p_116.snd.snd.snd.fst
                nc alen acap)
            Blocks.nil)
        (fun Js_192 => kcfOpnLoopExpr E kPtr alen acap trl_end Js_192.fst) := rfl

private theorem kcf_res_pro_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {failed : BitVec 32} {R : Mem 64 → Prop} {m0 : Mem 64}
    {cont : Val i32 → Val i32 → Val i32 → Val i32 → Expr Val Cont [i32]}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks)
    (hf_lt : failed.toNat < 2 * ks.nv.toNat) (hf_val : ks.vals[failed.toNat]? = some 2#8)
    (hm0' : K2CfMem E kPtr ks R m0)
    (hCont : ∀ (j_fv : Nat) (fls0 ana0 kl0 : List (BitVec 32)) (m1 : Mem 64),
      j_fv < ks.trl_end.toNat → (ks.trl[j_fv]?.getD 0#32).toNat = failed.toNat ^^^ 1 →
      KcfOpnInv E P ks failed j_fv 1#32 1#32 1#32 0#32 ks.trl_end fls0 ana0 kl0 ks.arena →
      K2CfMem E kPtr { ks with flags := fls0, ana := ana0, kl := kl0, arena := ks.arena } R m1 →
      wp Γ Q X (cont ks.nc ks.alen ks.acap ks.trl_end) m1) :
    wp Γ Q X (kcfResProSub kPtr
      (kPtr + BitVec.ofNat 64 (4 * E.oFlags))
      (kPtr + BitVec.ofNat 64 (4 * E.oAna))
      (kPtr + BitVec.ofNat 64 (4 * E.oKl)) failed cont) m0 := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hnv := hcl.nv_le
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h1 : (kittenHdrWords ks)[1]'(by rw [hkh]; decide) = ks.nc := rfl
  have h4 : (kittenHdrWords ks)[4]'(by rw [hkh]; decide) = ks.trl_end := rfl
  have h13 : (kittenHdrWords ks)[13]'(by rw [hkh]; decide) = ks.alen := rfl
  have h14 : (kittenHdrWords ks)[14]'(by rw [hkh]; decide) = ks.acap := rfl
  have hfv_div : (failed >>> 1#32).toNat = failed.toNat / 2 := by
    show (failed >>> (1 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hfv_lt : (failed >>> 1#32).toNat < ks.nv.toNat := by rw [hfv_div]; omega
  have hfv_fl : (failed >>> 1#32).toNat < ks.flags.length := by rw [hsh.flags_len]; omega
  have h0_ana : 0 < ks.ana.length := by rw [hsh.ana_len]; omega
  have h0_kl : 0 < ks.kl.length := by rw [hsh.kl_len]; omega
  unfold kcfResProSub
  dsimp only [K2CfMem] at hm0'
  rw [kcf_swap_flags_ana_kl] at hm0'
  c0_hstraight
  refine kcf_wp_load_i32 (kcf_addr_i32 _ (failed >>> 1#32)) hfv_fl hm0' ?_
  c0_hstraight
  refine kcf_wp_store_i32 (kcf_addr_i32 _ (failed >>> 1#32)) hfv_fl hm0' fun m_fl hm_fl => ?_
  clear hm0'
  have hm_an := sep_cast hm_fl (kcf_pull1 (A0 := array (t := i32) _ _))
  clear hm_fl
  c0_hstraight
  refine kcf_wp_store_i32 (i := 0) rfl h0_ana hm_an fun m_an hm_an => ?_
  have hm_kl := sep_cast hm_an
    (kcf_pull2 (A0 := array (t := i32) _ _) (A1 := array (t := i32) _ _))
  clear hm_an
  c0_hstraight
  refine kcf_wp_store_i32 (i := 0) rfl h0_kl hm_kl fun m1 hm_kl' => ?_
  clear hm_kl
  let fls0 := ks.flags.set (failed >>> 1#32).toNat
    ((ks.flags[(failed >>> 1#32).toNat]'hfv_fl) ||| 2#32)
  let ana0 := ks.ana.set 0 (failed >>> 1#32)
  let kl0 := ks.kl.set 0 (failed ^^^ 1#32)
  have hm1_sw := sep_cast hm_kl' (kcf_rev3 (A0 := array (t := i32) _ _)
    (A1 := array (t := i32) _ _) (A2 := array (t := i32) _ _))
  clear hm_kl'
  rw [← kcf_swap_flags_ana_kl] at hm1_sw
  c0_hstraight; refine kcf_wp_load_i32 (i := 1) rfl (by rw [hkh]; decide) hm1_sw ?_
  c0_hstraight; refine kcf_wp_load_i32 (i := 13) rfl (by rw [hkh]; decide) hm1_sw ?_
  c0_hstraight; refine kcf_wp_load_i32 (i := 14) rfl (by rw [hkh]; decide) hm1_sw ?_
  c0_hstraight; refine kcf_wp_load_i32 (i := 4) rfl (by rw [hkh]; decide) hm1_sw ?_
  rw [h1, h13, h14, h4]
  change K2CfMem E kPtr { ks with flags := fls0, ana := ana0, kl := kl0, arena := ks.arena } R m1
    at hm1_sw
  obtain ⟨j_fv, hj_lt, hj_eq⟩ := kitten_falsified_to_trail hinv.assign hsync hf_lt hf_val
  have hfl0_len : fls0.length = E.effV := by simp [fls0, hsh.flags_len]
  have hana0_len : ana0.length = E.effV := by simp [ana0, hsh.ana_len]
  have hkl0_len : kl0.length = E.effV := by simp [kl0, hsh.kl_len]
  have hfl0_fv : (fls0[failed.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
    simp only [fls0, ← hfv_div, List.getElem?_set_self hfv_fl, Option.getD_some]
    exact k1a_fl_or2_and2_nz _
  have hfl0_only : ∀ w < ks.nv.toNat,
      (fls0[w]?.getD 0#32 &&& 2#32) ≠ 0#32 → w = failed.toNat / 2 := by
    intro w hw hnz
    by_cases hwf : w = failed.toNat / 2
    · exact hwf
    · exfalso; dsimp only [fls0] at hnz
      rw [List.getElem?_set_ne (by omega : (failed >>> 1#32).toNat ≠ w)] at hnz
      exact hnz (hcl.flags_clean w hw)
  have hkl0_0 : kl0[0]? = some (failed ^^^ 1#32) := List.getElem?_set_self h0_kl
  have hkl0_lt : ∀ k < (1#32 : BitVec 32).toNat,
      (kl0[k]?.getD 0#32).toNat < 2 * ks.nv.toNat := by
    intro k hk
    have hk0 : k = 0 := by change k < 1 at hk; omega
    subst hk0; rw [hkl0_0, Option.getD_some]
    exact (k1_bv32_xor1_lt hf_lt).2
  have hana0_tk : (ana0.take (1#32 : BitVec 32).toNat).map BitVec.toNat =
      [(failed >>> 1#32).toNat] := by
    have h1' : ana0.take 1 = [failed >>> 1#32] := by
      apply List.ext_getElem
      · simp [List.length_take, hana0_len]; omega
      · intro i hi _
        have hi0 : i = 0 := by simp [List.length_take, hana0_len] at hi; omega
        subst hi0; simp [ana0]
    show (ana0.take 1).map BitVec.toNat = _; rw [h1']; rfl
  have hkl0_tk : (kl0.take (1#32 : BitVec 32).toNat).map (fun x => x.toNat / 2) =
      [(failed ^^^ 1#32).toNat / 2] := by
    have h1' : kl0.take 1 = [failed ^^^ 1#32] := by
      apply List.ext_getElem
      · simp [List.length_take, hkl0_len]; omega
      · intro i hi _
        have hi0 : i = 0 := by simp [List.length_take, hkl0_len] at hi; omega
        subst hi0; simp [kl0]
    show (kl0.take 1).map (fun x => x.toNat / 2) = _; rw [h1']; rfl
  have hcp0 := kcf_countP_pos_init hE hinv hmv (fv := failed.toNat / 2)
    ⟨j_fv, hj_lt, by rw [hj_eq, k1a_xor1_div2]⟩
  have hoi0 : KcfOpnInv E P ks failed j_fv 1#32 1#32 1#32 0#32 ks.trl_end
      fls0 ana0 kl0 ks.arena :=
    ⟨Nat.le_refl _, by show 1 ≤ E.effV; omega, by show 1 ≤ E.effV; omega,
     by show 1 ≤ 1; omega, hfl0_len, hana0_len, hkl0_len, hsh.arena_len,
     fun _ _ => rfl, by simp only [BitVec.toNat_zero]; have := hcl.alen_le; omega,
     fun _ hj => by simp only [BitVec.toNat_zero] at hj; omega,
     fun w hw1 _ => by
       dsimp only [fls0]; rw [List.getElem?_set_ne (by omega : (failed >>> 1#32).toNat ≠ w)],
     fun i hi => by
       have hi0 : i = 0 := by change i < 1 at hi; omega
       subst hi0; simp only [ana0, List.getElem?_set_self h0_ana, Option.getD_some]; exact hfv_lt,
     fun i hi => by
       have hi0 : i = 0 := by change i < 1 at hi; omega
       subst hi0; simp only [ana0, List.getElem?_set_self h0_ana, Option.getD_some, hfv_div]
       exact hfl0_fv,
     by rw [hana0_tk]; exact List.pairwise_singleton _ _,
     fun w hw hnz => ⟨0, by show 0 < 1; omega, by
       simp only [ana0, List.getElem?_set_self h0_ana, Option.getD_some, hfv_div]
       exact (hfl0_only w hw hnz).symm⟩,
     hkl0_0, hkl0_lt, fun _ => by rw [hkl0_tk]; exact List.pairwise_singleton _ _,
     fun i hi => by
       have hi0 : i = 0 := by change i < 1 at hi; omega
       subst hi0; rw [hkl0_0, Option.getD_some, (k1_bv32_xor1_lt hf_lt).1]
       change (fls0[(failed.toNat ^^^ 1) / 2]?.getD 0#32 &&& 2#32) ≠ 0#32
       rw [k1a_xor1_div2]; exact hfl0_fv,
     fun i hi => by
       have hi0 : i = 0 := by change i < 1 at hi; omega
       subst hi0; left; rw [hkl0_0, Option.getD_some, (k1_bv32_xor1_lt hf_lt).1]
       change (failed.toNat ^^^ 1) / 2 = failed.toNat / 2; exact k1a_xor1_div2 _,
     fun _ => ⟨hfl0_only, rfl, rfl, rfl⟩,
     fun hpos => by
       show (1 : Nat) = _; symm; dsimp only [fls0]
       have hset : ks.flags.set (failed >>> 1#32).toNat
           (ks.flags[(failed >>> 1#32).toNat]'hfv_fl ||| 2#32) =
           ks.flags.set (failed.toNat / 2)
             (ks.flags[failed.toNat / 2]?.getD 0#32 ||| 2#32) := by
         rw [← hfv_div, List.getElem?_eq_getElem hfv_fl, Option.getD_some]
       rw [hset]; exact hcp0 hpos,
     fun _ => by simp only [hj_lt, ↓reduceIte],
     kcf_sound_init hE hinv hmv hf_lt hj_lt hj_eq hkl0_len hkl0_0 hfl0_fv⟩
  exact hCont j_fv fls0 ana0 kl0 m1 hj_lt hj_eq hoi0 hm1_sw

private theorem kcf_entry_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {R : Mem 64 → Prop} {m0 : Mem 64}
    {cont : Val i32 → Val i32 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i32 →
      Expr Val Cont [i32]}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hm0' : K2CfMem E kPtr ks R m0)
    (hCont : wp Γ Q X (cont E.mv32 E.mc32
      (kPtr + BitVec.ofNat 64 (4 * E.oLvl))
      (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
      (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
      (kPtr + BitVec.ofNat 64 (4 * E.oFlags))
      (kPtr + BitVec.ofNat 64 (4 * E.oAna))
      (kPtr + BitVec.ofNat 64 (4 * E.oKl))
      (kPtr + BitVec.ofNat 64 (4 * E.oAssump))
      (kPtr + BitVec.ofNat 64 (4 * E.oVals))
      (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
      (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
      (kPtr + BitVec.ofNat 64 (4 * E.oArena))
      ks.nassump) m0) :
    wp Γ Q X (kcfEntrySub kPtr cont) m0 := by
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hmc_eq : ks.max_cl = E.mc32 := hcl.max_cl_eq
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h15 : (kittenHdrWords ks)[15]'(by rw [hkh]; decide) = ks.nassump := rfl
  have h21 : (kittenHdrWords ks)[21]'(by rw [hkh]; decide) = E.mv32 := by rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks)[23]'(by rw [hkh]; decide) = E.mc32 := by rw [← hmc_eq]; rfl
  have hptr_lv : kPtr + BitVec.ofNat 64 32 * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) := rfl
  have hptr_rs := k1_ptr_rsn kPtr hE
  have hptr_tr := k1_ptr_trl kPtr hE
  have hptr_fl := k1_ptr_flags kPtr hE
  have hptr_an := k1_ptr_ana kPtr hE
  have hptr_kl := k1_ptr_kl kPtr hE
  have hptr_as : kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (9 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oAssump) := kcf_ptr_assump kPtr hE
  have hptr_vl := k1_ptr_vals kPtr hE
  have hptr_co := k2a_ptr_cloff kPtr hE
  have hptr_cs := kcf_ptr_clsz kPtr hE
  have hptr_wt := kcf_ptr_wtail kPtr hE
  have hptr_ar : kPtr + BitVec.ofNat 64 (4 * E.oWTail) +
      BitVec.setWidth 64 ((3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) := kcf_ptr_arena kPtr hE
  unfold kcfEntrySub
  dsimp only [K2CfMem] at hm0'
  c0_hstraight; refine kcf_wp_load_i32 (i := 21) rfl (by rw [hkh]; decide) hm0' ?_
  c0_hstraight; refine kcf_wp_load_i32 (i := 23) rfl (by rw [hkh]; decide) hm0' ?_
  c0_hstraight; refine kcf_wp_load_i32 (i := 15) rfl (by rw [hkh]; decide) hm0' ?_
  c0_hstraight
  rw [h21, h23, h15, hptr_lv, hptr_rs, hptr_tr, hptr_fl, hptr_an, hptr_kl, hptr_as, hptr_vl,
    hptr_co, hptr_cs, hptr_wt, hptr_ar]
  exact hCont

private theorem kcf_select_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {fail_lit : BitVec 32} {R : Mem 64 → Prop} {m0 : Mem 64}
    {kResolve : Val i32 → Expr Val Cont [i32]}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hfl_ok : KcfLitOk ks fail_lit)
    (hm0' : K2CfMem E kPtr ks R m0)
    (hQ_unch : ∀ cid, (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks.nc.toNat) → Q (cid, ()) m0)
    (hRes : ∀ (failed : BitVec 32),
      failed.toNat < 2 * ks.nv.toNat → ks.vals[failed.toNat]? = some 2#8 →
      wp Γ Q X (kResolve failed) m0) :
    wp Γ Q X (kcfSelectSub fail_lit
      (kPtr + BitVec.ofNat 64 (4 * E.oLvl))
      (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
      (kPtr + BitVec.ofNat 64 (4 * E.oAssump))
      (kPtr + BitVec.ofNat 64 (4 * E.oVals))
      ks.nassump kResolve) m0 := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hnv := hcl.nv_le
  unfold kcfSelectSub
  refine wp_unroll_group fun JsExit hJsExit => ?_
  refine kcf_assump_loop_wp hE hinv hmv hfl_ok hm0' fun z0 dec_f any_f i_out hz0 hdec hany => ?_
  refine hJsExit (z0, dec_f, any_f, i_out, ()) m0 ?_
  clear hJsExit
  rw [Blocks.get_here]; dsimp only
  refine wp_unroll_group fun JsSel hJsSel => ?_
  have hsel : ∀ failed, KcfLitOk ks failed → JsSel (failed, ()) m0 := by
    intro failed hfailed
    refine hJsSel (failed, ()) m0 ?_
    clear hJsSel
    rw [Blocks.get_here]; dsimp only
    c0_hstraight; c0_hstep_np
    · c0_hstraight; exact hQ_unch 0xFFFFFFFF#32 (Or.inl rfl)
    · have hf_ne : failed ≠ 0xFFFFFFFF#32 := by assumption
      have hf_pair : failed.toNat < 2 * ks.nv.toNat ∧ ks.vals[failed.toNat]? = some 2#8 :=
        hfailed.resolve_left hf_ne
      have hfv_div : (failed >>> 1#32).toNat = failed.toNat / 2 := by
        show (failed >>> (1 : Nat)).toNat = _
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hfv_lt : (failed >>> 1#32).toNat < ks.nv.toNat := by rw [hfv_div]; omega
      c0_hstraight; c0_hstep_np
      · have hfv_rsn : (failed >>> 1#32).toNat < ks.rsn.length := by rw [hsh.rsn_len]; omega
        have hm_rs := hm0'; dsimp only [K2CfMem] at hm_rs; rw [kcf_swap_rsn] at hm_rs
        c0_hstraight
        refine kcf_wp_load_i32 (kcf_addr_i32 _ (failed >>> 1#32)) hfv_rsn hm_rs ?_
        c0_hstraight
        have hrb := kcf_rsn_bound hE hinv hmv hfv_lt
        rw [List.getElem?_eq_getElem hfv_rsn, Option.getD_some] at hrb
        exact hQ_unch _ hrb
      · c0_hstraight; c0_hstep_np
        · c0_hstraight; exact hQ_unch 0xFFFFFFFF#32 (Or.inl rfl)
        · exact hRes failed hf_pair.1 hf_pair.2
  clear hJsSel
  c0_hstraight; c0_hstep_np
  · c0_hstraight; exact hsel z0 hz0
  · refine wp_unroll_group fun Js2 hJs2 => ?_
    have hcont2 : ∀ f, KcfLitOk ks f → Js2 (f, ()) m0 := fun f hf => by
      refine hJs2 (f, ()) m0 ?_
      clear hJs2
      rw [Blocks.get_here]; dsimp only
      c0_hstraight; exact hsel f hf
    clear hJs2
    c0_hstraight; c0_hstep_np
    · c0_hstraight; exact hcont2 dec_f hdec
    · c0_hstraight; exact hcont2 any_f hany

public theorem kitten_compute_failing_cid_wp (Γ : Env)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec) :
    ∀ args m Q X, kittenComputeFailingCidSpec args m Q X →
      Func.wp Γ kitten_compute_failing_cid_body args m Q X := by
  rintro ⟨kPtr, fail_lit, ⟨⟩⟩ m0 Q X
    ⟨E, P, ks, R, hE, hinv, hsync, hmv, hfl_bnd, hfl_val, hm0, hQ⟩
  have _ := kittenSub_effV_bounds hE
  have _ := (kittenInv_clauses_at hE hinv hmv).nv_le
  have hfl_ok : KcfLitOk ks fail_lit := by
    rcases hfl_bnd with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hlt, hfl_val (by
        intro hff; rw [hff] at hlt
        have := kittenSub_effV_bounds hE
        have := (kittenInv_clauses_at hE hinv hmv).nv_le
        have : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega)⟩
  have hm0' : K2CfMem E kPtr ks R m0 := by
    have hmA : K2AnalyzeMem E kPtr ks R m0 := by
      unfold K2AnalyzeMem; have h := hm0; rw [kittenMem_eq_analyze] at h
      exact sep_cast h (by ac_rfl)
    exact k2Analyze_to_k2Cf hmA
  have hQ_unch : ∀ cid, (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks.nc.toNat) → Q (cid, ()) m0 :=
    fun cid hcid => hQ cid ks m0 hinv hsync (kittenTailEq_refl E.cap ks) rfl rfl rfl rfl rfl rfl
      hcid hm0
  clear hm0
  rw [Func.wp, kcf_body_eq]
  refine kcf_entry_wp hE hinv hmv hm0' ?_
  refine kcf_select_wp hE hinv hmv hfl_ok hm0' hQ_unch fun failed hf_lt hf_val => ?_
  refine kcf_res_pro_wp hE hinv hmv hsync hf_lt hf_val hm0'
    fun j_fv fls0 ana0 kl0 m1 hj_lt hj_eq hoi0 hm1 => ?_
  rw [kcf_res_tail_eq]
  refine wp_unroll_group fun JsCln hJsCln => ?_
  refine kcf_opn_loop_wp hE hinv hmv hsync hf_lt hf_val hj_lt hj_eq hoi0 hm1
    fun na opn nkl nant tidx fls ana kl ar m2 hoi hent hm2 => ?_
  refine hJsCln (na, opn, nkl, nant, tidx, ()) m2 ?_
  clear hJsCln
  rw [Blocks.get_here]; dsimp only
  exact kcf_cleanup_learn_wp hAddTicks hE hinv hmv hsync hoi.har_old hoi.har_len hoi.hna_le
    hoi.hnk_le hoi.hnk_pos hoi.hfl_len hoi.hana_len hoi.hkl_len hoi.hseen hoi.hana_lt
    hoi.hfl_tail hoi.hnant_le hoi.hant_ok hoi.hkl_lt (fun _ => hent) hm2 hQ

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
