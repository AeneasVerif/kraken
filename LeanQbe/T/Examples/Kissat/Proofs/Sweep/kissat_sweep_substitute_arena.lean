/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SubstHelpers
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_sweep_substitute_arena`
(`Proofs.Sweep.kissat_sweep_substitute_arena`)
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
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Direct-Array Carving & Unpacked `cong_find` Wrapper -/

private def elsArDirect : List ArrayFieldTag := [.arena, .lit_mark, .tmp_lits, .repr]
private def elsArRest : List ArrayFieldTag := sweepElsArArrs.filter (· ∉ elsArDirect)

private theorem elsArDirect_sub : elsArDirect ⊆ sweepElsArArrs := by decide
private theorem elsArDirect_nodup : elsArDirect.Nodup := by decide

private theorem elsAr_carve_direct (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepElsArArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
       array (t := i8) h.lit_mark vs.lit_mark ⋆
       array (t := i32) h.tmp_lits vs.tmp_lits ⋆
       array (t := i32) h.repr vs.repr ⋆
       ArrSet h elsArRest vs) := by
  have hc := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    elsArDirect elsArDirect_sub sweepElsArArrs_nodup elsArDirect_nodup
  rw [hc]
  simp only [elsArDirect, elsArRest, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem elsAr_unpack_mem {hp : BitVec 64} {h0 h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆ array (t := i8) h0.lit_mark vs.lit_mark ⋆
      array (t := i32) h0.tmp_lits vs.tmp_lits ⋆ array (t := i32) h0.repr vs.repr ⋆
      ArrSet h elsArRest vs ⋆ R) m := by
  rw [elsAr_carve_direct h vs] at hm
  have h1 : h.arena = h0.arena := congrArg FullHdrCfg.arena hcfg
  have h2 : h.lit_mark = h0.lit_mark := congrArg FullHdrCfg.lit_mark hcfg
  have h3 : h.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfg
  have h4 : h.repr = h0.repr := congrArg FullHdrCfg.repr hcfg
  rw [← h1, ← h2, ← h3, ← h4]
  simpa only [sep_assoc] using hm

private theorem elsAr_pack_mem {hp : BitVec 64} {h0 h h' : FullHdr} {vs : ArrVals}
    {ar : List (BitVec 32)} {lm : List (BitVec 8)} {tmp rp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h') (hcfg2 : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.lit_mark lm ⋆
      array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.repr rp ⋆
      ArrSet h elsArRest vs ⋆ R) m) :
    let vs' := { vs with arena := ar, lit_mark := lm, tmp_lits := tmp, repr := rp }
    (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m := by
  intro vs'
  rw [elsAr_carve_direct h' vs']
  have h1 : h'.arena = h0.arena := congrArg FullHdrCfg.arena hcfg
  have h2 : h'.lit_mark = h0.lit_mark := congrArg FullHdrCfg.lit_mark hcfg
  have h3 : h'.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfg
  have h4 : h'.repr = h0.repr := congrArg FullHdrCfg.repr hcfg
  have hrest : ArrSet h' elsArRest vs' = ArrSet h elsArRest vs := by
    rw [ArrSet.congr_hdr hcfg2.symm]
    refine ArrSet.congr_vals fun a ha => ?_
    have hnot : a ∉ elsArDirect := by
      simpa [elsArRest, List.mem_filter] using (List.mem_filter.mp ha).2
    cases a <;> first | exact absurd (by decide) hnot | rfl
  rw [h1, h2, h3, h4, hrest]
  simpa only [vs', sep_assoc] using hm

private theorem elsAr_sep_focus_repr {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) m ↔ (P4 ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P5 ⋆ P6)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6) = (P4 ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P5 ⋆ P6)) := by ac_rfl
  rw [heq]

private theorem elsAr_call_cong_find {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {ar : List (BitVec 32)} {lm : List (BitVec 8)} {tmp rp : List (BitVec 32)}
    {l : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hrepr : CongReprInv F_cur (2 * h0.cur_vars.toNat) rp)
    (hl : l.toNat < 2 * h0.cur_vars.toNat)
    (hm : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.lit_mark lm ⋆
      array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.repr rp ⋆
      ArrSet h0 elsArRest vs0 ⋆ R) m)
    (hk : ∀ (r : BitVec 32) (rp' : List (BitVec 32)) (m' : Mem 64),
      rp'.length = rp.length → CongReprInv F_cur (2 * h0.cur_vars.toNat) rp' →
      r.toNat ≤ l.toNat → r.toNat < 2 * h0.cur_vars.toNat →
      LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat →
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.lit_mark lm ⋆
        array (t := i32) h0.tmp_lits tmp ⋆ array (t := i32) h0.repr rp' ⋆
        ArrSet h0 elsArRest vs0 ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
        (Arg.var h0.repr, Arg.var l, ()) k) m := by
  refine wp_call_of_spec _ k (hFind (h0.repr, l, ()) m _ X ?_)
  refine ⟨F_cur, 2 * h0.cur_vars.toNat, rp,
    Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.lit_mark lm ⋆
      array (t := i32) h0.tmp_lits tmp ⋆ ArrSet h0 elsArRest vs0 ⋆ R,
    hrepr, hl, elsAr_sep_focus_repr.mp hm, ?_⟩
  intro r rp' m' hlen' hinv' hle hlt heqv hm'
  exact hk r rp' m' hlen' hinv' hle hlt heqv (elsAr_sep_focus_repr.mpr hm')

/-! ## 2. `ElsLitMapOk`, `ElsL2Cov`, & Post-Rewrite Arena Helpers -/

private structure ElsLitMapOk (mv cv : Nat) (lm : List (BitVec 8))
    (tmp : List (BitVec 32)) (nsz : Nat) : Prop where
  lm_len : lm.length = 2 * mv
  tmp_len : tmp.length = mv
  cv_le : cv ≤ mv
  nsz_le : nsz ≤ cv
  tmp_lt : ∀ j < nsz, (tmp[j]?.getD 0#32).toNat < 2 * cv
  nodup : ((tmp.take nsz).map fun x => x.toNat / 2).Nodup
  map : ∀ l < 2 * mv,
    lm[l]?.getD 0#8 = if decide (∃ j < nsz, (tmp[j]?.getD 0#32).toNat = l) then 1#8 else 0#8

private theorem elsLitMapOk_init {mv cv : Nat} {lm : List (BitVec 8)} {tmp : List (BitVec 32)}
    (hlm : lm.length = 2 * mv) (htmp : tmp.length = mv) (hcv : cv ≤ mv)
    (hclear : ∀ l < 2 * mv, lm[l]?.getD 0#8 = 0#8) : ElsLitMapOk mv cv lm tmp 0 :=
  ⟨hlm, htmp, hcv, Nat.zero_le _, (fun _ hj => by cases hj), by simp,
   fun l hl => by
     rw [decide_eq_false (by intro ⟨j, hj, _⟩; exact Nat.not_lt_zero j hj)]
     simpa using hclear l hl⟩

private theorem elsLitMapOk_push {mv cv : Nat} {lm : List (BitVec 8)} {tmp : List (BitVec 32)}
    {nsz : Nat} (h : ElsLitMapOk mv cv lm tmp nsz) {rx : BitVec 32}
    (hrx_lt : rx.toNat < 2 * cv)
    (h0 : lm[rx.toNat]?.getD 0#8 = 0#8) (h1 : lm[(rx ^^^ 1#32).toNat]?.getD 0#8 = 0#8) :
    nsz < mv ∧ ElsLitMapOk mv cv (lm.set rx.toNat 1#8) (tmp.set nsz rx) (nsz + 1) := by
  rcases h with ⟨hlm, htmp, hcv, hnsz, hlt, hnd, hmap⟩
  have hrx1 : (rx ^^^ 1#32).toNat = rx.toNat ^^^ 1 := bv32_xor1_toNat rx
  have hrx1_lt : rx.toNat ^^^ 1 < 2 * cv := els_xor1_lt hrx_lt
  have hnot_var : rx.toNat / 2 ∉ (tmp.take nsz).map (fun x => x.toNat / 2) := by
    intro hmem
    rw [List.mem_map] at hmem; obtain ⟨x, hx, hxv⟩ := hmem
    rw [List.mem_iff_getElem] at hx; obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j < nsz := by simp only [List.length_take] at hj; omega
    rw [List.getElem_take] at hxv
    have hx_eq : (tmp[j]?.getD 0#32).toNat = (tmp[j]'(by omega)).toNat := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hcases : (tmp[j]?.getD 0#32).toNat = rx.toNat ∨
        (tmp[j]?.getD 0#32).toNat = rx.toNat ^^^ 1 := by
      rw [show rx.toNat ^^^ 1 = litNeg rx.toNat from rfl, litNeg_eq]; split <;> omega
    rcases hcases with he | he
    · have hl := hmap rx.toNat (by omega)
      rw [decide_eq_true ⟨j, hj', he⟩] at hl; simp only [ite_true] at hl; rw [h0] at hl; cases hl
    · have hl := hmap (rx.toNat ^^^ 1) (by omega)
      rw [decide_eq_true ⟨j, hj', he⟩] at hl; simp only [ite_true] at hl
      rw [← hrx1, h1] at hl; cases hl
  have hlen_take : ((tmp.take nsz).map fun x => x.toNat / 2).length = nsz := by
    simp [List.length_take]; omega
  have hpig : nsz + 1 ≤ cv := by
    have hnd' := List.nodup_cons.mpr ⟨hnot_var, hnd⟩
    have hl : (rx.toNat / 2 :: (tmp.take nsz).map fun x => x.toNat / 2).length ≤ cv :=
      els_nodup_subset_length hnd' fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hm
        · omega
        · rw [List.mem_map] at hm; obtain ⟨x, hx, rfl⟩ := hm
          rw [List.mem_iff_getElem] at hx; obtain ⟨j, hj, rfl⟩ := hx
          have hj' : j < nsz := by simp only [List.length_take] at hj; omega
          rw [List.getElem_take]; have := hlt j hj'
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at this; omega
    simp only [List.length_cons, hlen_take] at hl; exact hl
  refine ⟨by omega, by simp [hlm], by simp [htmp], hcv, hpig, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjn : j = nsz
    · subst hjn; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hrx_lt
    · rw [List.getElem?_set_ne (Ne.symm hjn)]; exact hlt j (by omega)
  · rw [els_list_take_set_succ tmp (by omega) rx, List.map_append, List.map_singleton,
      List.nodup_append]
    refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; rintro rfl; exact hnot_var ha
  · intro l hl
    by_cases hlx : l = rx.toNat
    · subst hlx
      rw [List.getElem?_set_self (by omega), Option.getD_some,
        decide_eq_true ⟨nsz, by omega, by rw [List.getElem?_set_self (by omega), Option.getD_some]⟩]
      rfl
    · rw [List.getElem?_set_ne (Ne.symm hlx), hmap l hl]
      have hmem_iff : (∃ j < nsz + 1, ((tmp.set nsz rx)[j]?.getD 0#32).toNat = l) ↔
          (∃ j < nsz, (tmp[j]?.getD 0#32).toNat = l) := by
        constructor
        · rintro ⟨j, hj, hje⟩
          by_cases hjn : j = nsz
          · subst hjn; rw [List.getElem?_set_self (by omega), Option.getD_some] at hje
            exact absurd hje.symm hlx
          · rw [List.getElem?_set_ne (Ne.symm hjn)] at hje; exact ⟨j, by omega, hje⟩
        · rintro ⟨j, hj, hje⟩
          exact ⟨j, by omega, by rw [List.getElem?_set_ne (by omega)]; exact hje⟩
      by_cases hex : ∃ j < nsz, (tmp[j]?.getD 0#32).toNat = l
      · rw [decide_eq_true hex, decide_eq_true (hmem_iff.mpr hex)]
      · rw [decide_eq_false hex, decide_eq_false (fun h' => hex (hmem_iff.mp h'))]

private abbrev ElsL2Cov (F_cur : List (List Nat)) (ar tmp : List (BitVec 32))
    (cr : BitVec 32) (k nsz : Nat) : Prop :=
  ∀ i < k, let x := (ar[cr.toNat + 3 + i]?.getD 0#32).toNat
    ∃ j < nsz, LitEquiv (cnfOfClauses F_cur) x (tmp[j]?.getD 0#32).toNat

private theorem elsAr_cov_push {F_cur : List (List Nat)} {ar tmpL : List (BitVec 32)}
    {cr kL nszL rx : BitVec 32} (har : cr.toNat + 3 + kL.toNat < ar.length)
    (htmp : nszL.toNat < tmpL.length)
    (heqv : LitEquiv (cnfOfClauses F_cur) (ar[cr.toNat + 3 + kL.toNat]'har).toNat rx.toNat)
    (hcov : ElsL2Cov F_cur ar tmpL cr kL.toNat nszL.toNat) :
    ElsL2Cov F_cur ar (tmpL.set nszL.toNat rx) cr (kL.toNat + 1) (nszL.toNat + 1) := by
  intro i hi
  by_cases hik : i = kL.toNat
  · subst hik; refine ⟨nszL.toNat, by omega, ?_⟩
    rw [List.getElem?_set_self htmp, Option.getD_some, List.getElem?_eq_getElem har,
      Option.getD_some]; exact heqv
  · obtain ⟨j, hj, hje⟩ := hcov i (by omega)
    exact ⟨j, by omega, by rw [List.getElem?_set_ne (by omega)]; exact hje⟩

private theorem elsAr_cov_dup {mv cv : Nat} {F_cur : List (List Nat)} {ar tmpL : List (BitVec 32)}
    {lmL : List (BitVec 8)} {cr kL nszL rx : BitVec 32}
    (hmap : ElsLitMapOk mv cv lmL tmpL nszL.toNat)
    (har : cr.toNat + 3 + kL.toNat < ar.length) (hrx_lt : rx.toNat < 2 * cv)
    (h0_nz : lmL[rx.toNat]?.getD 0#8 ≠ 0#8)
    (heqv : LitEquiv (cnfOfClauses F_cur) (ar[cr.toNat + 3 + kL.toNat]'har).toNat rx.toNat)
    (hcov : ElsL2Cov F_cur ar tmpL cr kL.toNat nszL.toNat) :
    ElsL2Cov F_cur ar tmpL cr (kL.toNat + 1) nszL.toNat := by
  intro i hi
  by_cases hik : i = kL.toNat
  · subst hik; have hml := hmap.map rx.toNat (by have := hmap.cv_le; omega)
    by_cases hex : ∃ j < nszL.toNat, (tmpL[j]?.getD 0#32).toNat = rx.toNat
    · obtain ⟨j, hj, hje⟩ := hex
      exact ⟨j, hj, by rw [hje, List.getElem?_eq_getElem har, Option.getD_some]; exact heqv⟩
    · exfalso; rw [decide_eq_false hex] at hml; exact h0_nz hml
  · exact hcov i (by omega)

private theorem elsAr_loop4_step_ok {mv cv : Nat} {lm2 lm3 : List (BitVec 8)}
    {tmp2 : List (BitVec 32)} {nsz2 k3 : BitVec 32}
    (hmap2 : ElsLitMapOk mv cv lm2 tmp2 nsz2.toNat) (hk3 : k3.toNat < nsz2.toNat)
    (hlm3 : lm3.length = 2 * mv)
    (hmap3 : ∀ l < 2 * mv, lm3[l]?.getD 0#8 =
      if decide (∃ j < nsz2.toNat, k3.toNat ≤ j ∧ (tmp2[j]?.getD 0#32).toNat = l) then
        1#8 else 0#8) :
    let tk := (tmp2[k3.toNat]'(by
      have := hmap2.nsz_le; have := hmap2.cv_le; have := hmap2.tmp_len; omega)).toNat
    ∀ l < 2 * mv, (lm3.set tk 0#8)[l]?.getD 0#8 =
      if decide (∃ j < nsz2.toNat, k3.toNat + 1 ≤ j ∧ (tmp2[j]?.getD 0#32).toNat = l) then
        1#8 else 0#8 := by
  intro tk l hl
  have hnsz_le := hmap2.nsz_le; have hcv_le := hmap2.cv_le; have htl := hmap2.tmp_len
  have htk_lt : tk < 2 * cv := by
    dsimp only [tk]; have := hmap2.tmp_lt k3.toNat hk3
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
  have hnd_t := els_nodup_of_map_div2 hmap2.nodup
  have hinj : ∀ j, k3.toNat + 1 ≤ j → j < nsz2.toNat → (tmp2[j]?.getD 0#32).toNat ≠ tk := by
    intro j hj1 hj2 heq
    have hlen_tk : (tmp2.take nsz2.toNat).length = nsz2.toNat := List.length_take_of_le (by omega)
    have hne_get := els_nodup_getElem_ne hnd_t
      (by rw [List.length_map, hlen_tk]; exact hk3)
      (by rw [List.length_map, hlen_tk]; exact hj2) (by omega)
    simp only [List.getElem_map, List.getElem_take] at hne_get
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at heq
    exact hne_get heq.symm
  by_cases hlt_tk : l = tk
  · rw [hlt_tk, List.getElem?_set_self (by rw [hlm3]; omega), Option.getD_some,
      decide_eq_false (by rintro ⟨j, hj2, hj1, hjeq⟩; exact hinj j hj1 hj2 hjeq)]; rfl
  · rw [List.getElem?_set_ne (Ne.symm hlt_tk), hmap3 l hl]
    have hex_iff : (∃ j < nsz2.toNat, k3.toNat + 1 ≤ j ∧ (tmp2[j]?.getD 0#32).toNat = l) ↔
        (∃ j < nsz2.toNat, k3.toNat ≤ j ∧ (tmp2[j]?.getD 0#32).toNat = l) := by
      constructor
      · rintro ⟨j, h2, h1, h3⟩; exact ⟨j, h2, by omega, h3⟩
      · rintro ⟨j, h2, h1, h3⟩
        by_cases hjk : j = k3.toNat
        · subst hjk; exfalso; apply hlt_tk
          rw [← h3, List.getElem?_eq_getElem (by omega), Option.getD_some]
        · exact ⟨j, h2, by omega, h3⟩
    by_cases hex : ∃ j < nsz2.toNat, k3.toNat ≤ j ∧ (tmp2[j]?.getD 0#32).toNat = l
    · rw [decide_eq_true hex, decide_eq_true (hex_iff.mpr hex)]
    · rw [decide_eq_false hex, decide_eq_false (fun h => hex (hex_iff.mp h))]

private theorem elsAr_hent_tmp {mv cv : Nat} {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {lm2 : List (BitVec 8)} {tmp2 : List (BitVec 32)} {cr sz32 nsz2 : BitVec 32}
    (hsz_c : arenaClauseSize ar cr.toNat = sz32.toNat)
    (hsz_ar_bd : cr.toNat + 3 + sz32.toNat ≤ ar.length)
    (hent_cr : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar cr.toNat)))
    (hmap2 : ElsLitMapOk mv cv lm2 tmp2 nsz2.toNat)
    (hcov : ElsL2Cov F_cur ar tmp2 cr sz32.toNat nsz2.toNat) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((tmp2.take nsz2.toNat).map BitVec.toNat)) := by
  refine els_entails_clause_subst (cs := arenaClauseLits ar cr.toNat) ?_ hent_cr
  intro lit hl
  rw [arenaClauseLits_mem_iff (by rw [hsz_c]; exact hsz_ar_bd)] at hl
  obtain ⟨i, hi, hig⟩ := hl; have hi' : i < sz32.toNat := by rwa [hsz_c] at hi
  obtain ⟨j, hj, heqv⟩ := hcov i hi'
  have htmp2_l := hmap2.tmp_len; have hnsz2_l := hmap2.nsz_le; have hcv_l := hmap2.cv_le
  refine ⟨(tmp2[j]?.getD 0#32).toNat, ?_, ?_⟩
  · rw [List.mem_map]
    refine ⟨tmp2[j]'(by omega), List.mem_iff_getElem.mpr
      ⟨j, by simp only [List.length_take]; omega, by rw [List.getElem_take]⟩,
      by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]⟩
  · rw [← hig]; exact heqv

private theorem elsAr_lits_props {mv cv : Nat} {lm2 : List (BitVec 8)}
    {tmp2 ar5 : List (BitVec 32)} {cr nsz2 : BitVec 32}
    (hmap2 : ElsLitMapOk mv cv lm2 tmp2 nsz2.toNat)
    (hbd : cr.toNat + 3 + nsz2.toNat ≤ ar5.length)
    (hsz5 : ar5[cr.toNat + 2]? = some nsz2)
    (hl5 : ∀ j < nsz2.toNat, ar5[cr.toNat + 3 + j]? = tmp2[j]?) :
    arenaClauseLits ar5 cr.toNat = (tmp2.take nsz2.toNat).map BitVec.toNat ∧
    (∀ l ∈ arenaClauseLits ar5 cr.toNat, l < 2 * cv) ∧
    ((arenaClauseLits ar5 cr.toNat).map (· / 2)).Nodup := by
  have htl := hmap2.tmp_len; have hnl := hmap2.nsz_le; have hcl := hmap2.cv_le
  have heq : arenaClauseLits ar5 cr.toNat = (tmp2.take nsz2.toNat).map BitVec.toNat := by
    unfold arenaClauseLits arenaClauseSize
    rw [hsz5, Option.getD_some,
      show nsz2.toNat = (tmp2.take nsz2.toNat).length by rw [List.length_take_of_le (by omega)]]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_drop]; omega
    · intro j hj1 _; simp only [List.length_map, List.length_take] at hj1
      have hj : j < nsz2.toNat := by omega
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
      have hq := hl5 j hj
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hq
      exact congrArg BitVec.toNat (Option.some.inj hq)
  refine ⟨heq, fun l hl => ?_, by rw [heq, List.map_map]; exact hmap2.nodup⟩
  rw [heq, List.mem_iff_getElem] at hl; obtain ⟨j, hj, rfl⟩ := hl
  have hj' : j < nsz2.toNat := by simp only [List.length_map, List.length_take] at hj; omega
  simp only [List.getElem_map, List.getElem_take]
  have := hmap2.tmp_lt j hj'
  rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at this

private theorem elsAr_shrink_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 vsC : ArrVals} {lm2 : List (BitVec 8)} {tmp2 ar4 : List (BitVec 32)}
    {cr sz32 nsz2 : BitVec 32}
    (stC : ElsState sweepElsArArrs F0 F_cur h0 vs0 h0 vsC)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vsC.arena h0.arena_len.toNat)
    (hng_cr : arenaClauseGarb vsC.arena cr.toNat = false)
    (hcr_bd : cr.toNat < vsC.arena.length) (har4 : ar4.length = h0.arena_cap.toNat)
    (hsz_def : arenaClauseSize vsC.arena cr.toNat = sz32.toNat)
    (h3n : 3 ≤ nsz2.toNat) (hlt_sz : nsz2.toNat < sz32.toNat)
    (hout4 : ∀ i, i < cr.toNat + 3 ∨ cr.toNat + 3 + nsz2.toNat ≤ i →
      ar4[i]? = vsC.arena[i]?)
    (htmp_cp : ∀ j < nsz2.toNat, ar4[cr.toNat + 3 + j]? = tmp2[j]?)
    (hmap2 : ElsLitMapOk h0.max_vars.toNat h0.cur_vars.toNat lm2 tmp2 nsz2.toNat)
    (hhent4 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((tmp2.take nsz2.toNat).map BitVec.toNat))) :
    let arBase := (ar4.set (cr.toNat + 2) nsz2).set (cr.toNat + 1) 2#32
    let ar0 := (arBase.set cr.toNat (arenaHdr vsC.arena cr.toNat ||| 0x00800000#32)).set
      (cr.toNat + 3 + sz32.toNat - 1) 0xFFFFFFFF#32
    ((vsC.arena[cr.toNat]'hcr_bd &&& 0x00800000#32) = 0#32 →
      ElsState sweepElsArArrs F0 F_cur h0 vs0 h0 { vsC with arena := ar0 } ∧
      arenaClauseRefs ar0 h0.arena_len.toNat = arenaClauseRefs vsC.arena h0.arena_len.toNat) ∧
    ((vsC.arena[cr.toNat]'hcr_bd &&& 0x00800000#32) ≠ 0#32 →
      ElsState sweepElsArArrs F0 F_cur h0 vs0 h0 { vsC with arena := arBase } ∧
      arenaClauseRefs arBase h0.arena_len.toNat =
        arenaClauseRefs vsC.arena h0.arena_len.toNat) := by
  intro arBase ar0
  have har_len : vsC.arena.length = h0.arena_cap.toNat := stC.lens .arena (by decide)
  have hal : h0.arena_len.toNat ≤ vsC.arena.length := by
    have := stC.bounds.dense.arena_len_le; omega
  have hwf := stC.inv.witness.arena.refs_wf cr.toNat hcr_ref
  have hsz_bd : cr.toNat + 3 + sz32.toNat ≤ vsC.arena.length := by
    have := hwf.2.2.1; have := hwf.2.2.2.1; omega
  have hmv_lt := stC.bounds.dense.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := stC.bounds.dense.cur_vars_le
  have hlit_ne_sent : ∀ i, cr.toNat + 3 + nsz2.toNat ≤ i → i < cr.toNat + 3 + sz32.toNat →
      vsC.arena[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
    intro i hi1 hi2 heq
    have hlt_i : i < vsC.arena.length := by omega
    rw [List.getElem?_eq_getElem hlt_i, Option.getD_some] at heq
    have hmem : (vsC.arena[i]'hlt_i).toNat ∈ arenaClauseLits vsC.arena cr.toNat := by
      rw [arenaClauseLits_mem_iff (by omega)]
      refine ⟨i - (cr.toNat + 3), by omega, ?_⟩
      rw [show cr.toNat + 3 + (i - (cr.toNat + 3)) = i by omega,
        List.getElem?_eq_getElem hlt_i, Option.getD_some]
    have hlt_l := stC.inv.witness.arena.lits_lt cr.toNat hcr_ref hng_cr _ hmem
    rw [heq] at hlt_l
    have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
    omega
  have hhdr_eq : arenaHdr vsC.arena cr.toNat = vsC.arena[cr.toNat]'hcr_bd := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_bd, Option.getD_some]
  have hszB : arBase[cr.toNat + 2]? = some nsz2 := by
    dsimp only [arBase]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  have hlB : ∀ j < nsz2.toNat, arBase[cr.toNat + 3 + j]? = tmp2[j]? := fun j hj => by
    dsimp only [arBase]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact htmp_cp j hj
  have hlenB : arBase.length = vsC.arena.length := by simp [arBase, har4, har_len]
  have hnsz_of : BitVec.ofNat 32 nsz2.toNat = nsz2 := by simp
  constructor
  · intro hsh0
    have hsh0' : (arenaHdr vsC.arena cr.toNat &&& 0x00800000#32) = 0#32 := hhdr_eq.symm ▸ hsh0
    have hsz0 : ar0[cr.toNat + 2]? = some nsz2 := by
      dsimp only [ar0]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hszB]
    have hl0 : ∀ j < nsz2.toNat, ar0[cr.toNat + 3 + j]? = tmp2[j]? := fun j hj => by
      dsimp only [ar0]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hlB j hj
    have hlen0 : ar0.length = vsC.arena.length := by simp [ar0, hlenB]
    obtain ⟨heq0, hlt0, hnd0⟩ := elsAr_lits_props hmap2 (by omega) hsz0 hl0
    obtain ⟨ha0, hnd_all0, hrefs0⟩ := arenaClausesInv_shrink hal hlen0 stC.inv.witness.arena
      stC.inv.arena_nodup hcr_ref h3n (by omega)
      (by dsimp only [ar0]; rw [ite_eq_left hsh0', List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by rw [hlenB]; omega)])
      (by rw [hnsz_of]; exact hsz0)
      (fun _ => ⟨by
          dsimp only [ar0]; rw [hsz_def]; exact List.getElem?_set_self (by simp [hlenB]; omega),
        fun i hi1 hi2 => by
          dsimp only [ar0, arBase]; rw [hsz_def] at hi2
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            hout4 i (Or.inr hi1)]
          exact hlit_ne_sent i hi1 (by omega)⟩)
      (fun h => absurd hsh0' h)
      (fun i hi => by
        rw [hsz_def] at hi; dsimp only [ar0, arBase]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact hi.elim (fun h => hout4 i (Or.inl (by omega))) (fun h => hout4 i (Or.inr (by omega))))
      hlt0 hnd0 (heq0.symm ▸ hhent4)
    have hsrch0 := arenaLargeSrchOk_disj_upd stC.inv.witness.arena hcr_ref stC.inv.witness.srch_ok
      hrefs0
      (fun i hi => by
        rw [hsz_def] at hi; dsimp only [ar0, arBase]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact hi.elim (fun h => hout4 i (Or.inl (by omega))) (fun h => hout4 i (Or.inr (by omega))))
      (fun _ => by
        have h1 : ar0[cr.toNat + 1]? = some 2#32 := by
          dsimp only [ar0, arBase]
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_self (by simp; omega)]
        rw [h1, hsz0]; refine ⟨by decide, by simp only [Option.getD_some]; exact h3n⟩)
    exact ⟨elsState_update_arena stC (by decide) (hlen0.trans har_len) ha0 hnd_all0 hrefs0 hsrch0,
      hrefs0⟩
  · intro hsh1
    have hsh1' : (arenaHdr vsC.arena cr.toNat &&& 0x00800000#32) ≠ 0#32 := hhdr_eq.symm ▸ hsh1
    obtain ⟨heqB, hltB, hndB⟩ := elsAr_lits_props hmap2 (by omega) hszB hlB
    obtain ⟨haB, hnd_allB, hrefsB⟩ := arenaClausesInv_shrink hal hlenB stC.inv.witness.arena
      stC.inv.arena_nodup hcr_ref h3n (by omega)
      (by dsimp only [arBase]
          rw [ite_eq_right hsh1', List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            hout4 cr.toNat (Or.inl (by omega)), hhdr_eq, List.getElem?_eq_getElem hcr_bd])
      (by rw [hnsz_of]; exact hszB)
      (fun h => absurd h hsh1')
      (fun _ i hi1 hi2 => by
        dsimp only [arBase]; rw [hsz_def] at hi2
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hout4 i (Or.inr hi1)]
        exact hlit_ne_sent i hi1 hi2)
      (fun i hi => by
        rw [hsz_def] at hi; dsimp only [arBase]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact hi.elim (fun h => hout4 i (Or.inl (by omega))) (fun h => hout4 i (Or.inr (by omega))))
      hltB hndB (heqB.symm ▸ hhent4)
    have hsrchB := arenaLargeSrchOk_disj_upd stC.inv.witness.arena hcr_ref stC.inv.witness.srch_ok
      hrefsB
      (fun i hi => by
        rw [hsz_def] at hi; dsimp only [arBase]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact hi.elim (fun h => hout4 i (Or.inl (by omega))) (fun h => hout4 i (Or.inr (by omega))))
      (fun _ => by
        have h1 : arBase[cr.toNat + 1]? = some 2#32 := by
          dsimp only [arBase]; rw [List.getElem?_set_self (by simp [har4]; omega)]
        rw [h1, hszB]; refine ⟨by decide, by simp only [Option.getD_some]; exact h3n⟩)
    exact ⟨elsState_update_arena stC (by decide) (hlenB.trans har_len) haB hnd_allB hrefsB hsrchB,
      hrefsB⟩

private theorem elsAr_same_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 vsC : ArrVals} {lm2 : List (BitVec 8)} {tmp2 ar4 : List (BitVec 32)}
    {cr sz32 nsz2 : BitVec 32}
    (stC : ElsState sweepElsArArrs F0 F_cur h0 vs0 h0 vsC)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vsC.arena h0.arena_len.toNat)
    (har4 : ar4.length = h0.arena_cap.toNat)
    (hsz_def : arenaClauseSize vsC.arena cr.toNat = sz32.toNat) (hnsz_eq : nsz2.toNat = sz32.toNat)
    (hout4 : ∀ i, i < cr.toNat + 3 ∨ cr.toNat + 3 + nsz2.toNat ≤ i →
      ar4[i]? = vsC.arena[i]?)
    (htmp_cp : ∀ j < nsz2.toNat, ar4[cr.toNat + 3 + j]? = tmp2[j]?)
    (hmap2 : ElsLitMapOk h0.max_vars.toNat h0.cur_vars.toNat lm2 tmp2 nsz2.toNat)
    (hhent4 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((tmp2.take nsz2.toNat).map BitVec.toNat))) :
    ElsState sweepElsArArrs F0 F_cur h0 vs0 h0 { vsC with arena := ar4 } ∧
    arenaClauseRefs ar4 h0.arena_len.toNat = arenaClauseRefs vsC.arena h0.arena_len.toNat := by
  have har_len : vsC.arena.length = h0.arena_cap.toNat := stC.lens .arena (by decide)
  have hal : h0.arena_len.toNat ≤ vsC.arena.length := by
    have := stC.bounds.dense.arena_len_le; omega
  have hwf := stC.inv.witness.arena.refs_wf cr.toNat hcr_ref
  have hsz_bd : cr.toNat + 3 + sz32.toNat ≤ vsC.arena.length := by
    have := hwf.2.2.1; have := hwf.2.2.2.1; omega
  have hsz4 : ar4[cr.toNat + 2]? = some nsz2 := by
    rw [hout4 (cr.toNat + 2) (Or.inl (by omega))]
    unfold arenaClauseSize at hsz_def
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hsz_def
    rw [List.getElem?_eq_getElem (by omega)]; congr 1
    exact BitVec.eq_of_toNat_eq (hsz_def.trans hnsz_eq.symm)
  obtain ⟨heq4, hlt4, hnd4⟩ := elsAr_lits_props hmap2 (by omega) hsz4 htmp_cp
  obtain ⟨ha4, hnd_all4, hrefs4⟩ := arenaClausesInv_replaceSameLen hal (har4.trans har_len.symm)
    stC.inv.witness.arena stC.inv.arena_nodup hcr_ref
    (fun i hi => by rw [hsz_def, ← hnsz_eq] at hi; exact hout4 i hi) hlt4 hnd4 (heq4.symm ▸ hhent4)
  have hsrch4 := arenaLargeSrchOk_disj_upd stC.inv.witness.arena hcr_ref stC.inv.witness.srch_ok
    hrefs4
    (fun i hi => by
      rw [hsz_def] at hi
      exact hi.elim (fun h => hout4 i (Or.inl (by omega))) (fun h => hout4 i (Or.inr (by omega))))
    (fun hng => by
      rw [hout4 cr.toNat (Or.inl (by omega))] at hng
      rw [hout4 (cr.toNat + 1) (Or.inl (by omega)), hout4 (cr.toNat + 2) (Or.inl (by omega))]
      exact stC.inv.witness.srch_ok cr.toNat hcr_ref hng)
  exact ⟨elsState_update_arena stC (by decide) har4 ha4 hnd_all4 hrefs4 hsrch4, hrefs4⟩

private theorem elsAr_ret {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hR : FullHdr} {vs0 vsR : ArrVals} {R : Mem 64 → Prop} {mR : Mem 64}
    {Q : Post [.bool]} {ok : Bool}
    (st : ElsState sweepElsArArrs F0 F_cur h0 vs0 hR vsR)
    (hf : ok = false → F0.Unsat ∧ hR.inconsistent ≠ 0#64)
    (hmR : (Eq (hR.At hp) ⋆ ArrSet hR sweepElsArArrs vsR ⋆ R) mR)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel →
      SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepElsArArrs vs' →
      (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs0 a) →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    Q (ok, ()) mR :=
  hQ ok hR vsR mR st.frame st.cur_vars st.fuel st.bounds st.inv st.lens st.unowned st.refs st.repr
    hf hmR

private theorem elsAr_take1_map : ∀ (xs : List (BitVec 32)) (h : 0 < xs.length),
    (xs.take 1).map BitVec.toNat = [(xs[0]'h).toNat]
  | _ :: _, _ => rfl

private theorem elsAr_take2_map : ∀ (xs : List (BitVec 32)) (h : 1 < xs.length),
    (xs.take 2).map BitVec.toNat = [(xs[0]'(by omega)).toNat, (xs[1]'h).toNat]
  | _ :: _ :: _, _ => rfl

/-! ## 3. Factored Post-Clear Sub-Proofs (`elsAr_garb_wp`, `elsAr_rewrite_wp`) -/

private abbrev elA64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.add i64) (a, b, ())) k
private abbrev elS64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.sub i64) (a, b, ())) k
private abbrev elM64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.mul i64) (a, b, ())) k
private abbrev elZ32 (a : Arg Val i32) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (a, ())) k
private abbrev elSx (a : Arg Val i32) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.sext 32 64) (a, ())) k
private abbrev elA32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.add i32) (a, b, ())) k
private abbrev elO32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.or i32) (a, b, ())) k
private abbrev elN32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.and i32) (a, b, ())) k
private abbrev elC32 (op : CmpOp) (a b : Arg Val i32)
    (k : Tup Val [.bool] → Expr Val Cont [.bool]) :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp op i32 .bool (by decide), args := (a, b, ()) } k
private abbrev elC64 (op : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [.bool] → Expr Val Cont [.bool]) :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp op i64 .bool (by decide), args := (a, b, ()) } k

private abbrev elsArGarbAst (hp arPtr tmpPtr : BitVec 64) (cr hdr sz32 nsz2 : BitVec 32)
    (taut2 : Bool) : Expr Val Cont [.bool] :=
  elZ32 (Arg.var cr) fun p => elM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  elA64 (Arg.var arPtr) (Arg.var p.1) fun p => elO32 (Arg.var hdr) (Arg.imm 524288) fun p1 =>
  Expr.store (Arg.var p1.1) (Arg.var p.1)
    (elA64 (Arg.var hp) (Arg.imm 472) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
    elA64 (Arg.var ld) (Arg.imm 3) fun p => elZ32 (Arg.var sz32) fun p2 =>
    elA64 (Arg.var p.1) (Arg.var p2.1) fun p => elA64 (Arg.var hp) (Arg.imm 472) fun p3 =>
    Expr.store (Arg.var p.1) (Arg.var p3.1)
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.ret (Arg.imm true, ())) Blocks.nil) fun Js =>
          Expr.jnz (Arg.var taut2) (Expr.jump Js.1 ())
            (elC32 .eq (Arg.var nsz2) (Arg.imm 2) fun p =>
            Expr.jnz (Arg.var p.1)
              (elSx (Arg.imm 0) fun p => elM64 (Arg.var p.1) (Arg.imm 4) fun p =>
              elA64 (Arg.var tmpPtr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun ld =>
              elSx (Arg.imm 1) fun p => elM64 (Arg.var p.1) (Arg.imm 4) fun p =>
              elA64 (Arg.var tmpPtr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun ld1 =>
              Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
                (Arg.var hp, Arg.var ld, Arg.var ld1, ()) fun p =>
              elC64 .eq (Arg.var p.1) (Arg.imm 20) fun p1 =>
              Expr.jnz (Arg.var p1.1) (Expr.ret (Arg.imm false, ()))
                (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                  Expr.jump Js.1 ()) Blocks.nil) fun Js =>
                elC64 .eq (Arg.var p.1) (Arg.imm 2) fun p =>
                Expr.jnz (Arg.var p.1)
                  (elA64 (Arg.var hp) (Arg.imm 760) fun p =>
                  Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1) (Expr.jump Js.1 ()))
                  (Expr.jump Js.1 ())))
              (Expr.jump Js.1 ()))) Blocks.nil) fun Js =>
        Expr.jnz (Arg.var taut2) (Expr.jump Js.1 ())
          (elC32 .eq (Arg.var nsz2) (Arg.imm 1) fun p =>
          Expr.jnz (Arg.var p.1)
            (elSx (Arg.imm 0) fun p => elM64 (Arg.var p.1) (Arg.imm 4) fun p =>
            elA64 (Arg.var tmpPtr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun ld =>
            Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
              (Arg.var hp, Arg.var ld, ()) fun p =>
            Expr.jnz (Arg.var p.1) (Expr.jump Js.1 ()) (Expr.ret (Arg.imm false, ())))
            (Expr.jump Js.1 ()))) Blocks.nil) fun Js =>
      Expr.jnz (Arg.var taut2) (Expr.jump Js.1 ())
        (elC32 .eq (Arg.var nsz2) (Arg.imm 0) fun p =>
        Expr.jnz (Arg.var p.1)
          (elA64 (Arg.var hp) (Arg.imm 1024) fun p =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1) (Expr.ret (Arg.imm false, ())))
          (Expr.jump Js.1 ()))))

private abbrev elsArRewriteAst (hp arPtr tmpPtr : BitVec 64) (cr rl hdr sz32 nsz2 : BitVec 32)
    (has_rl : Bool) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
    elC32 .ult (Arg.var p.1) (Arg.var nsz2) fun p1 =>
    Expr.jnz (Arg.var p1.1)
      (elZ32 (Arg.var cr) fun p2 => elA64 (Arg.var p2.1) (Arg.imm 3) fun p3 =>
      elZ32 (Arg.var p.1) fun p4 => elA64 (Arg.var p3.1) (Arg.var p4.1) fun p5 =>
      elM64 (Arg.var p5.1) (Arg.imm 4) fun p6 => elA64 (Arg.var arPtr) (Arg.var p6.1) fun p7 =>
      elZ32 (Arg.var p.1) fun p8 => elM64 (Arg.var p8.1) (Arg.imm 4) fun p9 =>
      elA64 (Arg.var tmpPtr) (Arg.var p9.1) fun p10 => Expr.load i32 (Arg.var p10.1) fun ld =>
      Expr.store (Arg.var ld) (Arg.var p7.1)
        (elA32 (Arg.var p.1) (Arg.imm 1) fun p => Expr.jump Js.1 (Arg.var p.1, ())))
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          Expr.ret (Arg.imm true, ())) Blocks.nil) fun Js =>
        Expr.jnz (Arg.var has_rl) (Expr.jump Js.1 ())
          (elN32 (Arg.var nsz2) (Arg.imm 2147483647) fun p =>
          Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
            (Arg.var hp, Arg.var rl, Arg.var p.1, Arg.var cr, Arg.imm 2, ()) fun p =>
          Expr.jnz (Arg.var p.1) (Expr.jump Js.1 ())
            (elA64 (Arg.var hp) (Arg.imm 760) fun p =>
            Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1) (Expr.jump Js.1 ()))))
        Blocks.nil) fun Js =>
      elC32 .ult (Arg.var nsz2) (Arg.var sz32) fun p =>
      Expr.jnz (Arg.var p.1)
        (elZ32 (Arg.var cr) fun p => elA64 (Arg.var p.1) (Arg.imm 2) fun p =>
        elM64 (Arg.var p.1) (Arg.imm 4) fun p => elA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
        Expr.store (t := i32) (Arg.var nsz2) (Arg.var p.1)
          (elZ32 (Arg.var cr) fun p => elA64 (Arg.var p.1) (Arg.imm 1) fun p =>
          elM64 (Arg.var p.1) (Arg.imm 4) fun p => elA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
          Expr.store (t := i32) (Arg.imm 2) (Arg.var p.1)
            (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              Expr.jump Js.1 ()) Blocks.nil) fun Js =>
            elN32 (Arg.var hdr) (Arg.imm 8388608) fun p =>
            elC32 .eq (Arg.var p.1) (Arg.imm 0) fun p =>
            Expr.jnz (Arg.var p.1)
              (elZ32 (Arg.var cr) fun p => elM64 (Arg.var p.1) (Arg.imm 4) fun p =>
              elA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
              elO32 (Arg.var hdr) (Arg.imm 8388608) fun p2 =>
              Expr.store (Arg.var p2.1) (Arg.var p.1)
                (elZ32 (Arg.var cr) fun p => elA64 (Arg.var p.1) (Arg.imm 3) fun p =>
                elZ32 (Arg.var sz32) fun p2 => elA64 (Arg.var p.1) (Arg.var p2.1) fun p =>
                elS64 (Arg.var p.1) (Arg.imm 1) fun p => elM64 (Arg.var p.1) (Arg.imm 4) fun p =>
                elA64 (Arg.var arPtr) (Arg.var p.1) fun p =>
                Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.1) (Expr.jump Js.1 ())))
              (Expr.jump Js.1 ()))))
        (Expr.jump Js.1 ()))) Blocks.nil) fun Js => Expr.jump Js.1 (Arg.imm 0, ())

private theorem elsAr_garb_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr}
    {vs0 : ArrVals} {lm2 lm3 : List (BitVec 8)} {tmp2 rp2 : List (BitVec 32)}
    {cr sz32 nsz2 : BitVec 32} {taut2 : Bool} {R : Mem 64 → Prop} {mg : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hcr_bd : cr.toNat < vs0.arena.length)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hmap2 : ElsLitMapOk h0.max_vars.toNat h0.cur_vars.toNat lm2 tmp2 nsz2.toNat)
    (stC : ElsState sweepElsArArrs F0 F_cur h0 vs0 h0
      { vs0 with repr := rp2, lit_mark := lm3, tmp_lits := tmp2 })
    (hent_tmp : taut2 = false →
      (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp2.take nsz2.toNat).map BitVec.toNat)))
    (hmg : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
      array (t := i8) h0.lit_mark lm3 ⋆ array (t := i32) h0.tmp_lits tmp2 ⋆
      array (t := i32) h0.repr rp2 ⋆ ArrSet h0 elsArRest vs0 ⋆ R) mg)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel →
      SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepElsArArrs vs' →
      (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs0 a) →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (elsArGarbAst hp h0.arena h0.tmp_lits cr (vs0.arena[cr.toNat]'hcr_bd) sz32 nsz2
      taut2) mg := by
  let vsC := { vs0 with repr := rp2, lit_mark := lm3, tmp_lits := tmp2 }
  let ag' := h0.arena_garbage + 3#64 + sz32.setWidth 64
  have hhd_eq : vs0.arena[cr.toNat]'hcr_bd = arenaHdr vsC.arena cr.toNat := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_bd, Option.getD_some]
  obtain ⟨stG, _⟩ := elsState_markGarb stC (by decide) hcr_ref ag'
  let hG := h0.set_arena_garbage ag'
  let arG := vs0.arena.set cr.toNat ((vs0.arena[cr.toNat]'hcr_bd) ||| 0x00080000#32)
  let vsG := { vsC with arena := arG }
  have hstG : ElsState sweepElsArArrs F0 F_cur h0 vs0 hG vsG := by
    simpa only [vsG, arG, hhd_eq] using stG
  have htl := hmap2.tmp_len; have hnl := hmap2.nsz_le; have hcv := hmap2.cv_le
  unfold elsArGarbAst
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ ar' ar'_h _ _ mg' hmg'
      have har'_eq : ar' = arG := by simpa only [arG] using ar'_h
      have hmgG : (Eq (hG.At hp) ⋆ array (t := i32) h0.arena arG ⋆
          array (t := i8) h0.lit_mark lm3 ⋆ array (t := i32) h0.tmp_lits tmp2 ⋆
          array (t := i32) h0.repr rp2 ⋆ ArrSet h0 elsArRest vs0 ⋆ R) mg' := by
        rw [← har'_eq]; simpa only [hG, ag', sep_assoc] using hmg'
      clear hmg'
      refine wp_join_state0 (α := Unit) (fun _ mU =>
        (Eq (hG.At hp) ⋆ array (t := i32) h0.arena arG ⋆ array (t := i8) h0.lit_mark lm3 ⋆
          array (t := i32) h0.tmp_lits tmp2 ⋆ array (t := i32) h0.repr rp2 ⋆
          ArrSet h0 elsArRest vs0 ⋆ R) mU) ?_ ?_
      · rintro _ ⟨⟩ mU hmU
        rw [Blocks.get_here]
        refine wp_join_state0 (α := FullHdr × ArrVals) (fun (hB, vsB) mB =>
          ElsState sweepElsArArrs F0 F_cur h0 vs0 hB vsB ∧ vsB.tmp_lits = tmp2 ∧
          (Eq (hB.At hp) ⋆ ArrSet hB sweepElsArArrs vsB ⋆ R) mB) ?_ ?_
        · rintro _ ⟨hB, vsB⟩ mB ⟨stB, htmpB, hmB⟩
          rw [Blocks.get_here]
          refine wp_join_state0 (α := FullHdr × ArrVals) (fun (hR, vsR) mR =>
            ElsState sweepElsArArrs F0 F_cur h0 vs0 hR vsR ∧
            (Eq (hR.At hp) ⋆ ArrSet hR sweepElsArArrs vsR ⋆ R) mR) ?_ ?_
          · rintro _ ⟨hR, vsR⟩ mR ⟨stR, hmR⟩
            rw [Blocks.get_here]
            sym => fsteps_nogrp; ftactic => exact elsAr_ret (ok := true) stR (by simp) hmR hQ
          · intro _ hJW
            sym =>
              fsteps_nogrp
              · ftactic => exact hJW (hB, vsB) mB ⟨stB, hmB⟩
              · ftactic =>
                  have htf : taut2 = false := by cases taut2 <;> first | rfl | contradiction
                  have hn2 : nsz2.toNat = 2 := by grind
                  have hent2 := hent_tmp htf; rw [hn2, elsAr_take2_map tmp2 (by omega)] at hent2
                  have hcfgB : h0.CfgEq hB := stB.frame.hdr.cfg
                  have hmB' := elsAr_unpack_mem hcfgB hmB
                  clear hmB
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine els_call_add_bin hAddBin sweepElsArArrs_nodup addBinArrs_sub_sweepElsAr
                        stB (by simpa only [htmpB] using hent2)
                        (elsAr_pack_mem hcfgB rfl hmB') fun rB hBn vsBn mBn stBn _ hr20 hmBn => ?_
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact elsAr_ret (ok := false) stBn (fun _ => hr20 (by grind)) hmBn hQ
                        · ftactic =>
                            refine wp_join_state0 (α := FullHdr × ArrVals) (fun (hR, vsR) mR =>
                              ElsState sweepElsArArrs F0 F_cur h0 vs0 hR vsR ∧
                              (Eq (hR.At hp) ⋆ ArrSet hR sweepElsArArrs vsR ⋆ R) mR) ?_ ?_
                            · rintro _ ⟨hR, vsR⟩ mR ⟨stR, hmR⟩
                              rw [Blocks.get_here]
                              sym => fsteps_nogrp; ftactic => exact hJW (hR, vsR) mR ⟨stR, hmR⟩
                            · intro _ hJ2
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine hJ2 (hBn.set_oom 1#64, vsBn) _
                                      ⟨elsState_set_oom stBn 1#64, ?_⟩
                                    rw [← ArrSet.congr_hdr (h := hBn) (h' := hBn.set_oom 1#64) rfl]
                                    simpa only [sep_assoc] using (by assumption :
                                      (Eq ((hBn.set_oom 1#64).toBytes.At hp) ⋆
                                        (ArrSet hBn sweepElsArArrs vsBn ⋆ R)) _)
                                · ftactic => exact hJ2 (hBn, vsBn) mBn ⟨stBn, hmBn⟩
              · ftactic => exact hJW (hB, vsB) mB ⟨stB, hmB⟩
        · intro _ hJ5
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ5 (hG, vsG) mU ⟨hstG, rfl, elsAr_pack_mem rfl rfl hmU⟩
            · ftactic =>
                have htf : taut2 = false := by cases taut2 <;> first | rfl | contradiction
                have hn1 : nsz2.toNat = 1 := by grind
                have hent1 := hent_tmp htf; rw [hn1, elsAr_take1_map tmp2 (by omega)] at hent1
                have htmp0_lt : (tmp2[0]'(by omega)).toNat < 2 * hG.cur_vars.toNat := by
                  have := hmap2.tmp_lt 0 (by omega)
                  rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine els_call_assign_unit hUnit sweepElsArArrs_nodup
                      assignUnitArrs_sub_sweepElsAr hstG htmp0_lt hent1
                      (elsAr_pack_mem rfl rfl hmU) fun okU hU vsU mUn stU htmpU _ hfail hmUn => ?_
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hJ5 (hU, vsU) mUn ⟨stU, htmpU, hmUn⟩
                      · ftactic =>
                          have hokf : okU = false := by cases okU <;> first | rfl | contradiction
                          exact elsAr_ret (ok := false) stU (fun _ => hfail hokf) hmUn hQ
            · ftactic => exact hJ5 (hG, vsG) mU ⟨hstG, rfl, elsAr_pack_mem rfl rfl hmU⟩
      · intro _ hJ4
        sym =>
          fsteps_nogrp
          · ftactic => exact hJ4 () mg' hmgG
          · ftactic =>
              have htf : taut2 = false := by cases taut2 <;> first | rfl | contradiction
              have hn0 : nsz2.toNat = 0 := by grind
              have hent0 := hent_tmp htf; rw [hn0, List.take_zero, List.map_nil] at hent0
              have huns := unsat_of_entails_nil hent0
              have stInc := elsState_set_inconsistent hstG huns
              refine elsAr_ret (ok := false) stInc
                (fun _ => ⟨hstG.inv.witness.ext_sound.2 huns, by
                  show (1#64 : BitVec 64) ≠ 0#64; decide⟩) ?_ hQ
              exact elsAr_pack_mem rfl rfl (by
                simpa only [sep_assoc] using (by assumption :
                  (Eq ((hG.set_inconsistent 1#64).toBytes.At hp) ⋆ _) _))
          · ftactic => exact hJ4 () mg' hmgG

private theorem elsAr_rewrite_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr}
    {vs0 : ArrVals} {lm2 lm3 : List (BitVec 8)} {tmp2 rp2 : List (BitVec 32)}
    {cr rl sz32 nsz2 : BitVec 32} {has_rl : Bool} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hcr_bd : cr.toNat < vs0.arena.length)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng_cr : arenaClauseGarb vs0.arena cr.toNat = false)
    (hsz_c : arenaClauseSize vs0.arena cr.toNat = sz32.toNat)
    (hsz_ar_bd : cr.toNat + 3 + sz32.toNat ≤ vs0.arena.length)
    (h3n : 3 ≤ nsz2.toNat) (hnsz_sz : nsz2.toNat ≤ sz32.toNat)
    (hsz_lt_dim : sz32.toNat < 2 ^ 31)
    (hcr_lt_dim : cr.toNat < 0x80000000) (hcr_ne : cr ≠ 0xFFFFFFFF#32)
    (hmap2 : ElsLitMapOk h0.max_vars.toNat h0.cur_vars.toNat lm2 tmp2 nsz2.toNat)
    (stC : ElsState sweepElsArArrs F0 F_cur h0 vs0 h0
      { vs0 with repr := rp2, lit_mark := lm3, tmp_lits := tmp2 })
    (hhent4 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((tmp2.take nsz2.toNat).map BitVec.toNat)))
    (hml : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
      array (t := i8) h0.lit_mark lm3 ⋆ array (t := i32) h0.tmp_lits tmp2 ⋆
      array (t := i32) h0.repr rp2 ⋆ ArrSet h0 elsArRest vs0 ⋆ R) ml)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel →
      SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepElsArArrs vs' →
      (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs0 a) →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (elsArRewriteAst hp h0.arena h0.tmp_lits cr rl (vs0.arena[cr.toNat]'hcr_bd) sz32 nsz2
      has_rl) ml := by
  let vsC := { vs0 with repr := rp2, lit_mark := lm3, tmp_lits := tmp2 }
  have har_len : vs0.arena.length = h0.arena_cap.toNat := stC.lens .arena (by decide)
  have htl := hmap2.tmp_len; have hnl := hmap2.nsz_le; have hcv := hmap2.cv_le
  unfold elsArRewriteAst
  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun s => s.1)
    (fun s => nsz2.toNat - s.1.toNat)
    (fun (k4, ar4) ml4 => k4.toNat ≤ nsz2.toNat ∧ ar4.length = h0.arena_cap.toNat ∧
      (∀ i, i < cr.toNat + 3 ∨ cr.toNat + 3 + k4.toNat ≤ i → ar4[i]? = vs0.arena[i]?) ∧
      (∀ j < k4.toNat, ar4[cr.toNat + 3 + j]? = tmp2[j]?) ∧
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar4 ⋆ array (t := i8) h0.lit_mark lm3 ⋆
        array (t := i32) h0.tmp_lits tmp2 ⋆ array (t := i32) h0.repr rp2 ⋆
        ArrSet h0 elsArRest vs0 ⋆ R) ml4) ?_ ?_
  · intro _ hL5
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hL5 (0#32, vs0.arena) ml
          ⟨Nat.zero_le _, har_len, fun _ _ => rfl, (fun _ hj => by cases hj), hml⟩
  · rintro _ ⟨k4, ar4⟩ ml4 ⟨hk4_le, har4_len, hout4, hcp4, hml4⟩ hL5
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk4_lt : k4.toNat < nsz2.toNat := by assumption
          have hk4_1 : (k4 + 1#32).toNat = k4.toNat + 1 := by grind
          rename_i ml4' ar4' ar4'_h _ hml4'
          have har4'_eq : ar4' = ar4.set (cr.toNat + 3 + k4.toNat) (tmp2[k4.toNat]'(by omega)) := by
            simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ar4'_h
          refine hL5 (k4 + 1#32, ar4') ml4' (by dsimp only; omega)
            ⟨by omega, by rw [har4'_eq, List.length_set]; exact har4_len, ?_, ?_,
             by simpa only [sep_assoc] using hml4'⟩
          · intro i hi
            rw [har4'_eq, List.getElem?_set_ne (by omega)]
            exact hout4 i (hi.imp id fun h => by rw [hk4_1] at h; omega)
          · intro j hj
            rw [har4'_eq]
            by_cases hjk : j = k4.toNat
            · subst hjk
              rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega)]
            · rw [List.getElem?_set_ne (by omega)]; exact hcp4 j (by omega)
      · ftactic =>
          have hk4_eq : k4.toNat = nsz2.toNat := by omega
          rw [hk4_eq] at hout4 hcp4
          refine wp_join_state0 (α := List (BitVec 32)) (fun ar5 m5 =>
            ElsState sweepElsArArrs F0 F_cur h0 vs0 h0 { vsC with arena := ar5 } ∧
            arenaClauseRefs ar5 h0.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
            (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar5 ⋆ array (t := i8) h0.lit_mark lm3 ⋆
              array (t := i32) h0.tmp_lits tmp2 ⋆ array (t := i32) h0.repr rp2 ⋆
              ArrSet h0 elsArRest vs0 ⋆ R) m5) ?_ ?_
          · intro _ ar5 m5 ⟨st5, hrefs5, hm5⟩
            rw [Blocks.get_here]
            refine wp_join_state0 (α := FullHdr × ArrVals) (fun (hR, vsR) mR =>
              ElsState sweepElsArArrs F0 F_cur h0 vs0 hR vsR ∧
              (Eq (hR.At hp) ⋆ ArrSet hR sweepElsArArrs vsR ⋆ R) mR) ?_ ?_
            · rintro _ ⟨hR, vsR⟩ mR ⟨stR, hmR⟩
              rw [Blocks.get_here]
              sym => fsteps_nogrp; ftactic => exact elsAr_ret (ok := true) stR (by simp) hmR hQ
            · intro _ hJW
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hJW (h0, { vsC with arena := ar5 }) m5
                      ⟨st5, elsAr_pack_mem rfl rfl hm5⟩
                · ftactic =>
                    refine els_call_push_watch_occ hPush st5 rfl h3n (by omega) hcr_lt_dim hcr_ne
                      (hrefs5 ▸ hcr_ref) (elsAr_pack_mem rfl rfl hm5) fun ok h' vs' m' st' hm' => ?_
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hJW (h', vs') m' ⟨st', hm'⟩
                      · ftactic =>
                          refine hJW (h'.set_oom 1#64, vs') _ ⟨elsState_set_oom st' 1#64, ?_⟩
                          rw [← ArrSet.congr_hdr (h := h') (h' := h'.set_oom 1#64) rfl]
                          simpa only [sep_assoc] using (by assumption :
                            (Eq ((h'.set_oom 1#64).toBytes.At hp) ⋆
                              (ArrSet h' sweepElsArArrs vs' ⋆ R)) _)
          · intro _ hJ5
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt_sz : nsz2.toNat < sz32.toNat := by assumption
                  obtain ⟨hsh0_ok, hsh1_ok⟩ := elsAr_shrink_ok stC hcr_ref hng_cr hcr_bd har4_len
                    hsz_c h3n hlt_sz hout4 hcp4 hmap2 hhent4
                  rename_i _ arA arA_h _ _ mlB arB arB_h _ hmlB
                  have harB_eq : arB = (ar4.set (cr.toNat + 2) nsz2).set (cr.toNat + 1) 2#32 := by
                    rw [arB_h, arA_h]
                  refine wp_join_state0 (α := List (BitVec 32)) (fun ar5 m5 =>
                    ElsState sweepElsArArrs F0 F_cur h0 vs0 h0 { vsC with arena := ar5 } ∧
                    arenaClauseRefs ar5 h0.arena_len.toNat =
                      arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
                    (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar5 ⋆
                      array (t := i8) h0.lit_mark lm3 ⋆ array (t := i32) h0.tmp_lits tmp2 ⋆
                      array (t := i32) h0.repr rp2 ⋆ ArrSet h0 elsArRest vs0 ⋆ R) m5) ?_ ?_
                  · intro _ ar5 m5 h5
                    rw [Blocks.get_here]
                    sym => fsteps_nogrp; ftactic => exact hJ5 ar5 m5 h5
                  · intro _ hJ6
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hsh0 : (vs0.arena[cr.toNat]'hcr_bd &&& 0x00800000#32) = 0#32 := by
                            simpa using (by assumption : (vs0.arena[cr.toNat] &&& 8388608) = 0)
                          obtain ⟨st5, hrefs5⟩ := hsh0_ok hsh0
                          rename_i _ arC arC_h _ _ mlD arD arD_h _ hmlD
                          have hhd_eq : vs0.arena[cr.toNat]'hcr_bd =
                              arenaHdr vsC.arena cr.toNat := by
                            unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_bd, Option.getD_some]
                          have harD_eq : arD = (((ar4.set (cr.toNat + 2) nsz2).set
                              (cr.toNat + 1) 2#32).set cr.toNat
                              (arenaHdr vsC.arena cr.toNat ||| 0x00800000#32)).set
                              (cr.toNat + 3 + sz32.toNat - 1) 0xFFFFFFFF#32 := by
                            rw [arD_h, arC_h, harB_eq, ← hhd_eq]
                            congr 1; grind
                          refine hJ6 _ mlD ⟨st5, hrefs5, ?_⟩
                          rw [← harD_eq]; simpa only [sep_assoc] using hmlD
                      · ftactic =>
                          have hsh1 : (vs0.arena[cr.toNat]'hcr_bd &&& 0x00800000#32) ≠ 0#32 := by
                            intro heq
                            exact (by assumption : ¬(vs0.arena[cr.toNat] &&& 8388608) = 0)
                              (by simpa using heq)
                          obtain ⟨st5, hrefs5⟩ := hsh1_ok hsh1
                          refine hJ6 _ mlB ⟨st5, hrefs5, ?_⟩
                          rw [← harB_eq]; simpa only [sep_assoc] using hmlB
              · ftactic =>
                  have hnsz_eq : nsz2.toNat = sz32.toNat := by omega
                  obtain ⟨st4, hrefs4⟩ := elsAr_same_ok stC hcr_ref har4_len hsz_c hnsz_eq hout4
                    hcp4 hmap2 hhent4
                  exact hJ5 ar4 ml4 ⟨st4, hrefs4, hml4⟩

/-! ## 4. `kissat_sweep_substitute_arena_wp` -/

/-- FrameCalc WP soundness proof for `kissat_sweep_substitute_arena`. -/
public theorem kissat_sweep_substitute_arena_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec) :
    ∀ args m Q X, sweepElsArSpec args m Q X →
      Func.wp Γ kissat_sweep_substitute_arena_body args m Q X := by
  rintro ⟨hp, cr, rl, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hinv0, hlen0, hcr_ref, hrl_lt, hrepr0, hm0, hQ⟩
  unfold Func.wp kissat_sweep_substitute_arena_body
  have hmv_lt := hb0.dense.max_vars_lt; have hac_lt := hb0.dense.arena_cap_lt
  have hwc_lt := hb0.dense.wcap_lt; unfold dimacsBound at hmv_lt hac_lt hwc_lt
  have hcv_le := hb0.dense.cur_vars_le; have hal_le := hb0.dense.arena_len_le
  have har_len : vs0.arena.length = h0.arena_cap.toNat := hlen0 .arena (by decide)
  have hlm_len : vs0.lit_mark.length = 2 * h0.max_vars.toNat := hlen0 .lit_mark (by decide)
  have htmp_len : vs0.tmp_lits.length = h0.max_vars.toNat := hlen0 .tmp_lits (by decide)
  have hrp_len : vs0.repr.length = 2 * h0.max_vars.toNat := hlen0 .repr (by decide)
  have hwf_cr := hinv0.witness.arena.refs_wf cr.toNat hcr_ref
  have hcr_bd : cr.toNat < vs0.arena.length := by have := hwf_cr.2.2.1; omega
  have hcr2_bd : cr.toNat + 2 < vs0.arena.length := by have := hwf_cr.2.2.1; omega
  let sz32 := vs0.arena[cr.toNat + 2]'hcr2_bd
  have hsz_c : arenaClauseSize vs0.arena cr.toNat = sz32.toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_bd, Option.getD_some]
  have hsz3 : 3 ≤ sz32.toNat := by simpa [hsz_c] using hwf_cr.2.1
  have hsz_al : cr.toNat + 3 + sz32.toNat ≤ h0.arena_len.toNat := by
    have := hwf_cr.2.2.1; have := hwf_cr.2.2.2.1; omega
  have hnlits : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat :=
    bv64_shl1_bv_toNat (by omega)
  have st0 : ElsState sweepElsArArrs F0 F_cur h0 vs0 h0 vs0 :=
    elsState_refl hb0 hinv0 hlen0 hrepr0
  have hm0' := elsAr_unpack_mem rfl hm0
  clear hm0
  have hret0 : ∀ m',
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
        array (t := i8) h0.lit_mark vs0.lit_mark ⋆ array (t := i32) h0.tmp_lits vs0.tmp_lits ⋆
        array (t := i32) h0.repr vs0.repr ⋆ ArrSet h0 elsArRest vs0 ⋆ R) m' →
      Q (true, ()) m' := fun m' hm' =>
    elsAr_ret (ok := true) st0 (by simp) (elsAr_pack_mem rfl rfl hm') hQ
  sym =>
    fsteps_nogrp
    · ftactic => exact hret0 m hm0'
    · ftactic => exact hret0 m hm0'
    · ftactic =>
        have hng_cr : arenaClauseGarb vs0.arena cr.toNat = false := by
          unfold arenaClauseGarb arenaHdr
          rw [List.getElem?_eq_getElem hcr_bd, Option.getD_some]
          have h0 : (vs0.arena[cr.toNat] &&& 524288#32) = 0#32 := by assumption
          simpa using h0
        have hsz_ar_bd : cr.toNat + 3 + sz32.toNat ≤ vs0.arena.length := by omega
        have hsz_lt_dim : sz32.toNat < 2 ^ 31 := by omega
        have hcr_lt_dim : cr.toNat < 0x80000000 := by omega
        have hcr_ne : cr ≠ 0xFFFFFFFF#32 := by grind
        have hlits_lt_k : ∀ i (hi : i < sz32.toNat),
            (vs0.arena[cr.toNat + 3 + i]'(by omega)).toNat < 2 * h0.cur_vars.toNat := fun i hi =>
          hinv0.witness.arena.lits_lt cr.toNat hcr_ref hng_cr _ (by
            rw [arenaClauseLits_mem_iff (by rw [hsz_c]; exact hsz_ar_bd)]
            exact ⟨i, by rw [hsz_c]; exact hi, by
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]⟩)
        have hent_cr := hinv0.witness.arena.entails cr.toNat hcr_ref hng_cr
        -- Outer join after Loop 1 (`chg`, `k`)
        refine wp_join_state (ts := [.bool, i32])
          (proj := fun p : Bool × BitVec 32 => (p.1, p.2, ()))
          (fun (_chg, _k) m1 => ∃ rp1 : List (BitVec 32),
            rp1.length = 2 * h0.max_vars.toNat ∧
            CongReprInv F_cur (2 * h0.cur_vars.toNat) rp1 ∧
            (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
              array (t := i8) h0.lit_mark vs0.lit_mark ⋆ array (t := i32) h0.tmp_lits vs0.tmp_lits ⋆
              array (t := i32) h0.repr rp1 ⋆ ArrSet h0 elsArRest vs0 ⋆ R) m1) ?_ ?_
        · rintro _ ⟨chg1, _k1⟩ m1 ⟨rp1, hrp1_len, hrepr1, hm1⟩
          rw [Blocks.get_here]; dsimp only
          let vs1 := { vs0 with repr := rp1 }
          have st1 : ElsState sweepElsArArrs F0 F_cur h0 vs0 h0 vs1 :=
            elsState_set_repr st0 (by decide) hrp1_len hrepr1
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- chg1 = true: Loop 2 (`has_rl`)
                refine wp_join_state (ts := [.bool, i32])
                  (proj := fun p : Bool × BitVec 32 => (p.1, p.2, ()))
                  (fun _ mH => mH = m1) ?_ ?_
                · rintro _ ⟨has_rl, _hk⟩ mH hmH
                  subst mH; rw [Blocks.get_here]; dsimp only
                  -- Loop 3 (rewrite into `tmp` with `lit_mark`)
                  refine wp_join_state (ts := [i32, .bool, i32])
                    (proj := fun p : BitVec 32 × Bool × BitVec 32 => (p.1, p.2.1, p.2.2, ()))
                    (fun (_k2, taut2, nsz2) m2 => ∃ (rp2 : List (BitVec 32))
                        (lm2 : List (BitVec 8)) (tmp2 : List (BitVec 32)),
                      rp2.length = 2 * h0.max_vars.toNat ∧
                      CongReprInv F_cur (2 * h0.cur_vars.toNat) rp2 ∧
                      nsz2.toNat ≤ sz32.toNat ∧
                      ElsLitMapOk h0.max_vars.toNat h0.cur_vars.toNat lm2 tmp2 nsz2.toNat ∧
                      (taut2 = false → ElsL2Cov F_cur vs0.arena tmp2 cr sz32.toNat nsz2.toNat) ∧
                      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
                        array (t := i8) h0.lit_mark lm2 ⋆ array (t := i32) h0.tmp_lits tmp2 ⋆
                        array (t := i32) h0.repr rp2 ⋆ ArrSet h0 elsArRest vs0 ⋆ R) m2) ?_ ?_
                  · rintro _ ⟨_k2, taut2, nsz2⟩ m2
                      ⟨rp2, lm2, tmp2, hrp2_len, hrepr2, hnsz_sz, hmap2, hcov2, hm2⟩
                    rw [Blocks.get_here]; dsimp only
                    -- Loop 4 (clear `lit_mark`)
                    refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 8))
                      (fun s => s.1) (fun s => nsz2.toNat - s.1.toNat)
                      (fun (k3, lm3) ml => k3.toNat ≤ nsz2.toNat ∧
                        lm3.length = 2 * h0.max_vars.toNat ∧
                        (∀ l < 2 * h0.max_vars.toNat, lm3[l]?.getD 0#8 =
                          if decide (∃ j < nsz2.toNat, k3.toNat ≤ j ∧
                            (tmp2[j]?.getD 0#32).toNat = l) then 1#8 else 0#8) ∧
                        (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
                          array (t := i8) h0.lit_mark lm3 ⋆ array (t := i32) h0.tmp_lits tmp2 ⋆
                          array (t := i32) h0.repr rp2 ⋆ ArrSet h0 elsArRest vs0 ⋆ R) ml) ?_ ?_
                    · intro _ hL4
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hL4 (0#32, lm2) m2 ⟨Nat.zero_le _, hmap2.lm_len, fun l hl => by
                            rw [hmap2.map l hl]
                            simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_le,
                              true_and], hm2⟩
                    · rintro _ ⟨k3, lm3⟩ ml ⟨hk3_le, hlm3_len, hmap3, hml⟩ hL4
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hk3_lt : k3.toNat < nsz2.toNat := by assumption
                            have hk3_1 : (k3 + 1#32).toNat = k3.toNat + 1 := by grind
                            have hnsz_le := hmap2.nsz_le; have htl := hmap2.tmp_len
                            have htk_lt : (tmp2[k3.toNat]'(by omega)).toNat <
                                2 * h0.cur_vars.toNat := by
                              have := hmap2.tmp_lt k3.toNat hk3_lt
                              rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i ml' lm3' lm3'_h _ hml'
                                refine hL4 (k3 + 1#32, lm3') ml' (by dsimp only; omega)
                                  ⟨by omega, by rw [lm3'_h, List.length_set]; exact hlm3_len, ?_,
                                   by simpa only [sep_assoc] using hml'⟩
                                rw [lm3'_h, hk3_1]
                                exact elsAr_loop4_step_ok hmap2 hk3_lt hlm3_len hmap3
                        · ftactic =>
                            have hk3_eq : k3.toNat = nsz2.toNat := by omega
                            let vsC := { vs0 with repr := rp2, lit_mark := lm3, tmp_lits := tmp2 }
                            have hclear3 : ∀ l < 2 * h0.max_vars.toNat,
                                lm3[l]?.getD 0#8 = 0#8 := fun l hl => by
                              rw [hmap3 l hl, hk3_eq,
                                decide_eq_false (by rintro ⟨j, h1, h2, _⟩; omega)]; rfl
                            have stC : ElsState sweepElsArArrs F0 F_cur h0 vs0 h0 vsC :=
                              elsState_set_repr_lm_tmp st0 (by decide) (by decide) (by decide)
                                hrp2_len hlm3_len hmap2.tmp_len hclear3 hrepr2
                            have hent_tmp := fun htf =>
                              elsAr_hent_tmp hsz_c hsz_ar_bd hent_cr hmap2 (hcov2 htf)
                            refine wp_join_state0 (α := Unit) (fun _ mg =>
                              (taut2 = true ∨ nsz2.toNat ≤ 2) ∧
                              (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
                                array (t := i8) h0.lit_mark lm3 ⋆
                                array (t := i32) h0.tmp_lits tmp2 ⋆
                                array (t := i32) h0.repr rp2 ⋆
                                ArrSet h0 elsArRest vs0 ⋆ R) mg) ?_ ?_
                            · rintro _ ⟨⟩ mg ⟨_, hmg⟩
                              rw [Blocks.get_here]
                              exact elsAr_garb_wp Γ hUnit hAddBin hcr_bd hcr_ref hmap2 stC hent_tmp
                                hmg hQ
                            · intro _ hJg
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact hJg () ml ⟨Or.inl (by assumption), hml⟩
                                · ftactic =>
                                    have hle2 : nsz2.toNat ≤ 2 := by grind
                                    exact hJg () ml ⟨Or.inr hle2, hml⟩
                                · ftactic =>
                                    have htf : taut2 = false := by
                                      cases taut2 <;> first | rfl | contradiction
                                    have h3n : 3 ≤ nsz2.toNat := by grind
                                    exact elsAr_rewrite_wp Γ hPush hcr_bd hcr_ref hng_cr hsz_c
                                      hsz_ar_bd h3n hnsz_sz hsz_lt_dim hcr_lt_dim hcr_ne hmap2 stC
                                      (hent_tmp htf) hml hQ
                  · intro _ hJ2
                    -- Loop 3 body
                    refine wp_while_state (ts := [i32, i32])
                      (α := BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 8) ×
                        List (BitVec 32))
                      (proj := fun s => (s.1, s.2.1, ())) (μ := fun s => sz32.toNat - s.1.toNat)
                      (Inv := fun (kL, nszL, rpL, lmL, tmpL) ml =>
                        kL.toNat ≤ sz32.toNat ∧ nszL.toNat ≤ kL.toNat ∧
                        rpL.length = 2 * h0.max_vars.toNat ∧
                        CongReprInv F_cur (2 * h0.cur_vars.toNat) rpL ∧
                        ElsLitMapOk h0.max_vars.toNat h0.cur_vars.toNat lmL tmpL nszL.toNat ∧
                        ElsL2Cov F_cur vs0.arena tmpL cr kL.toNat nszL.toNat ∧
                        (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
                          array (t := i8) h0.lit_mark lmL ⋆ array (t := i32) h0.tmp_lits tmpL ⋆
                          array (t := i32) h0.repr rpL ⋆ ArrSet h0 elsArRest vs0 ⋆ R) ml) ?_ ?_
                    · intro _ hL3
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hL3 (0#32, 0#32, rp1, vs0.lit_mark, vs0.tmp_lits) m1
                            ⟨Nat.zero_le _, Nat.zero_le _, hrp1_len, hrepr1,
                             elsLitMapOk_init hlm_len htmp_len hcv_le hinv0.lit_marks_clear,
                             (fun _ hi => by cases hi), hm1⟩
                    · rintro _ ⟨kL, nszL, rpL, lmL, tmpL⟩ ml
                        ⟨hk_le, hnk, hrpL_len, hreprL, hmapL, hcovL, hml⟩ hL3
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hk_lt : kL.toNat < sz32.toNat := by assumption
                            have hk1 : (kL + 1#32).toNat = kL.toNat + 1 := by grind
                            have hx_bd : cr.toNat + 3 + kL.toNat < vs0.arena.length := by omega
                            have hx_lt := hlits_lt_k kL.toNat hk_lt
                            refine wp_join_state (ts := [i32])
                              (α := BitVec 32 × List (BitVec 32)) (fun s => (s.1, ()))
                              (fun (rx, rpN) ml1 => rx.toNat < 2 * h0.cur_vars.toNat ∧
                                LitEquiv (cnfOfClauses F_cur)
                                  (vs0.arena[cr.toNat + 3 + kL.toNat]'hx_bd).toNat rx.toNat ∧
                                rpN.length = 2 * h0.max_vars.toNat ∧
                                CongReprInv F_cur (2 * h0.cur_vars.toNat) rpN ∧
                                (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
                                  array (t := i8) h0.lit_mark lmL ⋆
                                  array (t := i32) h0.tmp_lits tmpL ⋆
                                  array (t := i32) h0.repr rpN ⋆
                                  ArrSet h0 elsArRest vs0 ⋆ R) ml1) ?_ ?_
                            · rintro _ ⟨rx, rpN⟩ ml1 ⟨hrx_lt, hrx_eqv, hrpN_len, hreprN, hml1⟩
                              rw [Blocks.get_here]; dsimp only
                              have hrx1_lt : (rx ^^^ 1#32).toNat < 2 * h0.cur_vars.toNat := by
                                rw [bv32_xor1_toNat]; exact els_xor1_lt hrx_lt
                              have hlmL := hmapL.lm_len; have htmpL := hmapL.tmp_len
                              refine wp_join_state (ts := [.bool, i32])
                                (α := Bool × BitVec 32 × List (BitVec 8) × List (BitVec 32))
                                (fun s => (s.1, s.2.1, ()))
                                (fun (_, nsz', lm', tmp') ml' =>
                                  nsz'.toNat ≤ kL.toNat + 1 ∧
                                  ElsLitMapOk h0.max_vars.toNat h0.cur_vars.toNat lm' tmp'
                                    nsz'.toNat ∧
                                  ElsL2Cov F_cur vs0.arena tmp' cr (kL.toNat + 1) nsz'.toNat ∧
                                  (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
                                    array (t := i8) h0.lit_mark lm' ⋆
                                    array (t := i32) h0.tmp_lits tmp' ⋆
                                    array (t := i32) h0.repr rpN ⋆
                                    ArrSet h0 elsArRest vs0 ⋆ R) ml') ?_ ?_
                              · rintro _ ⟨_, nsz', lm', tmp'⟩ ml' ⟨hnk', hmap', hcov', hm'⟩
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hL3 (kL + 1#32, nsz', rpN, lm', tmp') ml'
                                      (by dsimp only; omega)
                                      ⟨by omega, by omega, hrpN_len, hreprN, hmap',
                                       by simpa only [hk1] using hcov', hm'⟩
                              · intro _ hJ4
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hJ2 (kL, true, nszL) ml1
                                        ⟨rpN, lmL, tmpL, hrpN_len, hreprN, by omega, hmapL,
                                         fun h => Bool.noConfusion h, hml1⟩
                                  · ftactic =>
                                      have h1_zero : lmL[(rx ^^^ 1#32).toNat]?.getD 0#8 = 0#8 := by
                                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                                        have hz : BitVec.setWidth 32
                                            (lmL[(rx ^^^ 1#32).toNat]'(by omega)) = 0#32 := by
                                          grind
                                        exact (els_bv8_zext32_eq0_iff _).mp hz
                                      refine wp_join_state (ts := [i32])
                                        (α := BitVec 32 × List (BitVec 8) × List (BitVec 32))
                                        (fun s => (s.1, ()))
                                        (fun (nsz', lm', tmp') ml' =>
                                          nsz'.toNat ≤ kL.toNat + 1 ∧
                                          ElsLitMapOk h0.max_vars.toNat h0.cur_vars.toNat lm' tmp'
                                            nsz'.toNat ∧
                                          ElsL2Cov F_cur vs0.arena tmp' cr (kL.toNat + 1)
                                            nsz'.toNat ∧
                                          (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
                                            array (t := i8) h0.lit_mark lm' ⋆
                                            array (t := i32) h0.tmp_lits tmp' ⋆
                                            array (t := i32) h0.repr rpN ⋆
                                            ArrSet h0 elsArRest vs0 ⋆ R) ml') ?_ ?_
                                      · rintro _ ⟨nsz', lm', tmp'⟩ ml' hst
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact hJ4 (false, nsz', lm', tmp') ml' hst
                                      · intro _ hJ5
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              rename_i lm' lm'_h _ _ ml' tmp' tmp'_h _ hml'
                                              have h0_zero : lmL[rx.toNat]?.getD 0#8 = 0#8 := by
                                                rw [List.getElem?_eq_getElem (by omega),
                                                  Option.getD_some]
                                                have hz : BitVec.setWidth 32
                                                    (lmL[rx.toNat]'(by omega)) = 0#32 := by grind
                                                exact (els_bv8_zext32_eq0_iff _).mp hz
                                              obtain ⟨_, hmap'⟩ :=
                                                elsLitMapOk_push hmapL hrx_lt h0_zero h1_zero
                                              have hnsz1 : (nszL + 1#32).toNat = nszL.toNat + 1 :=
                                                by grind
                                              refine hJ5 (nszL + 1#32, lm', tmp') ml'
                                                ⟨by omega, ?_, ?_,
                                                 by simpa only [sep_assoc] using hml'⟩
                                              · rw [lm'_h, tmp'_h, hnsz1]; exact hmap'
                                              · rw [tmp'_h, hnsz1]
                                                exact elsAr_cov_push hx_bd (by omega)
                                                  hrx_eqv hcovL
                                          · ftactic =>
                                              have h0_zero : lmL[rx.toNat]?.getD 0#8 = 0#8 := by
                                                rw [List.getElem?_eq_getElem (by omega),
                                                  Option.getD_some]
                                                have hz : BitVec.setWidth 32
                                                    (lmL[rx.toNat]'(by omega)) = 0#32 := by grind
                                                exact (els_bv8_zext32_eq0_iff _).mp hz
                                              obtain ⟨hnsz_mx, _⟩ :=
                                                elsLitMapOk_push hmapL hrx_lt h0_zero h1_zero
                                              exfalso; grind
                                          · ftactic =>
                                              have h0_nz : lmL[rx.toNat]?.getD 0#8 ≠ 0#8 := by
                                                rw [List.getElem?_eq_getElem (by omega),
                                                  Option.getD_some]
                                                intro he
                                                have hne : BitVec.setWidth 32
                                                    (lmL[rx.toNat]'(by omega)) ≠ 0#32 := by
                                                  grind
                                                exact hne ((els_bv8_zext32_eq0_iff _).mpr he)
                                              exact hJ5 (nszL, lmL, tmpL) ml1
                                                ⟨by omega, hmapL,
                                                 elsAr_cov_dup hmapL hx_bd hrx_lt h0_nz hrx_eqv
                                                   hcovL, hml1⟩
                                  · ftactic => exfalso; grind
                            · intro _ hJ3
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine elsAr_call_cong_find hFind hreprL
                                      (by simpa only [Nat.add_assoc, Nat.add_comm,
                                        Nat.add_left_comm] using hx_lt) hml
                                      fun rx rpN mlN hrpN_l hreprN _ hrx_lt hrx_eqv hmlN => ?_
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hJ3 (rx, rpN) mlN
                                          ⟨hrx_lt, by simpa only [Nat.add_assoc, Nat.add_comm,
                                             Nat.add_left_comm] using hrx_eqv,
                                           hrpN_l.trans hrpL_len, hreprN, hmlN⟩
                                · ftactic => exfalso; grind
                        · ftactic =>
                            have hk_eq : kL.toNat = sz32.toNat := by dsimp only [sz32] at *; omega
                            exact hJ2 (kL, false, nszL) ml
                              ⟨rpL, lmL, tmpL, hrpL_len, hreprL, by omega, hmapL,
                               fun _ i hi => hcovL i (hk_eq ▸ hi), hml⟩
                · intro _ hJH
                  -- Loop 2 (`has_rl`) body
                  refine wp_while_state1 (t := i32) (α := BitVec 32) id
                    (fun hk => sz32.toNat - hk.toNat)
                    (fun hk ml => hk.toNat ≤ sz32.toNat ∧ ml = m1) ?_ ?_
                  · intro _ hLH
                    sym => fsteps_nogrp; ftactic => exact ⟨Nat.zero_le _, rfl⟩
                  · rintro _ hkL ml ⟨hhk_le, hml_eq⟩ hLH
                    subst ml; rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hJH (true, hkL) m1 rfl
                      · ftactic => dsimp only [id, sz32] at *; grind
                      · ftactic => exact ⟨by dsimp only [id, sz32] at *; grind, rfl⟩
                      · ftactic => exact hJH (false, hkL) m1 rfl
            · ftactic =>
                -- chg1 = false: push_watch + return true
                refine wp_join_state0 (α := FullHdr × ArrVals)
                  (fun (hR, vsR) mR => ElsState sweepElsArArrs F0 F_cur h0 vs0 hR vsR ∧
                    (Eq (hR.At hp) ⋆ ArrSet hR sweepElsArArrs vsR ⋆ R) mR) ?_ ?_
                · rintro _ ⟨hR, vsR⟩ mR ⟨stR, hmR⟩
                  rw [Blocks.get_here]
                  sym => fsteps_nogrp; ftactic => exact elsAr_ret (ok := true) stR (by simp) hmR hQ
                · intro _ hJW
                  refine els_call_push_watch_occ hPush st1 rfl hsz3 hsz_lt_dim hcr_lt_dim hcr_ne
                    hcr_ref (elsAr_pack_mem rfl rfl hm1) fun ok h' vs' m' st' hm' => ?_
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hJW (h', vs') m' ⟨st', hm'⟩
                    · ftactic =>
                        refine hJW (h'.set_oom 1#64, vs') _ ⟨elsState_set_oom st' 1#64, ?_⟩
                        rw [← ArrSet.congr_hdr (h := h') (h' := h'.set_oom 1#64) rfl]
                        simpa only [sep_assoc] using (by assumption :
                          (Eq ((h'.set_oom 1#64).toBytes.At hp) ⋆
                            (ArrSet h' sweepElsArArrs vs' ⋆ R)) _)
        · intro _ hJ1
          -- Loop 1 (`chg`) body
          refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
            (fun s => s.1) (fun s => sz32.toNat - s.1.toNat)
            (fun (kL, rpL) ml => kL.toNat ≤ sz32.toNat ∧ rpL.length = 2 * h0.max_vars.toNat ∧
              CongReprInv F_cur (2 * h0.cur_vars.toNat) rpL ∧
              (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
                array (t := i8) h0.lit_mark vs0.lit_mark ⋆
                array (t := i32) h0.tmp_lits vs0.tmp_lits ⋆
                array (t := i32) h0.repr rpL ⋆ ArrSet h0 elsArRest vs0 ⋆ R) ml) ?_ ?_
          · intro _ hL1
            sym =>
              fsteps_nogrp
              ftactic => exact hL1 (0#32, vs0.repr) m ⟨Nat.zero_le _, hrp_len, hrepr0, hm0'⟩
          · rintro _ ⟨kL, rpL⟩ ml ⟨hk_le, hrpL_len, hreprL, hml⟩ hL1
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hk_lt : kL.toNat < sz32.toNat := by assumption
                  have hk1 : (kL + 1#32).toNat = kL.toNat + 1 := by grind
                  have hl_lt := hlits_lt_k kL.toNat hk_lt
                  refine wp_join_state0 (α := List (BitVec 32))
                    (fun rpN ml' => rpN.length = 2 * h0.max_vars.toNat ∧
                      CongReprInv F_cur (2 * h0.cur_vars.toNat) rpN ∧
                      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
                        array (t := i8) h0.lit_mark vs0.lit_mark ⋆
                        array (t := i32) h0.tmp_lits vs0.tmp_lits ⋆
                        array (t := i32) h0.repr rpN ⋆ ArrSet h0 elsArRest vs0 ⋆ R) ml') ?_ ?_
                  · intro _ rpN ml' ⟨hrpN_l, hreprN, hml'⟩
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hL1 (kL + 1#32, rpN) ml' (by dsimp only; omega)
                          ⟨by omega, hrpN_l, hreprN, hml'⟩
                  · intro _ hJ1n
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine elsAr_call_cong_find hFind hreprL
                            (by simpa only [Nat.add_assoc, Nat.add_comm,
                              Nat.add_left_comm] using hl_lt) hml
                            fun r rpN mlN hrpN_l hreprN _ _ _ hmlN => ?_
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact hJ1 (true, kL) mlN
                                  ⟨rpN, hrpN_l.trans hrpL_len, hreprN, hmlN⟩
                            · ftactic =>
                                exact hJ1n rpN mlN ⟨hrpN_l.trans hrpL_len, hreprN, hmlN⟩
                      · ftactic => exfalso; grind
              · ftactic => exact hJ1 (false, kL) ml ⟨rpL, hrpL_len, hreprL, hml⟩

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
