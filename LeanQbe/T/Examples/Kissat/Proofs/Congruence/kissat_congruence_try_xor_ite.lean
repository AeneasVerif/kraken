/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_try_xor_ite
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_has_clause_k
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_emit_xor
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorExtHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_congruence_try_xor_ite`
(`Proofs.Congruence.kissat_congruence_try_xor_ite`)

Certifies `Src.Congruence.kissat_congruence_try_xor_ite` against canonical
`Spec.Congruence.congTryXorIteSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private theorem tryXor_carve_tmp (h : FullHdr) (vs : ArrVals) :
    ArrSet h congHasClauseKArrs vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congHasClauseKArrs) (vs := vs) [.tmp_lits]
    (by decide) congHasClauseKArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

private theorem tryXor_merge_tmp (h : FullHdr) (vs : ArrVals) (tmp' : List (BitVec 32)) :
    (array (t := i32) h.tmp_lits tmp' ⋆
        ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs) =
      ArrSet h congHasClauseKArrs (vs.set .tmp_lits tmp') := by
  have hsub : ([.tmp_lits] : List ArrayFieldTag) ⊆ congHasClauseKArrs := by decide
  have hrem : ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs =
      ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) (vs.set .tmp_lits tmp') :=
    (ArrSet.set_of_not_mem (h := h) (as := congHasClauseKArrs.filter (· ∉ [.tmp_lits]))
      (vs := vs) (a := .tmp_lits) (by decide) tmp').symm
  have hm := ArrSet.merge (h := h) (as := congHasClauseKArrs)
    (vs := vs.set .tmp_lits tmp') [.tmp_lits] hsub congHasClauseKArrs_nodup (by decide)
  change (array (t := i32) h.tmp_lits (vs.set .tmp_lits tmp').tmp_lits ⋆
    ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs) = _
  rw [hrem]
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

private theorem tryXor_carve_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congHasClauseKArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        ArrSet h (congHasClauseKArrs.filter (· ∉ [.scratch_buf])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congHasClauseKArrs) (vs := vs) [.scratch_buf]
    (by decide) congHasClauseKArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

private theorem tryXor_merge_scr (h : FullHdr) (vs : ArrVals) (scr' : List (BitVec 32)) :
    (array (t := i32) h.scratch_buf scr' ⋆
        ArrSet h (congHasClauseKArrs.filter (· ∉ [.scratch_buf])) vs) =
      ArrSet h congHasClauseKArrs (vs.set .scratch_buf scr') := by
  have hsub : ([.scratch_buf] : List ArrayFieldTag) ⊆ congHasClauseKArrs := by decide
  have hrem : ArrSet h (congHasClauseKArrs.filter (· ∉ [.scratch_buf])) vs =
      ArrSet h (congHasClauseKArrs.filter (· ∉ [.scratch_buf])) (vs.set .scratch_buf scr') :=
    (ArrSet.set_of_not_mem (h := h) (as := congHasClauseKArrs.filter (· ∉ [.scratch_buf]))
      (vs := vs) (a := .scratch_buf) (by decide) scr').symm
  have hm := ArrSet.merge (h := h) (as := congHasClauseKArrs)
    (vs := vs.set .scratch_buf scr') [.scratch_buf] hsub congHasClauseKArrs_nodup (by decide)
  change (array (t := i32) h.scratch_buf (vs.set .scratch_buf scr').scratch_buf ⋆
    ArrSet h (congHasClauseKArrs.filter (· ∉ [.scratch_buf])) vs) = _
  rw [hrem]
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

private theorem tryXor_call_hasClK {Γ : Env}
    (hHasClK : Γ.Has "kissat_congruence_has_clause_k" congHasClauseKSpec)
    {hp ht_off ht_sz : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hwb : DenseHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congHasClauseKArrs vs)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hvdom : ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
      vs.values[l]?.getD 0#8 = 0xFF#8)
    (hvf : ∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hext : ExtUnsatSound F0 h.cur_vars.toNat F_cur)
    (hmk : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hl0 : h.cur_level = 0#64) (hht : CongClHtInv h vs ht_off.toNat ht_sz.toNat)
    {x0 x1 x2 : BitVec 32}
    (hx0 : x0.toNat < 2 * h.cur_vars.toNat) (hx1 : x1.toNat < 2 * h.cur_vars.toNat)
    (hx2 : x2.toNat < 2 * h.cur_vars.toNat)
    (h01 : x0.toNat / 2 ≠ x1.toNat / 2) (h02 : x0.toNat / 2 ≠ x2.toNat / 2)
    (h12 : x1.toNat / 2 ≠ x2.toNat / 2) (h3_le : 3 ≤ h.cur_vars.toNat)
    (hm : (array (t := i32) h.tmp_lits (((vs.tmp_lits.set 0 x0).set 1 x1).set 2 x2) ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs ⋆ R)) m)
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    {K : Tup Val [.bool] → Expr Val Cont [i64]}
    (hK : ∀ (ok : Bool) (vs1 : ArrVals) (m1 : Mem 64),
      let tmp' := ((vs.tmp_lits.set 0 x0).set 1 x1).set 2 x2
      ArrLensOk h congHasClauseKArrs vs1 →
      (∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs1 t = vs t) →
      vs1.arena = vs.arena → vs1.watch_vec = vs.watch_vec → vs1.watch_stk = vs.watch_stk →
      vs1.values = vs.values → vs1.scratch_buf = vs.scratch_buf → vs1.tmp_lits = tmp' →
      CongLitMarksClear h.max_vars.toNat vs1.lit_mark →
      CongClHtInv h vs1 ht_off.toNat ht_sz.toNat →
      (ok = true → (cnfOfClauses F_cur).EntailsClause
        (cnfClause [x0.toNat, x1.toNat, x2.toNat])) →
      (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs1 ⋆ R) m1 →
      wp Γ Q X (K (ok, ())) m1) :
    wp Γ Q X
      (.call (as := [i64, i32, i64, i64]) (bs := [.bool]) "kissat_congruence_has_clause_k"
        (.var hp, .imm 3#32, .var ht_off, .var ht_sz, ()) K) m := by
  have hcv_le := hwb.cur_vars_le
  obtain ⟨hlen0, hht0, hlt0, hnd0, hg0, hg1, hg2⟩ :=
    tryXorIte_tmp3_ok hlen hht hx0 hx1 hx2 h01 h02 h12 h3_le hcv_le
  let tmp' := ((vs.tmp_lits.set 0 x0).set 1 x1).set 2 x2
  let vs0 := vs.set .tmp_lits tmp'
  have hm_vs0 : (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs0 ⋆ R) m := by
    rw [← tryXor_merge_tmp h vs tmp']; exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hHasClK
  refine ⟨F0, F_cur, h, vs0, R, hwb, hcb, hlen0, har, hnd, hwt, hvdom, hvf, hext, hmk,
    hl0, by decide, by decide, h3_le, hht0, hlt0, hnd0, hm_vs0,
    fun ok lm' m1 hlml' hmk1 hent1 hm1 => ?_⟩
  let vs1 := vs0.set .lit_mark lm'
  have hlen1 : ArrLensOk h congHasClauseKArrs vs1 :=
    cg_arrLensOk_set hlen0 (by change lm'.length = 2 * h.max_vars.toNat; exact hlml')
  have hht1 : CongClHtInv h vs1 ht_off.toNat ht_sz.toNat :=
    cg_clht_of_tmp_lm hht0 rfl rfl
  refine hK ok vs1 m1 hlen1
    (fun t h1 h2 => by
      cases t <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    rfl rfl rfl rfl rfl rfl hmk1 hht1 (fun hok => ?_) hm1
  have hent := hent1 hok
  rw [show (3#32 : BitVec 32).toNat = 3 from rfl,
    show List.range 3 = [0, 1, 2] by decide, List.map_cons, List.map_cons,
    List.map_singleton] at hent
  change (cnfOfClauses F_cur).EntailsClause
    (cnfClause [tmp'[0]?.getD 0#32 |>.toNat, tmp'[1]?.getD 0#32 |>.toNat,
      tmp'[2]?.getD 0#32 |>.toNat]) at hent
  rwa [hg0, hg1, hg2] at hent

/-- FrameCalc WP proof of `kissat_congruence_try_xor_ite`. -/
public theorem kissat_congruence_try_xor_ite_wp (Γ : Env)
    (hHasClK : Γ.Has "kissat_congruence_has_clause_k" congHasClauseKSpec)
    (hEmitXor : Γ.Has "kissat_congruence_emit_xor" congEmitXorSpec) :
    ∀ a m Q X, congTryXorIteSpec a m Q X →
      Func.wp Γ kissat_congruence_try_xor_ite_body a m Q X := by
  rintro ⟨hp, ab, cl, g_len_cap, ht_off, ht_sz, ⟨⟩⟩ m0 Q X hSpec
  dsimp only [congTryXorIteSpec] at hSpec
  unfold Func.wp kissat_congruence_try_xor_ite_body
  repeat (first
    | rw [wp_let_trunc_eq]
    | rw [wp_let_sext_eq]
    | rw [wp_let_lshr_eq]
    | rw [wp_let_and_eq]
    | rw [wp_let_cmp_eq _ _ rfl])
  dsimp only [Arg.val, vals, cast_eq, lift2, liftCmp, CmpOp.evalBits,
    i64, i32, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  try rw [show (BitVec.signExtend 64 32).toNat % 64 = 32 from by decide]
  repeat (first | refine ⟨by decide, ?_⟩ | rw [ite_eq_right_iff]; intro _)
  generalize ha_eq : BitVec.setWidth 32 ab = a at *
  generalize hb_eq : BitVec.setWidth 32 (ab >>> 32) = b at *
  generalize hgl_eq : g_len_cap &&& 0xFFFFFFFF#64 = g_len at *
  generalize hgc_eq : g_len_cap >>> 32 = g_cap at *
  clear ha_eq hb_eq hgl_eq hgc_eq
  rcases hSpec with
    ⟨maxA, F0, F_cur, h, vs, R, hmax2, hmax64, hwb, hcb, hlen, har, hnd, hwt,
      hvdom, hvf, hext, hmk, hl0, ha_lt, hb_lt, hcl_lt, hab_ne, hac_ne, hbc_ne,
      hent0, hg5, hcap_bd, hht, hseq0, hm0, hQ⟩
  have hsc := hcb.scratch_cap_lt; have hmx := hwb.max_vars_lt
  unfold dimacsBound at hsc hmx
  have htmpl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hlml : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hscrl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have h3_le : 3 ≤ h.cur_vars.toNat := by
    refine Classical.byContradiction fun hlt => ?_
    have : h.cur_vars.toNat ≤ 2 := by omega
    have : a.toNat / 2 < 2 := by omega
    have : b.toNat / 2 < 2 := by omega
    have : cl.toNat / 2 < 2 := by omega
    omega
  let retNoop : ∀ vs', ArrLensOk h congHasClauseKArrs vs' →
      (∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs' t = vs t) →
      CongLitMarksClear h.max_vars.toNat vs'.lit_mark →
      ∀ m', (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs' ⋆ R) m' →
        Q (g_len, ()) m' := fun vs' hl' hfr hmk' m' hm' => by
    have htl' : vs'.tmp_lits.length = h.max_vars.toNat := hl' .tmp_lits (by decide)
    have hlm' : vs'.lit_mark.length = 2 * h.max_vars.toNat := hl' .lit_mark (by decide)
    have hcongr : ArrSet h congHasClauseKArrs vs' = ArrSet h congHasClauseKArrs
        (((vs.set .tmp_lits vs'.tmp_lits).set .lit_mark vs'.lit_mark).set
          .scratch_buf vs.scratch_buf) := by
      refine ArrSet.congr_vals fun t _ => ?_
      cases t with
      | tmp_lits => rfl
      | lit_mark => rfl
      | _ => exact hfr _ (by decide) (by decide)
    exact hQ g_len vs'.tmp_lits vs'.lit_mark vs.scratch_buf m' htl' hlm' hscrl hmk'
      (Nat.le_refl _) (by omega) (fun _ _ => rfl) (fun _ _ => rfl) hseq0
      (hcongr ▸ hm')
  have hx1 : ∀ x : BitVec 32, (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := fun x => by simp
  have hlt1_lit : ∀ x : BitVec 32, x.toNat < 2 * h.cur_vars.toNat →
      (x ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := fun x hx => by
    rw [hx1]; exact cg_litNeg_lt_two_mul hx
  have hdiv1 : ∀ x y : BitVec 32, x.toNat / 2 ≠ y.toNat / 2 →
      (x ^^^ 1#32).toNat / 2 ≠ y.toNat / 2 ∧
      x.toNat / 2 ≠ (y ^^^ 1#32).toNat / 2 ∧
      (x ^^^ 1#32).toNat / 2 ≠ (y ^^^ 1#32).toNat / 2 := fun x y hxy =>
    ⟨by rw [hx1, (cg_nat_xor1 x.toNat).1]; exact hxy,
     by rw [hx1, (cg_nat_xor1 y.toNat).1]; exact hxy,
     by rw [hx1, hx1, (cg_nat_xor1 x.toNat).1, (cg_nat_xor1 y.toNat).1]; exact hxy⟩
  refine ⟨fun _ => retNoop vs hlen (fun _ _ _ => rfl) hmk m0 hm0, fun _ => ?_⟩
  rw [wp_let_lshr_eq, wp_let_lshr_eq, wp_let_cmp_eq _ _ rfl]
  refine ⟨fun _ => retNoop vs hlen (fun _ _ _ => rfl) hmk m0 hm0, fun _ => ?_⟩
  rw [wp_let_lshr_eq, wp_let_lshr_eq, wp_let_cmp_eq _ _ rfl]
  refine ⟨fun _ => retNoop vs hlen (fun _ _ _ => rfl) hmk m0 hm0, fun _ => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => {
  refine LeanQbe.T.wp_join_group (ts := [i32]) (fun _ m1 => m1 = m0) ?_ ?_
  · rintro _ ⟨_, ⟨⟩⟩ m1 hm1; subst m1; rw [Blocks.get_here]
    refine LeanQbe.T.wp_join_group (ts := [i32]) (fun _ m2 => m2 = m0) ?_ ?_
    · rintro _ ⟨_, ⟨⟩⟩ m2 hm2; subst m2; rw [Blocks.get_here]
      refine LeanQbe.T.wp_join_group (ts := []) (fun _ m3 => m3 = m0) ?_ ?_
      · rintro _ ⟨⟩ m3 hm3; subst m3; rw [Blocks.get_here]
        refine LeanQbe.T.wp_join_group (ts := []) (fun _ m4 => m4 = m0) ?_ ?_
        · rintro _ ⟨⟩ m4 hm4; subst m4; rw [Blocks.get_here]
          refine LeanQbe.T.wp_join_group (ts := []) (fun _ m5 => m5 = m0) ?_ ?_
          · rintro _ ⟨⟩ m5 hm5; subst m5; rw [Blocks.get_here]
            have h01 := hdiv1 a b hab_ne; have h02 := hdiv1 a cl hac_ne
            have h12 := hdiv1 b cl hbc_ne
            have hcv_le := hwb.cur_vars_le
            have hm_t0 : (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                (Eq (h.At hp) ⋆ ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs ⋆
                  R)) m0 := by
              rw [tryXor_carve_tmp] at hm0; exact sep_cast hm0 (by ac_rfl)
            have h2_lt : 2 < vs.tmp_lits.length := by omega
            sym =>
              fsteps_nogrp
              · ftactic => {
            rename_i _ pk0 hpk0 _ hm_s0 _ pk1 hpk1 _ hm_s1 _ pk2 hpk2 _ hm_s2
            rw [hpk2, hpk1, hpk0] at hm_s2
            clear hm_t0 hm_s0 hm_s1
            refine tryXor_call_hasClK (R := R) hHasClK hwb hcb hlen har hnd hwt hvdom hvf hext hmk
              hl0 hht ha_lt (hlt1_lit b hb_lt) (hlt1_lit cl hcl_lt)
              h01.2.1 h02.2.1 h12.2.2 h3_le
              (by dsimp only [FullHdr.At]; exact sep_cast hm_s2 (by ac_rfl))
              fun ok1 vs1 m1 hlen1 hfr1 har1 hwv1 hws1 hva1 hsc1 htp1 hmk1 hht1 hent1 hm1 => ?_
            refine ⟨fun hc => ?_, fun _ => ?_⟩
            · have hc1_ent := hent1 hc
              rw [hx1, hx1] at hc1_ent
              clear hc
              have hm_t1 : (array (t := i32) h.tmp_lits vs1.tmp_lits ⋆
                  (Eq (h.At hp) ⋆ ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs1 ⋆
                    R)) m1 := by
                rw [tryXor_carve_tmp] at hm1; exact sep_cast hm1 (by ac_rfl)
              have htl1 : vs1.tmp_lits.length = h.max_vars.toNat := hlen1 .tmp_lits (by decide)
              have h2_lt1 : 2 < vs1.tmp_lits.length := by omega
              sym =>
                fsteps_nogrp
                · ftactic => {
              rename_i _ pk3 hpk3 _ hm_s3 _ pk4 hpk4 _ hm_s4 _ pk5 hpk5 _ hm_s5
              rw [hpk5, hpk4, hpk3] at hm_s5
              clear hm_t1 hm_s3 hm_s4
              refine tryXor_call_hasClK (R := R) hHasClK hwb hcb hlen1 (har1 ▸ har) (har1 ▸ hnd)
                (har1 ▸ hwv1 ▸ hws1 ▸ hwt) (hva1 ▸ hvdom) (hva1 ▸ hvf) hext hmk1
                hl0 hht1 (hlt1_lit a ha_lt) hb_lt (hlt1_lit cl hcl_lt)
                h01.1 h02.2.2 h12.2.1 h3_le
                (by dsimp only [FullHdr.At]; exact sep_cast hm_s5 (by ac_rfl))
                fun ok2 vs2 m2 hlen2 hfr2 har2 hwv2 hws2 hva2 hsc2 htp2 hmk2 hht2 hent2 hm2 => ?_
              have hfr2' : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs2 t = vs t :=
                fun t h1 h2 => (hfr2 t h1 h2).trans (hfr1 t h1 h2)
              refine ⟨fun hc => ?_, fun _ => ?_⟩
              · have hc2_ent := hent2 hc
                rw [hx1, hx1] at hc2_ent
                clear hc
                have hm_t2 : (array (t := i32) h.tmp_lits vs2.tmp_lits ⋆
                    (Eq (h.At hp) ⋆
                      ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs2 ⋆ R)) m2 := by
                  rw [tryXor_carve_tmp] at hm2; exact sep_cast hm2 (by ac_rfl)
                have htl2 : vs2.tmp_lits.length = h.max_vars.toNat := hlen2 .tmp_lits (by decide)
                have h2_lt2 : 2 < vs2.tmp_lits.length := by omega
                sym =>
                  fsteps_nogrp
                  · ftactic => {
                rename_i _ pk6 hpk6 _ hm_s6 _ pk7 hpk7 _ hm_s7 _ pk8 hpk8 _ hm_s8
                rw [hpk8, hpk7, hpk6] at hm_s8
                clear hm_t2 hm_s6 hm_s7
                refine tryXor_call_hasClK (R := R) hHasClK hwb hcb hlen2
                  (har2 ▸ har1 ▸ har) (har2 ▸ har1 ▸ hnd)
                  (har2 ▸ hwv2 ▸ hws2 ▸ har1 ▸ hwv1 ▸ hws1 ▸ hwt)
                  (hva2 ▸ hva1 ▸ hvdom) (hva2 ▸ hva1 ▸ hvf) hext hmk2
                  hl0 hht2 (hlt1_lit a ha_lt) (hlt1_lit b hb_lt) hcl_lt
                  h01.2.2 h02.1 h12.1 h3_le
                  (by dsimp only [FullHdr.At]; exact sep_cast hm_s8 (by ac_rfl))
                  fun ok3 vs3 m3 hlen3 hfr3 har3 hwv3 hws3 hva3 hsc3 htp3 hmk3 hht3 hent3 hm3 => ?_
                have hfr3' : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs3 t = vs t :=
                  fun t h1 h2 => (hfr3 t h1 h2).trans (hfr2' t h1 h2)
                refine ⟨fun hc => ?_, fun _ => ?_⟩
                · have hc3_ent := hent3 hc
                  rw [hx1, hx1] at hc3_ent
                  obtain ⟨xd1, xd2, xd3⟩ := cg_tryIte_xorDefs hent0 hc1_ent hc2_ent hc3_ent
                  clear hc
                  refine LeanQbe.T.wp_join_group (ts := [i64])
                    (fun (ret, ()) mf => ∃ scr' : List (BitVec 32),
                      scr'.length = h.scratch_cap.toNat ∧
                      g_len.toNat ≤ ret.toNat ∧ ret.toNat ≤ g_cap.toNat ∧
                      (∀ idx < g_len.toNat, scr'[idx]? = vs.scratch_buf[idx]?) ∧
                      (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) ∧
                      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 ∧
                      (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs
                        (vs3.set .scratch_buf scr') ⋆ R) mf) ?_ ?_
                  · rintro _ ⟨ret, ⟨⟩⟩ mf ⟨scr', hlen', hg_lo, hg_hi, hpres, hpres_hi, hseq', hmf⟩
                    rw [Blocks.get_here]
                    have htl3 : vs3.tmp_lits.length = h.max_vars.toNat :=
                      hlen3 .tmp_lits (by decide)
                    have hlm3 : vs3.lit_mark.length = 2 * h.max_vars.toNat :=
                      hlen3 .lit_mark (by decide)
                    have hcongr3 : ArrSet h congHasClauseKArrs (vs3.set .scratch_buf scr') =
                        ArrSet h congHasClauseKArrs
                          (((vs.set .tmp_lits vs3.tmp_lits).set .lit_mark vs3.lit_mark).set
                            .scratch_buf scr') := by
                      refine ArrSet.congr_vals fun t ht => ?_
                      simp only [congHasClauseKArrs, List.mem_cons, List.not_mem_nil,
                        or_false] at ht
                      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · rfl
                      · rfl
                      · exact hfr3' .watch_vec (by decide) (by decide)
                      · exact hfr3' .watch_stk (by decide) (by decide)
                      · exact hfr3' .arena (by decide) (by decide)
                      · exact hfr3' .values (by decide) (by decide)
                      · rfl
                    exact hQ ret vs3.tmp_lits vs3.lit_mark scr' _ htl3 hlm3 hlen' hmk3
                      hg_lo hg_hi hpres hpres_hi hseq' (hcongr3 ▸ hmf)
                  · intro Jend hJend
                    rw [wp_let_add_eq, wp_let_cmp_eq _ _ rfl]
                    refine ⟨fun hc => ?_, fun _ => ?_⟩
                    · have hle12 : g_len.toNat + 12 ≤ g_cap.toNat := by
                        dsimp only [Arg.val, vals, cast_eq, lift2, liftCmp, CmpOp.evalBits,
                          i64, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hc
                        rw [BitVec.ule, decide_eq_true_eq] at hc
                        bv_omega
                      clear hc
                      have hscr_len : vs3.scratch_buf.length = h.scratch_cap.toNat :=
                        hlen3 .scratch_buf (by decide)
                      have hscr3_eq : vs3.scratch_buf = vs.scratch_buf :=
                        hsc3.trans (hsc2.trans hsc1)
                      have hcv2 : 2 ≤ h.cur_vars.toNat := by omega
                      have hm3_scr : (array (t := i32) h.scratch_buf vs3.scratch_buf ⋆
                          (Eq (h.At hp) ⋆
                            ArrSet h (congHasClauseKArrs.filter (· ∉ [.scratch_buf])) vs3 ⋆
                            R)) m3 := by
                        rw [tryXor_carve_scr] at hm3; exact sep_cast hm3 (by ac_rfl)
                      clear hm3; dsimp only
                      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEmitXor
                      refine ⟨maxA, F_cur, h.cur_vars.toNat, vs3.scratch_buf, _,
                        hmax2, hmax64, ha_lt, hb_lt, hcl_lt, hcv2,
                        by omega, by omega, xd1, by rwa [hscr3_eq], hm3_scr,
                        fun scr1 ma1 hl1 hp1 hp1_hi hseq1 hma1 => ?_⟩
                      have hg4 : (g_len + 4#64).toNat = g_len.toNat + 4 := by bv_omega
                      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEmitXor
                      refine ⟨maxA, F_cur, h.cur_vars.toNat, scr1, _,
                        hmax2, hmax64, hb_lt, ha_lt, hcl_lt, hcv2,
                        by omega, by omega, xd2,
                        by rwa [← hg4] at hseq1,
                        hma1, fun scr2 ma2 hl2 hp2 hp2_hi hseq2 hma2 => ?_⟩
                      have hg8 : (g_len + 4#64 + 4#64).toNat = g_len.toNat + 8 := by bv_omega
                      have hseq2' : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr2
                          (g_len + 4#64 + 4#64).toNat 0 := by
                        rw [hg4] at hseq2
                        rwa [hg8, show g_len.toNat + 8 = g_len.toNat + 4 + 4 by omega]
                      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEmitXor
                      refine ⟨maxA, F_cur, h.cur_vars.toNat, scr2, _,
                        hmax2, hmax64, hcl_lt, ha_lt, hb_lt, hcv2,
                        by omega, by omega, xd3, hseq2', hma2,
                        fun scr3 ma3 hl3 hp3 hp3_hi hseq3 hma3 => ?_⟩
                      have hg12 : (g_len + 4#64 + 4#64 + 4#64).toNat = g_len.toNat + 12 := by
                        bv_omega
                      rw [hg8] at hseq3
                      have hma3' : (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs
                          (vs3.set .scratch_buf scr3) ⋆ R) ma3 := by
                        rw [← tryXor_merge_scr h vs3 scr3]
                        exact sep_cast hma3 (by ac_rfl)
                      exact hJend (g_len + 4#64 + 4#64 + 4#64, ()) ma3 ⟨scr3, by omega,
                        by omega, by omega,
                        fun idx hidx => by
                          rw [hp3 idx (by rw [hg8]; omega), hp2 idx (by rw [hg4]; omega),
                            hp1 idx hidx, hscr3_eq],
                        fun idx hidx => by
                          rw [hp3_hi idx (by rw [hg8]; omega), hp2_hi idx (by rw [hg4]; omega),
                            hp1_hi idx (by omega), hscr3_eq],
                        by rwa [hg12, show g_len.toNat + 12 = g_len.toNat + 8 + 4 by omega], hma3'⟩
                    · exact hJend (g_len, ()) m3 ⟨vs3.scratch_buf, hlen3 .scratch_buf (by decide),
                        Nat.le_refl _, by omega,
                        fun _ _ => by rw [hsc3, hsc2, hsc1],
                        fun _ _ => by rw [hsc3, hsc2, hsc1],
                        by rw [hsc3, hsc2, hsc1]; exact hseq0,
                        by
                          rw [show ArrSet h congHasClauseKArrs
                              (vs3.set .scratch_buf vs3.scratch_buf) =
                              ArrSet h congHasClauseKArrs vs3 from
                            ArrSet.congr_vals fun t _ => by cases t <;> rfl]
                          exact hm3⟩
                · exact retNoop vs3 hlen3 hfr3' hmk3 m3 hm3
                }
              · exact retNoop vs2 hlen2 hfr2' hmk2 m2 hm2
              }
            · exact retNoop vs1 hlen1 hfr1 hmk1 m1 hm1
            }
          · intro J5 hJ5
            rw [wp_let_and_eq, wp_let_cmp_eq _ _ rfl]
            refine ⟨fun _ => hJ5 () m0 rfl, fun _ => ?_⟩
            rw [wp_let_cmp_eq _ _ rfl]
            exact ⟨fun _ => hJ5 () m0 rfl,
              fun _ => retNoop vs hlen (fun _ _ _ => rfl) hmk m0 hm0⟩
        · intro J4 hJ4
          rw [wp_let_and_eq, wp_let_cmp_eq _ _ rfl]
          refine ⟨fun _ => hJ4 () m0 rfl, fun _ => ?_⟩
          rw [wp_let_cmp_eq _ _ rfl]
          exact ⟨fun _ => hJ4 () m0 rfl,
            fun _ => retNoop vs hlen (fun _ _ _ => rfl) hmk m0 hm0⟩
      · intro J3 hJ3
        rw [wp_let_and_eq, wp_let_cmp_eq _ _ rfl]
        refine ⟨fun _ => hJ3 () m0 rfl, fun _ => ?_⟩
        rw [wp_let_cmp_eq _ _ rfl]
        exact ⟨fun _ => hJ3 () m0 rfl,
          fun _ => retNoop vs hlen (fun _ _ _ => rfl) hmk m0 hm0⟩
    · intro J2 hJ2
      rw [wp_let_cmp_eq _ _ rfl]
      exact ⟨fun _ => hJ2 (_, ()) m0 rfl, fun _ => hJ2 (_, ()) m0 rfl⟩
  · intro J1 hJ1
    rw [wp_let_cmp_eq _ _ rfl]
    exact ⟨fun _ => hJ1 (_, ()) m0 rfl, fun _ => hJ1 (_, ()) m0 rfl⟩
    }

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
