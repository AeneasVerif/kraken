/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_propagate
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropLoop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_propagate` (`Proofs.Definition.*`)

Provides both:
- `kissat_def_kitten_propagate_wp_framed` over any `Fr : Fa1Frame`
- `kissat_def_kitten_propagate_wp` against `defKittenPropagateSpec`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private theorem dk6_inv_of_set_prop {scr : List (BitVec 32)} {qp' : BitVec 32}
    (hok : FidK6BufOk scr) (hinv : DefK6Inv scr) :
    DefK6Inv (scr.set fkhProp qp') ∧ DefK6OrigPres scr (scr.set fkhProp qp') := by
  have hne : ∀ idx, idx ≠ fkhProp → (scr.set fkhProp qp')[idx]? = scr[idx]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hcl_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      (scr.set fkhProp qp')[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      (scr.set fkhProp qp')[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      (scr.set fkhProp qp')[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? :=
    fun _ _ => ⟨hne _ (by unfold fkhProp; omega), hne _ (by unfold fkhProp; omega),
      hne _ (by unfold fkhProp; omega)⟩
  have har_eq : ∀ k, (scr.set fkhProp qp')[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? =
      scr[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? :=
    fun _ => hne _ (by unfold fkhProp; omega)
  have hsz_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      dk6Sz (scr.set fkhProp qp') cid = dk6Sz scr cid := fun cid h => by
    dsimp only [dk6Sz, dk6Meta]; rw [hne fkhMaxV (by decide), (hcl_eq cid h).2.1]
  have hlit_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ k,
      dk6Lit (scr.set fkhProp qp') cid k = dk6Lit scr cid k := fun cid h k => by
    dsimp only [dk6Lit, dk6Off]; rw [hne fkhMaxV (by decide), (hcl_eq cid h).1]
    have : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
        (scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]?.getD 0#32).toNat + k ≠
        fkhProp := by unfold fkhProp; omega
    exact congrArg (fun o => (o.getD 0#32).toNat) (hne _ this)
  have hbuf' : FidK6BufOk (scr.set fkhProp qp') :=
    fidK6BufOk_of_pres hok List.length_set (hne fkhMaxV (by decide)) (hne fkhNc (by decide))
      (hne fkhAlen (by decide)) (hne fkhAcap (by decide))
      (fun cid h => ⟨(hcl_eq cid h).1, by rw [(hcl_eq cid h).2.1], by rw [(hcl_eq cid h).2.1],
        (hcl_eq cid h).2.2⟩)
  refine ⟨⟨hbuf',
    dk6_clauses_congr (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
      (hne _ (by decide)) (hne _ (by decide)) hcl_eq (fun k _ => har_eq k) hinv.2.1,
    dk6_units_congr (hne _ (by decide))
      (by rw [hne fkhNc (by decide)]; exact Nat.le_refl _) (hne _ (by decide))
      (fun _ _ => hne _ (by unfold fkhProp; omega))
      (fun cid h => by rw [(hcl_eq cid h).2.1]) hinv.2.2.1,
    let ⟨chs, hch⟩ := hinv.2.2.2.1
    ⟨chs, dk6_watches_congr (hne _ (by decide)) (hne _ (by decide))
      (by rw [hne fkhNc (by decide)]; exact Nat.le_refl _)
      (fun _ _ => ⟨hne _ (by unfold fkhProp; omega), hne _ (by unfold fkhProp; omega)⟩)
      (fun _ _ => ⟨hne _ (by unfold fkhProp; omega), hne _ (by unfold fkhProp; omega)⟩)
      (fun cid h => ⟨hsz_eq cid h, fun _ => ⟨hlit_eq cid h 0, hlit_eq cid h 1⟩⟩) hch⟩,
    dk6_trail_congr (hne _ (by decide)) (hne _ (by decide))
      (by rw [hne fkhNc (by decide)]; exact Nat.le_refl _)
      (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
      (fun _ _ => ⟨hne _ (by unfold fkhProp; omega), hne _ (by unfold fkhProp; omega)⟩)
      (fun _ _ => hne _ (by unfold fkhProp; omega))
      (fun _ _ => hne _ (by unfold fkhProp; omega))
      (fun cid h => ⟨hsz_eq cid h, fun j hj => ⟨j, hj, hlit_eq cid h j⟩, fun l ⟨m, hm, hlm⟩ =>
        ⟨m, by rw [hsz_eq cid h]; exact hm, by rw [hlit_eq cid h m]; exact hlm⟩⟩)
      hinv.2.2.2.2.1,
    dk6_flagsClean_congr (hne _ (by decide)) (hne _ (by decide))
      (fun _ _ => by rw [hne _ (by unfold fkhProp; omega)]) hinv.2.2.2.2.2⟩,
    ⟨hne fkhOrigNc (by decide), hne fkhMaxV (by decide), fun cid hcid => by
      have hcid_nc : cid < (scr[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hcid hinv.2.1.2.1
      refine ⟨by dsimp only [dk6Aux]; rw [hne fkhMaxV (by decide), (hcl_eq cid hcid_nc).2.2],
        hsz_eq cid hcid_nc, fun k hk => ⟨k, by rw [hsz_eq cid hcid_nc]; exact hk,
          hlit_eq cid hcid_nc k⟩⟩⟩⟩

private def PropJoinInv (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (scr0 : List (BitVec 32)) (mv : BitVec 32) : Mem 64 → Prop :=
  fun m1 => ∃ scrb : List (BitVec 32),
    FidPropKeep scr0 mv.toNat scrb ∧
    (DefK6Inv scr0 → DefK6Inv scrb ∧ DefK6OrigPres scr0 scrb) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) m1

private c0_subexpr_slice! propPrologueSub from kissat_def_kitten_propagate_body at []
  cut [cont at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]]

private theorem prop_prologue_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {scr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {cont : Val i64 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val i32 → Expr Val Cont [i32]}
    (hok : FidK6BufOk scr0)
    (h4214 : 4214 < scr0.length) (h4192 : 4192 < scr0.length)
    (h4193 : 4193 < scr0.length) (h4207 : 4207 < scr0.length)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R) m0)
    (hret_noop : Q (4294967295#32, ()) m0)
    (hCont : (scr0[4192]'h4192).toNat ≤ (scr0[4214]'h4214).toNat →
      wp Γ Q X (cont h.scratch_buf (scr0[4214]'h4214) (scr0[4192]'h4192)
        (scr0[4193]'h4193) (scr0[4207]'h4207) ((scr0[4214]'h4214) <<< 2)
        (4224 + 5 * (scr0[4214]'h4214)) (4224 + 9 * (scr0[4214]'h4214))
        (4224 + 11 * (scr0[4214]'h4214)) (4224 + 13 * (scr0[4214]'h4214))
        (4224 + 21 * (scr0[4214]'h4214)) (4224 + 29 * (scr0[4214]'h4214))
        (4224 + 33 * (scr0[4214]'h4214)) (4224 + 45 * (scr0[4214]'h4214))
        (4224 + 47 * (scr0[4214]'h4214))) m0) :
    wp Γ Q X (propPrologueSub hp cont) m0 := by
  have hmv_lo : 256 ≤ (scr0[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi : (scr0[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hnc_le := fidK6BufOk_nc_le hok
  have hmv_eq : scr0[fkhMaxV]?.getD 0#32 = scr0[4214]'h4214 := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hnc_eq : scr0[fkhNc]?.getD 0#32 = scr0[4193]'h4193 := by
    unfold fkhNc; rw [List.getElem?_eq_getElem h4193, Option.getD_some]
  rw [hmv_eq] at hmv_lo hmv_hi hnc_le
  rw [hnc_eq] at hnc_le
  unfold propPrologueSub
  sym =>
    fsteps_nogrp
    ftactic =>
      have hnot : ¬ (scr0[16856 / 4]).toNat < (scr0[16768 / 4]).toNat := by assumption
      change ¬ (scr0[4214]'h4214).toNat < (scr0[4192]'h4192).toNat at hnot
      exact hCont (by omega)

/-- Framed FrameCalc WP soundness proof of `kissat_def_kitten_propagate` parameterized by
`Fr : Fa1Frame`. -/
private theorem kissat_def_kitten_propagate_wp_framed (Γ : Env) (Fr : Fa1Frame)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr)) :
    ∀ a m Q X, fa1KittenPropagateSpecWith Fr a m Q X →
      Func.wp Γ kissat_def_kitten_propagate_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, scr0, R, hok, hFr, hm0, hQ⟩
  have hmin : fidK6MinLen ≤ scr0.length := fidK6BufOk_min_len hok
  have hmv_lo : 256 ≤ (scr0[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi : (scr0[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok
  have hcap_lt : scr0.length < 2 ^ 30 := fidK6BufOk_len_lt hok
  have hnc_le := fidK6BufOk_nc_le hok
  have h4214 : 4214 < scr0.length := by unfold fidK6MinLen at hmin; omega
  have h4192 : 4192 < scr0.length := by omega
  have h4193 : 4193 < scr0.length := by omega
  have h4207 : 4207 < scr0.length := by omega
  have h4196 : 4196 < scr0.length := by omega
  let mv := scr0[4214]'h4214
  let nv := scr0[4192]'h4192
  let nc := scr0[4193]'h4193
  let acap := scr0[4207]'h4207
  have hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hnv_eq : scr0[fkhNv]?.getD 0#32 = nv := by
    unfold fkhNv; rw [List.getElem?_eq_getElem h4192, Option.getD_some]
  have hac_eq : scr0[fkhAcap]?.getD 0#32 = acap := by
    unfold fkhAcap; rw [List.getElem?_eq_getElem h4207, Option.getD_some]
  have hnc_eq : scr0[fkhNc]?.getD 0#32 = nc := by
    unfold fkhNc; rw [List.getElem?_eq_getElem h4193, Option.getD_some]
  rw [hmv_eq] at hmv_lo hmv_hi hfit hnc_le
  rw [hac_eq] at hfit
  rw [hnc_eq] at hnc_le
  have hbge : 4224 + 47 * mv.toNat ≤ scr0.length := by omega
  have hret_noop : Q (4294967295#32, ()) m0 :=
    hQ 4294967295#32 scr0 m0 hok rfl (fun _ _ => rfl) rfl rfl (fun _ _ _ => rfl) rfl rfl
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (Nat.le_refl _) (fun _ _ => rfl)
      (fun hinv => ⟨hinv, dk6_origPres_refl scr0, fun hne => absurd rfl hne⟩) hm0
  unfold Func.wp
  rw [propPrologueSub_eq]
  refine prop_prologue_wp hok h4214 h4192 h4193 h4207 hm0 hret_noop ?_
  intro hnv_le
  change nv.toNat ≤ mv.toNat at hnv_le
  have hq_ret : ∀ r (scrb : List (BitVec 32)) mb, FidPropKeep scr0 mv.toNat scrb →
      DefK6PropPost scr0 r scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → Q (r, ()) mb := by
    intro r scrb mb hkb hsem hmb
    refine hQ r scrb mb hkb.buf hkb.len hkb.lo hkb.origNc hkb.lvl hkb.mid1 hkb.tlim hkb.acap
      hkb.mid2 hkb.hi hkb.nc_le (fun cid hcid => ?_) hsem hmb
    rw [hmv_eq]; exact (hkb.cl_old cid hcid).2.2
  clear hQ hret_noop
  refine wp_loop_group (ts := [i64])
    (fun rem (ticks, ()) m => ∃ scrl : List (BitVec 32), ∃ qp : BitVec 32,
      scrl[4196]? = some qp ∧ FidPropKeep scr0 mv.toNat scrl ∧
      (DefK6Inv scr0 → DefK6Inv scrl ∧ DefK6OrigPres scr0 scrl) ∧
      rem = mv.toNat - qp.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) m)
    ?_ (fun L1 hL1 => by
      sym =>
        fsteps
        ftactic =>
          exact hL1 (mv.toNat - (scr0[4196]'h4196).toNat) (0#64, ()) m0
            ⟨scr0, scr0[4196]'h4196, List.getElem?_eq_getElem h4196,
              fidPropKeep_refl hok, fun hinv => ⟨hinv, dk6_origPres_refl scr0⟩, rfl, hm0⟩)
  rintro L1 rem ⟨ticks, ⟨⟩⟩ m hL1 ⟨scrl, qp, h4196_eq, hkl, hseml, hrem, hml⟩
  subst hrem
  have hll : scrl.length = scr0.length := hkl.len
  have h4196_l : 4196 < scrl.length := by omega
  have h4197_l : 4197 < scrl.length := by omega
  have hqp_eq : scrl[4196]'h4196_l = qp := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem]; exact h4196_eq
  exact (by
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join0 (PropJoinInv h hp R scr0 mv)
              (fun _ mb ⟨scrb, hkb, hsemb, hmb⟩ => by
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact fidProp_call_add_ticks hTicks hmv_eq hFr hmin hmb hkb
                      (fun tk' mc hkc _ hmc =>
                        hq_ret 4294967295#32 _ mc hkc (fun hinv0 => by
                          have ⟨hinvb, horigb⟩ := hsemb hinv0
                          have ⟨hinvc, horigc⟩ := dk6_inv_of_set_ticks (tk := tk') hkb.buf hinvb
                          exact ⟨hinvc, dk6_origPres_trans horigb horigc,
                            fun hne => absurd rfl hne⟩) hmc))
              ?_
            intro J1 hJ1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hqp_lt : qp.toNat < mv.toNat := by
                    have hhc : (scrl[16784 / 4]).toNat < mv.toNat := by assumption
                    change (scrl[4196]'h4196_l).toNat < mv.toNat at hhc
                    rwa [hqp_eq] at hhc
                  have hqp1 : (qp + 1#32).toNat = qp.toNat + 1 := fa1_bv32_add1 (by omega)
                  have h4196_1 : ∀ x : List (BitVec 32),
                      x = scrl.set (16784 / 4) (scrl[4196] + 1#32) →
                      x[4196]? = some (qp + 1#32) := fun x hx => by
                    subst hx
                    change (scrl.set 4196 (scrl[4196] + 1#32))[4196]? = some (qp + 1#32)
                    rw [List.getElem?_set_self h4196_l, hqp_eq]
                  have hset_eq : ∀ x : List (BitVec 32),
                      x = scrl.set (16784 / 4) (scrl[4196] + 1#32) →
                      x = scrl.set fkhProp (qp + 1#32) := fun x hx => by
                    rw [hx, hqp_eq]; rfl
                  have hk_p : ∀ x : List (BitVec 32),
                      x = scrl.set (16784 / 4) (scrl[4196] + 1#32) →
                      FidPropKeep scr0 mv.toNat x := fun x hx => by
                    rw [hset_eq x hx]; exact fidPropKeep_set_noncl hmv_eq hkl (Or.inl rfl)
                  have hsem_p : ∀ x : List (BitVec 32),
                      x = scrl.set (16784 / 4) (scrl[4196] + 1#32) →
                      (DefK6Inv scr0 → DefK6Inv x ∧ DefK6OrigPres scr0 x) := fun x hx hinv0 => by
                    rw [hset_eq x hx]
                    have ⟨hinvl, horigl⟩ := hseml hinv0
                    have ⟨hinvp, horigp⟩ := dk6_inv_of_set_prop (qp' := qp + 1#32) hkl.buf hinvl
                    exact ⟨hinvp, dk6_origPres_trans horigl horigp⟩
                  refine hL1 (mv.toNat - (qp + 1#32).toNat) (ticks, ()) _ (by omega)
                    ⟨_, qp + 1#32, h4196_1 _ (by assumption), hk_p _ (by assumption),
                      hsem_p _ (by assumption), rfl, by framecalc⟩
              · ftactic =>
                  have hqp_lt : qp.toNat < mv.toNat := by
                    have hhc : (scrl[4196]'h4196_l).toNat < mv.toNat := by assumption
                    rwa [hqp_eq] at hhc
                  have hqp_te : qp.toNat < (scrl[4197]'h4197_l).toNat := by
                    have hhc : (scrl[4196]'h4196_l).toNat < (scrl[4197]'h4197_l).toNat := by
                      assumption
                    rwa [hqp_eq] at hhc
                  have hqp1 : (qp + 1#32).toNat = qp.toNat + 1 := fa1_bv32_add1 (by omega)
                  have htr_lt : 4224 + 5 * mv.toNat + qp.toNat < scrl.length := by
                    rw [hll]; omega
                  let plit := scrl[4224 + 5 * mv.toNat + qp.toNat]'htr_lt
                  have hplit_raw : ∀ h',
                      scrl[4224 + 5 * mv.toNat + (scrl[4196]'h4196_l).toNat]'h' = plit := by
                    intro h'; dsimp only [plit]; simp only [hqp_eq]
                  have hplit_lt : plit.toNat < 2 * nv.toNat := by
                    have hnot : ¬ (nv <<< 1#32).toNat ≤
                        (scrl[4224 + 5 * mv.toNat + (scrl[4196]'h4196_l).toNat]'(by
                          rw [hqp_eq]; exact htr_lt)).toNat := by assumption
                    rw [hplit_raw, fa1_bv32_shl1 (x := nv) (by omega)] at hnot; omega
                  let flit := plit ^^^ 1#32
                  have hflit_lt : flit.toNat < 2 * nv.toNat :=
                    fa1_bv32_xor1_lt plit hplit_lt
                  have h4196_1 : ∀ x : List (BitVec 32),
                      x = scrl.set 4196 (scrl[4196] + 1#32) →
                      x[4196]? = some (qp + 1#32) := fun x hx => by
                    subst hx
                    rw [List.getElem?_set_self h4196_l, hqp_eq]
                  have h4196_p := h4196_1 _ (by assumption)
                  have hset_eq : ∀ x : List (BitVec 32),
                      x = scrl.set 4196 (scrl[4196] + 1#32) →
                      x = scrl.set fkhProp (qp + 1#32) := fun x hx => by
                    rw [hx, hqp_eq]; rfl
                  have hk_p : ∀ x : List (BitVec 32),
                      x = scrl.set 4196 (scrl[4196] + 1#32) →
                      FidPropKeep scr0 mv.toNat x := fun x hx => by
                    rw [hset_eq x hx]; exact fidPropKeep_set_noncl hmv_eq hkl (Or.inl rfl)
                  have hk_p' := hk_p _ (by assumption)
                  have hset_p := hset_eq _ (by assumption)
                  have hmv4 : (mv <<< 2#32).toNat = 4 * mv.toNat :=
                    fa1_bv32_shl2 (x := mv) (by omega)
                  let flit_raw := scrl[4224 + 5 * mv.toNat + (scrl[4196]'h4196_l).toNat]'(by
                    rw [hqp_eq]; exact htr_lt) ^^^ 1#32
                  have hflit_raw_eq : flit_raw = flit := by
                    dsimp only [flit_raw, flit]; rw [hplit_raw]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine fidProp_watch_loop_wp Γ Fr h hp R Q X scr0 _ (mv <<< 2#32)
                        flit_raw _ ticks L1 _ hTicks hAssign hFr hok h4214 hmv_lo hmv_hi hnv_le
                        hnc_le hfit hbge hcap_lt hmv4 (hflit_raw_eq.symm ▸ hflit_lt) hk_p' ?_ ?_
                        (fun scrb ticks' mb hkb hsemb h4196b hmb => by
                          sym =>
                            fsteps
                            ftactic =>
                              exact hL1 (mv.toNat - (qp + 1#32).toNat) (ticks', ()) mb
                                (by omega)
                                ⟨scrb, qp + 1#32, h4196b.trans h4196_p, hkb, hsemb, rfl, hmb⟩)
                        hq_ret
                      · intro hinv0
                        have ⟨hinvl, horigl⟩ := hseml hinv0
                        have ⟨hinvp, horigp⟩ := dk6_inv_of_set_prop (qp' := qp + 1#32) hkl.buf hinvl
                        have hmvl := fidPropKeep_mv hmv_eq hkl
                        have hnvl : scrl[fkhNv]?.getD 0#32 = nv := by
                          rw [hkl.lo fkhNv (by decide), hnv_eq]
                        have hqp_te' : qp.toNat < (scrl[fkhTrlEnd]?.getD 0#32).toNat := by
                          unfold fkhTrlEnd
                          rw [List.getElem?_eq_getElem h4197_l, Option.getD_some]; exact hqp_te
                        have htr_i := hinvl.2.2.2.2.1.2.2.2.2.2.1 qp.toNat hqp_te'
                        rw [hmvl] at htr_i
                        have hplit_gd : scrl[4224 + 5 * mv.toNat + qp.toNat]?.getD 0#32 = plit := by
                          dsimp only [plit]; rw [List.getElem?_eq_getElem htr_lt, Option.getD_some]
                        have hflit_n : flit.toNat = plit.toNat ^^^ 1 := by
                          dsimp only [flit]; rw [fa1_bv32_xor1_toNat, fa1_nat_xor1_eq]
                        have hfalse_l :
                            scrl[4224 + 9 * mv.toNat + flit.toNat]?.getD 0#32 = 2#32 := by
                          rw [hflit_n, ← hplit_gd]; exact htr_i.2.2.1
                        have hfalse_p :
                            (scrl.set fkhProp (qp + 1#32))[4224 + 9 * mv.toNat +
                              flit.toNat]?.getD 0#32 = 2#32 := by
                          rw [List.getElem?_set_ne (by unfold fkhProp; omega)]; exact hfalse_l
                        have hinit := propWatchSem_init (scr0 := scr0) (nc0 := nc) (flit := flit)
                          (by rw [List.getElem?_set_ne (by decide)]; exact hmvl) hnc_le hmv_hi hinvp
                          (dk6_origPres_trans horigl horigp)
                          (by rw [List.getElem?_set_ne (by decide), hnvl]; exact hflit_lt) hfalse_p
                        have hfin : ∀ (x : List (BitVec 32)),
                            x = scrl.set fkhProp (qp + 1#32) →
                            ∀ h', PropWatchSem scr0 x mv nc flit_raw 4294967295#32
                              (x[4224 + 11 * mv.toNat + flit_raw.toNat]'h') := by
                          rintro x rfl h'
                          have hwh_eq :
                              (scrl.set fkhProp (qp + 1#32))[4224 + 11 * mv.toNat +
                                flit_raw.toNat]'h' =
                              (scrl.set fkhProp (qp + 1#32))[4224 + 11 * mv.toNat +
                                flit.toNat]?.getD 0#32 := by
                            rw [List.getElem?_eq_getElem (by rw [List.length_set, hll]; omega),
                              Option.getD_some]
                            simp only [hflit_raw_eq]
                          rw [hwh_eq]; exact hflit_raw_eq.symm ▸ hinit
                        exact hfin _ hset_p _
                      · framecalc
              · ftactic => exact ⟨scrl, hkl, hseml, hml⟩
              · ftactic => exact ⟨scrl, hkl, hseml, hml⟩)

/-- FrameCalc WP soundness proof of `kissat_def_kitten_propagate` against
`defKittenPropagateSpec`. -/
public theorem kissat_def_kitten_propagate_wp (Γ : Env)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" defKittenAddTicksSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign" defKittenAssignSpec) :
    ∀ a m Q X, defKittenPropagateSpec a m Q X →
      Func.wp Γ kissat_def_kitten_propagate_body a m Q X :=
  fun a m Q X hs =>
    kissat_def_kitten_propagate_wp_framed Γ (fun _ _ _ _ => True)
      (fun a m Q X ⟨h, scr, R, hmin, _, hm, hQ⟩ => hTicks a m Q X ⟨h, scr, R, hmin, hm, hQ⟩)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ =>
        hAssign a m Q X ⟨h, scr, R, hok, hm, fun scr' m' h1 h2 _ h3 hm' => hQ scr' m' h1 h2 h3 hm'⟩)
      a m Q X (defKittenPropagateSpec_le_with a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
