/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_signatures
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_refine_signatures`
(`Proofs.Sweep.kissat_sweep_refine_signatures`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

private c0_subexpr_slice! refSigHeadSlice from kissat_sweep_refine_signatures_body at [] cut
  [kSetup at [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_jnz, jnzF]]

private c0_subexpr! refSigAfterGuardsSub from kissat_sweep_refine_signatures_body at
  [to_call "kitten_max_vars", callSkip, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr_slice! refSigSetupSlice from refSigAfterGuardsSub at [] cut
  [kLoop at [to_group]]

private c0_subexpr! refSigLoopSub from refSigAfterGuardsSub at [to_group]

private c0_subexpr_slice! refSigLoopShellSlice from refSigLoopSub at [] cut
  [kIter at [to_group, body 0, to_jnz, jnzT]]

private c0_subexpr! refSigIterSub from refSigLoopSub at
  [to_group, body 0, to_jnz, jnzT]

private theorem refSig_arr_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepSimArrs vs =
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
       array (t := i64) h.sim_sig vs.sim_sig ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [sweepSimArrs, ArrSet.cons, ArrSet.nil, arrset_simp, array64_eq_array, sep_emp,
    sep_assoc]

private theorem refSig_arr_set_eq (h : FullHdr) (vs : ArrVals) (sig' : List (BitVec 64)) :
    ArrSet h sweepSimArrs { vs with sim_sig := sig' } =
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
       array (t := i64) h.sim_sig sig' ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf) :=
  refSig_arr_eq h _

private theorem refSig_perm_setup (H W S G ST KH KF KV KR R : Mem 64 → Prop) :
    (H ⋆ (W ⋆ S ⋆ G ⋆ (ST ⋆ (KH ⋆ KF ⋆ KV ⋆ KR))) ⋆ R) =
      (H ⋆ KH ⋆ (W ⋆ S ⋆ G ⋆ ST ⋆ KF ⋆ KV ⋆ KR ⋆ R)) := by
  ac_rfl

private theorem refSig_perm_in (H W S G S1 S2 KH KF KV KR R : Mem 64 → Prop) :
    (H ⋆ (W ⋆ S ⋆ G ⋆ ((S1 ⋆ S2) ⋆ (KH ⋆ KF ⋆ KV ⋆ KR))) ⋆ R) =
      (S ⋆ (W ⋆ S2 ⋆ KV ⋆ (H ⋆ G ⋆ S1 ⋆ KH ⋆ KF ⋆ KR ⋆ R))) := by
  ac_rfl

private theorem refSig_perm_out (H W S G S1 S2 KH KF KV KR R : Mem 64 → Prop) :
    (S ⋆ (W ⋆ S2 ⋆ KV ⋆ (H ⋆ G ⋆ S1 ⋆ KH ⋆ KF ⋆ KR ⋆ R))) =
      (H ⋆ (W ⋆ S ⋆ G ⋆ ((S1 ⋆ S2) ⋆ (KH ⋆ KF ⋆ KV ⋆ KR))) ⋆ R) := by
  ac_rfl

private theorem refSig_head_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {nv : BitVec 32} {h : FullHdr}
    {R0 R1 : Mem 64 → Prop} {m : Mem 64}
    {kSetup : Val i32 → Expr Val Cont []}
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hm : (Eq (h.At hp) ⋆ R0 ⋆ R1) m)
    (hRet : Q () m)
    (hk : ∀ mv : BitVec 32,
      mv = (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 →
      mv ≠ 0#32 → ¬(mv.toNat < nv.toNat) → wp Γ Q X (kSetup mv) m) :
    wp Γ Q X (refSigHeadSlice hp nv kSetup) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        ftactic => exact hk _ rfl (by assumption) (by assumption)

private theorem refSig_setup_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp pVals : BitVec 64} {bit_idx mv kmv knv : BitVec 32}
    {h : FullHdr} {khdr : List (BitVec 32)} (R1 : Mem 64 → Prop) {m : Mem 64}
    {kLoop : Val i64 → Val i64 → Val i64 → Val i32 → Val i64 → Val i64 → Expr Val Cont []}
    (hkh_len : khdr.length = 32)
    (h21 : ∀ hlt : 21 < khdr.length, khdr[21]'hlt = kmv)
    (h0 : ∀ hlt : 0 < khdr.length, khdr[0]'hlt = knv)
    (hpVals : (h.scratch_buf +
        BitVec.setWidth 64 ((1280 : BitVec 32) + (mv <<< OfNat.ofNat 1)) * 4) +
        BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * kmv) * 4 = pVals)
    (hm : (Eq (h.At hp) ⋆
      array (t := i32)
        (h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + (mv <<< OfNat.ofNat 1)) * 4)
        khdr ⋆ R1) m)
    (hk : ∀ mask : BitVec 64,
      wp Γ Q X (kLoop h.work_stk1 h.sim_sig
        (h.scratch_buf + BitVec.setWidth 64 (1280 : BitVec 32) * 4) knv pVals mask) m) :
    wp Γ Q X (refSigSetupSlice hp bit_idx mv kLoop) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      simp only [Nat.add_sub_cancel_left, Nat.sub_self]
      rw [h21 (by omega), h0 (by omega), hpVals]
      exact hk _

private theorem refSig_iter_wp {Γ : Env} {Q : Post []} {X : XPost}
    {pCone pSig pImp pVals : BitVec 64} {nv knv i : BitVec 32} {mask : BitVec 64}
    {cone_v k_imp : List (BitVec 32)} {kvals : List (BitVec 8)} {sig : List (BitVec 64)}
    {Ridle : Mem 64 → Prop} {ml : Mem 64} {Js : Cont [i32]}
    (hi_lt : i.toNat < nv.toNat)
    (hnv_cone : nv.toNat ≤ cone_v.length)
    (hnv_imp : nv.toNat ≤ k_imp.length)
    (hknv_vals : 2 * knv.toNat ≤ kvals.length)
    (hknv_31 : knv.toNat < 2 ^ 31)
    (hcone_sig : (cone_v[i.toNat]?.getD 0#32).toNat < sig.length)
    (hml : (array (t := i64) pSig sig ⋆
      (array (t := i32) pCone cone_v ⋆ array (t := i32) pImp k_imp ⋆
        array (t := i8) pVals kvals ⋆ Ridle)) ml)
    (hStep : ∀ sig' m', sig'.length = sig.length →
      (array (t := i64) pSig sig' ⋆
        (array (t := i32) pCone cone_v ⋆ array (t := i32) pImp k_imp ⋆
          array (t := i8) pVals kvals ⋆ Ridle)) m' →
      Js (i + 1, ()) m') :
    wp Γ Q X (refSigIterSub pCone pSig pImp knv pVals mask (Js, ()) i) ml := by
  unfold refSigIterSub
  let Rloop := array (t := i32) pCone cone_v ⋆ array (t := i32) pImp k_imp ⋆
    array (t := i8) pVals kvals ⋆ Ridle
  have hi_w64 : (i.setWidth 64).toNat = i.toNat := Common.bv32_setWidth64_toNat i
  have hi_ws_n : i.toNat < cone_v.length := by omega
  have hi_ws : (i.setWidth 64).toNat < cone_v.length := by rw [hi_w64]; exact hi_ws_n
  have hi_imp : (i.setWidth 64).toNat < k_imp.length := by rw [hi_w64]; omega
  have hgv_lt : (cone_v[(i.setWidth 64).toNat]'hi_ws).toNat < sig.length := by
    rw [List.getElem?_eq_getElem hi_ws_n, Option.getD_some] at hcone_sig
    simpa only [hi_w64] using hcone_sig
  have hgv_sig : ((cone_v[(i.setWidth 64).toNat]'hi_ws).setWidth 64).toNat < sig.length := by
    rw [Common.bv32_setWidth64_toNat]; exact hgv_lt
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (fun _ : List (BitVec 64) => ())
        (fun sig' m' => sig'.length = sig.length ∧ (array (t := i64) pSig sig' ⋆ Rloop) m')
        (fun _ sig' m' ⟨hsig', hm'⟩ => by
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic => exact hStep sig' m' hsig' hm')
        (fun Jif hJif => by
          refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
            (fun _ _ m' hm' => by
              rw [Blocks.get_here]; subst hm'
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ pk _ hpk hm_next
                  exact hJif pk _ ⟨hpk,
                    sep_cast hm_next (by dsimp only [Rloop]; simp only [sep_assoc])⟩)
            (fun Jelse hJelse => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i _ pk _ hpk hm_next
                    exact hJif pk _ ⟨hpk,
                      sep_cast hm_next (by dsimp only [Rloop]; simp only [sep_assoc])⟩
                · ftactic => exact hJelse () ml rfl
                · ftactic => exact hJelse () ml rfl))

private theorem refSig_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {pCone pSig pImp pVals : BitVec 64} {nv knv : BitVec 32} {mask : BitVec 64}
    {cone_v k_imp : List (BitVec 32)} {kvals : List (BitVec 8)} {sig0 : List (BitVec 64)}
    (Ridle : Mem 64 → Prop) {m : Mem 64}
    (hnv_cone : nv.toNat ≤ cone_v.length)
    (hnv_imp : nv.toNat ≤ k_imp.length)
    (hknv_vals : 2 * knv.toNat ≤ kvals.length)
    (hknv_31 : knv.toNat < 2 ^ 31)
    (hcone_sig : ∀ i < nv.toNat, (cone_v[i]?.getD 0#32).toNat < sig0.length)
    (hm0 : (array (t := i64) pSig sig0 ⋆
      (array (t := i32) pCone cone_v ⋆ array (t := i32) pImp k_imp ⋆
        array (t := i8) pVals kvals ⋆ Ridle)) m)
    (hDone : ∀ sig' m', sig'.length = sig0.length →
      (array (t := i64) pSig sig' ⋆
        (array (t := i32) pCone cone_v ⋆ array (t := i32) pImp k_imp ⋆
          array (t := i8) pVals kvals ⋆ Ridle)) m' →
      Q () m') :
    wp Γ Q X (refSigLoopSub nv pCone pSig pImp knv pVals mask) m := by
  rw [refSigLoopShellSlice_eq nv pCone pSig pImp knv pVals mask]
  let Rloop := array (t := i32) pCone cone_v ⋆ array (t := i32) pImp k_imp ⋆
    array (t := i8) pVals kvals ⋆ Ridle
  refine wp_loop_inv (ts := [i32])
    (fun (i, ()) ml => i.toNat ≤ nv.toNat ∧ ∃ sig : List (BitVec 64),
      sig.length = sig0.length ∧ (array (t := i64) pSig sig ⋆ Rloop) ml)
    (fun (i, ()) _ => nv.toNat - i.toNat) ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨Nat.zero_le _, sig0, rfl, hm0⟩
  · rintro Js ⟨i, ⟨⟩⟩ ml ⟨hi_le, sig, hsigL, hml⟩ hJ
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < nv.toNat := by assumption
          have hi1 : (i + 1).toNat = i.toNat + 1 :=
            Common.bv32_add1_bv_toNat (by have := nv.isLt; omega)
          exact refSig_iter_wp (Js := Js) hi_lt hnv_cone hnv_imp hknv_vals hknv_31
            (by rw [hsigL]; exact hcone_sig i.toNat hi_lt) hml fun sig' m' hsig' hm' =>
            hJ (i + 1, ()) m' (by dsimp only; rw [hi1]; omega)
              ⟨by rw [hi1]; omega, sig', hsig'.trans hsigL, hm'⟩
      · ftactic => exact hDone sig ml hsigL hml

/-- FrameCalc WP soundness proof for `kissat_sweep_refine_signatures`. -/
public theorem kissat_sweep_refine_signatures_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X, sweepRefineSigSpec args m Q X →
      Func.wp Γ kissat_sweep_refine_signatures_body args m Q X := by
  rintro ⟨hp, nv, bit_idx, ⟨⟩⟩ m Q X
    ⟨h, vs, R, _hmv_lt, hcap_lt, hcv_le, hlen, heff, hnv_L, hknv_eff, hnv_mx, hcone, hm, hQ⟩
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hlen .sim_sig (by decide)
  have hws_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  refine func_wp_eq (refSigHeadSlice_eq hp nv bit_idx) ?_
  refine refSig_head_wp hMaxV hm (hQ vs.sim_sig m hsig_len (by simpa using hm)) ?_
  intro mv hmv_def hmv_nz _hnv_le
  have hmaxV_pos : 0 < kittenMaxVars h.scratch_cap.toNat :=
    Nat.pos_of_ne_zero fun hz => hmv_nz (by simp [hmv_def, hz])
  have hmin_scr : kittenMinScr ≤ h.scratch_cap.toNat := (kittenMaxVars_pos_bounds hmaxV_pos).1
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L vs.scratch_buf
  let E := kittenSubOf L ks.max_v.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hmin_scr hcap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin_scr
  have hmv_eq : mv = L.mv32 := hmv_def.trans (sim_mv32_eq hmin_scr)
  have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
  have hE_eff : E.effV = ks.max_v.toNat := kittenSubOf_effV heff
  have hE_mv : ks.max_v = E.mv32 := by dsimp only [E, KittenSub.mv32]; rw [hE_eff]; simp
  have hE_eq : kittenSubOfSlab L (vs.scratch_buf.drop L.k6Base) = E := rfl
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hdrop : (vs.scratch_buf.drop L.k6Base).length = E.cap.slabLen := by
    rw [List.length_drop, hscr_L, kittenSubOf_cap L ks.max_v.toNat]
    unfold KittenLayout.scrLen KittenLayout.slabLen; omega
  have hsh_ks : ks.ShapesOk E := kittenShapesOk_ofSlabAt_eq hE hdrop
  have hkh_len : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh_ks.hdrTail_len
  have htk_len : (vs.scratch_buf.take L.k6Base).length = L.k6Base :=
    List.length_take_of_le (by rw [hscr_L]; unfold KittenLayout.scrLen; omega)
  have h1280_le : 1280 ≤ (vs.scratch_buf.take L.k6Base).length := by
    rw [htk_len]; unfold KittenLayout.k6Base; omega
  let scr_tk := vs.scratch_buf.take L.k6Base
  have himp_split : array (t := i32) h.scratch_buf scr_tk =
      (array (t := i32) h.scratch_buf (scr_tk.take 1280) ⋆
       array (t := i32) (h.scratch_buf + BitVec.setWidth 64 (1280 : BitVec 32) * 4)
         (scr_tk.drop 1280)) := by
    conv => lhs; rw [← List.take_append_drop 1280 scr_tk]
    rw [array_append, List.length_take_of_le h1280_le]; rfl
  have hfl_addr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oFlags) =
      BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf := by
    rw [Nat.mul_comm 4 E.oFlags, BitVec.add_comm]
  have hvl_addr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) =
      BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by
    rw [Nat.mul_comm 4 E.oVals, BitVec.add_comm]
  have hkPtr : h.scratch_buf +
      BitVec.setWidth 64 ((1280 : BitVec 32) + (mv <<< OfNat.ofNat 1)) * 4 =
      L.kPtr h.scratch_buf := by
    rw [hmv_eq]; exact sim_kPtr_eq L hL h.scratch_buf
  rw [refSig_arr_eq, array_scratch_eq_kitten hL hscr_L, hE_eq, kittenMem_eq_sim] at hm
  change wp Γ Q X (refSigAfterGuardsSub hp nv bit_idx mv) m
  rw [refSigSetupSlice_eq hp nv bit_idx mv]
  have hpVals : (h.scratch_buf +
      BitVec.setWidth 64 ((1280 : BitVec 32) + (mv <<< OfNat.ofNat 1)) * 4) +
      BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32) * 4 =
      BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by
    rw [hkPtr]; exact (swp_ptr_vals (L.kPtr h.scratch_buf) hE).trans hvl_addr
  let Rsetup := array (t := i32) h.work_stk1 vs.work_stk1 ⋆
    array (t := i64) h.sim_sig vs.sim_sig ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
    array (t := i32) h.scratch_buf scr_tk ⋆
    array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
    array (t := i8) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
    kittenSimRest E (L.kPtr h.scratch_buf) ks ⋆ R
  refine refSig_setup_wp Rsetup (kmv := E.mv32) (knv := ks.nv) (khdr := kittenHdrWords ks)
    hkh_len (fun _ => hE_mv) (fun _ => rfl) hpVals
    (by rw [hkPtr]; exact sep_cast hm (refSig_perm_setup _ _ _ _ _ _ _ _ _ _)) ?_
  intro mask
  let Ridle := Eq (h.At hp) ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
    array (t := i32) h.scratch_buf (scr_tk.take 1280) ⋆
    array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
    array (t := i32) (BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf) ks.flags ⋆
    kittenSimRest E (L.kPtr h.scratch_buf) ks ⋆ R
  refine refSig_loop_wp (cone_v := vs.work_stk1) (k_imp := scr_tk.drop 1280)
    (kvals := ks.vals) (sig0 := vs.sim_sig) Ridle (by rw [hws_len]; exact hnv_mx)
    (by rw [List.length_drop, htk_len]; unfold KittenLayout.k6Base
        change nv.toNat ≤ L.maxV at hnv_L; omega)
    (by rw [hsh_ks.vals_len, hE_eff]; change ks.nv.toNat ≤ ks.max_v.toNat at hknv_eff; omega)
    (by have := hL.2.1; have h1 : ks.max_v.toNat ≤ L.maxV := heff.2.1
        change ks.nv.toNat ≤ ks.max_v.toNat at hknv_eff; omega)
    (fun i hi => by rw [hsig_len]; exact Nat.lt_of_lt_of_le (hcone i hi) hcv_le)
    (by dsimp only [scr_tk] at hm himp_split
        rw [himp_split, hfl_addr, hvl_addr] at hm
        exact sep_cast hm (refSig_perm_in _ _ _ _ _ _ _ _ _ _ _)) ?_
  intro sig' m' hsig' hm'
  refine hQ sig' m' (hsig'.trans hsig_len) ?_
  rw [refSig_arr_set_eq, array_scratch_eq_kitten hL hscr_L, hE_eq, kittenMem_eq_sim, himp_split,
    hfl_addr, hvl_addr]
  exact sep_cast hm' (refSig_perm_out _ _ _ _ _ _ _ _ _ _ _)

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
