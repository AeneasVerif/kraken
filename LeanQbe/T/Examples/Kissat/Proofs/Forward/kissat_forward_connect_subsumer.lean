/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_forward_connect_subsumer`
(`Proofs.Forward.kissat_forward_connect_subsumer`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## Pure Arithmetic, Header & Abstract Frame Helpers -/

private theorem bv32_zext64_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat :=
  Common.bv32_setWidth64_toNat x

private theorem bv32_add1_eq {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hx

private theorem zext32_add2_toNat (w : BitVec 32) :
    (BitVec.setWidth 64 w + 2#64).toNat = w.toNat + 2 := by
  have hw := w.isLt
  rw [BitVec.toNat_add, bv32_zext64_eq]
  change (w.toNat + 2) % 2 ^ 64 = w.toNat + 2
  exact Nat.mod_eq_of_lt (by omega)

private theorem zext32_add3_add_toNat (w k : BitVec 32) :
    (BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 k).toNat = w.toNat + 3 + k.toNat := by
  have hw := w.isLt; have hk := k.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, bv32_zext64_eq, bv32_zext64_eq]
  have h1 : (w.toNat + (3#64).toNat) % 2 ^ 64 = w.toNat + 3 := by
    change (w.toNat + 3) % 2 ^ 64 = w.toNat + 3; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]; exact Nat.mod_eq_of_lt (by omega)

private theorem getElem_congr_idx {α : Type} {xs : List α} {i j : Nat}
    (h : i = j) (hi : i < xs.length) (hj : j < xs.length) :
    xs[i]'hi = xs[j]'hj := by subst h; rfl

private theorem fullHdr_set_self (h : FullHdr) :
    (((h.set_oom h.oom).set_wlen h.wlen).set_wusable h.wusable) = h := by
  cases h; rfl

private theorem fullHdr_set_oom_self (h : FullHdr) (wl wu : BitVec 64) :
    (((h.set_oom h.oom).set_wlen wl).set_wusable wu) =
      ((h.set_wlen wl).set_wusable wu) := by
  cases h; rfl

private theorem fullHdr_set_oom_comm (h : FullHdr) (oom wl wu : BitVec 64) :
    (((h.set_oom oom).set_wlen wl).set_wusable wu) =
      (((h.set_wlen wl).set_wusable wu).set_oom oom) := by
  cases h; rfl

private theorem connectSubsumer_hdr_garb_false {x : BitVec 32}
    (h : (x &&& (524288#32 ||| 4194304#32)) = 0#32) : (x &&& 0x00080000#32) = 0#32 := by
  have hsub : ((524288#32 ||| 4194304#32) &&& 0x00080000#32) = 0x00080000#32 := by decide
  calc (x &&& 0x00080000#32)
      = (x &&& ((524288#32 ||| 4194304#32) &&& 0x00080000#32)) := by rw [hsub]
    _ = ((x &&& (524288#32 ||| 4194304#32)) &&& 0x00080000#32) := by rw [BitVec.and_assoc]
    _ = 0#32 := by rw [h]; decide

private theorem connectSubsumer_sz_mask {sz : BitVec 32} (hlt : sz.toNat < 2 ^ 31) :
    ((sz &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    (sz &&& 0x7FFFFFFF#32) = sz := by
  have h1 : (sz &&& 0x7FFFFFFF#32) = sz := fwd_bv32_mask_7fffffff_eq hlt
  refine ⟨?_, h1⟩
  rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 by decide]
  simp

private theorem connectSubsumer_ok_update {h : FullHdr}
    {fl ar wvec wstk wsort occ wvec' wstk' wsort' occ' : List (BitVec 32)}
    {oom' wlen' wusable' : BitVec 64}
    (hok : ConnectSubsumerOk h fl ar wvec wstk wsort occ)
    (hwl' : wlen'.toNat ≤ h.wcap.toNat)
    (hwv' : wvec'.length = 4 * h.max_vars.toNat)
    (hws' : wstk'.length = h.wcap.toNat)
    (hso' : wsort'.length = 2 * h.max_vars.toNat)
    (hocc' : occ'.length = 2 * h.max_vars.toNat) :
    ConnectSubsumerOk (((h.set_oom oom').set_wlen wlen').set_wusable wusable')
      fl ar wvec' wstk' wsort' occ' :=
  ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.wcap_lt, hok.cur_vars_le, hok.arena_len_le,
   hwl', hok.fl_len, hok.ar_len, hwv', hws', hso', hocc', hok.dense_nz⟩

private theorem fcs_perm2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by framecalc

private theorem fcs_perm3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m := by framecalc

private theorem fcs_perm_entry {Hd Fl Ar Wv Ws So Oc Fr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ Fl ⋆ Ar ⋆ Wv ⋆ Ws ⋆ So ⋆ Oc ⋆ Fr ⋆ R) m) :
    (Hd ⋆ (Ar ⋆ (Fl ⋆ Wv ⋆ Ws ⋆ So ⋆ Oc ⋆ Fr ⋆ R))) m := by framecalc

private theorem fcs_perm_scan {Hd Fl Ar Wv Ws So Oc Fr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ Fl ⋆ Ar ⋆ Wv ⋆ Ws ⋆ So ⋆ Oc ⋆ Fr ⋆ R) m) :
    (Ar ⋆ (Fl ⋆ (Oc ⋆ (Hd ⋆ Wv ⋆ Ws ⋆ So ⋆ Fr ⋆ R)))) m := by framecalc

private theorem fcs_perm_push {Hd Fl Ar Wv Ws So Oc Fr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ Fl ⋆ Ar ⋆ Wv ⋆ Ws ⋆ So ⋆ Oc ⋆ Fr ⋆ R) m) :
    (Hd ⋆ Wv ⋆ Ws ⋆ So ⋆ Fr ⋆ (Fl ⋆ Ar ⋆ Oc ⋆ R)) m := by framecalc

private theorem fcs_perm_occ_in {Hd Wv Ws So Fr Fl Ar Oc R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ Wv ⋆ Ws ⋆ So ⋆ Fr ⋆ (Fl ⋆ Ar ⋆ Oc ⋆ R)) m) :
    (Oc ⋆ (Hd ⋆ Fl ⋆ Ar ⋆ Wv ⋆ Ws ⋆ So ⋆ Fr ⋆ R)) m := by framecalc

private theorem fcs_perm_occ_out {Oc Hd Fl Ar Wv Ws So Fr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Oc ⋆ (Hd ⋆ Fl ⋆ Ar ⋆ Wv ⋆ Ws ⋆ So ⋆ Fr ⋆ R)) m) :
    (Hd ⋆ Fl ⋆ Ar ⋆ Wv ⋆ Ws ⋆ So ⋆ Oc ⋆ Fr ⋆ R) m := by framecalc

private theorem fcs_perm_oom_in {Hd Wv Ws So Fr Fl Ar Oc R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ Wv ⋆ Ws ⋆ So ⋆ Fr ⋆ (Fl ⋆ Ar ⋆ Oc ⋆ R)) m) :
    (Hd ⋆ (Fl ⋆ Ar ⋆ Wv ⋆ Ws ⋆ So ⋆ Oc ⋆ Fr ⋆ R)) m := by framecalc

private theorem fcs_perm_oom_out {Hd Fl Ar Wv Ws So Oc Fr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ (Fl ⋆ Ar ⋆ Wv ⋆ Ws ⋆ So ⋆ Oc ⋆ Fr ⋆ R)) m) :
    (Hd ⋆ Fl ⋆ Ar ⋆ Wv ⋆ Ws ⋆ So ⋆ Oc ⋆ Fr ⋆ R) m := by framecalc

/-! ## Subexpression Slices -/

private c0_subexpr_slice! fcsEntry from kissat_forward_connect_subsumer_body at []
  cut [kGroup at [to_jnz, jnzF, to_jnz, jnzF, to_group]]
private c0_subexpr fcsGroup from kissat_forward_connect_subsumer_body
  at [to_jnz, jnzF, to_jnz, jnzF, to_group]
private c0_subexpr fcsBrk from fcsGroup at [body 0]
private c0_subexpr fcsAfterCall from fcsBrk
  at [entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_group, entry, to_call, callSkip]
private c0_subexpr fcsIncOcc from fcsAfterCall at [to_jnz, jnzT]
private c0_subexpr fcsSetOom from fcsAfterCall at [to_jnz, jnzF]
private c0_subexpr fcsLoop from fcsGroup at [entry, body 0]
private c0_subexpr_slice! fcsHead from fcsLoop at []
  cut [kIn at [to_jnz, jnzT], kOut at [to_jnz, jnzF]]
private c0_subexpr fcsIn from fcsLoop at [to_jnz, jnzT]
private c0_subexpr_slice! fcsLoadArFl from fcsIn at []
  cut [kDisp at [to_group]]
private c0_subexpr fcsDisp from fcsIn at [to_group]

/-! ## Pure 0/2/3-Atom Building-Block Lemmas -/

private theorem fcsEntry_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {cref : BitVec 32} {h : FullHdr}
    {ar : List (BitVec 32)} {R_ent : Mem 64 → Prop}
    {kGroup : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → Expr Val Cont []}
    (hcr2_lt : cref.toNat + 2 < ar.length)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.arena ar ⋆ R_ent)) m)
    (hExit : Q () m)
    (hk : ∀ (hcr_lt : cref.toNat < ar.length),
      (ar[cref.toNat]'hcr_lt &&& (524288#32 ||| 4194304#32)) = 0#32 →
      3 ≤ (ar[cref.toNat + 2]'hcr2_lt).toNat →
      wp Γ Q X (kGroup h.arena h.flags h.work_stk2 (ar[cref.toNat + 2]'hcr2_lt)) m) :
    wp Γ Q X (fcsEntry hp cref kGroup) m := by
  have hcr_lt : cref.toNat < ar.length :=
    Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hcr2_lt
  have hz_cr : (BitVec.setWidth 64 cref).toNat < ar.length := by
    rw [bv32_zext64_eq]; exact hcr_lt
  have hz_cr2 : (BitVec.setWidth 64 cref + 2#64).toNat < ar.length := by
    rw [zext32_add2_toNat]; exact hcr2_lt
  have _ := hz_cr; have _ := hz_cr2; have _ := hcr_lt; have _ := hcr2_lt
  unfold fcsEntry
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hmask : (ar[cref.toNat]'hcr_lt &&& (524288#32 ||| 4194304#32)) = 0#32 := by
          assumption
        have hsz3 : 3 ≤ (ar[cref.toNat + 2]'hcr2_lt).toNat :=
          Nat.not_lt.mp (by assumption)
        exact hk hcr_lt hmask hsz3

private theorem fcsHead_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {sz iv : BitVec 32} {kIn kOut : Expr Val Cont []}
    (hIn : iv.toNat < sz.toNat → wp Γ Q X kIn m)
    (hOut : sz.toNat ≤ iv.toNat → wp Γ Q X kOut m) :
    wp Γ Q X (fcsHead sz iv kIn kOut) m := by
  unfold fcsHead
  sym =>
    fsteps_nogrp
    · ftactic => exact hIn (by assumption)
    · ftactic => exact hOut (Nat.le_of_not_lt (by assumption))

private theorem fcsLoadArFl_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {pAr pFl : BitVec 64} {cref iv : BitVec 32}
    {ar fl : List (BitVec 32)} {R_af : Mem 64 → Prop}
    {kDisp : BitVec 32 → BitVec 32 → Expr Val Cont []}
    (hli_idx : cref.toNat + 3 + iv.toNat < ar.length)
    (hv_fl : ((ar[cref.toNat + 3 + iv.toNat]'hli_idx) >>> (1 : Nat)).toNat < fl.length)
    (hm : (array (t := i32) pAr ar ⋆ (array (t := i32) pFl fl ⋆ R_af)) m)
    (hkDisp : ∀ fl_v : BitVec 32,
      wp Γ Q X (kDisp (ar[cref.toNat + 3 + iv.toNat]'hli_idx) fl_v) m) :
    wp Γ Q X (fcsLoadArFl cref pAr pFl iv kDisp) m := by
  have hz3i := zext32_add3_add_toNat cref iv
  have hz_ar : (BitVec.setWidth 64 cref + 3#64 + BitVec.setWidth 64 iv).toNat < ar.length :=
    hz3i.symm ▸ hli_idx
  have hcomm : cref.toNat + iv.toNat + 3 = cref.toNat + 3 + iv.toNat :=
    Nat.add_right_comm cref.toNat iv.toNat 3
  have hli_idx' : cref.toNat + iv.toNat + 3 < ar.length := hcomm.symm ▸ hli_idx
  have _ := hz_ar; have _ := hli_idx'
  unfold fcsLoadArFl
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep
    · ftactic =>
        have hget :
            ar[cref.toNat + iv.toNat + 3]'hli_idx' = ar[cref.toNat + 3 + iv.toNat]'hli_idx :=
          getElem_congr_idx hcomm hli_idx' hli_idx
        have hv_fl' :
            ((ar[cref.toNat + iv.toNat + 3]'hli_idx') >>> (1 : Nat)).toNat < fl.length := by
          rw [hget]; exact hv_fl
        have hz_fl :
            (BitVec.setWidth 64 ((ar[cref.toNat + iv.toNat + 3]'hli_idx') >>> (1 : Nat))).toNat <
            fl.length := by
          rw [bv32_zext64_eq]; exact hv_fl'
        have hm_fl := fcs_perm2 hm
        clear hm
        have hdv : (ar[cref.toNat + iv.toNat + 3]'hli_idx').toNat / 2 < fl.length := by
          simpa only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one] using hv_fl'
        have _ := hz_fl; have _ := hv_fl'; have _ := hdv
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsp := hkDisp (fl[(ar[cref.toNat + iv.toNat + 3]'hli_idx').toNat / 2]'hdv)
              rw [← hget] at hsp
              exact hsp

private theorem fcsDisp_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {pOcc : BitVec 64} {bl bd iv lit fl_v : BitVec 32} {cv2 : Nat}
    {occ : List (BitVec 32)} {R_occ : Mem 64 → Prop}
    {kBrk : Cont [i32, i32, .bool, i32]}
    {kLoop : Cont [i32, i32, i32]}
    (hbl_lt : bl ≠ 0xFFFFFFFF#32 → bl.toNat < cv2)
    (hlit_cv : lit.toNat < cv2)
    (hlit_occ : lit.toNat < occ.length)
    (hm : (array (t := i32) pOcc occ ⋆ R_occ) m)
    (hBrk : ∀ (bl' bd' : BitVec 32) (asub' : Bool),
      (bl' ≠ 0xFFFFFFFF#32 → bl'.toNat < cv2) →
      kBrk (bl', bd', asub', iv, ()) m)
    (hLoop : ∀ (bl' bd' : BitVec 32),
      (bl' ≠ 0xFFFFFFFF#32 → bl'.toNat < cv2) →
      kLoop (bl', bd', iv + 1#32, ()) m) :
    wp Γ Q X (fcsDisp pOcc (kBrk, ()) (kLoop, ()) bl bd iv lit fl_v) m := by
  have hz_occ : (BitVec.setWidth 64 lit).toNat < occ.length := by
    rw [bv32_zext64_eq]; exact hlit_occ
  unfold fcsDisp
  refine wp_join_state_pure (ts := [i32, i32, .bool])
    (α := BitVec 32 × BitVec 32 × Bool)
    (fun s => (s.1, s.2.1, s.2.2, ()))
    (fun s => s.1 ≠ 0xFFFFFFFF#32 → s.1.toNat < cv2)
    (fun _ s hs => by
      rw [Blocks.get_here, wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
      rw [wp_jump]; exact hLoop s.1 s.2.1 hs) ?_
  intro J1 hJ1
  sym =>
    fstep; fstep; fstep
    · ftactic =>
        sym =>
          fstep; fstep; fstep
          · ftactic => rw [wp_jump]; exact hBrk bl bd false hbl_lt
          · ftactic =>
              have _ := hz_occ; have _ := hlit_occ
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_state_pure (ts := [i32, i32])
                      (α := BitVec 32 × BitVec 32)
                      (fun s => (s.1, s.2, ()))
                      (fun s => s.1 ≠ 0xFFFFFFFF#32 → s.1.toNat < cv2)
                      (fun _ s hs => by
                        rw [Blocks.get_here, wp_jump]; exact hJ1 (s.1, s.2, true) hs) ?_
                    intro J2 hJ2
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hJ2 (_, _) (fun _ => hlit_cv)
                      · ftactic => exact hJ2 (_, _) (fun _ => hlit_cv)
                      · ftactic => exact hJ2 (bl, bd) hbl_lt
    · ftactic => rw [wp_jump]; exact hJ1 (bl, bd, true) hbl_lt

private theorem fcsIncOcc_wp {Γ : Env} {Q : Post []} {X : XPost} {m' : Mem 64}
    {pOcc : BitVec 64} {bl : BitVec 32} {occ : List (BitVec 32)} {R_occ : Mem 64 → Prop}
    {kEnd : Cont []}
    (hbl_occ : bl.toNat < occ.length)
    (hm' : (array (t := i32) pOcc occ ⋆ R_occ) m')
    (hEnd : ∀ (occ1 : List (BitVec 32)) (mFin : Mem 64),
      occ1.length = occ.length →
      (array (t := i32) pOcc occ1 ⋆ R_occ) mFin →
      kEnd () mFin) :
    wp Γ Q X (fcsIncOcc pOcc bl (kEnd, ())) m' := by
  have hz : (BitVec.setWidth 64 bl).toNat < occ.length := by
    rw [bv32_zext64_eq]; exact hbl_occ
  have _ := hz; have _ := hbl_occ
  unfold fcsIncOcc
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i mFin occ1 hocc1 _ hmFin
        exact hEnd occ1 mFin (by rw [hocc1, List.length_set]) hmFin

private theorem fcsSetOom_wp {Γ : Env} {Q : Post []} {X : XPost} {m' : Mem 64}
    {hp : BitVec 64} {h_pw : FullHdr} {R_hdr : Mem 64 → Prop}
    {kEnd : Cont []}
    (hm' : (Eq (h_pw.At hp) ⋆ R_hdr) m')
    (hEnd : ∀ mFin : Mem 64, (Eq ((h_pw.set_oom 1#64).At hp) ⋆ R_hdr) mFin → kEnd () mFin) :
    wp Γ Q X (fcsSetOom hp (kEnd, ())) m' := by
  unfold fcsSetOom
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i mFin hmFin
        exact hmFin

/-! ## Standalone `FullHdr`-Free Scan Loop & Framed WP Proof -/

private theorem fcsScan_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {pAr pFl pOcc : BitVec 64} {cref sz : BitVec 32} {cv : Nat}
    {ar fl occ : List (BitVec 32)} {R_scan : Mem 64 → Prop}
    {kBrk : Cont [i32, i32, .bool, i32]}
    (hcr_sz : cref.toNat + 3 + sz.toNat ≤ ar.length)
    (hcv_fl : cv ≤ fl.length)
    (hcv_occ : 2 * cv ≤ occ.length)
    (hlits_cv : ∀ k < sz.toNat,
      ∀ (hk_bd : cref.toNat + 3 + k < ar.length),
        (ar[cref.toNat + 3 + k]'hk_bd).toNat < 2 * cv)
    (hm : (array (t := i32) pAr ar ⋆
      (array (t := i32) pFl fl ⋆ (array (t := i32) pOcc occ ⋆ R_scan))) m)
    (hBrk : ∀ (bl bd : BitVec 32) (asub : Bool) (iv : BitVec 32),
      (bl ≠ 0xFFFFFFFF#32 → bl.toNat < 2 * cv) →
      kBrk (bl, bd, asub, iv, ()) m) :
    wp Γ Q X (Expr.group (sig := [[i32, i32, i32]])
      (fun Js_1 => Blocks.cons
        (fun s => fcsLoop cref pAr pFl pOcc sz (kBrk, ()) Js_1 s.1 s.2.1 s.2.2.1)
        Blocks.nil)
      (fun Js_1 => Expr.jump Js_1.1
        (Arg.imm 4294967295, Arg.imm 4294967295, Arg.imm 0, ()))) m := by
  refine wp_while_state_pure (ts := [i32, i32, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 32)
    (fun s => (s.1, s.2.1, s.2.2, ()))
    (fun s => sz.toNat - s.2.2.toNat)
    (fun s => s.2.2.toNat ≤ sz.toNat ∧ (s.1 ≠ 0xFFFFFFFF#32 → s.1.toNat < 2 * cv))
    ?_ ?_
  · intro L hL
    exact hL (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32)
      ⟨Nat.zero_le _, fun hne => absurd rfl hne⟩
  · intro L s ⟨hiv_le, hbl_lt⟩ hRec
    let bl := s.1; let bd := s.2.1; let iv := s.2.2
    fsplit_wp (fcsHead_wp
      (kIn := fcsIn cref pAr pFl pOcc (kBrk, ()) (L, ()) bl bd iv)
      (kOut := Expr.jump kBrk (Arg.var bl, Arg.var bd, Arg.imm true, Arg.var iv, ())) ?_ ?_)
    · intro hiv_lt
      have hli_idx : cref.toNat + 3 + iv.toNat < ar.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiv_lt _) hcr_sz
      have hlit_cv : (ar[cref.toNat + 3 + iv.toNat]'hli_idx).toNat < 2 * cv :=
        hlits_cv iv.toNat hiv_lt hli_idx
      have hv_fl : ((ar[cref.toNat + 3 + iv.toNat]'hli_idx) >>> (1 : Nat)).toNat < fl.length := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by rw [Nat.pow_one]; exact hlit_cv)) hcv_fl
      have hlit_occ : (ar[cref.toNat + 3 + iv.toNat]'hli_idx).toNat < occ.length :=
        Nat.lt_of_lt_of_le hlit_cv hcv_occ
      have hiv1 : (iv + 1#32).toNat = iv.toNat + 1 :=
        bv32_add1_eq (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hiv_lt) sz.isLt)
      refine fcsLoadArFl_wp
        (kDisp := fcsDisp pOcc (kBrk, ()) (L, ()) bl bd iv)
        hli_idx hv_fl hm fun fl_v => ?_
      exact fcsDisp_wp hbl_lt hlit_cv hlit_occ (fcs_perm3 hm)
        (fun bl' bd' asub' hs' => hBrk bl' bd' asub' iv hs')
        fun bl' bd' hs' =>
          hRec (bl', bd', iv + 1#32)
            (by dsimp only; rw [hiv1]; exact Nat.sub_lt_sub_left hiv_lt (Nat.lt_succ_self _))
            ⟨by dsimp only; rw [hiv1]; exact Nat.succ_le_of_lt hiv_lt, hs'⟩
    · intro _; rw [wp_jump]; exact hBrk bl bd true iv hbl_lt

/-- Framed FrameCalc WP soundness proof for `kissat_forward_connect_subsumer`. -/
private theorem kissat_forward_connect_subsumer_wp_framed (Γ : Env)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F)) :
    ∀ a m Q X, forwardConnectSubsumerSpecWith F a m Q X →
      Func.wp Γ kissat_forward_connect_subsumer_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨h, F_cur, fl, ar, wvec, wstk, wsort, occ, R, hok, ha, hw, href, hm, hQ⟩
  have hac : h.arena_cap.toNat < 2 * dimacsBound := hok.arena_cap_lt
  unfold dimacsBound at hac
  have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  have hal : h.arena_len.toNat ≤ h.arena_cap.toNat := hok.arena_len_le
  have hfl_len : fl.length = h.max_vars.toNat := hok.fl_len
  have har_len : ar.length = h.arena_cap.toNat := hok.ar_len
  have hocc_len : occ.length = 2 * h.max_vars.toNat := hok.occ_len
  have hwf := ha.refs_wf cref.toNat href
  have hcr2_lt : cref.toNat + 2 < ar.length := by omega
  have hret_same : Q () m := by
    have hq := hQ h.oom h.wlen h.wusable wvec wstk wsort occ m
    rw [fullHdr_set_self h] at hq
    exact hq hok hw hm
  refine wp_congr_expr (fcsEntry_eq hp cref) ?_
  refine fcsEntry_wp (kGroup := fcsGroup hp cref) hcr2_lt (fcs_perm_entry hm) hret_same ?_
  intro hcr_lt hmask_z hsz_n
  let sz := ar[cref.toNat + 2]'hcr2_lt
  have hsz_eq : sz.toNat = arenaClauseSize ar cref.toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
  have hgarb_f : arenaClauseGarb ar cref.toNat = false := by
    unfold arenaClauseGarb arenaHdr
    rw [List.getElem?_eq_getElem hcr_lt, Option.getD_some,
      connectSubsumer_hdr_garb_false hmask_z]
    decide
  have hlive := ha.lits_lt cref.toNat href hgarb_f
  have hcr_sz : cref.toNat + 3 + sz.toNat ≤ ar.length := by omega
  have hlits_cv : ∀ k < sz.toNat,
      ∀ (hk_bd : cref.toNat + 3 + k < ar.length),
        (ar[cref.toNat + 3 + k]'hk_bd).toNat < 2 * h.cur_vars.toNat := by
    intro k hk hk_bd
    refine hlive _ (List.mem_of_getElem? (i := k) ?_)
    unfold arenaClauseLits
    rw [List.getElem?_map, List.getElem?_take_of_lt (hsz_eq ▸ hk),
      List.getElem?_drop, List.getElem?_eq_getElem hk_bd, Option.map_some]
  unfold fcsGroup
  refine wp_join_state_pure (ts := [i32, i32, .bool, i32])
    (α := BitVec 32 × BitVec 32 × Bool × BitVec 32)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
    (fun s => s.1 ≠ 0xFFFFFFFF#32 → s.1.toNat < 2 * h.cur_vars.toNat)
    ?_
    (fun Brk hBrk =>
      fcsScan_wp hcr_sz (hfl_len.symm ▸ hcv)
        (hocc_len.symm ▸ Nat.mul_le_mul_left 2 hcv) hlits_cv
        (fcs_perm_scan hm) fun bl bd asub iv hs => hBrk (bl, bd, asub, iv) hs)
  intro _ s hbl_lt
  let bl := s.1; let bd := s.2.1; let asub := s.2.2.1
  rw [Blocks.get_here]
  refine wp_join0 (fun m' => Q () m')
    (fun _ m' hq' => by rw [Blocks.get_here, wp_ret]; exact hq') ?_
  intro J_end hJ_end
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hbl_ne : bl ≠ 0xFFFFFFFF#32 := by assumption
        have hbl_nat : bl.toNat < 2 * h.cur_vars.toNat := hbl_lt hbl_ne
        have hsz_lt31 : sz.toNat < 2 ^ 31 :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hcr_sz)
            (har_len.symm ▸ Nat.lt_trans hac (by decide))
        have hcr_lt31 : cref.toNat < 2 ^ 31 :=
          Nat.lt_trans hcr_lt (har_len.symm ▸ Nat.lt_trans hac (by decide))
        have ⟨hnb, hsz_m⟩ := connectSubsumer_sz_mask hsz_lt31
        have hfl_ok : FlushLargeOk h wvec wstk wsort :=
          ⟨hok.max_vars_lt, hok.wcap_lt, hcv, hok.wlen_le,
            hok.wvec_len, hok.wstk_len, hok.wsort_len⟩
        refine wp_join0 (fun m' => Q () m')
          (fun _ m' hq' => by rw [Blocks.get_here, wp_jump]; exact hJ_end m' hq') ?_
        intro J2 hJ2
        sym =>
          fstep
          · ftactic =>
              refine wp_call_of_spec _ _ (hPush _ m _ X ?_)
              dsimp only [pushWatchSpecWith, vals, Arg.val]
              refine ⟨h, wvec, wstk, wsort,
                array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
                  array (t := i32) h.work_stk2 occ ⋆ R,
                hfl_ok, hw.layout,
                fun h1 => absurd h1 (by decide),
                fun _ => ⟨hsz_m.symm ▸ fwd_bv32_ne_sent_of_lt hsz_lt31,
                  fwd_bv32_ne_sent_of_lt hcr_lt31⟩,
                fcs_perm_push hm,
                fun ok wlen' wusable' wvec' wstk' wsort' m' hpost hm' => ?_⟩
              obtain ⟨hwl', hwv', hws', hso', hlay', hoth, htrue, hfalse⟩ := hpost
              have hw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat
                  wlen'.toNat ar wvec' wstk' :=
                denseWatchesInv_of_push_occ hw hlay' hoth
                  (fun hok_t => by
                    obtain ⟨hl, _, hsz', hcpy, hw0, hw1⟩ := htrue hok_t
                    exact ⟨hl, hsz', hcpy, hw0, hw1 (by decide)⟩)
                  hfalse hnb (hsz_m.symm ▸ hsz_n) hcr_lt31 href
              rw [wp_jnz]
              refine ⟨fun _ => ?_, fun _ => ?_⟩
              · have hbl_occ : bl.toNat < occ.length :=
                  Nat.lt_of_lt_of_le hbl_nat (hocc_len.symm ▸ Nat.mul_le_mul_left 2 hcv)
                exact fcsIncOcc_wp hbl_occ (fcs_perm_occ_in hm')
                  fun occ1 mFin hocc1_eq hmFin =>
                    hJ2 mFin (by
                      have hq := hQ h.oom wlen' wusable' wvec' wstk' wsort' occ1 mFin
                        (connectSubsumer_ok_update hok hwl' hwv' hws' hso'
                          (hocc1_eq.trans hocc_len)) hw'
                      rw [fullHdr_set_oom_self h wlen' wusable'] at hq
                      exact hq (fcs_perm_occ_out hmFin))
              · exact fcsSetOom_wp (fcs_perm_oom_in hm') fun mFin hmFin =>
                  hJ2 mFin (by
                    have hhdr := fullHdr_set_oom_comm h 1#64 wlen' wusable'
                    have hFeq : F hp ((h.set_wlen wlen').set_wusable wusable') =
                        F hp (((h.set_oom 1#64).set_wlen wlen').set_wusable wusable') :=
                      hF hp _ _ (by rw [hhdr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                    have hm_out := fcs_perm_oom_out hmFin
                    rw [← hhdr, hFeq] at hm_out
                    exact hQ 1#64 wlen' wusable' wvec' wstk' wsort' occ mFin
                      (connectSubsumer_ok_update hok hwl' hwv' hws' hso' hocc_len)
                      hw' hm_out)
    all_goals ftactic => exact hret_same

/-- Canonical FrameCalc WP soundness proof for `kissat_forward_connect_subsumer`. -/
public theorem kissat_forward_connect_subsumer_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, forwardConnectSubsumerSpec a m Q X →
      Func.wp Γ kissat_forward_connect_subsumer_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨h, F_cur, fl, ar, wvec, wstk, wsort, occ, R, hok, ha, hw, href, hm, hQ⟩
  exact kissat_forward_connect_subsumer_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    hPush (hp, cref, ()) m Q X
    ⟨h, F_cur, fl, ar, wvec, wstk, wsort, occ, R, hok, ha, hw, href,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun oom' wl' wu' wvec' wstk' wsort' occ' m' hok' hw' hm' =>
        hQ oom' wl' wu' wvec' wstk' wsort' occ' m' hok' hw'
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
