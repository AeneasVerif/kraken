/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_cpop
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_mark
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_cpop_layer
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.CpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_cpop` (`Proofs.OpsDivCpop.bv_blast_cpop`)

Proves `bv_blast_cpop_wp` (`bvBlastCpopSpec.Le (Func.wp Γ bv_blast_cpop_body)`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

open scoped LeanQbe.T.C0Grind

private c0_subexpr! cpopLoopsSub from bv_blast_cpop_body at
  [entry, letSkip 1, loadSkip 1, letSkip 1, jnzF, callSkip 1, jnzT,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 9, entry, letSkip 1, jnzF, letSkip 1, jnzF,
   callSkip 1, letSkip 1, callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF, group]

private c0_subexpr! cpopHalveSub from bv_blast_cpop_body at
  [entry, letSkip 1, loadSkip 1, letSkip 1, jnzF, callSkip 1, jnzT,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 9, entry, letSkip 1, jnzF, letSkip 1, jnzF,
   callSkip 1, letSkip 1, callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   body 0, letSkip 1, jnzF, group]

private c0_subexpr! cpopCopySub from bv_blast_cpop_body at
  [entry, letSkip 1, loadSkip 1, letSkip 1, jnzF, callSkip 1, jnzT,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 9, entry, letSkip 1, jnzF, letSkip 1, jnzF,
   callSkip 1, letSkip 1, callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   body 0, letSkip 1, jnzF,
   body 0, letSkip 1, jnzF, group]

private theorem cpop_lits_alloc_flat {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hAlloc : ∀ xs m' Q' X', bvLitsAllocSpec xs m' Q' X' →
      Γ "bv_lits_alloc" [i64, i32] [i32] xs m' Q' X')
    {h : Val i64} {cnt lenK : Val i32} {nCnt : Nat}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    {hdr : BVHdrState} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ho : hdr.oom = 0#32) (hcnt : cnt.toNat = nCnt)
    (hlcap : lenK.toNat ≤ hdr.lits_cap.toNat)
    (hm : (bvHdrMem h { hdr with lits_len := lenK } ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (hok : nCnt ≤ hdr.lits_cap.toNat - lenK.toNat →
      (lenK + cnt).toNat = lenK.toNat + nCnt →
      (lenK + cnt).toNat ≤ hdr.lits_cap.toNat →
      ∀ m', (bvHdrMem h { hdr with lits_len := lenK + cnt } ⋆ array64 hdr.aig_ptr aw ⋆
        array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) m' →
      wp Γ Q X (k (lenK, ())) m')
    (hfail : ¬ (nCnt ≤ hdr.lits_cap.toNat - lenK.toNat) →
      ∀ m', (bvHdrMem h { hdr with lits_len := lenK, oom := 1#32 } ⋆
        array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
        array (t := i32) hdr.lits_ptr lp ⋆ R) m' →
      wp Γ Q X (k (0xFFFFFFFF#32, ())) m') :
    wp Γ Q X (.call "bv_lits_alloc" (as := [i64, i32]) (bs := [i32])
      (.var h, .var cnt, ()) k) m := by
  refine lits_alloc_step hAlloc (hdr := { hdr with lits_len := lenK }) ho hlcap hm
    (fun hfit m' hm' => ?_)
    (fun hnofit m' hm' => hfail (by dsimp only at hnofit; rwa [← hcnt]) m' hm')
  dsimp only at hfit; rw [hcnt] at hfit
  have hcap32 := hdr.lits_cap.isLt
  have hadd : (lenK + cnt).toNat = lenK.toNat + nCnt := by
    rw [BitVec.toNat_add, hcnt, Nat.mod_eq_of_lt (by c0_grind)]
  exact hok hfit hadd (by c0_grind) m' hm'

private theorem cpop_alloc_rel_oom {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRel : ∀ xs m' Q' X', bvLitsReleaseSpec xs m' Q' X' →
      Γ "bv_lits_release" [i64, i32] [] xs m' Q' X')
    {h : Val i64} {a_off w lenK : BitVec 32}
    {k : Tup Val [] → Expr Val Cont [i32]}
    {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {mK : Mem 64}
    (hw1_gt : 1 < w.toNat) (hle : hdr.lits_len.toNat ≤ lenK.toNat)
    (hinv : AigInv hdr g aw ht)
    (hnofit : (w.toNat + (w.toNat * w.toNat + (w.toNat + 1) / 2 * w.toNat)) ≤
      hdr.lits_cap.toNat - hdr.lits_len.toNat → False)
    (hmK : (bvHdrMem h { hdr with lits_len := lenK, oom := 1#32 } ⋆
      array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
      array (t := i32) hdr.lits_ptr lp ⋆ R) mK)
    (hpost : CpopPostFn h a_off w hdr g lp R Q)
    (hk : ∀ mF, Q (0xFFFFFFFF#32, ⟨⟩) mF → wp Γ Q X (k ()) mF) :
    wp Γ Q X (.call "bv_lits_release" (as := [i64, i32]) (bs := [])
      (.var h, .var hdr.lits_len, ()) k) mK :=
  lits_release_step hRel (mark := hdr.lits_len)
    (hdr := { hdr with lits_len := lenK, oom := 1#32 }) (by dsimp only; exact hle) hmK
    fun mF hmF => hk mF (cpop_alloc_rel_oom_post (hdrK := { hdr with lits_len := lenK })
      hw1_gt (blastFrame_with_lits_len hdr lenK) rfl hinv hnofit hmF hpost)

private theorem cpop_copy_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hΓ_rel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    {h : BitVec 64} {a_off w buf0 curIn : BitVec 32}
    {hdr hdr3 hdrH : BVHdrState} {g gH : Aig} {awH : List (BitVec 64)}
    {htH lp lpk lpH : List (BitVec 32)} {R : Mem 64 → Prop} {mH : Mem 64}
    (ho : hdr.oom = 0#32) (hoH : hdrH.oom = 0#32)
    (hcaplen : hdr.lits_cap.toNat ≤ lp.length)
    (hl1_nat : (hdr.lits_len + w).toNat = hdr.lits_len.toNat + w.toNat)
    (hl1_cap : (hdr.lits_len + w).toNat ≤ hdr.lits_cap.toNat)
    (hl3_cap : hdr3.lits_len.toNat ≤ hdr3.lits_cap.toNat)
    (hout_w : hdr.lits_len.toNat + w.toNat ≤ hdrH.lits_len.toNat)
    (hcur_w : curIn.toNat + 1 * w.toNat ≤ hdrH.lits_len.toNat)
    (hdisj_out : DisjointSlice hdr.lits_len.toNat w.toNat curIn.toNat w.toNat)
    (hf03 : hdr.DcBlastFrame hdr3) (hfH : hdr3.AigFrame hdrH)
    (hgH : g ≤ gH)
    (hszH : gH.nodes.size ≤ g.nodes.size + 9 * (w.toNat - 1) * w.toNat)
    (hinvH : AigInv hdrH gH awH htH)
    (hlenH : lpH.length = lp.length)
    (hpresH : ∀ p, p < hdr.lits_len.toNat → lpH.getD p 0#32 = lp.getD p 0#32)
    (hwfH : SliceLitsWf hdrH lpH curIn.toNat (1 * w.toNat))
    (hsumH : ∀ ρ, sliceSum gH ρ lpH curIn.toNat 1 w.toNat =
      sliceSum g ρ lpk buf0.toNat w.toNat w.toNat)
    (hsumInit : ∀ ρ, sliceSum g ρ lpk buf0.toNat w.toNat w.toNat =
      (sliceVal g ρ lp a_off.toNat w.toNat).cpop)
    (hmH : (bvHdrMem h hdrH ⋆ array64 hdrH.aig_ptr awH ⋆
      array (t := i32) hdrH.ht_ptr htH ⋆ array (t := i32) hdrH.lits_ptr lpH ⋆ R) mH)
    (hpost : CpopPostFn h a_off w hdr g lp R Q) :
    wp Γ Q X (cpopCopySub h w hdr.lits_len hdr.lits_ptr (hdr.lits_len + w)
      curIn) mH := by
  have hw_lt32 : w.toNat < 2 ^ 32 := w.isLt
  have hlptrH : hdrH.lits_ptr = hdr.lits_ptr := by rw [hfH.lits_ptr, hf03.lits_ptr]
  dsimp only [cpopCopySub]
  refine wp_while_state1 (t := i32)
    (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1)
    (fun st => w.toNat - st.1)
    (cpopCopyOutInv h hdr.lits_len w curIn hdrH awH htH lpH R) ?_ ?_
  · intro Jc hJc
    exact hJc (0, lpH) mH ⟨Nat.zero_le _, rfl, fun _ _ => rfl,
      fun _ hk => False.elim (Nat.not_lt_zero _ hk), hmH⟩
  · rintro Jc ⟨idx, lpc⟩ mc ⟨hc_le, hc_len, hc_pres, hc_cp, hc_m⟩ hIHc
    clear hmH
    try dsimp only at hc_le hc_len hc_pres
    try dsimp only at hc_cp hc_m
    have hidx32 := bv32_ofNat_toNat (j := idx) (by c0_grind)
    have hcapH : hdrH.lits_len.toNat ≤ lpc.length := by
      rw [hc_len, hlenH, hfH.lits_len]
      exact Nat.le_trans hl3_cap (by rw [hf03.lits_cap]; exact hcaplen)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hidx_lt : idx < w.toNat := by c0_grind
          obtain ⟨hsi_i, hdi_i, hsi_lt, hdi_lt, hs_g⟩ :=
            cpop_copy_out_bounds (out_off := hdr.lits_len) (curIn := curIn)
              (hdrH := hdrH) hidx_lt hout_w hcur_w hcapH hdisj_out hc_pres
        fsteps_nogrp
        ftactic =>
          erw [bv32_ofNat_add1 (by c0_grind)]
          exact hIHc (idx + 1, _) _ (by c0_grind)
            (cpop_copy_out_step hidx_lt (by c0_grind) hc_len hc_pres hc_cp
              (by rw [← hdi_i, ← hs_g hsi_lt]; framecalc))
      · ftactic =>
          have hid : idx = w.toNat := by c0_grind
          subst hid
          exact lits_release_step hΓ_rel (mark := hdr.lits_len + w)
            (by rw [hl1_nat]; exact hout_w) hc_m fun mF hmF =>
            cpop_done_post ho hoH hl1_nat hl1_cap hf03 hfH hgH hszH hinvH
              hlenH hc_len hpresH hc_pres hc_cp hwfH hsumH hsumInit hmF hpost

private theorem cpop_halve_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hΓ_rel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hΓ_layer : Γ.Has "bv_blast_cpop_layer" bvBlastCpopLayerSpec)
    {h : BitVec 64} {a_off w buf0 buf1 : BitVec 32}
    {hdr hdr3 : BVHdrState} {g : Aig} {aw : List (BitVec 64)}
    {ht lp lpk : List (BitVec 32)} {R : Mem 64 → Prop} {mk_m : Mem 64}
    (ho : hdr.oom = 0#32) (ho3 : hdr3.oom = 0#32)
    (hw1_gt : 1 < w.toNat)
    (hw2_32 : w.toNat * w.toNat < 2 ^ 32)
    (hwh_32 : (w.toNat + 1) / 2 * w.toNat < 2 ^ 32)
    (hptr0 : hdr.lits_ptr ≠ 0#64)
    (hcaplen : hdr.lits_cap.toNat ≤ lp.length)
    (hl1_nat : (hdr.lits_len + w).toNat = hdr.lits_len.toNat + w.toNat)
    (hl1_cap : (hdr.lits_len + w).toNat ≤ hdr.lits_cap.toNat)
    (hbuf0_nat : buf0.toNat = hdr.lits_len.toNat + w.toNat)
    (hbuf1_nat : buf1.toNat = buf0.toNat + w.toNat * w.toNat)
    (hl3_nat : hdr3.lits_len.toNat = buf1.toNat + (w.toNat + 1) / 2 * w.toNat)
    (hl3_cap : hdr3.lits_len.toNat ≤ hdr3.lits_cap.toNat)
    (hf03 : hdr.DcBlastFrame hdr3) (hinv3 : AigInv hdr3 g aw ht)
    (hk_len : lpk.length = lp.length)
    (hk_pres : ∀ p, p < buf0.toNat ∨ buf0.toNat + w.toNat * w.toNat ≤ p →
      lpk.getD p 0#32 = lp.getD p 0#32)
    (hk_wf : SliceLitsWf hdr3 lpk buf0.toNat (w.toNat * w.toNat))
    (hsumInit : ∀ ρ, sliceSum g ρ lpk buf0.toNat w.toNat w.toNat =
      (sliceVal g ρ lp a_off.toNat w.toNat).cpop)
    (hk_m : (bvHdrMem h hdr3 ⋆ array64 hdr3.aig_ptr aw ⋆
      array (t := i32) hdr3.ht_ptr ht ⋆ array (t := i32) hdr3.lits_ptr lpk ⋆ R) mk_m)
    (hpost : CpopPostFn h a_off w hdr g lp R Q) :
    wp Γ Q X (cpopHalveSub h w hdr.lits_len hdr.lits_len hdr.lits_ptr
      (hdr.lits_len + w) buf0 buf1) mk_m := by
  have hw_lt32 : w.toNat < 2 ^ 32 := w.isLt
  dsimp only [cpopHalveSub]
  refine wp_while_state
    (fun st : BitVec 32 × BitVec 32 × Nat × BVHdrState ×
        Aig × List (BitVec 64) × List (BitVec 32) × List (BitVec 32) =>
      (st.1, st.2.1, BitVec.ofNat 32 st.2.2.1, ()))
    (fun st => st.2.2.1)
    (cpopHalveInv h w buf0 buf1 hdr hdr3 g lpk lp R) ?_ ?_
  · intro Jh hJh
    exact cont_of_eq
      (proj := fun st => (st.1, st.2.1, BitVec.ofNat 32 st.2.2.1, ()))
      (buf0, buf1, w.toNat, hdr3, g, aw, ht, lpk)
      (by dsimp only [vals, Arg.val]; simp [BitVec.ofNat_toNat])
      (hJh (buf0, buf1, w.toNat, hdr3, g, aw, ht, lpk) mk_m
        ⟨by c0_grind, Nat.le_refl _, Modifies.refl _ _, Aig.extends_rfl g,
          Nat.le_refl _, hinv3, hk_len, ho3, fun p hp => hk_pres p (Or.inl (by c0_grind)),
          Or.inl ⟨rfl, rfl⟩, hk_wf, fun _ => rfl, hk_m⟩)
  · rintro Jh ⟨curIn, curOut, curLen, hdrH, gH, awH, htH, lpH⟩ mH
      ⟨hge1, hlew, hfH, hgH, hszH, hinvH, hlenH, hoH, hpresH, hbufs, hwfH, hsumH, hmH⟩ hIHh
    clear hk_m
    have hcl32 := bv32_ofNat_toNat (j := curLen) (by c0_grind)
    sym =>
      fsteps_nogrp
      · ftactic =>
          simp only [BitVec.reduceToNat] at hc
          have hgt1 : 1 < curLen := by c0_grind
          obtain ⟨hin32, hout32, hin_hdr, hout_hdr, hdisj_co⟩ :=
            cpop_halve_bounds (buf0 := buf0) (buf1 := buf1) (hdrInit := hdr3)
              hlew hw2_32 hwh_32 (by c0_grind) (by c0_grind) hfH hbufs
          apply call_spec hΓ_layer
          dsimp only [vals, Arg.val]
          refine ⟨hdrH, gH, awH, htH, lpH, R, hinvH,
            by rw [hfH.lits_cap, hf03.lits_cap, hlenH]; exact hcaplen,
            fun _ _ _ _ _ _ _ _ => ⟨by rwa [hcl32], by rwa [hcl32]⟩, hmH, ?_⟩
          intro ret hdr' g' aw' ht' lp' m' hf' hg' hsz' hinv' hlen' hpres' _
            hret_iff hbound' hval' hm'
          clear hmH
          rw [hcl32] at hsz' hpres' hbound' hval'
          have hout_le : hdr.lits_len.toNat ≤ curOut.toNat := by
            rcases hbufs with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> c0_grind
          sym =>
            fsteps_nogrp
            · ftactic =>
                obtain ⟨hwf_n, hval_n⟩ := hval' hc
                have hnext := hIHh (curOut, curIn, (curLen + 1) / 2, hdr', g', aw', ht', lp') m'
                  (cpop_next_len_lt hgt1)
                  (cpop_halve_ok_step hgt1 hlew hout_le hfH hf' hgH hg' hszH hsz' hinv'
                    hlenH hlen' (hret_iff.mp hc) hpresH hpres' hbufs hwf_n hval_n hsumH hm')
                dsimp only [vals, Arg.val] at hnext ⊢
                rw [cpop_halve_next_bv (by c0_grind)]
                exact hnext
            · ftactic =>
                have hoom' : hdr'.oom ≠ 0#32 := fun hz => by
                  have := hret_iff.mpr hz; simp [hc] at this
                exact lits_release_step hΓ_rel (mark := hdr.lits_len)
                  (by rw [hf'.lits_len, hfH.lits_len]; c0_grind) hm' fun m'' hm'' =>
                    cpop_halve_oom_post hge1 hout_le hoH hoom' hl3_cap (fun _ => hptr0)
                      hin32 hout32 hin_hdr hout_hdr hf03 hfH hf' hgH hg' hszH hsz' hinv'
                      hlenH hlen' hpresH hpres' hbound' hm'' hpost
      · ftactic =>
          simp only [BitVec.reduceToNat] at hc
          have hcl1 : curLen = 1 := by c0_grind
          subst hcl1
          obtain ⟨_, _, hcur_w, _, _⟩ :=
            cpop_halve_bounds (buf0 := buf0) (buf1 := buf1) (hdrInit := hdr3)
              hlew hw2_32 hwh_32 (by c0_grind) (by c0_grind) hfH hbufs
          have hdisj_out : DisjointSlice hdr.lits_len.toNat w.toNat curIn.toNat w.toNat := by
            unfold DisjointSlice
            rcases hbufs with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;> left <;> c0_grind
          exact cpop_copy_wp hΓ_rel ho hoH hcaplen hl1_nat hl1_cap hl3_cap
            (by rw [hfH.lits_len]; c0_grind) hcur_w hdisj_out hf03 hfH hgH (by c0_grind) hinvH
            hlenH hpresH hwfH hsumH hsumInit hmH hpost

private theorem cpop_loops_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hΓ_rel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hΓ_layer : Γ.Has "bv_blast_cpop_layer" bvBlastCpopLayerSpec)
    {h : BitVec 64} {a_off w buf0 buf1 : BitVec 32}
    {hdr hdr3 : BVHdrState} {g : Aig} {aw : List (BitVec 64)}
    {ht lp : List (BitVec 32)} {R : Mem 64 → Prop} {m3 : Mem 64}
    (ho : hdr.oom = 0#32) (ho3 : hdr3.oom = 0#32)
    (hw1_gt : 1 < w.toNat)
    (hw2_32 : w.toNat * w.toNat < 2 ^ 32)
    (hwh_32 : (w.toNat + 1) / 2 * w.toNat < 2 ^ 32)
    (hptr0 : hdr.lits_ptr ≠ 0#64)
    (hcaplen : hdr.lits_cap.toNat ≤ lp.length)
    (haw_ok : a_off.toNat + w.toNat ≤ hdr.lits_len.toNat)
    (hwf_a : SliceLitsWf hdr lp a_off.toNat w.toNat)
    (hl1_nat : (hdr.lits_len + w).toNat = hdr.lits_len.toNat + w.toNat)
    (hl1_cap : (hdr.lits_len + w).toNat ≤ hdr.lits_cap.toNat)
    (hbuf0_nat : buf0.toNat = hdr.lits_len.toNat + w.toNat)
    (hbuf1_nat : buf1.toNat = buf0.toNat + w.toNat * w.toNat)
    (hl3_nat : hdr3.lits_len.toNat = buf1.toNat + (w.toNat + 1) / 2 * w.toNat)
    (hl3_cap : hdr3.lits_len.toNat ≤ hdr3.lits_cap.toNat)
    (hf03 : hdr.DcBlastFrame hdr3) (haig3 : hdr3.aig_len = hdr.aig_len)
    (hinv3 : AigInv hdr3 g aw ht)
    (hm3 : (bvHdrMem h hdr3 ⋆ array64 hdr3.aig_ptr aw ⋆
      array (t := i32) hdr3.ht_ptr ht ⋆ array (t := i32) hdr3.lits_ptr lp ⋆ R) m3)
    (hpost : CpopPostFn h a_off w hdr g lp R Q) :
    wp Γ Q X (cpopLoopsSub h a_off w hdr.lits_len hdr.lits_len hdr.lits_ptr
      (hdr.lits_len + w) buf0 buf1) m3 := by
  have hw_lt32 : w.toNat < 2 ^ 32 := w.isLt
  have hcap32 : hdr3.lits_cap.toNat < 2 ^ 32 := hdr3.lits_cap.isLt
  have hcap3_eq : hdr3.lits_cap.toNat = hdr.lits_cap.toNat := congrArg BitVec.toNat hf03.lits_cap
  have hlptr3 : hdr3.lits_ptr = hdr.lits_ptr := hf03.lits_ptr
  dsimp only [cpopLoopsSub]
  refine wp_while_state1 (t := i32)
    (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1)
    (fun st => w.toNat - st.1)
    (cpopInitOuterInv h a_off w buf0 hdr3 g aw ht lp R) ?_ ?_
  · intro Jk hJk
    exact hJk (0, lp) m3 ⟨Nat.zero_le _, rfl, fun _ _ => rfl,
      by simpa using sliceLitsWf_zero buf0.toNat (by c0_grind),
      fun _ hk => False.elim (Nat.not_lt_zero _ hk), hm3⟩
  · rintro Jk ⟨i, lpk⟩ mk_m ⟨hi_le, hk_len, hk_pres, hk_wf, hk_val, hk_m⟩ hIHk
    clear hm3
    try dsimp only at hi_le hk_len hk_pres hk_wf hk_val hk_m
    have hi32 := bv32_ofNat_toNat (j := i) (by c0_grind)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i < w.toNat := by c0_grind
          have hiw_le : i * w.toNat + w.toNat ≤ w.toNat * w.toNat := by
            calc i * w.toNat + w.toNat = (i + 1) * w.toNat := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ w.toNat * w.toNat := Nat.mul_le_mul_right w.toNat (Nat.succ_le_of_lt hi_lt)
          obtain ⟨_, hd_i, hs_lt, hd_lt, hs_get⟩ :=
            cpop_init_outer_bounds (a_off := a_off) (buf0 := buf0) (hdr3 := hdr3)
              hi_lt hw2_32 (by c0_grind) (by c0_grind) (by c0_grind) (by c0_grind) hk_pres
        fsteps_nogrp
        ftactic =>
          let lpR0 := lpk.set (buf0.toNat + i * w.toNat) (lp.getD (a_off.toNat + i) 0#32)
          refine wp_while_state1 (t := i32)
            (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1)
            (fun st => w.toNat - st.1)
            (cpopInitInnerInv h w buf0 i hdr3 aw ht lpk lpR0 R) ?_ ?_
          · intro Jj hJj
            refine hJj (1, lpR0) _
              ⟨Nat.le_refl _, by c0_grind, by simp [lpR0],
                fun p _ => getD_set_ne _ _ _ _ _ (by c0_grind),
                fun _ h0 h1 => by c0_grind, rfl, ?_⟩
            have heq : lpk.set (buf0 + BitVec.ofNat 32 i * w).toNat
                lpk[(a_off + BitVec.ofNat 32 i).toNat] = lpR0 := by
              dsimp only [lpR0]; rw [hd_i, hs_get hs_lt]
            rw [← heq]; framecalc
          · rintro Jj ⟨k, lpj⟩ mj_m
              ⟨hk1, hk_lew, hj_len, hj_pres, hj_zero, hj_bit0, hj_m⟩ hIHj
            clear hk_m
            try dsimp only at hk1 hk_lew hj_len hj_pres
            try dsimp only at hj_zero hj_bit0 hj_m
            have hk32 := bv32_ofNat_toNat (j := k) (by c0_grind)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hk_lt : k < w.toNat := by c0_grind
                  have hrk := cpop_row_add_k_toNat buf0 w hi_lt hk_lt hw2_32 (by c0_grind)
                  have hrk_lt : (buf0 + BitVec.ofNat 32 i * w +
                      BitVec.ofNat 32 k).toNat < lpj.length := by rw [hrk]; c0_grind
                fsteps_nogrp
                ftactic =>
                  erw [bv32_ofNat_add1 (by c0_grind)]
                  exact hIHj (k + 1, _) _ (by c0_grind)
                    (cpop_init_inner_step hk1 hk_lt (by c0_grind) hj_len hj_pres hj_zero hj_bit0
                      (by rw [← hrk]; framecalc))
              · ftactic =>
                  have hkw : k = w.toNat := by c0_grind
                  subst hkw
                  erw [bv32_ofNat_add1 (by c0_grind)]
                  exact hIHk (i + 1, lpj) mj_m (by c0_grind)
                    (cpop_init_outer_step (aig_len_pos_of_inv hinv3) hi_lt (by c0_grind)
                      hl3_cap (by c0_grind)
                      ⟨by c0_grind, fun j hj => by rw [haig3]; exact hwf_a.2 j hj⟩
                      hk_len hk_pres hk_wf hk_val
                      ⟨hk1, Nat.le_refl _, hj_len, hj_pres, hj_zero, hj_bit0, hj_m⟩)
      · ftactic =>
          have hiw : i = w.toNat := by c0_grind
          subst hiw
          exact cpop_halve_wp hΓ_rel hΓ_layer ho ho3 hw1_gt hw2_32 hwh_32 hptr0 hcaplen
            hl1_nat hl1_cap hbuf0_nat hbuf1_nat hl3_nat hl3_cap hf03 hinv3 hk_len hk_pres
            hk_wf (cpop_init_sum_eq hk_val) hk_m hpost

/-- WP soundness proof for `bv_blast_cpop` against `bvBlastCpopSpec`. -/
public theorem bv_blast_cpop_wp (Γ : Env)
    (hΓ_ok : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hΓ_mark : Γ.Has "bv_lits_mark" bvLitsMarkSpec)
    (hΓ_alloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hΓ_rel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hΓ_layer : Γ.Has "bv_blast_cpop_layer" bvBlastCpopLayerSpec) :
    bvBlastCpopSpec.Le (Func.wp Γ bv_blast_cpop_body) := by
  intro ⟨h, a_off, w, ⟨⟩⟩ m Q X
  rintro ⟨hdr, g, aw, ht, lp, R, hinv, hcaplen, hwf, hm, hpost⟩
  have hw_lt32 : w.toNat < 2 ^ 32 := w.isLt
  have hcap0_32 : hdr.lits_cap.toNat < 2 ^ 32 := hdr.lits_cap.isLt
  unfold Func.wp bv_blast_cpop_body
  refine wp_join0 (fun ml => ml = m ∧ (hdr.oom ≠ 0#32 ∨
    ¬(hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
      (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧ a_off.toNat + w.toNat ≤ hdr.lits_len.toNat))) ?_ ?_
  · rintro _ ml ⟨rfl, hbad⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        exact cpop_oom_post (Modifies.set_oom _ hdr 1#32) (Aig.extends_rfl g) (by c0_grind)
          { hinv with } rfl (fun _ _ => rfl) (by simp) (Nat.le_refl _) (fun _ _ => rfl)
          (fun ho hl hp ha _ _ _ _ _ => hbad.elim (fun hne => hne ho)
            (fun hnot => hnot ⟨hl, hp, ha⟩)) (by fperm) hpost
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, Or.inl (by c0_grind)⟩
      · ftactic => have ho : hdr.oom = 0#32 := by c0_grind
        fcall! hΓ_ok
        fsteps_nogrp
        · fcall! hΓ_mark
          ftactic =>
            have hlencap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat := by assumption
            have hptr : 0 < w.toNat → hdr.lits_ptr ≠ 0#64 := by assumption
            have haw_ok : a_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by c0_grind
            have hwf_a := hwf ho hlencap hptr haw_ok
            refine lits_alloc_step hΓ_alloc ho hlencap hm ?_ fun hnofit1 m1 hm1 => by
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact cpop_oom_post (Modifies.set_oom _ hdr 1#32) (Aig.extends_rfl g) (by
                    c0_grind)
                    { hinv with } rfl (fun _ _ => rfl) (by simp) (Nat.le_refl _) (fun _ _ => rfl)
                    (fun _ _ _ _ _ _ hcap _ _ => hnofit1 (by c0_grind)) hm1 hpost
            intro hfit1 m1 hm1
            clear hm
            let hdr1 : BVHdrState := { hdr with lits_len := hdr.lits_len + w }
            have hl1_nat : hdr1.lits_len.toNat = hdr.lits_len.toNat + w.toNat := by
              dsimp only [hdr1]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by c0_grind)]
            have hl1_cap : hdr1.lits_len.toNat ≤ hdr1.lits_cap.toNat := by
              change hdr1.lits_len.toNat ≤ hdr.lits_cap.toNat; c0_grind
            have hf01 : hdr.DcBlastFrame hdr1 := blastFrame_with_lits_len hdr _
            sym =>
              fsteps_nogrp
              · ftactic =>
                  subst hc
                  exact hpost hdr.lits_len hdr1 g aw ht lp m1 hf01 (Aig.extends_rfl g)
                    (by c0_grind) { hinv with } rfl (fun _ _ => rfl) (fun hne => absurd ho hne)
                    (fun _ _ _ _ _ _ _ _ _ => ho) (fun hne => absurd ho hne)
                    (fun _ => ⟨rfl, rfl, hl1_cap, sliceLitsWf_zero _
                      (by dsimp only [hdr1]; erw [BitVec.add_zero]; exact Nat.le_refl _),
                      fun _ => by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp at hi⟩) hm1
              · ftactic =>
                  have hw1_n : w.toNat = 1 := by rw [hc]; rfl
                  have ha_lp : a_off.toNat < lp.length := by c0_grind
                  have hout_lp : hdr.lits_len.toNat < lp.length := by c0_grind
                  exact cpop_w1_post ho hc ha_lp hout_lp hl1_nat hl1_cap hinv hwf_a
                    (by framecalc) hpost
              · ftactic =>
                  have hnw1 : w ≠ 1#32 := hc
                  have hnw0 : w ≠ 0#32 := by assumption
                  have hw1_gt : 1 < w.toNat := by
                    have : w.toNat ≠ 1 := fun hz =>
                      hnw1 (BitVec.eq_of_toNat_eq (by simpa using hz))
                    have : w.toNat ≠ 0 := fun hz => hnw0 (BitVec.eq_of_toNat_eq hz)
                    c0_grind
                  have hptr0 : hdr.lits_ptr ≠ 0#64 := hptr (by c0_grind)
                  have hw_lt64 : w.toNat < 2 ^ 64 := Nat.lt_trans w.isLt (by decide)
                  have hw1_64 : w.toNat + 1 < 2 ^ 64 := by have := w.isLt; c0_grind
                  have hw2_lt64 : w.toNat * w.toNat < 2 ^ 64 :=
                    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' w.isLt w.isLt) (by decide)
                  have hwh_lt64 : (w.toNat + 1) / 2 * w.toNat < 2 ^ 64 :=
                    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul''
                      (show (w.toNat + 1) / 2 < 2 ^ 32 by c0_grind) w.isLt) (by decide)
                  refine wp_join0 (fun ml => ml = m1 ∧
                    ¬(w.toNat * w.toNat < 2 ^ 32 ∧ (w.toNat + 1) / 2 * w.toNat < 2 ^ 32)) ?_ ?_
                  · rintro _ ml ⟨hml, hnot⟩
                    subst hml
                    generalize hs1 : hdr1 = s1
                    have hm1_s : (bvHdrMem h s1 ⋆ array64 s1.aig_ptr aw ⋆
                        array (t := i32) s1.ht_ptr ht ⋆
                        array (t := i32) s1.lits_ptr lp ⋆ R) ml := by
                      rw [← hs1]; exact hm1
                    clear hm1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        subst hs1
                        have hm_oom : (bvHdrMem h { hdr1 with oom := 1#32 } ⋆
                            array64 hdr1.aig_ptr aw ⋆ array (t := i32) hdr1.ht_ptr ht ⋆
                            array (t := i32) hdr1.lits_ptr lp ⋆ R) _ :=
                          sep_cast ‹_› (by sep_perm)
                        refine lits_release_step hΓ_rel (hdr := { hdr1 with oom := 1#32 })
                          (mark := hdr.lits_len) (by c0_grind) hm_oom
                          fun m'' hm'' => ?_
                        have hinv1 : AigInv hdr1 g aw ht := { hinv with }
                        exact cpop_oom_post (hf01.with_lits_len_oom hdr.lits_len 1#32)
                          (Aig.extends_rfl g) (by c0_grind) { hinv1 with } rfl
                          (fun _ _ => rfl) (by simp) (Nat.le_refl _) (fun _ _ => rfl)
                          (fun _ _ _ _ hw2 hwh _ _ _ => hnot ⟨hw2, hwh⟩) hm'' hpost
                  · intro Jw hJw
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          simp only [BitVec.reduceToNat, Nat.reducePow,
                            Nat.mod_eq_of_lt hw_lt64, Nat.mod_eq_of_lt hw2_lt64] at hc
                          exact ⟨rfl, fun ⟨h1, _⟩ => by c0_grind⟩
                      · ftactic =>
                          simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                            BitVec.toNat_add, FC.bv32_setWidth64_toNat, BitVec.reduceToNat,
                            Nat.reducePow, Nat.mod_eq_of_lt hw_lt64, Nat.mod_eq_of_lt hw1_64,
                            Nat.pow_one, Nat.mod_eq_of_lt hwh_lt64] at hc
                          exact ⟨rfl, fun ⟨_, h2⟩ => by c0_grind⟩
                      · fcall! hΓ_mark
                        fsteps_nogrp
                        ftactic =>
                          simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                            BitVec.toNat_add, FC.bv32_setWidth64_toNat, BitVec.reduceToNat,
                            Nat.reducePow, Nat.pow_one, Nat.mod_eq_of_lt hw_lt64,
                            Nat.mod_eq_of_lt hw1_64, Nat.mod_eq_of_lt hw2_lt64,
                            Nat.mod_eq_of_lt hwh_lt64] at *
                          have hw2_32 : w.toNat * w.toNat < 2 ^ 32 := by c0_grind
                          have hwh_32 : (w.toNat + 1) / 2 * w.toNat < 2 ^ 32 := by c0_grind
                          have htr2 := cpop_ww_trunc_toNat hw2_32
                          have htrh := cpop_half_trunc_toNat hwh_32
                          let ww32 :=
                            BitVec.setWidth 32 (BitVec.setWidth 64 w * BitVec.setWidth 64 w)
                          let hw32 := BitVec.setWidth 32
                            (((BitVec.setWidth 64 w + (1 : BitVec 64)) >>> (1 : Nat)) *
                              BitVec.setWidth 64 w)
                          let buf0 := hdr.lits_len + w
                          have hbuf0_nat : buf0.toNat = hdr.lits_len.toNat + w.toNat := hl1_nat
                          have hbuf0_cap : buf0.toNat ≤ hdr.lits_cap.toNat := hl1_cap
                          refine cpop_lits_alloc_flat hΓ_alloc (lenK := buf0) ho htr2 hbuf0_cap hm1
                            ?_ fun hnofit2 m2 hm2 => by
                              sym => fsteps_nogrp; ftactic =>
                                exact cpop_alloc_rel_oom hΓ_rel (lenK := buf0) hw1_gt (by c0_grind)
                                  hinv (fun hcap => hnofit2 (by c0_grind)) hm2 hpost (fun _ h => h)
                          intro hfit2 hbuf1_add hbuf1_le m2 hm2
                          clear hm1
                          let buf1 := buf0 + ww32
                          have hbuf1_nat : buf1.toNat = buf0.toNat + w.toNat * w.toNat := hbuf1_add
                          have hbuf1_cap : buf1.toNat ≤ hdr.lits_cap.toNat := hbuf1_le
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine cpop_lits_alloc_flat hΓ_alloc (lenK := buf1) ho htrh hbuf1_cap
                                hm2 ?_ fun hnofit3 m3 hm3 => by
                                  sym => fsteps_nogrp; ftactic =>
                                    exact cpop_alloc_rel_oom hΓ_rel (lenK := buf1) hw1_gt
                                      (by c0_grind) hinv (fun hcap => hnofit3 (by c0_grind)) hm3
                                        hpost
                                      (fun _ h => h)
                              intro hfit3 hl3_add hl3_le m3 hm3_raw
                              clear hm2 hfit2 hfit3 hbuf1_add hbuf1_le
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact cpop_loops_wp hΓ_rel hΓ_layer
                                    (hdr3 := { hdr with lits_len := buf1 + hw32 })
                                    ho ho hw1_gt hw2_32 hwh_32 hptr0 hcaplen haw_ok hwf_a
                                    hl1_nat hl1_cap hbuf0_nat hbuf1_nat hl3_add hl3_le
                                    (blastFrame_with_lits_len hdr _) rfl { hinv with } hm3_raw
                                      hpost
        · ftactic => exact ⟨rfl, Or.inr fun ⟨h1, h2, _⟩ => hc ⟨h1, h2, by c0_grind, by c0_grind⟩⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
