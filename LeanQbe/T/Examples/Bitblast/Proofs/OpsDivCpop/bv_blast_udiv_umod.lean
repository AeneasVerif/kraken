/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_udiv_umod
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_sub_with_borrow
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_ite_into
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_mark
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.DivHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_udiv_umod` (`Proofs.OpsDivCpop.bv_blast_udiv_umod`)

Proves `bv_blast_udiv_umod_wp` (`bvBlastUdivUmodSpec.Le (Func.wp Γ bv_blast_udiv_umod_body)`).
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

c0_subexpr! udivLoopsSub from bv_blast_udiv_umod_body at
  [entry, letSkip 1, loadSkip 1, letSkip 1, jnzF, callSkip 1, jnzT, callSkip 1, jnzT,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, group]

c0_subexpr! udivMainSub from bv_blast_udiv_umod_body at
  [entry, letSkip 1, loadSkip 1, letSkip 1, jnzF, callSkip 1, jnzT, callSkip 1, jnzT,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1,
   body 0, letSkip 1, jnzF, callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF, group]

c0_subexpr! udivSubIteSub from bv_blast_udiv_umod_body at
  [entry, letSkip 1, loadSkip 1, letSkip 1, jnzF, callSkip 1, jnzT, callSkip 1, jnzT,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1,
   body 0, letSkip 1, jnzF, callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   body 0, letSkip 1, jnzT, letSkip 9, loadSkip 1, storeSkip 1,
   body 0, letSkip 1, jnzF]

c0_subexpr! udivShiftQSub from bv_blast_udiv_umod_body at
  [entry, letSkip 1, loadSkip 1, letSkip 1, jnzF, callSkip 1, jnzT, callSkip 1, jnzT,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1,
   body 0, letSkip 1, jnzF, callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   body 0, letSkip 1, jnzT, letSkip 9, loadSkip 1, storeSkip 1,
   body 0, letSkip 1, jnzF, callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, jnzT, letSkip 1, group]

c0_subexpr! udivTailSub from bv_blast_udiv_umod_body at
  [entry, letSkip 1, loadSkip 1, letSkip 1, jnzF, callSkip 1, jnzT, callSkip 1, jnzT,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF,
   callSkip 2, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1,
   body 0, letSkip 1, jnzF, callSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   body 0, letSkip 1, jnzF, group]

private theorem udiv_lits_alloc_flat {Γ : Env} {Q : Post [i32]} {X : XPost}
    (halloc : ∀ xs m' Q' X', bvLitsAllocSpec xs m' Q' X' →
      Γ "bv_lits_alloc" [i64, i32] [i32] xs m' Q' X')
    {h : Val i64} {w lenK : Val i32} {c : Nat}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    {hdr0 : BVHdrState} {aw0 : List (BitVec 64)} {ht0 lp0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ho : hdr0.oom = 0#32)
    (hlK : lenK.toNat = hdr0.lits_len.toNat + c * w.toNat)
    (hlcap : lenK.toNat ≤ hdr0.lits_cap.toNat)
    (hm : (bvHdrMem h { hdr0 with lits_len := lenK } ⋆ array64 hdr0.aig_ptr aw0 ⋆
      array (t := i32) hdr0.ht_ptr ht0 ⋆ array (t := i32) hdr0.lits_ptr lp0 ⋆ R) m)
    (hok : w.toNat ≤ hdr0.lits_cap.toNat - lenK.toNat →
      (lenK + w).toNat = hdr0.lits_len.toNat + (c + 1) * w.toNat →
      (lenK + w).toNat ≤ hdr0.lits_cap.toNat →
      ∀ m', (bvHdrMem h { hdr0 with lits_len := lenK + w } ⋆ array64 hdr0.aig_ptr aw0 ⋆
        array (t := i32) hdr0.ht_ptr ht0 ⋆ array (t := i32) hdr0.lits_ptr lp0 ⋆ R) m' →
      wp Γ Q X (k (lenK, ())) m')
    (hfail : ¬ (w.toNat ≤ hdr0.lits_cap.toNat - lenK.toNat) →
      ∀ m', (bvHdrMem h { hdr0 with lits_len := lenK, oom := 1#32 } ⋆
        array64 hdr0.aig_ptr aw0 ⋆ array (t := i32) hdr0.ht_ptr ht0 ⋆
        array (t := i32) hdr0.lits_ptr lp0 ⋆ R) m' →
      wp Γ Q X (k (0xFFFFFFFF#32, ())) m') :
    wp Γ Q X (.call "bv_lits_alloc" (as := [i64, i32]) (bs := [i32])
      (.var h, .var w, ()) k) m := by
  refine lits_alloc_step halloc (hdr := { hdr0 with lits_len := lenK }) ho hlcap hm
    (fun hfit m' hm' => ?_) (fun hnofit m' hm' => hfail hnofit m' hm')
  have hcap32 := hdr0.lits_cap.isLt
  have hadd : (lenK + w).toNat = lenK.toNat + w.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by dsimp only at hfit; c0_grind)]
  exact hok hfit (by rw [hadd, hlK, Nat.succ_mul]; c0_grind)
    (by dsimp only at hfit; c0_grind) m' hm'

private theorem udiv_alloc_rel_oom {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hrel : ∀ xs m' Q' X', bvLitsReleaseSpec xs m' Q' X' →
      Γ "bv_lits_release" [i64, i32] [] xs m' Q' X')
    {h : Val i64} {n_off d_off w want_rem lenK : BitVec 32} {c : Nat}
    {k : Tup Val [] → Expr Val Cont [i32]}
    {hdr0 : BVHdrState} {g0 : Aig} {aw0 : List (BitVec 64)} {ht0 lp0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mK : Mem 64}
    (hQ : UdivPostFn h n_off d_off w want_rem hdr0 g0 lp0 R Q)
    (hc5 : c + 1 ≤ 5)
    (hlK : lenK.toNat = hdr0.lits_len.toNat + c * w.toNat)
    (hinv0 : AigInv hdr0 g0 aw0 ht0)
    (hnofit : ¬ (w.toNat ≤ hdr0.lits_cap.toNat - lenK.toNat))
    (hmK : (bvHdrMem h { hdr0 with lits_len := lenK, oom := 1#32 } ⋆
      array64 hdr0.aig_ptr aw0 ⋆ array (t := i32) hdr0.ht_ptr ht0 ⋆
      array (t := i32) hdr0.lits_ptr lp0 ⋆ R) mK)
    (hk : ∀ mF, Q (0xFFFFFFFF#32, ()) mF → wp Γ Q X (k ()) mF) :
    wp Γ Q X (.call "bv_lits_release" (as := [i64, i32]) (bs := [])
      (.var h, .var hdr0.lits_len, ()) k) mK :=
  lits_release_step hrel (hdr := { hdr0 with lits_len := lenK, oom := 1#32 })
    (by dsimp only; c0_grind) hmK fun mF hmF =>
    hk mF (udiv_alloc_oom_post hQ (hdrK := { hdr0 with lits_len := lenK }) hc5
      (blastFrame_with_lits_len hdr0 lenK) rfl (by dsimp only; exact hlK) hinv0
      (by dsimp only; exact hnofit) hmF)

private theorem udiv_ite_rel_oom {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hrel : ∀ xs m' Q' X', bvLitsReleaseSpec xs m' Q' X' →
      Γ "bv_lits_release" [i64, i32] [] xs m' Q' X')
    {h : Val i64} {n_off d_off w want_rem : BitVec 32} {ite_ok : Bool}
    {k : Tup Val [] → Expr Val Cont [i32]}
    {hdr0 hdrPrev hdrF : BVHdrState} {g0 gPrev gF : Aig} {awF : List (BitVec 64)}
    {htF lp0 lpF : List (BitVec 32)} {R : Mem 64 → Prop} {mF : Mem 64}
    (hQ : UdivPostFn h n_off d_off w want_rem hdr0 g0 lp0 R Q)
    (hnc : ite_ok ≠ true) (hiff : ite_ok = true ↔ hdrF.oom = 0#32)
    (hle_len : hdr0.lits_len.toNat ≤ hdrF.lits_len.toNat)
    (hfPrev : hdr0.DcBlastFrame hdrPrev) (hfF : hdrPrev.AigFrame hdrF)
    (hlePrev : g0 ≤ gPrev) (hleF : gPrev ≤ gF)
    (hndPrev : gPrev.nodes.size + 3 * w.toNat ≤
      g0.nodes.size + (7 * w.toNat + 12 * w.toNat * w.toNat))
    (hndF : gF.nodes.size ≤ gPrev.nodes.size + 3 * w.toNat)
    (hinvF : AigInv hdrF gF awF htF) (hlenF : lpF.length = lp0.length)
    (hpresF : ∀ p, p < hdr0.lits_len.toNat → lpF.getD p 0#32 = lp0.getD p 0#32)
    (hboundF : gPrev.A + 1 + gPrev.nodes.size + 3 * w.toNat ≤ hdrPrev.aig_cap.toNat →
      gPrev.nodes.size + 3 * w.toNat ≤ bvMaxGates → hdrF.oom = 0#32)
    (hmemF : (bvHdrMem h hdrF ⋆ array64 hdrF.aig_ptr awF ⋆
      array (t := i32) hdrF.ht_ptr htF ⋆ array (t := i32) hdrF.lits_ptr lpF ⋆ R) mF)
    (hk : ∀ mR, Q (0xFFFFFFFF#32, ()) mR → wp Γ Q X (k ()) mR) :
    wp Γ Q X (.call "bv_lits_release" (as := [i64, i32]) (bs := [])
      (.var h, .var hdr0.lits_len, ()) k) mF :=
  lits_release_step hrel (mark := hdr0.lits_len) hle_len hmemF fun mR hmR =>
    hk mR (udiv_op_oom_post (kGates := 3 * w.toNat) hQ hfPrev (hfPrev.trans hfF.mono) hlePrev
      (Aig.extends_trans hlePrev hleF) hndPrev (by c0_grind) hinvF hlenF hpresF
      (fun hz => hnc (hiff.mpr hz)) hboundF hmR)

private theorem udiv_tail_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hrel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hite : Γ.Has "bv_blast_ite_into" bvBlastIteIntoSpec)
    {h : BitVec 64} {n_off d_off w want_rem q_off r_off rp_off diff_off d_is_zero dum : BitVec 32}
    {hdr0 hdr5 hdrEq hdr : BVHdrState} {g0 gEq g : Aig}
    {aw0 awEq aw : List (BitVec 64)} {ht0 htEq ht lp0 lpz lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {ms : Mem 64}
    (hQ : UdivPostFn h n_off d_off w want_rem hdr0 g0 lp0 R Q)
    (hoom0 : hdr0.oom = 0#32) (hptr0 : hdr0.lits_ptr ≠ 0#64)
    (_hcaplen5 : hdr5.lits_cap.toNat ≤ lp0.length)
    (_hlencap5 : hdr5.lits_len.toNat ≤ hdr5.lits_cap.toNat)
    (hlencapEq : hdrEq.lits_len.toNat ≤ hdrEq.lits_cap.toNat)
    (hcaplenEq : hdrEq.lits_cap.toNat ≤ lpz.length)
    (hn : n_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hd : d_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (h1_nat : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat)
    (hq_eq : q_off.toNat = hdr0.lits_len.toNat + w.toNat)
    (hr_eq : r_off.toNat = q_off.toNat + w.toNat)
    (hrp_eq : rp_off.toNat = r_off.toNat + w.toNat)
    (hdiff_eq : diff_off.toNat = rp_off.toNat + w.toNat)
    (hlen5 : diff_off.toNat + w.toNat = hdr5.lits_len.toNat)
    (hfEq : hdr5.AigFrame hdrEq)
    (hframe0Eq : hdr0.DcBlastFrame hdrEq) (hframe : hdrEq.DcBlastFrame hdr)
    (hleEq : g0 ≤ gEq) (hle : gEq ≤ g)
    (hnodesEq : gEq.nodes.size ≤ g0.nodes.size + 4 * w.toNat)
    (hnodes : g.nodes.size ≤ gEq.nodes.size + w.toNat * (12 * w.toNat))
    (hinv5 : AigInv hdr5 g0 aw0 ht0) (hinvEq : AigInv hdrEq gEq awEq htEq)
    (hinv : AigInv hdr g aw ht) (hoom : hdr.oom = 0#32)
    (hlptr : hdr.lits_ptr = hdr0.lits_ptr) (hlen_eq : hdr.lits_len = hdrEq.lits_len)
    (hz_len : lpz.length = lp0.length) (hlen_lp : lp.length = lpz.length)
    (hpresZ_0 : ∀ p, p < q_off.toNat → lpz.getD p 0#32 = lp0.getD p 0#32)
    (hpres0 : ∀ p, p < q_off.toNat → lp.getD p 0#32 = lpz.getD p 0#32)
    (hwfn5 : SliceLitsWf hdr5 lp0 n_off.toNat w.toNat)
    (hwf_nZ : SliceLitsWf hdr5 lpz n_off.toNat w.toNat)
    (hwf_dZ : SliceLitsWf hdr5 lpz d_off.toNat w.toNat)
    (hwf_nEq : SliceLitsWf hdrEq lpz n_off.toNat w.toNat)
    (hwfq : SliceLitsWf hdr lp q_off.toNat w.toNat)
    (hwfr : SliceLitsWf hdr lp r_off.toNat w.toNat)
    (hqZ : ∀ ρ, sliceVal g0 ρ lpz q_off.toNat w.toNat = 0#w.toNat)
    (hd0_lt : (d_is_zero >>> 1).toNat < hdrEq.aig_len.toNat)
    (hd0_val : ∀ ρ, gEq.evalLit ρ (UInt32.ofBitVec d_is_zero) =
      decide (sliceVal g0 ρ lpz d_off.toNat w.toNat = sliceVal g0 ρ lpz q_off.toNat w.toNat))
    (hdiv_inv : ∀ ρ,
      let out := BitVec.divRec w.toNat
        { n := sliceVal gEq ρ lpz n_off.toNat w.toNat,
          d := sliceVal gEq ρ lpz d_off.toNat w.toNat }
        (BitVec.DivModState.init w.toNat)
      sliceVal g ρ lp q_off.toNat w.toNat = out.q ∧
      sliceVal g ρ lp r_off.toNat w.toNat = out.r)
    (hms : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) ms) :
    wp Γ Q X (udivTailSub h n_off w want_rem hdr0.lits_len hdr0.lits_len
      (hdr0.lits_len + w) q_off r_off rp_off hdr0.lits_ptr d_is_zero
      dum) ms := by
  have hw_lt32 : w.toNat < 2 ^ 32 := w.isLt
  have hcap5_32 : hdr5.lits_cap.toNat < 2 ^ 32 := hdr5.lits_cap.isLt
  have hlen5_eq := congrArg BitVec.toNat hfEq.lits_len
  have hframe0W := hframe0Eq.trans hframe
  have hle0W := Aig.extends_trans hleEq hle
  have hmulW : w.toNat * (12 * w.toNat) = 12 * w.toNat * w.toNat := by
    rw [Nat.mul_comm w.toNat (12 * w.toNat), Nat.mul_assoc]
  have hlencapW : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat := by
    rw [hlen_eq, hframe.lits_cap]; exact hlencapEq
  have hcaplenW : hdr.lits_cap.toNat ≤ lp.length := by
    rw [hlen_lp, hframe.lits_cap]; exact hcaplenEq
  obtain ⟨hwf_nW, hd0_ltW, hd0_valW, hn_agreeW, hdivW'⟩ :=
    udiv_after_steps_facts (n_off := n_off) (d_off := d_off) (w := w) (q_off := q_off)
      (r_off := r_off) (by c0_grind) (by c0_grind) hinv5 hinvEq hinv hleEq hle hlen_eq hwfn5
      hwf_nEq hwf_nZ hwf_dZ hpresZ_0 hpres0 hqZ hd0_lt hd0_val hdiv_inv
  dsimp only [udivTailSub]
  refine wp_join_group (fun (_ : Tup Val [i32]) ml =>
    udivDoneJoinInv h n_off d_off w hdr0.lits_len want_rem hdr0 hdr g0 lp0 R ml)
    (fun _ _ m' ⟨hdr', g', aw', ht', lp', hf', hle', hnd', hinv', hoom',
        hlen', hlp', hpres', hwf', hval', hm'⟩ =>
      lits_release_step hrel (mark := hdr0.lits_len + w)
        (by rw [hlen', hlen_eq, hlen5_eq, h1_nat]; c0_grind) hm'
        fun m'' hm'' => udiv_done_post hQ hoom0 hframe0W hlencapW
          (by rw [hlen_eq, hlen5_eq]; c0_grind) hf' hle' hnd' hinv' hoom'
          hlp' hpres' hwf' hval' hm'') fun Jfin hJfin => ?_
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hrem : want_rem ≠ 0#32 := hc
        refine udiv_ite_step hite (c := d_is_zero) (t_off := n_off) (f_off := r_off)
          (out_off := hdr0.lits_len) (w := w) hinv hoom hcaplenW hlencapW
          (fun _ => hlptr ▸ hptr0) hd0_ltW hwf_nW hwfr
          (by rw [hlen_eq, hlen5_eq]; c0_grind)
          (by unfold DisjointSlice; c0_grind) (by unfold DisjointSlice; c0_grind) hms ?_
        intro ite_ok hdrF gF awF htF lpF mF hfF hleF hnodesF hinvF hlenF hpresF
          hoomF_iff hboundF hite_valF hmemF
        clear hms
        have hpresF_0 : ∀ p, p < hdr0.lits_len.toNat →
            lpF.getD p 0#32 = lp0.getD p 0#32 := fun p hp => by
          rw [hpresF p (Or.inl hp), hpres0 p (by c0_grind), hpresZ_0 p (by c0_grind)]
      fsteps_nogrp
      · ftactic =>
          exact udiv_rem_ok_inv hrem hframe0W hfF hle0W hleF (by c0_grind) hnodesF
            hinvF (hoomF_iff.mp hc) (hlenF.trans (hlen_lp.trans hz_len)) hpresF_0
            (hite_valF hc).1 (hite_valF hc).2 hd0_valW hn_agreeW
            (fun ρ => (hdivW' ρ).2) hmemF
      · ftactic =>
          exact udiv_ite_rel_oom hrel hQ (by simp [hc]) hoomF_iff
            (by rw [hfF.lits_len, hlen_eq, hlen5_eq]; c0_grind) hframe0W hfF hle0W hleF
            (by c0_grind) hnodesF hinvF (hlenF.trans (hlen_lp.trans hz_len)) hpresF_0
            hboundF hmemF (fun _ h => h)
    · ftactic =>
        have hrem : want_rem = 0#32 := hc
        refine wp_while_state1 (t := i32)
          (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1)
          (fun st => w.toNat - st.1) (udivZeroRpInv h w rp_off hdr aw ht lp R) ?_ ?_
        · intro Jzr hJzr
          exact hJzr (0, lp) ms ⟨Nat.zero_le _, rfl, fun _ _ => rfl,
            fun _ hj => by c0_grind, hms⟩
        rintro Jzr ⟨kz, lpzr⟩ mzr ⟨hkz_le, hkz_len, hkz_pres, hkz_z, hkz_m⟩ hIHzr
        clear hms
        try dsimp only at hkz_le hkz_len hkz_pres hkz_z hkz_m
        have hkz32 := bv32_ofNat_toNat (j := kz) (by c0_grind)
      fsteps_nogrp
      · ftactic =>
          have hkz_lt : kz < w.toNat := by c0_grind
          have hrpk := bv32_add_ofNat_toNat rp_off (j := kz) (by c0_grind)
          have hrpk_lt : (rp_off + BitVec.ofNat 32 kz).toNat < lpzr.length := by
            rw [hkz_len, hlen_lp, hz_len]; c0_grind
          have hrpk_c : rp_off.toNat + kz < lpzr.length := hrpk ▸ hrpk_lt
        fsteps_nogrp
        ftactic =>
          erw [bv32_ofNat_add1 (by c0_grind)]
          exact hIHzr (kz + 1, _) _ (by c0_grind)
            (udiv_zero_rp_step hkz_lt (by rw [← hrpk]; exact hrpk_lt)
              hkz_len hkz_pres hkz_z (by
                rename_i pk pk_h _ hm_st
                rw [pk_h] at hm_st
                exact sep_cast hm_st (by ac_rfl)))
      · ftactic =>
          have hkz_eq : kz = w.toNat := by c0_grind
          subst hkz_eq
          have hwf_rpZ := sliceLitsWf_zero_of_all (aig_len_pos_of_inv hinv)
            (by rw [hlen_eq, hlen5_eq]; c0_grind) hkz_z
          have hwf_qZr := sliceLitsWf_of_agree (fun p _ _ => hkz_pres p (by c0_grind)) hwfq
          refine udiv_ite_step hite (c := d_is_zero) (t_off := rp_off)
            (f_off := q_off) (out_off := hdr0.lits_len) (w := w) hinv hoom
            (by rw [hkz_len]; exact hcaplenW) hlencapW (fun _ => hlptr ▸ hptr0)
            hd0_ltW hwf_rpZ hwf_qZr
            (by rw [hlen_eq, hlen5_eq]; c0_grind)
            (by unfold DisjointSlice; c0_grind) (by unfold DisjointSlice; c0_grind) hkz_m ?_
          intro ite_ok hdrF gF awF htF lpF mF hfF hleF hnodesF hinvF hlenF
            hpresF hoomF_iff hboundF hite_valF hmemF
          clear hkz_m
          have hpresF_0 : ∀ p, p < hdr0.lits_len.toNat →
              lpF.getD p 0#32 = lp0.getD p 0#32 := fun p hp => by
            rw [hpresF p (Or.inl hp), hkz_pres p (by c0_grind),
              hpres0 p (by c0_grind), hpresZ_0 p (by c0_grind)]
        fsteps_nogrp
        · ftactic =>
            exact udiv_quot_ok_inv (q_off := q_off) (rp_off := rp_off) hrem (by c0_grind) hframe0W
              hfF hle0W hleF (by c0_grind) hnodesF hinvF (hoomF_iff.mp hc)
              (hlenF.trans (hkz_len.trans (hlen_lp.trans hz_len))) hpresF_0
              hkz_pres hkz_z (hite_valF hc).1 (hite_valF hc).2 hd0_valW
              (fun ρ => (hdivW' ρ).1) hmemF
        · ftactic =>
            exact udiv_ite_rel_oom hrel hQ (by simp [hc]) hoomF_iff
              (by rw [hfF.lits_len, hlen_eq, hlen5_eq]; c0_grind) hframe0W hfF hle0W
              hleF (by c0_grind) hnodesF hinvF
              (hlenF.trans (hkz_len.trans (hlen_lp.trans hz_len))) hpresF_0 hboundF
              hmemF (fun _ h => h)

private theorem udiv_shift_q_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hnot : Γ.Has "bv_aig_not" bvAigNotSpec)
    {h lits_ptr : BitVec 64} {w q_off b_lit : BitVec 32}
    {step : Nat} {Js : Cont [i32, i32]}
    {hdr2 : BVHdrState} {aw2 : List (BitVec 64)} {ht2 lp4 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m4_s : Mem 64}
    (hw_pos : 0 < w.toNat) (hstep_lt : step < w.toNat)
    (hlptr2 : hdr2.lits_ptr = lits_ptr)
    (hmem4 : (bvHdrMem h hdr2 ⋆ array64 hdr2.aig_ptr aw2 ⋆
      array (t := i32) hdr2.ht_ptr ht2 ⋆ array (t := i32) hdr2.lits_ptr lp4 ⋆ R) m4_s)
    (hq_fit : q_off.toNat + w.toNat < 2 ^ 32)
    (hq_len4 : q_off.toNat + w.toNat ≤ lp4.length)
    (hJs_next : ∀ (lpq : List (BitVec 32)) (m6 : Mem 64),
      q_off.toNat < lpq.length →
      lpq.length = lp4.length →
      (∀ p, ¬ (q_off.toNat + 1 ≤ p ∧ p < q_off.toNat + w.toNat) →
        lpq.getD p 0#32 = lp4.getD p 0#32) →
      (∀ j, 1 ≤ j → j < w.toNat →
        lpq.getD (q_off.toNat + j) 0#32 = lp4.getD (q_off.toNat + (j - 1)) 0#32) →
      (bvHdrMem h hdr2 ⋆ array64 hdr2.aig_ptr aw2 ⋆ array (t := i32) hdr2.ht_ptr ht2 ⋆
        array (t := i32) hdr2.lits_ptr (lpq.set q_off.toNat (b_lit ^^^ 1#32)) ⋆ R) m6 →
      Js (BitVec.ofNat 32 w.toNat, BitVec.ofNat 32 (step + 1), ()) m6) :
    wp Γ Q X (udivShiftQSub q_off lits_ptr (Js, ()) (BitVec.ofNat 32 step)
      (BitVec.ofNat 32 w.toNat) b_lit (w - (1 : BitVec 32))) m4_s := by
  have hw_lt32 : w.toNat < 2 ^ 32 := w.isLt
  dsimp only [udivShiftQSub]
  refine wp_while_state1 (t := i32)
    (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1) (fun st => st.1)
    (udivShiftQInv h w q_off hdr2 aw2 ht2 lp4 R) ?_ ?_
  · intro Jq hJq
    exact cont_of_eq
      (proj := fun st : Nat × List (BitVec 32) => (BitVec.ofNat 32 st.1, ()))
      (w.toNat - 1, lp4) (by dsimp only [vals, Arg.val]; rw [udiv_w_sub1_eq hw_pos])
      (hJq (w.toNat - 1, lp4) m4_s ⟨Nat.le_refl _, rfl, fun _ _ => rfl,
        fun _ h1 h2 => by c0_grind, hmem4⟩)
  · rintro Jq ⟨kq, lpq⟩ mq ⟨hq_le, hq_len, hq_pres, hq_sh, hq_m⟩ hIHq
    clear hmem4; try dsimp only at hq_le hq_len hq_pres hq_sh hq_m
    have hkq32 := bv32_ofNat_toNat (j := kq) (by c0_grind)
    have hlq_ge : q_off.toNat + w.toNat ≤ lpq.length := by rw [hq_len]; exact hq_len4
    sym =>
      fsteps_nogrp
      · ftactic =>
          simp only [BitVec.reduceToNat] at hc; have hkq_pos : 0 < kq := by c0_grind
          obtain ⟨hqk1, hqk, hqk1_lt, hqk_lt, hqk_g⟩ :=
            udiv_shift_q_bounds (q_off := q_off) (lpq := lpq) hkq_pos hq_le hq_fit hlq_ge
          have hqk_c : q_off.toNat + kq < lpq.length := hqk ▸ hqk_lt
          have hqk1_c : q_off.toNat + kq - 1 < lpq.length := by c0_grind
        fsteps_nogrp
        ftactic =>
          erw [bv32_ofNat_sub1 (by c0_grind) (by c0_grind)]
          exact hIHq (kq - 1, _) _ (by c0_grind)
            (udiv_shift_q_step hkq_pos hq_le (by rw [← hqk]; exact hqk_lt)
              hq_len hq_pres hq_sh (by
                rename_i pk pk_h _ hm_st
                have hsubq : q_off.toNat + kq - 1 = q_off.toNat + (kq - 1) := by c0_grind
                rw [getElem_eq_getD lpq 0#32, hsubq] at pk_h
                rw [pk_h] at hm_st
                exact sep_cast hm_st (by ac_rfl)))
      · ftactic =>
          simp only [BitVec.reduceToNat] at hc
          have hkq0 : kq = 0 := by c0_grind
          subst hkq0; have hq0_lt : q_off.toNat < lpq.length := by c0_grind
        fcall! hnot
        fsteps_nogrp
        ftactic =>
          erw [bv32_ofNat_add1 (by c0_grind)]
          exact hJs_next lpq _ hq0_lt hq_len hq_pres hq_sh (by
            rename_i pk pk_h _ hm_st
            rw [pk_h] at hm_st
            exact sep_cast hm_st (by ac_rfl))

private theorem udiv_sub_ite_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hrel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hnot : Γ.Has "bv_aig_not" bvAigNotSpec)
    (hsub : Γ.Has "bv_blast_sub_with_borrow" bvBlastSubWithBorrowSpec)
    (hite : Γ.Has "bv_blast_ite_into" bvBlastIteIntoSpec)
    {h : BitVec 64} {n_off d_off w want_rem q_off r_off rp_off diff_off : BitVec 32}
    {step : Nat} {Js : Cont [i32, i32]}
    {hdr0 hdr5 hdrEq hdr : BVHdrState} {g0 gEq g : Aig}
    {awEq aw : List (BitVec 64)} {htEq ht lp0 lpz lp lpr : List (BitVec 32)}
    {R : Mem 64 → Prop} {mr : Mem 64}
    (hQ : UdivPostFn h n_off d_off w want_rem hdr0 g0 lp0 R Q)
    (hw_pos : 0 < w.toNat) (hstep_lt : step < w.toNat) (hptr0 : hdr0.lits_ptr ≠ 0#64)
    (hcaplen5 : hdr5.lits_cap.toNat ≤ lp0.length)
    (hlencap5 : hdr5.lits_len.toNat ≤ hdr5.lits_cap.toNat)
    (hlencapEq : hdrEq.lits_len.toNat ≤ hdrEq.lits_cap.toNat)
    (hcaplenEq : hdrEq.lits_cap.toNat ≤ lpz.length)
    (hd : d_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hq_eq : q_off.toNat = hdr0.lits_len.toNat + w.toNat)
    (hr_eq : r_off.toNat = q_off.toNat + w.toNat)
    (hrp_eq : rp_off.toNat = r_off.toNat + w.toNat)
    (hdiff_eq : diff_off.toNat = rp_off.toNat + w.toNat)
    (hlen5 : diff_off.toNat + w.toNat = hdr5.lits_len.toNat)
    (hlen5_eq : hdrEq.lits_len.toNat = hdr5.lits_len.toNat)
    (hframe0Eq : hdr0.DcBlastFrame hdrEq) (hframe : hdrEq.DcBlastFrame hdr)
    (hleEq : g0 ≤ gEq) (hle : gEq ≤ g)
    (hnodesEq : gEq.nodes.size ≤ g0.nodes.size + 4 * w.toNat)
    (hnodes : g.nodes.size ≤ gEq.nodes.size + step * (12 * w.toNat))
    (hinvEq : AigInv hdrEq gEq awEq htEq) (hinv : AigInv hdr g aw ht)
    (hoom : hdr.oom = 0#32) (hlptr : hdr.lits_ptr = hdr0.lits_ptr)
    (hlen_eq : hdr.lits_len = hdrEq.lits_len)
    (hz_len : lpz.length = lp0.length) (hlen2_init : lpr.length = lpz.length)
    (hpresZ_0 : ∀ p, p < q_off.toNat → lpz.getD p 0#32 = lp0.getD p 0#32)
    (hpres0 : ∀ p, p < q_off.toNat → lp.getD p 0#32 = lpz.getD p 0#32)
    (hpres_lt_rp : ∀ p, p < rp_off.toNat → lpr.getD p 0#32 = lp.getD p 0#32)
    (hwf_dEq : SliceLitsWf hdrEq lpz d_off.toNat w.toNat)
    (hwfq : SliceLitsWf hdr lp q_off.toNat w.toNat)
    (hwf_d2 : SliceLitsWf hdr lpr d_off.toNat w.toNat)
    (hwf_rp2 : SliceLitsWf hdr lpr rp_off.toNat w.toNat)
    (hval_rp2 : ∀ ρ, sliceVal g ρ lpr rp_off.toNat w.toNat =
      (sliceVal g ρ lp r_off.toNat w.toNat).shiftConcat
        ((sliceVal gEq ρ lpz n_off.toNat w.toNat).getLsbD (w.toNat - 1 - step)))
    (hdiv_inv : ∀ ρ,
      let out := BitVec.divRec step
        { n := sliceVal gEq ρ lpz n_off.toNat w.toNat,
          d := sliceVal gEq ρ lpz d_off.toNat w.toNat }
        (BitVec.DivModState.init w.toNat)
      sliceVal g ρ lp q_off.toNat w.toNat = out.q ∧
      sliceVal g ρ lp r_off.toNat w.toNat = out.r)
    (hr_m : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lpr ⋆ R) mr)
    (hJs_next : ∀ (hdr2 : BVHdrState) (g2 : Aig) (aw2 : List (BitVec 64))
      (ht2 lp6 : List (BitVec 32)) (m6 : Mem 64),
      udivStepInv h n_off d_off w q_off r_off hdrEq gEq lpz R
        (UdivStepState.mk (BitVec.ofNat 32 w.toNat) (step + 1) hdr2 g2 aw2 ht2 lp6) m6 →
      Js (BitVec.ofNat 32 w.toNat, BitVec.ofNat 32 (step + 1), ()) m6) :
    wp Γ Q X (udivSubIteSub h d_off w hdr0.lits_len q_off r_off rp_off
      diff_off hdr0.lits_ptr (Js, ()) (BitVec.ofNat 32 step)
      (BitVec.ofNat 32 w.toNat)) mr := by
  have hw_lt32 : w.toNat < 2 ^ 32 := w.isLt
  have hcap5_32 : hdr5.lits_cap.toNat < 2 ^ 32 := hdr5.lits_cap.isLt
  dsimp only [udivSubIteSub]
  refine udiv_sub_step hsub (a_off := rp_off) (b_off := d_off)
    (out_off := diff_off) (w := w) hinv hoom
    (by rw [hlen2_init, hframe.lits_cap]; exact hcaplenEq)
    (by rw [hlen_eq, hframe.lits_cap]; exact hlencapEq)
    (fun _ => hlptr ▸ hptr0) hwf_rp2 hwf_d2
    (by rw [hlen_eq, hlen5_eq]; c0_grind)
    (by unfold DisjointSlice; c0_grind) (by unfold DisjointSlice; c0_grind) hr_m ?_
  intro b_lit hdr1 g1 aw1 ht1 lp3 m3_s hf1 hle1 hnodes1 hinv1 hlen3 hpres3
    hbound1 hok1 hmem3
  clear hr_m
  have hframe01 := hframe0Eq.trans (hframe.trans hf1.mono)
  have hle01 := Aig.extends_trans hleEq (Aig.extends_trans hle hle1)
  have hpres_lt_q3 : ∀ p, p < q_off.toNat → lp3.getD p 0#32 = lp0.getD p 0#32 :=
    fun p hp => by
      rw [hpres3 p (Or.inl (by c0_grind)), hpres_lt_rp p (by c0_grind),
        hpres0 p hp, hpresZ_0 p hp]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hoom1 : hdr1.oom ≠ 0#32 := by c0_grind
        have := step_mul_12_le hstep_lt
        exact lits_release_step hrel (mark := hdr0.lits_len)
          (by rw [hf1.lits_len, hlen_eq, hlen5_eq]; c0_grind) hmem3 fun mR hmR =>
            udiv_op_oom_post (kGates := 9 * w.toNat) hQ (hframe0Eq.trans hframe)
              hframe01 (Aig.extends_trans hleEq hle) hle01 (by c0_grind) (by c0_grind)
              hinv1 (hlen3.trans (hlen2_init.trans hz_len))
              (fun p hp => hpres_lt_q3 p (by c0_grind)) hoom1 hbound1 hmR
    · ftactic =>
        have hoom1 : hdr1.oom = 0#32 := by c0_grind
        obtain ⟨hwf_diff3, hb_lt1, hb_val1⟩ := hok1 hoom1
        have hwf_rp3 := sliceLitsWf_of_inv_le hinv hinv1 hle1
          (by rw [hf1.lits_len]; exact Nat.le_refl _) hwf_rp2
          (fun p _ _ => hpres3 p (Or.inl (by c0_grind)))
        refine udiv_ite_step hite (c := b_lit) (t_off := rp_off)
          (f_off := diff_off) (out_off := r_off) (w := w) hinv1 hoom1
          (by rw [hlen3, hlen2_init, hf1.lits_cap, hframe.lits_cap]; exact hcaplenEq)
          (by rw [hf1.lits_len, hf1.lits_cap, hlen_eq, hframe.lits_cap]; exact hlencapEq)
          (fun _ => by rw [hf1.lits_ptr, hlptr]; exact hptr0) hb_lt1 hwf_rp3
          hwf_diff3 (by rw [hf1.lits_len, hlen_eq, hlen5_eq]; c0_grind)
          (by unfold DisjointSlice; c0_grind) (by unfold DisjointSlice; c0_grind) hmem3 ?_
        intro ite_ok hdr2 g2 aw2 ht2 lp4 m4_s hf2 hle2 hnodes2 hinv2 hlen4
          hpres4 hoom2_iff hbound2 hite_val hmem4
        clear hmem3
        have hlen4_init := hlen4.trans (hlen3.trans hlen2_init)
        have hlptr2 : hdr2.lits_ptr = hdr0.lits_ptr := by
          rw [hf2.lits_ptr, hf1.lits_ptr, hlptr]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hoom2 := hoom2_iff.mp hc
              obtain ⟨hwf_r4, hr4_val⟩ := hite_val hc
              exact udiv_shift_q_wp hnot (q_off := q_off) hw_pos hstep_lt hlptr2
                hmem4 (by c0_grind) (by c0_grind)
                fun lpq m6 hq0_lt hq_len hq_pres hq_sh hm6 =>
                  hJs_next hdr2 g2 aw2 ht2 _ m6
                    (udiv_step_next_inv (d_off := d_off) (q_off := q_off) hstep_lt
                      (by c0_grind) hr_eq hrp_eq hdiff_eq (by rw [hlen5_eq]; exact hlen5)
                      hq0_lt hframe hf1 hf2 hle hle1 hle2 hnodes hnodes1 hnodes2
                      hinvEq hinv hinv1 hinv2 hoom2 hlen_eq (hq_len.trans hlen4_init)
                      hwf_dEq hwfq hwf_rp2 hwf_r4 hb_lt1 hpres0 hpres_lt_rp hpres3 hpres4
                      (fun p hp => hq_pres p (by c0_grind)) hq_sh
                      hval_rp2 hb_val1 hr4_val hdiv_inv hm6)
          · ftactic =>
              have := step_mul_12_le hstep_lt
              exact udiv_ite_rel_oom hrel hQ (by simp [hc]) hoom2_iff
                (by rw [hf2.lits_len, hf1.lits_len, hlen_eq, hlen5_eq]; c0_grind)
                hframe01 hf2 hle01 hle2 (by c0_grind) hnodes2 hinv2
                (hlen4_init.trans hz_len)
                (fun p hp =>
                  (hpres4 p (Or.inl (by c0_grind))).trans (hpres_lt_q3 p (by c0_grind)))
                hbound2 hmem4 (fun _ h => h)

private theorem udiv_main_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hrel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (hnot : Γ.Has "bv_aig_not" bvAigNotSpec)
    (hsub : Γ.Has "bv_blast_sub_with_borrow" bvBlastSubWithBorrowSpec)
    (hite : Γ.Has "bv_blast_ite_into" bvBlastIteIntoSpec)
    {h : BitVec 64} {n_off d_off w want_rem q_off r_off rp_off diff_off d_is_zero : BitVec 32}
    {hdr0 hdr5 hdrEq : BVHdrState} {g0 gEq : Aig}
    {aw0 awEq : List (BitVec 64)} {ht0 htEq lp0 lpz : List (BitVec 32)}
    {R : Mem 64 → Prop} {mEq : Mem 64}
    (hQ : UdivPostFn h n_off d_off w want_rem hdr0 g0 lp0 R Q)
    (hoom0 : hdr0.oom = 0#32) (hw_pos : 0 < w.toNat) (hptr0 : hdr0.lits_ptr ≠ 0#64)
    (hcaplen5 : hdr5.lits_cap.toNat ≤ lp0.length)
    (hlencap5 : hdr5.lits_len.toNat ≤ hdr5.lits_cap.toNat)
    (hn : n_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hd : d_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (h1_nat : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat)
    (hq_eq : q_off.toNat = hdr0.lits_len.toNat + w.toNat)
    (hr_eq : r_off.toNat = q_off.toNat + w.toNat)
    (hrp_eq : rp_off.toNat = r_off.toNat + w.toNat)
    (hdiff_eq : diff_off.toNat = rp_off.toNat + w.toNat)
    (hlen5 : diff_off.toNat + w.toNat = hdr5.lits_len.toNat)
    (hf05 : hdr0.DcBlastFrame hdr5) (hfEq : hdr5.AigFrame hdrEq)
    (hleEq : g0 ≤ gEq) (hnodesEq : gEq.nodes.size ≤ g0.nodes.size + 4 * w.toNat)
    (hinv5 : AigInv hdr5 g0 aw0 ht0) (hinvEq : AigInv hdrEq gEq awEq htEq)
    (hoomEq : hdrEq.oom = 0#32) (hz_len : lpz.length = lp0.length)
    (hpresZ_0 : ∀ p, p < q_off.toNat → lpz.getD p 0#32 = lp0.getD p 0#32)
    (hwfn5 : SliceLitsWf hdr5 lp0 n_off.toNat w.toNat)
    (hwf_nZ : SliceLitsWf hdr5 lpz n_off.toNat w.toNat)
    (hwf_dZ : SliceLitsWf hdr5 lpz d_off.toNat w.toNat)
    (hwf_qZ : SliceLitsWf hdr5 lpz q_off.toNat w.toNat)
    (hwf_rZ : SliceLitsWf hdr5 lpz r_off.toNat w.toNat)
    (hqZ : ∀ ρ, sliceVal g0 ρ lpz q_off.toNat w.toNat = 0#w.toNat)
    (hrZ : ∀ ρ, sliceVal g0 ρ lpz r_off.toNat w.toNat = 0#w.toNat)
    (hd0_lt : (d_is_zero >>> 1).toNat < hdrEq.aig_len.toNat)
    (hd0_val : ∀ ρ, gEq.evalLit ρ (UInt32.ofBitVec d_is_zero) =
      decide (sliceVal g0 ρ lpz d_off.toNat w.toNat = sliceVal g0 ρ lpz q_off.toNat w.toNat))
    (hmemEq : (bvHdrMem h hdrEq ⋆ array64 hdrEq.aig_ptr awEq ⋆
      array (t := i32) hdrEq.ht_ptr htEq ⋆ array (t := i32) hdrEq.lits_ptr lpz ⋆ R) mEq) :
    wp Γ Q X (udivMainSub h n_off d_off w want_rem hdr0.lits_len hdr0.lits_len
      (hdr0.lits_len + w) q_off r_off rp_off diff_off hdr0.lits_ptr
      (BitVec.ofNat 32 w.toNat) d_is_zero) mEq := by
  have hw_lt32 : w.toNat < 2 ^ 32 := w.isLt
  have hcap5_32 : hdr5.lits_cap.toNat < 2 ^ 32 := hdr5.lits_cap.isLt
  have hframe0Eq : hdr0.DcBlastFrame hdrEq := hf05.trans hfEq.mono
  obtain ⟨hlencapEq, hcaplenEq, hwf_nEq, hwf_dEq, hstepInit⟩ :=
    udiv_after_eq_init hinv5 hinvEq hcaplen5 hfEq hleEq hoomEq hlencap5 hz_len
      hwf_nZ hwf_dZ hwf_qZ hwf_rZ hqZ hrZ hmemEq
  dsimp only [udivMainSub]
  refine wp_while_state
    (fun st : UdivStepState => (st.dum, BitVec.ofNat 32 st.step, ()))
    (fun st : UdivStepState => w.toNat - st.step)
    (udivStepInv h n_off d_off w q_off r_off hdrEq gEq lpz R) ?_ ?_
  · intro Js hJs
    exact hJs (UdivStepState.mk (BitVec.ofNat 32 w.toNat) 0 hdrEq gEq awEq htEq lpz) mEq hstepInit
  clear hstepInit hmemEq
  rintro Js ⟨dum, step, hdr, g, aw, ht, lp⟩ ms
    ⟨hs_le, hframe, hle, hnodes, hinv, hoom, hlen_eq, hlen_lp, hpres0, hwfq,
      hwfr, hdiv_inv, hms⟩ hIHs
  try dsimp only at hs_le hframe hle hnodes hinv hoom hlen_eq
  try dsimp only at hlen_lp hpres0 hwfq hwfr hdiv_inv hms
  have hstep32 := bv32_ofNat_toNat (j := step) (by c0_grind)
  have hlptr : hdr.lits_ptr = hdr0.lits_ptr := by
    rw [hframe.lits_ptr, hfEq.lits_ptr, hf05.lits_ptr]
  have hlen5_eq := congrArg BitVec.toNat hfEq.lits_len
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hstep_lt : step < w.toNat := by c0_grind
        have hwn_i := udiv_wn_idx_toNat n_off w hstep_lt (by c0_grind)
        have hlp_ge : hdr5.lits_len.toNat ≤ lp.length := by
          rw [hlen_lp, hz_len]; exact Nat.le_trans hlencap5 hcaplen5
        have hwn_lt : (n_off + (w - (1 : BitVec 32) - BitVec.ofNat 32 step)).toNat <
            lp.length := by c0_grind
        have _ : n_off.toNat + (w.toNat - 1 - step) < lp.length := hwn_i ▸ hwn_lt
        have hrp0_lt : rp_off.toNat < lp.length := by c0_grind
      fsteps_nogrp
      ftactic =>
        have hwn_g : lp[(n_off + (w - (1 : BitVec 32) - BitVec.ofNat 32 step)).toNat] =
            lp.getD (n_off.toNat + (w.toNat - 1 - step)) 0#32 := by
          rw [getElem_eq_getD lp 0#32 hwn_lt, hwn_i]
        let lp1 := lp.set rp_off.toNat (lp.getD (n_off.toNat + (w.toNat - 1 - step)) 0#32)
        refine wp_while_state1 (t := i32)
          (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1)
          (fun st => w.toNat - st.1) (udivShiftRpInv h w r_off rp_off hdr aw ht lp1 R) ?_ ?_
        · intro Jrp hJrp
          exact hJrp (1, lp1) _ ⟨Nat.le_refl _, hw_pos, rfl, fun _ _ => rfl,
            fun _ h1 h2 => by c0_grind, by dsimp [lp1]; rw [← hwn_g]; framecalc⟩
        · rintro Jrp ⟨k, lpr⟩ mr ⟨hk1, hk_le, hr_len, hr_pres, hr_sh, hr_m⟩ hIHrp
          clear hms
          try dsimp only at hk1 hk_le hr_len hr_pres hr_sh hr_m
          have hk32 := bv32_ofNat_toNat (j := k) (by c0_grind)
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hk_lt : k < w.toNat := by c0_grind
                obtain ⟨hrk1, hrpk, hrk1_lt, hrpk_lt, hrk_g⟩ :=
                  udiv_shift_rp_bounds (r_off := r_off) (rp_off := rp_off) (lpr := lpr)
                    hk1 hk_lt (by c0_grind) (by c0_grind)
                    (by simp [lp1] at hr_len; c0_grind) (by simp [lp1] at hr_len; c0_grind)
                have hrpk_c : rp_off.toNat + k < lpr.length := hrpk ▸ hrpk_lt
                have hrk1_c : r_off.toNat + k - 1 < lpr.length := by
                  simp [lp1] at hr_len; c0_grind
              fsteps_nogrp
              ftactic =>
                erw [bv32_ofNat_add1 (by c0_grind)]
                exact hIHrp (k + 1, _) _ (by c0_grind)
                  (udiv_shift_rp_step (r_off := r_off) hk1 hk_lt (by rw [← hrpk]; exact hrpk_lt)
                    (by unfold DisjointSlice; c0_grind) hr_len hr_pres hr_sh (by
                      rename_i pk pk_h _ hm_st
                      have hsubr : r_off.toNat + k - 1 = r_off.toNat + (k - 1) := by c0_grind
                      rw [getElem_eq_getD lpr 0#32, hsubr] at pk_h
                      rw [pk_h] at hm_st
                      exact sep_cast hm_st (by ac_rfl)))
            · ftactic =>
                have hkw : k = w.toNat := by c0_grind
                subst hkw
                have hlen2_init : lpr.length = lpz.length := by simpa [lp1, hlen_lp] using hr_len
                obtain ⟨hpres_lt_rp, hwf_d2, hwf_rp2, hval_rp2⟩ :=
                  udiv_rp_wf_and_val (n_off := n_off) (d_off := d_off) (q_off := q_off)
                    (r_off := r_off) (rp_off := rp_off) hstep_lt (by c0_grind) (by c0_grind) (by
                      c0_grind)
                    (by c0_grind) (by rw [hlen_eq, hlen5_eq]; c0_grind) hrp0_lt hle hinvEq hinv
                      hlen_eq
                    hwf_nEq hwf_dEq hwfr hpres0 hr_pres hr_sh
                exact udiv_sub_ite_wp hrel hnot hsub hite hQ hw_pos hstep_lt hptr0
                  hcaplen5 hlencap5 hlencapEq hcaplenEq hd hq_eq hr_eq hrp_eq hdiff_eq
                  hlen5 hlen5_eq hframe0Eq hframe hleEq hle hnodesEq hnodes hinvEq hinv
                  hoom hlptr hlen_eq hz_len hlen2_init hpresZ_0 hpres0 hpres_lt_rp
                  hwf_dEq hwfq hwf_d2 hwf_rp2 hval_rp2 hdiv_inv hr_m
                  fun hdr2 g2 aw2 ht2 lp6 m6 hnext =>
                    hIHs (UdivStepState.mk (BitVec.ofNat 32 w.toNat) (step + 1)
                      hdr2 g2 aw2 ht2 lp6) m6 (by dsimp only; c0_grind) hnext
    · ftactic =>
        have hstep_eq : step = w.toNat := by c0_grind
        subst hstep_eq
        exact udiv_tail_wp hrel hite hQ hoom0 hptr0 hcaplen5 hlencap5 hlencapEq hcaplenEq
          hn hd h1_nat hq_eq hr_eq hrp_eq hdiff_eq hlen5 hfEq hframe0Eq hframe hleEq hle
          hnodesEq hnodes hinv5 hinvEq hinv hoom hlptr hlen_eq hz_len hlen_lp hpresZ_0
          hpres0 hwfn5 hwf_nZ hwf_dZ hwf_nEq hwfq hwfr hqZ hd0_lt hd0_val hdiv_inv hms

private theorem udiv_loops_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hrel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (heq : Γ.Has "bv_blast_eq" bvBlastEqSpec)
    (hnot : Γ.Has "bv_aig_not" bvAigNotSpec)
    (hsub : Γ.Has "bv_blast_sub_with_borrow" bvBlastSubWithBorrowSpec)
    (hite : Γ.Has "bv_blast_ite_into" bvBlastIteIntoSpec)
    {h : BitVec 64} {n_off d_off w want_rem q_off r_off rp_off diff_off : BitVec 32}
    {hdr0 hdr5 : BVHdrState} {g0 : Aig} {aw0 : List (BitVec 64)} {ht0 lp0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m5 : Mem 64}
    (hQ : UdivPostFn h n_off d_off w want_rem hdr0 g0 lp0 R Q)
    (hoom0 : hdr0.oom = 0#32) (hoom5 : hdr5.oom = 0#32)
    (hw_pos : 0 < w.toNat) (hptr0 : hdr0.lits_ptr ≠ 0#64)
    (hcaplen5 : hdr5.lits_cap.toNat ≤ lp0.length)
    (hlencap5 : hdr5.lits_len.toNat ≤ hdr5.lits_cap.toNat)
    (hn : n_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hd : d_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (h1_nat : (hdr0.lits_len + w).toNat = hdr0.lits_len.toNat + w.toNat)
    (hq_eq : q_off.toNat = hdr0.lits_len.toNat + w.toNat)
    (hr_eq : r_off.toNat = q_off.toNat + w.toNat)
    (hrp_eq : rp_off.toNat = r_off.toNat + w.toNat)
    (hdiff_eq : diff_off.toNat = rp_off.toNat + w.toNat)
    (hlen5 : diff_off.toNat + w.toNat = hdr5.lits_len.toNat)
    (hf05 : hdr0.DcBlastFrame hdr5) (hinv5 : AigInv hdr5 g0 aw0 ht0)
    (hwfn5 : SliceLitsWf hdr5 lp0 n_off.toNat w.toNat)
    (hwfd5 : SliceLitsWf hdr5 lp0 d_off.toNat w.toNat)
    (hm5 : (bvHdrMem h hdr5 ⋆ array64 hdr5.aig_ptr aw0 ⋆
      array (t := i32) hdr5.ht_ptr ht0 ⋆ array (t := i32) hdr5.lits_ptr lp0 ⋆ R) m5) :
    wp Γ Q X (udivLoopsSub h n_off d_off w want_rem hdr0.lits_len hdr0.lits_len
      (hdr0.lits_len + w) q_off r_off rp_off diff_off hdr0.lits_ptr) m5 := by
  have hw_lt32 : w.toNat < 2 ^ 32 := w.isLt
  have hcap5_32 : hdr5.lits_cap.toNat < 2 ^ 32 := hdr5.lits_cap.isLt
  have hlptr5 : hdr5.lits_ptr = hdr0.lits_ptr := hf05.lits_ptr
  dsimp only [udivLoopsSub]
  refine wp_while_state1 (t := i32)
    (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1)
    (fun st => w.toNat - st.1) (udivZeroQrInv h w q_off r_off hdr5 aw0 ht0 lp0 R) ?_ ?_
  · intro Jz hJz
    exact hJz (0, lp0) m5 ⟨Nat.zero_le _, rfl, fun _ _ _ => rfl,
      fun _ hj => by c0_grind, fun _ hj => by c0_grind, hm5⟩
  rintro Jz ⟨idx, lpz⟩ mz ⟨hz_le, hz_len, hz_pres, hqz, hrz, hz_m⟩ hIHz
  clear hm5
  try dsimp only at hz_le hz_len hz_pres hqz hrz hz_m
  have hidx32 := bv32_ofNat_toNat (j := idx) (by c0_grind)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hz_lt : idx < w.toNat := by c0_grind
        have hqi_i := bv32_add_ofNat_toNat q_off (j := idx) (by c0_grind)
        have hri_i := bv32_add_ofNat_toNat r_off (j := idx) (by c0_grind)
        have hqi_lt : (q_off + BitVec.ofNat 32 idx).toNat < lpz.length := by rw [hz_len]; c0_grind
        have hri_lt : (r_off + BitVec.ofNat 32 idx).toNat < lpz.length := by rw [hz_len]; c0_grind
        have hqi_c : q_off.toNat + idx < lpz.length := hqi_i ▸ hqi_lt
        have hri_c : r_off.toNat + idx < lpz.length := hri_i ▸ hri_lt
      fsteps_nogrp
      ftactic =>
        erw [bv32_ofNat_add1 (by c0_grind)]
        exact hIHz (idx + 1, _) _ (by c0_grind)
          (udiv_zero_qr_step hz_lt (by rw [← hqi_i]; exact hqi_lt)
            (by rw [← hri_i]; exact hri_lt) (by unfold DisjointSlice; c0_grind)
            hz_len hz_pres hqz hrz (by
              rename_i pk1 pk1_h _ _ _ pk2 pk2_h _ hm_st
              rw [pk2_h, pk1_h] at hm_st
              exact sep_cast hm_st (by ac_rfl)))
    · ftactic =>
        have hz_eq : idx = w.toNat := by c0_grind
        subst hz_eq
        obtain ⟨hpresZ_0, hwf_nZ, hwf_dZ, hwf_qZ, hwf_rZ, hqZ, hrZ⟩ :=
          udiv_zero_qr_done (n_off := n_off) (d_off := d_off) (w := w) (q_off := q_off)
            (r_off := r_off) hinv5 (by c0_grind) (by c0_grind) (by c0_grind) (by c0_grind)
            hwfn5 hwfd5 hz_pres hqz hrz
        apply call_spec heq; dsimp only [vals, Arg.val]
        refine ⟨hdr5, g0, aw0, ht0, lpz, R, hinv5,
          by rw [hz_len]; exact hcaplen5, hlencap5,
          fun _ _ _ _ _ => ⟨hwf_dZ, hwf_qZ⟩, hz_m, ?_⟩
        intro d_is_zero hdrEq gEq awEq htEq mEq hfEq hleEq hnodesEq hinvEq _ hboundEq _
          hokEq hmemEq
        clear hz_m
        have hframe0Eq : hdr0.DcBlastFrame hdrEq := hf05.trans hfEq.mono
      fsteps_nogrp
      · ftactic =>
          have hoomEq : hdrEq.oom ≠ 0#32 := by c0_grind
          exact lits_release_step hrel (mark := hdr0.lits_len)
            (by rw [hfEq.lits_len]; c0_grind) hmemEq fun mR hmR =>
            udiv_op_oom_post (kGates := 4 * w.toNat) hQ hf05 hframe0Eq (Aig.extends_rfl g0) hleEq
              (by c0_grind) (by c0_grind) hinvEq hz_len (fun p hp => hpresZ_0 p (by c0_grind))
              hoomEq (hboundEq hoom5 hlencap5 (fun _ => hf05.lits_ptr ▸ hptr0)
                (by c0_grind) (by c0_grind)) hmR
      · ftactic =>
          have hoomEq : hdrEq.oom = 0#32 := by c0_grind
          obtain ⟨_, _, _, _, _, hd0_lt, hd0_val⟩ := hokEq hoomEq
          exact udiv_main_wp hrel hnot hsub hite hQ hoom0 hw_pos hptr0 hcaplen5 hlencap5
            hn hd h1_nat hq_eq hr_eq hrp_eq hdiff_eq hlen5 hf05 hfEq hleEq (by c0_grind)
            hinv5 hinvEq hoomEq hz_len hpresZ_0 hwfn5 hwf_nZ hwf_dZ hwf_qZ hwf_rZ hqZ hrZ
            hd0_lt hd0_val hmemEq

/-- WP soundness proof for `bv_blast_udiv_umod` against `bvBlastUdivUmodSpec`. -/
public theorem bv_blast_udiv_umod_wp (Γ : Env)
    (hsok : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hmark : Γ.Has "bv_lits_mark" bvLitsMarkSpec)
    (halloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hrel : Γ.Has "bv_lits_release" bvLitsReleaseSpec)
    (heq : Γ.Has "bv_blast_eq" bvBlastEqSpec)
    (hnot : Γ.Has "bv_aig_not" bvAigNotSpec)
    (hsub : Γ.Has "bv_blast_sub_with_borrow" bvBlastSubWithBorrowSpec)
    (hite : Γ.Has "bv_blast_ite_into" bvBlastIteIntoSpec) :
    bvBlastUdivUmodSpec.Le (Func.wp Γ bv_blast_udiv_umod_body) := by
  intro ⟨h, n_off, d_off, w, want_rem, ⟨⟩⟩ m Q X
  rintro ⟨hdr0, g0, aw0, ht0, lp0, R, hinv0, hcaplen0, hpre_ok, hmem0, hQ⟩
  have hw_lt32 : w.toNat < 2 ^ 32 := w.isLt
  have hcap32 : hdr0.lits_cap.toNat < 2 ^ 32 := hdr0.lits_cap.isLt
  unfold Func.wp bv_blast_udiv_umod_body
  refine wp_join0 (fun ml => ml = m ∧ (hdr0.oom ≠ 0#32 ∨
    ¬(hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat ∧ (0 < w.toNat → hdr0.lits_ptr ≠ 0#64) ∧
      n_off.toNat + w.toNat ≤ hdr0.lits_len.toNat ∧ d_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)))
    (fun _ ml ⟨hml, hbad⟩ => by
      subst hml; sym => fsteps_nogrp; ftactic =>
        exact udiv_oom_ret_q hQ (Modifies.set_oom _ hdr0 1#32) (Aig.extends_rfl g0) (by simp)
          { hinv0 with } rfl (fun _ _ => rfl) (by simp) rfl
          (fun h0 h1 h2 h3 h4 _ _ _ => hbad.elim (fun hne => hne h0)
            (fun hnot => hnot ⟨h1, h2, h3, h4⟩)) (sep_cast ‹_› (by ac_rfl))) ?_
  intro J hJ
  sym =>
    fsteps_nogrp
    · ftactic => exact ⟨rfl, Or.inl (by c0_grind)⟩
    · ftactic => have hoom0 : hdr0.oom = 0#32 := by c0_grind
      fcall! hsok
      fsteps_nogrp
      · fcall! hsok
        fsteps_nogrp
        · fcall! hmark
          ftactic =>
            have hlencap0 : hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat := by assumption
            have hptr0_fn : 0 < w.toNat → hdr0.lits_ptr ≠ 0#64 := by assumption
            have hn : n_off.toNat + w.toNat ≤ hdr0.lits_len.toNat := by c0_grind
            have hd : d_off.toNat + w.toNat ≤ hdr0.lits_len.toNat := by c0_grind
            obtain ⟨hwfn0, hwfd0⟩ := hpre_ok hoom0 hlencap0 hptr0_fn hn hd
            refine lits_alloc_step halloc hoom0 hlencap0 hmem0 ?_ fun hnofit1 m1 hm1 => by
              sym => fsteps_nogrp; ftactic =>
                exact udiv_oom_ret_q hQ (Modifies.set_oom _ hdr0 1#32) (Aig.extends_rfl g0)
                  (by simp) { hinv0 with } rfl (fun _ _ => rfl) (by simp) rfl
                  (fun _ _ _ _ _ h5 _ _ => hnofit1 (by c0_grind)) hm1
            intro hfit1 m1 hm1
            clear hmem0
            let q_off := hdr0.lits_len + w
            let r_off := q_off + w; let rp_off := r_off + w; let diff_off := rp_off + w
            let hdr1 : BVHdrState := { hdr0 with lits_len := q_off }
            obtain ⟨h1_len, hl1_cap, hf01⟩ :=
              udiv_alloc_next hcap32 (Modifies.refl _ hdr0) hlencap0 (c := 0) (by simp) hfit1
            have h1_q : q_off.toNat = hdr0.lits_len.toNat + 1 * w.toNat := h1_len
            have hl1_q : q_off.toNat ≤ hdr0.lits_cap.toNat := hl1_cap
          fsteps_nogrp
          · ftactic =>
              subst hc
              exact hQ hdr0.lits_len hdr1 g0 aw0 ht0 lp0 m1 hf01 (Aig.extends_rfl g0)
                (by simp) { hinv0 with } rfl (fun _ _ => rfl)
                (fun hne => False.elim (hne hoom0)) (fun _ _ _ _ _ _ _ _ => hoom0)
                (fun hne => False.elim (hne hoom0))
                (fun _ => ⟨rfl, rfl, hl1_cap, sliceLitsWf_zero _
                  (by dsimp only [hdr1, q_off]; erw [BitVec.add_zero]; exact Nat.le_refl _),
                  fun _ => by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp at hi⟩) hm1
          · fcall! hmark
            ftactic =>
              have hw_pos : 0 < w.toNat := by c0_grind
              have hptr0 : hdr0.lits_ptr ≠ 0#64 := hptr0_fn hw_pos
              refine udiv_lits_alloc_flat halloc (lenK := q_off) hoom0 h1_q hl1_q hm1 ?_
                fun hnofit2 m2 hm2 => by sym => fsteps_nogrp; ftactic =>
                  exact udiv_alloc_rel_oom hrel (lenK := q_off) hQ (by decide) h1_q hinv0
                    hnofit2 hm2 (fun _ h => h)
              intro hfit2 h2_r hl2_r m2 hm2
              clear hm1
            fsteps_nogrp
            ftactic =>
              refine udiv_lits_alloc_flat halloc (lenK := r_off) hoom0 h2_r hl2_r hm2 ?_
                fun hnofit3 m3 hm3 => by sym => fsteps_nogrp; ftactic =>
                  exact udiv_alloc_rel_oom hrel (lenK := r_off) hQ (by decide) h2_r hinv0
                    hnofit3 hm3 (fun _ h => h)
              intro hfit3 h3_rp hl3_rp m3 hm3
              clear hm2
            fsteps_nogrp
            ftactic =>
              refine udiv_lits_alloc_flat halloc (lenK := rp_off) hoom0 h3_rp hl3_rp hm3 ?_
                fun hnofit4 m4 hm4 => by sym => fsteps_nogrp; ftactic =>
                  exact udiv_alloc_rel_oom hrel (lenK := rp_off) hQ (by decide) h3_rp hinv0
                    hnofit4 hm4 (fun _ h => h)
              intro hfit4 h4_d hl4_d m4 hm4
              clear hm3
            fsteps_nogrp
            ftactic =>
              refine udiv_lits_alloc_flat halloc (lenK := diff_off) hoom0 h4_d hl4_d hm4 ?_
                fun hnofit5 m5 hm5 => by sym => fsteps_nogrp; ftactic =>
                  exact udiv_alloc_rel_oom hrel (lenK := diff_off) hQ (by decide) h4_d hinv0
                    hnofit5 hm5 (fun _ h => h)
              intro hfit5 _ _ m5 hm5_raw
              clear hm4
            fsteps_nogrp
            ftactic =>
              rcases udiv_alloc5_facts hinv0 hlencap0 hwfn0 hwfd0 hfit1 hfit2 hfit3 hfit4 hfit5
                with ⟨hlencap5, hf05, hinv5, hwfn5, hwfd5, hq_eq, hr_eq, hrp_eq, hdiff_eq, hlen5⟩
              exact udiv_loops_wp hrel heq hnot hsub hite
                (hdr5 := { hdr0 with lits_len := diff_off + w })
                hQ hoom0 hoom0 hw_pos hptr0 hcaplen0 hlencap5 hn hd hq_eq hq_eq hr_eq hrp_eq
                hdiff_eq hlen5 hf05 hinv5 hwfn5 hwfd5 hm5_raw
        · ftactic => exact ⟨rfl, Or.inr fun ⟨h1, h2, _, _⟩ => hc ⟨h1, h2, by c0_grind, by c0_grind⟩⟩
      · ftactic => exact ⟨rfl, Or.inr fun ⟨h1, h2, _, _⟩ => hc ⟨h1, h2, by c0_grind, by c0_grind⟩⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
