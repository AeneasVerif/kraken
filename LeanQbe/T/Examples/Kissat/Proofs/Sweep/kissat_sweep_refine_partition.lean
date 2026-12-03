/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_partition
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array

/-!
# Soundness of `kissat_sweep_refine_partition` (`Proofs.Sweep`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Proofs.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep

private abbrev refineArrHeap (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (sstk wsort scr : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.min_clr vs.min_clr ⋆
    (array (t := i32) h.shrink_stk sstk ⋆ (array (t := i32) h.wsort wsort ⋆
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ (array (t := i32) h.scratch_buf scr ⋆ R))))))

private theorem refineArrHeap_eq (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (sstk wsort scr : List (BitVec 32)) (R : Mem 64 → Prop) :
    refineArrHeap h hp vs sstk wsort scr R =
      (Eq (h.At hp) ⋆ ArrSet h sweepRefinePartArrs
        { vs with shrink_stk := sstk, wsort := wsort, scratch_buf := scr } ⋆ R) := by
  simp only [refineArrHeap, sweepRefinePartArrs, ArrSet, ArrSet.sepL, arrAtom,
    sep_assoc, sep_emp, List.map]

private abbrev kittenMemRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
    (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena

private theorem kittenMem_eq_hdr_vals (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    kittenMem E kPtr ks =
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
        (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
          kittenMemRest E kPtr ks)) := by
  unfold kittenMem kittenMemRest
  ac_rfl

private abbrev refineLoopHeap (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (sstk wsort scrHead : List (BitVec 32)) (kPtr : BitVec 64) (oVals : Nat)
    (kvals : List (BitVec 8)) (Rk : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.min_clr vs.min_clr ⋆
    (array (t := i32) h.shrink_stk sstk ⋆ (array (t := i32) h.wsort wsort ⋆
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ (array (t := i32) h.scratch_buf scrHead ⋆
        (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * oVals)) kvals ⋆ Rk)))))))

private theorem refineSetupHeap_of_arr {L : KittenLayout} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} (hL : L.Valid) (hlen : vs.scratch_buf.length = L.scrLen) :
    let E := kittenSubOfSlab L (vs.scratch_buf.drop L.k6Base)
    let ks := kittenStateOfScratch L vs.scratch_buf
    refineArrHeap h hp vs vs.shrink_stk vs.wsort vs.scratch_buf R =
      refineLoopHeap h hp vs vs.shrink_stk vs.wsort (vs.scratch_buf.take L.k6Base)
        (L.kPtr h.scratch_buf) E.oVals ks.vals
        (array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
          (kittenMemRest E (L.kPtr h.scratch_buf) ks ⋆ R)) := by
  intro E ks
  have hsp := array_scratch_eq_kitten (L := L) (p := h.scratch_buf) hL hlen
  change array (t := i32) h.scratch_buf vs.scratch_buf =
    (array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) ⋆
      kittenMem E (L.kPtr h.scratch_buf) ks) at hsp
  unfold refineArrHeap refineLoopHeap
  rw [hsp, kittenMem_eq_hdr_vals]
  ac_rfl

private theorem refineLoopHeap_rejoin {L : KittenLayout} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {sstk wsort scrHead' : List (BitVec 32)} {R : Mem 64 → Prop}
    (hL : L.Valid) (hlen : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr : L.scrLen = h.scratch_cap.toNat) (htk : scrHead'.length = L.k6Base) :
    let E := kittenSubOfSlab L (vs.scratch_buf.drop L.k6Base)
    let ks := kittenStateOfScratch L vs.scratch_buf
    refineLoopHeap h hp vs sstk wsort scrHead' (L.kPtr h.scratch_buf) E.oVals ks.vals
        (array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
          (kittenMemRest E (L.kPtr h.scratch_buf) ks ⋆ R)) =
      refineArrHeap h hp vs sstk wsort (scrHead' ++ kittenToSlab ks) R := by
  intro E ks
  have hE : E.Valid := kittenSubOf_valid hL _
  have hcap : E.cap = L := kittenSubOf_cap L _
  have hdrop : (vs.scratch_buf.drop L.k6Base).length = E.cap.slabLen := by
    rw [List.length_drop, hlen, hcap, ← hscr]
    unfold KittenLayout.scrLen KittenLayout.slabLen; omega
  have hsh : ks.ShapesOk E := kittenShapesOk_ofSlabAt_eq hE hdrop
  have hjn := kitten_append_eq_array_scratch (E := E) (p := h.scratch_buf) (scrHead := scrHead')
    (ks := ks) hE (by rw [hcap]; exact htk) hsh
  rw [hcap] at hjn
  unfold refineLoopHeap refineArrHeap
  have hkmem : (array (t := i8) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
      (array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
        (kittenMemRest E (L.kPtr h.scratch_buf) ks ⋆ R))) =
      (kittenMem E (L.kPtr h.scratch_buf) ks ⋆ R) := by
    rw [kittenMem_eq_hdr_vals]; ac_rfl
  rw [hkmem]
  have hcomb : (array (t := i32) h.scratch_buf scrHead' ⋆
      (kittenMem E (L.kPtr h.scratch_buf) ks ⋆ R)) =
      (array (t := i32) h.scratch_buf (scrHead' ++ kittenToSlab ks) ⋆ R) := by
    rw [← sep_assoc, hjn]
  rw [hcomb]

private def RefOuterInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (nv ncls : BitVec 32) (L : KittenLayout) (E : KittenSub) (ks : KittenState)
    (Rk : Mem 64 → Prop) (new_n ci : BitVec 32) (wsort scrHead : List (BitVec 32))
    (ml : Mem 64) : Prop :=
  ci.toNat ≤ ncls.toNat ∧ new_n.toNat ≤ h.max_vars.toNat ∧
  wsort.length = 2 * h.max_vars.toNat ∧ scrHead.length = L.k6Base ∧
  (∀ i < L.k6Base, i < swpPhtNext ∨ L.phtMerged ≤ i →
    scrHead[i]? = vs.scratch_buf[i]?) ∧
  (∀ i < nv.toNat,
    let nx := scrHead[swpPhtNext + i]?.getD 0xFFFFFFFF#32
    nx = 0xFFFFFFFF#32 ∨ nx.toNat < i) ∧
  (∀ j < new_n.toNat, (wsort[j]?.getD 0xFFFFFFFF#32).toNat < nv.toNat) ∧
  refineLoopHeap h hp vs vs.shrink_stk wsort scrHead (L.kPtr h.scratch_buf) E.oVals ks.vals Rk ml

private def RefInnerInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (nv : BitVec 32) (L : KittenLayout) (E : KittenSub) (ks : KittenState)
    (Rk : Mem 64 → Prop) (wsort : List (BitVec 32))
    (ph pt pc nh nt nc x g : BitVec 32) (scrHead : List (BitVec 32)) (ml : Mem 64) : Prop :=
  (x = 0xFFFFFFFF#32 ∨ x.toNat < nv.toNat) ∧
  (pt = 0xFFFFFFFF#32 ∨
    (pt.toNat < nv.toNat ∧ ph.toNat < nv.toNat ∧ (x = 0xFFFFFFFF#32 ∨ x.toNat < pt.toNat))) ∧
  (pc = 0#32 ∨ ph.toNat < nv.toNat) ∧ pc.toNat + g.toNat ≤ nv.toNat ∧
  (nt = 0xFFFFFFFF#32 ∨
    (nt.toNat < nv.toNat ∧ nh.toNat < nv.toNat ∧ (x = 0xFFFFFFFF#32 ∨ x.toNat < nt.toNat))) ∧
  (nc = 0#32 ∨ nh.toNat < nv.toNat) ∧ nc.toNat + g.toNat ≤ nv.toNat ∧
  scrHead.length = L.k6Base ∧
  (∀ i < L.k6Base, i < swpPhtNext ∨ L.phtMerged ≤ i → scrHead[i]? = vs.scratch_buf[i]?) ∧
  (∀ i < nv.toNat,
    let nx := scrHead[swpPhtNext + i]?.getD 0xFFFFFFFF#32
    nx = 0xFFFFFFFF#32 ∨ nx.toNat < i) ∧
  refineLoopHeap h hp vs vs.shrink_stk wsort scrHead (L.kPtr h.scratch_buf) E.oVals ks.vals Rk ml

private def RefBranchStateInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (nv : BitVec 32) (L : KittenLayout) (E : KittenSub) (ks : KittenState)
    (Rk : Mem 64 → Prop) (wsort : List (BitVec 32)) (nx : BitVec 32) (g' : Nat)
    (ph pt pc nh nt nc : BitVec 32) (scrHead : List (BitVec 32)) (ml : Mem 64) : Prop :=
  (pt = 0xFFFFFFFF#32 ∨
    (pt.toNat < nv.toNat ∧ ph.toNat < nv.toNat ∧ (nx = 0xFFFFFFFF#32 ∨ nx.toNat < pt.toNat))) ∧
  (pc = 0#32 ∨ ph.toNat < nv.toNat) ∧ pc.toNat + g' ≤ nv.toNat ∧
  (nt = 0xFFFFFFFF#32 ∨
    (nt.toNat < nv.toNat ∧ nh.toNat < nv.toNat ∧ (nx = 0xFFFFFFFF#32 ∨ nx.toNat < nt.toNat))) ∧
  (nc = 0#32 ∨ nh.toNat < nv.toNat) ∧ nc.toNat + g' ≤ nv.toNat ∧
  scrHead.length = L.k6Base ∧
  (∀ i < L.k6Base, i < swpPhtNext ∨ L.phtMerged ≤ i → scrHead[i]? = vs.scratch_buf[i]?) ∧
  (∀ i < nv.toNat,
    let nx0 := scrHead[swpPhtNext + i]?.getD 0xFFFFFFFF#32
    nx0 = 0xFFFFFFFF#32 ∨ nx0.toNat < i) ∧
  refineLoopHeap h hp vs vs.shrink_stk wsort scrHead (L.kPtr h.scratch_buf) E.oVals ks.vals Rk ml

private def RefScrInv (L : KittenLayout) (nv : Nat) (scr0 scrHead : List (BitVec 32)) : Prop :=
  scrHead.length = L.k6Base ∧
  (∀ i < L.k6Base, i < swpPhtNext ∨ L.phtMerged ≤ i → scrHead[i]? = scr0[i]?) ∧
  (∀ i < nv,
    let nx := scrHead[swpPhtNext + i]?.getD 0xFFFFFFFF#32
    nx = 0xFFFFFFFF#32 ∨ nx.toNat < i)

private def RefCopyInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (nv : BitVec 32) (L : KittenLayout) (E : KittenSub) (ks : KittenState)
    (Rk : Mem 64 → Prop) (new_n : BitVec 32) (wsort scrHead : List (BitVec 32))
    (ci : BitVec 32) (sstk : List (BitVec 32)) (ml : Mem 64) : Prop :=
  ci.toNat ≤ new_n.toNat ∧ sstk.length = h.max_vars.toNat ∧
  (∀ j < ci.toNat, (sstk[j]?.getD 0xFFFFFFFF#32).toNat < nv.toNat) ∧
  refineLoopHeap h hp vs sstk wsort scrHead (L.kPtr h.scratch_buf) E.oVals ks.vals Rk ml

private theorem ref_bv32_sub1_toNat {x : BitVec 32} (hx : 0 < x.toNat) :
    (x - 1#32).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub, show (1#32).toNat = 1 by decide]
  have hlt := x.isLt; omega

private theorem ref_frame_next {L : KittenLayout} {nv i : Nat} {v : BitVec 32}
    {scr0 scrHead : List (BitVec 32)} (hi : i < nv) (hnv : nv ≤ L.maxV)
    (hfr : ∀ j < L.k6Base, j < swpPhtNext ∨ L.phtMerged ≤ j → scrHead[j]? = scr0[j]?) :
    ∀ j < L.k6Base, j < swpPhtNext ∨ L.phtMerged ≤ j →
      (scrHead.set (swpPhtNext + i) v)[j]? = scr0[j]? := by
  intro j hj hcond
  rw [List.getElem?_set_ne]
  · exact hfr j hj hcond
  · unfold swpPhtNext at hcond ⊢; unfold KittenLayout.phtMerged at hcond; omega

private theorem ref_set_next_ok {L : KittenLayout} {nv : Nat} {idx v : BitVec 32}
    {scr0 scrHead scrHead' : List (BitVec 32)} (hi : idx.toNat < nv)
    (hv : v = 0xFFFFFFFF#32 ∨ v.toNat < idx.toNat) (hnv : nv ≤ L.maxV)
    (hscr : RefScrInv L nv scr0 scrHead)
    (hset : scrHead' = scrHead.set (idx.toNat + 1280) v) :
    RefScrInv L nv scr0 scrHead' := by
  have heq : scrHead' = scrHead.set (swpPhtNext + idx.toNat) v := by
    rw [hset]; congr 1; unfold swpPhtNext; omega
  rw [heq]
  have hbd : swpPhtNext + nv ≤ scrHead.length := by
    rw [hscr.1]; unfold swpPhtNext KittenLayout.k6Base; omega
  exact ⟨by simp [hscr.1], ref_frame_next hi hnv hscr.2.1,
    swp_ref_set_next hi hv hbd hscr.2.2⟩

private theorem ref_inner_prep {nv : BitVec 32} {x g : BitVec 32} {scrHead : List (BitVec 32)}
    (hx : x.toNat < nv.toNat) (hg : 0 < g.toNat) (hnv : nv.toNat ≤ 8192)
    (hbd : x.toNat + 1280 < scrHead.length)
    (hnext : ∀ i < nv.toNat,
      let nx := scrHead[swpPhtNext + i]?.getD 0xFFFFFFFF#32
      nx = 0xFFFFFFFF#32 ∨ nx.toNat < i) :
    let nx := scrHead[x.toNat + 1280]'hbd
    (nx = 0xFFFFFFFF#32 ∨ nx.toNat < x.toNat) ∧ (g - 1#32).toNat = g.toNat - 1 := by
  refine ⟨?_, ref_bv32_sub1_toNat hg⟩
  have hadd : x.toNat + 1280 = swpPhtNext + x.toNat := by unfold swpPhtNext; omega
  have hget : scrHead[x.toNat + 1280]'hbd =
      scrHead[swpPhtNext + x.toNat]?.getD 0xFFFFFFFF#32 := by
    simp only [hadd]
    rw [List.getElem?_eq_getElem (by rw [← hadd]; exact hbd), Option.getD_some]
  rw [hget]
  have _hne := swp_ne_ff_of_lt hnv hx
  exact hnext x.toNat hx

private theorem ref_tail_relax {nv : BitVec 32} {x nx hd tl c : BitVec 32} {g' : Nat}
    (hx : x.toNat < nv.toNat) (hnx : nx = 0xFFFFFFFF#32 ∨ nx.toNat < x.toNat)
    (htl : tl = 0xFFFFFFFF#32 ∨
      (tl.toNat < nv.toNat ∧ hd.toNat < nv.toNat ∧ (x = 0xFFFFFFFF#32 ∨ x.toNat < tl.toNat)))
    (hc : c = 0#32 ∨ hd.toNat < nv.toNat) (hcg : c.toNat + (g' + 1) ≤ nv.toNat) :
    (tl = 0xFFFFFFFF#32 ∨
      (tl.toNat < nv.toNat ∧ hd.toNat < nv.toNat ∧ (nx = 0xFFFFFFFF#32 ∨ nx.toNat < tl.toNat))) ∧
    (c = 0#32 ∨ hd.toNat < nv.toNat) ∧ c.toNat + g' ≤ nv.toNat := by
  refine ⟨?_, hc, by omega⟩
  rcases htl with rfl | ⟨ht1, ht2, hx_tl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨ht1, ht2, ?_⟩
    rcases hx_tl with hff | hlt
    · exfalso; subst hff; simp at hx; omega
    · rcases hnx with rfl | hnx_x
      · exact Or.inl rfl
      · exact Or.inr (by omega)

private theorem ref_tail_append_ok {nv : BitVec 32} {x nx c hd' : BitVec 32} {g' : Nat}
    (hx : x.toNat < nv.toNat) (hnx : nx = 0xFFFFFFFF#32 ∨ nx.toNat < x.toNat)
    (hhd' : hd'.toNat < nv.toNat) (hnv : nv.toNat ≤ 8192)
    (hcg : c.toNat + (g' + 1) ≤ nv.toNat) :
    (x = 0xFFFFFFFF#32 ∨
      (x.toNat < nv.toNat ∧ hd'.toNat < nv.toNat ∧ (nx = 0xFFFFFFFF#32 ∨ nx.toNat < x.toNat))) ∧
    (c + 1#32 = 0#32 ∨ hd'.toNat < nv.toNat) ∧ (c + 1#32).toNat + g' ≤ nv.toNat := by
  have hc1 : (c + 1#32).toNat = c.toNat + 1 := swp_bv32_add1_toNat (by omega)
  exact ⟨Or.inr ⟨hx, hhd', hnx⟩, Or.inr hhd', by rw [hc1]; omega⟩

private theorem ref_push_nhead_ok {nv maxV : Nat} {new_n hd : BitVec 32}
    {wsort wsort' : List (BitVec 32)}
    (hhd : hd.toNat < nv) (hnn_lt_mod : new_n.toNat % 2 ^ 64 < maxV)
    (hmv : maxV < 2 * dimacsBound) (hwL : wsort.length = 2 * maxV)
    (hbd : ∀ j < new_n.toNat, (wsort[j]?.getD 0xFFFFFFFF#32).toNat < nv)
    (hw' : wsort' = wsort.set new_n.toNat hd) :
    (new_n + 1#32).toNat ≤ maxV ∧ wsort'.length = 2 * maxV ∧
    ∀ j < (new_n + 1#32).toNat, (wsort'[j]?.getD 0xFFFFFFFF#32).toNat < nv := by
  have hlt : new_n.toNat < maxV := by
    rwa [Nat.mod_eq_of_lt (Nat.lt_trans new_n.isLt (by decide))] at hnn_lt_mod
  have hn1 : (new_n + 1#32).toNat = new_n.toNat + 1 :=
    swp_bv32_add1_toNat (by unfold dimacsBound at hmv; omega)
  refine ⟨by rw [hn1]; omega, by rw [hw', List.length_set, hwL], ?_⟩
  intro j hj
  rw [hn1] at hj; rw [hw']
  by_cases hj_eq : j = new_n.toNat
  · subst hj_eq; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hhd
  · rw [List.getElem?_set_ne (Ne.symm hj_eq)]; exact hbd j (by omega)

private theorem ref_bv32_shl1_nat_lt {x : BitVec 32} {nv : Nat}
    (hx : x.toNat < nv) (hnv : nv < 2 ^ 30) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat ∧ (x <<< (1 : Nat)).toNat < 2 * nv := by
  have hshl : (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
    apply Nat.eq_of_testBit_eq; intro k; cases k <;> grind
  exact ⟨hshl, by omega⟩

private theorem ref_bv32_shl1_nat_or1_lt {x b : BitVec 32} {nv : Nat}
    (hx : x.toNat < nv) (hnv : nv < 2 ^ 30) :
    ((x <<< (1 : Nat)) ||| (b &&& 1#32)).toNat < 2 * nv := by
  have hb : (b &&& 1#32) = 0#32 ∨ (b &&& 1#32) = 1#32 := by
    have hlt : (b &&& 1#32).toNat ≤ 1 := by
      rw [BitVec.toNat_and, show (1#32).toNat = 1 by decide]
      exact Nat.le_trans Nat.and_le_right (Nat.le_refl 1)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlt with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq (by simp [h0])
    · right; exact BitVec.eq_of_toNat_eq (by simp [h1])
  have hshl : (x <<< (1 : Nat)).toNat = 2 * x.toNat := (ref_bv32_shl1_nat_lt hx hnv).1
  have heq : ((x <<< (1 : Nat)) ||| (b &&& 1#32)).toNat = 2 * x.toNat + (b &&& 1#32).toNat := by
    rcases hb with h0 | h1
    · simp only [h0, BitVec.or_zero, BitVec.toNat_zero, Nat.add_zero]; exact hshl
    · simp only [h1, show (1#32).toNat = 1 by decide]
      apply Nat.eq_of_testBit_eq; intro k; cases k <;> grind
  have hble : (b &&& 1#32).toNat ≤ 1 := by
    rcases hb with h0 | h1
    · simp [h0]
    · simp [h1]
  omega

private theorem ref_kPtr_eq {p : BitVec 64} {cap : Nat} {L : KittenLayout}
    (hL_maxV : L.maxV = kittenMaxVars cap) (hle : L.maxV ≤ 8192)
    (hmv_eq : (BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32 = BitVec.ofNat 32 L.maxV) :
    p + BitVec.setWidth 64 ((1280 : BitVec 32) +
      (BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32 <<< (1 : Nat)) * (4 : BitVec 64) =
    L.kPtr p := by
  rw [hmv_eq]; unfold KittenLayout.kPtr KittenLayout.k6Base
  refine congrArg (p + ·) (BitVec.eq_of_toNat_eq ?_)
  have hshl : (BitVec.ofNat 32 L.maxV <<< (1 : Nat)).toNat = 2 * L.maxV := by
    have h1 := (ref_bv32_shl1_nat_lt (x := BitVec.ofNat 32 L.maxV) (nv := 8193)
      (by simp [BitVec.toNat_ofNat]; omega) (by decide)).1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_add,
    show ((1280 : BitVec 32)).toNat = 1280 by decide, hshl,
    show ((4 : BitVec 64)).toNat = 4 by decide]
  simp only [BitVec.toNat_ofNat]
  have h2 : 1280 + 2 * L.maxV < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem ref_pht_merged_eq {p : BitVec 64} {cap : Nat} {L : KittenLayout}
    (hle : L.maxV ≤ 8192)
    (hmv_eq : (BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32 = BitVec.ofNat 32 L.maxV) :
    p + BitVec.setWidth 64 ((1280 : BitVec 32) +
      (BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32) * (4 : BitVec 64) =
    p + BitVec.ofNat 64 (4 * L.phtMerged) := by
  rw [hmv_eq]; refine congrArg (p + ·) (BitVec.eq_of_toNat_eq ?_)
  unfold KittenLayout.phtMerged
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_add,
    show ((1280 : BitVec 32)).toNat = 1280 by decide,
    show ((4 : BitVec 64)).toNat = 4 by decide]
  simp only [BitVec.toNat_ofNat]; omega

private theorem ref_kvals_eq {p : BitVec 64} {E : KittenSub} {mv : BitVec 32}
    (heff : E.effV = mv.toNat) (hle : mv.toNat ≤ 8192) :
    p + BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * mv) * (4 : BitVec 64) =
    p + BitVec.ofNat 64 (4 * E.oVals) := by
  refine congrArg (p + ·) (BitVec.eq_of_toNat_eq ?_)
  unfold KittenSub.oVals; rw [heff]
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul,
    show ((32 : BitVec 32)).toNat = 32 by decide,
    show ((10 : BitVec 32)).toNat = 10 by decide,
    show ((4 : BitVec 64)).toNat = 4 by decide]
  simp only [BitVec.toNat_ofNat]
  have h1 : 10 * mv.toNat < 2 ^ 32 := by omega
  have h2 : 32 + 10 * mv.toNat < 2 ^ 32 := by omega
  have h3 : (32 + 10 * mv.toNat) * 4 < 2 ^ 64 := by omega
  have h4 : 4 * (32 + 10 * mv.toNat) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt (by omega : 32 + 10 * mv.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]; omega

private theorem ref_kv_relink_ok {L : KittenLayout} {nv x hd tl : BitVec 32}
    {scr0 scr scr' : List (BitVec 32)}
    (hne : tl ≠ 0xFFFFFFFF#32)
    (htl : tl = 0xFFFFFFFF#32 ∨
      (tl.toNat < nv.toNat ∧ hd.toNat < nv.toNat ∧ (x = 0xFFFFFFFF#32 ∨ x.toNat < tl.toNat)))
    (hnv : nv.toNat ≤ L.maxV) (hscr : RefScrInv L nv.toNat scr0 scr)
    (hset : scr' = scr.set (tl.toNat + 1280) x) :
    (tl = 0xFFFFFFFF#32 → hd = x) ∧ (tl ≠ 0xFFFFFFFF#32 → hd.toNat < nv.toNat) ∧
    RefScrInv L nv.toNat scr0 scr' := by
  rcases htl with rfl | ⟨htl_nv, hhd_nv, hx_tl⟩
  · exact absurd rfl hne
  · exact ⟨fun h0 => absurd h0 hne, fun _ => hhd_nv,
      ref_set_next_ok htl_nv hx_tl hnv hscr hset⟩

private def RefPushInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (nv : BitVec 32) (L : KittenLayout) (E : KittenSub) (ks : KittenState)
    (Rk : Mem 64 → Prop) (scr : List (BitVec 32)) (nn : BitVec 32) (mj : Mem 64) : Prop :=
  nn.toNat ≤ h.max_vars.toNat ∧ ∃ w, w.length = 2 * h.max_vars.toNat ∧
    (∀ j < nn.toNat, (w[j]?.getD 0xFFFFFFFF#32).toNat < nv.toNat) ∧
    refineLoopHeap h hp vs vs.shrink_stk w scr (L.kPtr h.scratch_buf) E.oVals ks.vals Rk mj

private def RefKvJoinInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (nv : BitVec 32) (L : KittenLayout) (E : KittenSub) (ks : KittenState)
    (Rk : Mem 64 → Prop) (wsort : List (BitVec 32)) (tl x : BitVec 32)
    (hd' : BitVec 32) (mj' : Mem 64) : Prop :=
  (tl = 0xFFFFFFFF#32 → hd' = x) ∧ (tl ≠ 0xFFFFFFFF#32 → hd'.toNat < nv.toNat) ∧
  ∃ scr', RefScrInv L nv.toNat vs.scratch_buf scr' ∧
    refineLoopHeap h hp vs vs.shrink_stk wsort scr' (L.kPtr h.scratch_buf) E.oVals ks.vals
      Rk mj'

private theorem ref_kv1_step {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {nv : BitVec 32} {L : KittenLayout} {E : KittenSub} {ks : KittenState}
    {Rk : Mem 64 → Prop} {wsort scr' : List (BitVec 32)} {x nx ph' pt pc nh nt nc g : BitVec 32}
    {mj' : Mem 64}
    (hx : x.toNat < nv.toNat) (hnx : nx = 0xFFFFFFFF#32 ∨ nx.toNat < x.toNat)
    (hnv8k : nv.toNat ≤ 8192) (hnt : nt = 0xFFFFFFFF#32 ∨
      (nt.toNat < nv.toNat ∧ nh.toNat < nv.toNat ∧ (x = 0xFFFFFFFF#32 ∨ x.toNat < nt.toNat)))
    (hnc : nc = 0#32 ∨ nh.toNat < nv.toNat) (hg : 0 < g.toNat)
    (hg1 : (g - 1#32).toNat = g.toNat - 1)
    (hpc_bd : pc.toNat + g.toNat ≤ nv.toNat) (hnc_bd : nc.toNat + g.toNat ≤ nv.toNat)
    (hp1 : pt = 0xFFFFFFFF#32 → ph' = x) (hp2 : pt ≠ 0xFFFFFFFF#32 → ph'.toNat < nv.toNat)
    (hscr : RefScrInv L nv.toNat vs.scratch_buf scr')
    (hm : refineLoopHeap h hp vs vs.shrink_stk wsort scr' (L.kPtr h.scratch_buf) E.oVals ks.vals
      Rk mj') :
    RefBranchStateInv h hp vs nv L E ks Rk wsort nx (g - 1#32).toNat ph' x (pc + 1#32) nh nt nc
      scr' mj' := by
  have hhd' : ph'.toNat < nv.toNat := by
    by_cases hff : pt = 0xFFFFFFFF#32
    · rw [hp1 hff]; exact hx
    · exact hp2 hff
  have htp := ref_tail_append_ok hx hnx hhd' hnv8k (c := pc) (g' := (g - 1#32).toNat)
    (by rw [hg1]; omega)
  have hto := ref_tail_relax hx hnx hnt hnc (g' := (g - 1#32).toNat) (by rw [hg1]; omega)
  exact ⟨htp.1, htp.2.1, htp.2.2, hto.1, hto.2.1, hto.2.2, hscr.1, hscr.2.1, hscr.2.2, hm⟩

private theorem ref_kv2_step {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {nv : BitVec 32} {L : KittenLayout} {E : KittenSub} {ks : KittenState}
    {Rk : Mem 64 → Prop} {wsort scr' : List (BitVec 32)} {x nx ph pt pc nh' nt nc g : BitVec 32}
    {mj' : Mem 64}
    (hx : x.toNat < nv.toNat) (hnx : nx = 0xFFFFFFFF#32 ∨ nx.toNat < x.toNat)
    (hnv8k : nv.toNat ≤ 8192) (hpt : pt = 0xFFFFFFFF#32 ∨
      (pt.toNat < nv.toNat ∧ ph.toNat < nv.toNat ∧ (x = 0xFFFFFFFF#32 ∨ x.toNat < pt.toNat)))
    (hpc : pc = 0#32 ∨ ph.toNat < nv.toNat) (hg : 0 < g.toNat)
    (hg1 : (g - 1#32).toNat = g.toNat - 1)
    (hpc_bd : pc.toNat + g.toNat ≤ nv.toNat) (hnc_bd : nc.toNat + g.toNat ≤ nv.toNat)
    (hn1 : nt = 0xFFFFFFFF#32 → nh' = x) (hn2 : nt ≠ 0xFFFFFFFF#32 → nh'.toNat < nv.toNat)
    (hscr : RefScrInv L nv.toNat vs.scratch_buf scr')
    (hm : refineLoopHeap h hp vs vs.shrink_stk wsort scr' (L.kPtr h.scratch_buf) E.oVals ks.vals
      Rk mj') :
    RefBranchStateInv h hp vs nv L E ks Rk wsort nx (g - 1#32).toNat ph pt pc nh' x (nc + 1#32)
      scr' mj' := by
  have hhd' : nh'.toNat < nv.toNat := by
    by_cases hff : nt = 0xFFFFFFFF#32
    · rw [hn1 hff]; exact hx
    · exact hn2 hff
  have hto := ref_tail_relax hx hnx hpt hpc (g' := (g - 1#32).toNat) (by rw [hg1]; omega)
  have htn := ref_tail_append_ok hx hnx hhd' hnv8k (c := nc) (g' := (g - 1#32).toNat)
    (by rw [hg1]; omega)
  exact ⟨hto.1, hto.2.1, hto.2.2, htn.1, htn.2.1, htn.2.2, hscr.1, hscr.2.1, hscr.2.2, hm⟩

private theorem ref_skip_step {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {nv : BitVec 32} {L : KittenLayout} {E : KittenSub} {ks : KittenState}
    {Rk : Mem 64 → Prop} {wsort scr : List (BitVec 32)} {x nx ph pt pc nh nt nc g : BitVec 32}
    {mj : Mem 64}
    (hx : x.toNat < nv.toNat) (hnx : nx = 0xFFFFFFFF#32 ∨ nx.toNat < x.toNat)
    (hpt : pt = 0xFFFFFFFF#32 ∨
      (pt.toNat < nv.toNat ∧ ph.toNat < nv.toNat ∧ (x = 0xFFFFFFFF#32 ∨ x.toNat < pt.toNat)))
    (hpc : pc = 0#32 ∨ ph.toNat < nv.toNat)
    (hnt : nt = 0xFFFFFFFF#32 ∨
      (nt.toNat < nv.toNat ∧ nh.toNat < nv.toNat ∧ (x = 0xFFFFFFFF#32 ∨ x.toNat < nt.toNat)))
    (hnc : nc = 0#32 ∨ nh.toNat < nv.toNat) (hg : 0 < g.toNat)
    (hg1 : (g - 1#32).toNat = g.toNat - 1)
    (hpc_bd : pc.toNat + g.toNat ≤ nv.toNat) (hnc_bd : nc.toNat + g.toNat ≤ nv.toNat)
    (hscrL : scr.length = L.k6Base)
    (hfr : ∀ i < L.k6Base, i < swpPhtNext ∨ L.phtMerged ≤ i → scr[i]? = vs.scratch_buf[i]?)
    (hnext : ∀ i < nv.toNat,
      let nx0 := scr[swpPhtNext + i]?.getD 0xFFFFFFFF#32
      nx0 = 0xFFFFFFFF#32 ∨ nx0.toNat < i)
    (hm : refineLoopHeap h hp vs vs.shrink_stk wsort scr (L.kPtr h.scratch_buf) E.oVals ks.vals
      Rk mj) :
    RefBranchStateInv h hp vs nv L E ks Rk wsort nx (g - 1#32).toNat ph pt pc nh nt nc scr mj := by
  have hp := ref_tail_relax hx hnx hpt hpc (g' := (g - 1#32).toNat) (by rw [hg1]; omega)
  have hn := ref_tail_relax hx hnx hnt hnc (g' := (g - 1#32).toNat) (by rw [hg1]; omega)
  exact ⟨hp.1, hp.2.1, hp.2.2, hn.1, hn.2.1, hn.2.2, hscrL, hfr, hnext, hm⟩

private theorem ref_hd_of_c2 {nv c hd : BitVec 32}
    (hc : c = 0#32 ∨ hd.toNat < nv.toNat) (h2 : 2 ≤ c.toNat) : hd.toNat < nv.toNat := by
  rcases hc with rfl | hlt
  · simp at h2
  · exact hlt

private theorem ref_loop_bounds {L : KittenLayout} {h : FullHdr} {vs : ArrVals}
    {nv x g : BitVec 32} {scr : List (BitVec 32)}
    (hx : x.toNat < nv.toNat) (hg : 0 < g.toNat) (hnv : nv.toNat ≤ L.maxV)
    (hnv_mv : nv.toNat ≤ h.max_vars.toNat)
    (hcur : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmv : h.max_vars.toNat < 2 * dimacsBound)
    (hscrL : scr.length = L.k6Base) (hw1L : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (hvalL : vs.values.length = 2 * h.max_vars.toNat)
    (hcone : ∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) :
    (g - 1#32).toNat = g.toNat - 1 ∧ x.toNat + 1280 < scr.length ∧
    L.phtMerged + x.toNat < scr.length ∧ x.toNat < vs.work_stk1.length ∧
    ∀ hp', (vs.work_stk1[x.toNat]'hp' <<< (1 : Nat)).toNat < vs.values.length := by
  refine ⟨ref_bv32_sub1_toNat hg, ?_, ?_, by rw [hw1L]; omega, fun hp' => ?_⟩
  · rw [hscrL]; unfold KittenLayout.k6Base; omega
  · rw [hscrL]; unfold KittenLayout.phtMerged KittenLayout.k6Base; omega
  · have h1 := hcone x.toNat hx
    rw [List.getElem?_eq_getElem hp', Option.getD_some] at h1
    have h2 := (ref_bv32_shl1_nat_lt (x := vs.work_stk1[x.toNat]'hp')
      (nv := h.cur_vars.toNat) h1 (by unfold dimacsBound at hmv; omega)).2
    rw [hvalL]; omega

private theorem ref_copy_done_ok {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {nv new_n ci2 : BitVec 32} {L : KittenLayout} {E : KittenSub} {ks : KittenState}
    {wsort_out scr_out sstk_c : List (BitVec 32)} {R : Mem 64 → Prop} {ml_c : Mem 64}
    {Q : BitVec 32 × PUnit → Mem 64 → Prop}
    (hL_valid : L.Valid) (hL_scrLen : L.scrLen = h.scratch_cap.toNat)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat) (hnv_lv : nv.toNat ≤ L.maxV)
    (hscr_outL : scr_out.length = L.k6Base)
    (hfr_out : ∀ i < L.k6Base, i < swpPhtNext ∨ L.phtMerged ≤ i →
      scr_out[i]? = vs.scratch_buf[i]?)
    (hnext_out : ∀ i < nv.toNat,
      let nx := scr_out[swpPhtNext + i]?.getD 0xFFFFFFFF#32
      nx = 0xFFFFFFFF#32 ∨ nx.toNat < i)
    (hw_out : wsort_out.length = 2 * h.max_vars.toNat) (hnn_le : new_n.toNat ≤ h.max_vars.toNat)
    (hci2_le : ci2.toNat ≤ new_n.toNat) (hge_nn : ¬ci2.toNat < new_n.toNat)
    (hsstk_cL : sstk_c.length = h.max_vars.toNat)
    (hheads_c : ∀ j < ci2.toNat, (sstk_c[j]?.getD 0xFFFFFFFF#32).toNat < nv.toNat)
    (hm_c : refineLoopHeap h hp vs sstk_c wsort_out scr_out (L.kPtr h.scratch_buf) E.oVals ks.vals
      (array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
        (kittenMemRest E (L.kPtr h.scratch_buf) ks ⋆ R)) ml_c)
    (hE_eq : E = kittenSubOfSlab L (vs.scratch_buf.drop L.k6Base))
    (hks_eq : ks = kittenStateOfScratch L vs.scratch_buf)
    (hpost : ∀ (new_n' : BitVec 32) (scr' sstk' wsort' : List (BitVec 32)) (m' : Mem 64),
      let vs' := { vs with scratch_buf := scr', shrink_stk := sstk', wsort := wsort' }
      scr'.length = h.scratch_cap.toNat → sstk'.length = h.max_vars.toNat →
      wsort'.length = 2 * h.max_vars.toNat →
      (∀ i < h.scratch_cap.toNat, i < swpPhtNext ∨ L.phtMerged ≤ i →
        scr'[i]? = vs.scratch_buf[i]?) →
      new_n'.toNat ≤ h.max_vars.toNat → SweepPartitionOk nv.toNat new_n'.toNat scr' sstk' →
      (Eq (h.At hp) ⋆ ArrSet h sweepRefinePartArrs vs' ⋆ R) m' → Q (new_n', ()) m') :
    Q (new_n, ()) ml_c := by
  subst hE_eq hks_eq
  have hci2_eq : ci2.toNat = new_n.toNat := by omega
  have hheads' : ∀ j < new_n.toNat, (sstk_c[j]?.getD 0xFFFFFFFF#32).toNat < nv.toNat := by
    rw [← hci2_eq]; exact hheads_c
  have hrj := swp_ref_rejoin_props hL_valid hL_scrLen hscr_len hnv_lv hscr_outL hfr_out hnext_out
  refine hpost new_n (scr_out ++ kittenToSlab (kittenStateOfScratch L vs.scratch_buf))
    sstk_c wsort_out ml_c hrj.1 hsstk_cL hw_out hrj.2.1 hnn_le ⟨?_, hrj.2.2, hheads'⟩ ?_
  · rw [hsstk_cL]; exact hnn_le
  · rw [← refineArrHeap_eq, ← refineLoopHeap_rejoin hL_valid hscr_len hL_scrLen hscr_outL]
    exact hm_c

private def RefCopyDone (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (nv : BitVec 32) (L : KittenLayout) (E : KittenSub) (ks : KittenState)
    (RkRest : Mem 64 → Prop) (Q : BitVec 32 × PUnit → Mem 64 → Prop) : Prop :=
  ∀ (new_n ci2 : BitVec 32) (wsort_out scr_out sstk_c : List (BitVec 32)) (ml_c : Mem 64),
    scr_out.length = L.k6Base →
    (∀ i < L.k6Base, i < swpPhtNext ∨ L.phtMerged ≤ i → scr_out[i]? = vs.scratch_buf[i]?) →
    (∀ i < nv.toNat,
      let nx := scr_out[swpPhtNext + i]?.getD 0xFFFFFFFF#32
      nx = 0xFFFFFFFF#32 ∨ nx.toNat < i) →
    wsort_out.length = 2 * h.max_vars.toNat → new_n.toNat ≤ h.max_vars.toNat →
    ci2.toNat ≤ new_n.toNat → ¬ci2.toNat < new_n.toNat → sstk_c.length = h.max_vars.toNat →
    (∀ j < ci2.toNat, (sstk_c[j]?.getD 0xFFFFFFFF#32).toNat < nv.toNat) →
    refineLoopHeap h hp vs sstk_c wsort_out scr_out (L.kPtr h.scratch_buf) E.oVals ks.vals
      (array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆ RkRest) ml_c →
    Q (new_n, ()) ml_c

private theorem ref_pht_next_bd {L : KittenLayout} {nv t : BitVec 32}
    {scr : List (BitVec 32)} (hnv : nv.toNat ≤ L.maxV) (hscr : scr.length = L.k6Base)
    (hlt : t.toNat < nv.toNat) :
    t.toNat + 1280 < scr.length := by
  rw [hscr]; unfold KittenLayout.k6Base; omega

private theorem ref_pht_next_bd_ne {L : KittenLayout} {nv t hd x : BitVec 32}
    {scr : List (BitVec 32)} (hnv : nv.toNat ≤ L.maxV) (hscr : scr.length = L.k6Base)
    (hrel : t = 0xFFFFFFFF#32 ∨
      (t.toNat < nv.toNat ∧ hd.toNat < nv.toNat ∧ (x = 0xFFFFFFFF#32 ∨ x.toNat < t.toNat)))
    (hne : t ≠ 0xFFFFFFFF#32) : t.toNat + 1280 < scr.length := by
  rcases hrel with rfl | ⟨h1, _, _⟩
  · exact absurd rfl hne
  · exact ref_pht_next_bd hnv hscr h1

private theorem ref_kv_join_base {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {nv : BitVec 32} {L : KittenLayout} {E : KittenSub} {ks : KittenState}
    {Rk : Mem 64 → Prop} {wsort scr : List (BitVec 32)} {tl x : BitVec 32} {mj : Mem 64}
    (htl : tl = 0xFFFFFFFF#32) (hscr : RefScrInv L nv.toNat vs.scratch_buf scr)
    (hm : refineLoopHeap h hp vs vs.shrink_stk wsort scr (L.kPtr h.scratch_buf) E.oVals ks.vals
      Rk mj) :
    RefKvJoinInv h hp vs nv L E ks Rk wsort tl x x mj :=
  ⟨fun _ => rfl, fun hne => absurd htl hne, scr, hscr, hm⟩

private theorem ref_kv_relink_pair {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {nv x hd tl : BitVec 32} {L : KittenLayout} {E : KittenSub} {ks : KittenState}
    {Rk : Mem 64 → Prop} {wsort scr scr' : List (BitVec 32)} {mj' : Mem 64}
    (hne : tl ≠ 0xFFFFFFFF#32)
    (htl : tl = 0xFFFFFFFF#32 ∨
      (tl.toNat < nv.toNat ∧ hd.toNat < nv.toNat ∧ (x = 0xFFFFFFFF#32 ∨ x.toNat < tl.toNat)))
    (hnv : nv.toNat ≤ L.maxV) (hscrL : scr.length = L.k6Base)
    (hfr : ∀ i < L.k6Base, i < swpPhtNext ∨ L.phtMerged ≤ i → scr[i]? = vs.scratch_buf[i]?)
    (hnext : ∀ i < nv.toNat,
      let nx := scr[swpPhtNext + i]?.getD 0xFFFFFFFF#32
      nx = 0xFFFFFFFF#32 ∨ nx.toNat < i)
    (hset : scr' = scr.set (tl.toNat + 1280) x)
    (hm' : refineLoopHeap h hp vs vs.shrink_stk wsort scr' (L.kPtr h.scratch_buf) E.oVals ks.vals
      Rk mj') :
    RefKvJoinInv h hp vs nv L E ks Rk wsort tl x hd mj' := by
  have hok := ref_kv_relink_ok hne htl hnv ⟨hscrL, hfr, hnext⟩ hset
  exact ⟨hok.1, hok.2.1, scr', hok.2.2, hm'⟩

private theorem ref_in_next {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {nv : BitVec 32} {L : KittenLayout} {E : KittenSub} {ks : KittenState}
    {Rk : Mem 64 → Prop} {wsort scr' : List (BitVec 32)}
    {x nx ph' pt' pc' nh' nt' nc' g : BitVec 32} {mj : Mem 64}
    (hx : x.toNat < nv.toNat) (hnx : nx = 0xFFFFFFFF#32 ∨ nx.toNat < x.toNat)
    (hBr : RefBranchStateInv h hp vs nv L E ks Rk wsort nx (g - 1#32).toNat ph' pt' pc' nh' nt' nc'
      scr' mj) :
    RefInnerInv h hp vs nv L E ks Rk wsort ph' pt' pc' nh' nt' nc' nx (g - 1#32) scr' mj :=
  ⟨hnx.imp id fun hlt => Nat.lt_trans hlt hx, hBr.1, hBr.2.1, hBr.2.2.1, hBr.2.2.2.1,
    hBr.2.2.2.2.1, hBr.2.2.2.2.2.1, hBr.2.2.2.2.2.2.1, hBr.2.2.2.2.2.2.2.1,
    hBr.2.2.2.2.2.2.2.2.1, hBr.2.2.2.2.2.2.2.2.2⟩

private structure RefSetupEqs (h : FullHdr) (L : KittenLayout) (E : KittenSub)
    (ks : KittenState) : Prop where
  mv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 =
    BitVec.ofNat 32 L.maxV
  kPtr_eq : h.scratch_buf + BitVec.setWidth 64 (1280 + (BitVec.ofNat 64
    (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 <<< (1 : Nat)) * (4 : BitVec 64) =
    L.kPtr h.scratch_buf
  pht_merged_eq : h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + (BitVec.ofNat 64
    (kittenMaxVars h.scratch_cap.toNat)).setWidth 32) * (4 : BitVec 64) =
    h.scratch_buf + BitVec.ofNat 64 (4 * L.phtMerged)
  kvals_eq : L.kPtr h.scratch_buf + BitVec.setWidth 64 ((32 : BitVec 32) +
    (10 : BitVec 32) * ks.max_v) * (4 : BitVec 64) =
    L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals)
  k21_bd : (21 : Nat) < (kittenHdrWords ks).length
  hdr21 : (kittenHdrWords ks)[21]'k21_bd = ks.max_v

private theorem ref_kvals_x_lt {h : FullHdr} {vs : ArrVals} {nv x : BitVec 32} {ks : KittenState}
    (hx : x.toNat < nv.toNat) (hnv_le : nv.toNat ≤ 8192) (hnv_ks : nv.toNat ≤ ks.max_v.toNat)
    (hnv_mv : nv.toNat ≤ h.max_vars.toNat) (hmclr : vs.min_clr.length = h.max_vars.toNat)
    (hvals : ks.vals.length = 2 * ks.max_v.toNat) :
    ∃ hmclr_x : x.toNat < vs.min_clr.length,
      ((x <<< (1 : Nat)) ||| (vs.min_clr[x.toNat]'hmclr_x &&& 1#32)).toNat < ks.vals.length := by
  have hmclr_x : x.toNat < vs.min_clr.length := by rw [hmclr]; omega
  refine ⟨hmclr_x, ?_⟩
  have h1 := ref_bv32_shl1_nat_or1_lt (b := vs.min_clr[x.toNat]'hmclr_x) hx (by omega)
  rw [hvals]; omega

private theorem refine_core_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    {hp : BitVec 64} {nv ncls : BitVec 32} {m : Mem 64}
    {Q : BitVec 32 × PUnit → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {h : FullHdr} {vs : ArrVals} {L : KittenLayout} {E : KittenSub}
    {ks : KittenState} {RkRest : Mem 64 → Prop}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcur_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hnv_mv : nv.toNat ≤ h.max_vars.toNat) (hncls_mv : ncls.toNat ≤ h.max_vars.toNat)
    (hcone : ∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hpart0 : SweepPartitionOk nv.toNat ncls.toNat vs.scratch_buf vs.shrink_stk)
    (hL_maxV : L.maxV = kittenMaxVars h.scratch_cap.toNat)
    (hL_256 : 256 ≤ L.maxV) (hL_le8k : L.maxV ≤ 8192)
    (hnv_lv : nv.toNat ≤ L.maxV) (hnv_ks : nv.toNat ≤ ks.max_v.toNat)
    (hnv_le8k : nv.toNat ≤ 8192)
    (hval_len : vs.values.length = 2 * h.max_vars.toNat)
    (hmclr_len : vs.min_clr.length = h.max_vars.toNat)
    (hsstk_len : vs.shrink_stk.length = h.max_vars.toNat)
    (hw_len : vs.wsort.length = 2 * h.max_vars.toNat)
    (hw1_len : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (hvals_len : ks.vals.length = 2 * ks.max_v.toNat)
    (hm : refineLoopHeap h hp vs vs.shrink_stk vs.wsort (vs.scratch_buf.take L.k6Base)
      (L.kPtr h.scratch_buf) E.oVals ks.vals
      (array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆ RkRest) m)
    (htk_len : (vs.scratch_buf.take L.k6Base).length = L.k6Base)
    (htk_fr : ∀ i < L.k6Base, i < swpPhtNext ∨ L.phtMerged ≤ i →
      (vs.scratch_buf.take L.k6Base)[i]? = vs.scratch_buf[i]?)
    (htk_next : ∀ i < nv.toNat,
      let nx := (vs.scratch_buf.take L.k6Base)[swpPhtNext + i]?.getD 0xFFFFFFFF#32
      nx = 0xFFFFFFFF#32 ∨ nx.toNat < i)
    (heqs : RefSetupEqs h L E ks)
    (hcopy_done : RefCopyDone h hp vs nv L E ks RkRest Q) :
    Func.wp Γ kissat_sweep_refine_partition_body (hp, nv, ncls, ()) m Q X := by
  let Rk := array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆ RkRest
  have hmv_eq := heqs.mv_eq
  have hk21_bd := heqs.k21_bd
  unfold Func.wp kissat_sweep_refine_partition_body
  dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMaxV (h.scratch_cap, ()) m _ _ ?_)
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        · ftactic =>
            simp only [heqs.kPtr_eq]
            sym =>
              fsteps_nogrp
              ftactic =>
                simp only [heqs.hdr21, heqs.pht_merged_eq, heqs.kvals_eq]
                clear hMaxV hL_maxV hL_256 hL_le8k hmv_eq
                refine wp_while_state (ts := [i32, i32])
                  (α := BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32))
                  (fun st => (st.1, st.2.1, ())) (fun st => ncls.toNat - st.2.1.toNat)
                  (fun st ml => RefOuterInv h hp vs nv ncls L E ks Rk st.1 st.2.1 st.2.2.1
                    st.2.2.2 ml) ?_ ?_
                · intro L_out hL_out
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hL_out (0#32, 0#32, vs.wsort, vs.scratch_buf.take L.k6Base) m
                        ⟨Nat.zero_le _, Nat.zero_le _, hw_len, htk_len, htk_fr, htk_next,
                         fun _ hj => by simp at hj, hm⟩
                · rintro L_out ⟨new_n, ci, wsort_out, scr_out⟩ ml_out
                    ⟨hci_le, hnn_le, hw_out, hscr_outL, hfr_out, hnext_out, hnbd_out, hm_out⟩
                    hL_out
                  clear hm htk_len htk_fr htk_next
                  rw [Blocks.get_here]; dsimp only
                  dsimp only [RefOuterInv] at hci_le hnn_le hw_out hscr_outL hfr_out hnext_out
                  dsimp only [RefOuterInv] at hnbd_out hm_out hL_out
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        clear hcopy_done
                        have hci_lt : ci.toNat < ncls.toNat := by assumption
                        have hci1 : (ci + 1#32).toNat = ci.toNat + 1 :=
                          swp_bv32_add1_toNat (by unfold dimacsBound at hmv_lt; omega)
                        have hsstk_ci : ci.toNat < vs.shrink_stk.length := by
                          rw [hsstk_len]; omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hx0_lt : (vs.shrink_stk[ci.toNat]'hsstk_ci).toNat < nv.toNat := by
                              have h1 := hpart0.2.2 ci.toNat hci_lt
                              rwa [List.getElem?_eq_getElem hsstk_ci, Option.getD_some] at h1
                            clear hpart0
                            refine wp_while_state (ts := [i32, i32, i32, i32, i32, i32, i32, i32])
                              (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
                                BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 32))
                              (fun st => (st.2.2.2.2.2.2.1, st.1, st.2.1, st.2.2.1, st.2.2.2.1,
                                st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, ()))
                              (fun st => st.2.2.2.2.2.2.2.1.toNat)
                              (fun st ml_in => RefInnerInv h hp vs nv L E ks Rk wsort_out st.1
                                st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1
                                st.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2 ml_in) ?_ ?_
                            · intro L_in hL_in
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hL_in (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, 0xFFFFFFFF#32,
                                      0xFFFFFFFF#32, 0#32, vs.shrink_stk[ci.toNat]'hsstk_ci, nv,
                                      scr_out) ml_out
                                    ⟨Or.inr hx0_lt, Or.inl rfl, Or.inl rfl,
                                     by dsimp only; rw [show (0#32).toNat = 0 by decide]; omega,
                                     Or.inl rfl, Or.inl rfl,
                                     by dsimp only; rw [show (0#32).toNat = 0 by decide]; omega,
                                     hscr_outL, hfr_out, hnext_out, hm_out⟩
                            · rintro L_in ⟨ph, pt, pc, nh, nt, nc, x, g, scr_in⟩ ml_in hInv_in hL_in
                              rcases hInv_in with ⟨hx_rel, hpt_rel, hpc_hd, hpc_bd, hnt_rel, hnc_hd,
                                hnc_bd, hscr_inL, hfr_in, hnext_in, hm_in⟩
                              clear hscr_outL hfr_out hnext_out hm_out scr_out
                              dsimp only at hx_rel hpt_rel hpc_hd hpc_bd hnt_rel hnc_hd hnc_bd
                              dsimp only at hscr_inL hfr_in hnext_in hm_in hL_in
                              rw [Blocks.get_here]; dsimp only
                              refine wp_join0 (fun mj => mj = ml_in ∧ RefInnerInv h hp vs nv L E
                                  ks Rk wsort_out ph pt pc nh nt nc x g scr_in mj) ?_ ?_
                              · rintro _ mj ⟨rfl, _, hpt', hpc', _, hnt', hnc', _, hscr1L, hfr1,
                                  hnext1, hm1⟩
                                clear hm_in
                                rw [Blocks.get_here]
                                refine wp_join0 (fun mj2 => ∃ scr1, RefScrInv L nv.toNat
                                    vs.scratch_buf scr1 ∧ refineLoopHeap h hp vs vs.shrink_stk
                                      wsort_out scr1 (L.kPtr h.scratch_buf) E.oVals ks.vals Rk mj2)
                                    ?_ ?_
                                · rintro _ mj2 ⟨scr1, hscr1Inv, hm2⟩
                                  rw [Blocks.get_here]
                                  refine wp_join0 (fun mj3 => ∃ scr2, RefScrInv L nv.toNat
                                      vs.scratch_buf scr2 ∧ refineLoopHeap h hp vs vs.shrink_stk
                                        wsort_out scr2 (L.kPtr h.scratch_buf) E.oVals ks.vals Rk
                                        mj3) ?_ ?_
                                  · rintro _ mj3 ⟨scr2, hscr2Inv, hm3⟩
                                    rw [Blocks.get_here]
                                    refine wp_join_state1 (t := i32) (fun nn : BitVec 32 => nn)
                                      (RefPushInv h hp vs nv L E ks Rk scr2) ?_ ?_
                                    · rintro _ nn1 mj4 ⟨hnn1_le, w1, hw1_L, hnbd1, hm4⟩
                                      rw [Blocks.get_here]; dsimp only
                                      refine wp_join_state1 (t := i32) (fun nn : BitVec 32 => nn)
                                        (RefPushInv h hp vs nv L E ks Rk scr2) ?_ ?_
                                      · rintro _ nn2 mj5 ⟨hnn2_le, w2, hw2_L, hnbd2, hm5⟩
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact hL_out (nn2, ci + 1#32, w2, scr2) mj5
                                              (by dsimp only; rw [hci1]; omega)
                                              ⟨by rw [hci1]; omega, hnn2_le, hw2_L, hscr2Inv.1,
                                               hscr2Inv.2.1, hscr2Inv.2.2, hnbd2, hm5⟩
                                      · intro Js6 hJs6
                                        have hw1_bd : nn1.toNat % 2 ^ 64 < h.max_vars.toNat →
                                            nn1.toNat < w1.length := by rw [hw1_L]; omega
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              rename_i w2 hw2 _ hm5
                                              have hp2 := ref_push_nhead_ok
                                                (ref_hd_of_c2 hnc' (by assumption)) (by assumption)
                                                hmv_lt hw1_L hnbd1 hw2
                                              exact ⟨hp2.1, w2, hp2.2.1, hp2.2.2, hm5⟩
                                          · ftactic => exact ⟨hnn1_le, w1, hw1_L, hnbd1, hm4⟩
                                          · ftactic => exact ⟨hnn1_le, w1, hw1_L, hnbd1, hm4⟩
                                    · intro Js5 hJs5
                                      have hw0_bd : new_n.toNat % 2 ^ 64 < h.max_vars.toNat →
                                          new_n.toNat < wsort_out.length := by rw [hw_out]; omega
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            rename_i w1 hw1 _ hm4
                                            have hp1 := ref_push_nhead_ok
                                              (ref_hd_of_c2 hpc' (by assumption)) (by assumption)
                                              hmv_lt hw_out hnbd_out hw1
                                            exact ⟨hp1.1, w1, hp1.2.1, hp1.2.2, hm4⟩
                                        · ftactic =>
                                            exact ⟨hnn_le, wsort_out, hw_out, hnbd_out, hm3⟩
                                        · ftactic =>
                                            exact ⟨hnn_le, wsort_out, hw_out, hnbd_out, hm3⟩
                                  · intro Js4 hJs4
                                    have hnt_bd := ref_pht_next_bd (t := nt) hnv_lv hscr1Inv.1
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hnt_lt : nt.toNat < nv.toNat := by assumption
                                          have hnt_in := hnt_bd hnt_lt
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              rename_i scr2 hscr2 _ hm3
                                              exact ⟨scr2, ref_set_next_ok hnt_lt (Or.inl rfl)
                                                hnv_lv hscr1Inv hscr2, hm3⟩
                                      · ftactic => exact ⟨scr1, hscr1Inv, hm2⟩
                                · intro Js3 hJs3
                                  have hpt_bd := ref_pht_next_bd (t := pt) hnv_lv hscr1L
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hpt_lt : pt.toNat < nv.toNat := by assumption
                                        have hpt_in := hpt_bd hpt_lt
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rename_i scr1 hscr1 _ hm2
                                            exact ⟨scr1, ref_set_next_ok hpt_lt (Or.inl rfl)
                                              hnv_lv ⟨hscr1L, hfr1, hnext1⟩ hscr1, hm2⟩
                                    · ftactic => exact ⟨scr_in, ⟨hscr1L, hfr1, hnext1⟩, hm1⟩
                              · intro Js2 hJs2
                                clear hL_out hnn_le hw_out hnbd_out hci_lt hci1 hsstk_ci hx0_lt
                                  hci_le
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hx_lt : x.toNat < nv.toNat := by assumption
                                      have hg_pos : 0 < g.toNat := by assumption
                                      rcases ref_loop_bounds hx_lt hg_pos hnv_lv hnv_mv hcur_le
                                          hmv_lt hscr_inL hw1_len hval_len hcone with
                                        ⟨hg1, hphtn_x, hphtm_x, hw1_x, hvm_x⟩
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          let nx := scr_in[x.toNat + 1280]'hphtn_x
                                          rcases ref_inner_prep hx_lt hg_pos hnv_le8k hphtn_x
                                              hnext_in with ⟨hnx_rel, _⟩
                                          refine wp_join_state
                                            (ts := [i32, i32, i32, i32, i32, i32])
                                            (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
                                              BitVec 32 × BitVec 32 × List (BitVec 32))
                                            (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1,
                                              st.2.2.2.2.1, st.2.2.2.2.2.1, ()))
                                            (fun st mj => RefBranchStateInv h hp vs nv L E ks Rk
                                              wsort_out nx (g - 1#32).toNat st.1 st.2.1 st.2.2.1
                                              st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2
                                              mj) ?_ ?_
                                          · rintro _ ⟨ph', pt', pc', nh', nt', nc', scr'⟩ mj hBr
                                            rw [Blocks.get_here]; dsimp only
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                exact hL_in (ph', pt', pc', nh', nt', nc', nx,
                                                    g - 1#32, scr') mj
                                                  (by dsimp only; rw [hg1]; omega)
                                                  (ref_in_next hx_lt hnx_rel hBr)
                                          · intro JsBr hJsBr
                                            rcases ref_kvals_x_lt hx_lt hnv_le8k hnv_ks hnv_mv
                                                hmclr_len hvals_len with ⟨hmclr_x, hkvals_x⟩
                                            have hskip := ref_skip_step hx_lt hnx_rel hpt_rel
                                              hpc_hd hnt_rel hnc_hd hg_pos hg1 hpc_bd hnc_bd
                                              hscr_inL hfr_in hnext_in hm_in
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  refine wp_join_state
                                                    (ts := [i32, i32, i32, i32, i32, i32])
                                                    (α := BitVec 32 × BitVec 32 × BitVec 32 ×
                                                      BitVec 32 × BitVec 32 × BitVec 32 ×
                                                      List (BitVec 32))
                                                    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1,
                                                      s.2.2.2.2.1, s.2.2.2.2.2.1, ()))
                                                    (fun s mj => RefBranchStateInv h hp vs nv L E
                                                      ks Rk wsort_out nx (g - 1#32).toNat s.1 s.2.1
                                                      s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1
                                                      s.2.2.2.2.2.2 mj) ?_ ?_
                                                  · rintro _ ⟨p1, p2, p3, p4, p5, p6, sr⟩ mj hB
                                                    rw [Blocks.get_here]; dsimp only
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        exact hJsBr (p1, p2, p3, p4, p5, p6, sr) mj
                                                          hB
                                                  · intro JsK hJsK
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          refine wp_join_state1 (t := i32)
                                                            (fun ph' : BitVec 32 => ph')
                                                            (RefKvJoinInv h hp vs nv L E ks Rk
                                                              wsort_out pt x) ?_ ?_
                                                          · rintro _ ph' mj'
                                                              ⟨hp1, hp2, scr', hscr', hm'⟩
                                                            rw [Blocks.get_here]; dsimp only
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                exact hJsK (ph', x, pc + 1#32, nh,
                                                                    nt, nc, scr') mj'
                                                                  (ref_kv1_step hx_lt hnx_rel
                                                                    hnv_le8k hnt_rel hnc_hd hg_pos
                                                                    hg1 hpc_bd hnc_bd hp1 hp2 hscr'
                                                                    hm')
                                                          · intro JsP hJsP
                                                            have hpt_bd :=
                                                              ref_pht_next_bd_ne hnv_lv hscr_inL
                                                                hpt_rel
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  exact ref_kv_join_base
                                                                    (by assumption)
                                                                    ⟨hscr_inL, hfr_in, hnext_in⟩
                                                                    hm_in
                                                              · ftactic =>
                                                                  have hne : pt ≠ 0xFFFFFFFF#32 :=
                                                                    by assumption
                                                                  have hpt_in := hpt_bd hne
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    ftactic =>
                                                                      rename_i scr' hscr' _ hm'
                                                                      exact ref_kv_relink_pair hne
                                                                        hpt_rel hnv_lv hscr_inL
                                                                        hfr_in hnext_in hscr' hm'
                                                      · ftactic =>
                                                          refine wp_join_state
                                                            (ts := [i32, i32, i32])
                                                            (α := BitVec 32 × BitVec 32 ×
                                                              BitVec 32 × List (BitVec 32))
                                                            (fun s => (s.1, s.2.1, s.2.2.1, ()))
                                                            (fun s mj => RefBranchStateInv h hp vs
                                                              nv L E ks Rk wsort_out nx
                                                              (g - 1#32).toNat ph pt pc s.1 s.2.1
                                                              s.2.2.1 s.2.2.2 mj) ?_ ?_
                                                          · rintro _ ⟨p4, p5, p6, sr⟩ mj hB
                                                            rw [Blocks.get_here]; dsimp only
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                exact hJsK (ph, pt, pc, p4, p5, p6,
                                                                  sr) mj hB
                                                          · intro JsK2 hJsK2
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  refine wp_join_state1 (t := i32)
                                                                    (fun nh' : BitVec 32 => nh')
                                                                    (RefKvJoinInv h hp vs nv L E ks
                                                                      Rk wsort_out nt x) ?_ ?_
                                                                  · rintro _ nh' mj'
                                                                      ⟨hn1, hn2, scr', hscr', hm'⟩
                                                                    rw [Blocks.get_here]; dsimp only
                                                                    sym =>
                                                                      fsteps_nogrp
                                                                      ftactic =>
                                                                        exact hJsK2 (nh', x,
                                                                            nc + 1#32, scr') mj'
                                                                          (ref_kv2_step hx_lt
                                                                            hnx_rel hnv_le8k
                                                                            hpt_rel hpc_hd hg_pos
                                                                            hg1 hpc_bd hnc_bd hn1
                                                                            hn2 hscr' hm')
                                                                  · intro JsN hJsN
                                                                    have hnt_bd :=
                                                                      ref_pht_next_bd_ne hnv_lv
                                                                        hscr_inL hnt_rel
                                                                    sym =>
                                                                      fsteps_nogrp
                                                                      · ftactic =>
                                                                          exact ref_kv_join_base
                                                                            (by assumption)
                                                                            ⟨hscr_inL, hfr_in,
                                                                              hnext_in⟩ hm_in
                                                                      · ftactic =>
                                                                          have hne :
                                                                              nt ≠ 0xFFFFFFFF#32 :=
                                                                            by assumption
                                                                          have hnt_in := hnt_bd hne
                                                                          sym =>
                                                                            fsteps_nogrp
                                                                            ftactic =>
                                                                              rename_i s' hs' _ hm'
                                                                              exact
                                                                                ref_kv_relink_pair
                                                                                  hne hnt_rel
                                                                                  hnv_lv hscr_inL
                                                                                  hfr_in hnext_in
                                                                                  hs' hm'
                                                              · ftactic =>
                                                                  exact hJsK2 (nh, nt, nc, scr_in)
                                                                    ml_in hskip
                                              · ftactic =>
                                                  exact hJsBr (ph, pt, pc, nh, nt, nc, scr_in)
                                                    ml_in hskip
                                              · ftactic =>
                                                  exact hJsBr (ph, pt, pc, nh, nt, nc, scr_in)
                                                    ml_in hskip
                                  · ftactic =>
                                      exact ⟨rfl, hx_rel, hpt_rel, hpc_hd, hpc_bd, hnt_rel, hnc_hd,
                                        hnc_bd, hscr_inL, hfr_in, hnext_in, hm_in⟩
                                  · ftactic =>
                                      exact ⟨rfl, hx_rel, hpt_rel, hpc_hd, hpc_bd, hnt_rel, hnc_hd,
                                        hnc_bd, hscr_inL, hfr_in, hnext_in, hm_in⟩
                    · ftactic =>
                        clear hL_out hci_le hcur_le hnv_mv hncls_mv hcone hpart0 hnv_lv hnv_ks
                          hnv_le8k hval_len hmclr_len hw1_len hvals_len
                        refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
                          (fun st => st.1) (fun st => new_n.toNat - st.1.toNat)
                          (fun st ml2 => RefCopyInv h hp vs nv L E ks Rk new_n wsort_out scr_out
                            st.1 st.2 ml2) ?_ ?_
                        · intro L_cp hL_cp
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hL_cp (0#32, vs.shrink_stk) ml_out
                                ⟨Nat.zero_le _, hsstk_len, fun _ hj => by simp at hj, hm_out⟩
                        · rintro L_cp ⟨ci2, sstk_c⟩ ml_c ⟨hci2_le, hsstk_cL, hheads_c, hm_c⟩
                            hL_cp
                          clear hm_out
                          rw [Blocks.get_here]; dsimp only
                          dsimp only [RefCopyInv] at hci2_le hsstk_cL hheads_c hm_c hL_cp
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hci2_lt : ci2.toNat < new_n.toNat := by assumption
                                have hw_ci2 : ci2.toNat < wsort_out.length := by
                                  rw [hw_out]; omega
                                have hsstk_ci2 : ci2.toNat < sstk_c.length := by
                                  rw [hsstk_cL]; omega
                                have hci2_1 : (ci2 + 1#32).toNat = ci2.toNat + 1 :=
                                  swp_bv32_add1_toNat (by unfold dimacsBound at hmv_lt; omega)
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i sstk' hsstk' _ hm'
                                    have hs1 : sstk' = sstk_c.set ci2.toNat
                                        (wsort_out[ci2.toNat]?.getD 0xFFFFFFFF#32) := by
                                      rw [hsstk', List.getElem?_eq_getElem hw_ci2,
                                        Option.getD_some]
                                    refine hL_cp (ci2 + 1#32, sstk') _
                                      (by dsimp only; rw [hci2_1]; omega)
                                      ⟨by rw [hci2_1]; omega,
                                       by rw [hsstk', List.length_set, hsstk_cL], ?_, hm'⟩
                                    rw [hci2_1, hs1]
                                    exact swp_ref_copy_step hci2_lt
                                      (by rw [hsstk_cL]; exact hnn_le) hheads_c hnbd_out
                            · ftactic =>
                                exact hcopy_done new_n ci2 wsort_out scr_out sstk_c ml_c
                                  hscr_outL hfr_out hnext_out hw_out hnn_le hci2_le (by omega)
                                  hsstk_cL hheads_c hm_c

public theorem kissat_sweep_refine_partition_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X,
      sweepRefinePartSpec args m Q X →
      Func.wp Γ kissat_sweep_refine_partition_body args m Q X := by
  rintro ⟨hp, nv, ncls, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv_lt, hcap_lt, hcur_le, hlens, hEff, hnv_ks, hnv_mv, hncls_mv, hcone, hpart0,
      hm, hpost⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L vs.scratch_buf
  let E := kittenSubOfSlab L (vs.scratch_buf.drop L.k6Base)
  have hEff' : 256 ≤ ks.max_v.toNat ∧ ks.max_v.toNat ≤ L.maxV ∧ ks.max_v.toNat % 2 = 0 := hEff
  have hge_scr : kittenMinScr ≤ h.scratch_cap.toNat := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have hz : L.maxV = 0 := by
      change kittenMaxVars h.scratch_cap.toNat = 0; unfold kittenMaxVars; simp [hlt]
    omega
  have hL_valid : L.Valid := kittenLayoutOfCap_valid hge_scr hcap_lt
  have hL_maxV : L.maxV = kittenMaxVars h.scratch_cap.toNat := rfl
  have hL_scrLen : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hge_scr
  have hL_le8k : L.maxV ≤ 8192 := hL_valid.2.1
  have hnv_lv : nv.toNat ≤ L.maxV := Nat.le_trans hnv_ks hEff'.2.1
  have hnv_le8k : nv.toNat ≤ 8192 := Nat.le_trans hnv_lv hL_le8k
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hlens .values (by decide)
  have hmclr_len : vs.min_clr.length = h.max_vars.toNat := hlens .min_clr (by decide)
  have hsstk_len : vs.shrink_stk.length = h.max_vars.toNat := hlens .shrink_stk (by decide)
  have hw_len : vs.wsort.length = 2 * h.max_vars.toNat := hlens .wsort (by decide)
  have hw1_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlens .work_stk1 (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlens .scratch_buf (by decide)
  have hE_valid : E.Valid := kittenSubOf_valid hL_valid _
  have hE_cap : E.cap = L := kittenSubOf_cap L _
  have hE_drop : (vs.scratch_buf.drop L.k6Base).length = L.slabLen := by
    rw [List.length_drop, hscr_len, ← hL_scrLen]
    unfold KittenLayout.scrLen KittenLayout.slabLen; omega
  have hks_sh : ks.ShapesOk E := kittenShapesOk_ofSlabAt_eq hE_valid (by rw [hE_cap]; exact hE_drop)
  have hE_sub : E = kittenSubOf L ks.max_v.toNat := rfl
  have hE_effV : E.effV = ks.max_v.toNat := by
    rw [hE_sub]; exact kittenSubOf_effV hEff'
  have hhdr_len : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hks_sh.hdrTail_len
  have hvals_len : ks.vals.length = 2 * ks.max_v.toNat := by rw [hks_sh.vals_len, hE_effV]
  have hscr_L : vs.scratch_buf.length = L.scrLen := by rw [hscr_len, hL_scrLen]
  rw [← refineArrHeap_eq, refineSetupHeap_of_arr hL_valid hscr_L] at hm
  dsimp only [refineLoopHeap] at hm
  let RkRest := kittenMemRest E (L.kPtr h.scratch_buf) ks ⋆ R
  have htk_len : (vs.scratch_buf.take L.k6Base).length = L.k6Base := by
    rw [List.length_take_of_le (by rw [hscr_L]; unfold KittenLayout.scrLen; omega)]
  have htk_fr : ∀ i < L.k6Base, i < swpPhtNext ∨ L.phtMerged ≤ i →
      (vs.scratch_buf.take L.k6Base)[i]? = vs.scratch_buf[i]? := fun i hi _ =>
    List.getElem?_take_of_lt hi
  have htk_next : ∀ i < nv.toNat,
      let nx := (vs.scratch_buf.take L.k6Base)[swpPhtNext + i]?.getD 0xFFFFFFFF#32
      nx = 0xFFFFFFFF#32 ∨ nx.toNat < i := by
    intro i hi
    have hlt_k : swpPhtNext + i < L.k6Base := by unfold swpPhtNext KittenLayout.k6Base; omega
    rw [List.getElem?_take_of_lt hlt_k]; exact hpart0.2.1 i hi
  have hmv_eq :
      (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 =
        BitVec.ofNat 32 L.maxV := by
    apply BitVec.eq_of_toNat_eq; rw [hL_maxV]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hkPtr_eq := ref_kPtr_eq (p := h.scratch_buf) hL_maxV hL_le8k hmv_eq
  have hpht_merged_eq := ref_pht_merged_eq (p := h.scratch_buf) hL_le8k hmv_eq
  have hkvals_eq := ref_kvals_eq (p := L.kPtr h.scratch_buf) hE_effV
    (Nat.le_trans hEff'.2.1 hL_le8k)
  have hk21_bd : (21 : Nat) < (kittenHdrWords ks).length := by omega
  have hhdr21 : (kittenHdrWords ks)[21]'hk21_bd = ks.max_v := rfl
  exact refine_core_wp Γ hMaxV hmv_lt hcur_le hnv_mv hncls_mv hcone hpart0 hL_maxV (by omega)
    hL_le8k hnv_lv hnv_ks hnv_le8k hval_len hmclr_len hsstk_len hw_len hw1_len hvals_len hm
    htk_len htk_fr htk_next ⟨hmv_eq, hkPtr_eq, hpht_merged_eq, hkvals_eq, hk21_bd, hhdr21⟩
    (fun new_n ci2 wsort_out scr_out sstk_c ml_c hscr_outL hfr_out hnext_out hw_out hnn_le
        hci2_le hge_nn hsstk_cL hheads_c hm_c =>
      ref_copy_done_ok hL_valid hL_scrLen hscr_len hnv_lv hscr_outL hfr_out hnext_out hw_out
        hnn_le hci2_le hge_nn hsstk_cL hheads_c hm_c rfl rfl hpost)

end LeanQbe.T.Examples.Kissat.Proofs.Sweep