/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Spec.Buddy
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `c0_mheap_add_region` (`Growable/Proofs/c0_mheap_add_region.lean`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open scoped LeanQbe.T.FC

private theorem sep_swap12_mar (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem mar_load_mh {C1 C2 A1 A2 A3 RM Reg R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((C1 ⋆ C2 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ RM) ⋆ Reg ⋆ R) m) :
    (C1 ⋆ (C2 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ RM ⋆ Reg ⋆ R)) m := by
  simpa only [sep_assoc] using hm

private theorem mar_init_pre {C1 C2 A1 A2 A3 RM Reg R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((C1 ⋆ C2 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ RM) ⋆ Reg ⋆ R) m) :
    (Reg ⋆ (C1 ⋆ C2 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ RM ⋆ R)) m := by
  have h0 : (C1 ⋆ (C2 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (RM ⋆ (Reg ⋆ R))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_mar RM Reg, sep_swap12_mar A3 Reg, sep_swap12_mar A2 Reg,
    sep_swap12_mar A1 Reg, sep_swap12_mar C2 Reg, sep_swap12_mar C1 Reg] at h0
  simpa only [sep_assoc] using h0

private theorem mar_init_fail {C1 C2 A1 A2 A3 RM Reg R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Reg ⋆ (C1 ⋆ C2 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ RM ⋆ R)) m) :
    ((C1 ⋆ C2 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ RM) ⋆ Reg ⋆ R) m := by
  have h0 : (Reg ⋆ (C1 ⋆ (C2 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (RM ⋆ R))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_mar Reg C1, sep_swap12_mar Reg C2, sep_swap12_mar Reg A1,
    sep_swap12_mar Reg A2, sep_swap12_mar Reg A3, sep_swap12_mar Reg RM] at h0
  simpa only [sep_assoc] using h0

private theorem add_region_post_wf {st : MultiHeapState} {h base len : BitVec 64}
    (hwf : st.Wf) (hn_lt : st.regs.length < 64)
    (hnz : h ≠ 0#64) (hheq : h = base + BitVec.ofNat 64 (initPad base))
    (hal : h.toNat % 16 = 0) (hfit' : base.toNat + len.toNat < 2 ^ 64)
    (hmin : initPad base + heapBytes + pageStride ≤ len.toNat)
    (hall_disj : ∀ k (hk : k < st.regs.length),
      DisjointInterval base len.toNat (st.regs[k]'hk).base (st.regs[k]'hk).cap) :
    let rNew : RegionEntry := { h := h, base := base, cap := len.toNat, live := AllocMap.empty }
    let st' : MultiHeapState :=
      { active := st.regs.length
        heaps := st.heaps.set st.regs.length h
        bases := st.bases.set st.regs.length base
        ends := st.ends.set st.regs.length (base + len)
        regs := st.regs ++ [rNew] }
    st'.Wf ∧ multiLive st'.regs = multiLive st.regs := by
  dsimp only
  let rNew : RegionEntry := { h := h, base := base, cap := len.toNat, live := AllocMap.empty }
  let st' : MultiHeapState :=
    { active := st.regs.length
      heaps := st.heaps.set st.regs.length h
      bases := st.bases.set st.regs.length base
      ends := st.ends.set st.regs.length (base + len)
      regs := st.regs ++ [rNew] }
  have hhl_lt : st.regs.length < st.heaps.length := by
    have := hwf.2.1; unfold mheapMaxRegions at this; omega
  have hbl_lt : st.regs.length < st.bases.length := by
    have := hwf.2.2.1; unfold mheapMaxRegions at this; omega
  have hel_lt : st.regs.length < st.ends.length := by
    have := hwf.2.2.2.1; unfold mheapMaxRegions at this; omega
  have hdisj' : RegionsDisjoint st'.regs := by
    intro a b ha hb hne
    have ha' : a < st.regs.length + 1 := by simpa [st'] using ha
    have hb' : b < st.regs.length + 1 := by simpa [st'] using hb
    by_cases ha_old : a < st.regs.length
    · by_cases hb_old : b < st.regs.length
      · simp only [st', List.getElem_append_left ha_old, List.getElem_append_left hb_old]
        exact hwf.2.2.2.2.2.2.1 a b ha_old hb_old hne
      · have hb_eq : b = st.regs.length := by omega
        subst hb_eq
        simp only [st', List.getElem_append_left ha_old,
          List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero, rNew]
        have hd := hall_disj a ha_old
        unfold DisjointInterval at hd ⊢; omega
    · have ha_eq : a = st.regs.length := by omega
      subst ha_eq
      have hb_old : b < st.regs.length := by omega
      simp only [st', List.getElem_append_left hb_old,
        List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero, rNew]
      exact hall_disj b hb_old
  have hwf' : st'.Wf := by
    refine ⟨by unfold mheapMaxRegions; simp [st']; omega,
      by simp [st', hwf.2.1], by simp [st', hwf.2.2.1], by simp [st', hwf.2.2.2.1],
      fun h0 => by simp [st'] at h0, fun _ => by simp [st'], hdisj', ?_⟩
    intro k hk
    have hk' : k < st.regs.length + 1 := by simpa [st'] using hk
    by_cases hk_old : k < st.regs.length
    · simp only [st', List.getElem_append_left hk_old]
      have ho := hwf.2.2.2.2.2.2.2 k hk_old
      refine ⟨ho.1, ?_, ?_, ?_⟩
      · rw [list_set_getD_lt hhl_lt _ k hk_old]; exact ho.2.1
      · rw [list_set_getD_lt hbl_lt _ k hk_old]; exact ho.2.2.1
      · rw [list_set_getD_lt hel_lt _ k hk_old]; exact ho.2.2.2
    · have hk_eq : k = st.regs.length := by omega
      subst hk_eq
      simp only [st', List.getElem_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem_cons_zero, rNew]
      refine ⟨⟨hnz, hheq, hal, hfit', hmin,
          fun _ _ hl => by dsimp only [AllocMap.empty] at hl; nomatch hl⟩,
        ?_, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hhl_lt]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hbl_lt]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hel_lt]
        have hlen_bv : BitVec.ofNat 64 len.toNat = len :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt len.isLt])
        rw [hlen_bv]; rfl
  exact ⟨hwf', multiLive_append_empty st.regs rNew rfl⟩

public section

/-- WP soundness proof for `c0_mheap_add_region` against `c0MheapAddRegionSpec`. -/
theorem c0_mheap_add_region_wp (Γ : Env)
    (hHeapInit : Γ.Has "c0_heap_init" c0HeapInitSpec) :
    ∀ (xs : Tup Val c0_mheap_add_region.as) (m : Mem 64) (Q : Post c0_mheap_add_region.rs)
      (X : XPost),
    c0MheapAddRegionSpec xs m Q X → Func.wp Γ c0_mheap_add_region.body xs m Q X := by
  dsimp [c0_mheap_add_region]
  rintro ⟨mh, base, len, ⟨⟩⟩ m Q X ⟨regs, live, R, hm, hQ⟩
  obtain ⟨st, hwf, rfl, rfl, hm1⟩ := unpack_mheapInv2 hm
  unfold mheapMem at hm1
  have hn_le : st.regs.length ≤ 64 := hwf.1
  have hn_toNat : (BitVec.ofNat 64 st.regs.length).toNat = st.regs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm_fail : (MultiHeapInv mh st.regs (multiLive st.regs) ⋆ region base len.toNat ⋆ R) m :=
    pack_mheapInv2 hwf rfl rfl hm1
  unfold Func.wp c0_mheap_add_region_body
  by_cases hfull : 64 ≤ st.regs.length
  · have hult_f : (BitVec.ofNat 64 st.regs.length).ult 64#64 = false := by
      simp [BitVec.ult, hn_toNat]; omega
    sym =>
      fsteps_nogrp
      tactic => left; exact ⟨rfl, Or.inl hfull, hm_fail⟩
  · have hn_lt : st.regs.length < 64 := by omega
    have hult_t : (BitVec.ofNat 64 st.regs.length).ult 64#64 = true := by
      simp [BitVec.ult, hn_toNat, hn_lt]
    by_cases hl0 : len = 0#64
    · subst hl0
      sym =>
        fsteps_nogrp
        tactic => left; exact ⟨rfl, Or.inr (Or.inl rfl), hm_fail⟩
    · have hload_mh : loadVal m i64 mh = some (BitVec.ofNat 64 st.regs.length) :=
        loadVal_cell64 (mar_load_mh hm1)
      have huge_f : BitVec.ule (64 : BitVec 64) (BitVec.ofNat 64 st.regs.length) = false := by
        simp [BitVec.ule, hn_toNat]; omega
      have hlen_beq : decide (len = (0 : BitVec 64)) = false := decide_eq_false hl0
      by_cases hovf : 2 ^ 64 ≤ base.toNat + len.toNat
      · have hsub_gt : BitVec.ult (0xFFFFFFFFFFFFFFFF#64 - len) base = true := by
          unfold BitVec.ult
          have hsub : (0xFFFFFFFFFFFFFFFF#64 - len).toNat = 2 ^ 64 - 1 - len.toNat := by
            rw [BitVec.toNat_sub_of_le (by
              rw [BitVec.le_def,
                show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
              have := len.isLt; omega)]
            rw [show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
          rw [hsub]; simp; omega
        refine ⟨BitVec.ofNat 64 st.regs.length, hload_mh, ?_⟩
        dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, lift2]
        refine ⟨fun h => by rw [huge_f] at h; exact Bool.noConfusion h, fun _ => ?_⟩
        refine ⟨fun h => by rw [hlen_beq] at h; exact Bool.noConfusion h, fun _ => ?_⟩
        refine ⟨fun _ => hQ 0#64 m (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hovf)), hm_fail⟩),
          fun h => by
            have h1 : BitVec.ult (0xFFFFFFFFFFFFFFFF#64 - len) base = false := h
            rw [hsub_gt] at h1; exact Bool.noConfusion h1⟩
      · have hfit64 : base.toNat + len.toNat < 2 ^ 64 := Nat.lt_of_not_le hovf
        have hend_toNat : (base + len).toNat = base.toNat + len.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt hfit64]
        have hsub_le : BitVec.ult (0xFFFFFFFFFFFFFFFF#64 - len) base = false := by
          unfold BitVec.ult
          have hsub : (0xFFFFFFFFFFFFFFFF#64 - len).toNat = 2 ^ 64 - 1 - len.toNat := by
            rw [BitVec.toNat_sub_of_le (by
              rw [BitVec.le_def,
                show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
              have := len.isLt; omega)]
            rw [show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
          rw [hsub]; simp; omega
        refine ⟨BitVec.ofNat 64 st.regs.length, hload_mh, ?_⟩
        simp only [wp_let_cmp_eq, wp_let_sub_eq, wp_let_add_eq, wp_jnz, wp_ret,
          vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
          evalBits_uge_eq, evalBits_eq_beq, evalBits_ugt_eq, liftCmp, lift2, cast_eq]
        refine ⟨fun h => by rw [huge_f] at h; exact Bool.noConfusion h, fun _ => ?_⟩
        refine ⟨fun h => by simp [hl0] at h, fun _ => ?_⟩
        refine ⟨fun h => by
            have h1 : BitVec.ult (0xFFFFFFFFFFFFFFFF#64 - len) base = true := h
            rw [hsub_le] at h1; exact Bool.noConfusion h1,
          fun _ => ?_⟩
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ()))
          (fun i => st.regs.length - i.toNat)
          (fun i => i.toNat ≤ st.regs.length ∧
            ∀ k (hk : k < st.regs.length), k < i.toNat →
              DisjointInterval base len.toNat (st.regs[k]'hk).base (st.regs[k]'hk).cap)
          (fun _ => emp) (fun m' => m' = m) ?_ ?_
        · intro _L hL
          dsimp only [wp, vals, Arg.val]
          exact hL 0#64 m ⟨Nat.zero_le _, fun _ _ hk => by simp at hk⟩ (by rw [emp_sep])
        · intro _L i m2 ⟨hi_le, hprev⟩ hm2 ih
          rw [emp_sep] at hm2; subst m2
          dsimp only [Blocks.get]
          by_cases hilt : i.toNat < st.regs.length
          · have hult : i.ult (BitVec.ofNat 64 st.regs.length) = true := by
              simp [BitVec.ult, hn_toNat, hilt]
            have hri := hwf.2.2.2.2.2.2.2 i.toNat hilt
            have hbi : st.bases.getD i.toNat 0#64 = (st.regs[i.toNat]'hilt).base := hri.2.2.1
            have hei : st.ends.getD i.toNat 0#64 =
                (st.regs[i.toNat]'hilt).base + BitVec.ofNat 64 (st.regs[i.toNat]'hilt).cap :=
              hri.2.2.2
            have hei_toNat : (st.ends.getD i.toNat 0#64).toNat =
                (st.regs[i.toNat]'hilt).base.toNat + (st.regs[i.toNat]'hilt).cap := by
              rw [hei]; exact bv64_add_cap_toNat hri.1.2.2.2.1
            have hblen : i.toNat < st.bases.length := by
              have := hwf.2.2.1; unfold mheapMaxRegions at this; omega
            have helen : i.toNat < st.ends.length := by
              have := hwf.2.2.2.1; unfold mheapMaxRegions at this; omega
            have himul : (i * 8#64).toNat / 8 = i.toNat := bv64_mul8_div8_of_lt (by omega)
            have hbi_get : st.bases[(i * 8#64).toNat / 8]'(by rw [himul]; exact hblen) =
                (st.regs[i.toNat]'hilt).base := by
              simp only [himul]; rw [← hbi, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hblen]; rfl
            have hei_get : st.ends[(i * 8#64).toNat / 8]'(by rw [himul]; exact helen) =
                st.ends.getD i.toNat 0#64 := by
              simp only [himul]; rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem helen]; rfl
            have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 :=
              bv64_add1_of_lt64 i (by omega)
            by_cases hovlp : base.toNat < (st.regs[i.toNat]'hilt).base.toNat +
                (st.regs[i.toNat]'hilt).cap ∧
                (st.regs[i.toNat]'hilt).base.toNat < base.toNat + len.toNat
            · have hlt1 : base.ult (st.ends[(i * 8#64).toNat / 8]'(by
                  rw [himul]; exact helen)) = true := by
                rw [hei_get]; unfold BitVec.ult; rw [hei_toNat]; simp [hovlp.1]
              have hlt2 : (st.bases[(i * 8#64).toNat / 8]'(by
                  rw [himul]; exact hblen)).ult (base + len) = true := by
                rw [hbi_get]; unfold BitVec.ult; rw [hend_toNat]; simp [hovlp.2]
              sym =>
                fsteps
                tactic =>
                  left
                  refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨st.regs[i.toNat]'hilt, List.getElem_mem hilt, ?_⟩))), hm_fail⟩
                  unfold DisjointInterval; omega
            · have hdisj_i : DisjointInterval base len.toNat (st.regs[i.toNat]'hilt).base
                  (st.regs[i.toNat]'hilt).cap := by
                unfold DisjointInterval; omega
              by_cases hlt1 : base.toNat < (st.regs[i.toNat]'hilt).base.toNat +
                  (st.regs[i.toNat]'hilt).cap
              · have h1t : base.ult (st.ends[(i * 8#64).toNat / 8]'(by
                    rw [himul]; exact helen)) = true := by
                  rw [hei_get]; unfold BitVec.ult; rw [hei_toNat]; simp [hlt1]
                have h2f : (st.bases[(i * 8#64).toNat / 8]'(by
                    rw [himul]; exact hblen)).ult (base + len) = false := by
                  rw [hbi_get]; unfold BitVec.ult; rw [hend_toNat]; simp; omega
                sym =>
                  fsteps
                  · tactic => omega
                  · tactic =>
                      refine ⟨by omega, fun k hk hki_lt => ?_⟩
                      rw [hi1] at hki_lt
                      by_cases hki : k = i.toNat
                      · subst hki; exact hdisj_i
                      · exact hprev k hk (by omega)
                  · tactic => rw [emp_sep]
              · have h1f : base.ult (st.ends[(i * 8#64).toNat / 8]'(by
                    rw [himul]; exact helen)) = false := by
                  rw [hei_get]; unfold BitVec.ult; rw [hei_toNat]; simp; omega
                sym =>
                  fsteps
                  · tactic => omega
                  · tactic =>
                      refine ⟨by omega, fun k hk hki_lt => ?_⟩
                      rw [hi1] at hki_lt
                      by_cases hki : k = i.toNat
                      · subst hki; exact hdisj_i
                      · exact hprev k hk (by omega)
                  · tactic => rw [emp_sep]
          · have hi_eq : i.toNat = st.regs.length := by omega
            have hult : i.ult (BitVec.ofNat 64 st.regs.length) = false := by
              simp [BitVec.ult, hn_toNat, hi_eq]
            have hall_disj : ∀ k (hk : k < st.regs.length),
                DisjointInterval base len.toNat (st.regs[k]'hk).base (st.regs[k]'hk).cap :=
              fun k hk => hprev k hk (by omega)
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hHeapInit; dsimp only [vals, Arg.val]
                refine ⟨cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
                  cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
                  array64 (mh + 16#64) st.heaps ⋆
                  array64 (mh + 528#64) st.bases ⋆
                  array64 (mh + 1040#64) st.ends ⋆
                  regionsMem st.regs ⋆ R,
                  mar_init_pre hm1, ?_⟩
                intro h m3 hres
                rcases hres with ⟨rfl, hbad, hm3⟩ |
                    ⟨hst, hnz, hheq, hal, hfit', hmin, hst_wf, hst_live, _, hm3⟩
                · sym =>
                    fsteps_nogrp
                    tactic =>
                      left
                      refine ⟨rfl, ?_, ?_⟩
                      · rcases hbad with h1 | h2
                        · exact Or.inr (Or.inr (Or.inl h1))
                        · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
                      · refine pack_mheapInv2 hwf rfl rfl ?_
                        unfold mheapMem; exact mar_init_fail hm3
                · have hawf : AllocWf hst h base len.toNat := allocWf_of_empty hst_wf hst_live
                  have hm3_inv : (AllocHeapInv h base len.toNat AllocMap.empty ⋆
                      cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
                      cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
                      array64 (mh + 16#64) st.heaps ⋆
                      array64 (mh + 528#64) st.bases ⋆
                      array64 (mh + 1040#64) st.ends ⋆
                      regionsMem st.regs ⋆ R) m3 :=
                    sep_cast
                      (sep_mono (P' := AllocHeapInv h base len.toNat AllocMap.empty)
                        (fun _ hx => ⟨hst, hawf, hst_live, hx⟩) hm3)
                      (by ac_rfl)
                  have hhl_lt : st.regs.length < st.heaps.length := by
                    have := hwf.2.1; unfold mheapMaxRegions at this; omega
                  have hbl_lt : st.regs.length < st.bases.length := by
                    have := hwf.2.2.1; unfold mheapMaxRegions at this; omega
                  have hel_lt : st.regs.length < st.ends.length := by
                    have := hwf.2.2.2.1; unfold mheapMaxRegions at this; omega
                  have hnmul : (BitVec.ofNat 64 st.regs.length * 8#64).toNat / 8 =
                      st.regs.length := by
                    simpa [hn_toNat] using
                      bv64_mul8_div8_of_lt (x := BitVec.ofNat 64 st.regs.length) (by omega)
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      rename_i hm4
                      right
                      refine ⟨rfl, hn_lt, hfit', hmin, hheq ▸ hnz, hheq ▸ hal, ?_⟩
                      have ⟨hwf', hml'⟩ := add_region_post_wf hwf hn_lt hnz hheq hal hfit' hmin
                        hall_disj
                      let rNew : RegionEntry :=
                        { h := h, base := base, cap := len.toNat, live := AllocMap.empty }
                      let st' : MultiHeapState :=
                        { active := st.regs.length
                          heaps := st.heaps.set st.regs.length h
                          bases := st.bases.set st.regs.length base
                          ends := st.ends.set st.regs.length (base + len)
                          regs := st.regs ++ [rNew] }
                      have hregs_eq' : st'.regs = st.regs ++
                          [{ h := base + BitVec.ofNat 64 (initPad base), base := base,
                             cap := len.toNat, live := AllocMap.empty }] := by
                        simp only [st', rNew, hheq]
                      refine pack_mheapInv hwf' hregs_eq' (by rw [← hregs_eq']; exact hml') ?_
                      unfold mheapMem
                      have hlen' : st'.regs.length = st.regs.length + 1 := by simp [st']
                      rw [hlen',
                        show BitVec.ofNat 64 (st.regs.length + 1) =
                          BitVec.ofNat 64 st.regs.length + 1#64 from by
                            apply BitVec.eq_of_toNat_eq
                            rw [BitVec.toNat_add, BitVec.toNat_ofNat, hn_toNat,
                              show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]]
                      dsimp only [st']
                      rw [regionsMem_append_singleton]
                      dsimp only [rNew]
                      framecalc using hm4

end

end LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
