/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Lib.AllocCompat
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.L1Helpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtAccessors
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_clo_under` (`Runtime.Proofs.Rt.lcnf_clo_under`)

Proves `lcnf_clo_under_wp` for `lcnf_clo_under.body` against `lcnfCloUnderSpec`
(`Γ`-parametric over `hAlloc` and `hFree`, `framecalc.check true`, `0` legacy or hub imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
open scoped LeanQbe.T.FC

/-! ## 1. Closure Increment & Capture-Region Helpers -/

private theorem zip_mem_elim {α β : Type _} {xs : List α} {ys : List β}
    (hlen : ys.length = xs.length) {p : α × β} (hp : p ∈ xs.zip ys) :
    ∃ k : Nat, ∃ hk : k < xs.length, ∃ _ : k < ys.length, p = (xs[k], ys[k]) := by
  rw [List.mem_iff_getElem] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  have hk1 : k < xs.length := by rw [List.length_zip, hlen, Nat.min_self] at hk; exact hk
  exact ⟨k, hk1, by omega, by simp [List.getElem_zip]⟩

private theorem zip_mem_pair {α β : Type _} {xs : List α} {ys : List β}
    (hlen : ys.length = xs.length) {k : Nat} (hk : k < xs.length) (hk2 : k < ys.length) :
    (xs[k], ys[k]) ∈ xs.zip ys := by
  rw [List.mem_iff_getElem]
  exact ⟨k, by rw [List.length_zip, hlen, Nat.min_self]; exact hk, by simp [List.getElem_zip]⟩

private theorem cloUnderIncRel_init {objs : List LcnfObj}
    (hWf : ∀ obj ∈ objs, obj.Wf) (hCl : lcnfHeapClosed objs) : CloUnderIncRel [] objs objs := by
  refine ⟨rfl, hCl, ?_⟩
  intro p hp
  obtain ⟨k, hk, _, hpeq⟩ := zip_mem_elim rfl hp
  rw [hpeq]; dsimp only
  have hw := hWf objs[k] (List.getElem_mem hk)
  refine ⟨hw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  by_cases h0 : objs[k].rc = 0#32
  · exact Or.inl ⟨h0, h0⟩
  · exact Or.inr ⟨objWf_rc_pos hw h0, by simp⟩

private theorem cloUnderIncRel_step_skip {pref : List (BitVec 64)} {p : BitVec 64}
    {objs curObjs : List LcnfObj} (hrel : CloUnderIncRel pref objs curObjs)
    (hp : p &&& 1#64 ≠ 0#64) : CloUnderIncRel (pref ++ [p]) objs curObjs := by
  rcases hrel with ⟨hlen, hCl, hforall⟩
  refine ⟨hlen, hCl, ?_⟩
  intro pr hpr
  obtain ⟨k, hk, hk_cur, hpeq⟩ := zip_mem_elim hlen hpr
  rw [hpeq]; dsimp only
  obtain ⟨hw, ha, hrest⟩ := hforall (objs[k], curObjs[k]) (zip_mem_pair hlen hk hk_cur)
  have hne : objs[k].addr ≠ p := fun heq => by
    have h0 := objWf_addr_even hw
    rw [ha, heq] at h0
    exact hp h0
  have hcnt : [p].count objs[k].addr = 0 := by simp [Ne.symm hne]
  exact ⟨hw, ha, by simpa [List.count_append, hcnt] using hrest⟩

private theorem cloUnderIncRel_row_keep {pref : List (BitVec 64)} {p : BitVec 64}
    {o1 o2 : LcnfObj} (hne : o1.addr ≠ p)
    (hrow : o2.Wf ∧ o2.addr = o1.addr ∧ o2.csSz = o1.csSz ∧ o2.other = o1.other ∧
      o2.tag = o1.tag ∧ o2.funId = o1.funId ∧ o2.arity = o1.arity ∧ o2.cap = o1.cap ∧
      o2.arrSize = o1.arrSize ∧ o2.strLen = o1.strLen ∧ o2.fields = o1.fields ∧
      o2.scalarData = o1.scalarData ∧ o2.limbs = o1.limbs ∧ ((o1.rc = 0#32 ∧ o2.rc = 0#32) ∨
      (0 < o1.rc.toInt ∧ o2.rc.toInt = o1.rc.toInt + (pref.count o1.addr : Int)))) :
    o2.Wf ∧ o2.addr = o1.addr ∧ o2.csSz = o1.csSz ∧ o2.other = o1.other ∧
      o2.tag = o1.tag ∧ o2.funId = o1.funId ∧ o2.arity = o1.arity ∧ o2.cap = o1.cap ∧
      o2.arrSize = o1.arrSize ∧ o2.strLen = o1.strLen ∧ o2.fields = o1.fields ∧
      o2.scalarData = o1.scalarData ∧ o2.limbs = o1.limbs ∧ ((o1.rc = 0#32 ∧ o2.rc = 0#32) ∨
      (0 < o1.rc.toInt ∧ o2.rc.toInt = o1.rc.toInt + ((pref ++ [p]).count o1.addr : Int))) := by
  obtain ⟨hw, ha, hrest⟩ := hrow
  have hcnt : [p].count o1.addr = 0 := by simp [Ne.symm hne]
  exact ⟨hw, ha, by simpa [List.count_append, hcnt] using hrest⟩

private theorem cloUnderIncRel_step_zero {pref : List (BitVec 64)} {p : BitVec 64}
    {objs curObjs : List LcnfObj} {idx : Nat}
    (hrel : CloUnderIncRel pref objs curObjs) (hidx : idx < curObjs.length)
    (haddr : curObjs[idx].addr = p) (hrc0 : curObjs[idx].rc = 0#32)
    (huniq : ∀ j (hj : j < curObjs.length), j ≠ idx → curObjs[j].addr ≠ p) :
    CloUnderIncRel (pref ++ [p]) objs curObjs := by
  rcases hrel with ⟨hlen, hCl, hforall⟩
  refine ⟨hlen, hCl, fun pr hpr => ?_⟩
  obtain ⟨k, hk, hk_cur, hpeq⟩ := zip_mem_elim hlen hpr
  rw [hpeq]; dsimp only
  have hrow := hforall (objs[k], curObjs[k]) (zip_mem_pair hlen hk hk_cur)
  dsimp only at hrow
  by_cases hki : k = idx
  · subst hki
    rcases hrow with ⟨hw, ha, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, hrc⟩
    refine ⟨hw, ha, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, ?_⟩
    rcases hrc with ⟨hz1, _⟩ | ⟨_, heq⟩
    · exact Or.inl ⟨hz1, hrc0⟩
    · exfalso
      have hzNat : curObjs[k].rc.toInt = 0 := by rw [hrc0]; decide
      rw [hzNat] at heq; omega
  · exact cloUnderIncRel_row_keep (by rw [← hrow.2.1]; exact huniq k hk_cur hki) hrow

private theorem cloUnderIncRel_step_pos {pref : List (BitVec 64)} {p : BitVec 64}
    {objs curObjs : List LcnfObj} {idx : Nat}
    (hrel : CloUnderIncRel pref objs curObjs) (hidx : idx < curObjs.length)
    (haddr : curObjs[idx].addr = p) (hrcNz : curObjs[idx].rc ≠ 0#32)
    (hbound : curObjs[idx].rc.toInt < 2147483647)
    (huniq : ∀ j (hj : j < curObjs.length), j ≠ idx → curObjs[j].addr ≠ p) :
    CloUnderIncRel (pref ++ [p]) objs
      (curObjs.set idx (curObjs[idx].withRc (curObjs[idx].rc + 1#32))) := by
  rcases hrel with ⟨hlen, hCl, hforall⟩
  have hlen' : (curObjs.set idx (curObjs[idx].withRc (curObjs[idx].rc + 1#32))).length =
      objs.length := by simp [hlen]
  refine ⟨hlen', lcnfHeapClosed_set_withRc hCl hidx _, fun pr hpr => ?_⟩
  obtain ⟨k, hk, hk_cur', hpeq⟩ := zip_mem_elim hlen' hpr
  rw [hpeq]; dsimp only
  have hk_cur : k < curObjs.length := by omega
  have hrow := hforall (objs[k], curObjs[k]) (zip_mem_pair hlen hk hk_cur)
  dsimp only at hrow
  by_cases hki : k = idx
  · subst hki
    obtain ⟨hw, ha, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, hrc⟩ := hrow
    simp only [List.getElem_set_self]
    have hnn := hw.2.2.1
    have hrc_toNat : curObjs[k].rc.toNat < 2147483647 := by
      rw [BitVec.toInt_eq_toNat_cond] at hnn hbound
      split at hbound <;> omega
    have hinc_toInt : (curObjs[k].rc + 1#32).toInt = curObjs[k].rc.toInt + 1 := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        show (curObjs[k].rc + 1#32).toNat = curObjs[k].rc.toNat + 1 by wnf_omega]
      split <;> split <;> omega
    refine ⟨lcnfObjWf_withRc hw (by rw [hinc_toInt]; omega), ha, f1, f2, f3, f4, f5, f6,
      f7, f8, f9, f10, f11, ?_⟩
    rcases hrc with ⟨_, hz2⟩ | ⟨hpos, heq⟩
    · exact absurd hz2 hrcNz
    · right; refine ⟨hpos, ?_⟩
      have hcnt : [p].count objs[k].addr = 1 := by simp [← ha, haddr]
      simp only [LcnfObj.withRc]
      rw [hinc_toInt, heq, List.count_append, hcnt]
      omega
  · rw [List.getElem_set_ne (Ne.symm hki) hk_cur']
    exact cloUnderIncRel_row_keep (by rw [← hrow.2.1]; exact huniq k hk_cur hki) hrow

private theorem split_clo_region {c : BitVec 64} {nfix k : Nat}
    (hb : 24 + 8 * (nfix + k) ≤ 2 ^ 64) {m : Mem 64} (hr : region c (24 + 8 * (nfix + k)) m) :
    ∃ (v0 v8 v16 : BitVec 64) (dst : List (BitVec 64)), dst.length = nfix ∧
      (cell64 c v0 ⋆ cell64 (c + 8#64) v8 ⋆ cell64 (c + 16#64) v16 ⋆ array64 (c + 24#64) dst ⋆
        region (c + BitVec.ofNat 64 (24 + 8 * nfix)) (8 * k)) m := by
  have h1 : (region (c + 24#64) (8 * nfix) ⋆
      (region c 24 ⋆ region (c + BitVec.ofNat 64 (24 + 8 * nfix)) (8 * k))) m := by framecalc
  obtain ⟨dst, h2⟩ := sep_ex_l.mp (sep_mono (fun _ => region_to_array64 nfix (by omega)) h1)
  obtain ⟨hlen, h3⟩ := sep_pure_l.mp h2
  have h4 : ∃ v0 v8 v16, (cell64 c v0 ⋆ cell64 (c + 8#64) v8 ⋆ cell64 (c + 16#64) v16 ⋆
      array64 (c + 24#64) dst ⋆ region (c + BitVec.ofNat 64 (24 + 8 * nfix)) (8 * k)) m := by
    framecalc using h3
  rcases h4 with ⟨v0, v8, v16, h4⟩
  exact ⟨v0, v8, v16, dst, hlen, h4⟩

private theorem cloMetaWord_arity (a n : Nat) (ha : a < 65536) :
    cloMetaWord a n &&& 65535#64 = BitVec.ofNat 64 a := by
  unfold cloMetaWord
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show (65535#64).toNat = 2 ^ 16 - 1 from rfl, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hi : i < 16
  · simp [hi, Nat.testBit_shiftLeft, show ¬ 16 ≤ i by omega, show i < 64 by omega]
  · have ha0 : a.testBit i = false := Nat.testBit_lt_two_pow
      (show a < 2 ^ i from Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (n := 2) (by decide)
          (by omega : 16 ≤ i)))
    simp [hi, ha0]

private theorem fc_cloMeta_arity (fc : LcnfObj) (ha : fc.arity < 65536) :
    fc.cloMeta &&& 65535#64 = BitVec.ofNat 64 fc.arity :=
  cloMetaWord_arity fc.arity fc.fields.length ha

private theorem fc_cloMeta_nfix (fc : LcnfObj) (ha : fc.arity < 65536)
    (hn : fc.fields.length < 65536) :
    (fc.cloMeta >>> 16) &&& 65535#64 = BitVec.ofNat 64 fc.fields.length :=
  cloMetaWord_nfix fc.arity fc.fields.length ha hn

private theorem list_count_take_lt {α : Type _} [BEq α] [LawfulBEq α]
    (xs : List α) {i : Nat} (hi : i < xs.length) :
    (xs.take i).count xs[i] + 1 ≤ xs.count xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.count_cons]
      have ih' := ih (by simp at hi; omega)
      cases x == xs[i]'(by simp at hi; omega) <;> simp <;> omega

private theorem clo_take_eq_of_take_eq {α : Type _} {a b : List α} {n : Nat}
    (ha : a.length = n) (hb : b.length = n) (ht : a.take n = b.take n) : a = b := by
  rwa [List.take_of_length_le (Nat.le_of_eq ha), List.take_of_length_le (Nat.le_of_eq hb)] at ht

private theorem list_take_set_succ {α : Type _} {dst src : List α} {i : Nat}
    (hi : i < dst.length) (hs : i < src.length) (ht : dst.take i = src.take i) :
    (dst.set i src[i]).take (i + 1) = src.take (i + 1) := by
  rw [list_take_set_append dst hi src[i], ht, List.take_append_getElem hs]

private theorem lcnfObjMem_clo_eq (fc : LcnfObj) (ht : fc.tag = closureTag) :
    lcnfObjMem fc =
      (cell64 fc.addr fc.header ⋆ cell64 (fc.addr + 8#64) fc.funId ⋆
      cell64 (fc.addr + 16#64) fc.cloMeta ⋆ array64 (fc.addr + 24#64) fc.fields ⋆
      region (fc.addr + BitVec.ofNat 64 (24 + 8 * fc.fields.length))
        (fc.csSz - (24 + 8 * fc.fields.length))) := by
  unfold lcnfObjMem; rw [ite_eq_left ht]

private def cloNewObjMem (c : BitVec 64) (fc : LcnfObj) (sz k : Nat)
    (extra : List (BitVec 64)) : Mem 64 → Prop :=
  cell64 c (1#64 ||| BitVec.ofNat 64 sz <<< 32 ||| BitVec.ofNat 64 closureTag <<< 56) ⋆
  cell64 (c + 8#64) fc.funId ⋆ cell64 (c + 16#64) (cloMetaWord fc.arity (extra.length + k)) ⋆
  array64 (c + 24#64) extra ⋆ region (c + BitVec.ofNat 64 (24 + 8 * extra.length)) (8 * k)

/-! ## 2. `lcnf_clo_under_wp` -/

private theorem clo_sep_alloc_pack (A B C D : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D) = (A ⋆ (B ⋆ C ⋆ D)) := by sep_perm

private theorem clo_sep_m1_split {c f : BitVec 64} {sz : Nat} {fc : LcnfObj}
    {F_tail : Mem 64 → Prop} {st' : RtC0State} {rt : BitVec 64} {objs : List LcnfObj}
    {R : Mem 64 → Prop} {m1 : Mem 64} (hfcAddr : fc.addr = f) (hfcTag : fc.tag = closureTag)
    (hm1 : ((rtC0Inv rt st' ⋆ region c sz) ⋆ (lcnfObjMem fc ⋆ lcnfHeap objs ⋆ R)) m1)
    (hF : F_tail = (cell64 f fc.header ⋆ cell64 (f + 16#64) fc.cloMeta ⋆
      array64 (f + 24#64) fc.fields ⋆
      region (f + BitVec.ofNat 64 (24 + 8 * fc.fields.length))
        (fc.csSz - (24 + 8 * fc.fields.length)) ⋆
      rtC0Inv rt st' ⋆ lcnfHeap objs ⋆ R)) :
    (region c sz ⋆ (cell64 (f + 8#64) fc.funId ⋆ F_tail)) m1 := by
  subst hF; rw [lcnfObjMem_clo_eq fc hfcTag, hfcAddr] at hm1; framecalc using hm1

private theorem clo_sep_m1_prime (A B C D E F G : Mem 64 → Prop) :
    ((A ⋆ B ⋆ C ⋆ E ⋆ F) ⋆ (D ⋆ G)) = (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G) := by sep_perm

private theorem clo_sep_m4_repack {c f cHdr cMeta : BitVec 64} {k : Nat} {fc : LcnfObj}
    {dst : List (BitVec 64)} {F_tail F_L1 : Mem 64 → Prop} {rt : BitVec 64} {st' : RtC0State}
    {objs : List LcnfObj} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hFt : F_tail = (cell64 f fc.header ⋆ cell64 (f + 16#64) fc.cloMeta ⋆
      array64 (f + 24#64) fc.fields ⋆
      region (f + BitVec.ofNat 64 (24 + 8 * fc.fields.length))
        (fc.csSz - (24 + 8 * fc.fields.length)) ⋆
      rtC0Inv rt st' ⋆ lcnfHeap objs ⋆ R))
    (hF1 : F_L1 = (cell64 c cHdr ⋆ cell64 (c + 8#64) fc.funId ⋆ cell64 (c + 16#64) cMeta ⋆
      region (c + BitVec.ofNat 64 (24 + 8 * fc.fields.length)) (8 * k) ⋆
      cell64 f fc.header ⋆ cell64 (f + 8#64) fc.funId ⋆ cell64 (f + 16#64) fc.cloMeta ⋆
      region (f + BitVec.ofNat 64 (24 + 8 * fc.fields.length))
        (fc.csSz - (24 + 8 * fc.fields.length)) ⋆
      rtC0Inv rt st' ⋆ lcnfHeap objs ⋆ R))
    (hm : (cell64 c cHdr ⋆ (cell64 (c + 8#64) fc.funId ⋆ (cell64 (c + 16#64) cMeta ⋆
      (cell64 (f + 8#64) fc.funId ⋆ (array64 (c + 24#64) dst ⋆
      (region (c + BitVec.ofNat 64 (24 + 8 * fc.fields.length)) (8 * k) ⋆ F_tail)))))) m4) :
    (array64 (c + 24#64) dst ⋆ array64 (f + 24#64) fc.fields ⋆ F_L1) m4 := by
  subst hFt hF1; fperm hm

private theorem clo_sep_copy_next (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (A ⋆ B ⋆ C) :=
  (sep_assoc A B C).symm

private theorem clo_sep_swap_pair (A B C : Mem 64 → Prop) : (B ⋆ (A ⋆ C)) = (A ⋆ B ⋆ C) := by
  sep_perm

private theorem clo_sep_swap_paren (A B C : Mem 64 → Prop) : (B ⋆ (A ⋆ C)) = (A ⋆ (B ⋆ C)) := by
  sep_perm

private theorem clo_sep_L1_to_pack {c f cHdr cMeta : BitVec 64} {sz k : Nat} {fc : LcnfObj}
    {F_L1 C_mem : Mem 64 → Prop} {rt : BitVec 64} {st' : RtC0State}
    {objs : List LcnfObj} {R : Mem 64 → Prop} {mL1 : Mem 64}
    (hfcAddr : fc.addr = f) (hfcTag : fc.tag = closureTag)
    (hcHdr : cHdr = (1#64 ||| BitVec.ofNat 64 sz <<< 32 ||| BitVec.ofNat 64 closureTag <<< 56))
    (hcMeta : cMeta = cloMetaWord fc.arity (fc.fields.length + k))
    (hF1 : F_L1 = (cell64 c cHdr ⋆ cell64 (c + 8#64) fc.funId ⋆ cell64 (c + 16#64) cMeta ⋆
      region (c + BitVec.ofNat 64 (24 + 8 * fc.fields.length)) (8 * k) ⋆
      cell64 f fc.header ⋆ cell64 (f + 8#64) fc.funId ⋆ cell64 (f + 16#64) fc.cloMeta ⋆
      region (f + BitVec.ofNat 64 (24 + 8 * fc.fields.length))
        (fc.csSz - (24 + 8 * fc.fields.length)) ⋆
      rtC0Inv rt st' ⋆ lcnfHeap objs ⋆ R))
    (hC : C_mem = cloNewObjMem c fc sz k fc.fields)
    (hm : (array64 (c + 24#64) fc.fields ⋆ array64 (f + 24#64) fc.fields ⋆ F_L1) mL1) :
    (rtC0Inv rt st' ⋆ lcnfObjMem fc ⋆ C_mem ⋆ lcnfHeap objs ⋆ R) mL1 := by
  subst hF1 hC hcHdr hcMeta
  dsimp only [cloNewObjMem]
  rw [lcnfObjMem_clo_eq fc hfcTag, hfcAddr]
  framecalc using hm

private theorem clo_sep_pull_fc (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) = (B ⋆ (A ⋆ C ⋆ D ⋆ E)) := by sep_perm

private theorem clo_sep_free_pack (F R1 C H R : Mem 64 → Prop) :
    (F ⋆ (R1 ⋆ C ⋆ H ⋆ R)) = (R1 ⋆ F ⋆ ((C ⋆ H) ⋆ R)) := by sep_perm

private theorem clo_sep_L3_init (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) = (D ⋆ (B ⋆ (A ⋆ C ⋆ E))) := by sep_perm

private theorem clo_sep_dec_zero {c : BitVec 64} {sz k : Nat} {fc : LcnfObj}
    {curObjs : List LcnfObj} {F_L3 C_mem : Mem 64 → Prop} {rt : BitVec 64} {st' : RtC0State}
    {R : Mem 64 → Prop} {mL3 : Mem 64}
    (hF3 : F_L3 = (rtC0Inv rt st' ⋆ C_mem ⋆ R))
    (hC : C_mem = cloNewObjMem c fc sz k fc.fields)
    (hm : (lcnfHeap curObjs ⋆ (lcnfObjMem fc ⋆ F_L3)) mL3) :
    (rtC0Inv rt st' ⋆
      cell64 c (1#64 ||| BitVec.ofNat 64 sz <<< 32 ||| BitVec.ofNat 64 closureTag <<< 56) ⋆
      cell64 (c + 8#64) fc.funId ⋆
      cell64 (c + 16#64) (cloMetaWord fc.arity (fc.fields.length + k)) ⋆
      array64 (c + 24#64) fc.fields ⋆
      region (c + BitVec.ofNat 64 (24 + 8 * fc.fields.length)) (8 * k) ⋆
      lcnfObjMem fc ⋆ lcnfHeap curObjs ⋆ R) mL3 := by
  subst hF3 hC; dsimp only [cloNewObjMem] at hm; framecalc using hm

private theorem clo_sep_dec_pos {c : BitVec 64} {sz k : Nat} {fc fc' : LcnfObj}
    {curObjs : List LcnfObj} {F_L3 C_mem : Mem 64 → Prop} {rt : BitVec 64} {st' : RtC0State}
    {R : Mem 64 → Prop} {mL3' : Mem 64}
    (hF3 : F_L3 = (rtC0Inv rt st' ⋆ C_mem ⋆ R))
    (hC : C_mem = cloNewObjMem c fc sz k fc.fields)
    (hm : (lcnfObjMem fc' ⋆ (lcnfHeap curObjs ⋆ F_L3)) mL3') :
    (rtC0Inv rt st' ⋆
      cell64 c (1#64 ||| BitVec.ofNat 64 sz <<< 32 ||| BitVec.ofNat 64 closureTag <<< 56) ⋆
      cell64 (c + 8#64) fc.funId ⋆
      cell64 (c + 16#64) (cloMetaWord fc.arity (fc.fields.length + k)) ⋆
      array64 (c + 24#64) fc.fields ⋆
      region (c + BitVec.ofNat 64 (24 + 8 * fc.fields.length)) (8 * k) ⋆
      lcnfObjMem fc' ⋆ lcnfHeap curObjs ⋆ R) mL3' := by
  subst hF3 hC; dsimp only [cloNewObjMem] at hm; framecalc using hm

private theorem clo_sz_toNat {sz : Nat} (h : sz < 65536) :
    (BitVec.ofNat 64 sz).toNat = sz :=
  Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

private theorem clo_align8_eq {sz : Nat} (h8 : sz % 8 = 0) : align8 sz = sz := by
  unfold align8; omega

private theorem clo_bv_add1_eq (i : Nat) :
    BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) :=
  RtCommon.u64_ofNat_add1 i

private theorem clo_mul8_div8 {i : Nat} (hi : i < 65536) :
    (8#64 * BitVec.ofNat 64 i).toNat / 8 = i := by
  rw [BitVec.mul_comm]; exact (RtCommon.u64_mul8_div8 (by wnf_omega)).trans (by wnf_omega)

private theorem clo_rc_eq_one_of_nat1 {rc : BitVec 32} (h : BitVec.ofNat 64 rc.toNat = 1#64) :
    rc = 1#32 := by
  wnf_omega

private theorem clo_rc_eq_zero_of_nat0 {rc : BitVec 32} (h : BitVec.ofNat 64 rc.toNat = 0#64) :
    rc = 0#32 := by
  wnf_omega

private theorem clo_rc_eq_zero_of_ne1_not_gt1 {rc : BitVec 32}
    (h1 : ¬BitVec.ofNat 64 rc.toNat = 1#64)
    (hlt : ¬(1#64 : BitVec 64).toNat % 2 ^ 64 < rc.toNat % 2 ^ 64) : rc = 0#32 := by
  wnf_omega

private theorem clo_even_not_odd {f : BitVec 64} (hal : f.toNat % 8 = 0) :
    ¬(f &&& 1#64 ≠ 0#64) := fun h => h
  (BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_and, BitVec.toNat_zero,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]; omega))

private theorem clo_gt1_of_lt {rc : BitVec 32}
    (hlt : (1#64 : BitVec 64).toNat % 2 ^ 64 < rc.toNat % 2 ^ 64) : 1 < rc.toNat := by
  have hlt64 : rc.toNat < 2 ^ 64 := Nat.lt_trans rc.isLt (by decide)
  rwa [Nat.mod_eq_of_lt hlt64] at hlt

private theorem clo_rc_bound_lt {rc : BitVec 32} (hnn : 0 ≤ rc.toInt) (hb : rc.toInt < 2147483647) :
    rc.toNat < 2147483647 := by
  rw [BitVec.toInt_eq_toNat_cond] at hnn hb
  split at hb <;> omega

private theorem clo_rc_sum_lt {r0 r1 : Int} {c1 c2 : Nat}
    (hsum : r1 = r0 + (c1 : Int)) (hle : c1 + 1 ≤ c2) (hb : r0 + (c2 : Int) < 2147483648) :
    r1 < 2147483647 := by
  omega

section
attribute [local framecalc] lcnfObjMem_clo_eq

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_clo_under`. -/
public theorem lcnf_clo_under_wp (Γ : Env)
    (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocSpec)
    (hFree : Γ.Has "lcnf_free_obj" lcnfFreeObjSpec) :
    ∀ (xs : Tup Val lcnf_clo_under.as) (m : Mem 64) (Q : Post lcnf_clo_under.rs) (X : XPost),
    lcnfCloUnderSpec xs m Q X → Func.wp Γ lcnf_clo_under.body xs m Q X := by
  dsimp [lcnf_clo_under]
  rintro ⟨rt, f, k, ⟨⟩⟩ m Q X ⟨st, fc, objs, R, hfcAddr, hfcTag, hfcWf, hObjsWf, hObjsCl,
    hFieldsMem, hRcBound, hkPos, hkLe, hTotLe, hMinSz, hMaxSz, hRoom, hm, hPost⟩
  dsimp [Func.wp, lcnf_clo_under_body]
  let nfix : Nat := fc.fields.length
  let sz : Nat := 24 + 8 * (nfix + k.toNat)
  have hsp := hfcWf.2.2.2.2.2.2.2.2.2
  simp only [hfcTag, ↓reduceIte] at hsp
  have harity : fc.arity < 65536 := hsp.1
  have hnfix_lt : nfix < 65536 := hsp.2.1
  have hf_ne0 : f ≠ 0#64 := by rw [← hfcAddr]; exact hfcWf.1
  have hf_al : f.toNat % 8 = 0 := by rw [← hfcAddr]; exact hfcWf.2.1
  have hcloAr : fc.cloMeta &&& 65535#64 = BitVec.ofNat 64 fc.arity := fc_cloMeta_arity fc harity
  have hcloNf : (fc.cloMeta >>> (OfNat.ofNat 16 : BitVec 64)) &&& 65535#64 =
      BitVec.ofNat 64 nfix := by
    rw [show fc.cloMeta >>> (OfNat.ofNat 16 : BitVec 64) = fc.cloMeta >>> 16 from rfl]
    exact fc_cloMeta_nfix fc harity hnfix_lt
  have hv9 : BitVec.ofNat 64 nfix + k = BitVec.ofNat 64 (nfix + k.toNat) := by wnf_omega
  have hv11 : 24#64 + 8#64 * (BitVec.ofNat 64 nfix + k) = BitVec.ofNat 64 sz := by
    rw [hv9]; dsimp [sz]; wnf_omega
  have hmAlloc : (rtC0Inv rt st ⋆ (lcnfObjMem fc ⋆ lcnfHeap objs ⋆ R)) m :=
    sep_cast hm (clo_sep_alloc_pack _ _ _ _)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      dsimp only; erw [hcloAr, hcloNf]
      refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) ?_
      intro _J0 _hJ0
      sym =>
        fsteps_nogrp
        all_goals ftactic =>
          first
            | (exfalso; c0_grind)
            | (dsimp only; rw [hv11]
               refine wp_call_ret1 _ _ (fun c m1 => ∃ st',
                   c ≠ 0#64 ∧ c.toNat % 8 = 0 ∧ st'.PreservesMeta st ∧ st'.rem ≤ st.rem ∧
                   ((rtC0Inv rt st' ⋆ region c sz) ⋆ (lcnfObjMem fc ⋆ lcnfHeap objs ⋆ R)) m1) ?_ ?_
               · apply hAlloc
                 have hsz : (BitVec.ofNat 64 sz).toNat = sz := clo_sz_toNat hMaxSz
                 have hal : align8 (BitVec.ofNat 64 sz).toNat = sz := by
                   rw [hsz]; exact clo_align8_eq (by omega)
                 refine ⟨st, lcnfObjMem fc ⋆ lcnfHeap objs ⋆ R,
                   by dsimp only [Arg.val]; rw [hsz]; omega,
                   by dsimp only [Arg.val]; rw [hal]; exact hMinSz,
                   by dsimp only [Arg.val]; rw [hal]
                      exact Nat.lt_trans hMaxSz (by decide : 65536 < rtMaxObjBytes),
                   by dsimp only [Arg.val]; rw [hal]; exact hRoom, hmAlloc,
                   fun c st' m1 hc0 hcAl hmMeta hmRem hm1 => by
                     dsimp only [Arg.val] at hm1; rw [hal] at hm1
                     exact ⟨st', hc0, hcAl, hmMeta, hmRem, hm1⟩⟩
               · intro c m1 ⟨st', hcNe0, hcAlign, hMeta1, hRem1, hm1⟩
                 clear hAlloc hRoom hMinSz hcloAr hcloNf hv11
                 let F_tail : Mem 64 → Prop := cell64 f fc.header ⋆
                   cell64 (f + 16#64) fc.cloMeta ⋆ array64 (f + 24#64) fc.fields ⋆
                   region (f + BitVec.ofNat 64 (24 + 8 * nfix)) (fc.csSz - (24 + 8 * nfix)) ⋆
                   rtC0Inv rt st' ⋆ lcnfHeap objs ⋆ R
                 have hm1_r : (region c sz ⋆ (cell64 (f + 8#64) fc.funId ⋆ F_tail)) m1 :=
                   clo_sep_m1_split hfcAddr hfcTag hm1 rfl
                 obtain ⟨v0, h0⟩ := sep_ex_l.mp
                   (sep_mono (fun _ h => split_clo_region (by omega) h) hm1_r)
                 obtain ⟨v8, h1⟩ := sep_ex_l.mp h0
                 obtain ⟨v16, h2⟩ := sep_ex_l.mp h1
                 obtain ⟨dst, h3⟩ := sep_ex_l.mp h2
                 obtain ⟨hdstLen, h4⟩ := sep_pure_l.mp h3
                 have hm1' : (cell64 c v0 ⋆ cell64 (c + 8#64) v8 ⋆ cell64 (c + 16#64) v16 ⋆
                     cell64 (f + 8#64) fc.funId ⋆
                     array64 (c + 24#64) dst ⋆
                     region (c + BitVec.ofNat 64 (24 + 8 * nfix)) (8 * k.toNat) ⋆
                     F_tail) m1 := sep_cast h4 (clo_sep_m1_prime _ _ _ _ _ _ _)
                 clear hm1 hm1_r h0 h1 h2 h3 h4
                 let cHdr : BitVec 64 :=
                   1#64 ||| BitVec.ofNat 64 sz <<< 32 ||| BitVec.ofNat 64 closureTag <<< 56
                 let cMeta : BitVec 64 := cloMetaWord fc.arity (nfix + k.toNat)
                 have hcHdrEq : (1#64 ||| BitVec.ofNat 64 sz <<< (OfNat.ofNat 32 : BitVec 64) |||
                     245#64 <<< (OfNat.ofNat 56 : BitVec 64)) = cHdr := by dsimp [cHdr]; congr 1
                 have hcMetaEq : (BitVec.ofNat 64 fc.arity |||
                     (BitVec.ofNat 64 nfix + k) <<< (OfNat.ofNat 16 : BitVec 64)) = cMeta := by
                   dsimp [cMeta, cloMetaWord]; rw [hv9]
                 sym =>
                   fsteps_nogrp
                   ftactic =>
                     rename_i m4 hm4Raw
                     let F_L1 : Mem 64 → Prop :=
                       cell64 c cHdr ⋆ cell64 (c + 8#64) fc.funId ⋆ cell64 (c + 16#64) cMeta ⋆
                       region (c + BitVec.ofNat 64 (24 + 8 * nfix)) (8 * k.toNat) ⋆
                       cell64 f fc.header ⋆ cell64 (f + 8#64) fc.funId ⋆
                       cell64 (f + 16#64) fc.cloMeta ⋆
                       region (f + BitVec.ofNat 64 (24 + 8 * nfix)) (fc.csSz - (24 + 8 * nfix)) ⋆
                       rtC0Inv rt st' ⋆ lcnfHeap objs ⋆ R
                     have hm4 : (array64 (c + 24#64) dst ⋆ array64 (f + 24#64) fc.fields ⋆
                         F_L1) m4 := by
                       dsimp only [F_tail, F_L1] at hm4Raw ⊢
                       have hcHdr' : (1#64 ||| BitVec.ofNat 64 sz <<< 32 |||
                           17654110539292344320#64) = cHdr := by
                         dsimp [cHdr, closureTag]
                       have hcMeta' : (BitVec.ofNat 64 fc.arity |||
                           (BitVec.ofNat 64 nfix + k) <<< 16) = cMeta := by
                         dsimp [cMeta, cloMetaWord]; rw [hv9]
                       rw [hcHdr', hcMeta'] at hm4Raw
                       exact clo_sep_m4_repack rfl rfl hm4Raw
                     clear hm4Raw
                     refine rt_wp_while_state
                       (fun (s : Nat × List (BitVec 64)) => (BitVec.ofNat 64 s.1, ()))
                       (fun s => nfix - s.1)
                       (fun (i, curDst) curM => i ≤ nfix ∧ curDst.length = nfix ∧
                         curDst.take i = fc.fields.take i ∧
                         (array64 (c + 24#64) curDst ⋆ array64 (f + 24#64) fc.fields ⋆ F_L1) curM)
                       (fun _ hJ1 => hJ1 (0, dst) m4 ⟨Nat.zero_le _, hdstLen, by simp, hm4⟩)
                       (fun J1 (i, curDst) mL1 ⟨hiLe, hDstLen, hTakeEq, hmL1⟩ hIH1 => by
                         dsimp
                         sym =>
                           fsteps_nogrp
                           ftactic =>
                             have hiLt : i < nfix := by
                               have h1 : i < 2 ^ 64 := by omega
                               have h2 : nfix < 2 ^ 64 := by omega
                               c0_grind
                             have hidxEq := clo_mul8_div8 (by omega : i < 65536)
                             sym =>
                               fsteps_nogrp
                               ftactic =>
                                 rename_i mNext pk hpk _ hmNext
                                 subst hpk
                                 simp only [hidxEq] at hmNext
                                 rw [clo_bv_add1_eq i]
                                 refine hIH1 (i + 1, curDst.set i fc.fields[i]) mNext (by omega)
                                   ⟨by omega, by simp [hDstLen],
                                     list_take_set_succ (by omega) hiLt hTakeEq, ?_⟩
                                 exact sep_cast hmNext (clo_sep_copy_next _ _ _)
                           ftactic =>
                             have hiEq : i = nfix := by
                               have h1 : i < 2 ^ 64 := by omega
                               have h2 : nfix < 2 ^ 64 := by omega
                               c0_grind
                             subst hiEq
                             have hCurEq : curDst = fc.fields :=
                               clo_take_eq_of_take_eq hDstLen rfl hTakeEq
                             rw [hCurEq] at hmL1
                             let C_mem : Mem 64 → Prop := cloNewObjMem c fc sz k.toNat fc.fields
                             have hmL1_pack : (rtC0Inv rt st' ⋆ lcnfObjMem fc ⋆ C_mem ⋆
                                 lcnfHeap objs ⋆ R) mL1 :=
                               clo_sep_L1_to_pack hfcAddr hfcTag rfl rfl rfl rfl hmL1
                             clear hmL1 hMaxSz hTotLe hkLe hkPos hsp harity hv9 hdstLen hm4
                             clear hcHdrEq hcMetaEq
                             try clear hm1' dst v0 v8 v16
                             sym =>
                               fsteps_nogrp
                               ftactic =>
                                 rw [LcnfObj.header_rc fc hfcWf.2.2.2.1 hfcWf.2.2.2.2.1
                                   hfcWf.2.2.2.2.2.1]
                                 refine wp_join_group (fun _ m2 => Q (c, ()) m2)
                                   (fun _ _ m2 hQ => by dsimp; exact hQ) ?_
                                 intro J2 hJ2
                                 sym =>
                                   fsteps_nogrp
                                   ftactic =>
                                     have hrc1 : fc.rc = 1#32 :=
                                       clo_rc_eq_one_of_nat1 (by assumption)
                                     have hFreePre : (rtC0Inv rt st' ⋆
                                         freeObjLayout f fc.totalBytes fc.header ⋆
                                         ((C_mem ⋆ lcnfHeap objs) ⋆ R)) mL1 := by
                                       have h1 : (lcnfObjMem fc ⋆ (rtC0Inv rt st' ⋆ C_mem ⋆
                                           lcnfHeap objs ⋆ R)) mL1 :=
                                         sep_cast hmL1_pack (clo_sep_pull_fc _ _ _ _ _)
                                       have h2 := sep_mono (P := lcnfObjMem fc)
                                         (P' := freeObjLayout fc.addr fc.totalBytes fc.header)
                                         (fun _ hx => lcnfObjMem_to_freeObjLayout hfcWf hx) h1
                                       rw [hfcAddr] at h2
                                       exact sep_cast h2 (clo_sep_free_pack _ _ _ _ _)
                                     refine wp_call_of_spec _ _ ?_; apply hFree
                                     have hEven := clo_even_not_odd hf_al
                                     dsimp [lcnfFreeObjSpec, vals, Arg.val]
                                     simp only [hEven, ↓reduceIte]
                                     refine ⟨st', fc.header, fc.totalBytes,
                                       (C_mem ⋆ lcnfHeap objs) ⋆ R, hf_ne0, hf_al,
                                       hfcWf.2.2.2.2.2.2.1, hfcWf.2.2.2.2.2.2.2.1,
                                       hfcWf.2.2.2.2.2.2.2.2.1, hFreePre, ?_⟩
                                     intro st'' mFree hMeta2 hRem2 _ hmFree
                                     refine hJ2 () mFree (hPost c st'' objs mFree hcNe0 hcAlign
                                       (Lib.preservesMeta_trans hMeta1 hMeta2) (by omega)
                                       (by simp [hrc1]) ?_)
                                     simp only [hrc1, ↓reduceIte, sep_emp, C_mem, cloNewObjMem, sz,
                                       nfix, sep_assoc] at hmFree ⊢
                                     exact hmFree
                                   ftactic =>
                                     have hrcNe1 : fc.rc ≠ 1#32 := fun hEq =>
                                       (by assumption : ¬ BitVec.ofNat 64 fc.rc.toNat = 1#64)
                                         (by rw [hEq]; rfl)
                                     let F_L3 : Mem 64 → Prop := rtC0Inv rt st' ⋆ C_mem ⋆ R
                                     refine rt_wp_while_state
                                       (fun (s : Nat × List LcnfObj) => (BitVec.ofNat 64 s.1, ()))
                                       (fun s => nfix - s.1)
                                       (fun (j, curObjs) curM => j ≤ nfix ∧
                                         CloUnderIncRel (fc.fields.take j) objs curObjs ∧
                                         (lcnfHeap curObjs ⋆ (lcnfObjMem fc ⋆ F_L3)) curM)
                                       (fun _ hJ3 => hJ3 (0, objs) mL1
                                         ⟨Nat.zero_le _, cloUnderIncRel_init hObjsWf hObjsCl,
                                           sep_cast hmL1_pack (clo_sep_L3_init _ _ _ _ _)⟩)
                                       (fun J3 (j, curObjs) mL3 ⟨hjLe, hRel, hmL3⟩ hIH3 => by
                                         dsimp
                                         have hidxEq := clo_mul8_div8 (by omega : j < 65536)
                                         sym =>
                                           fsteps_nogrp
                                           ftactic =>
                                             have hjLt : j < nfix := by
                                               have h1 : j < 2 ^ 64 := by omega
                                               have h2 : nfix < 2 ^ 64 := by omega
                                               c0_grind
                                             simp only [hidxEq]
                                             let p : BitVec 64 := fc.fields[j]
                                             refine wp_join_state0
                                               (fun (curObjs' : List LcnfObj)
                                                    (curM4 : Mem 64) =>
                                                 CloUnderIncRel (fc.fields.take (j + 1)) objs
                                                   curObjs' ∧
                                                 (lcnfHeap curObjs' ⋆
                                                   (lcnfObjMem fc ⋆ F_L3)) curM4)
                                               (fun _ curObjs' m4 ⟨hRel', hm4'⟩ => by
                                                 have hStep := hIH3 (j + 1, curObjs') m4 (by omega)
                                                   ⟨by omega, hRel', hm4'⟩
                                                 clear hm4'
                                                 sym =>
                                                   fsteps_nogrp
                                                   ftactic =>
                                                     rw [clo_bv_add1_eq j]
                                                     exact hStep) ?_
                                             intro J4 hJ4
                                             have hSkipCont : p &&& 1#64 ≠ 0#64 →
                                                 J4 () mL3 := fun hOdd => by
                                               refine hJ4 curObjs mL3 ⟨?_, hmL3⟩
                                               rw [← List.take_append_getElem hjLt]
                                               exact cloUnderIncRel_step_skip hRel hOdd
                                             have hmWrap : True →
                                                 (lcnfHeap curObjs ⋆ (lcnfObjMem fc ⋆ F_L3)) mL3 :=
                                               fun _ => hmL3
                                             clear hmL3
                                             sym =>
                                               fsteps_nogrp
                                               ftactic =>
                                                 obtain ⟨o0, ho0Mem, ho0Addr⟩ :=
                                                   hFieldsMem p (List.getElem_mem hjLt)
                                                     (by assumption)
                                                 rw [List.mem_iff_getElem] at ho0Mem
                                                 obtain ⟨idx, hidx0, rfl⟩ := ho0Mem
                                                 rcases hRel with ⟨hlenRel, hClRel, hForallRel⟩
                                                 have hidx : idx < curObjs.length := by omega
                                                 have hrow := hForallRel _
                                                   (zip_mem_pair hlenRel hidx0 hidx)
                                                 dsimp only at hrow
                                                 rcases hrow with
                                                   ⟨hCurWf, hCurAddr, _, _, _, _, _, _, _, _,
                                                     _, _, _, hCurRc⟩
                                                 have hCurAddrP : curObjs[idx].addr = p :=
                                                   hCurAddr.trans ho0Addr
                                                 have huniq : ∀ j' (hj' : j' < curObjs.length),
                                                     j' ≠ idx → curObjs[j'].addr ≠ p :=
                                                   fun j' hj' hji => by
                                                     rw [← hCurAddrP]
                                                     exact (lcnfHeap_addr_ne (hmWrap trivial)
                                                       hidx hj' hji.symm).symm
                                                 rw [wp_load]
                                                 refine ⟨curObjs[idx].header,
                                                   hCurAddrP ▸ lcnfHeap_load_header hidx
                                                     (hmWrap trivial), ?_⟩
                                                 sym =>
                                                   fsteps_nogrp
                                                   ftactic =>
                                                     rw [LcnfObj.header_rc curObjs[idx]
                                                       hCurWf.2.2.2.1 hCurWf.2.2.2.2.1
                                                       hCurWf.2.2.2.2.2.1]
                                                     refine wp_join_state0
                                                       (fun (curObjs' : List LcnfObj)
                                                            (curM5 : Mem 64) =>
                                                         CloUnderIncRel
                                                           (fc.fields.take (j + 1)) objs
                                                           curObjs' ∧
                                                         (lcnfHeap curObjs' ⋆
                                                           (lcnfObjMem fc ⋆ F_L3)) curM5)
                                                       (fun _ curObjs' m5 hm5 =>
                                                         hJ4 curObjs' m5 hm5) ?_
                                                     intro J5 hJ5
                                                     have hbound :
                                                         curObjs[idx].rc.toInt < 2147483647 := by
                                                       rcases hCurRc with ⟨_, hz⟩ |
                                                         ⟨hpos0, hrcSum⟩
                                                       · rw [hz]; decide
                                                       · exact clo_rc_sum_lt hrcSum
                                                           (ho0Addr.symm ▸
                                                             list_count_take_lt fc.fields hjLt)
                                                           (ho0Addr ▸ hRcBound objs[idx]
                                                             (List.getElem_mem hidx0) hpos0)
                                                     have hrcNat :
                                                         curObjs[idx].rc.toNat < 2147483647 :=
                                                       clo_rc_bound_lt hCurWf.2.2.1 hbound
                                                     sym =>
                                                       fsteps_nogrp
                                                       ftactic =>
                                                         have hRcNz32 :
                                                             curObjs[idx].rc ≠ 0#32 :=
                                                           fun h0 =>
                                                             (by assumption :
                                                               ¬ BitVec.ofNat 64
                                                                 curObjs[idx].rc.toNat = 0#64)
                                                               (by rw [h0]; rfl)
                                                         have hst := lcnfHeap_store_rc hidx
                                                           (curObjs[idx].rc + 1#32)
                                                           (hmWrap trivial)
                                                         rw [hCurAddrP,
                                                           ← lcnfObjHeader_add1 curObjs[idx]
                                                             hCurWf.2.2.2.1 hCurWf.2.2.2.2.1
                                                             hCurWf.2.2.2.2.2.1 hCurWf.2.2.1
                                                             hbound] at hst
                                                         refine FC.Head.head_wp_store rfl rfl hst
                                                           (fun mL3' hmL3' =>
                                                             hJ5 _ mL3' ⟨?_, hmL3'⟩)
                                                         rw [← List.take_append_getElem hjLt]
                                                         exact cloUnderIncRel_step_pos
                                                           ⟨hlenRel, hClRel, hForallRel⟩ hidx
                                                           hCurAddrP hRcNz32 hbound huniq
                                                       ftactic =>
                                                         have hRcZ32 : curObjs[idx].rc = 0#32 :=
                                                           clo_rc_eq_zero_of_nat0 (by assumption)
                                                         refine hJ5 curObjs mL3
                                                           ⟨?_, hmWrap trivial⟩
                                                         rw [← List.take_append_getElem hjLt]
                                                         exact cloUnderIncRel_step_zero
                                                           ⟨hlenRel, hClRel, hForallRel⟩ hidx
                                                           hCurAddrP hRcZ32 huniq
                                               ftactic =>
                                                 exact hSkipCont (by assumption)
                                           ftactic =>
                                             have hjEq : j = nfix := by
                                               have h1 : j < 2 ^ 64 := by omega
                                               have h2 : nfix < 2 ^ 64 := by omega
                                               c0_grind
                                             subst hjEq
                                             have hRelFull : CloUnderIncRel fc.fields objs
                                                 curObjs := by
                                               rwa [List.take_of_length_le (Nat.le_refl _)] at hRel
                                             refine wp_join_group (fun _ m6 => Q (c, ()) m6)
                                               (fun _ _ m6 hQ => hJ2 () m6 hQ) ?_
                                             intro J6 hJ6
                                             have hrcLt : fc.rc.toNat < 2147483648 :=
                                               objWf_rc_lt hfcWf
                                             have hStoreDec : 1 < fc.rc.toNat →
                                                 storeOk mL3 i64 f ∧
                                                 (lcnfObjMem (fc.withRc (fc.rc - 1#32)) ⋆
                                                   (lcnfHeap curObjs ⋆ F_L3))
                                                   (storeMem mL3 i64 f (fc.header - 1#64)) :=
                                               fun hgt1 => by
                                                 have hst := lcnfObjMem_store_rc (fc.rc - 1#32)
                                                   (show (lcnfObjMem fc ⋆
                                                       (lcnfHeap curObjs ⋆ F_L3)) mL3 from
                                                     sep_cast hmL3 (clo_sep_swap_paren _ _ _))
                                                 rwa [hfcAddr, ← lcnfObjHeader_sub1 fc
                                                   hfcWf.2.2.2.1 hfcWf.2.2.2.2.1 hfcWf.2.2.2.2.2.1
                                                   hfcWf.2.2.1 hgt1] at hst
                                             have hDoneZero : fc.rc = 0#32 → J6 () mL3 :=
                                               fun hrc0 => by
                                                 refine hJ6 () mL3 (hPost c st' curObjs mL3
                                                   hcNe0 hcAlign hMeta1 hRem1
                                                   (by simp only [hrcNe1, ↓reduceIte];
                                                       exact hRelFull) ?_)
                                                 have hwr0 : fc.withRc 0#32 = fc := by
                                                   cases fc
                                                   simp only [LcnfObj.withRc] at hrc0 ⊢
                                                   subst hrc0; rfl
                                                 simp only [hrc0,
                                                   show (0#32 : BitVec 32) ≠ 1#32 by decide,
                                                   ↓reduceIte,
                                                   show (0#32 - 0#32 : BitVec 32) = 0#32 from rfl,
                                                   hwr0]
                                                 exact clo_sep_dec_zero rfl rfl hmL3
                                             clear hmL3
                                             sym =>
                                               fsteps_nogrp
                                               ftactic =>
                                                 have hgt1 : 1 < fc.rc.toNat :=
                                                   clo_gt1_of_lt (by assumption)
                                                 refine FC.Head.head_wp_store rfl rfl
                                                   (hStoreDec hgt1) (fun mL3' hmL3' => ?_)
                                                 have hrcNz : fc.rc ≠ 0#32 := fun h0 => by
                                                   have : fc.rc.toNat = 0 := by rw [h0]; rfl
                                                   omega
                                                 refine hJ6 () mL3' (hPost c st' curObjs mL3'
                                                   hcNe0 hcAlign hMeta1 hRem1
                                                   (by simp only [hrcNe1, ↓reduceIte];
                                                       exact hRelFull) ?_)
                                                 simp only [hrcNe1, ↓reduceIte, hrcNz]
                                                 exact clo_sep_dec_pos rfl rfl hmL3'
                                               ftactic =>
                                                 have hrc0 : fc.rc = 0#32 :=
                                                   clo_rc_eq_zero_of_ne1_not_gt1
                                                     (by assumption) (by assumption)
                                                 exact hDoneZero hrc0)))

end

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
