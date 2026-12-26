/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ana
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K3Shrink
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Src.Kitten
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Watch
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# Pure Permutation, Watch-Relink, & Units-Swap Helpers for `kitten_shuffle_clauses`
  (`Proofs.Kitten.K3Shuffle`)

Provides `kittenWatchesOk_relink`, `kittenInv_units_swap`, `k3_rng_idx_lt`, `k3_slice_swap_perm`,
`k3_wchain_of_list`, `k3_queue_preserves_inv`, and `FC.Head` loop lemmas (`0` `Proof.*` imports,
`0` `public section`, `<= 100` cols).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. RNG Index Bound & List Permutation Helpers -/

/-- `(u32)(((u64)n * (rng >> 32)) >> 32) < n` for `0 < n.toNat`. -/
public theorem k3_rng_idx_lt {n : BitVec 32} (hn : 0 < n.toNat) (rng : BitVec 64) :
    (((BitVec.setWidth 64 n * (rng >>> (32 : Nat))) >>> (32 : Nat)).setWidth 32).toNat <
      n.toNat := by
  have hn_lt : n.toNat < 2 ^ 32 := n.isLt
  have hr_lt : rng.toNat / 2 ^ 32 < 2 ^ 32 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq rng.isLt (by decide))
  have hprod_lt : n.toNat * (rng.toNat / 2 ^ 32) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt hn_lt) (Nat.le_pred_of_lt hr_lt))
      (by decide)
  have hdiv : n.toNat * (rng.toNat / 2 ^ 32) / 2 ^ 32 < n.toNat := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; exact Nat.mul_lt_mul_of_pos_left hr_lt hn
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_trans hn_lt (by decide)),
    Nat.mod_eq_of_lt hprod_lt, Nat.mod_eq_of_lt (Nat.lt_trans hdiv hn_lt)]
  exact hdiv

private theorem k3_list_flatten_set_perm {α : Type} :
    ∀ (xs : List (List α)) {i : Nat} (_hi : i < xs.length) {ys : List α},
      ys.Perm xs[i] → (xs.set i ys).flatten.Perm xs.flatten
  | [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: tl, 0, _, _, hp => hp.append_right tl.flatten
  | x :: tl, _ + 1, hi, _, hp =>
    (k3_list_flatten_set_perm tl (Nat.lt_of_succ_lt_succ hi) hp).append_left x

private theorem k3_list_flatten_nodup_disjoint {α : Type} :
    ∀ {xs : List (List α)}, xs.flatten.Nodup → ∀ {i j : Nat}
      (hi : i < xs.length) (hj : j < xs.length), i ≠ j → ∀ a ∈ xs[i], a ∉ xs[j]
  | [], _, _, _, hi, _, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: tl, hnd, 0, j, _, hj, hne, a, hai, haj => by
    cases j with
    | zero => exact absurd rfl hne
    | succ j' =>
      have ha := List.nodup_append.mp (List.flatten_cons ▸ hnd)
      have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
      exact ha.2.2 a hai a (List.mem_flatten.mpr ⟨tl[j'], List.getElem_mem hj', haj⟩) rfl
  | _ :: tl, hnd, i + 1, j, hi, hj, hne, a, hai, haj => by
    have ha := List.nodup_append.mp (List.flatten_cons ▸ hnd)
    have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
    cases j with
    | zero =>
      exact ha.2.2 a haj a (List.mem_flatten.mpr ⟨tl[i], List.getElem_mem hi', hai⟩) rfl
    | succ j' =>
      exact k3_list_flatten_nodup_disjoint ha.2.1 hi' (Nat.lt_of_succ_lt_succ hj)
        (fun h => hne (congrArg Nat.succ h)) a hai haj

private theorem k3_count_set {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (k : Nat) (v a : α) (_hk : k < xs.length),
      (xs.set k v).count a + (if xs[k] == a then 1 else 0) =
        xs.count a + (if v == a then 1 else 0)
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, _ => by
    rw [List.set_cons_zero, List.getElem_cons_zero, List.count_cons, List.count_cons]
    exact Nat.add_right_comm _ _ _
  | _ :: tl, k + 1, v, a, hk => by
    have ih := k3_count_set tl k v a (Nat.lt_of_succ_lt_succ hk)
    rw [List.set_cons_succ, List.getElem_cons_succ, List.count_cons, List.count_cons,
      Nat.add_right_comm, Nat.add_right_comm (tl.count a)]
    exact congrArg (· + _) ih

private theorem k3_list_set_swap_perm {α : Type} [DecidableEq α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    ((xs.set i xs[j]).set j xs[i]).Perm xs := by
  rw [List.perm_iff_count]; intro a
  by_cases hij : i = j
  · subst hij
    have h1 : (xs.set i xs[i]).set i xs[i] = xs := by
      apply List.ext_getElem (by rw [List.length_set, List.length_set])
      intro k _ _
      by_cases hki : k = i
      · subst hki; rw [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hki), List.getElem_set_ne (Ne.symm hki)]
    rw [h1]
  · have hc1 := k3_count_set xs i xs[j] a hi
    have hc2 := k3_count_set (xs.set i xs[j]) j xs[i] a (by rw [List.length_set]; exact hj)
    rw [List.getElem_set_ne hij] at hc2
    exact Nat.add_right_cancel (hc2.trans hc1)

/-- Swapping two indices `< n` in a slice of `ar` preserves `List.Perm`. -/
private theorem k3_slice_swap_perm {ar : List (BitVec 32)} {off n i j : Nat}
    (hlen : off + n ≤ ar.length) (hi : i < n) (hj : j < n) :
    let hi_ar := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hlen
    let hj_ar := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) hlen
    let ar' := (ar.set (off + i) (ar[off + j]'hj_ar)).set (off + j) (ar[off + i]'hi_ar)
    (((ar'.drop off).take n).map BitVec.toNat).Perm
      (((ar.drop off).take n).map BitVec.toNat) := by
  intro hi_ar hj_ar ar'
  have hlen_s : ((ar.drop off).take n).length = n := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hlen)]
  have hlen_s' : ((ar'.drop off).take n).length = n := by
    rw [List.length_take, List.length_drop, List.length_set, List.length_set,
      Nat.min_eq_left (Nat.le_sub_of_add_le' hlen)]
  have h1 : (ar'.drop off).take n =
      ((((ar.drop off).take n).set i (ar[off + j]'hj_ar)).set j (ar[off + i]'hi_ar)) := by
    apply List.ext_getElem
    · rw [hlen_s', List.length_set, List.length_set, hlen_s]
    · intro k _ _
      simp only [List.getElem_take, List.getElem_drop]
      by_cases hkj : k = j
      · subst hkj; rw [List.getElem_set_self, List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hkj),
          List.getElem_set_ne (fun h => hkj (Nat.add_left_cancel h).symm)]
        by_cases hki : k = i
        · subst hki; rw [List.getElem_set_self, List.getElem_set_self]
        · rw [List.getElem_set_ne (fun h => hki (Nat.add_left_cancel h).symm),
            List.getElem_set_ne (Ne.symm hki)]
          simp only [List.getElem_take, List.getElem_drop]
  rw [h1]
  apply List.Perm.map
  have hi_s : i < ((ar.drop off).take n).length := hlen_s.symm ▸ hi
  have hj_s : j < ((ar.drop off).take n).length := hlen_s.symm ▸ hj
  have hvi : ((ar.drop off).take n)[i]'hi_s = ar[off + i]'hi_ar := by
    simp only [List.getElem_take, List.getElem_drop]
  have hvj : ((ar.drop off).take n)[j]'hj_s = ar[off + j]'hj_ar := by
    simp only [List.getElem_take, List.getElem_drop]
  rw [← hvi, ← hvj]
  exact k3_list_set_swap_perm ((ar.drop off).take n) hi_s hj_s

/-! ## 2. Watch-Chain Relink & `KittenWatchesOk` Preservation -/

/-- Construct a `KittenWChain` from pointwise next pointers along `ys`. -/
private theorem k3_wchain_of_list {wn : List (BitVec 32)} (hwn : wn.length < 2 ^ 32) :
    ∀ (ys : List Nat) (hne : ys ≠ []),
      (∀ w ∈ ys, w < wn.length) →
      (∀ t, (ht : t + 1 < ys.length) →
        wn[ys[t]'(Nat.lt_of_succ_lt ht)]? = some (BitVec.ofNat 32 (ys[t + 1]'ht))) →
      wn[ys[ys.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)]? =
        some 0xFFFFFFFF#32 →
      KittenWChain wn (BitVec.ofNat 32 (ys.head hne)) ys
  | [], hne, _, _, _ => absurd rfl hne
  | [w], _, hw_lt, _, hlast => by
    have hw : w < wn.length := hw_lt w List.mem_cons_self
    have hl : wn[w]? = some 0xFFFFFFFF#32 := hlast
    rw [List.getElem?_eq_getElem hw, Option.some.injEq] at hl
    exact KittenWChain.cons hw (by change KittenWChain wn wn[w] []; rw [hl]; exact KittenWChain.nil)
  | w1 :: w2 :: tl, _, hw_lt, hstep, hlast => by
    have hw1 : w1 < wn.length := hw_lt w1 List.mem_cons_self
    have h0 := hstep 0 (Nat.succ_lt_succ (Nat.zero_lt_succ tl.length))
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
    rw [List.getElem?_eq_getElem hw1, Option.some.injEq] at h0
    have ih := k3_wchain_of_list hwn (w2 :: tl) (List.cons_ne_nil _ _)
      (fun w hw => hw_lt w (List.mem_cons_of_mem _ hw))
      (fun t ht => hstep (t + 1) (Nat.succ_lt_succ ht)) hlast
    refine KittenWChain.cons hw1 ?_
    change KittenWChain wn wn[w1] (w2 :: tl); rw [h0]; exact ih

/-- Relinking one literal's watch chain in any permuted order keeps `KittenWatchesOk`. -/
private theorem kittenWatchesOk_relink {ks : KittenState} (hw : KittenWatchesOk ks)
    (hwn : ks.wnext.length < 2 ^ 32) {l : Nat} (hl : l < 2 * ks.nv.toNat) {ws ws' : List Nat}
    (hchain : KittenWChain ks.wnext (ks.whead[l]?.getD 0xFFFFFFFF#32) ws)
    (hperm : ws'.Perm ws) (hne : ws' ≠ []) {wnext' : List (BitVec 32)}
    (hchain' : KittenWChain wnext' (BitVec.ofNat 32 (ws'.head hne)) ws')
    (hframe : ∀ w, w ∉ ws → wnext'[w]? = ks.wnext[w]?) :
    KittenWatchesOk { ks with
      wnext := wnext', whead := ks.whead.set l (BitVec.ofNat 32 (ws'.head hne)),
      wtail := ks.wtail.set l (BitVec.ofNat 32 (ws'.getLast hne)) } := by
  obtain ⟨chains, wslot, hclen, hnd, hws, hwc, hbnd⟩ := hw
  have hl_ch : l < chains.length := hclen.symm ▸ hl
  have hws_eq : ws = chains[l]?.getD [] := k1_wchain_unique hwn hchain (hwc l hl).1
  rw [List.getElem?_eq_getElem hl_ch, Option.getD_some] at hws_eq
  let chains' := chains.set l ws'
  let ks' : KittenState := { ks with
    wnext := wnext', whead := ks.whead.set l (BitVec.ofNat 32 (ws'.head hne)),
    wtail := ks.wtail.set l (BitVec.ofNat 32 (ws'.getLast hne)) }
  refine ⟨chains', wslot, by rw [List.length_set, hclen],
    (k3_list_flatten_set_perm chains hl_ch (hws_eq ▸ hperm)).nodup_iff.mpr hnd, hws, ?_, ?_⟩
  · intro x hx
    change x < 2 * ks.nv.toNat at hx
    have hx_old : x < chains.length := hclen.symm ▸ hx
    have hx_ch : x < chains'.length := by rw [List.length_set]; exact hx_old
    rw [List.getElem?_eq_getElem hx_ch, Option.getD_some]
    by_cases hxl : x = l
    · subst hxl; simp only [chains', List.getElem_set_self]
      have hlen_wh : x < ks.whead.length := by
        by_cases hlt : x < ks.whead.length
        · exact hlt
        · exfalso
          have h1 := hwc x hx
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none,
            List.getElem?_eq_getElem hl_ch, Option.getD_some] at h1
          rw [hws_eq.trans (k1_wchain_nil_iff hwn h1.1 rfl)] at hperm
          exact hne hperm.eq_nil
      have hlen_wt : x < ks.wtail.length := by
        by_cases hlt : x < ks.wtail.length
        · exact hlt
        · exfalso
          have h2 := (hwc x hx).2
          rw [List.getElem?_eq_getElem hl_ch, Option.getD_some, ← hws_eq] at h2
          cases hgl : ws.getLast? with
          | none => rw [List.getLast?_eq_none_iff.mp hgl] at hperm; exact hne hperm.eq_nil
          | some w0 =>
            rw [hgl, List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none] at h2
            have hw0_lt := k1_wchain_lt_length hchain w0 (List.mem_of_getLast? hgl)
            have hto := congrArg BitVec.toNat h2.symm
            rw [bv32_ofNat_toNat (Nat.lt_trans hw0_lt hwn)] at hto
            have hlt_ff : w0 < 2 ^ 32 - 1 :=
              Nat.lt_sub_of_add_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hw0_lt) hwn)
            exact Nat.ne_of_lt hlt_ff (hto.trans (by decide))
      have hwh : ks'.whead[x]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 (ws'.head hne) := by
        dsimp only [ks']; rw [List.getElem?_set_self hlen_wh, Option.getD_some]
      have hwt : ks'.wtail[x]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 (ws'.getLast hne) := by
        dsimp only [ks']; rw [List.getElem?_set_self hlen_wt, Option.getD_some]
      rw [hwh, hwt, List.getLast?_eq_some_getLast hne]; exact ⟨hchain', rfl⟩
    · simp only [chains', List.getElem_set_ne (Ne.symm hxl)]
      have h1 := hwc x hx; rw [List.getElem?_eq_getElem hx_old, Option.getD_some] at h1
      change KittenWChain wnext' (ks'.whead[x]?.getD 0xFFFFFFFF#32) _ ∧
        ks'.wtail[x]?.getD 0xFFFFFFFF#32 = _
      dsimp only [ks']; rw [List.getElem?_set_ne (Ne.symm hxl), List.getElem?_set_ne (Ne.symm hxl)]
      refine ⟨k1_wchain_congr h1.1 fun u hu => ?_, h1.2⟩
      exact (hframe u (hws_eq ▸ k3_list_flatten_nodup_disjoint hnd hx_old hl_ch hxl u hu)).symm
  · intro x hx u hu
    change x < 2 * ks.nv.toNat at hx
    have hx_old : x < chains.length := hclen.symm ▸ hx
    have hx_ch : x < chains'.length := by rw [List.length_set]; exact hx_old
    rw [List.getElem?_eq_getElem hx_ch, Option.getD_some] at hu
    dsimp only [ks', kittenClauseSize, kittenClauseOff, kittenClauseLits]
    by_cases hxl : x = l
    · subst hxl; simp only [chains', List.getElem_set_self] at hu
      exact hbnd x hx u (by
        rw [List.getElem?_eq_getElem hl_ch, Option.getD_some, ← hws_eq]; exact hperm.mem_iff.mp hu)
    · simp only [chains', List.getElem_set_ne (Ne.symm hxl)] at hu
      exact hbnd x hx u (by rwa [List.getElem?_eq_getElem hx_old, Option.getD_some])

/-! ## 3. `units` Swap & Queue Shuffle Preservation -/

/-- Swapping two live entries of `units` keeps `KittenInv`. -/
private theorem kittenInv_units_swap {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) {i j : Nat}
    (hi : i < (ks.hdrTail[4]?.getD 0#32).toNat)
    (hj : j < (ks.hdrTail[4]?.getD 0#32).toNat) :
    KittenInv L P { ks with units :=
      (ks.units.set i (ks.units[j]?.getD 0#32)).set j (ks.units[i]?.getD 0#32) } := by
  have hsh := hinv.shapes; have hcl := hinv.clauses
  have hn_le : (ks.hdrTail[4]?.getD 0#32).toNat ≤ ks.units.length :=
    hsh.units_len.symm ▸ hcl.nunits_le
  refine ⟨hinv.heff,
    { hsh with units_len := by rw [List.length_set, List.length_set, hsh.units_len] },
    { hcl with units_ok := fun k hk => ?_ }, hinv.watches,
    kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩
  dsimp only at hk ⊢
  by_cases hkj : k = j
  · subst hkj
    rw [List.getElem?_set_self (by rw [List.length_set]; exact Nat.lt_of_lt_of_le hj hn_le),
      Option.getD_some]
    exact hcl.units_ok i hi
  · rw [List.getElem?_set_ne (Ne.symm hkj)]
    by_cases hki : k = i
    · subst hki
      rw [List.getElem?_set_self (Nat.lt_of_lt_of_le hi hn_le), Option.getD_some]
      exact hcl.units_ok j hj
    · rw [List.getElem?_set_ne (Ne.symm hki)]; exact hcl.units_ok k hk

/-- Queue-pointer update preserves `KittenInv` when `qprev`/`qnext`/`qstampArr` keep length
`E.effV`. -/
public theorem k3_queue_preserves_inv {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    {qf ql qs qst : BitVec 32} {qp qn qsa : List (BitVec 32)}
    (hqp : qp.length = E.effV) (hqn : qn.length = E.effV) (hqsa : qsa.length = E.effV) :
    KittenInv E.cap P
      { ks with qfirst := qf, qlast := ql, qsearch := qs, qstamp := qst,
                qprev := qp, qnext := qn, qstampArr := qsa } :=
  k1a_setQueue_preserves_inv hE hinv hmv hqp hqn hqsa

/-! ## 4. Compact Memory View, Packing & `O(1)` Head-Step Kit -/

@[expose] public def k3ShuffleRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz

@[expose, reducible] public def K3ShuffleMem (E : KittenSub) (kPtr : BitVec 64)
    (ks : KittenState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
              (kittenInterleave ks.wnext ks.wblit) ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                    (k3ShuffleRest E kPtr ks ⋆ R)))))))))

private theorem k3_sep_in (E A K R : Mem 64 → Prop) :
    (E ⋆ (A ⋆ K) ⋆ R) = (K ⋆ (E ⋆ (A ⋆ R))) := by
  rw [sep_assoc E (A ⋆ K) R, sep_comm A K, sep_assoc K A R,
    ← sep_assoc E K (A ⋆ R), sep_comm E K, sep_assoc K E (A ⋆ R)]

private theorem k3_sep_rearr (H U1 A1 U2 A2 U3 A3 R : Mem 64 → Prop) :
    (H ⋆ U1 ⋆ A1 ⋆ U2 ⋆ A2 ⋆ U3 ⋆ A3 ⋆ R) = (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ ((U1 ⋆ U2 ⋆ U3) ⋆ R))))) := by
  have sw : ∀ X Y Z : Mem 64 → Prop, (X ⋆ Y ⋆ Z) = (X ⋆ Z ⋆ Y) := fun X Y Z => by
    rw [sep_assoc X Y Z, sep_comm Y Z, ← sep_assoc]
  rw [sw H U1 A1, sep_assoc (H ⋆ A1) U1 U2, sw (H ⋆ A1) (U1 ⋆ U2) A2,
    sep_assoc (H ⋆ A1 ⋆ A2) (U1 ⋆ U2) U3, sw (H ⋆ A1 ⋆ A2) (U1 ⋆ U2 ⋆ U3) A3,
    sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3) (U1 ⋆ U2 ⋆ U3) R, sep_assoc (H ⋆ A1 ⋆ A2) A3,
    sep_assoc (H ⋆ A1) A2, sep_assoc H A1]

private theorem kittenMem_eq_k3ShuffleMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) : (kittenMem E kPtr ks ⋆ R) = K3ShuffleMem E kPtr ks R := by
  dsimp only [kittenMem, K3ShuffleMem, k3ShuffleRest]
  simpa only [sep_assoc] using k3_sep_rearr
    (array (t := i32) kPtr (kittenHdrWords ks))
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn)
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
      array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
      array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr)
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
      array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
      array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
      array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
      array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
      array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals)
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
      array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kittenInterleave ks.wnext ks.wblit))
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
      array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz)
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
      array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
      array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena) R

public theorem k3sh_mem_in {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hpre : KittenShufflePre P h scr)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks0 := kittenStateOfScratch L scr
    let E := kittenSubOf L ks0.max_v.toNat
    K3ShuffleMem E (L.kPtr h.scratch_buf) ks0
      (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) m := by
  intro L ks0 E
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scratch_cap_lt
  have hscr_len' : scr.length = L.scrLen :=
    hpre.scr_len.trans (kittenLayoutOfCap_scrLen hpre.scr_ge).symm
  rw [array_scratch_eq_kitten hL hscr_len', k3_sep_in, kittenMem_eq_k3ShuffleMem] at hm
  exact hm

public theorem k3sh_post_finish {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post []}
    (hpre : KittenShufflePre P h scr)
    (hQ : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      KittenShufflePost P h scr scr' →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks0 := kittenStateOfScratch L scr
    let E := kittenSubOf L ks0.max_v.toNat
    ∀ (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nassump = 0#32 →
      ks'.nv = ks0.nv → ks'.nc = ks0.nc → ks'.acap = ks0.acap →
      K3ShuffleMem E (L.kPtr h.scratch_buf) ks'
        (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) m' →
      Q () m' := by
  intro L ks0 E ks' m' hinv' hmv' hnass' hnv' hnc' hacap' hm'
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scratch_cap_lt
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hEcap : E.cap = L := kittenSubOf_cap L ks0.max_v.toNat
  have hsh' : ks'.ShapesOk E := kittenInv_shapes_at hE hinv' hmv'
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hpre.scr_ge
  have htk_len : (scr.take L.k6Base).length = L.k6Base :=
    List.length_take_of_le (by
      rw [hpre.scr_len, ← hL_scr]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  let scr' := scr.take L.k6Base ++ kittenToSlab ks'
  have hscr'_len : scr'.length = h.scratch_cap.toNat := by
    rw [List.length_append, htk_len, kittenToSlab_length hE hsh', hEcap]
    exact (Nat.add_assoc L.k6Base L.k6Fixed L.acap).symm.trans hL_scr
  have hpre_eq : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [List.getElem?_append_left (htk_len.symm ▸ hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    rw [List.drop_left' htk_len, ← hEcap]; exact kittenOfSlab_toSlab hE hsh' hmv'
  rw [← kittenMem_eq_k3ShuffleMem, ← k3_sep_in] at hm'
  have happ0 := kitten_append_eq_array_scratch (p := h.scratch_buf) hE (hEcap.symm ▸ htk_len) hsh'
  rw [hEcap] at happ0; rw [happ0] at hm'
  have hmv0 : ks0.max_v = E.mv32 := BitVec.eq_of_toNat_eq
    ((kittenSubOf_effV hpre.inv.heff).symm.trans (kittenSub_mv32_toNat hE).symm)
  exact hQ scr' m' ⟨hscr'_len, hpre_eq,
    by change KittenInv L P (kittenStateOfScratch L scr'); rw [hof, ← hEcap]; exact hinv',
    by rw [hof]; exact hnass', by rw [hof]; exact hnv', by rw [hof]; exact hnc',
    by rw [hof]; exact hacap', by rw [hof, hmv', ← hmv0]⟩ hm'

public theorem k3sh_hdr_set_qfirst (ks : KittenState) (qf' : BitVec 32) :
    (kittenHdrWords ks).set 7 qf' = kittenHdrWords { ks with qfirst := qf' } := rfl

public theorem k3sh_hdr_set_qlast (ks : KittenState) (ql' : BitVec 32) :
    (kittenHdrWords ks).set 8 ql' = kittenHdrWords { ks with qlast := ql' } := rfl

public theorem k3sh_hdr_set_qsearch (ks : KittenState) (qs' : BitVec 32) :
    (kittenHdrWords ks).set 9 qs' = kittenHdrWords { ks with qsearch := qs' } := rfl

public theorem k3sh_hdr_set_qstamp (ks : KittenState) (qst' : BitVec 32) :
    (kittenHdrWords ks).set 10 qst' = kittenHdrWords { ks with qstamp := qst' } := rfl

public theorem k3sh_hdr_29 (ks : KittenState) (hlen : ks.hdrTail.length = 7) :
    (kittenHdrWords ks)[29]? = some (ks.hdrTail[4]?.getD 0#32) := by
  unfold kittenHdrWords
  rw [List.getElem?_append_right (by change 25 ≤ 29; decide)]
  change ks.hdrTail[4]? = some (ks.hdrTail[4]?.getD 0#32)
  rw [List.getElem?_eq_getElem (hlen.symm ▸ (by decide : 4 < 7)), Option.getD_some]

section MemHeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {E : KittenSub} {kPtr : BitVec 64}
  {ks : KittenState} {R : Mem 64 → Prop} {m : Mem 64}

private theorem k3_ld_r {A B : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B) m) (hl : ∀ {m1}, B m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  Exists.elim (sep_extract_eq2 (sep_comm A B ▸ hm)) fun _ hex => loadVal_frame hex.2 (hl hex.1)
private theorem k3_st_r {A B B' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B) m) (hs : ∀ {m1}, B m1 → storeOk m1 t a ∧ B' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ B') (storeMem m t a v) :=
  Exists.elim (sep_extract_eq2 (sep_comm A B ▸ hm)) fun _ hex =>
    have hr := hs hex.1
    ⟨storeOk_frame hex.2 hr.1, sep_comm B' A ▸ sep_eq_subst hr.2 (storeMem_frame hex.2 hr.1 v)⟩
private theorem k3_ld_r4 {A B C D S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ (B ⋆ (C ⋆ (D ⋆ S)))) m) (hl : ∀ {m1}, S m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v :=
  k3_ld_r hm fun h1 => k3_ld_r h1 fun h2 => k3_ld_r h2 fun h3 => k3_ld_r h3 hl
private theorem k3_st_r4 {A B C D S S' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ (B ⋆ (C ⋆ (D ⋆ S)))) m)
    (hs : ∀ {m1}, S m1 → storeOk m1 t a ∧ S' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ (B ⋆ (C ⋆ (D ⋆ S')))) (storeMem m t a v) :=
  k3_st_r hm fun h1 => k3_st_r h1 fun h2 => k3_st_r h2 fun h3 => k3_st_r h3 hs

private theorem k3_st_whead {i : Nat} (v : BitVec 32) (hi : i < ks.whead.length)
    (hm : K3ShuffleMem E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oWHead) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K3ShuffleMem E kPtr { ks with whead := ks.whead.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oWHead) +
        BitVec.ofNat 64 (i32.bytes * i)) v) :=
  k3_st_r4 hm (store_array (t := i32) v (by decide) hi)
private theorem k3_st_wlink_even {i : Nat} (v : BitVec 32) (hl : ks.wnext.length = ks.wblit.length)
    (hi : i < ks.wnext.length) (hm : K3ShuffleMem E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oWLink) + BitVec.ofNat 64 (i32.bytes * (2 * i))) ∧
    K3ShuffleMem E kPtr { ks with wnext := ks.wnext.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oWLink) +
        BitVec.ofNat 64 (i32.bytes * (2 * i))) v) := by
  have hi2 : 2 * i < (kittenInterleave ks.wnext ks.wblit).length := by
    rw [kittenInterleave_length hl]; exact Nat.mul_lt_mul_of_pos_left hi (by decide)
  have hr := k3_st_r4 hm fun h1 => k3_st_r h1 (store_array (t := i32) v (by decide) hi2)
  rw [kittenInterleave_set_even v hl hi] at hr; exact hr
private theorem k3_st_wtail {i : Nat} (v : BitVec 32) (hi : i < ks.wtail.length)
    (hm : K3ShuffleMem E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oWTail) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K3ShuffleMem E kPtr { ks with wtail := ks.wtail.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oWTail) +
        BitVec.ofNat 64 (i32.bytes * i)) v) :=
  k3_st_r4 hm fun h1 => k3_st_r h1 fun h2 => k3_st_r h2 (store_array (t := i32) v (by decide) hi)
private theorem k3_ld_units {i : Nat} (hi : i < ks.units.length) (hm : K3ShuffleMem E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oUnits) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.units[i]'hi) :=
  k3_ld_r4 hm fun h1 => k3_ld_r h1 fun h2 => k3_ld_r h2 fun h3 =>
    k3_ld_r h3 (loadVal_array (by decide) hi)
private theorem k3_st_units {i : Nat} (v : BitVec 32) (hi : i < ks.units.length)
    (hm : K3ShuffleMem E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oUnits) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K3ShuffleMem E kPtr { ks with units := ks.units.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oUnits) +
        BitVec.ofNat 64 (i32.bytes * i)) v) :=
  k3_st_r4 hm fun h1 => k3_st_r h1 fun h2 => k3_st_r h2 fun h3 =>
    k3_st_r h3 (store_array (t := i32) v (by decide) hi)
private theorem k3_ld_arena {i : Nat} (hi : i < ks.arena.length) (hm : K3ShuffleMem E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.arena[i]'hi) :=
  k3_ld_r4 hm fun h1 => k3_ld_r4 h1 (loadVal_array (by decide) hi)
private theorem k3_st_arena {i : Nat} (v : BitVec 32) (hi : i < ks.arena.length)
    (hm : K3ShuffleMem E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    K3ShuffleMem E kPtr { ks with arena := ks.arena.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
        BitVec.ofNat 64 (i32.bytes * i)) v) :=
  k3_st_r4 hm fun h1 => k3_st_r4 h1 (store_array (t := i32) v (by decide) hi)

private theorem k3_addr32_4 (base : BitVec 64) (idx : BitVec 32) {n : Nat} (hn : idx.toNat = n) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <|
    (Common.bv64_mul4_eq (idx.setWidth 64)).symm.trans (by rw [bv32_setWidth64_toNat, hn]; rfl)
private theorem k3_jnz_ult32 {a b : BitVec 32} {e₁ e₂ : Expr Val Cont []}
    (hT : a.toNat < b.toNat → wp Γ Q X e₁ m) (hF : b.toNat ≤ a.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i32 .bool rfl, (.var a, .var b, ())⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem k3_jnz_ne32 {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont []}
    (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne i32 .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))
private theorem k3_wp_addr32 {base : BitVec 64} {idx : BitVec 32} {n : Nat}
    {k : Tup Val [i64] → Expr Val Cont []} (hn : idx.toNat = n)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * n), ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl (k3_addr32_4 base idx hn ▸ hk)
private theorem k3_wp_ld32 {base : BitVec 64} {idx : BitVec 32} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont []} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 => .load i32 (.var p2.1) k) m :=
  k3_wp_addr32 hn (head_wp_load rfl hl hk)
private theorem k3_wp_st32 {base : BitVec 64} {idx : BitVec 32} {n : Nat}
    {v : Arg Val i32} {val : BitVec 32} {P' : Mem 64 → Prop} {k : Expr Val Cont []}
    (hn : idx.toNat = n) (hv : v.val = val)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) ∧
      P' (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) val))
    (hk : ∀ m', P' m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 => .store v (.var p2.1) k) m :=
  k3_wp_addr32 hn ⟨hs.1, hk _ (hv ▸ hs.2)⟩
private theorem k3_wp_shl1_st32 {base : BitVec 64} {prev : BitVec 32} {u : Nat}
    {v : Arg Val i32} {val : BitVec 32} {P' : Mem 64 → Prop} {k : Expr Val Cont []}
    (hu : (prev <<< (1 : Nat)).toNat = 2 * u) (hv : v.val = val)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * (2 * u))) ∧
      P' (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * (2 * u))) val))
    (hk : ∀ m', P' m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.shl i32, (.var prev, .imm 1, ())⟩ fun p0 =>
      .let_ ⟨.zext 32 64, (.var p0.1, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 => .store v (.var p3.1) k) m :=
  head_wp_shl_imm rfl rfl (k3_wp_st32 hu hv hs hk)
end MemHeadKit

/-! ## 5. Extracted Loop Sub-Expressions -/

c0_subexpr_slice! k3shQueueLoopSub from kitten_shuffle_clauses_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group]
  cut [k_rest at [body 0, to_jnz, jnzF]]

c0_subexpr! k3shQueueBodySub from kitten_shuffle_clauses_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzT, letSkip 9]

c0_subexpr_slice! k3shWatchesLoopSub from kitten_shuffle_clauses_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group]
  cut [k_rest at [body 0, to_jnz, jnzF]]

c0_subexpr! k3shCollectIfSub from kitten_shuffle_clauses_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzT,
   to_group]

c0_subexpr! k3shFyLoopSub from k3shCollectIfSub at
  [to_group, body 0, to_group, body 0, to_group, entry, to_jnz, jnzT, to_jnz, jnzT]

c0_subexpr! k3shUnitsLoopSub from kitten_shuffle_clauses_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
   to_group]

@[expose, reducible] public noncomputable def k3shFyLoopExpr
    (wheadPtr wlinkPtr wtailPtr arenaPtr : Val i64)
    (alen lit cnt : Val i32) (rng0 : Val i64) (J : Cont [i64]) : Expr Val Cont [] :=
  k3shFyLoopSub wheadPtr wlinkPtr wtailPtr arenaPtr alen rng0 lit cnt (J, ())

@[expose, reducible] public noncomputable def k3shCollectIfExpr
    (wheadPtr wlinkPtr wtailPtr arenaPtr : Val i64)
    (alen room w0 lit : Val i32) (rng0 : Val i64) (J : Cont [i64, i32]) : Expr Val Cont [] :=
  k3shCollectIfSub wheadPtr wlinkPtr wtailPtr arenaPtr alen room (J, ()) rng0 lit w0

@[expose, reducible] public noncomputable def k3shWatchesLoopExpr
    (wheadPtr wlinkPtr wtailPtr arenaPtr : Val i64)
    (alen room nl : Val i32) (rng0 : Val i64)
    (rest : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  k3shWatchesLoopSub wheadPtr wlinkPtr wtailPtr arenaPtr rng0 alen room nl rest

@[expose, reducible] public noncomputable def k3shQueueBodyExpr
    (kPtr qprevPtr qnextPtr qstampPtr : Val i64)
    (nv qs : Val i32) (Jloop : Cont [i64, i32]) (rng1 : Val i64) (idx : Val i32) :
    Expr Val Cont [] :=
  k3shQueueBodySub kPtr nv qprevPtr qnextPtr qstampPtr (Jloop, ()) qs rng1 idx

@[expose, reducible] public noncomputable def k3shQueueLoopExpr
    (kPtr qprevPtr qnextPtr qstampPtr : Val i64)
    (nv : Val i32) (seed : Val i64) (rest : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  k3shQueueLoopSub seed kPtr nv qprevPtr qnextPtr qstampPtr rest

@[expose, reducible] public noncomputable def k3shUnitsLoopExpr
    (unitsPtr : Val i64) (nunits : Val i32)
    (rng0 : Val i64) : Expr Val Cont [] :=
  k3shUnitsLoopSub unitsPtr rng0 nunits

/-! ## 6. RNG Step, Shared RNG-Branch & Units Loop Lemma -/

public theorem k3sh_wp_rng_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (rng : BitVec 64) (n : BitVec 32) (k : BitVec 64 → BitVec 32 → Expr Val Cont rs)
    (hk : let rng' := rng * 6364136223846793005#64 + 1442695040888963407#64
      let idx := ((BitVec.setWidth 64 n * (rng' >>> (32 : Nat))) >>> (32 : Nat)).setWidth 32
      wp Γ Q X (k rng' idx) m) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var rng, Arg.imm 6364136223846793005, ()) } fun p_92 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p_92.fst, Arg.imm 1442695040888963407, ()) } fun p_93 =>
      Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var n, ()) } fun p =>
      Expr.let_
        { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 32, ()) } fun p_94 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.lshr i64,
          args := (Arg.var p_93.fst, Arg.var p_94.fst, ()) } fun p_95 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p.fst, Arg.var p_95.fst, ()) } fun p =>
      Expr.let_
        { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 32, ()) } fun p_96 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.lshr i64,
          args := (Arg.var p.fst, Arg.var p_96.fst, ()) } fun p =>
      Expr.let_
        { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p.fst, ()) } fun p =>
      k p_93.fst p.fst) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_lshr_imm rfl (by decide) <|
    head_wp_mul rfl rfl <| head_wp_sext rfl (by decide) <|
    head_wp_lshr_imm rfl (by decide) <| head_wp_trunc rfl (by decide) hk

private theorem k3_wp_rng_branch {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {rng : BitVec 64} {idx : BitVec 32}
    {body : Tup Cont [[i64, i32]] → Tup Val [i64, i32] → Expr Val Cont []}
    (hbody : ∀ (J1 : Cont [i64, i32]) (rng1 : BitVec 64) (j1 : BitVec 32),
      (0 < idx.toNat → j1.toNat < idx.toNat) → (idx.toNat = 0 → j1 = 0#32) →
      wp Γ Q X (body (J1, ()) (rng1, j1, ())) m) :
    wp Γ Q X
      (Expr.group (fun Js1 => Blocks.cons (body Js1) Blocks.nil) fun Js =>
        .let_ ⟨.cmp .ne i32 .bool rfl, (.var idx, .imm 0, ())⟩ fun p2 =>
        .jnz (.var p2.1)
          (.let_ ⟨.mul i64, (.var rng, .imm 6364136223846793005, ())⟩ fun p3 =>
          .let_ ⟨.add i64, (.var p3.1, .imm 1442695040888963407, ())⟩ fun p4 =>
          .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p =>
          .let_ ⟨.sext 32 64, (.imm 32, ())⟩ fun p5 =>
          .let_ ⟨.lshr i64, (.var p4.1, .var p5.1, ())⟩ fun p6 =>
          .let_ ⟨.mul i64, (.var p.1, .var p6.1, ())⟩ fun p =>
          .let_ ⟨.sext 32 64, (.imm 32, ())⟩ fun p7 =>
          .let_ ⟨.lshr i64, (.var p.1, .var p7.1, ())⟩ fun p =>
          .let_ ⟨.trunc 64 32, (.var p.1, ())⟩ fun p =>
          .jump Js.1 (.var p4.1, .var p.1, ()))
          (.jump Js.1 (.var rng, .imm 0, ()))) m := by
  refine wp_join_state (α := BitVec 64 × BitVec 32) (fun s => (s.1, s.2, ()))
    (fun s m1 => m1 = m ∧ (0 < idx.toNat → s.2.toNat < idx.toNat) ∧ (idx.toNat = 0 → s.2 = 0#32))
    (fun J1 s m1 h => h.1 ▸ hbody J1 s.1 s.2 h.2.1 h.2.2) fun J1 hJ1 => ?_
  refine k3_jnz_ne32 (va := idx) (vb := 0#32) rfl rfl (fun hne => ?_) (fun heq => ?_)
  · have hpos : 0 < idx.toNat := Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
    refine k3sh_wp_rng_step rng idx (fun r' j' => .jump J1 (.var r', .var j', ())) ?_
    exact hJ1 (_, _) m ⟨rfl, fun _ => k3_rng_idx_lt hpos _, fun hz => absurd hz (Nat.ne_of_gt hpos)⟩
  · exact hJ1 (rng, 0#32) m ⟨rfl, fun hp => absurd hp (by rw [heq]; decide), fun _ => rfl⟩

public theorem k3sh_units_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {rng0 : BitVec 64} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hm0 : K3ShuffleMem E kPtr ks Rtail m0)
    (hcont : ∀ (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nassump = ks.nassump →
      ks'.nv = ks.nv → ks'.nc = ks.nc → ks'.acap = ks.acap → ks'.hdrTail = ks.hdrTail →
      K3ShuffleMem E kPtr ks' Rtail m' → Q () m') :
    wp Γ Q X
      (k3shUnitsLoopExpr (kPtr + BitVec.ofNat 64 (4 * E.oUnits))
        (ks.hdrTail[4]?.getD 0#32) rng0) m0 := by
  have hcl0 := kittenInv_clauses_at hE hinv hmv
  let nunits := ks.hdrTail[4]?.getD 0#32
  have hnu_le : nunits.toNat ≤ E.effV := hcl0.nunits_le
  have heff_b := kittenSub_effV_bounds hE
  unfold k3shUnitsLoopExpr k3shUnitsLoopSub
  refine wp_while_state (α := BitVec 64 × BitVec 32 × List (BitVec 32))
    (fun s => (s.1, s.2.1, ())) (fun s => nunits.toNat - s.2.1.toNat)
    (fun s mc => s.2.1.toNat ≤ nunits.toNat ∧ KittenInv E.cap P { ks with units := s.2.2 } ∧
      K3ShuffleMem E kPtr { ks with units := s.2.2 } Rtail mc)
    (fun J hJ => hJ (rng0, 0#32, ks.units) m0 ⟨Nat.zero_le _, hinv, hm0⟩) ?_
  intro J s mc ⟨_, hinv_u, hmc⟩ hstep
  have hsh_u := kittenInv_shapes_at hE hinv_u hmv
  refine k3_jnz_ult32 (fun hui_lt => ?_) (fun _ => ?_)
  · dsimp only at hui_lt
    refine k3_wp_rng_branch fun _ rng1 j1 hj_lt hj0 => ?_
    refine wp_join0 (fun m2 => ∃ un' : List (BitVec 32),
      KittenInv E.cap P { ks with units := un' } ∧
      K3ShuffleMem E kPtr { ks with units := un' } Rtail m2) ?_ ?_
    · intro _ m2 ⟨un', hinv', hm2⟩
      have hui1 : (s.2.1 + 1#32).toNat = s.2.1.toNat + 1 := Common.bv32_add1_toNat
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hui_lt) hnu_le)
          (Nat.lt_of_le_of_lt heff_b.2.1 (by decide)))
      exact head_wp_add rfl rfl <| hstep (rng1, s.2.1 + 1#32, un') m2
        (by dsimp only; rw [hui1]; exact Nat.sub_lt_sub_left hui_lt (Nat.lt_succ_self _))
        ⟨by dsimp only; rw [hui1]; exact Nat.succ_le_of_lt hui_lt, hinv', hm2⟩
    · intro J2 hJ2
      refine k3_jnz_ne32 rfl rfl (fun hne => ?_) (fun _ => hJ2 mc ⟨s.2.2, hinv_u, hmc⟩)
      have hui_pos : 0 < s.2.1.toNat := Nat.pos_of_ne_zero fun hz =>
        hne ((hj0 hz).trans (BitVec.eq_of_toNat_eq hz).symm)
      have hj1_lt_ui : j1.toNat < s.2.1.toNat := hj_lt hui_pos
      have hj1_lt_nu : j1.toNat < nunits.toNat := Nat.lt_trans hj1_lt_ui hui_lt
      have hui_len : s.2.1.toNat < s.2.2.length :=
        hsh_u.units_len.symm ▸ Nat.lt_of_lt_of_le hui_lt hnu_le
      have hj1_len : j1.toNat < s.2.2.length := Nat.lt_trans hj1_lt_ui hui_len
      refine k3_wp_ld32 rfl (k3_ld_units hui_len hmc) <| k3_wp_addr32 rfl <|
        k3_wp_ld32 rfl (k3_ld_units hj1_len hmc) <|
        head_wp_store rfl rfl (k3_st_units (s.2.2[j1.toNat]'hj1_len) hui_len hmc) fun m1 hm1 =>
        k3_wp_st32 rfl rfl (k3_st_units (s.2.2[s.2.1.toNat]'hui_len)
          (by rw [List.length_set]; exact hj1_len) hm1) fun m2 hm2 => ?_
      have hinv_sw := kittenInv_units_swap hinv_u hui_lt hj1_lt_nu
      rw [List.getElem?_eq_getElem hj1_len, List.getElem?_eq_getElem hui_len,
        Option.getD_some, Option.getD_some] at hinv_sw
      exact hJ2 m2 ⟨_, hinv_sw, hm2⟩
  · exact hcont { ks with units := s.2.2 } mc hinv_u hmv rfl rfl rfl rfl rfl hmc

/-! ## 7. Relink & Fisher-Yates Loop Lemma -/

private theorem k3sh_nodup_of_flatten {α : Type} :
    ∀ (xs : List (List α)), xs.flatten.Nodup → ∀ x ∈ xs, x.Nodup
  | [], _, _, hx => nomatch hx
  | _ :: ys, hnd, x, hx => by
    have h := List.nodup_append.mp (List.flatten_cons ▸ hnd)
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact k3sh_nodup_of_flatten ys h.2.1 x hmem

private theorem k3sh_nodup_inj {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, _ => fun _ => rfl
  | _ :: _, hnd, 0, _ + 1, _, hj => fun heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) (List.nodup_cons.mp hnd).1
  | _ :: _, hnd, _ + 1, 0, hi, _ => fun heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
      (List.nodup_cons.mp hnd).1
  | _ :: _, hnd, _ + 1, _ + 1, _, _ => fun heq => by
    congr 1; exact k3sh_nodup_inj (List.nodup_cons.mp hnd).2 _ _ heq

private theorem k3sh_wchain_nodup {ks : KittenState} (hw : KittenWatchesOk ks)
    (hwn : ks.wnext.length < 2 ^ 32) {l : Nat} (hl : l < 2 * ks.nv.toNat) {ws : List Nat}
    (hchain : KittenWChain ks.wnext (ks.whead[l]?.getD 0xFFFFFFFF#32) ws) : ws.Nodup := by
  obtain ⟨chains, _, hcl, hnd, _, hwc, _⟩ := hw
  have hl_ch : l < chains.length := hcl.symm ▸ hl
  have heq := k1_wchain_unique hwn hchain (hwc l hl).1
  rw [List.getElem?_eq_getElem hl_ch, Option.getD_some] at heq
  exact heq ▸ k3sh_nodup_of_flatten chains hnd _ (List.getElem_mem hl_ch)

private theorem k3sh_inv_relink {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 : KittenState}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    {l : Nat} (hl : l < 2 * ks0.nv.toNat) {ws ws' : List Nat}
    (hchain : KittenWChain ks0.wnext (ks0.whead[l]?.getD 0xFFFFFFFF#32) ws)
    (hperm : ws'.Perm ws) (hne : ws' ≠ [])
    {wnext' : List (BitVec 32)} (hwn_len : wnext'.length = ks0.wnext.length)
    (hchain' : KittenWChain wnext' (BitVec.ofNat 32 (ws'.head hne)) ws')
    (hframe : ∀ w, w ∉ ws → wnext'[w]? = ks0.wnext[w]?)
    {ar : List (BitVec 32)} (har_len : ar.length = E.acap)
    (har_old : ∀ j < ks0.alen.toNat, ar[j]? = ks0.arena[j]?) :
    KittenInv E.cap P { ks0 with
      arena := ar, wnext := wnext',
      whead := ks0.whead.set l (BitVec.ofNat 32 (ws'.head hne)),
      wtail := ks0.wtail.set l (BitVec.ofNat 32 (ws'.getLast hne)) } := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hwn_lt : ks0.wnext.length < 2 ^ 32 := by
    rw [hsh0.wnext_len]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (kittenSub_maxCl_bounds hE).2) (by decide)
  have hinv_ar := kittenInv_arena_above hinv0 (har_len.trans hsh0.arena_len.symm) har_old
  have hw' := kittenWatchesOk_relink hinv_ar.watches hwn_lt hl hchain hperm hne hchain' hframe
  exact ⟨hinv_ar.heff,
    { hinv_ar.shapes with
      whead_len := by rw [List.length_set, hinv_ar.shapes.whead_len]
      wnext_len := hwn_len.trans hinv_ar.shapes.wnext_len
      wtail_len := by rw [List.length_set, hinv_ar.shapes.wtail_len] },
    { hinv_ar.clauses with }, hw', { hinv_ar.assign with }, hinv_ar.reasons⟩

public theorem k3sh_fy_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 : KittenState} {ar0 : List (BitVec 32)} {alen lit cnt : BitVec 32}
    {rng0 : BitVec 64} {ws : List Nat} {J : Cont [i64]}
    {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (halen : alen = ks0.alen) (hlit : lit.toNat < 2 * ks0.nv.toNat)
    (hcnt_ge2 : 2 ≤ cnt.toNat) (hws_len : ws.length = cnt.toNat)
    (hfit : alen.toNat + cnt.toNat ≤ E.acap) (har0_len : ar0.length = E.acap)
    (har0_old : ∀ j < ks0.alen.toNat, ar0[j]? = ks0.arena[j]?)
    (har0_ws : ∀ t (ht : t < cnt.toNat),
      ar0[alen.toNat + t]? = some (BitVec.ofNat 32 (ws[t]'(hws_len.symm ▸ ht))))
    (hchain : KittenWChain ks0.wnext (ks0.whead[lit.toNat]?.getD 0xFFFFFFFF#32) ws)
    (hm0 : K3ShuffleMem E kPtr { ks0 with arena := ar0 } Rtail m0)
    (hJ : ∀ (rng' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nassump = ks0.nassump →
      ks'.nv = ks0.nv → ks'.nc = ks0.nc → ks'.acap = ks0.acap → ks'.alen = ks0.alen →
      ks'.hdrTail = ks0.hdrTail →
      K3ShuffleMem E kPtr ks' Rtail m' → J (rng', ()) m') :
    wp Γ Q X
      (k3shFyLoopExpr (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
        (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena)) alen lit cnt rng0 J) m0 := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have hac_32 : E.acap < 2 ^ 32 := Nat.lt_trans (kittenSub_acap_bounds hE).2 (by decide)
  have h2mc_30 : 2 * E.maxCl < 2 ^ 30 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (kittenSub_maxCl_bounds hE).2) (by decide)
  have h2mc_32 : 2 * E.maxCl < 2 ^ 32 := Nat.lt_trans h2mc_30 (by decide)
  have hwn_lt : ks0.wnext.length < 2 ^ 32 := hsh0.wnext_len.symm ▸ h2mc_32
  have hws_nd : ws.Nodup := k3sh_wchain_nodup hinv0.watches hwn_lt hlit hchain
  have hw0_bnd : ∀ w ∈ ws, w < 2 * E.maxCl := fun w hw =>
    hsh0.wnext_len ▸ k1_wchain_lt_length hchain w hw
  have har0_len_s : ((ar0.drop alen.toNat).take cnt.toNat).length = cnt.toNat := by
    rw [List.length_take, List.length_drop, har0_len, Nat.min_eq_left (Nat.le_sub_of_add_le' hfit)]
  have har0_perm : (((ar0.drop alen.toNat).take cnt.toNat).map BitVec.toNat).Perm ws := by
    have heq : ((ar0.drop alen.toNat).take cnt.toNat).map BitVec.toNat = ws := by
      apply List.ext_getElem (by rw [List.length_map, har0_len_s, hws_len])
      intro t ht1 _
      have ht_c : t < cnt.toNat := by rw [List.length_map, har0_len_s] at ht1; exact ht1
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
      have hta : alen.toNat + t < ar0.length :=
        har0_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht_c alen.toNat) hfit
      have hg := Option.some.inj ((List.getElem?_eq_getElem hta).symm.trans (har0_ws t ht_c))
      have hw_t := hw0_bnd _ (List.getElem_mem (hws_len.symm ▸ ht_c))
      rw [hg, bv32_ofNat_toNat (Nat.lt_trans hw_t h2mc_32)]
    rw [heq]
  have hwh_lt : lit.toNat < ks0.whead.length :=
    hsh0.whead_len.symm ▸ Nat.lt_of_lt_of_le hlit (Nat.mul_le_mul_left 2 hcl0.nv_le)
  have hwt_lt : lit.toNat < ks0.wtail.length :=
    hsh0.wtail_len.symm ▸ Nat.lt_of_lt_of_le hlit (Nat.mul_le_mul_left 2 hcl0.nv_le)
  have hal_nat : alen.toNat = ks0.alen.toNat := congrArg BitVec.toNat halen
  unfold k3shFyLoopExpr k3shFyLoopSub
  refine wp_while_state (α := BitVec 64 × BitVec 32 × List (BitVec 32))
    (fun s => (s.1, s.2.1, ())) (fun s => cnt.toNat - s.2.1.toNat)
    (fun s mc => s.2.1.toNat ≤ cnt.toNat ∧ s.2.2.length = E.acap ∧
      (∀ j < ks0.alen.toNat, s.2.2[j]? = ks0.arena[j]?) ∧
      (((s.2.2.drop alen.toNat).take cnt.toNat).map BitVec.toNat).Perm ws ∧
      K3ShuffleMem E kPtr { ks0 with arena := s.2.2 } Rtail mc)
    (fun Js hJs => hJs (rng0, 0#32, ar0) m0 ⟨Nat.zero_le _, har0_len, har0_old, har0_perm, hm0⟩) ?_
  intro Js s mc ⟨_, har_len, har_old, har_perm, hmc⟩ hloop
  refine k3_jnz_ult32 (fun hkk_lt => ?_) (fun _ => ?_)
  · dsimp only at hkk_lt
    refine k3_wp_rng_branch fun _ rng1 j1 hj_lt hj0 => ?_
    refine wp_join0 (fun m2 => ∃ ar' : List (BitVec 32), ar'.length = E.acap ∧
      (∀ j < ks0.alen.toNat, ar'[j]? = ks0.arena[j]?) ∧
      (((ar'.drop alen.toNat).take cnt.toNat).map BitVec.toNat).Perm ws ∧
      K3ShuffleMem E kPtr { ks0 with arena := ar' } Rtail m2) ?_ ?_
    · intro _ m2 ⟨ar', har'_len, har'_old, har'_perm, hm2⟩
      have hkk1 : (s.2.1 + 1#32).toNat = s.2.1.toNat + 1 := Common.bv32_add1_toNat
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hkk_lt)
          (Nat.le_trans (Nat.le_add_left _ _) hfit)) hac_32)
      exact head_wp_add rfl rfl <| hloop (rng1, s.2.1 + 1#32, ar') m2
        (by dsimp only; rw [hkk1]; exact Nat.sub_lt_sub_left hkk_lt (Nat.lt_succ_self _))
        ⟨by dsimp only; rw [hkk1]; exact Nat.succ_le_of_lt hkk_lt, har'_len, har'_old,
          har'_perm, hm2⟩
    · intro J2 hJ2
      refine k3_jnz_ne32 rfl rfl (fun hne => ?_)
        (fun _ => hJ2 mc ⟨s.2.2, har_len, har_old, har_perm, hmc⟩)
      have hkk_pos : 0 < s.2.1.toNat := Nat.pos_of_ne_zero fun hz =>
        hne ((hj0 hz).trans (BitVec.eq_of_toNat_eq hz).symm)
      have hj1_cnt : j1.toNat < cnt.toNat := Nat.lt_trans (hj_lt hkk_pos) hkk_lt
      have hkk_ar : alen.toNat + s.2.1.toNat < s.2.2.length :=
        har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkk_lt alen.toNat) hfit
      have hj1_ar : alen.toNat + j1.toNat < s.2.2.length :=
        har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj1_cnt alen.toNat) hfit
      have hal_kk : (alen + s.2.1).toNat = alen.toNat + s.2.1.toNat :=
        Common.bv32_add_toNat (Nat.lt_trans (har_len ▸ hkk_ar) hac_32)
      have hal_j1 : (alen + j1).toNat = alen.toNat + j1.toNat :=
        Common.bv32_add_toNat (Nat.lt_trans (har_len ▸ hj1_ar) hac_32)
      refine head_wp_add rfl rfl <| k3_wp_ld32 hal_kk (k3_ld_arena hkk_ar hmc) <|
        head_wp_add rfl rfl <| k3_wp_addr32 hal_kk <|
        head_wp_add rfl rfl <| k3_wp_ld32 hal_j1 (k3_ld_arena hj1_ar hmc) <|
        head_wp_store rfl rfl
          (k3_st_arena (s.2.2[alen.toNat + j1.toNat]'hj1_ar) hkk_ar hmc) fun m1 hm1 =>
        head_wp_add rfl rfl <| k3_wp_st32 hal_j1 rfl
          (k3_st_arena (s.2.2[alen.toNat + s.2.1.toNat]'hkk_ar)
            (by rw [List.length_set]; exact hj1_ar) hm1) fun m2 hm2 => ?_
      have hsw := k3_slice_swap_perm (ar := s.2.2) (off := alen.toNat) (n := cnt.toNat)
        (i := s.2.1.toNat) (j := j1.toNat) (har_len.symm ▸ hfit) hkk_lt hj1_cnt
      refine hJ2 m2 ⟨_, by rw [List.length_set, List.length_set, har_len], fun j hj => ?_,
        hsw.trans har_perm, hm2⟩
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (hal_nat.symm ▸ hj)
          (Nat.le_add_right _ _))),
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (hal_nat.symm ▸ hj)
          (Nat.le_add_right _ _)))]
      exact har_old j hj
  · have h0_cnt : 0 < cnt.toNat := Nat.lt_of_lt_of_le (by decide) hcnt_ge2
    have hal_lt : alen.toNat < s.2.2.length :=
      har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left h0_cnt alen.toNat) hfit
    refine k3_wp_ld32 rfl (k3_ld_arena hal_lt hmc) <|
      k3_wp_st32 rfl rfl (k3_st_whead (ks := { ks0 with arena := s.2.2 })
        (s.2.2[alen.toNat]'hal_lt) hwh_lt hmc) fun m1 hm1 => ?_
    let ws' := ((s.2.2.drop alen.toNat).take cnt.toNat).map BitVec.toNat
    have hws'_len : ws'.length = cnt.toNat := by
      dsimp only [ws']; rw [List.length_map, List.length_take, List.length_drop, har_len,
        Nat.min_eq_left (Nat.le_sub_of_add_le' hfit)]
    have hws'_nd : ws'.Nodup := har_perm.nodup_iff.mpr hws_nd
    have hw_bnd : ∀ w ∈ ws', w < 2 * E.maxCl := fun w hw => hw0_bnd w (har_perm.mem_iff.mp hw)
    have hne : ws' ≠ [] := List.ne_nil_of_length_pos (hws'_len.symm ▸ h0_cnt)
    have har_ws' : ∀ t (ht : t < cnt.toNat),
        s.2.2[alen.toNat + t]? = some (BitVec.ofNat 32 (ws'[t]'(hws'_len.symm ▸ ht))) := by
      intro t ht
      have hta : alen.toNat + t < s.2.2.length :=
        har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht alen.toNat) hfit
      rw [List.getElem?_eq_getElem hta, Option.some.injEq]; dsimp only [ws']
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    have hfirst : s.2.2[alen.toNat]'hal_lt = BitVec.ofNat 32 (ws'[0]'(hws'_len.symm ▸ h0_cnt)) := by
      have h0 := har_ws' 0 h0_cnt
      rw [Nat.add_zero, List.getElem?_eq_getElem hal_lt, Option.some.injEq] at h0; exact h0
    let wh1 := ks0.whead.set lit.toNat (s.2.2[alen.toNat]'hal_lt)
    refine wp_while_state (α := BitVec 32 × BitVec 32 × List (BitVec 32))
      (fun r => (r.1, r.2.1, ())) (fun r => cnt.toNat - r.1.toNat)
      (fun r mr => 1 ≤ r.1.toNat ∧ r.1.toNat ≤ cnt.toNat ∧
        r.2.1 = BitVec.ofNat 32 (ws'[r.1.toNat - 1]?.getD 0) ∧ r.2.2.length = 2 * E.maxCl ∧
        (∀ t, t + 1 < r.1.toNat →
          r.2.2[ws'[t]?.getD 0]? = some (BitVec.ofNat 32 (ws'[t + 1]?.getD 0))) ∧
        (∀ u, (∀ t, t + 1 < r.1.toNat → u ≠ ws'[t]?.getD 0) → r.2.2[u]? = ks0.wnext[u]?) ∧
        K3ShuffleMem E kPtr { ks0 with arena := s.2.2, whead := wh1, wnext := r.2.2 } Rtail mr)
      (fun Jr hJr => hJr (1#32, s.2.2[alen.toNat]'hal_lt, ks0.wnext) m1 ?_) ?_
    · have hp0 : ws'[1 - 1]?.getD 0 = ws'[0]'(hws'_len.symm ▸ h0_cnt) := by
        rw [Nat.sub_self, List.getElem?_eq_getElem (hws'_len.symm ▸ h0_cnt), Option.getD_some]
      dsimp only
      exact ⟨Nat.le_refl 1, Nat.le_trans (by decide) hcnt_ge2,
        by change _ = BitVec.ofNat 32 (ws'[1 - 1]?.getD 0); rw [hp0, hfirst], hsh0.wnext_len,
        fun _ ht => absurd ht (Nat.not_lt.mpr (Nat.le_add_left 1 _)), fun _ _ => rfl, hm1⟩
    · intro Jr r mr ⟨hkk1, hkk_le, hpw_eq, hwn_len, hstep, hframe, hmr⟩ hloop2
      have hkm1_lt : r.1.toNat - 1 < ws'.length :=
        hws'_len.symm ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hkk1 Nat.one_pos) hkk_le
      have hpm1_lt : ws'[r.1.toNat - 1]'hkm1_lt < 2 * E.maxCl := hw_bnd _ (List.getElem_mem hkm1_lt)
      have hprev_eq : ws'[r.1.toNat - 1]?.getD 0 = ws'[r.1.toNat - 1]'hkm1_lt := by
        rw [List.getElem?_eq_getElem hkm1_lt, Option.getD_some]
      have hprev_to : r.2.1.toNat = ws'[r.1.toNat - 1]'hkm1_lt := by
        rw [hpw_eq, hprev_eq, bv32_ofNat_toNat (Nat.lt_trans hpm1_lt h2mc_32)]
      have hprev_shl : (r.2.1 <<< (1 : Nat)).toNat = 2 * ws'[r.1.toNat - 1]'hkm1_lt := by
        rw [Common.bv32_shl1_nat_toNat (by
          rw [hprev_to]; exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hpm1_lt (by decide))
            (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h2mc_30 (by decide)) (by decide))), hprev_to]
      have hwl_eq : r.2.2.length = ks0.wblit.length := hwn_len.trans hsh0.wblit_len.symm
      refine k3_jnz_ult32 (fun hkk_lt => ?_) (fun hkk_ge => ?_)
      · dsimp only at hkk_lt
        have hkk_ar : alen.toNat + r.1.toNat < s.2.2.length :=
          har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkk_lt alen.toNat) hfit
        have hal_kk : (alen + r.1).toNat = alen.toNat + r.1.toNat :=
          Common.bv32_add_toNat (Nat.lt_trans (har_len ▸ hkk_ar) hac_32)
        have hcur_eq : s.2.2[alen.toNat + r.1.toNat]'hkk_ar =
            BitVec.ofNat 32 (ws'[r.1.toNat]'(hws'_len.symm ▸ hkk_lt)) :=
          Option.some.inj ((List.getElem?_eq_getElem hkk_ar).symm.trans (har_ws' r.1.toNat hkk_lt))
        have hkk1_to : (r.1 + 1#32).toNat = r.1.toNat + 1 := Common.bv32_add1_toNat
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hkk_lt)
            (Nat.le_trans (Nat.le_add_left _ _) hfit)) hac_32)
        refine head_wp_add rfl rfl <| k3_wp_ld32 hal_kk (k3_ld_arena hkk_ar hmr) <|
          k3_wp_shl1_st32 hprev_shl rfl (k3_st_wlink_even (s.2.2[alen.toNat + r.1.toNat]'hkk_ar)
            hwl_eq (hwn_len.symm ▸ hpm1_lt) hmr) fun m2 hm2 => head_wp_add rfl rfl ?_
        let wn' := r.2.2.set (ws'[r.1.toNat - 1]'hkm1_lt) (s.2.2[alen.toNat + r.1.toNat]'hkk_ar)
        refine hloop2 (r.1 + 1#32, s.2.2[alen.toNat + r.1.toNat]'hkk_ar, wn') m2
          (by dsimp only; rw [hkk1_to]; exact Nat.sub_lt_sub_left hkk_lt (Nat.lt_succ_self _)) ?_
        have hp_next : ws'[(r.1 + 1#32).toNat - 1]?.getD 0 =
            ws'[r.1.toNat]'(hws'_len.symm ▸ hkk_lt) :=
          by rw [hkk1_to, Nat.add_sub_cancel, List.getElem?_eq_getElem (hws'_len.symm ▸ hkk_lt),
            Option.getD_some]
        refine ⟨by dsimp only; rw [hkk1_to]; exact Nat.le_add_left 1 _,
          by dsimp only; rw [hkk1_to]; exact Nat.succ_le_of_lt hkk_lt,
          by dsimp only; rw [hcur_eq, hp_next], by rw [List.length_set, hwn_len],
          fun t ht => ?_, fun u hu => ?_, hm2⟩
        · dsimp only at ht ⊢; rw [hkk1_to] at ht
          by_cases htk : t = r.1.toNat - 1
          · subst htk
            rw [Nat.sub_add_cancel hkk1, List.getElem?_eq_getElem (l := ws') hkm1_lt,
              List.getElem?_eq_getElem (l := ws') (hws'_len.symm ▸ hkk_lt),
              Option.getD_some, Option.getD_some,
              List.getElem?_set_self (hwn_len.symm ▸ hpm1_lt), hcur_eq]
          · have ht_lt_km1 : t < r.1.toNat - 1 :=
              Nat.lt_of_le_of_ne (Nat.le_sub_of_add_le (Nat.le_of_lt_succ ht)) htk
            have ht_lt : t < ws'.length := Nat.lt_trans ht_lt_km1 hkm1_lt
            rw [List.getElem?_eq_getElem (l := ws') ht_lt, Option.getD_some,
              List.getElem?_set_ne (fun heq => htk (k3sh_nodup_inj hws'_nd hkm1_lt ht_lt heq).symm)]
            have hs := hstep t (Nat.add_lt_of_lt_sub ht_lt_km1)
            rwa [List.getElem?_eq_getElem (l := ws') ht_lt, Option.getD_some] at hs
        · dsimp only at hu ⊢; rw [hkk1_to] at hu
          rw [List.getElem?_set_ne fun heq => by
            apply hu (r.1.toNat - 1) (by rw [Nat.sub_add_cancel hkk1]; exact Nat.lt_succ_self _)
            rw [List.getElem?_eq_getElem (l := ws') hkm1_lt, Option.getD_some]; exact heq.symm]
          exact hframe u fun t ht => hu t (Nat.lt_succ_of_lt ht)
      · dsimp only at hkk_ge
        have hkk_eq : r.1.toNat = cnt.toNat := Nat.le_antisymm hkk_le hkk_ge
        let wnext' := r.2.2.set (ws'[r.1.toNat - 1]'hkm1_lt) 0xFFFFFFFF#32
        let ks1 : KittenState := { ks0 with arena := s.2.2, whead := wh1, wnext := wnext' }
        refine k3_wp_shl1_st32 hprev_shl rfl (k3_st_wlink_even 0xFFFFFFFF#32 hwl_eq
          (hwn_len.symm ▸ hpm1_lt) hmr) fun m2 hm2 =>
          k3_wp_st32 rfl rfl (k3_st_wtail (ks := ks1) r.2.1 hwt_lt hm2) fun m3 hm3 => ?_
        have hfirst_hd : s.2.2[alen.toNat]'hal_lt = BitVec.ofNat 32 (ws'.head hne) := by
          rw [hfirst, List.head_eq_getElem]
        have hlast_eq : r.2.1 = BitVec.ofNat 32 (ws'.getLast hne) := by
          rw [hpw_eq, hprev_eq, List.getLast_eq_getElem]; congr 1; simp only [hws'_len, hkk_eq]
        have hchain' : KittenWChain wnext' (BitVec.ofNat 32 (ws'.head hne)) ws' := by
          refine k3_wchain_of_list (by rw [List.length_set, hwn_len]; exact h2mc_32) ws' hne
            (fun w hw => by rw [List.length_set, hwn_len]; exact hw_bnd w hw)
            (fun t ht => by
              have ht_lt : t < ws'.length := Nat.lt_of_succ_lt ht
              have ht_s1 : t + 1 < r.1.toNat := by rw [hkk_eq, ← hws'_len]; exact ht
              rw [List.getElem?_set_ne fun heq =>
                Nat.ne_of_lt (Nat.lt_sub_of_add_lt ht_s1)
                  (k3sh_nodup_inj hws'_nd hkm1_lt ht_lt heq).symm]
              have hs := hstep t ht_s1
              rwa [List.getElem?_eq_getElem (l := ws') ht_lt,
                List.getElem?_eq_getElem (l := ws') ht, Option.getD_some, Option.getD_some] at hs)
            (by
              dsimp only [wnext']
              have hidx : ws'.length - 1 = r.1.toNat - 1 := by rw [hws'_len, hkk_eq]
              have hlast_idx : ws'[ws'.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne)
                  Nat.one_pos) = ws'[r.1.toNat - 1]'hkm1_lt := by simp only [hidx]
              rw [hlast_idx, List.getElem?_set_self (hwn_len.symm ▸ hpm1_lt)])
        have hfr' : ∀ w, w ∉ ws → wnext'[w]? = ks0.wnext[w]? := fun w hw => by
          dsimp only [wnext']
          have hw' : w ∉ ws' := fun h => hw (har_perm.mem_iff.mp h)
          rw [List.getElem?_set_ne (j := w) fun heq => hw' (heq ▸ List.getElem_mem hkm1_lt)]
          exact hframe w fun t ht heq => by
            have ht_lt : t < ws'.length := Nat.lt_of_succ_lt (by rw [hws'_len, ← hkk_eq]; exact ht)
            rw [List.getElem?_eq_getElem (l := ws') ht_lt, Option.getD_some] at heq
            exact hw' (heq.symm ▸ List.getElem_mem ht_lt)
        have hinv' := k3sh_inv_relink hE hinv0 hmv0 hlit hchain har_perm hne
          (by rw [List.length_set, hwn_len, hsh0.wnext_len]) hchain' hfr' har_len har_old
        rw [← hfirst_hd, ← hlast_eq] at hinv'
        exact hJ s.1 _ m3 hinv' hmv0 rfl rfl rfl rfl rfl rfl hm3

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
