/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_shuffle_clauses
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ana
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K3Shrink
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Init
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# Pure Permutation, Watch-Relink, & Units-Swap Helpers for `kitten_shuffle_clauses`
  (`Proofs.Kitten.K3Shuffle`)

Provides:
1. `kittenWatchesOk_relink`: relinking one literal's watch chain in any permuted order keeps
   `KittenWatchesOk`.
2. `kittenInv_units_swap`: swapping two live entries of `units` keeps `KittenInv`.
3. `k3_rng_idx_lt`, `k3_slice_swap_perm`, `k3_wchain_of_list`, `k3_queue_preserves_inv`
   (`0` `Proof.*` imports, `0` `public section`, `<= 100` cols).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. RNG Index Bound & List Permutation Helpers -/

/-- `(u32)(((u64)n * (rng >> 32)) >> 32) < n` for `0 < n.toNat`. -/
public theorem k3_rng_idx_lt {n : BitVec 32} (hn : 0 < n.toNat) (rng : BitVec 64) :
    (((BitVec.setWidth 64 n * (rng >>> (32 : Nat))) >>> (32 : Nat)).setWidth 32).toNat <
      n.toNat := by
  have hn_lt : n.toNat < 2 ^ 32 := n.isLt
  have hr_lt : rng.toNat / 2 ^ 32 < 2 ^ 32 :=
    Nat.div_lt_of_lt_mul (by have := rng.isLt; omega)
  have hprod_lt : n.toNat * (rng.toNat / 2 ^ 32) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt hn_lt) (Nat.le_pred_of_lt hr_lt))
      (by decide)
  have hdiv : n.toNat * (rng.toNat / 2 ^ 32) / 2 ^ 32 < n.toNat := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul_of_pos_left hr_lt hn
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : n.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt hprod_lt, Nat.mod_eq_of_lt (by omega)]
  exact hdiv

private theorem k3_list_flatten_set_perm {α : Type} :
    ∀ (xs : List (List α)) {i : Nat} (_hi : i < xs.length) {ys : List α},
      ys.Perm xs[i] → (xs.set i ys).flatten.Perm xs.flatten
  | [], _, hi, _, _ => absurd hi (by simp)
  | x :: tl, 0, _, ys, hp => by
    simp only [List.set_cons_zero, List.flatten_cons]
    exact hp.append_right tl.flatten
  | x :: tl, i + 1, hi, ys, hp => by
    simp only [List.set_cons_succ, List.flatten_cons]
    exact (k3_list_flatten_set_perm tl (by simp at hi; omega) hp).append_left x

private theorem k3_list_flatten_nodup_disjoint {α : Type} :
    ∀ {xs : List (List α)}, xs.flatten.Nodup → ∀ {i j : Nat}
      (hi : i < xs.length) (hj : j < xs.length), i ≠ j → ∀ a ∈ xs[i], a ∉ xs[j]
  | [], _, _, _, hi, _, _, _, _, _ => absurd hi (by simp)
  | x :: tl, hnd, 0, j, _, hj, hne, a, hai, haj => by
    cases j with
    | zero => exact absurd rfl hne
    | succ j' =>
      have ha := List.nodup_append.mp (by simpa using hnd)
      have hj' : j' < tl.length := by simp at hj; exact hj
      exact ha.2.2 a hai a (List.mem_flatten.mpr ⟨tl[j'], List.getElem_mem hj', haj⟩) rfl
  | x :: tl, hnd, i + 1, j, hi, hj, hne, a, hai, haj => by
    have ha := List.nodup_append.mp (by simpa using hnd)
    have hi' : i < tl.length := by simp at hi; exact hi
    cases j with
    | zero =>
      exact ha.2.2 a haj a (List.mem_flatten.mpr ⟨tl[i], List.getElem_mem hi', hai⟩) rfl
    | succ j' =>
      have hj' : j' < tl.length := by simp at hj; exact hj
      exact k3_list_flatten_nodup_disjoint ha.2.1 hi' hj' (fun h => hne (congrArg Nat.succ h))
        a hai haj

private theorem k3_count_set {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (k : Nat) (v a : α) (_hk : k < xs.length),
      (xs.set k v).count a + (if xs[k] == a then 1 else 0) =
        xs.count a + (if v == a then 1 else 0)
  | [], _, _, _, hk => absurd hk (by simp)
  | x :: tl, 0, v, a, _ => by
    simp only [List.set_cons_zero, List.getElem_cons_zero, List.count_cons]
    split <;> split <;> omega
  | x :: tl, k + 1, v, a, hk => by
    have hk' : k < tl.length := by simp at hk; omega
    have ih := k3_count_set tl k v a hk'
    simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons]
    omega

private theorem k3_list_set_swap_perm {α : Type} [DecidableEq α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    ((xs.set i xs[j]).set j xs[i]).Perm xs := by
  rw [List.perm_iff_count]
  intro a
  by_cases hij : i = j
  · subst hij
    have h1 : (xs.set i xs[i]).set i xs[i] = xs := by
      apply List.ext_getElem (by simp)
      intro k hk1 _
      by_cases hki : k = i
      · subst hki; rw [List.getElem_set_self (by simp; omega)]
      · rw [List.getElem_set_ne (Ne.symm hki), List.getElem_set_ne (Ne.symm hki)]
    rw [h1]
  · have hi' : i < (xs.set i xs[j]).length := by simp; exact hi
    have hj' : j < (xs.set i xs[j]).length := by simp; exact hj
    have hc1 := k3_count_set xs i xs[j] a hi
    have hc2 := k3_count_set (xs.set i xs[j]) j xs[i] a hj'
    rw [List.getElem_set_ne hij] at hc2
    omega

/-- Swapping two indices `< n` in a slice of `ar` preserves `List.Perm`. -/
public theorem k3_slice_swap_perm {ar : List (BitVec 32)} {off n i j : Nat}
    (hlen : off + n ≤ ar.length) (hi : i < n) (hj : j < n) :
    let vi := ar[off + i]'(by omega)
    let vj := ar[off + j]'(by omega)
    let ar' := (ar.set (off + i) vj).set (off + j) vi
    (((ar'.drop off).take n).map BitVec.toNat).Perm
      (((ar.drop off).take n).map BitVec.toNat) := by
  intro vi vj ar'
  have h1 : (ar'.drop off).take n =
      ((((ar.drop off).take n).set i vj).set j vi) := by
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, ar']
    · intro k hk1 _
      have hk_n : k < n := by simp [List.length_take] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop]
      by_cases hkj : k = j
      · subst hkj
        rw [List.getElem_set_self (by simp; omega)]
        rw [List.getElem_set_self (by simp; omega)]
      · rw [List.getElem_set_ne (Ne.symm hkj)]
        rw [List.getElem_set_ne (by omega)]
        by_cases hki : k = i
        · subst hki
          rw [List.getElem_set_self (by simp; omega),
            List.getElem_set_self (by simp; omega)]
        · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hki)]
          simp [List.getElem_take, List.getElem_drop]
  rw [h1]
  apply List.Perm.map
  have hlen_s : ((ar.drop off).take n).length = n := by
    simp [List.length_take, List.length_drop]; omega
  have hvi : ((ar.drop off).take n)[i]'(by omega) = vi := by
    simp [vi, List.getElem_take, List.getElem_drop]
  have hvj : ((ar.drop off).take n)[j]'(by omega) = vj := by
    simp [vj, List.getElem_take, List.getElem_drop]
  rw [← hvi, ← hvj]
  exact k3_list_set_swap_perm ((ar.drop off).take n) (by omega) (by omega)

/-- Swapping two indices `< n` in `units` preserves `Perm` and element bounds. -/
public theorem k3_units_swap_perm {xs : List (BitVec 32)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    ((xs.set i (xs[j]?.getD 0#32)).set j (xs[i]?.getD 0#32)).Perm xs := by
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some, Option.getD_some]
  exact k3_list_set_swap_perm xs hi hj

/-! ## 2. Watch-Chain Relink & `KittenWatchesOk` Preservation -/

private theorem k3_wchain_of_list_aux {wn : List (BitVec 32)} (hwn : wn.length < 2 ^ 32) :
    ∀ (ys : List Nat) (hne : ys ≠ []),
      (∀ w ∈ ys, w < wn.length) →
      (∀ t, (ht : t + 1 < ys.length) →
        wn[ys[t]'(by omega)]? = some (BitVec.ofNat 32 (ys[t + 1]'ht))) →
      wn[ys[ys.length - 1]'(by cases ys <;> simp_all)]? = some 0xFFFFFFFF#32 →
      KittenWChain wn (BitVec.ofNat 32 (ys.head hne)) ys
  | [], hne, _, _, _ => absurd rfl hne
  | [w], _, hw_lt, _, hlast => by
    have hw : w < wn.length := hw_lt w (by simp)
    have hl : wn[w]? = some 0xFFFFFFFF#32 := by simpa using hlast
    rw [List.getElem?_eq_getElem hw, Option.some.injEq] at hl
    exact KittenWChain.cons hw (by change KittenWChain wn wn[w] []; rw [hl]; exact KittenWChain.nil)
  | w1 :: w2 :: tl, _, hw_lt, hstep, hlast => by
    have hw1 : w1 < wn.length := hw_lt w1 (by simp)
    have h0 := hstep 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
    rw [List.getElem?_eq_getElem hw1, Option.some.injEq] at h0
    have ih := k3_wchain_of_list_aux hwn (w2 :: tl) (by simp)
      (fun w hw => hw_lt w (List.mem_cons_of_mem _ hw))
      (fun t ht => by
        have hs := hstep (t + 1) (by simp at ht ⊢; omega)
        simpa using hs)
      (by simpa using hlast)
    refine KittenWChain.cons hw1 ?_
    change KittenWChain wn wn[w1] (w2 :: tl)
    rw [h0]
    exact ih

/-- Construct a `KittenWChain` from pointwise next pointers along `ys`. -/
public theorem k3_wchain_of_list {wn : List (BitVec 32)} (hwn : wn.length < 2 ^ 32)
    {ys : List Nat} (hne : ys ≠ []) (hw_lt : ∀ w ∈ ys, w < wn.length)
    (hstep : ∀ t, (ht : t + 1 < ys.length) →
      wn[ys[t]'(by omega)]? = some (BitVec.ofNat 32 (ys[t + 1]'ht)))
    (hlast : wn[ys[ys.length - 1]'(by cases ys <;> simp_all)]? = some 0xFFFFFFFF#32) :
    KittenWChain wn (BitVec.ofNat 32 (ys.head hne)) ys :=
  k3_wchain_of_list_aux hwn ys hne hw_lt hstep hlast

/-- Relinking one literal's watch chain in any permuted order keeps `KittenWatchesOk`. -/
public theorem kittenWatchesOk_relink {ks : KittenState} (hw : KittenWatchesOk ks)
    (hwn : ks.wnext.length < 2 ^ 32)
    {l : Nat} (hl : l < 2 * ks.nv.toNat) {ws ws' : List Nat}
    (hchain : KittenWChain ks.wnext (ks.whead[l]?.getD 0xFFFFFFFF#32) ws)
    (hperm : ws'.Perm ws) (hne : ws' ≠ [])
    {wnext' : List (BitVec 32)} (hlen : wnext'.length = ks.wnext.length)
    (hchain' : KittenWChain wnext' (BitVec.ofNat 32 (ws'.head hne)) ws')
    (hframe : ∀ w, w ∉ ws → wnext'[w]? = ks.wnext[w]?) :
    KittenWatchesOk { ks with
      wnext := wnext',
      whead := ks.whead.set l (BitVec.ofNat 32 (ws'.head hne)),
      wtail := ks.wtail.set l (BitVec.ofNat 32 (ws'.getLast hne)) } := by
  obtain ⟨chains, wslot, hclen, hnd, hws, hwc, hbnd⟩ := hw
  have hl_ch : l < chains.length := by omega
  have hws_eq : ws = chains[l]?.getD [] := k1_wchain_unique hwn hchain (hwc l hl).1
  rw [List.getElem?_eq_getElem hl_ch, Option.getD_some] at hws_eq
  let chains' := chains.set l ws'
  let ks' : KittenState :=
    { ks with
      wnext := wnext',
      whead := ks.whead.set l (BitVec.ofNat 32 (ws'.head hne)),
      wtail := ks.wtail.set l (BitVec.ofNat 32 (ws'.getLast hne)) }
  refine ⟨chains', wslot, by simp [chains', hclen],
    (k3_list_flatten_set_perm chains hl_ch (hws_eq ▸ hperm)).nodup_iff.mpr hnd, hws, ?_, ?_⟩
  · intro x hx
    change x < 2 * ks.nv.toNat at hx
    have hx_ch : x < chains'.length := by simp [chains', hclen]; omega
    rw [List.getElem?_eq_getElem hx_ch, Option.getD_some]
    by_cases hxl : x = l
    · subst hxl
      simp only [chains', List.getElem_set_self]
      have hlen_wh : x < ks.whead.length := by
        by_cases hlt : x < ks.whead.length
        · exact hlt
        · exfalso
          have := hwc x hx
          have hnone : ks.whead[x]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
          rw [hnone, Option.getD_none, List.getElem?_eq_getElem hl_ch, Option.getD_some] at this
          have hnil := k1_wchain_nil_iff hwn this.1 rfl
          have hws_nil : ws = [] := hws_eq.trans hnil
          rw [hws_nil] at hperm
          exact hne hperm.eq_nil
      have hlen_wt : x < ks.wtail.length := by
        by_cases hlt : x < ks.wtail.length
        · exact hlt
        · exfalso
          have := (hwc x hx).2
          rw [List.getElem?_eq_getElem hl_ch, Option.getD_some, ← hws_eq] at this
          have hlast_ne : ws.getLast? ≠ none := by
            intro hnone
            have hnil := List.getLast?_eq_none_iff.mp hnone
            rw [hnil] at hperm; exact hne hperm.eq_nil
          cases hgl : ws.getLast? with
          | none => exact absurd hgl hlast_ne
          | some w0 =>
            rw [hgl] at this
            dsimp only at this
            have hnone : ks.wtail[x]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
            rw [hnone, Option.getD_none] at this
            have hmem : w0 ∈ ws := List.mem_of_getLast? hgl
            have hw0_lt : w0 < ks.wnext.length := k1_wchain_lt_length hchain w0 hmem
            have hto := congrArg BitVec.toNat this
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (Nat.lt_trans hw0_lt hwn)] at hto
            have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
            omega
      have hwh : ks'.whead[x]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 (ws'.head hne) := by
        dsimp only [ks']; rw [List.getElem?_set_self hlen_wh, Option.getD_some]
      have hwt : ks'.wtail[x]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 (ws'.getLast hne) := by
        dsimp only [ks']; rw [List.getElem?_set_self hlen_wt, Option.getD_some]
      rw [hwh, hwt, List.getLast?_eq_some_getLast hne]
      exact ⟨hchain', rfl⟩
    · simp only [chains', List.getElem_set_ne (Ne.symm hxl)]
      have h1 := hwc x hx
      rw [List.getElem?_eq_getElem (by omega : x < chains.length), Option.getD_some] at h1
      change KittenWChain wnext' (ks'.whead[x]?.getD 0xFFFFFFFF#32) _ ∧
        ks'.wtail[x]?.getD 0xFFFFFFFF#32 = _
      dsimp only [ks']
      rw [List.getElem?_set_ne (Ne.symm hxl), List.getElem?_set_ne (Ne.symm hxl)]
      refine ⟨k1_wchain_congr h1.1 fun u hu => ?_, h1.2⟩
      have hu_not : u ∉ ws := by
        rw [hws_eq]
        exact k3_list_flatten_nodup_disjoint hnd (by omega) hl_ch hxl u hu
      exact (hframe u hu_not).symm
  · intro x hx u hu
    change x < 2 * ks.nv.toNat at hx
    have hx_ch : x < chains'.length := by simp [chains', hclen]; omega
    rw [List.getElem?_eq_getElem hx_ch, Option.getD_some] at hu
    dsimp only [ks', kittenClauseSize, kittenClauseOff, kittenClauseLits]
    by_cases hxl : x = l
    · subst hxl
      simp only [chains', List.getElem_set_self] at hu
      have hu_old : u ∈ chains[x]?.getD [] := by
        rw [List.getElem?_eq_getElem hl_ch, Option.getD_some, ← hws_eq]
        exact hperm.mem_iff.mp hu
      exact hbnd x hx u hu_old
    · simp only [chains', List.getElem_set_ne (Ne.symm hxl)] at hu
      exact hbnd x hx u (by rwa [List.getElem?_eq_getElem (by omega : x < chains.length),
        Option.getD_some])

/-! ## 3. `units` Swap Preservation -/

/-- Swapping two live entries of `units` keeps `KittenInv`. -/
public theorem kittenInv_units_swap {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) {i j : Nat}
    (hi : i < (ks.hdrTail[4]?.getD 0#32).toNat)
    (hj : j < (ks.hdrTail[4]?.getD 0#32).toNat) :
    KittenInv L P { ks with units :=
      (ks.units.set i (ks.units[j]?.getD 0#32)).set j (ks.units[i]?.getD 0#32) } := by
  have hsh := hinv.shapes
  have hcl := hinv.clauses
  have hn_le : (ks.hdrTail[4]?.getD 0#32).toNat ≤ ks.units.length := by
    rw [hsh.units_len]; exact hcl.nunits_le
  refine ⟨hinv.heff, { hsh with units_len := by simp [hsh.units_len] },
    { hcl with units_ok := fun k hk => ?_ }, hinv.watches,
    kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩
  dsimp only at hk ⊢
  by_cases hkj : k = j
  · subst hkj
    rw [List.getElem?_set_self (by simp; omega), Option.getD_some]
    exact hcl.units_ok i hi
  · rw [List.getElem?_set_ne (Ne.symm hkj)]
    by_cases hki : k = i
    · subst hki
      rw [List.getElem?_set_self (by omega), Option.getD_some]
      exact hcl.units_ok j hj
    · rw [List.getElem?_set_ne (Ne.symm hki)]
      exact hcl.units_ok k hk

/-! ## 4. Queue Shuffle Preservation -/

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

/-! ## 1. Compact Memory View & Postcondition Assembly -/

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

private theorem kittenMem_eq_k3ShuffleMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) :
    (kittenMem E kPtr ks ⋆ R) = K3ShuffleMem E kPtr ks R := by
  unfold kittenMem K3ShuffleMem k3ShuffleRest
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

/-! ## 2. Memory Packing & Permutation / Header Helpers -/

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
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hpre.scr_ge
  have hscr_len' : scr.length = L.scrLen := hpre.scr_len.trans hL_scr.symm
  rw [array_scratch_eq_kitten hL hscr_len'] at hm
  rw [k1_flip_post_sep_in] at hm
  rw [show (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R)) =
      (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) from k1f_pull1,
    kittenMem_eq_k3ShuffleMem] at hm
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
  have hkb_le : L.k6Base ≤ scr.length := by
    rw [hpre.scr_len, ← hL_scr]; unfold KittenLayout.scrLen; omega
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkb_le
  let scr' := scr.take L.k6Base ++ kittenToSlab ks'
  have hscr'_len : scr'.length = h.scratch_cap.toNat := by
    dsimp only [scr']
    rw [List.length_append, htk_len, kittenToSlab_length hE hsh', hEcap]
    unfold KittenLayout.scrLen at hL_scr; unfold KittenLayout.slabLen; omega
  have hpre_eq : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [List.getElem?_append_left (by rw [htk_len]; exact hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    have hdrop_eq : (scr.take L.k6Base ++ kittenToSlab ks').drop L.k6Base = kittenToSlab ks' := by
      rw [List.drop_append_of_le_length (by rw [htk_len]; exact Nat.le_refl _)]; simp
    rw [hdrop_eq, ← hEcap]
    exact kittenOfSlab_toSlab hE hsh' hmv'
  rw [← kittenMem_eq_k3ShuffleMem] at hm'
  have hm1 : (kittenMem E (L.kPtr h.scratch_buf) ks' ⋆
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R))) m' := by
    rwa [show (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) =
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R)) from k1f_pull1]
      at hm'
  rw [k1_flip_post_sep_out] at hm1
  have happ : array (t := i32) h.scratch_buf scr' =
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
        kittenMem E (L.kPtr h.scratch_buf) ks') := by
    have happ0 := kitten_append_eq_array_scratch (p := h.scratch_buf) hE
      (by rw [hEcap]; exact htk_len) hsh'
    rw [hEcap] at happ0
    exact happ0.symm
  rw [← happ] at hm1
  have hmv0 : ks0.max_v = E.mv32 := by
    apply BitVec.eq_of_toNat_eq; rw [kittenSub_mv32_toNat hE]
    exact (kittenSubOf_effV hpre.inv.heff).symm
  exact hQ scr' m'
    ⟨hscr'_len, hpre_eq,
     by change KittenInv L P (kittenStateOfScratch L scr'); rw [hof, ← hEcap]; exact hinv',
     by rw [hof]; exact hnass',
     by rw [hof]; exact hnv',
     by rw [hof]; exact hnc',
     by rw [hof]; exact hacap',
     by rw [hof, hmv', ← hmv0]⟩
    hm1

private theorem k3sh_pull5 {A0 A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R)))))) =
      (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R)))))) := by
  rw [k1f_pull4 (A0 := A1), k1f_pull1]

private theorem k3sh_pull6 {A0 A1 A2 A3 A4 A5 A6 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R))))))) =
      (A6 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R))))))) := by
  rw [k3sh_pull5 (A0 := A1), k1f_pull1]

private theorem k3sh_pull7 {A0 A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R)))))))) =
      (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R)))))))) := by
  rw [k3sh_pull6 (A0 := A1), k1f_pull1]

private theorem k3sh_pull8 {A0 A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A8 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) := by
  rw [k3sh_pull7 (A0 := A1), k1f_pull1]

public theorem k3sh_sep_qprev_out (A1 A0 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop) :
    (A1 ⋆ (A0 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) :=
  k1f_pull1

public theorem k3sh_sep_qnext_out (A2 A0 A1 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop) :
    (A2 ⋆ (A0 ⋆ (A1 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) := by
  rw [k1f_pull1]; congr 1; exact k1f_pull1

private theorem k3sh_sep_qstamp_out (A3 A0 A1 A2 A4 A5 A6 A7 A8 R : Mem 64 → Prop) :
    (A3 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) := by
  rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1; exact k1f_pull1

public theorem k3sh_sep_whead_out (A4 A0 A1 A2 A3 A5 A6 A7 A8 R : Mem 64 → Prop) :
    (A4 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) := by
  rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1; exact k1f_pull1

private theorem k3sh_sep_wlink_out (A5 A0 A1 A2 A3 A4 A6 A7 A8 R : Mem 64 → Prop) :
    (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) := by
  rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1
  rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1; exact k1f_pull1

private theorem k3sh_sep_wtail_out (A6 A0 A1 A2 A3 A4 A5 A7 A8 R : Mem 64 → Prop) :
    (A6 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) := by
  rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1
  rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1; exact k1f_pull1

private theorem k3sh_sep_units_out (A7 A0 A1 A2 A3 A4 A5 A6 A8 R : Mem 64 → Prop) :
    (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A8 ⋆ R))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) := by
  rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1
  rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1; exact k1f_pull1

private theorem k3sh_sep_arena_out (A8 A0 A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop) :
    (A8 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) := by
  rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1
  rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1; rw [k1f_pull1]; congr 1
  rw [k1f_pull1]; congr 1; exact k1f_pull1

public theorem k3sh_hdr_set_qfirst (ks : KittenState) (qf' : BitVec 32) :
    (kittenHdrWords ks).set 7 qf' = kittenHdrWords { ks with qfirst := qf' } := rfl

public theorem k3sh_hdr_set_qlast (ks : KittenState) (ql' : BitVec 32) :
    (kittenHdrWords ks).set 8 ql' = kittenHdrWords { ks with qlast := ql' } := rfl

public theorem k3sh_hdr_set_qsearch (ks : KittenState) (qs' : BitVec 32) :
    (kittenHdrWords ks).set 9 qs' = kittenHdrWords { ks with qsearch := qs' } := rfl

public theorem k3sh_hdr_set_qstamp (ks : KittenState) (qst' : BitVec 32) :
    (kittenHdrWords ks).set 10 qst' = kittenHdrWords { ks with qstamp := qst' } := rfl

private theorem k3sh_hdr_7 (ks : KittenState) : (kittenHdrWords ks)[7]? = some ks.qfirst := rfl
private theorem k3sh_hdr_8 (ks : KittenState) : (kittenHdrWords ks)[8]? = some ks.qlast := rfl
private theorem k3sh_hdr_9 (ks : KittenState) : (kittenHdrWords ks)[9]? = some ks.qsearch := rfl
private theorem k3sh_hdr_10 (ks : KittenState) : (kittenHdrWords ks)[10]? = some ks.qstamp := rfl
private theorem k3sh_hdr_13 (ks : KittenState) : (kittenHdrWords ks)[13]? = some ks.alen := rfl
private theorem k3sh_hdr_14 (ks : KittenState) : (kittenHdrWords ks)[14]? = some ks.acap := rfl
public theorem k3sh_hdr_29 (ks : KittenState) (hlen : ks.hdrTail.length = 7) :
    (kittenHdrWords ks)[29]? = some (ks.hdrTail[4]?.getD 0#32) := by
  rcases ks with ⟨nv, nc, lvl, prop, te, un, inc, qf, ql, qs, qst, tk, tl, al, ac, na, nkl,
    nana, st, ph, op, mv, mo, mc, neq, ht, la, rs, qp, qn, qsa, tr, fl, an, kl, as, vl, wh,
    wn, wb, co, cs, wt, un_, ar⟩
  rcases ht with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [kittenHdrWords]

/-! ## 3. Structured Loop Expressions -/

@[expose, reducible] public def k3shRelinkLoopExpr (wlinkPtr wtailPtr arenaPtr : Val i64)
    (lit cnt alen first_w : Val i32) (rng_out : Val i64) (J : Cont [i64]) : Expr Val Cont [] :=
  Expr.group (sig := [[i32, i32]])
    (fun Js_4 => Blocks.cons (fun (p_102 : Tup Val [i32, i32]) =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var p_102.fst, Arg.var cnt, ()) } fun p_103 =>
      Expr.jnz (Arg.var p_103.fst)
        (Expr.let_
          { sig := [i32, i32], code := OpCode.add i32,
            args := (Arg.var alen, Arg.var p_102.fst, ()) } fun p =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arenaPtr, Arg.var p.fst, ()) } fun p =>
        Expr.load i32 (Arg.var p.fst) fun ld =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.shl i32,
            args := (Arg.var p_102.snd.fst, Arg.imm 1, ()) } fun p =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var wlinkPtr, Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var ld) (Arg.var p.fst) (
        Expr.let_
          { sig := [i32, i32], code := OpCode.add i32,
            args := (Arg.var p_102.fst, Arg.imm 1, ()) } fun p =>
        Expr.jump Js_4.fst (Arg.var p.fst, Arg.var ld, ())))
        (Expr.let_
          { sig := [i32, i32], code := OpCode.shl i32,
            args := (Arg.var p_102.snd.fst, Arg.imm 1, ()) } fun p_104 =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64,
            args := (Arg.var p_104.fst, ()) } fun p_105 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_105.fst, Arg.imm 4, ()) } fun p_106 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var wlinkPtr, Arg.var p_106.fst, ()) } fun p_107 =>
        Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_107.fst) (
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var wtailPtr, Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var p_102.snd.fst) (Arg.var p.fst) (
        Expr.jump J (Arg.var rng_out, ())))))
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 1, Arg.var first_w, ()))

@[expose, reducible] public def k3shFyLoopExpr (wheadPtr wlinkPtr wtailPtr arenaPtr : Val i64)
    (alen lit cnt : Val i32) (rng0 : Val i64) (J : Cont [i64]) : Expr Val Cont [] :=
  Expr.group (sig := [[i64, i32]])
    (fun Js_3 => Blocks.cons (fun (p_94 : Tup Val [i64, i32]) =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var p_94.snd.fst, Arg.var cnt, ()) } fun p_95 =>
      Expr.jnz (Arg.var p_95.fst)
        (Expr.group (sig := [[i64, i32]])
          (fun _Js => Blocks.cons (fun (p : Tup Val [i64, i32]) =>
            Expr.group (sig := [[]])
              (fun _Js => Blocks.cons (fun (_p_96 : Tup Val []) =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var p_94.snd.fst, Arg.imm 1, ()) } fun p_97 =>
                Expr.jump Js_3.fst (Arg.var p.fst, Arg.var p_97.fst, ()))
                Blocks.nil)
              (fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p.snd.fst, Arg.var p_94.snd.fst, ()) } fun p_96 =>
                Expr.jnz (Arg.var p_96.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var alen, Arg.var p_94.snd.fst, ()) } fun p_97 =>
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p_97.fst, ()) } fun p_98 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_98.fst, Arg.imm 4, ()) } fun p_99 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var arenaPtr, Arg.var p_99.fst, ()) } fun p_100 =>
                  Expr.load i32 (Arg.var p_100.fst) fun ld_5 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var alen, Arg.var p_94.snd.fst, ()) } fun p_101 =>
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p_101.fst, ()) } fun p_102 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_102.fst, Arg.imm 4, ()) } fun p_103 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var arenaPtr, Arg.var p_103.fst, ()) } fun p_104 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var alen, Arg.var p.snd.fst, ()) } fun p_105 =>
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p_105.fst, ()) } fun p_106 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_106.fst, Arg.imm 4, ()) } fun p_107 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var arenaPtr, Arg.var p_107.fst, ()) } fun p_108 =>
                  Expr.load i32 (Arg.var p_108.fst) fun ld_6 =>
                  Expr.store (Arg.var ld_6) (Arg.var p_104.fst) (
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var alen, Arg.var p.snd.fst, ()) } fun p =>
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p.fst, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var arenaPtr, Arg.var p.fst, ()) } fun p =>
                  Expr.store (Arg.var ld_5) (Arg.var p.fst) (
                  Expr.jump Js.fst ())))
                  (Expr.jump Js.fst ())))
            Blocks.nil)
          (fun Js =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var p_94.snd.fst, Arg.imm 0, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_94.fst, Arg.imm 6364136223846793005, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p.fst, Arg.imm 1442695040888963407, ()) } fun p =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var p_94.snd.fst, ()) } fun p_96 =>
              Expr.let_
                { sig := [i32], code := OpCode.sext 32 64,
                  args := (Arg.imm 32, ()) } fun p_97 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.lshr i64,
                  args := (Arg.var p.fst, Arg.var p_97.fst, ()) } fun p_98 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_96.fst, Arg.var p_98.fst, ()) } fun p_99 =>
              Expr.let_
                { sig := [i32], code := OpCode.sext 32 64,
                  args := (Arg.imm 32, ()) } fun p_100 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.lshr i64,
                  args := (Arg.var p_99.fst, Arg.var p_100.fst, ()) } fun p_101 =>
              Expr.let_
                { sig := [i64], code := OpCode.trunc 64 32,
                  args := (Arg.var p_101.fst, ()) } fun p_102 =>
              Expr.jump Js.fst (Arg.var p.fst, Arg.var p_102.fst, ()))
              (Expr.jump Js.fst (Arg.var p_94.fst, Arg.imm 0, ()))))
        (Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var alen, ()) } fun p_96 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_96.fst, Arg.imm 4, ()) } fun p_97 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arenaPtr, Arg.var p_97.fst, ()) } fun p_98 =>
        Expr.load i32 (Arg.var p_98.fst) fun ld_5 =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) } fun p_99 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_99.fst, Arg.imm 4, ()) } fun p_100 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var wheadPtr, Arg.var p_100.fst, ()) } fun p_101 =>
        Expr.store (Arg.var ld_5) (Arg.var p_101.fst) (
        k3shRelinkLoopExpr wlinkPtr wtailPtr arenaPtr lit cnt alen ld_5 p_94.fst J)))
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var rng0, Arg.imm 0, ()))

@[expose, reducible] public def k3shCollectIfExpr (wheadPtr wlinkPtr wtailPtr arenaPtr : Val i64)
    (alen room w0 lit : Val i32) (rng0 : Val i64) (J : Cont [i64, i32]) : Expr Val Cont [] :=
  Expr.group (sig := [[i32, i32]])
    (fun Js_1 => Blocks.cons (fun (p_90 : Tup Val [i32, i32]) =>
      Expr.group (sig := [[]])
        (fun _Js_2 => Blocks.cons (fun (_p_91 : Tup Val []) =>
          Expr.group (sig := [[i64]])
            (fun _Js_3 => Blocks.cons (fun (p_92 : Tup Val [i64]) =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var lit, Arg.imm 1, ()) } fun p =>
              Expr.jump J (Arg.var p_92.fst, Arg.var p.fst, ()))
              Blocks.nil)
            (fun Js =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var p_90.fst, Arg.imm 4294967295, ()) } fun p_92 =>
              Expr.jnz (Arg.var p_92.fst)
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                    args := (Arg.var p_90.snd.fst, Arg.imm 1, ()) } fun p_93 =>
                Expr.jnz (Arg.var p_93.fst)
                  (k3shFyLoopExpr wheadPtr wlinkPtr wtailPtr arenaPtr alen lit p_90.snd.fst rng0
                    Js.fst)
                  (Expr.jump Js.fst (Arg.var rng0, ())))
                (Expr.jump Js.fst (Arg.var rng0, ()))))
          Blocks.nil)
        (fun Js =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
              args := (Arg.var p_90.fst, Arg.imm 4294967295, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                args := (Arg.var p_90.snd.fst, Arg.var room, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var alen, Arg.var p_90.snd.fst, ()) } fun p =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var p.fst, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var arenaPtr, Arg.var p.fst, ()) } fun p =>
              Expr.store (Arg.var p_90.fst) (Arg.var p.fst) (
              Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p_90.snd.fst, Arg.imm 1, ()) } fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.shl i32,
                  args := (Arg.var p_90.fst, Arg.imm 1, ()) } fun p_91 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var p_91.fst, ()) } fun p_92 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_92.fst, Arg.imm 4, ()) } fun p_93 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var wlinkPtr, Arg.var p_93.fst, ()) } fun p_94 =>
              Expr.load i32 (Arg.var p_94.fst) fun ld =>
              Expr.jump Js_1.fst (Arg.var ld, Arg.var p.fst, ())))
              (Expr.jump Js.fst ()))
            (Expr.jump Js.fst ())))
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var w0, Arg.imm 0, ()))

@[expose, reducible] public def k3shWatchesLoopExpr (wheadPtr wlinkPtr wtailPtr arenaPtr : Val i64)
    (alen room nl : Val i32) (rng0 : Val i64)
    (rest : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i64, i32]])
    (fun Js => Blocks.cons (fun (p : Tup Val [i64, i32]) =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var p.snd.fst, Arg.var nl, ()) } fun p_86 =>
      Expr.jnz (Arg.var p_86.fst)
        (Expr.let_
          { sig := [i32], code := OpCode.zext 32 64,
            args := (Arg.var p.snd.fst, ()) } fun p_87 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_87.fst, Arg.imm 4, ()) } fun p_88 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var wheadPtr, Arg.var p_88.fst, ()) } fun p_89 =>
        Expr.load i32 (Arg.var p_89.fst) fun ld_4 =>
        k3shCollectIfExpr wheadPtr wlinkPtr wtailPtr arenaPtr alen room ld_4 p.snd.fst p.fst
          Js.fst)
        ((rest p.fst)))
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var rng0, Arg.imm 0, ()))

@[expose, reducible] public def k3shQueueBodyExpr (kPtr qprevPtr qnextPtr qstampPtr : Val i64)
    (nv qs : Val i32) (Jloop : Cont [i64, i32]) (rng1 : Val i64) (idx : Val i32) :
    Expr Val Cont [] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var idx, ()) } fun p_81 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p_81.fst, Arg.imm 4, ()) } fun p_82 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var qprevPtr, Arg.var p_82.fst, ()) } fun p_83 =>
  Expr.load i32 (Arg.var p_83.fst) fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var idx, ()) } fun p_84 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p_84.fst, Arg.imm 4, ()) } fun p_85 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var qnextPtr, Arg.var p_85.fst, ()) } fun p_86 =>
  Expr.load i32 (Arg.var p_86.fst) fun ld_3 =>
  Expr.group (sig := [[]])
    (fun _Js_1 => Blocks.cons (fun (_p_87 : Tup Val []) =>
      Expr.group (sig := [[]])
        (fun _Js_2 => Blocks.cons (fun (_p_88 : Tup Val []) =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 8, ()) } fun p_89 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_89.fst, Arg.imm 4, ()) } fun p_90 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var kPtr, Arg.var p_90.fst, ()) } fun p_91 =>
          Expr.load i32 (Arg.var p_91.fst) fun ld =>
          Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var idx, ()) } fun p_92 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_92.fst, Arg.imm 4, ()) } fun p_93 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var qprevPtr, Arg.var p_93.fst, ()) } fun p_94 =>
          Expr.store (Arg.var ld) (Arg.var p_94.fst) (
          Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var idx, ()) } fun p_95 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_95.fst, Arg.imm 4, ()) } fun p_96 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var qnextPtr, Arg.var p_96.fst, ()) } fun p_97 =>
          Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_97.fst) (
          Expr.group (sig := [[]])
            (fun _Js_3 => Blocks.cons (fun (_p_98 : Tup Val []) =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 8, ()) } fun p_99 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_99.fst, Arg.imm 4, ()) } fun p_100 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var kPtr, Arg.var p_100.fst, ()) } fun p_101 =>
              Expr.store (Arg.var idx) (Arg.var p_101.fst) (
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 10, ()) } fun p_102 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_102.fst, Arg.imm 4, ()) } fun p_103 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var kPtr, Arg.var p_103.fst, ()) } fun p_104 =>
              Expr.load i32 (Arg.var p_104.fst) fun ld =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var ld, Arg.imm 1, ()) } fun p_105 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 10, ()) } fun p_106 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_106.fst, Arg.imm 4, ()) } fun p_107 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var kPtr, Arg.var p_107.fst, ()) } fun p_108 =>
              Expr.store (Arg.var p_105.fst) (Arg.var p_108.fst) (
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var idx, ()) } fun p_109 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_109.fst, Arg.imm 4, ()) } fun p_110 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var qstampPtr, Arg.var p_110.fst, ()) } fun p_111 =>
              Expr.store (Arg.var p_105.fst) (Arg.var p_111.fst) (
              Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var qs, Arg.imm 1, ()) } fun p =>
              Expr.jump Jloop (Arg.var rng1, Arg.var p.fst, ())))))
              Blocks.nil)
            (fun Js =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var ld, Arg.var nv, ()) } fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var qnextPtr, Arg.var p.fst, ()) } fun p =>
                Expr.store (Arg.var idx) (Arg.var p.fst) (Expr.jump Js.fst ()))
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 7, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                Expr.store (Arg.var idx) (Arg.var p.fst) (Expr.jump Js.fst ()))))))
          Blocks.nil)
        (fun Js =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var ld_3, Arg.var nv, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_3, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var qprevPtr, Arg.var p.fst, ()) } fun p =>
            Expr.store (Arg.var ld) (Arg.var p.fst) (Expr.jump Js.fst ()))
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 8, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
            Expr.store (Arg.var ld) (Arg.var p.fst) (Expr.jump Js.fst ()))))
      Blocks.nil)
    (fun Js =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var ld, Arg.var nv, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var qnextPtr, Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var ld_3) (Arg.var p.fst) (Expr.jump Js.fst ()))
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 7, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var ld_3) (Arg.var p.fst) (Expr.jump Js.fst ())))

@[expose, reducible] public def k3shQueueLoopExpr (kPtr qprevPtr qnextPtr qstampPtr : Val i64)
    (nv : Val i32) (seed : Val i64) (rest : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i64, i32]])
    (fun Js => Blocks.cons (fun (p : Tup Val [i64, i32]) =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var p.snd.fst, Arg.var nv, ()) } fun p_71 =>
      Expr.jnz (Arg.var p_71.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 6364136223846793005, ()) } fun p_72 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var p_72.fst, Arg.imm 1442695040888963407, ()) } fun p_73 =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nv, ()) } fun p_74 =>
        Expr.let_
          { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 32, ()) } fun p_75 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.lshr i64,
            args := (Arg.var p_73.fst, Arg.var p_75.fst, ()) } fun p_76 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_74.fst, Arg.var p_76.fst, ()) } fun p_77 =>
        Expr.let_
          { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 32, ()) } fun p_78 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.lshr i64,
            args := (Arg.var p_77.fst, Arg.var p_78.fst, ()) } fun p_79 =>
        Expr.let_
          { sig := [i64], code := OpCode.trunc 64 32,
            args := (Arg.var p_79.fst, ()) } fun p_80 =>
        k3shQueueBodyExpr kPtr qprevPtr qnextPtr qstampPtr nv p.snd.fst Js.fst p_73.fst p_80.fst)
        ((rest p.fst)))
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var seed, Arg.imm 0, ()))

@[expose, reducible] public def k3shUnitsLoopExpr (unitsPtr : Val i64) (nunits : Val i32)
    (rng0 : Val i64) :
    Expr Val Cont [] :=
  Expr.group (sig := [[i64, i32]])
    (fun Js => Blocks.cons (fun (p : Tup Val [i64, i32]) =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var p.snd.fst, Arg.var nunits, ()) } fun p_90 =>
      Expr.jnz (Arg.var p_90.fst)
        (Expr.group (sig := [[i64, i32]])
          (fun _Js_1 => Blocks.cons (fun (p_91 : Tup Val [i64, i32]) =>
            Expr.group (sig := [[]])
              (fun _Js_2 => Blocks.cons (fun (_p_92 : Tup Val []) =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p =>
                Expr.jump Js.fst (Arg.var p_91.fst, Arg.var p.fst, ()))
                Blocks.nil)
              (fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p_91.snd.fst, Arg.var p.snd.fst, ()) } fun p_92 =>
                Expr.jnz (Arg.var p_92.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p.snd.fst, ()) } fun p_93 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_93.fst, Arg.imm 4, ()) } fun p_94 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var unitsPtr, Arg.var p_94.fst, ()) } fun p_95 =>
                  Expr.load i32 (Arg.var p_95.fst) fun ld =>
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p.snd.fst, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var unitsPtr, Arg.var p.fst, ()) } fun p =>
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p_91.snd.fst, ()) } fun p_96 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_96.fst, Arg.imm 4, ()) } fun p_97 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var unitsPtr, Arg.var p_97.fst, ()) } fun p_98 =>
                  Expr.load i32 (Arg.var p_98.fst) fun ld_4 =>
                  Expr.store (Arg.var ld_4) (Arg.var p.fst) (
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p_91.snd.fst, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var unitsPtr, Arg.var p.fst, ()) } fun p =>
                  Expr.store (Arg.var ld) (Arg.var p.fst) (
                  Expr.jump Js.fst ())))
                  (Expr.jump Js.fst ())))
            Blocks.nil)
          (fun Js =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var p.snd.fst, Arg.imm 0, ()) } fun p_91 =>
            Expr.jnz (Arg.var p_91.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 6364136223846793005, ()) } fun p_92 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_92.fst, Arg.imm 1442695040888963407, ()) } fun p_93 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var p.snd.fst, ()) } fun p =>
              Expr.let_
                { sig := [i32], code := OpCode.sext 32 64,
                  args := (Arg.imm 32, ()) } fun p_94 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.lshr i64,
                  args := (Arg.var p_93.fst, Arg.var p_94.fst, ()) } fun p_95 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.var p_95.fst, ()) } fun p =>
              Expr.let_
                { sig := [i32], code := OpCode.sext 32 64,
                  args := (Arg.imm 32, ()) } fun p_96 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.lshr i64,
                  args := (Arg.var p.fst, Arg.var p_96.fst, ()) } fun p =>
              Expr.let_
                { sig := [i64], code := OpCode.trunc 64 32,
                  args := (Arg.var p.fst, ()) } fun p =>
              Expr.jump Js.fst (Arg.var p_93.fst, Arg.var p.fst, ()))
              (Expr.jump Js.fst (Arg.var p.fst, Arg.imm 0, ()))))
      (Expr.ret ()))
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var rng0, Arg.imm 0, ()))

/-! ## 4. Units Loop Lemma -/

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
      k p_93.fst p.fst) m := by
  rw [wp_let_mul_eq, wp_let_add_eq, wp_let_zext_eq]; refine ⟨by decide, ?_⟩
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
  rw [wp_let_lshr_eq, wp_let_mul_eq, wp_let_sext_eq]; refine ⟨by decide, ?_⟩
  rw [wp_let_lshr_eq, wp_let_trunc_eq]; refine ⟨by decide, ?_⟩
  simpa [Arg.val, lift2, Ty.hasFloat,
    show (BitVec.signExtend 64 (BitVec.ofNat 32 32)).toNat % 64 = 32 from rfl] using hk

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
  have hsh0 := kittenInv_shapes_at hE hinv hmv
  have hcl0 := kittenInv_clauses_at hE hinv hmv
  let nunits := ks.hdrTail[4]?.getD 0#32
  have hnu_le : nunits.toNat ≤ E.effV := hcl0.nunits_le
  have := kittenSub_effV_bounds hE
  refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × Nat × List (BitVec 32))
    (fun p => (p.1, BitVec.ofNat 32 p.2.1, ()))
    (fun p => nunits.toNat - p.2.1)
    (fun p mp => p.2.1 ≤ nunits.toNat ∧
      KittenInv E.cap P { ks with units := p.2.2 } ∧
      K3ShuffleMem E kPtr { ks with units := p.2.2 } Rtail mp) ?_ ?_
  · intro Jc hJc
    exact wp_jump_state (proj := fun p : BitVec 64 × Nat × List (BitVec 32) =>
        (p.1, BitVec.ofNat 32 p.2.1, ()))
      (rng0, 0, ks.units) (by simp)
      (hJc (rng0, 0, ks.units) m0 ⟨Nat.zero_le _, hinv, hm0⟩)
  · rintro Jc ⟨rng, ui, un⟩ mc ⟨hui_le, hinv_u, hmc⟩ ihc
    dsimp only at hui_le hinv_u hmc ihc ⊢
    rw [Blocks.get_here]
    have hui_b : ui < 2 ^ 32 := by have := nunits.isLt; omega
    have hbui : (BitVec.ofNat 32 ui).toNat = ui := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hui_b]
    have hsh_u := kittenInv_shapes_at hE hinv_u hmv
    rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
    simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
    refine ⟨fun hui_lt_bv => ?_, fun _ => by
      rw [wp_ret]
      exact hcont { ks with units := un } mc hinv_u hmv rfl rfl rfl rfl rfl hmc⟩
    rw [BitVec.ult_iff_toNat_lt, hbui] at hui_lt_bv
    have hui_lt : ui < nunits.toNat := hui_lt_bv
    have hJ_hold : Unit → _ := fun () => ihc
    clear ihc
    refine wp_join_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
      (fun s => (s.1, s.2, ()))
      (fun s ms => (0 < ui → s.2.toNat < ui) ∧ (ui = 0 → s.2 = 0#32) ∧ ms = mc)
      ?_ ?_
    · rintro _J1 ⟨rng1, j1⟩ m1 ⟨hj_lt, hj0, hm1_eq⟩
      rw [Blocks.get_here]; dsimp only
      refine wp_join_state (ts := []) (α := List (BitVec 32)) (fun _ => ())
        (fun un' ms => KittenInv E.cap P { ks with units := un' } ∧
          K3ShuffleMem E kPtr { ks with units := un' } Rtail ms) ?_ ?_
      · rintro _J2 un' m2 ⟨hinv', hm2⟩
        rw [Blocks.get_here]
        have hadd_ui : BitVec.ofNat 32 (ui + 1) = BitVec.ofNat 32 ui + 1#32 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (1#32 : BitVec 32).toNat = 1 from rfl]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [wp_let_add_eq]
        simp only [Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
        refine wp_jump_state
          (proj := fun p : BitVec 64 × Nat × List (BitVec 32) =>
            (p.1, BitVec.ofNat 32 p.2.1, ()))
          (rng1, ui + 1, un') (by dsimp only; rw [hadd_ui]; rfl)
          (hJ_hold () (rng1, ui + 1, un') m2
            (by change nunits.toNat - (ui + 1) < nunits.toNat - ui; omega)
            ⟨hui_lt, hinv', hm2⟩)
      · intro J2 hJ2
        have hJ2_hold : Unit → _ := fun () => hJ2
        clear hJ2
        rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
        simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
        refine ⟨fun hne_bv => ?_, fun _ => by
          rw [wp_jump]
          exact hJ2_hold () un m1 ⟨hinv_u, hm1_eq ▸ hmc⟩⟩
        have hne : j1 ≠ BitVec.ofNat 32 ui := fun h => by simp [h] at hne_bv
        have hui_pos : 0 < ui := Nat.pos_of_ne_zero fun hz0 => by
          subst hz0
          exact hne (by simpa [show BitVec.ofNat 32 0 = 0#32 from rfl] using hj0 rfl)
        have hj1_lt_ui : j1.toNat < ui := hj_lt hui_pos
        have hj1_lt_nu : j1.toNat < nunits.toNat := by omega
        have hj1_len : j1.toNat < un.length := by rw [hsh_u.units_len]; omega
        have hui_len : ui < un.length := by rw [hsh_u.units_len]; omega
        have hm_u : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) un ⋆
            (array (t := i32) kPtr (kittenHdrWords ks) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
              (kittenInterleave ks.wnext ks.wblit) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
            (k3ShuffleRest E kPtr ks ⋆ Rtail)))))))))) m1 :=
          sep_cast (hm1_eq ▸ hmc) (k3sh_pull7 (A0 := array (t := i32) kPtr (kittenHdrWords ks)))
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk0 hpk0 _ _ _ pk1 hpk1 _ _
            have hm_out := sep_cast (by assumption) (k3sh_sep_units_out _ _ _ _ _ _ _ _ _ _)
            rw [hpk1, hpk0] at hm_out
            simp only [hbui] at hm_out
            have hinv_sw := kittenInv_units_swap hinv_u hui_lt hj1_lt_nu
            rw [List.getElem?_eq_getElem hj1_len, List.getElem?_eq_getElem hui_len,
              Option.getD_some, Option.getD_some] at hinv_sw
            refine hJ2_hold () _ _ ⟨hinv_sw, hm_out⟩
    · intro J1 hJ1
      have hJ1_hold : Unit → _ := fun () => hJ1
      clear hJ1
      rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
      simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
      refine ⟨fun hne => ?_, fun heq => ?_⟩
      · have hne0 : BitVec.ofNat 32 ui ≠ 0#32 := by intro h; simp [h] at hne
        have hui_pos : 0 < ui := Nat.pos_of_ne_zero fun hz => by subst hz; exact hne0 rfl
        refine k3sh_wp_rng_step rng (BitVec.ofNat 32 ui)
          (fun r' j' => Expr.jump J1 (Arg.var r', Arg.var j', ())) ?_
        dsimp only; rw [wp_jump]
        let rng1 := rng * 6364136223846793005#64 + 1442695040888963407#64
        let j1 := ((BitVec.setWidth 64 (BitVec.ofNat 32 ui) * (rng1 >>> (32 : Nat))) >>>
          (32 : Nat)).setWidth 32
        have hj_lt := k3_rng_idx_lt (by rw [hbui]; exact hui_pos) rng1
        rw [hbui] at hj_lt
        exact hJ1_hold () (rng1, j1) mc ⟨fun _ => hj_lt, fun hz => absurd hz (by omega), rfl⟩
      · rw [wp_jump]
        have heq0 : ui = 0 := by
          by_cases hb0 : BitVec.ofNat 32 ui = 0#32
          · rw [← hbui, hb0]; rfl
          · have hbt : (BitVec.ofNat 32 ui != 0#32) = true := bne_iff_ne.mpr hb0
            exact absurd (heq.symm.trans hbt) Bool.false_ne_true
        exact hJ1_hold () (rng, 0#32) mc ⟨fun h => absurd h (by omega), fun _ => rfl, rfl⟩

/-! ## 5. Relink & Fisher-Yates Loop Lemmas -/

public theorem k3sh_pull_arena_wlink (A0 A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A8 ⋆ (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) := by
  rw [k3sh_pull8 (A0 := A0)]; congr 1; exact k3sh_pull5

public theorem k3sh_sep_arena_wlink_out (A8 A5 A0 A1 A2 A3 A4 A6 A7 R : Mem 64 → Prop) :
    (A8 ⋆ (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) := by
  ac_rfl

private theorem k3sh_pull_wlink_wtail (A0 A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A5 ⋆ (A6 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) := by
  ac_rfl

private theorem k3sh_sep_wlink_wtail_out (A5 A6 A0 A1 A2 A3 A4 A7 A8 R : Mem 64 → Prop) :
    (A5 ⋆ (A6 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) := by
  ac_rfl

private theorem k3sh_pull_arena_whead (A0 A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A8 ⋆ (A4 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) := by
  ac_rfl

private theorem k3sh_sep_arena_whead_out (A8 A4 A0 A1 A2 A3 A5 A6 A7 R : Mem 64 → Prop) :
    (A8 ⋆ (A4 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) := by
  ac_rfl

private theorem k3sh_nodup_of_flatten {α : Type} :
    ∀ (xs : List (List α)), xs.flatten.Nodup → ∀ x ∈ xs, x.Nodup
  | [], _, _, hx => absurd hx (by simp)
  | y :: ys, hnd, x, hx => by
    have h := List.nodup_append.mp (by simpa using hnd)
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact k3sh_nodup_of_flatten ys h.2.1 x hmem

private theorem k3sh_nodup_inj {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j
  | [], _, _, _, hi, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _ => fun _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj => fun heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq ▸ List.getElem_mem (by simpa using hj)) (List.nodup_cons.mp hnd).1
  | x :: xs, hnd, i + 1, 0, hi, _ => fun heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq.symm ▸ List.getElem_mem (by simpa using hi)) (List.nodup_cons.mp hnd).1
  | _ :: _, hnd, i + 1, j + 1, hi, hj => fun heq => by
    congr 1; exact k3sh_nodup_inj (List.nodup_cons.mp hnd).2 _ _ heq

private theorem k3sh_wchain_nodup {ks : KittenState} (hw : KittenWatchesOk ks)
    (hwn : ks.wnext.length < 2 ^ 32) {l : Nat} (hl : l < 2 * ks.nv.toNat) {ws : List Nat}
    (hchain : KittenWChain ks.wnext (ks.whead[l]?.getD 0xFFFFFFFF#32) ws) :
    ws.Nodup := by
  obtain ⟨chains, _, hcl, hnd, _, hwc, _⟩ := hw
  have heq := k1_wchain_unique hwn hchain (hwc l hl).1
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at heq
  exact heq ▸ k3sh_nodup_of_flatten chains hnd _ (List.getElem_mem (by omega))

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
    KittenInv E.cap P
      { ks0 with
        arena := ar,
        wnext := wnext',
        whead := ks0.whead.set l (BitVec.ofNat 32 (ws'.head hne)),
        wtail := ks0.wtail.set l (BitVec.ofNat 32 (ws'.getLast hne)) } := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hmc_b := kittenSub_maxCl_bounds hE
  have hwn_lt : ks0.wnext.length < 2 ^ 32 := by rw [hsh0.wnext_len]; omega
  have hinv_ar := kittenInv_arena_above hinv0 (har_len.trans hsh0.arena_len.symm) har_old
  have hw' := kittenWatchesOk_relink hinv_ar.watches hwn_lt hl hchain hperm hne hwn_len
    hchain' hframe
  refine ⟨hinv_ar.heff,
    { hinv_ar.shapes with
      whead_len := by simp [hinv_ar.shapes.whead_len]
      wnext_len := hwn_len.trans hinv_ar.shapes.wnext_len
      wtail_len := by simp [hinv_ar.shapes.wtail_len] },
    { hinv_ar.clauses with }, hw', { hinv_ar.assign with }, hinv_ar.reasons⟩

private theorem k3sh_relink_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 : KittenState} {ar : List (BitVec 32)} {lit cnt alen first_w : BitVec 32}
    {rng_out : BitVec 64} {ws ws' : List Nat} {J : Cont [i64]}
    {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (_halen : alen = ks0.alen) (hlit : lit.toNat < 2 * ks0.nv.toNat)
    (hcnt_ge2 : 2 ≤ cnt.toNat) (hws'_len : ws'.length = cnt.toNat)
    (hfit : alen.toNat + cnt.toNat ≤ E.acap) (har_len : ar.length = E.acap)
    (har_old : ∀ j < ks0.alen.toNat, ar[j]? = ks0.arena[j]?)
    (har_ws : ∀ t (ht : t < cnt.toNat),
      ar[alen.toNat + t]? = some (BitVec.ofNat 32 (ws'[t]'(by omega))))
    (hfirst : first_w = BitVec.ofNat 32 (ws'[0]'(by omega)))
    (hperm : ws'.Perm ws)
    (hchain : KittenWChain ks0.wnext (ks0.whead[lit.toNat]?.getD 0xFFFFFFFF#32) ws)
    (hm0 : K3ShuffleMem E kPtr
      { ks0 with arena := ar, whead := ks0.whead.set lit.toNat first_w } Rtail m0)
    (hJ : ∀ (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nassump = ks0.nassump →
      ks'.nv = ks0.nv → ks'.nc = ks0.nc → ks'.acap = ks0.acap → ks'.alen = ks0.alen →
      ks'.hdrTail = ks0.hdrTail →
      K3ShuffleMem E kPtr ks' Rtail m' → J (rng_out, ()) m') :
    wp Γ Q X
      (k3shRelinkLoopExpr (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) (kPtr + BitVec.ofNat 64 (4 * E.oArena))
        lit cnt alen first_w rng_out J) m0 := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have hmc_b := kittenSub_maxCl_bounds hE
  have heff_b := kittenSub_effV_bounds hE
  have hwn_lt : ks0.wnext.length < 2 ^ 32 := by rw [hsh0.wnext_len]; omega
  have hws_nd : ws.Nodup := k3sh_wchain_nodup hinv0.watches hwn_lt hlit hchain
  have hws'_nd : ws'.Nodup := hperm.nodup_iff.mpr hws_nd
  have hw_bnd : ∀ w ∈ ws', w < 2 * E.maxCl := fun w hw => by
    rw [← hsh0.wnext_len]
    exact k1_wchain_lt_length hchain w (hperm.mem_iff.mp hw)
  have hne : ws' ≠ [] := by intro h; rw [h] at hws'_len; simp at hws'_len; omega
  have hlit_len : lit.toNat < ks0.wtail.length := by
    rw [hsh0.wtail_len]; have := hcl0.nv_le; omega
  refine wp_while_state (ts := [i32, i32]) (α := Nat × List (BitVec 32))
    (fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 (ws'[p.1 - 1]?.getD 0), ()))
    (fun p => cnt.toNat - p.1)
    (fun p mp => 1 ≤ p.1 ∧ p.1 ≤ cnt.toNat ∧ p.2.length = 2 * E.maxCl ∧
      (∀ t, t + 1 < p.1 →
        p.2[ws'[t]?.getD 0]? = some (BitVec.ofNat 32 (ws'[t + 1]?.getD 0))) ∧
      (∀ u, (∀ t, t + 1 < p.1 → u ≠ ws'[t]?.getD 0) → p.2[u]? = ks0.wnext[u]?) ∧
      K3ShuffleMem E kPtr
        { ks0 with arena := ar, whead := ks0.whead.set lit.toNat first_w, wnext := p.2 }
        Rtail mp) ?_ ?_
  · intro Jc hJc
    have hp0 : ws'[1 - 1]?.getD 0 = ws'[0]'(by omega) := by
      rw [Nat.sub_self, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact wp_jump_state
      (proj := fun p : Nat × List (BitVec 32) =>
        (BitVec.ofNat 32 p.1, BitVec.ofNat 32 (ws'[p.1 - 1]?.getD 0), ()))
      (1, ks0.wnext) (by dsimp only; rw [hp0, hfirst]; rfl)
      (hJc (1, ks0.wnext) m0 ⟨by omega, by omega, hsh0.wnext_len,
        fun _ ht => absurd ht (by omega), fun _ _ => rfl, hm0⟩)
  · rintro Jc ⟨kk, wn⟩ mc ⟨hkk1, hkk_le, hwn_len, hstep, hframe, hmc⟩ ihc
    dsimp only at hkk1 hkk_le hwn_len hstep hframe hmc ihc ⊢
    rw [Blocks.get_here]
    have hkk_b : kk < 2 ^ 32 := by have := cnt.isLt; omega
    have hbkk : (BitVec.ofNat 32 kk).toNat = kk := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkk_b]
    have hpm1_lt : ws'[kk - 1]'(by omega) < 2 * E.maxCl :=
      hw_bnd _ (List.getElem_mem (by omega))
    have hprev_eq : ws'[kk - 1]?.getD 0 = ws'[kk - 1]'(by omega) := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hprev_b : ws'[kk - 1]'(by omega) < 2 ^ 32 := by omega
    have hprev_toNat : (BitVec.ofNat 32 (ws'[kk - 1]'(by omega))).toNat =
        ws'[kk - 1]'(by omega) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprev_b]
    rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
    simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
    refine ⟨fun hlt_bv => ?_, fun hge_bv => ?_⟩
    · rw [BitVec.ult_iff_toNat_lt, hbkk] at hlt_bv
      have hkk_lt : kk < cnt.toNat := hlt_bv
      have hJ_hold : Unit → _ := fun () => ihc
      clear ihc
      have hcur_ar := har_ws kk hkk_lt
      have hcur_len : alen.toNat + kk < ar.length := by rw [har_len]; omega
      have hcur_eq : ar[alen.toNat + kk]'hcur_len = BitVec.ofNat 32 (ws'[kk]'(by omega)) := by
        rw [List.getElem?_eq_getElem hcur_len, Option.some.injEq] at hcur_ar
        exact hcur_ar
      have hprev_shl : (BitVec.ofNat 32 (ws'[kk - 1]?.getD 0) <<< (1 : Nat)).toNat =
          2 * ws'[kk - 1]'(by omega) := by
        rw [hprev_eq, BitVec.toNat_shiftLeft, hprev_toNat]
        simp only [Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hm_aw := sep_cast hmc (k3sh_pull_arena_wlink _ _ _ _ _ _ _ _ _ _)
      clear hmc
      have har_add : (alen + BitVec.ofNat 32 kk).toNat = alen.toNat + kk := by
        have := kittenSub_acap_bounds hE; unfold dimacsBound at this
        rw [BitVec.toNat_add, hbkk, Nat.mod_eq_of_lt (by omega)]
      have hwl_len : (kittenInterleave wn ks0.wblit).length = 4 * E.maxCl := by
        rw [kittenInterleave_length (hwn_len.trans hsh0.wblit_len.symm), hwn_len]; omega
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i _ hpk_wh _ pk0 hpk0 _ hm_st
          rw [hpk_wh, hpk0] at hm_st
          dsimp only at hm_st ⊢
          simp only [har_add, hcur_eq, hprev_shl] at hm_st ⊢
          rw [kittenInterleave_set_even _ (hwn_len.trans hsh0.wblit_len.symm)
            (hwn_len ▸ hpm1_lt)] at hm_st
          have hm_back := sep_cast hm_st (k3sh_sep_arena_wlink_out _ _ _ _ _ _ _ _ _ _)
          have hadd_kk : BitVec.ofNat 32 kk + 1 = BitVec.ofNat 32 (kk + 1) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              show (1 : BitVec 32).toNat = 1 from rfl]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          have hp_next : ws'[kk + 1 - 1]?.getD 0 = ws'[kk]'(by omega) := by
            rw [Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [hadd_kk, ← hp_next]
          refine hJ_hold ()
            (kk + 1, wn.set (ws'[kk - 1]'(by omega)) (BitVec.ofNat 32 (ws'[kk]'(by omega))))
            _ (by change cnt.toNat - (kk + 1) < cnt.toNat - kk; omega)
            ⟨by omega, by omega, by simp [hwn_len], fun t ht => ?_, fun u hu => ?_, hm_back⟩
          · have hkm1_lt : kk - 1 < ws'.length := by rw [hws'_len]; omega
            by_cases htk : t = kk - 1
            · subst htk
              have hk_lt : kk < ws'.length := by rw [hws'_len]; omega
              rw [show kk - 1 + 1 = kk by omega,
                List.getElem?_eq_getElem (l := ws') hkm1_lt,
                List.getElem?_eq_getElem (l := ws') hk_lt,
                Option.getD_some, Option.getD_some,
                List.getElem?_set_self (by rw [hwn_len]; exact hpm1_lt)]
            · have ht_lt : t < ws'.length := by rw [hws'_len]; omega
              rw [List.getElem?_eq_getElem (l := ws') ht_lt, Option.getD_some,
                List.getElem?_set_ne (fun heq => htk
                  (k3sh_nodup_inj hws'_nd hkm1_lt ht_lt heq).symm)]
              have hs := hstep t (by omega)
              rwa [List.getElem?_eq_getElem (l := ws') ht_lt, Option.getD_some] at hs
          · have hkm1_lt : kk - 1 < ws'.length := by rw [hws'_len]; omega
            rw [List.getElem?_set_ne (by
              intro heq; apply hu (kk - 1) (by omega)
              rw [List.getElem?_eq_getElem (l := ws') hkm1_lt, Option.getD_some]
              exact heq.symm)]
            exact hframe u (fun t ht => hu t (by omega))
    · have hkk_eq : kk = cnt.toNat := by
        have hnlt : ¬ (BitVec.ofNat 32 kk).toNat < cnt.toNat := by
          intro h
          rw [← BitVec.ult_iff_toNat_lt] at h
          exact Bool.false_ne_true (hge_bv.symm.trans h)
        rw [hbkk] at hnlt; omega
      have hprev_shl : (BitVec.ofNat 32 (ws'[kk - 1]?.getD 0) <<< (1 : Nat)).toNat =
          2 * ws'[kk - 1]'(by omega) := by
        rw [hprev_eq, BitVec.toNat_shiftLeft, hprev_toNat]
        simp only [Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hwl_len : (kittenInterleave wn ks0.wblit).length = 4 * E.maxCl := by
        rw [kittenInterleave_length (hwn_len.trans hsh0.wblit_len.symm), hwn_len]; omega
      have hm_ww := sep_cast hmc (k3sh_pull_wlink_wtail _ _ _ _ _ _ _ _ _ _)
      clear hmc
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i pk0 hpk0 _ _ hpk_wh _ _ _ pk1 hpk1 _ hm_st
          rw [hpk_wh] at hm_st
          let wnext' := wn.set (ws'[kk - 1]'(by omega)) 0xFFFFFFFF#32
          let ks' : KittenState :=
            { ks0 with
              arena := ar,
              wnext := wnext',
              whead := ks0.whead.set lit.toNat first_w,
              wtail := ks0.wtail.set lit.toNat (BitVec.ofNat 32 (ws'[kk - 1]?.getD 0)) }
          have hfirst_hd : first_w = BitVec.ofNat 32 (ws'.head hne) := by
            rw [hfirst, List.head_eq_getElem]
          have hlast_eq : BitVec.ofNat 32 (ws'[kk - 1]?.getD 0) =
              BitVec.ofNat 32 (ws'.getLast hne) := by
            rw [hprev_eq, List.getLast_eq_getElem]; simp [hws'_len, hkk_eq]
          rw [hpk1, hpk0, hprev_shl,
            kittenInterleave_set_even _ (hwn_len.trans hsh0.wblit_len.symm)
              (hwn_len ▸ hpm1_lt)] at hm_st
          have hm_back := sep_cast hm_st (k3sh_sep_wlink_wtail_out _ _ _ _ _ _ _ _ _ _)
          have hchain' : KittenWChain wnext' (BitVec.ofNat 32 (ws'.head hne)) ws' := by
            have hkm1_lt : kk - 1 < ws'.length := by rw [hws'_len]; omega
            refine k3_wchain_of_list (by simp [wnext', hwn_len]; omega) hne
              (fun w hw => by simp [wnext', hwn_len]; exact hw_bnd w hw)
              (fun t ht => by
                dsimp only [wnext']
                have ht_lt : t < ws'.length := by omega
                rw [List.getElem?_set_ne (fun heq => by
                  have hinj := k3sh_nodup_inj hws'_nd hkm1_lt ht_lt heq
                  omega)]
                have hs := hstep t (by rw [hws'_len] at ht; omega)
                rwa [List.getElem?_eq_getElem (l := ws') ht_lt,
                  List.getElem?_eq_getElem (l := ws') ht,
                  Option.getD_some, Option.getD_some] at hs)
              (by
                dsimp only [wnext']
                have hidx : ws'.length - 1 = kk - 1 := by rw [hws'_len, hkk_eq]
                have hlast_idx : ws'[ws'.length - 1]'(by cases ws' <;> simp_all) =
                    ws'[kk - 1]'hkm1_lt := by simp only [hidx]
                rw [hlast_idx, List.getElem?_set_self (by rw [hwn_len]; exact hpm1_lt)])
          have hfr' : ∀ w, w ∉ ws → wnext'[w]? = ks0.wnext[w]? := fun w hw => by
            dsimp only [wnext']
            have hkm1_lt : kk - 1 < ws'.length := by rw [hws'_len]; omega
            have hw' : w ∉ ws' := fun h => hw (hperm.mem_iff.mp h)
            rw [List.getElem?_set_ne (fun heq => hw' (by
              have hm := List.getElem_mem hkm1_lt
              rw [heq] at hm; exact hm))]
            exact hframe w fun t ht heq => by
              have ht_lt : t < ws'.length := by rw [hws'_len]; omega
              rw [List.getElem?_eq_getElem (l := ws') ht_lt, Option.getD_some] at heq
              have hm := List.getElem_mem ht_lt
              rw [← heq] at hm; exact hw' hm
          have hinv' := k3sh_inv_relink hE hinv0 hmv0 hlit hchain hperm hne
            (by simp [wnext', hwn_len, hsh0.wnext_len]) hchain' hfr' har_len har_old
          rw [← hfirst_hd, ← hlast_eq] at hinv'
          exact hJ ks' _ hinv' hmv0 rfl rfl rfl rfl rfl rfl hm_back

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
      ar0[alen.toNat + t]? = some (BitVec.ofNat 32 (ws[t]'(by omega))))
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
  have hmc_b := kittenSub_maxCl_bounds hE
  have hw0_bnd : ∀ w ∈ ws, w < 2 * E.maxCl := fun w hw => by
    rw [← hsh0.wnext_len]; exact k1_wchain_lt_length hchain w hw
  have har0_perm : (((ar0.drop alen.toNat).take cnt.toNat).map BitVec.toNat).Perm ws := by
    have heq : ((ar0.drop alen.toNat).take cnt.toNat).map BitVec.toNat = ws := by
      apply List.ext_getElem
        (by simp [List.length_take, List.length_drop, har0_len, hws_len]; omega)
      intro t ht1 _
      have ht_c : t < cnt.toNat := by simp [List.length_take] at ht1; omega
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
      have hg := har0_ws t ht_c
      rw [List.getElem?_eq_getElem (by rw [har0_len]; omega), Option.some.injEq] at hg
      have hw_t : ws[t]'(by rw [hws_len]; exact ht_c) < 2 * E.maxCl :=
        hw0_bnd _ (List.getElem_mem (by rw [hws_len]; exact ht_c))
      rw [hg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [heq]
  refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × Nat × List (BitVec 32))
    (fun p => (p.1, BitVec.ofNat 32 p.2.1, ()))
    (fun p => cnt.toNat - p.2.1)
    (fun p mp => p.2.1 ≤ cnt.toNat ∧ p.2.2.length = E.acap ∧
      (∀ j < ks0.alen.toNat, p.2.2[j]? = ks0.arena[j]?) ∧
      (((p.2.2.drop alen.toNat).take cnt.toNat).map BitVec.toNat).Perm ws ∧
      K3ShuffleMem E kPtr { ks0 with arena := p.2.2 } Rtail mp) ?_ ?_
  · intro Jc hJc
    exact wp_jump_state
      (proj := fun p : BitVec 64 × Nat × List (BitVec 32) => (p.1, BitVec.ofNat 32 p.2.1, ()))
      (rng0, 0, ar0) (by simp)
      (hJc (rng0, 0, ar0) m0 ⟨Nat.zero_le _, har0_len, har0_old, har0_perm, hm0⟩)
  · rintro Jc ⟨rng, kk, ar⟩ mc ⟨hkk_le, har_len, har_old, har_perm, hmc⟩ ihc
    dsimp only at hkk_le har_len har_old har_perm hmc ihc ⊢
    rw [Blocks.get_here]
    have hkk_b : kk < 2 ^ 32 := by have := cnt.isLt; omega
    have hbkk : (BitVec.ofNat 32 kk).toNat = kk := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkk_b]
    rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
    simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
    refine ⟨fun hlt_bv => ?_, fun hge_bv => ?_⟩
    · rw [BitVec.ult_iff_toNat_lt, hbkk] at hlt_bv
      have hkk_lt : kk < cnt.toNat := hlt_bv
      have hJ_hold : Unit → _ := fun () => ihc
      clear ihc
      refine wp_join_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
        (fun s => (s.1, s.2, ()))
        (fun s ms => (0 < kk → s.2.toNat < kk) ∧ (kk = 0 → s.2 = 0#32) ∧ ms = mc) ?_ ?_
      · rintro _J1 ⟨rng1, j1⟩ m1 ⟨hj_lt, hj0, hm1_eq⟩
        rw [Blocks.get_here]; dsimp only
        refine wp_join_state (ts := []) (α := List (BitVec 32)) (fun _ => ())
          (fun ar' ms => ar'.length = E.acap ∧
            (∀ j < ks0.alen.toNat, ar'[j]? = ks0.arena[j]?) ∧
            (((ar'.drop alen.toNat).take cnt.toNat).map BitVec.toNat).Perm ws ∧
            K3ShuffleMem E kPtr { ks0 with arena := ar' } Rtail ms) ?_ ?_
        · rintro _J2 ar' m2 ⟨har'_len, har'_old, har'_perm, hm2⟩
          rw [Blocks.get_here]
          have hadd_kk : BitVec.ofNat 32 (kk + 1) = BitVec.ofNat 32 kk + 1#32 := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              show (1#32 : BitVec 32).toNat = 1 from rfl]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          rw [wp_let_add_eq]
          simp only [Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
          refine wp_jump_state
            (proj := fun p : BitVec 64 × Nat × List (BitVec 32) =>
              (p.1, BitVec.ofNat 32 p.2.1, ()))
            (rng1, kk + 1, ar') (by dsimp only; rw [hadd_kk]; rfl)
            (hJ_hold () (rng1, kk + 1, ar') m2
              (by change cnt.toNat - (kk + 1) < cnt.toNat - kk; omega)
              ⟨hkk_lt, har'_len, har'_old, har'_perm, hm2⟩)
        · intro J2 hJ2
          have hJ2_hold : Unit → _ := fun () => hJ2
          clear hJ2
          rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
          simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
          refine ⟨fun hne_bv => ?_, fun _ => by
            rw [wp_jump]
            exact hJ2_hold () ar m1 ⟨har_len, har_old, har_perm, hm1_eq ▸ hmc⟩⟩
          have hne : j1 ≠ BitVec.ofNat 32 kk := fun h => by simp [h] at hne_bv
          have hkk_pos : 0 < kk := Nat.pos_of_ne_zero fun hz0 => by
            subst hz0
            exact hne (by simpa [show BitVec.ofNat 32 0 = 0#32 from rfl] using hj0 rfl)
          have hj1_lt : j1.toNat < kk := hj_lt hkk_pos
          have hac := kittenSub_acap_bounds hE
          have hal_kk : (alen + BitVec.ofNat 32 kk).toNat = alen.toNat + kk := by
            unfold dimacsBound at hac; rw [BitVec.toNat_add, hbkk, Nat.mod_eq_of_lt (by omega)]
          have hal_j1 : (alen + j1).toNat = alen.toNat + j1.toNat := by
            unfold dimacsBound at hac; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have hm_ar : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
              (array (t := i32) kPtr (kittenHdrWords ks0) ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks0.qprev ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks0.qnext ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks0.qstampArr ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks0.whead ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                (kittenInterleave ks0.wnext ks0.wblit) ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks0.wtail ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks0.units ⋆
              (k3ShuffleRest E kPtr ks0 ⋆ Rtail)))))))))) m1 :=
            sep_cast (hm1_eq ▸ hmc) (k3sh_pull8 (A0 := array (t := i32) kPtr (kittenHdrWords ks0)))
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ pk0 hpk0 _ _ _ pk1 hpk1 _ _
              have hm_out := sep_cast (by assumption) (k3sh_sep_arena_out _ _ _ _ _ _ _ _ _ _)
              rw [hpk1, hpk0] at hm_out
              simp only [hal_kk, hal_j1] at hm_out
              have hsw := k3_slice_swap_perm (ar := ar) (off := alen.toNat) (n := cnt.toNat)
                (i := kk) (j := j1.toNat) (by omega) hkk_lt (by omega)
              have hal_nat : alen.toNat = ks0.alen.toNat := congrArg BitVec.toNat halen
              refine hJ2_hold () _ _ ⟨by simp [har_len], fun j hj => ?_, hsw.trans har_perm, hm_out⟩
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              exact har_old j hj
      · intro J1 hJ1
        have hJ1_hold : Unit → _ := fun () => hJ1
        clear hJ1
        rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
        simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
        refine ⟨fun hne => ?_, fun heq => ?_⟩
        · have hne0 : BitVec.ofNat 32 kk ≠ 0#32 := by intro h; simp [h] at hne
          have hkk_pos : 0 < kk := Nat.pos_of_ne_zero fun hz => by subst hz; exact hne0 rfl
          refine k3sh_wp_rng_step rng (BitVec.ofNat 32 kk)
            (fun r' j' => Expr.jump J1 (Arg.var r', Arg.var j', ())) ?_
          dsimp only; rw [wp_jump]
          let rng1 := rng * 6364136223846793005#64 + 1442695040888963407#64
          let j1 := ((BitVec.setWidth 64 (BitVec.ofNat 32 kk) * (rng1 >>> (32 : Nat))) >>>
            (32 : Nat)).setWidth 32
          have hj_lt := k3_rng_idx_lt (by rw [hbkk]; exact hkk_pos) rng1
          rw [hbkk] at hj_lt
          exact hJ1_hold () (rng1, j1) mc ⟨fun _ => hj_lt, fun hz => absurd hz (by omega), rfl⟩
        · rw [wp_jump]
          have heq0 : kk = 0 := by
            by_cases hb0 : BitVec.ofNat 32 kk = 0#32
            · rw [← hbkk, hb0]; rfl
            · have hbt : (BitVec.ofNat 32 kk != 0#32) = true := bne_iff_ne.mpr hb0
              exact absurd (heq.symm.trans hbt) Bool.false_ne_true
          exact hJ1_hold () (rng, 0#32) mc ⟨fun h => absurd h (by omega), fun _ => rfl, rfl⟩
    · have hkk_eq : kk = cnt.toNat := by
        have hnlt : ¬ (BitVec.ofNat 32 kk).toNat < cnt.toNat := by
          intro h; rw [← BitVec.ult_iff_toNat_lt] at h
          exact Bool.false_ne_true (hge_bv.symm.trans h)
        rw [hbkk] at hnlt; omega
      have hal_lt : alen.toNat < ar.length := by rw [har_len]; omega
      have hwh_lt : lit.toNat < ks0.whead.length := by
        rw [hsh0.whead_len]; have := hcl0.nv_le; have := kittenSub_effV_bounds hE; omega
      have hm_aw := sep_cast hmc (k3sh_pull_arena_whead _ _ _ _ _ _ _ _ _ _)
      clear hmc
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i _ pk0 hpk0 _ hm_st
          let ws' := ((ar.drop alen.toNat).take cnt.toNat).map BitVec.toNat
          have hws'_len : ws'.length = cnt.toNat := by
            dsimp only [ws']; simp [List.length_take, List.length_drop, har_len]; omega
          have har_ws' : ∀ t (ht : t < cnt.toNat),
              ar[alen.toNat + t]? = some (BitVec.ofNat 32 (ws'[t]'(by omega))) := fun t ht => by
            rw [List.getElem?_eq_getElem (by rw [har_len]; omega), Option.some.injEq]
            dsimp only [ws']
            simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
            simp
          have hfirst_eq : ar[alen.toNat]'hal_lt = BitVec.ofNat 32 (ws'[0]'(by omega)) := by
            have := har_ws' 0 (by omega)
            rw [Nat.add_zero, List.getElem?_eq_getElem hal_lt, Option.some.injEq] at this
            exact this
          rw [hpk0] at hm_st
          have hm_back := sep_cast hm_st (k3sh_sep_arena_whead_out _ _ _ _ _ _ _ _ _ _)
          exact k3sh_relink_loop_wp hE hinv0 hmv0 halen hlit hcnt_ge2 hws'_len hfit har_len
            har_old har_ws' hfirst_eq har_perm hchain hm_back (hJ rng)


end LeanQbe.T.Examples.Kissat.Proofs.Kitten
