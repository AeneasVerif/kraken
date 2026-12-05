/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reorder.Base
public import LeanQbe.T.Examples.Kissat.Spec.Heap.Base
import LeanQbe.T.AbiLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array

/-!
# Shared FrameCalc Helpers, Flat Working Memory & `u32`/`u64` Pair Packing (`Proofs.Reorder.Basic`)

Provides:
1. `packPairs64` / `unpackPairs32` and `array_i32_eq_array64_pack` / `array64_eq_array_i32_unpack`.
2. `WsortBounded`, `ReorderHdrPres`, `ReorderArrsPres`, and `ReorderOk` helper lemmas.
3. Flat `14`-array working memory `ReorderFlatMem` with `reorderMem_to_flat` / `reorderMem_of_flat`
   bridges for FrameCalc WP proofs (`0` `Proof.*` imports, `0` `Src.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reorder

open Std.ExtHashMap
open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Reorder

/-! ## 1. `array (t := i32)` ↔ `array64` Pair Reinterpretation -/

/-- Pack adjacent `u32` pairs into little-endian `u64` words. -/
@[expose] public def packPairs64 : List (BitVec 32) → List (BitVec 64)
  | [] => []
  | lo :: hi :: rest => ((hi.setWidth 64 <<< 32) ||| lo.setWidth 64) :: packPairs64 rest
  | [_] => []

/-- Unpack `u64` words back into little-endian `u32` pairs. -/
@[expose] public def unpackPairs32 : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | w :: rest => w.setWidth 32 :: (w >>> 32).setWidth 32 :: unpackPairs32 rest

public theorem packPairs64_length : ∀ xs : List (BitVec 32),
    (packPairs64 xs).length = xs.length / 2
  | [] => rfl
  | [_] => by simp [packPairs64]
  | _ :: _ :: rest => by
    simp only [packPairs64, List.length_cons, packPairs64_length rest]; omega

public theorem unpackPairs32_length (ys : List (BitVec 64)) :
    (unpackPairs32 ys).length = 2 * ys.length := by
  induction ys with
  | nil => rfl
  | cons _ _ ih => simp only [unpackPairs32, List.length_cons, ih]; omega

private theorem toBytes_8_split (w : BitVec 64) :
    Int.toBytes 8 (w.toNat : Int) =
      Int.toBytes 4 ((w.setWidth 32).toNat : Int) ++
        Int.toBytes 4 (((w >>> 32).setWidth 32).toNat : Int) := by
  have hw0 : ((w.setWidth 32).toNat : Int) = (w.toNat : Int) % (2 : Int) ^ (8 * 4) := by
    simp only [BitVec.toNat_setWidth]; omega
  have hw1 : (((w >>> 32).setWidth 32).toNat : Int) =
      ((w.toNat : Int) / (2 : Int) ^ 32) % (2 : Int) ^ (8 * 4) := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  rw [hw0, hw1, Int.toBytes_emod (n := 4) (x := (w.toNat : Int)),
    Int.toBytes_emod (n := 4) (x := (w.toNat : Int) / (2 : Int) ^ 32)]
  have hd : ∀ k : Int, (((k / 256) / 256) / 256) / 256 = k / (2 : Int) ^ 32 := fun k => by omega
  simp only [Int.toBytes, Int.take, List.cons_append, List.nil_append, hd]

private theorem cell_i32_eq_int4 (a : BitVec 64) (v : BitVec 32) :
    cell (t := i32) a v = int4 a (v.setWidth 64) := by
  unfold cell int4
  simp only [Ty.bytes, Ty.size, toBits, BitVec.setWidth_eq]
  congr 2
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := ((v.setWidth 64).toNat : Int))]
  congr 1; dsimp only [Int.take]
  simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul, BitVec.toInt_eq_msb_cond,
    BitVec.toNat_setWidth]
  have hlt : 0 ≤ (v.toNat : Int) ∧ (v.toNat : Int) < (2 ^ 32 : Int) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast v.isLt⟩
  have hlt64 : v.toNat < 2 ^ 64 := Nat.lt_trans v.isLt (by decide)
  rw [Nat.mod_eq_of_lt hlt64]
  cases v.msb
  · simp
  · simp only [↓reduceIte, Int.natCast_pow, Int.cast_ofNat_Int]; omega

private theorem cell64_eq_cell_i32_pair (a w : BitVec 64) :
    cell64 a w =
      (cell (t := i32) a (w.setWidth 32) ⋆ cell (t := i32) (a + 4) ((w >>> 32).setWidth 32)) := by
  rw [cell64_eq_word8, word8_eq_int4_sep, cell_i32_eq_int4, cell_i32_eq_int4,
    int4_setWidth32, int4_setWidth32]
  have hdrop : (Int.toBytes 8 (w.toNat : Int)).drop 4 =
      Int.toBytes 4 ((w >>> 32).toNat : Int) := by
    have h1 : (((w >>> 32).setWidth 32).toNat : Int) =
        ((w >>> 32).toNat : Int) % (2 : Int) ^ (8 * 4) := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    rw [toBytes_8_split, List.drop_left' (by simp [Int.toBytes_length]), h1, Int.toBytes_emod]
  unfold int4; rw [hdrop]

private theorem pack_pair_word (lo hi : BitVec 32) :
    let w : BitVec 64 := (hi.setWidth 64 <<< 32) ||| lo.setWidth 64
    w.setWidth 32 = lo ∧ (w >>> 32).setWidth 32 = hi := by
  dsimp only; constructor <;> (apply BitVec.eq_of_getElem_eq; intro k hk; grind)

public theorem array_i32_eq_array64_pack (a : BitVec 64) (xs : List (BitVec 32))
    (heven : xs.length % 2 = 0) :
    array (t := i32) a xs = array64 a (packPairs64 xs) := by
  match xs with
  | [] => rfl
  | [_] => simp at heven
  | lo :: hi :: rest =>
    have hrest : rest.length % 2 = 0 := by simp at heven; omega
    have hlo : (((hi.setWidth 64 <<< 32) ||| lo.setWidth 64).setWidth 32) = lo :=
      (pack_pair_word lo hi).1
    have hhi : ((((hi.setWidth 64 <<< 32) ||| lo.setWidth 64) >>> 32).setWidth 32) = hi :=
      (pack_pair_word lo hi).2
    have hstep : a + BitVec.ofNat 64 (Ty.bytes i32) + BitVec.ofNat 64 (Ty.bytes i32) = a + 8 := by
      change a + 4#64 + 4#64 = a + 8#64; bv_omega
    have h4 : a + BitVec.ofNat 64 (Ty.bytes i32) = a + 4 := by
      change a + 4#64 = a + 4; rfl
    rw [array_cons, array_cons, packPairs64, array64_cons,
      cell64_eq_cell_i32_pair, hlo, hhi, ← h4, hstep,
      array_i32_eq_array64_pack (a + 8) rest hrest, sep_assoc]

public theorem array64_eq_array_i32_unpack (a : BitVec 64) (ys : List (BitVec 64)) :
    array64 a ys = array (t := i32) a (unpackPairs32 ys) := by
  induction ys generalizing a with
  | nil => rfl
  | cons w rest ih =>
    have hstep : a + BitVec.ofNat 64 (Ty.bytes i32) + BitVec.ofNat 64 (Ty.bytes i32) = a + 8 := by
      change a + 4#64 + 4#64 = a + 8#64; bv_omega
    have h4 : a + BitVec.ofNat 64 (Ty.bytes i32) = a + 4 := by
      change a + 4#64 = a + 4; rfl
    rw [array64_cons, cell64_eq_cell_i32_pair, unpackPairs32, array_cons, array_cons,
      ← h4, hstep, ih (a + 8), sep_assoc]

/-! ## 2. `WsortBounded` & Bit-Vector Index Helpers -/

public theorem wb_zero (ws : List (BitVec 32)) (cv : Nat) : WsortBounded ws 0 cv :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

public theorem wb_set {ws : List (BitVec 32)} {n cv idx : Nat}
    (v : BitVec 32) (h : WsortBounded ws n cv) (hv : v.toNat < cv) :
    WsortBounded (ws.set idx v) n cv := by
  intro i hi; have := h i hi; grind

public theorem wb_push {ws : List (BitVec 32)} {n cv : Nat} {v : BitVec 32}
    (h : WsortBounded ws n cv) (hn : n < ws.length) (hv : v.toNat < cv) :
    WsortBounded (ws.set n v) (n + 1) cv := by
  intro i hi; by_cases he : i = n
  · subst he; grind
  · have := h i (by omega); grind

public theorem wb_get {ws : List (BitVec 32)} {n cv i : Nat}
    (h : WsortBounded ws n cv) (hi : i < n) (hl : i < ws.length) :
    (ws[i]'hl).toNat < cv := by
  have h1 := h i hi; rw [List.getElem?_eq_getElem hl, Option.getD_some] at h1; exact h1

public theorem wb_swap {ws : List (BitVec 32)} {n cv i j : Nat}
    {vi vj : BitVec 32} (hwb : WsortBounded ws n cv)
    (hvi : vi.toNat < cv) (hvj : vj.toNat < cv) :
    WsortBounded ((ws.set i vi).set j vj) n cv :=
  wb_set _ (wb_set _ hwb hvi) hvj

public theorem wb_lift {ws ws' : List (BitVec 32)} {k n cv : Nat}
    (hwb : WsortBounded ws n cv) (hwb' : WsortBounded ws' k cv)
    (hpres : ∀ j, k ≤ j → ws'[j]? = ws[j]?) : WsortBounded ws' n cv := by
  intro j hj; by_cases hjk : j < k
  · exact hwb' j hjk
  · rw [hpres j (Nat.le_of_not_lt hjk)]; exact hwb j hj

public theorem wb_shrink {ws : List (BitVec 32)} {k n cv : Nat}
    (hwb : WsortBounded ws n cv) (hk : k ≤ n) : WsortBounded ws k cv :=
  fun j hj => hwb j (Nat.lt_of_lt_of_le hj hk)

public theorem bv32_setWidth64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  grind

public theorem bv64_shl1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  grind

public theorem bv64_lshr1_toNat (x : BitVec 64) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem bv32_lshr1_toNat (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## 3. `ReorderHdrPres`, `ReorderArrsPres` & `ReorderOk` Helpers -/

public theorem reorderArrs_nodup : reorderArrs.Nodup := by decide

public theorem reorderHdrPres_refl (h : FullHdr) : ReorderHdrPres h h := by
  refine ⟨h.scinc, h.q_first, h.q_last, h.q_search_idx, h.q_cur_stamp, h.q_search_stamp, ?_⟩
  cases h; rfl

public theorem reorderHdrPres_set_scinc (h : FullHdr) (scinc' : BitVec 64) :
    ReorderHdrPres h (h.set_scinc scinc') := by
  refine ⟨scinc', h.q_first, h.q_last, h.q_search_idx, h.q_cur_stamp, h.q_search_stamp, ?_⟩
  cases h; rfl

public theorem reorderHdrPres_set_q5 (h : FullHdr) (qf ql qsi qcs qss : BitVec 64) :
    ReorderHdrPres h
      (((((h.set_q_first qf).set_q_last ql).set_q_search_idx qsi).set_q_cur_stamp
        qcs).set_q_search_stamp qss) := by
  refine ⟨h.scinc, qf, ql, qsi, qcs, qss, ?_⟩
  cases h; rfl

public theorem reorderHdrPres_set_q5_alt (h : FullHdr) (qf ql qcs qsi qss : BitVec 64) :
    ReorderHdrPres h
      (((((h.set_q_first qf).set_q_last ql).set_q_cur_stamp qcs).set_q_search_idx
        qsi).set_q_search_stamp qss) := by
  refine ⟨h.scinc, qf, ql, qsi, qcs, qss, ?_⟩
  cases h; rfl

public theorem reorderHdrPres_trans {h1 h2 h3 : FullHdr}
    (h12 : ReorderHdrPres h1 h2) (h23 : ReorderHdrPres h2 h3) :
    ReorderHdrPres h1 h3 := by
  rcases h12 with ⟨a1, b1, c1, d1, e1, f1, rfl⟩
  rcases h23 with ⟨a2, b2, c2, d2, e2, f2, rfl⟩
  refine ⟨a2, b2, c2, d2, e2, f2, ?_⟩
  cases h1; rfl

public theorem reorderHdrPres_cfgEq {h h' : FullHdr} (hp : ReorderHdrPres h h') :
    h.CfgEq h' := by
  rcases hp with ⟨_, _, _, _, _, _, rfl⟩; rfl

public theorem reorderHdrPres_cur_vars {h h' : FullHdr} (hp : ReorderHdrPres h h') :
    h'.cur_vars = h.cur_vars := by
  rcases hp with ⟨_, _, _, _, _, _, rfl⟩; rfl

public theorem reorderHdrPres_cur_level {h h' : FullHdr} (hp : ReorderHdrPres h h') :
    h'.cur_level = h.cur_level := by
  rcases hp with ⟨_, _, _, _, _, _, rfl⟩; rfl

public theorem reorderHdrPres_fuel {h h' : FullHdr} (hp : ReorderHdrPres h h') :
    h'.fuel = h.fuel := by
  rcases hp with ⟨_, _, _, _, _, _, rfl⟩; rfl

public theorem reorderHdrPres_arena_len {h h' : FullHdr} (hp : ReorderHdrPres h h') :
    h'.arena_len = h.arena_len := by
  rcases hp with ⟨_, _, _, _, _, _, rfl⟩; rfl

public theorem reorderHdrPres_wlen {h h' : FullHdr} (hp : ReorderHdrPres h h') :
    h'.wlen = h.wlen := by
  rcases hp with ⟨_, _, _, _, _, _, rfl⟩; rfl

public theorem reorderHdrPres_wsort {h h' : FullHdr} (hp : ReorderHdrPres h h') :
    h'.wsort = h.wsort := by
  rcases hp with ⟨_, _, _, _, _, _, rfl⟩; cases h; rfl

public theorem reorderHdrPres_cur_vars_lt {h h' : FullHdr} (hp : ReorderHdrPres h h')
    (hlt : h.cur_vars.toNat < 2 ^ 29) : h'.cur_vars.toNat < 2 ^ 29 := by
  rw [reorderHdrPres_cur_vars hp]; exact hlt

public theorem reorderOk_of_hdrPres {h h' : FullHdr} {vs : ArrVals}
    (hp : ReorderHdrPres h h') (hok : ReorderOk h vs) : ReorderOk h' vs := by
  rcases hp with ⟨sc, qf, ql, qsi, qcs, qss, rfl⟩
  cases h
  exact ⟨hok.cur_vars_lt, hok.arena_len_lt, hok.wlen_lt, hok.vals_len, hok.vals_lt,
    hok.flags_len, ⟨hok.arena_ok.len_le, hok.arena_ok.cap, hok.arena_ok.cap_lt⟩,
    hok.wvec_len, hok.wstk_len, hok.wsort_len, hok.q_prev_len,
    hok.q_next_len, hok.q_stamp_len, hok.tmk_even, hok.tmk_len, hok.trc_even, hok.trc_len,
    hok.score_len, hok.heap_len, hok.pos_len⟩

public theorem reorderArrsPres_refl (vs : ArrVals) : ReorderArrsPres vs vs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem reorderArrsPres_trans {v1 v2 v3 : ArrVals}
    (h12 : ReorderArrsPres v1 v2) (h23 : ReorderArrsPres v2 v3) :
    ReorderArrsPres v1 v3 :=
  ⟨h23.values_eq.trans h12.values_eq, h23.flags_eq.trans h12.flags_eq,
   h23.arena_eq.trans h12.arena_eq, h23.watch_vec_eq.trans h12.watch_vec_eq,
   h23.watch_stk_eq.trans h12.watch_stk_eq, h23.wsort_len.trans h12.wsort_len,
   h23.q_prev_len.trans h12.q_prev_len, h23.q_next_len.trans h12.q_next_len,
   h23.q_stamp_len.trans h12.q_stamp_len, h23.tmk_len.trans h12.tmk_len,
   h23.trc_len.trans h12.trc_len, h23.score_len.trans h12.score_len,
   h23.heap_len.trans h12.heap_len, h23.pos_len.trans h12.pos_len⟩

/-! ## 4. Flat `14`-Array Working Memory & Bridges -/

/-- Flat separating conjunction of the `14` arrays touched by `kissat_reorder_impl`, with
`tarjan_mark` and `tarjan_reach` viewed as `u64[]` weight arrays (`wl`, `wr`). -/
public abbrev ReorderFlatMem (hp : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8))
    (fl ar wvec wstk ws qp qn qs : List (BitVec 32))
    (wl wr sc : List (BitVec 64))
    (hpA psA : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆
  array (t := i8) h.values vals ⋆
  array (t := i32) h.flags fl ⋆
  array (t := i32) h.arena ar ⋆
  array (t := i32) h.watch_vec wvec ⋆
  array (t := i32) h.watch_stk wstk ⋆
  array (t := i32) h.wsort ws ⋆
  array (t := i32) h.q_prev qp ⋆
  array (t := i32) h.q_next qn ⋆
  array (t := i32) h.q_stamp qs ⋆
  array64 h.tarjan_mark wl ⋆
  array64 h.tarjan_reach wr ⋆
  array64 h.score sc ⋆
  array (t := i32) h.heap hpA ⋆
  array (t := i32) h.pos psA

/-- Unfold `ReorderMem hp h vs` into `ReorderFlatMem` packing `tarjan_mark`/`tarjan_reach` into
`u64[]` arrays. -/
public theorem reorderMem_to_flat {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (htm : vs.tarjan_mark.length % 2 = 0) (htr : vs.tarjan_reach.length % 2 = 0)
    (hm : (ReorderMem hp h vs ⋆ R) m) :
    (ReorderFlatMem hp h vs.values vs.flags vs.arena vs.watch_vec vs.watch_stk vs.wsort
      vs.q_prev vs.q_next vs.q_stamp (packPairs64 vs.tarjan_mark) (packPairs64 vs.tarjan_reach)
      vs.score vs.heap vs.pos ⋆ R) m := by
  simp only [ReorderMem, ArrSet, reorderArrs, reorderReadArrs, reorderMutArrs,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, ArrSet.sepL, arrAtom] at hm
  rw [array_i32_eq_array64_pack h.tarjan_mark vs.tarjan_mark htm,
    array_i32_eq_array64_pack h.tarjan_reach vs.tarjan_reach htr] at hm
  dsimp only [ReorderFlatMem]
  framecalc

/-- Build an updated `ArrVals` from flat working arrays (`tarjan_mark`/`tarjan_reach` unpacked back
to `u32[]`). -/
@[expose] public def mkReorderArrVals (vs0 : ArrVals)
    (ws qp qn qs : List (BitVec 32)) (wl wr sc : List (BitVec 64))
    (hpA psA : List (BitVec 32)) : ArrVals :=
  { vs0 with
    wsort := ws, q_prev := qp, q_next := qn, q_stamp := qs,
    tarjan_mark := unpackPairs32 wl, tarjan_reach := unpackPairs32 wr,
    score := sc, heap := hpA, pos := psA }

/-- Refold `ReorderFlatMem` back into `ReorderMem hp h (mkReorderArrVals ...)` with unpacked
`tarjan_mark` / `tarjan_reach`. -/
public theorem reorderMem_of_flat {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {hpA psA : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws qp qn qs wl wr sc hpA psA ⋆ R) m) :
    (ReorderMem hp h (mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA) ⋆ R) m := by
  dsimp only [ReorderFlatMem] at hm
  simp only [ReorderMem, ArrSet, reorderArrs, reorderReadArrs, reorderMutArrs,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, ArrSet.sepL, arrAtom,
    mkReorderArrVals]
  rw [← array64_eq_array_i32_unpack h.tarjan_mark wl,
    ← array64_eq_array_i32_unpack h.tarjan_reach wr]
  framecalc

public theorem mkReorderArrVals_pres {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {hpA psA : List (BitVec 32)}
    (hws : ws.length = vs0.wsort.length)
    (hqp : qp.length = vs0.q_prev.length)
    (hqn : qn.length = vs0.q_next.length)
    (hqs : qs.length = vs0.q_stamp.length)
    (htm_even : vs0.tarjan_mark.length % 2 = 0)
    (hwl : wl.length = vs0.tarjan_mark.length / 2)
    (htr_even : vs0.tarjan_reach.length % 2 = 0)
    (hwr : wr.length = vs0.tarjan_reach.length / 2)
    (hsc : sc.length = vs0.score.length)
    (hhp : hpA.length = vs0.heap.length)
    (hps : psA.length = vs0.pos.length) :
    ReorderArrsPres vs0 (mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA) :=
  ⟨rfl, rfl, rfl, rfl, rfl, hws, hqp, hqn, hqs,
   by simp [mkReorderArrVals, unpackPairs32_length, hwl]; omega,
   by simp [mkReorderArrVals, unpackPairs32_length, hwr]; omega,
   hsc, hhp, hps⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
