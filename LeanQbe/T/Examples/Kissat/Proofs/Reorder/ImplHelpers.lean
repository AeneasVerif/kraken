/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_up
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.MemLemmas

/-!
# Flat-State Length Bundle & Callee Call Helpers (`Proofs.Reorder.ImplHelpers`)

Provides `FlatLen`, arithmetic index helpers, and small call-framing lemmas (`call_arena_next`,
`call_rescale_scores`, `call_bubble_up`, `call_reorder_sift`, `close_reorder_ret`) used by
`Proofs/Reorder/kissat_reorder_impl.lean` (`0` `Proof.*` imports, `0` `Src.*` imports,
`0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reorder

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Reorder

/-! ## 1. `FlatLen`: Mutable Array Length Bundle for `ReorderFlatMem` -/

/-- Exact length preservation for all `9` mutable scratch arrays in `ReorderFlatMem`. -/
public structure FlatLen (vs0 : ArrVals)
    (ws qp qn qs : List (BitVec 32)) (wl wr sc : List (BitVec 64))
    (hpA psA : List (BitVec 32)) : Prop where
  ws : ws.length = vs0.wsort.length
  qp : qp.length = vs0.q_prev.length
  qn : qn.length = vs0.q_next.length
  qs : qs.length = vs0.q_stamp.length
  wl : wl.length = vs0.tarjan_mark.length / 2
  wr : wr.length = vs0.tarjan_reach.length / 2
  sc : sc.length = vs0.score.length
  hp : hpA.length = vs0.heap.length
  ps : psA.length = vs0.pos.length

public theorem FlatLen.init (vs0 : ArrVals) :
    FlatLen vs0 vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp
      (packPairs64 vs0.tarjan_mark) (packPairs64 vs0.tarjan_reach)
      vs0.score vs0.heap vs0.pos :=
  ⟨rfl, rfl, rfl, rfl, packPairs64_length _, packPairs64_length _, rfl, rfl, rfl⟩

public theorem FlatLen.set_wl {vs0 ws qp qn qs wl wr sc hpA psA}
    (h : FlatLen vs0 ws qp qn qs wl wr sc hpA psA) (i : Nat) (v : BitVec 64) :
    FlatLen vs0 ws qp qn qs (wl.set i v) wr sc hpA psA :=
  { h with wl := by simp [h.wl] }

public theorem FlatLen.set_wr {vs0 ws qp qn qs wl wr sc hpA psA}
    (h : FlatLen vs0 ws qp qn qs wl wr sc hpA psA) (i : Nat) (v : BitVec 64) :
    FlatLen vs0 ws qp qn qs wl (wr.set i v) sc hpA psA :=
  { h with wr := by simp [h.wr] }

public theorem FlatLen.set_ws {vs0 ws qp qn qs wl wr sc hpA psA}
    (h : FlatLen vs0 ws qp qn qs wl wr sc hpA psA) (i : Nat) (v : BitVec 32) :
    FlatLen vs0 (ws.set i v) qp qn qs wl wr sc hpA psA :=
  { h with ws := by simp [h.ws] }

public theorem FlatLen.set_qp {vs0 ws qp qn qs wl wr sc hpA psA}
    (h : FlatLen vs0 ws qp qn qs wl wr sc hpA psA) (i : Nat) (v : BitVec 32) :
    FlatLen vs0 ws (qp.set i v) qn qs wl wr sc hpA psA :=
  { h with qp := by simp [h.qp] }

public theorem FlatLen.set_qn {vs0 ws qp qn qs wl wr sc hpA psA}
    (h : FlatLen vs0 ws qp qn qs wl wr sc hpA psA) (i : Nat) (v : BitVec 32) :
    FlatLen vs0 ws qp (qn.set i v) qs wl wr sc hpA psA :=
  { h with qn := by simp [h.qn] }

public theorem FlatLen.set_qs {vs0 ws qp qn qs wl wr sc hpA psA}
    (h : FlatLen vs0 ws qp qn qs wl wr sc hpA psA) (i : Nat) (v : BitVec 32) :
    FlatLen vs0 ws qp qn (qs.set i v) wl wr sc hpA psA :=
  { h with qs := by simp [h.qs] }

public theorem FlatLen.set_sc {vs0 ws qp qn qs wl wr sc hpA psA}
    (h : FlatLen vs0 ws qp qn qs wl wr sc hpA psA) (i : Nat) (v : BitVec 64) :
    FlatLen vs0 ws qp qn qs wl wr (sc.set i v) hpA psA :=
  { h with sc := by simp [h.sc] }

public theorem FlatLen.with_ws {vs0 ws ws' qp qn qs wl wr sc hpA psA}
    (h : FlatLen vs0 ws qp qn qs wl wr sc hpA psA) (hl : ws'.length = ws.length) :
    FlatLen vs0 ws' qp qn qs wl wr sc hpA psA :=
  { h with ws := hl.trans h.ws }

public theorem FlatLen.with_sc {vs0 ws qp qn qs wl wr sc sc' hpA psA}
    (h : FlatLen vs0 ws qp qn qs wl wr sc hpA psA) (hl : sc'.length = sc.length) :
    FlatLen vs0 ws qp qn qs wl wr sc' hpA psA :=
  { h with sc := hl.trans h.sc }

public theorem FlatLen.with_hp_ps {vs0 ws qp qn qs wl wr sc hpA hpA' psA psA'}
    (h : FlatLen vs0 ws qp qn qs wl wr sc hpA psA)
    (hh : hpA'.length = hpA.length) (hp : psA'.length = psA.length) :
    FlatLen vs0 ws qp qn qs wl wr sc hpA' psA' :=
  { h with hp := hh.trans h.hp, ps := hp.trans h.ps }

public theorem FlatLen.to_pres {h : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {hpA psA : List (BitVec 32)}
    (hok : ReorderOk h vs0) (fl : FlatLen vs0 ws qp qn qs wl wr sc hpA psA) :
    ReorderArrsPres vs0 (mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA) :=
  mkReorderArrVals_pres fl.ws fl.qp fl.qn fl.qs hok.tmk_even fl.wl hok.trc_even fl.wr
    fl.sc fl.hp fl.ps

public theorem FlatLen.to_siftOk {h : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {hpA psA : List (BitVec 32)}
    (hok : ReorderOk h vs0) (fl : FlatLen vs0 ws qp qn qs wl wr sc hpA psA) :
    SiftOk h ws wl qs :=
  ⟨by have := hok.cur_vars_lt; omega,
   by have := hok.wsort_len; have := fl.ws; omega,
   by have := hok.tmk_len; have := fl.wl; omega,
   by have := hok.q_stamp_len; have := fl.qs; omega⟩

public theorem FlatLen.to_heapOk {h : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {hpA psA : List (BitVec 32)}
    (hok : ReorderOk h vs0) (fl : FlatLen vs0 ws qp qn qs wl wr sc hpA psA)
    (scinc' : BitVec 64) :
    HeapOk (h.set_scinc scinc') hpA psA sc :=
  ⟨by change h.cur_vars.toNat < 2 ^ 32; have := hok.cur_vars_lt; omega,
   by change h.cur_vars.toNat ≤ hpA.length; have := hok.heap_len; have := fl.hp; omega,
   by change h.cur_vars.toNat ≤ psA.length; have := hok.pos_len; have := fl.ps; omega,
   by change h.cur_vars.toNat ≤ sc.length; have := hok.score_len; have := fl.sc; omega⟩

public theorem FlatLen.to_reorderOk {h : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {hpA psA : List (BitVec 32)}
    (hok : ReorderOk h vs0) (fl : FlatLen vs0 ws qp qn qs wl wr sc hpA psA) :
    ReorderOk h (mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA) := by
  have hp := fl.to_pres hok
  exact ⟨hok.cur_vars_lt, hok.arena_len_lt, hok.wlen_lt,
    hok.vals_len, hok.flags_len, hok.arena_ok, hok.wvec_len, hok.wstk_len,
    by rw [hp.wsort_len]; exact hok.wsort_len,
    by rw [hp.q_prev_len]; exact hok.q_prev_len,
    by rw [hp.q_next_len]; exact hok.q_next_len,
    by rw [hp.q_stamp_len]; exact hok.q_stamp_len,
    by rw [hp.tmk_len]; exact hok.tmk_even,
    by rw [hp.tmk_len]; exact hok.tmk_len,
    by rw [hp.trc_len]; exact hok.trc_even,
    by rw [hp.trc_len]; exact hok.trc_len,
    by rw [hp.score_len]; exact hok.score_len,
    by rw [hp.heap_len]; exact hok.heap_len,
    by rw [hp.pos_len]; exact hok.pos_len⟩

/-! ## 2. Call-Framing & Return-Closing Helpers -/

/-- Flat `14`-array working memory with header atom `h'` and array pointers read from `h`
(syntactically matching the C0 pointers loaded at the top of `kissat_reorder_impl`). -/
public abbrev ReorderFlatMemHdr (hp : BitVec 64) (h' h : FullHdr)
    (vals : List (BitVec 8))
    (fl ar wvec wstk ws qp qn qs : List (BitVec 32))
    (wl wr sc : List (BitVec 64))
    (hpA psA : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h'.At hp) ⋆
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

/-- Frame a call to `kissat_arena_next(hp, cref)` directly out of `ReorderFlatMem`. -/
public theorem call_arena_next {Γ : Env}
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {hp : BitVec 64} {cref : BitVec 32} {h : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {hpA psA : List (BitVec 32)} {F : ReorderExtraFrame} {R : Mem 64 → Prop}
    {m : Mem 64} {P : Post [i32]} {X : XPost}
    (hok : ReorderOk h vs0)
    (hm : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws qp qn qs wl wr sc hpA psA ⋆ F hp h ⋆ R) m)
    (hcont : ∀ r : BitVec 32, P (r, ()) m) :
    Γ "kissat_arena_next" [i64, i32] [i32] (hp, cref, ()) m P X := by
  apply hArenaNext
  dsimp only [ReorderFlatMem] at hm
  refine ⟨h, vs0.arena,
    array (t := i8) h.values vs0.values ⋆ array (t := i32) h.flags vs0.flags ⋆
    array (t := i32) h.watch_vec vs0.watch_vec ⋆ array (t := i32) h.watch_stk vs0.watch_stk ⋆
    array (t := i32) h.wsort ws ⋆ array (t := i32) h.q_prev qp ⋆
    array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs ⋆
    array64 h.tarjan_mark wl ⋆ array64 h.tarjan_reach wr ⋆ array64 h.score sc ⋆
    array (t := i32) h.heap hpA ⋆ array (t := i32) h.pos psA ⋆ F hp h ⋆ R,
    hok.arena_ok, by framecalc, hcont _⟩

private theorem packPairs64_unpackPairs32 : ∀ xs : List (BitVec 64),
    packPairs64 (unpackPairs32 xs) = xs
  | [] => rfl
  | w :: rest => by
    simp only [unpackPairs32, packPairs64]
    rw [packPairs64_unpackPairs32 rest]
    congr 1
    apply BitVec.eq_of_getElem_eq; intro k hk
    by_cases h32 : k < 32
    · simp [hk, h32]
    · simp [hk, h32, show k - 32 < 32 by omega, show 32 + (k - 32) = k by omega]

/-- Frame a call to `kissat_rescale_scores(hp)` out of `ReorderFlatMem`, preserving `wl`/`wr`! -/
public theorem call_rescale_scores {Γ : Env} {F : ReorderExtraFrame} {L : ArrVals → Prop}
    (hRescale : Γ.Has "kissat_rescale_scores" (rescaleScoresSpecWith F L))
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {hpA psA : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} {P : Post []} {X : XPost}
    (hok : ReorderOk h vs0) (fl : FlatLen vs0 ws qp qn qs wl wr sc hpA psA)
    (hL : L (mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA))
    (hm : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws qp qn qs wl wr sc hpA psA ⋆ F hp h ⋆ R) m)
    (hcont : ∀ (scinc' : BitVec 64) (sc' : List (BitVec 64)) (m' : Mem 64),
      sc'.length = sc.length →
      (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena vs0.watch_vec
        vs0.watch_stk ws qp qn qs wl wr sc' hpA psA ⋆ F hp (h.set_scinc scinc') ⋆ R) m' →
      P () m') :
    Γ "kissat_rescale_scores" [i64] [] (hp, ()) m P X := by
  have hmM : (ReorderMem hp h (mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA) ⋆
      F hp h ⋆ R) m := by
    rw [sep_assoc]
    exact reorderMem_of_flat (by rw [← sep_assoc]; exact hm)
  apply hRescale
  refine ⟨h, mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA, R,
    fl.to_reorderOk hok, hL, hmM, fun scinc' sc' m' hsc' hm' => ?_⟩
  have htm_ev : (unpackPairs32 wl).length % 2 = 0 := by rw [unpackPairs32_length]; omega
  have htr_ev : (unpackPairs32 wr).length % 2 = 0 := by rw [unpackPairs32_length]; omega
  have hmF : (ReorderFlatMem hp (h.set_scinc scinc') vs0.values vs0.flags vs0.arena vs0.watch_vec
      vs0.watch_stk ws qp qn qs (packPairs64 (unpackPairs32 wl)) (packPairs64 (unpackPairs32 wr))
      sc' hpA psA ⋆ F hp (h.set_scinc scinc') ⋆ R) m' := by
    rw [sep_assoc]
    exact reorderMem_to_flat (h := h.set_scinc scinc') htm_ev htr_ev
      (by rw [← sep_assoc]; exact hm')
  rw [packPairs64_unpackPairs32, packPairs64_unpackPairs32] at hmF
  exact hcont scinc' sc' m' hsc' hmF

/-- Frame a call to `kissat_bubble_up(hp, idx)` directly out of `ReorderFlatMemHdr` (at
`h.set_scinc scinc'`). -/
public theorem call_bubble_up {Γ : Env}
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    {hp : BitVec 64} {idx : BitVec 32} {h : FullHdr} {scinc' : BitVec 64} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {hpA psA : List (BitVec 32)} {F : ReorderExtraFrame} {R : Mem 64 → Prop}
    {m : Mem 64} {P : Post []} {X : XPost}
    (hok : ReorderOk h vs0) (fl : FlatLen vs0 ws qp qn qs wl wr sc hpA psA)
    (hm : (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena vs0.watch_vec
      vs0.watch_stk ws qp qn qs wl wr sc hpA psA ⋆ F hp (h.set_scinc scinc') ⋆ R) m)
    (hcont : ∀ (hpA' psA' : List (BitVec 32)) (m' : Mem 64),
      hpA'.length = hpA.length → psA'.length = psA.length →
      (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena vs0.watch_vec
        vs0.watch_stk ws qp qn qs wl wr sc hpA' psA' ⋆ F hp (h.set_scinc scinc') ⋆ R) m' →
      P () m') :
    Γ "kissat_bubble_up" [i64, i32] [] (hp, idx, ()) m P X := by
  have hm' : (ReorderFlatMem hp (h.set_scinc scinc') vs0.values vs0.flags vs0.arena vs0.watch_vec
      vs0.watch_stk ws qp qn qs wl wr sc hpA psA ⋆ F hp (h.set_scinc scinc') ⋆ R) m := hm
  apply hHeapUp
  dsimp only [ReorderFlatMem] at hm'
  refine ⟨h.set_scinc scinc', hpA, psA, sc,
    array (t := i8) (h.set_scinc scinc').values vs0.values ⋆
    array (t := i32) (h.set_scinc scinc').flags vs0.flags ⋆
    array (t := i32) (h.set_scinc scinc').arena vs0.arena ⋆
    array (t := i32) (h.set_scinc scinc').watch_vec vs0.watch_vec ⋆
    array (t := i32) (h.set_scinc scinc').watch_stk vs0.watch_stk ⋆
    array (t := i32) (h.set_scinc scinc').wsort ws ⋆
    array (t := i32) (h.set_scinc scinc').q_prev qp ⋆
    array (t := i32) (h.set_scinc scinc').q_next qn ⋆
    array (t := i32) (h.set_scinc scinc').q_stamp qs ⋆
    array64 (h.set_scinc scinc').tarjan_mark wl ⋆
    array64 (h.set_scinc scinc').tarjan_reach wr ⋆ F hp (h.set_scinc scinc') ⋆ R,
    fl.to_heapOk hok scinc', by dsimp only [HeapMem]; framecalc using hm',
    fun hpA' psA' m' hhp' hps' hm'' => ?_⟩
  dsimp only [HeapMem] at hm''
  have hmOut : (ReorderFlatMem hp (h.set_scinc scinc') vs0.values vs0.flags vs0.arena vs0.watch_vec
      vs0.watch_stk ws qp qn qs wl wr sc hpA' psA' ⋆ F hp (h.set_scinc scinc') ⋆ R) m' := by
    dsimp only [ReorderFlatMem]; framecalc
  exact hcont hpA' psA' m' hhp' hps' hmOut

/-- Close any return path of `kissat_reorder_impl_wp_framed` from `ReorderFlatMemHdr`. -/
public theorem close_reorder_ret {hp r : BitVec 64} {h h' : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {hpA psA : List (BitVec 32)} {F : ReorderExtraFrame} {R : Mem 64 → Prop}
    {m' : Mem 64} {Q : Post [i64]}
    (hok : ReorderOk h vs0) (hhp : ReorderHdrPres h h')
    (fl : FlatLen vs0 ws qp qn qs wl wr sc hpA psA)
    (hm' : (ReorderFlatMemHdr hp h' h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws qp qn qs wl wr sc hpA psA ⋆ F hp h' ⋆ R) m')
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
      (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    Q (r, ()) m' := by
  refine hQ r h' (mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA) m' hhp (fl.to_pres hok) ?_
  rcases hhp with ⟨scinc', qf', ql', qsi', qcs', qss', rfl⟩
  rw [sep_assoc]
  exact reorderMem_of_flat (by rw [← sep_assoc]; exact hm')

/-! ## 3. Small Bit-Vector Index Lemmas for `kissat_reorder_impl` -/

public theorem bv64_mul4_div4 {x : BitVec 64} (hx : x.toNat < 2 ^ 62) :
    (x * 4#64).toNat / 4 = x.toNat := by bv_omega

public theorem bv64_mul8_div8 {x : BitVec 64} (hx : x.toNat < 2 ^ 61) :
    (x * 8#64).toNat / 8 = x.toNat := by bv_omega

public theorem bv32_zext64_mul4_div4 (x : BitVec 32) :
    (x.setWidth 64 * 4#64).toNat / 4 = x.toNat := by
  have := x.isLt; have := bv32_setWidth64_toNat x; bv_omega

public theorem bv32_zext64_mul8_div8 (x : BitVec 32) :
    (x.setWidth 64 * 8#64).toNat / 8 = x.toNat := by
  have := x.isLt; have := bv32_setWidth64_toNat x; bv_omega

public theorem bv32_ushr1_zext64_toNat (x : BitVec 32) :
    ((x >>> (1 : Nat)).setWidth 64).toNat = x.toNat / 2 := by
  rw [bv32_setWidth64_toNat, bv32_lshr1_toNat]

public theorem bv32_ushr1_bv_zext64_toNat (x : BitVec 32) :
    ((x >>> (1#32 : BitVec 32)).setWidth 64).toNat = x.toNat / 2 := by
  rw [bv32_setWidth64_toNat]
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  exact bv32_lshr1_toNat x

public theorem bv64_trunc32_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  simp [BitVec.toNat_setWidth]; omega

public theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x + 1#64).toNat = x.toNat + 1 := by bv_omega

public theorem bv64_sub1_toNat {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by bv_omega

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
