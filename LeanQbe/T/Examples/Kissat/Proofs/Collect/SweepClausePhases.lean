/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_sweep_clause
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Sweep-Clause Core Invariant & Watch-Slice Phase Helpers (`Proofs.Collect.SweepClausePhases`)

Small-footprint `CollectSweepHdrFrame`, `ArrLensOk`, `Level0WitnessInv`, `BinOnlyWatchesInv`,
`WatchSliceLtOk`, `SweepClauseCoreInv`, and clause-filtering step lemmas for `Proofs.Collect`
(`0` `Src.*`, `0` `Proof.*`, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Header & `ArrLensOk` Helpers -/

public theorem collectSweepHdrFrame_refl (h : FullHdr) : CollectSweepHdrFrame h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem collectSweepHdrFrame_trans {h1 h2 h3 : FullHdr}
    (h12 : CollectSweepHdrFrame h1 h2) (h23 : CollectSweepHdrFrame h2 h3) :
    CollectSweepHdrFrame h1 h3 :=
  ⟨h12.cfg.trans h23.cfg, h23.cur_vars.trans h12.cur_vars,
   h23.arena_len.trans h12.arena_len, h23.arena_garbage.trans h12.arena_garbage,
   h23.first_reducible.trans h12.first_reducible, h23.num_irred.trans h12.num_irred,
   h23.num_redundant.trans h12.num_redundant, h23.dense_mode.trans h12.dense_mode,
   h23.inconsistent.trans h12.inconsistent, h23.fuel.trans h12.fuel,
   h23.tmp_len.trans h12.tmp_len, h23.probing.trans h12.probing,
   h23.min_clr_len.trans h12.min_clr_len, h23.extend_len.trans h12.extend_len,
   h23.delayed_len.trans h12.delayed_len, h23.d_cur.trans h12.d_cur,
   h23.d_val.trans h12.d_val⟩

public theorem collectSweepHdrFrame_pushWatch (h : FullHdr) (wlen' wu' : BitVec 64) :
    CollectSweepHdrFrame h (pushWatchHdr h wlen' wu') := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem collectSweepHdrFrame_set_wusable (h : FullHdr) (wu' : BitVec 64) :
    CollectSweepHdrFrame h (h.set_wusable wu') := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem collectSweepHdrFrame_set_oom (h : FullHdr) (oom' : BitVec 64) :
    CollectSweepHdrFrame h (h.set_oom oom') := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem collectSweepHdrFrame_set_num_binary (h : FullHdr) (nb' : BitVec 64) :
    CollectSweepHdrFrame h (h.set_num_binary nb') := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem collectSweepHdrFrame_assignLvl0 (h : FullHdr)
    (unass' qsi' qss' qf' ql' hl' : BitVec 64) :
    CollectSweepHdrFrame h (assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl') := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem collectSweepHdrFrame_backtrack (h : FullHdr)
    (ta' ba' hl' unass' qsi' qss' te' prop' tlvl : BitVec 64) :
    CollectSweepHdrFrame h (backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' tlvl) := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem denseHdrBounds_to_watch {h : FullHdr} (hb : DenseHdrBounds h) :
    WatchHdrBounds h :=
  ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩

public theorem denseHdrBounds_set_oom {h : FullHdr} (hb : DenseHdrBounds h) (oom' : BitVec 64) :
    DenseHdrBounds (h.set_oom oom') := by
  cases h; exact ⟨hb.1, hb.2, hb.3, hb.4, hb.5, hb.6, hb.7, hb.8⟩

public theorem denseHdrBounds_set_num_binary {h : FullHdr} (hb : DenseHdrBounds h)
    (nb' : BitVec 64) : DenseHdrBounds (h.set_num_binary nb') := by
  cases h; exact ⟨hb.1, hb.2, hb.3, hb.4, hb.5, hb.6, hb.7, hb.8⟩

public theorem denseHdrBounds_pushWatch {h : FullHdr} (hb : DenseHdrBounds h)
    {wlen' wu' : BitVec 64} (hw : WatchHdrBounds (pushWatchHdr h wlen' wu')) :
    DenseHdrBounds (pushWatchHdr h wlen' wu') := by
  cases h; exact ⟨hw.1, hb.2, hw.2, hw.3, hb.5, hw.4, hb.7, hb.8⟩

public theorem arrLensOk_sweep_to_denseProp {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h collectSweepClauseArrs vs) :
    ArrLensOk h densePropArrs vs :=
  arrLensOk_subset (by decide) hlen

public theorem arrLensOk_sweep_of_assignLvl0 {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h collectSweepClauseArrs vs) {lit : BitVec 32}
    {fl' qp' qn' hp' ps' : List (BitVec 32)} {ph' : List (BitVec 8)}
    (hfl : fl'.length = h.max_vars.toNat) (hqp : qp'.length = h.max_vars.toNat)
    (hqn : qn'.length = h.max_vars.toNat) (hhp : hp'.length = h.max_vars.toNat)
    (hps : ps'.length = h.max_vars.toNat) (hph : ph'.length = h.max_vars.toNat)
    {h' : FullHdr} (hc : h.CfgEq h') :
    let v := lit.toNat / 2
    let vs' := (((((((((((vs.set .values ((vs.values.set lit.toNat 1#8).set
      (lit.toNat ^^^ 1) 0xFF#8)).set .phases ph').set .flags fl').set
      .level (vs.level.set v 0#32)).set .reason (vs.reason.set v 0xFFFFFFFF#32)).set
      .trail (vs.trail.set h.trail_end.toNat lit)).set
      .trail_pos (vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat))).set
      .q_prev qp').set .q_next qn').set .heap hp').set .pos ps')
    ArrLensOk h' collectSweepClauseArrs vs' := by
  intro v vs'
  refine arrLensOk_subset_congr_hdr hc (List.Subset.refl _) ?_
  refine arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set ?_
    .q_prev qp' hqp) .q_next qn' hqn) .heap hp' hhp) .pos ps' hps
  refine arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set ?_
    .level _ (List.length_set.trans (hlen .level (by decide))))
    .reason _ (List.length_set.trans (hlen .reason (by decide))))
    .trail _ (List.length_set.trans (hlen .trail (by decide))))
    .trail_pos _ (List.length_set.trans (hlen .trail_pos (by decide)))
  exact arrLensOk_set (arrLensOk_set (arrLensOk_set hlen
    .values _ (List.length_set.trans (List.length_set.trans (hlen .values (by decide)))))
    .phases ph' hph) .flags fl' hfl

public theorem arrLensOk_sweep_of_backtrack {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h collectSweepClauseArrs vs)
    {vals' ptgt' pbst' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hva : vals'.length = vs.values.length) (hpt : ptgt'.length = vs.phases_target.length)
    (hpb : pbst'.length = vs.phases_best.length) (hlv : lvl'.length = vs.level.length)
    (hrs : rsns'.length = vs.reason.length) (htrl : trl'.length = vs.trail.length)
    (htp : tpos'.length = vs.trail_pos.length) (hhp : hp'.length = vs.heap.length)
    (hps : ps'.length = vs.pos.length) {h' : FullHdr} (hc : h.CfgEq h') :
    let vs' := ((((((((vs.set .values vals').set .phases_target ptgt').set .phases_best
      pbst').set .level lvl').set .reason rsns').set .trail trl').set .trail_pos tpos').set
      .heap hp').set .pos ps'
    ArrLensOk h' collectSweepClauseArrs vs' := by
  refine arrLensOk_subset_congr_hdr hc (List.Subset.refl _) ?_
  refine arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set ?_
    .reason rsns' (hrs.trans (hlen .reason (by decide))))
    .trail trl' (htrl.trans (hlen .trail (by decide))))
    .trail_pos tpos' (htp.trans (hlen .trail_pos (by decide))))
    .heap hp' (hhp.trans (hlen .heap (by decide))))
    .pos ps' (hps.trans (hlen .pos (by decide)))
  exact arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set hlen
    .values vals' (hva.trans (hlen .values (by decide))))
    .phases_target ptgt' (hpt.trans (hlen .phases_target (by decide))))
    .phases_best pbst' (hpb.trans (hlen .phases_best (by decide))))
    .level lvl' (hlv.trans (hlen .level (by decide)))

/-! ## 2. `BitVec`, `List`, `Level0WitnessInv`, & `BinOnlyWatchesInv` Helpers -/

public theorem sc_bv8_dom_lt0 {x : BitVec 8} (hx : x = 0#8 ∨ x = 1#8 ∨ x = 0xFF#8) :
    BitVec.slt (BitVec.signExtend 32 x) 0#32 = true ↔ x = 0xFF#8 := by
  rcases hx with rfl | rfl | rfl <;> decide
public theorem sc_bv8_dom_gt0 {x : BitVec 8} (hx : x = 0#8 ∨ x = 1#8 ∨ x = 0xFF#8) :
    BitVec.slt 0#32 (BitVec.signExtend 32 x) = true ↔ x = 1#8 := by
  rcases hx with rfl | rfl | rfl <;> decide
public theorem sc_bv8_dom_eq0 {x : BitVec 8} (hx : x = 0#8 ∨ x = 1#8 ∨ x = 0xFF#8) :
    BitVec.signExtend 32 x = 0#32 ↔ x = 0#8 := by
  rcases hx with rfl | rfl | rfl <;> decide

public theorem sc_bv32_bin_watch_props {l : BitVec 32} (hl : l.toNat < 2 ^ 30) :
    let w := (l &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    (w &&& 0x80000000#32) ≠ 0#32 ∧ w ≠ 0xFFFFFFFF#32 ∧
    (w &&& 0x7FFFFFFF#32).toNat = l.toNat := by
  intro w
  have hand : l &&& 0x7FFFFFFF#32 = l := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)])
  have hlo : w &&& 0x7FFFFFFF#32 = l := by
    dsimp only [w]; rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
      show (0x7FFFFFFF#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0x7FFFFFFF#32 from rfl,
      show (0x80000000#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero, hand]
  have hhi : w &&& 0x80000000#32 = 0x80000000#32 := by
    dsimp only [w]; rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
      show (0x7FFFFFFF#32 &&& 0x80000000#32 : BitVec 32) = 0#32 from rfl,
      show (0x80000000#32 &&& 0x80000000#32 : BitVec 32) = 0x80000000#32 from rfl,
      BitVec.and_zero, BitVec.zero_or]
  refine ⟨by rw [hhi]; decide, fun he => ?_, by rw [hlo]⟩
  have h1 := congrArg (fun x : BitVec 32 => (x &&& 0x7FFFFFFF#32).toNat) he
  rw [hlo, show (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl] at h1
  omega

public theorem sc_drop_take_add_one {α : Type} (xs : List α) {off n : Nat}
    (hn : off + n < xs.length) :
    (xs.drop off).take (n + 1) = (xs.drop off).take n ++ [xs[off + n]'hn] := by
  have h1 : n < (xs.drop off).length := by simp; omega
  rw [List.take_add_one, List.getElem?_eq_getElem h1, Option.toList_some, List.getElem_drop]

public theorem arenaClausesInv_of_prefix_agree {F_cur : List (List Nat)} {cv alen : Nat}
    {ar ar' : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur cv alen ar)
    (har : alen ≤ ar.length) (har' : alen ≤ ar'.length)
    (hpre : ∀ i < alen, ar'[i]? = ar[i]?) :
    ArenaClausesInv F_cur cv alen ar' := by
  have hnxt : ∀ r ∈ arenaClauseRefs ar alen,
      arenaNextOff ar' alen r = arenaNextOff ar alen r := fun r hr => by
    have hwf := ha.refs_wf r hr
    exact arenaNextOff_congr_block (hpre r (by omega)) (hpre (r + 2) (by omega))
      fun k _ hk2 => hpre k (Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1)
  have hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen := arenaClauseRefs_congr hnxt
  have hcl : ∀ r ∈ arenaClauseRefs ar alen,
      arenaHdr ar' r = arenaHdr ar r ∧ arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := fun r hr => by
    have hwf := ha.refs_wf r hr
    have h0 := hpre r (by omega)
    have h2 := hpre (r + 2) (by omega)
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [h2]
    refine ⟨by unfold arenaHdr; rw [h0], hsz,
      by unfold arenaClauseGarb arenaHdr; rw [h0],
      arenaClauseLits_eq_of_hold (by unfold arenaClauseSize at hwf ⊢; omega)
        (by unfold arenaClauseSize at hwf hsz ⊢; rw [hsz]; omega) hsz
        fun j hj => hpre (r + 3 + j) (by omega)⟩
  refine ⟨ha.len_ok, fun r hr => ?_, fun r hr hsh => ?_, fun r hr hng l hl => ?_,
    fun r hr hng => ?_⟩
  · rw [hrefs] at hr; have h := ha.refs_wf r hr
    rw [hnxt r hr, (hcl r hr).2.1]; exact h
  · rw [hrefs] at hr; rw [(hcl r hr).1] at hsh
    obtain ⟨t, ht1, ht2, ht3⟩ := ha.shrk_term r hr hsh
    exact ⟨t, by rw [(hcl r hr).2.1]; exact ht1, ht2, by rw [hpre t ht2]; exact ht3⟩
  · rw [hrefs] at hr; rw [(hcl r hr).2.2.1] at hng; rw [(hcl r hr).2.2.2] at hl
    exact ha.lits_lt r hr hng l hl
  · rw [hrefs] at hr; rw [(hcl r hr).2.2.1] at hng; rw [(hcl r hr).2.2.2]
    exact ha.entails r hr hng

public theorem binOnlyWatchSliceOk_relocate {F_cur : List (List Nat)} {cv : Nat}
    {wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    BinOnlyWatchSliceOk F_cur cv wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))

public theorem binOnlyWatchSliceOk_append_bin {F_cur : List (List Nat)} {cv : Nat}
    {wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 : BitVec 32}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) (hw0 : wstk'[p' + rem]? = some w0)
    (hf : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    BinOnlyWatchSliceOk F_cur cv wstk' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty => exact .bin (by simpa using hw0) hf hne hlt hent .empty
  | @bin p rem w hp hf0 hn0 hl0 he0 _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf0 hn0 hl0 he0
      (ih (p' := p' + 1)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0))

public theorem binOnlyWatchSliceOk_to_watch {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with | empty => exact .empty | bin a b c d e _ ih => exact .bin a b c d e ih

public theorem binOnlyWatchSliceOk_to_dense {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    DenseWatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with | empty => exact .empty | bin a b c d e _ ih => exact .bin a b c d e ih

public theorem binOnlyWatchesInv_to_mode {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (h : BinOnlyWatchesInv F_cur cv wl wvec wstk) :
    ModeWatchesInv F_cur cv al wl dm ar wvec wstk := by
  by_cases hc : dm = 0#64 <;> simp only [ModeWatchesInv, hc, ↓reduceIte]
  · exact ⟨h.layout, fun l hl => binOnlyWatchSliceOk_to_watch (h.slices l hl)⟩
  · exact ⟨h.layout, fun l hl => binOnlyWatchSliceOk_to_dense (h.slices l hl)⟩

public theorem binOnlyWatchesInv_push_bin {F_cur : List (List Nat)} {cv wl wl' : Nat}
    {wvec wstk wvec' wstk' : List (BitVec 32)} {lit oth : BitVec 32} {ok : Bool}
    (hbin : BinOnlyWatchesInv F_cur cv wl wvec wstk)
    (hlay' : WatchStackLayout cv wl' wvec' wstk')
    (hlit_lt : lit.toNat < 2 * cv) (hoth_lt : oth.toNat < 2 * cv) (hcv_bd : 2 * cv ≤ 2 ^ 30)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, oth.toNat]))
    (hoth : ∀ l < 2 * cv, l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hok_t : ok = true →
      lit.toNat < 2 * cv ∧
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat + 1 ∧
      (∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? =
        some ((oth &&& 0x7FFFFFFF#32) ||| 0x80000000#32))
    (hok_f : ok = false → lit.toNat < 2 * cv →
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
      ∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) :
    BinOnlyWatchesInv F_cur cv wl' wvec' wstk' := by
  have hp := sc_bv32_bin_watch_props (l := oth) (by omega)
  refine ⟨hlay', fun l hl => ?_⟩
  by_cases hle : l = lit.toNat
  · subst hle; cases ok with
    | false =>
      obtain ⟨hsz, hslice⟩ := hok_f rfl hlit_lt; rw [hsz]
      exact binOnlyWatchSliceOk_relocate hslice (hbin.slices _ hlit_lt)
    | true =>
      obtain ⟨_, hsz, hpre, hw0⟩ := hok_t rfl; rw [hsz]
      exact binOnlyWatchSliceOk_append_bin hpre (hbin.slices _ hlit_lt) hw0 hp.1 hp.2.1
        (by rw [hp.2.2]; exact hoth_lt) (by rw [hp.2.2]; exact hent)
  · obtain ⟨hsz, hslice⟩ := hoth l hl hle; rw [hsz]
    exact binOnlyWatchSliceOk_relocate hslice (hbin.slices l hl)

public theorem binOnlyWatchesInv_pop_bin {F_cur : List (List Nat)} {cv wl0 wl2 : Nat}
    {wvec0 wstk0 wvec2 wstk2 wvec3 wstk3 : List (BitVec 32)} {lit : Nat}
    (hb0 : BinOnlyWatchesInv F_cur cv wl0 wvec0 wstk0)
    (hb2 : BinOnlyWatchesInv F_cur cv wl2 wvec2 wstk2)
    (hlay3 : WatchStackLayout cv wl2 wvec3 wstk3) (hlit : lit < 2 * cv)
    (hpop_lit : watchSize wvec3 lit = watchSize wvec0 lit ∧
      ∀ k < watchSize wvec0 lit, wstk3[watchOff wvec3 lit + k]? = wstk0[watchOff wvec0 lit + k]?)
    (hpop_oth : ∀ l < 2 * cv, l ≠ lit →
      watchSize wvec3 l = watchSize wvec2 l ∧
      ∀ k < watchSize wvec2 l, wstk3[watchOff wvec3 l + k]? = wstk2[watchOff wvec2 l + k]?) :
    BinOnlyWatchesInv F_cur cv wl2 wvec3 wstk3 := by
  refine ⟨hlay3, fun l hl => ?_⟩
  by_cases hle : l = lit
  · rw [hle, hpop_lit.1]; exact binOnlyWatchSliceOk_relocate hpop_lit.2 (hb0.slices lit hlit)
  · obtain ⟨hs, hslice⟩ := hpop_oth l hl hle; rw [hs]
    exact binOnlyWatchSliceOk_relocate hslice (hb2.slices l hl)

public theorem level0WitnessInv_with_ar_watch {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} {dst : Nat}
    (hw : Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst)) vs)
    (hdst : dst ≤ h.arena_cap.toNat) (hdst_lt : dst < 2 ^ 64)
    (har : vs.arena.length = h.arena_cap.toNat) (har' : vs'.arena.length = h.arena_cap.toNat)
    (hpre : ∀ i < dst, vs'.arena[i]? = vs.arena[i]?)
    (hcv : h'.cur_vars = h.cur_vars) (hcl : h'.cur_level = h.cur_level)
    (hinc : h'.inconsistent = h.inconsistent) (hte : h'.trail_end = h.trail_end)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level)
    (hrs : vs'.reason = vs.reason) (htl : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos)
    (hbin : BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk) :
    Level0WitnessInv F0 F_cur (h'.set_arena_len (BitVec.ofNat 64 dst)) vs' := by
  have hdst_eq : (BitVec.ofNat 64 dst).toNat = dst := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdst_lt]
  have hs_eq : h.set_arena_len (BitVec.ofNat 64 dst) =
      { h with arena_len := BitVec.ofNat 64 dst } := by cases h; rfl
  have hs'_eq : h'.set_arena_len (BitVec.ofNat 64 dst) =
      { h' with arena_len := BitVec.ofNat 64 dst } := by cases h'; rfl
  rw [hs_eq] at hw; rw [hs'_eq]
  have ha0 : ArenaClausesInv F_cur h.cur_vars.toNat dst vs.arena := by
    have ha := hw.arena; dsimp only at ha; rwa [hdst_eq] at ha
  have ha1 : ArenaClausesInv F_cur h'.cur_vars.toNat dst vs'.arena := by
    rw [hcv]; exact arenaClausesInv_of_prefix_agree ha0 (by omega) (by omega) hpre
  have hrefs_srch : arenaClauseRefs vs'.arena dst = arenaClauseRefs vs.arena dst :=
    arenaClauseRefs_congr fun r hr => by
      have hwf := ha0.refs_wf r hr
      exact arenaNextOff_congr_block (hpre r (by omega)) (hpre (r + 2) (by omega))
        fun k _ hk2 => hpre k (Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1)
  exact
    { cur_level_zero := by dsimp only; rw [hcl]; exact hw.cur_level_zero
      ext_sound := by dsimp only; rw [hcv]; exact hw.ext_sound
      inconsistent_sound := fun hi => hw.inconsistent_sound (by dsimp only at hi ⊢; rwa [← hinc])
      arena := by dsimp only; rwa [hdst_eq]
      srch_ok := fun r hr hng => by
        dsimp only at hr; rw [hdst_eq, hrefs_srch] at hr
        have hwf := ha0.refs_wf r hr
        have hs0 := (by simpa only [hs_eq, hdst_eq] using hw.srch_ok :
          Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena dst) vs.arena) r hr
          (by simpa [hpre r (by omega)] using hng)
        simpa [hpre r (by omega), hpre (r + 1) (by omega), hpre (r + 2) (by omega)] using hs0
      watches := by dsimp only; exact binOnlyWatchesInv_to_mode hbin
      trail_lits_lt := fun i hi => by
        dsimp only at hi ⊢; rw [hte] at hi; rw [hcv, htl]; exact hw.trail_lits_lt i hi
      trail_vars_nodup := fun i j hi hj => by
        dsimp only at hi hj ⊢; rw [hte] at hi hj; rw [htl]; exact hw.trail_vars_nodup i j hi hj
      vals_domain := fun l hl => by
        dsimp only at hl ⊢; rw [hcv] at hl; rw [hva]; exact hw.vals_domain l hl
      vals_neg_iff := fun l hl => by
        dsimp only at hl ⊢; rw [hcv] at hl; rw [hva]; exact hw.vals_neg_iff l hl
      trail_vals_true := fun i hi => by
        dsimp only at hi ⊢; rw [hte] at hi; rw [hva, htl]; exact hw.trail_vals_true i hi
      vals_lvl_zero := fun l hl h1 => by
        dsimp only at hl ⊢; rw [hcv] at hl; rw [hva] at h1; rw [hlv]; exact hw.vals_lvl_zero l hl h1
      vals_level0_sound := fun l hl h1 => by
        dsimp only at hl ⊢; rw [hcv] at hl; rw [hva] at h1; exact hw.vals_level0_sound l hl h1
      trail_pos_inv := fun i hi => by
        dsimp only at hi ⊢; rw [hte] at hi; rw [htp, htl]; exact hw.trail_pos_inv i hi
      vals_level0_rsn_none := fun l hl h1 => by
        dsimp only at hl ⊢; rw [hcv] at hl; rw [hva] at h1; rw [hrs]
        exact hw.vals_level0_rsn_none l hl h1 }

/-! ## 3. Clause Entailment, `WatchSliceLtOk`, & `SweepClauseCoreInv` Transitions -/

public theorem sc_entails_of_filter {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {orig kept : List Nat} (horig : (cnfOfClauses F_cur).EntailsClause (cnfClause orig))
    (hdrop : ∀ l ∈ orig, l ∈ kept ∨
      (l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause kept) :=
  entails_of_mem_or_false horig fun l hl =>
    match hdrop l hl with
    | Or.inl hmem => Or.inl hmem
    | Or.inr ⟨hlt, hff⟩ => Or.inr (dense_vals_false_entails hw hlt hff)

public theorem sc_unsat_of_filter_nil {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {orig : List Nat} (horig : (cnfOfClauses F_cur).EntailsClause (cnfClause orig))
    (hdrop : ∀ l ∈ orig,
      l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8) :
    F0.Unsat :=
  hw.ext_sound.2 (unsat_of_entails_nil (sc_entails_of_filter hw horig fun l hl =>
    Or.inr (hdrop l hl)))

public theorem sc_unsat_of_unit_false {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs)
    {u : Nat} (hu : u < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [u]))
    (hff : vs.values[u]?.getD 0#8 = 0xFF#8) :
    F0.Unsat :=
  hw.ext_sound.2 (dense_unsat_of_lit_neg hent (dense_vals_false_entails hw hu hff))

public theorem sc_entails_swap2 {F : CNF Nat} {a b : Nat}
    (h : F.EntailsClause (cnfClause [a, b])) : F.EntailsClause (cnfClause [b, a]) := by
  rw [CNF.entails_clause_def] at h ⊢
  intro α hα
  have hs := (clauseEvalVal_iff α _).mpr (h α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at hs ⊢
  rw [Bool.or_comm]; exact hs

public theorem watchSliceLtOk_to_watch {keep : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty | bin a b c d e _ ih => exact .bin a b c d e ih
  | large a b c d _ f _ ih => exact .large a b c d f ih

public theorem watchSliceLtOk_relocate {keep : Nat} {F_cur : List (List Nat)}
    {cv al al' : Nat} {ar ar' wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hkeep : ∀ r ∈ arenaClauseRefs ar al, r < keep → r ∈ arenaClauseRefs ar' al')
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p rem) :
    WatchSliceLtOk keep F_cur cv al' ar' wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    exact .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
  | @large p rem w0 cref hp hp1 hf hlt8 hlt' href _ ih =>
    exact .large (by simpa using (hw 0 (by omega)).trans hp)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp1)
      hf hlt8 hlt' (hkeep _ href hlt')
      (ih (p' := p' + 2) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))

public theorem watchSliceLtOk_append_bin {keep : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 : BitVec 32}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : WatchSliceLtOk keep F_cur cv al ar wstk lit p rem) (hw0 : wstk'[p' + rem]? = some w0)
    (hf : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    WatchSliceLtOk keep F_cur cv al ar wstk' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty => exact .bin (by simpa using hw0) hf hne hlt hent .empty
  | @bin p rem w hp hf0 hn0 hl0 he0 _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf0 hn0 hl0 he0
      (ih (p' := p' + 1)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0))
  | @large p rem w cr hp hp1 hf0 hl8 hl_k href _ ih =>
    refine .large (by simpa using (hw 0 (by omega)).trans hp)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp1)
      hf0 hl8 hl_k href
      (ih (p' := p' + 2)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0))

public theorem sweep_watchSliceLtOk_push_bin {keep : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wvec wstk wvec' wstk' : List (BitVec 32)} {lit oth : BitVec 32} {ok : Bool}
    (hs : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk l (watchOff wvec l) (watchSize wvec l))
    (hlit_lt : lit.toNat < 2 * cv) (hoth_lt : oth.toNat < 2 * cv) (hcv_bd : 2 * cv ≤ 2 ^ 30)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, oth.toNat]))
    (hoth : ∀ l < 2 * cv, l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hok_t : ok = true →
      lit.toNat < 2 * cv ∧
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat + 1 ∧
      (∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? =
        some ((oth &&& 0x7FFFFFFF#32) ||| 0x80000000#32))
    (hok_f : ok = false → lit.toNat < 2 * cv →
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
      ∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) :
    ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk' l (watchOff wvec' l) (watchSize wvec' l) := by
  have hp := sc_bv32_bin_watch_props (l := oth) (by omega)
  intro l hl
  by_cases hle : l = lit.toNat
  · subst hle; cases ok with
    | false =>
      obtain ⟨hsz, hslice⟩ := hok_f rfl hlit_lt; rw [hsz]
      exact watchSliceLtOk_relocate (fun _ hr _ => hr) hslice (hs _ hlit_lt)
    | true =>
      obtain ⟨_, hsz, hpre, hw0⟩ := hok_t rfl; rw [hsz]
      exact watchSliceLtOk_append_bin hpre (hs _ hlit_lt) hw0 hp.1 hp.2.1
        (by rw [hp.2.2]; exact hoth_lt) (by rw [hp.2.2]; exact hent)
  · obtain ⟨hsz, hslice⟩ := hoth l hl hle; rw [hsz]
    exact watchSliceLtOk_relocate (fun _ hr _ => hr) hslice (hs l hl)

public theorem sweep_watchSliceLtOk_pop_bin {keep : Nat} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wvec0 wstk0 wvec2 wstk2 wvec3 wstk3 : List (BitVec 32)} {l0 : Nat}
    (hs0 : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk0 l (watchOff wvec0 l) (watchSize wvec0 l))
    (hs2 : ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk2 l (watchOff wvec2 l) (watchSize wvec2 l))
    (hl0 : l0 < 2 * cv)
    (hpop_lit : watchSize wvec3 l0 = watchSize wvec0 l0 ∧
      ∀ k < watchSize wvec0 l0, wstk3[watchOff wvec3 l0 + k]? = wstk0[watchOff wvec0 l0 + k]?)
    (hpop_oth : ∀ l < 2 * cv, l ≠ l0 →
      watchOff wvec3 l = watchOff wvec2 l ∧ watchSize wvec3 l = watchSize wvec2 l ∧
      ∀ k < watchSize wvec2 l, wstk3[watchOff wvec3 l + k]? = wstk2[watchOff wvec2 l + k]?) :
    ∀ l < 2 * cv,
      WatchSliceLtOk keep F_cur cv al ar wstk3 l (watchOff wvec3 l) (watchSize wvec3 l) := by
  intro l hl
  by_cases hle : l = l0
  · rw [hle, hpop_lit.1]
    exact watchSliceLtOk_relocate (fun _ hr _ => hr) hpop_lit.2 (hs0 l0 hl0)
  · obtain ⟨_, hs, hslice⟩ := hpop_oth l hl hle; rw [hs]
    exact watchSliceLtOk_relocate (fun _ hr _ => hr) hslice (hs2 l hl)

private theorem trail_vars_nodup_of_list {te : Nat} {trl : List (BitVec 32)}
    (hte : te ≤ trl.length) (hnd : ((trl.take te).map (fun l => l.toNat / 2)).Nodup) :
    ∀ i j, i < te → j < te →
      (trl[i]?.getD 0#32).toNat / 2 = (trl[j]?.getD 0#32).toNat / 2 → i = j := by
  intro i j hi hj hdv
  have hp := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hnd)
  have hlen : ((trl.take te).map (fun l => l.toNat / 2)).length = te := by simp [hte]
  have hget : ∀ k (hk : k < te), ((trl.take te).map (fun l => l.toNat / 2))[k]'(by omega) =
      (trl[k]?.getD 0#32).toNat / 2 := fun k hk => by
    simp only [List.getElem_map, List.getElem_take]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · rw [← hget i hi, ← hget j hj] at hdv; exact absurd hdv (hp i j (by omega) (by omega) hlt)
  · rfl
  · rw [← hget i hi, ← hget j hj] at hdv; exact absurd hdv.symm (hp j i (by omega) (by omega) hgt)

public theorem sweepClauseCoreInv_to_level0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {dst : Nat} {h : FullHdr} {vs : ArrVals}
    (hinv : SweepClauseCoreInv F0 F_cur dst h vs) (hcl0 : h.cur_level = 0#64)
    (hdm : h.dense_mode = 0#64) (hdst_lt : dst < 2 ^ 64)
    (hte_len : h.trail_end.toNat ≤ vs.trail.length) :
    Level0WitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst)) vs := by
  have hdst_eq : (BitVec.ofNat 64 dst).toNat = dst := Nat.mod_eq_of_lt hdst_lt
  have hlv0 : ∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 1#8 →
      (vs.level[l / 2]?.getD 0#32).toNat = 0 := fun l hl h1 => by
    have hle := hinv.trail_inv.vals_lvl_le l hl h1
    rw [hcl0] at hle; exact Nat.eq_zero_of_le_zero hle
  exact ⟨hcl0, hinv.ext_sound, hinv.inconsistent_sound,
    by change ArenaClausesInv _ _ (BitVec.ofNat 64 dst).toNat _; rw [hdst_eq]; exact hinv.arena,
    by
      change ModeWatchesInv _ _ (BitVec.ofNat 64 dst).toNat _ h.dense_mode _ _ _
      rw [hdst_eq, hdm]; simp only [ModeWatchesInv, ↓reduceIte]
      exact ⟨hinv.watch_layout, fun l hl => watchSliceLtOk_to_watch (hinv.watch_slices l hl)⟩,
    hinv.trail_inv.trail_lits_lt, trail_vars_nodup_of_list hte_len hinv.trail_inv.trail_vars_nodup,
    hinv.trail_inv.vals_domain, hinv.trail_inv.vals_neg_iff, hinv.trail_inv.trail_vals_true, hlv0,
    fun l hl h1 => hinv.vals_level0_sound l hl h1 (hlv0 l hl h1), hinv.trail_inv.trail_pos_inv,
    fun l hl h1 => hinv.vals_level0_rsn_none l hl h1 (hlv0 l hl h1),
    by
      change Arena.arenaLargeSrchOk (arenaClauseRefs _ (BitVec.ofNat 64 dst).toNat) _
      rw [hdst_eq]; exact hinv.srch_ok⟩

public theorem sweepClauseCoreInv_assignLvl0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {dst : Nat} {h : FullHdr} {vs : ArrVals}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h collectSweepClauseArrs vs)
    (hinv : SweepClauseCoreInv F0 F_cur dst h vs) (hcl0 : h.cur_level = 0#64)
    (hdm : h.dense_mode = 0#64) (hdst : dst ≤ h.arena_cap.toNat) (hdst_lt : dst < 2 ^ 64)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    {fl' qp' qn' hp' ps' : List (BitVec 32)} {ph' : List (BitVec 8)}
    (hfl : fl'.length = h.max_vars.toNat) (hqp : qp'.length = h.max_vars.toNat)
    (hqn : qn'.length = h.max_vars.toNat) (hhp : hp'.length = h.max_vars.toNat)
    (hps : ps'.length = h.max_vars.toNat) (hph : ph'.length = h.max_vars.toNat)
    (unass' qsi' qss' qf' ql' hl' : BitVec 64) :
    let v := lit.toNat / 2
    let h' := assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl'
    let vs' := (((((((((((vs.set .values ((vs.values.set lit.toNat 1#8).set
      (lit.toNat ^^^ 1) 0xFF#8)).set .phases ph').set .flags fl').set
      .level (vs.level.set v 0#32)).set .reason (vs.reason.set v 0xFFFFFFFF#32)).set
      .trail (vs.trail.set h.trail_end.toNat lit)).set
      .trail_pos (vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat))).set
      .q_prev qp').set .q_next qn').set .heap hp').set .pos ps')
    DenseHdrBounds h' ∧ ArrLensOk h' collectSweepClauseArrs vs' ∧
    SweepClauseCoreInv F0 F_cur dst h' vs' := by
  intro v h' vs'
  have hdst_eq : (BitVec.ofNat 64 dst).toNat = dst := Nat.mod_eq_of_lt hdst_lt
  have htl_l : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
  have hw0 := sweepClauseCoreInv_to_level0 hinv hcl0 hdm hdst_lt
    (by have := hb.trail_end_le; have := hb.cur_vars_le; omega)
  have hb_dst : DenseHdrBounds (h.set_arena_len (BitVec.ofNat 64 dst)) :=
    { hb with arena_len_le := by change (BitVec.ofNat 64 dst).toNat ≤ _; rw [hdst_eq]; exact hdst }
  have hass := level0WitnessInv_assignLvl0 hb_dst
    (arrLensOk_subset_congr_hdr (by cases h; rfl) (by decide) hlen)
    hw0 hlit hun hent hfl hph unass' (h.unflushed + 1#64)
  have hb' : DenseHdrBounds h' :=
    { hb with
      trail_end_le := hass.1.trail_end_le
      propagated_le := by
        change h.propagated.toNat ≤ (h.trail_end + 1#64).toNat; exact hass.1.propagated_le }
  have hlen' : ArrLensOk h' collectSweepClauseArrs vs' :=
    arrLensOk_sweep_of_assignLvl0 hlen hfl hqp hqn hhp hps hph (by cases h; rfl)
  have hw_ass := hass.2.2
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    level0WitnessInv_trail_end_lt_of_unassigned (h := h.set_arena_len (BitVec.ofNat 64 dst))
      hw0 (by cases h; exact hlit) hun
  have hte_add : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := by
    have := hb.max_vars_lt; have := hb.cur_vars_le; unfold dimacsBound at *; bv_omega
  have hte_lt_trl : h.trail_end.toNat < vs.trail.length := by have := hb.cur_vars_le; omega
  have hnot_var := level0WitnessInv_vals_zero_not_trail
    (h := h.set_arena_len (BitVec.ofNat 64 dst)) hw0 (by cases h; exact hlit) hun
  have hcl' : h'.cur_level = 0#64 := by cases h; exact hcl0
  have hcv' : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hinc' : h'.inconsistent = h.inconsistent := by cases h; rfl
  have hwl' : h'.wlen = h.wlen := by cases h; rfl
  have hte' : h'.trail_end = h.trail_end + 1#64 := by cases h; rfl
  have hnd' : ((vs'.trail.take h'.trail_end.toNat).map (fun l => l.toNat / 2)).Nodup := by
    have hfull_take : (vs.trail.set h.trail_end.toNat lit).take (h.trail_end.toNat + 1) =
        vs.trail.take h.trail_end.toNat ++ [lit] := by
      refine List.ext_getElem (by simp; omega) fun j hj1 _ => ?_
      have hj : j < h.trail_end.toNat + 1 := by
        simp only [List.length_take, List.length_set] at hj1; omega
      rw [List.getElem_take]
      by_cases hj_eq : j = h.trail_end.toNat
      · subst hj_eq
        rw [List.getElem_set_self (by simp; exact hte_lt_trl),
          List.getElem_append_right (by simp; omega)]
        simp [show (vs.trail.take h.trail_end.toNat).length = h.trail_end.toNat by simp; omega]
      · rw [List.getElem_set_ne (Ne.symm hj_eq), List.getElem_append_left (by simp; omega),
          List.getElem_take]
    rw [hte', hte_add, show vs'.trail = vs.trail.set h.trail_end.toNat lit from rfl,
      hfull_take, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hinv.trail_inv.trail_vars_nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
      fun x hx y hy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    rw [List.mem_map] at hx; rcases hx with ⟨l0, hl0, hxeq⟩
    rw [List.mem_take_iff_getElem] at hl0; rcases hl0 with ⟨i, hi1, rfl⟩
    have hi_te : i < h.trail_end.toNat := Nat.lt_of_lt_of_le hi1 (Nat.min_le_left _ _)
    intro hveq; apply hnot_var i hi_te
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hxeq, hveq]
  have hz0 : (0#64 : BitVec 64).toNat = 0 := rfl
  have hinc_dp : (((((h.set_arena_len (BitVec.ofNat 64 dst)).set_trail_end
      ((h.set_arena_len (BitVec.ofNat 64 dst)).trail_end + 1#64)).set_unassigned
      unass').set_unflushed (h.unflushed + 1#64)).inconsistent = h.inconsistent) := by
    cases h; rfl
  refine ⟨hb', hlen',
    { ext_sound := by rw [hcv']; exact hw_ass.ext_sound
      inconsistent_sound := fun hi => hw_ass.inconsistent_sound (by
        change _ ≠ 0#64; rwa [hinc_dp, ← hinc'])
      trail_inv :=
        { trail_lits_lt := fun i hi => by
            rw [hte'] at hi; rw [hcv']; exact hw_ass.trail_lits_lt i hi
          trail_vars_nodup := hnd'
          vals_domain := fun l hl => by rw [hcv'] at hl; exact hw_ass.vals_domain l hl
          vals_neg_iff := fun l hl => by rw [hcv'] at hl; exact hw_ass.vals_neg_iff l hl
          trail_vals_true := fun i hi => by rw [hte'] at hi; exact hw_ass.trail_vals_true i hi
          vals_pos_on_trail := fun l hl h1 hp => by
            rw [hcv'] at hl; have h0 := hw_ass.vals_lvl_zero l hl h1
            change (vs'.level[l / 2]?.getD 0#32).toNat = 0 at h0; omega
          vals_lvl_le := fun l hl h1 => by
            rw [hcv'] at hl; rw [hcl']; have h0 := hw_ass.vals_lvl_zero l hl h1
            change (vs'.level[l / 2]?.getD 0#32).toNat = 0 at h0; rw [h0]; exact Nat.zero_le _
          trail_pos_inv := fun i hi => by rw [hte'] at hi; exact hw_ass.trail_pos_inv i hi
          frame_trail_lt := fun k hk => by
            rw [hcl', hz0] at hk; have hkz : k = 0 := by omega
            subst hkz; rw [hte', hte_add]
            have h0 := hinv.trail_inv.frame_trail_lt 0 (by rw [hcl0]; exact Nat.le_refl _)
            exact Nat.le_succ_of_le h0
          frame_trail_mono := fun k1 k2 _ h2 => by
            rw [hcl', hz0] at h2; rw [show k1 = 0 by omega, show k2 = 0 by omega]
            exact Nat.le_refl _
          frame_trail_before_lt := fun _ _ hk => by rw [hcl', hz0] at hk; omega }
      cur_level_le := by rw [hcl']; exact Nat.zero_le _
      dec_earliest := fun _ j _ hj _ hdec => by
        rw [hte'] at hj; have h0 := hw_ass.lvl_zero j hj
        have hte_dp : (h.set_arena_len (BitVec.ofNat 64 dst)).trail_end = h.trail_end := by
          cases h; rfl
        have h0' : ((vs.level.set v 0#32)[((vs.trail.set h.trail_end.toNat lit)[j]?.getD
            0#32).toNat / 2]?.getD 0#32).toNat = 0 := by simpa [hte_dp] using h0
        have hpos : 0 < ((vs.level.set v 0#32)[((vs.trail.set h.trail_end.toNat lit)[j]?.getD
            0#32).toNat / 2]?.getD 0#32).toNat := hdec.1
        omega
      levels_inhabited := fun _ _ hL => by rw [hcl', hz0] at hL; omega
      vals_level0_sound := fun l hl h1 _ => by
        rw [hcv'] at hl; exact hw_ass.vals_level0_sound l hl h1
      vals_level0_rsn_none := fun l hl h1 _ => by
        rw [hcv'] at hl; exact hw_ass.vals_level0_rsn_none l hl h1
      arena := by rw [hcv']; exact hinv.arena
      srch_ok := hinv.srch_ok
      watch_layout := by rw [hcv', hwl']; exact hinv.watch_layout
      watch_slices := fun l hl => by rw [hcv'] at hl ⊢; exact hinv.watch_slices l hl }⟩

public theorem sweepClauseCoreInv_with_ar_watch {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} {dst : Nat}
    (hinv : SweepClauseCoreInv F0 F_cur dst h vs)
    (hdst : dst ≤ h.arena_cap.toNat) (har : vs.arena.length = h.arena_cap.toNat)
    (har' : vs'.arena.length = h.arena_cap.toNat) (hpre : ∀ i < dst, vs'.arena[i]? = vs.arena[i]?)
    (hcv : h'.cur_vars = h.cur_vars) (hcl : h'.cur_level = h.cur_level)
    (hinc : h'.inconsistent = h.inconsistent) (hte : h'.trail_end = h.trail_end)
    (hva : vs'.values = vs.values) (hlvl_eq : vs'.level = vs.level)
    (hrs : vs'.reason = vs.reason) (htl : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail)
    (hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk)
    (hsl' : ∀ l < 2 * h'.cur_vars.toNat,
      WatchSliceLtOk dst F_cur h'.cur_vars.toNat dst vs'.arena vs'.watch_stk l
        (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l)) :
    SweepClauseCoreInv F0 F_cur dst h' vs' := by
  have ha1 : ArenaClausesInv F_cur h'.cur_vars.toNat dst vs'.arena := by
    rw [hcv]; exact arenaClausesInv_of_prefix_agree hinv.arena (by omega) (by omega) hpre
  have hrefs : arenaClauseRefs vs'.arena dst = arenaClauseRefs vs.arena dst :=
    arenaClauseRefs_congr fun r hr => by
      have hwf := hinv.arena.refs_wf r hr
      exact arenaNextOff_congr_block (hpre r (by omega)) (hpre (r + 2) (by omega))
        fun k _ hk2 => hpre k (Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1)
  exact
    { ext_sound := by rw [hcv]; exact hinv.ext_sound
      inconsistent_sound := fun hi => hinv.inconsistent_sound (by rwa [← hinc])
      trail_inv :=
        { trail_lits_lt := fun i hi => by
            rw [hte] at hi; rw [hcv, htl]; exact hinv.trail_inv.trail_lits_lt i hi
          trail_vars_nodup := by rw [hte, htl]; exact hinv.trail_inv.trail_vars_nodup
          vals_domain := fun l hl => by
            rw [hcv] at hl; rw [hva]; exact hinv.trail_inv.vals_domain l hl
          vals_neg_iff := fun l hl => by
            rw [hcv] at hl; rw [hva]; exact hinv.trail_inv.vals_neg_iff l hl
          trail_vals_true := fun i hi => by
            rw [hte] at hi; rw [hva, htl]; exact hinv.trail_inv.trail_vals_true i hi
          vals_pos_on_trail := fun l hl h1 hp => by
            rw [hcv] at hl; rw [hva] at h1; rw [hlvl_eq] at hp
            rw [hte, htl]; exact hinv.trail_inv.vals_pos_on_trail l hl h1 hp
          vals_lvl_le := fun l hl h1 => by
            rw [hcv] at hl; rw [hva] at h1; rw [hlvl_eq, hcl]
            exact hinv.trail_inv.vals_lvl_le l hl h1
          trail_pos_inv := fun i hi => by
            rw [hte] at hi; rw [htp, htl]; exact hinv.trail_inv.trail_pos_inv i hi
          frame_trail_lt := fun k hk => by
            rw [hcl] at hk; rw [hft, hte]; exact hinv.trail_inv.frame_trail_lt k hk
          frame_trail_mono := fun k1 k2 h12 h2 => by
            rw [hcl] at h2; rw [hft]; exact hinv.trail_inv.frame_trail_mono k1 k2 h12 h2
          frame_trail_before_lt := fun k h1 hk i hi => by
            rw [hcl] at hk; rw [hft] at hi; rw [hlvl_eq, htl]
            exact hinv.trail_inv.frame_trail_before_lt k h1 hk i hi }
      cur_level_le := by rw [hcl, hte]; exact hinv.cur_level_le
      dec_earliest := fun i j hi hj hlv hdec => by
        rw [hte] at hi hj; rw [hlvl_eq, htl] at hlv; rw [hlvl_eq, htl, hrs] at hdec
        exact hinv.dec_earliest i j hi hj hlv hdec
      levels_inhabited := fun L h1 hL => by
        rw [hcl] at hL; rw [hte, hlvl_eq, htl]; exact hinv.levels_inhabited L h1 hL
      vals_level0_sound := fun l hl h1 h0 => by
        rw [hcv] at hl; rw [hva] at h1; rw [hlvl_eq] at h0; exact hinv.vals_level0_sound l hl h1 h0
      vals_level0_rsn_none := fun l hl h1 h0 => by
        rw [hcv] at hl; rw [hva] at h1; rw [hlvl_eq] at h0; rw [hrs]
        exact hinv.vals_level0_rsn_none l hl h1 h0
      arena := ha1, watch_layout := hlay', watch_slices := hsl'
      srch_ok := fun r hr hng => by
        rw [hrefs] at hr; have hwf := hinv.arena.refs_wf r hr
        have hs0 := hinv.srch_ok r hr (by simpa [hpre r (by omega)] using hng)
        simpa [hpre r (by omega), hpre (r + 1) (by omega), hpre (r + 2) (by omega)] using hs0 }

public theorem sweepClauseCoreInv_fold_bin_rsn {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {dst v : Nat} {newRsn : BitVec 32}
    (hinv : SweepClauseCoreInv F0 F_cur dst h vs) (hv_lt : v < vs.reason.length)
    (hne_ff : newRsn ≠ 0xFFFFFFFF#32)
    (hlvl_nz : ¬ (0 = (vs.level[v]?.getD 0#32).toNat ∧
      (vs.values[2 * v]?.getD 0#8 = 1#8 ∨ vs.values[2 * v + 1]?.getD 0#8 = 1#8))) :
    SweepClauseCoreInv F0 F_cur dst h (vs.set .reason (vs.reason.set v newRsn)) :=
  have hrsn_eq : (vs.set .reason (vs.reason.set v newRsn)).reason = vs.reason.set v newRsn := rfl
  have htrl_eq : (vs.set .reason (vs.reason.set v newRsn)).trail = vs.trail := rfl
  { hinv with
    dec_earliest := fun i j hi hj hlv ⟨_, hr_ff⟩ => by
      have hr_ff' : (vs.reason.set v newRsn)[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by simpa [hrsn_eq, htrl_eq] using hr_ff
      have hrs0 : vs.reason[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32 := by
        by_cases hve : (vs.trail[j]?.getD 0#32).toNat / 2 = v
        · rw [hve, List.getElem?_set_self hv_lt, Option.getD_some] at hr_ff'
          exact absurd hr_ff' hne_ff
        · rwa [List.getElem?_set_ne (Ne.symm hve)] at hr_ff'
      exact hinv.dec_earliest i j hi hj hlv ⟨‹_›, hrs0⟩
    vals_level0_rsn_none := fun l hl h1 h0 => by
      change (vs.set .reason (vs.reason.set v newRsn)).reason[l / 2]?.getD 0xFFFFFFFF#32 =
        0xFFFFFFFF#32
      rw [hrsn_eq]
      by_cases hve : l / 2 = v
      · exfalso; apply hlvl_nz
        have h0' : (vs.level[l / 2]?.getD 0#32).toNat = 0 := h0
        refine ⟨by rw [← hve, h0'], ?_⟩
        rcases Nat.mod_two_eq_zero_or_one l with hm | hm
        · left; rwa [show 2 * v = l by omega]
        · right; rwa [show 2 * v + 1 = l by omega]
      · rw [List.getElem?_set_ne (Ne.symm hve)]
        exact hinv.vals_level0_rsn_none l hl h1 h0 }

public theorem sc_assign0_vals_mono {h hBt : FullHdr} {vs vsBt : ArrVals} {ulit : BitVec 32}
    (htinv : BacktrackTrailInv hBt vsBt.values vsBt.level vsBt.trail
      vsBt.trail_pos vsBt.frame_trail)
    (hval_len : ulit.toNat < vsBt.values.length) (hulit_lt : ulit.toNat < 2 * hBt.cur_vars.toNat)
    (hval0 : vsBt.values[ulit.toNat]?.getD 0#8 = 0#8)
    (hval_eq0 : h.cur_level = 0#64 → vsBt.values = vs.values) :
    let vals' := (vsBt.values.set ulit.toNat 1#8).set (ulit.toNat ^^^ 1) 0xFF#8
    (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 ≠ 0#8 → vals'[l]? = vs.values[l]?) ∧
    (∃ l < 2 * hBt.cur_vars.toNat, vals'[l]?.getD 0#8 = 1#8 ∧
      (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) := by
  intro vals'
  have hval_neg0 : vsBt.values[ulit.toNat ^^^ 1]?.getD 0#8 = 0#8 := by
    have hneg_lt : ulit.toNat ^^^ 1 < 2 * hBt.cur_vars.toNat := by
      change litNeg ulit.toNat < 2 * hBt.cur_vars.toNat; rw [litNeg_eq]; split <;> omega
    rcases htinv.vals_domain (ulit.toNat ^^^ 1) hneg_lt with h0d | h1d | hffd
    · exact h0d
    · have hff0 := (htinv.vals_neg_iff ulit.toNat hulit_lt).mpr h1d
      rw [hval0] at hff0; exact absurd hff0 (by decide)
    · have h10 := (htinv.vals_neg_iff (ulit.toNat ^^^ 1) hneg_lt).mp hffd
      have hinv : (ulit.toNat ^^^ 1) ^^^ 1 = ulit.toNat := by
        change litNeg (litNeg ulit.toNat) = ulit.toNat
        simp only [litNeg_eq]; split <;> split <;> omega
      rw [hinv, hval0] at h10; exact absurd h10 (by decide)
  refine ⟨fun h0 l _ hne => ?_, ulit.toNat, hulit_lt, ?_, fun h0 => by
      rw [← hval_eq0 h0]; exact hval0⟩
  · have hveq : vsBt.values = vs.values := hval_eq0 h0
    have hne_bt : vsBt.values[l]?.getD 0#8 ≠ 0#8 := by rwa [hveq]
    have hl1 : l ≠ ulit.toNat := fun he => hne_bt (he ▸ hval0)
    have hl2 : l ≠ ulit.toNat ^^^ 1 := fun he => hne_bt (he ▸ hval_neg0)
    dsimp only [vals']; rw [List.getElem?_set_ne hl2.symm, List.getElem?_set_ne hl1.symm, hveq]
  · have hne_neg : ulit.toNat ≠ ulit.toNat ^^^ 1 := by
      change ulit.toNat ≠ litNeg ulit.toNat; rw [litNeg_eq]; split <;> omega
    dsimp only [vals']
    rw [List.getElem?_set_ne hne_neg.symm, List.getElem?_set_self hval_len, Option.getD_some]

public theorem sweepClauseCoreInv_of_backtrack0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {dst : Nat}
    (hinv : SweepClauseCoreInv F0 F_cur dst h vs)
    {ta' ba' hl' unass' qsi' qss' te' prop' : BitVec 64}
    {vals' ptgt' pbst' : List (BitVec 8)} {lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)}
    (hbt : BacktrackPost h vs.values vs.phases_target vs.phases_best
      vs.level vs.reason vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos 0#64
      hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps') :
    let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' 0#64
    let vs' := ((((((((vs.set .values vals').set .phases_target ptgt').set .phases_best
      pbst').set .level lvl').set .reason rsns').set .trail trl').set .trail_pos tpos').set
      .heap hp').set .pos ps'
    SweepClauseCoreInv F0 F_cur dst h' vs' := by
  intro h' vs'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbt_tr, hbt_all⟩ := hbt
  rcases hbt_all hinv.trail_inv with ⟨hti', _, _, hvals_fn, _, _⟩
  have hcl' : h'.cur_level = 0#64 := by cases h; rfl
  have hcv' : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hinc' : h'.inconsistent = h.inconsistent := by cases h; rfl
  have hwl' : h'.wlen = h.wlen := by cases h; rfl
  have hte_eq : h'.trail_end = te' := by cases h; rfl
  have hti_vs' : BacktrackTrailInv h' vs'.values vs'.level vs'.trail
      vs'.trail_pos vs'.frame_trail :=
    ⟨by rw [hcv', hte_eq]; exact hti'.1, by rw [hte_eq]; exact hti'.2,
     by rw [hcv']; exact hti'.3, by rw [hcv']; exact hti'.4,
     by rw [hte_eq]; exact hti'.5, by rw [hcv', hte_eq]; exact hti'.6,
     by rw [hcv', hcl']; exact hti'.7, by rw [hte_eq]; exact hti'.8,
     by rw [hcl', hte_eq]; exact hti'.9, by rw [hcl']; exact hti'.10,
     by rw [hcl']; exact hti'.11⟩
  have hvals0 : ∀ l < 2 * h'.cur_vars.toNat, vs'.values[l]?.getD 0#8 = 1#8 →
      (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧ vs.values[l]?.getD 0#8 = 1#8 := fun l hl h1 => by
    rw [hcv'] at hl; rw [show vs'.values = vals' from rfl, hvals_fn l hl] at h1
    by_cases hle0 : (vs.level[l / 2]?.getD 0#32).toNat ≤ (0#64 : BitVec 64).toNat
    · rw [ite_eq_left hle0] at h1; exact ⟨by simp at hle0; exact hle0, h1⟩
    · rw [ite_eq_right hle0] at h1; cases h1
  exact
    { ext_sound := by rw [hcv']; exact hinv.ext_sound
      inconsistent_sound := fun hi => hinv.inconsistent_sound (by rwa [← hinc'])
      trail_inv := hti_vs', cur_level_le := by rw [hcl']; exact Nat.zero_le _
      dec_earliest := fun _ j _ hj _ hdec => by
        have hle := hti_vs'.lvl_le j hj; rw [hcl'] at hle
        have hpos := hdec.1; change _ ≤ 0 at hle; omega
      levels_inhabited := fun _ _ hL => by rw [hcl'] at hL; simp at hL; omega
      vals_level0_sound := fun l hl h1 _ =>
        let ⟨hz, hv1⟩ := hvals0 l hl h1; hinv.vals_level0_sound l (hcv' ▸ hl) hv1 hz
      vals_level0_rsn_none := fun l hl h1 _ => by
        have ⟨hz, hv1⟩ := hvals0 l hl h1
        rw [show vs'.reason = rsns' from rfl,
          hbt_tr (l / 2) (by rw [hcv'] at hl; omega) (by simpa using hz)]
        exact hinv.vals_level0_rsn_none l (hcv' ▸ hl) hv1 hz
      arena := by rw [hcv']; exact hinv.arena, srch_ok := hinv.srch_ok
      watch_layout := by rw [hcv', hwl']; exact hinv.watch_layout
      watch_slices := by rw [hcv']; exact hinv.watch_slices }

public theorem sc_step_drop {h : FullHdr} {vs : ArrVals} {src dst old_sz new_sz i : Nat}
    {arL : List (BitVec 32)}
    (hsro : src + 3 + old_sz ≤ h.arena_len.toNat) (har_len : vs.arena.length = h.arena_cap.toNat)
    (har_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hi_lt : i < old_sz)
    (hsub : List.Sublist (((arL.drop (dst + 3)).take new_sz).map BitVec.toNat)
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat))
    (hdrop : ∀ l ∈ ((vs.arena.drop (src + 3)).take i).map BitVec.toNat,
      l ∈ ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8))
    (hlit_lt : (vs.arena[src + 3 + i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hff : vs.values[(vs.arena[src + 3 + i]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    List.Sublist (((arL.drop (dst + 3)).take new_sz).map BitVec.toNat)
      (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) ∧
    (∀ l ∈ ((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat,
      l ∈ ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8)) := by
  have hs_lt : src + 3 + i < vs.arena.length := by omega
  have htake : (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) =
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat) ++
        [(vs.arena[src + 3 + i]'hs_lt).toNat] := by
    rw [sc_drop_take_add_one _ hs_lt, List.map_append, List.map_singleton]
  refine ⟨by rw [htake]; simpa using hsub.append (List.nil_sublist _), fun l hl => ?_⟩
  rw [htake, List.mem_append, List.mem_singleton] at hl
  exact hl.elim (hdrop l) fun he => Or.inr (by
    subst he; rw [List.getElem?_eq_getElem hs_lt, Option.getD_some] at hlit_lt hff
    exact ⟨hlit_lt, hff⟩)

public theorem sc_step_keep {h : FullHdr} {vs : ArrVals} {src dst old_sz new_sz i : Nat}
    {arL : List (BitVec 32)} {lit : BitVec 32}
    (hsro : src + 3 + old_sz ≤ h.arena_len.toNat) (har_len : vs.arena.length = h.arena_cap.toNat)
    (har_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hds : dst ≤ src) (hi_lt : i < old_sz)
    (hnz_i : new_sz ≤ i) (harL : arL.length = h.arena_cap.toNat)
    (hout : ∀ k, k < dst + 3 ∨ dst + 3 + new_sz ≤ k → arL[k]? = vs.arena[k]?)
    (hlits : ∀ j < new_sz, (arL[dst + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hsub : List.Sublist (((arL.drop (dst + 3)).take new_sz).map BitVec.toNat)
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat))
    (hdrop : ∀ l ∈ ((vs.arena.drop (src + 3)).take i).map BitVec.toNat,
      l ∈ ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8))
    (hlit_eq : vs.arena[src + 3 + i]? = some lit) (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat) :
    let ar' := arL.set (dst + 3 + new_sz) lit
    ar'.length = h.arena_cap.toNat ∧
    (∀ k, k < dst + 3 ∨ dst + 3 + (new_sz + 1) ≤ k → ar'[k]? = vs.arena[k]?) ∧
    (∀ j < new_sz + 1, (ar'[dst + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
    List.Sublist (((ar'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat)
      (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) ∧
    (∀ l ∈ ((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat,
      l ∈ ((ar'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat ∨
        (l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8)) := by
  intro ar'; let pos := dst + 3 + new_sz
  have hpos_lt : pos < arL.length := by omega
  have hs_lt : src + 3 + i < vs.arena.length := by omega
  have hlit_get : vs.arena[src + 3 + i]'hs_lt = lit := by
    rw [List.getElem?_eq_getElem hs_lt] at hlit_eq; exact Option.some.inj hlit_eq
  have hdrop_pre : (ar'.drop (dst + 3)).take new_sz = (arL.drop (dst + 3)).take new_sz :=
    List.ext_getElem (by simp [ar']) fun j hj1 _ => by
      simp only [List.getElem_take, List.getElem_drop, ar']
      have : j < new_sz := by simp [ar'] at hj1; omega
      rw [List.getElem_set_ne (by omega)]
  have hbd : pos < ar'.length := by simp [ar', pos]; omega
  have htake_ar' : ((ar'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat =
      ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ++ [lit.toNat] := by
    rw [sc_drop_take_add_one _ hbd, hdrop_pre, List.map_append, List.map_singleton]
    have hel : ar'[pos]'hbd = lit := List.getElem_set_self hbd; simp only [pos] at hel; rw [hel]
  have htake_src : (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) =
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat) ++ [lit.toNat] := by
    rw [sc_drop_take_add_one _ hs_lt, hlit_get, List.map_append, List.map_singleton]
  refine ⟨by simp [ar', harL], fun k hk => ?_, fun j hj => ?_,
    by rw [htake_ar', htake_src]; exact hsub.append (List.Sublist.refl _), fun l hl => ?_⟩
  · by_cases hke : k = pos
    · rw [hke] at hk; dsimp [pos] at hk; omega
    · dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm hke)]
      exact hout k (by dsimp [pos] at hke; omega)
  · by_cases hjn : j = new_sz
    · subst hjn; simpa [ar', pos, List.getElem?_set_self hpos_lt] using hlit_lt
    · simpa [ar', List.getElem?_set_ne (by omega : dst + 3 + new_sz ≠ dst + 3 + j)] using
        hlits j (by omega)
  · rw [htake_src, List.mem_append, List.mem_singleton] at hl
    rw [htake_ar', List.mem_append, List.mem_singleton]
    exact hl.elim (fun hp => (hdrop l hp).elim (Or.inl ∘ Or.inl) Or.inr) (Or.inl ∘ Or.inr)

/-! ## 5. Bitmask & `CoreWitnessInv` Helpers -/

public theorem bv32_bit21_clear_pres (w : BitVec 32) :
    ((w &&& ~~~0x00200000#32) &&& 0x00080000#32) = (w &&& 0x00080000#32) ∧
    ((w &&& ~~~0x00200000#32) &&& 0x00800000#32) = (w &&& 0x00800000#32) ∧
    ((w &&& ~~~0x00200000#32) &&& 0x00C80000#32) = (w &&& 0x00C80000#32) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [BitVec.and_assoc] <;> rfl

public theorem bv32_lt_highbit_iff (x : BitVec 32) :
    x.toNat < 0x80000000 ↔ (x &&& 0x80000000#32) = 0#32 := by
  refine ⟨fun hx => ?_, fun hand => ?_⟩
  · have hx_eq : x = x &&& 0x7FFFFFFF#32 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx])
    have h1 := (bv32_mask_7fffffff_basic x).1; rwa [← hx_eq] at h1
  · have h31 : x[31] = false := by
      simpa [show (0x80000000#32)[31] = true from rfl] using congrArg (·[31]) hand
    have htb := BitVec.getElem_eq_testBit_toNat (x := x) (i := 31) (by decide)
    rw [h31] at htb
    have hmod : (x.toNat / 2 ^ 31) % 2 = 0 := by
      simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using htb.symm
    have := x.isLt; omega

public theorem arenaClausesInv_zero {F_cur : List (List Nat)} {cv : Nat} {ar : List (BitVec 32)} :
    ArenaClausesInv F_cur cv 0 ar :=
  ⟨Or.inl rfl, fun _ hr => (by cases hr), fun _ hr => (by cases hr),
    fun _ hr => (by cases hr), fun _ hr => (by cases hr)⟩

public theorem arenaVarsNodup_of_perm_hdr {alen : Nat} {ar ar' : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hnd : ArenaVarsNodup alen ar) :
    ArenaVarsNodup alen ar' := by
  intro r hr hng
  rw [hperm.1] at hr
  obtain ⟨_, hgb, hp⟩ := hperm.2 r hr
  have hgb0 : arenaClauseGarb ar r = false := by rw [← hgb]; exact hng
  exact (hp.symm.map (· / 2)).nodup (hnd r hr hgb0)

public theorem lastLearnedWf_of_all_sentinel {alen : Nat} {ar ll : List (BitVec 32)}
    (h : ∀ j < 16, ll[j]? = some 0xFFFFFFFF#32) : LastLearnedWf alen ar ll :=
  fun i hi => Or.inl (by rw [h i (by omega), Option.getD_some])

public theorem coreWitnessInv_to_level0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hcl0 : h.cur_level = 0#64)
    (hw : CoreWitnessInv F0 F_cur h vs) : Level0WitnessInv F0 F_cur h vs :=
  have hz : ∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 1#8 →
      (vs.level[l / 2]?.getD 0#32).toNat = 0 := fun l hl h1 => by
    have hle := hw.vals_lvl_le l hl h1; rw [hcl0] at hle; exact Nat.eq_zero_of_le_zero hle
  ⟨hcl0, hw.ext_sound, hw.inconsistent_sound, hw.arena, hw.watches, hw.trail_lits_lt,
    hw.trail_vars_nodup, hw.vals_domain, hw.vals_neg_iff, hw.trail_vals_true, hz,
    fun l hl h1 => hw.vals_level0_sound l hl h1 (hz l hl h1), hw.trail_pos_inv,
    fun l hl h1 => hw.vals_level0_rsn_none l hl h1 (hz l hl h1), hw.srch_ok⟩

public theorem coreWitnessInv_arena_zero {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hcl0 : h.cur_level = 0#64)
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hbin : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk) :
    CoreWitnessInv F0 F_cur (h.set_arena_len 0#64) vs := by
  have _ : (h.set_arena_len 0#64).cur_level = 0#64 := by simp [FullHdr.set_arena_len, hcl0]
  have _ : arenaHdr vs.arena 0 = vs.arena[0]?.getD 0#32 := by simp [arenaHdr]
  have h0_i : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have := hw.lvl_le i hi; rw [hcl0] at this; exact Nat.eq_zero_of_le_zero this
  cases h
  exact
    { hw with
      arena := arenaClausesInv_zero
      srch_ok := fun _ hr => by cases hr
      watches := binOnlyWatchesInv_to_mode hbin
      cur_level_le := by dsimp only at hcl0 ⊢; rw [hcl0]; exact Nat.zero_le _
      reason_inv := fun i hi hne => absurd (hw.level0_rsn_none i hi (h0_i i hi)) hne
      reason_lit_mem := fun i hi hne => absurd (hw.level0_rsn_none i hi (h0_i i hi)) hne }

public theorem coreWitnessInv_append_root {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {ar' : List (BitVec 32)} {dst new_sz : Nat}
    (hw : CoreWitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 dst)) vs)
    (hbin : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hcl0 : h.cur_level = 0#64)
    (ha' : ArenaClausesInv F_cur h.cur_vars.toNat (dst + 3 + new_sz) ar')
    (hal_lt : dst + 3 + new_sz < 2 ^ 64)
    (hsrch' : Arena.arenaLargeSrchOk (arenaClauseRefs ar' (dst + 3 + new_sz)) ar') :
    CoreWitnessInv F0 F_cur (h.set_arena_len (BitVec.ofNat 64 (dst + 3 + new_sz)))
      (vs.set .arena ar') :=
  have h0_i : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have := hw.lvl_le i hi
    change _ ≤ h.cur_level.toNat at this; rw [hcl0] at this; exact Nat.eq_zero_of_le_zero this
  { hw with
    arena := by
      change ArenaClausesInv F_cur h.cur_vars.toNat (BitVec.ofNat 64 (dst + 3 + new_sz)).toNat ar'
      simpa [Nat.mod_eq_of_lt hal_lt] using ha'
    srch_ok := by
      change Arena.arenaLargeSrchOk
        (arenaClauseRefs ar' (BitVec.ofNat 64 (dst + 3 + new_sz)).toNat) ar'
      simpa [Nat.mod_eq_of_lt hal_lt] using hsrch'
    watches := by
      change ModeWatchesInv F_cur h.cur_vars.toNat (BitVec.ofNat 64 (dst + 3 + new_sz)).toNat
        h.wlen.toNat h.dense_mode ar' vs.watch_vec vs.watch_stk
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal_lt]; exact binOnlyWatchesInv_to_mode hbin
    reason_inv := fun i hi hne => absurd (hw.level0_rsn_none i hi (h0_i i hi)) hne
    reason_lit_mem := fun i hi hne => absurd (hw.level0_rsn_none i hi (h0_i i hi)) hne }

public theorem coreWitnessInv_reason_unique {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) {i1 i2 src : Nat}
    (hi1 : i1 < h.trail_end.toNat) (hi2 : i2 < h.trail_end.toNat) (hsrc_lt : src < 0x80000000)
    (hr1 : vs.reason[(vs.trail[i1]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src)
    (hr2 : vs.reason[(vs.trail[i2]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      BitVec.ofNat 32 src) :
    i1 = i2 := by
  have hne : BitVec.ofNat 32 src ≠ 0xFFFFFFFF#32 := fun hf => by
    have h1 := congrArg BitVec.toNat hf; rw [bv32_ofNat_toNat (by omega)] at h1; simp at h1; omega
  have hlg : (BitVec.ofNat 32 src &&& 0x80000000#32) = 0#32 :=
    (bv32_lt_highbit_iff _).mp (by rw [bv32_ofNat_toNat (by omega)]; exact hsrc_lt)
  have hgo : ∀ a b, a < h.trail_end.toNat → b < h.trail_end.toNat → a < b →
      vs.reason[(vs.trail[a]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src →
      vs.reason[(vs.trail[b]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 src →
      False := fun a b ha hb hab hra hrb => by
    have hri := hw.reason_inv a ha (by rw [hra]; exact hne)
    rw [hra, ite_eq_right (fun h0 => h0 hlg)] at hri
    have hmem := hw.reason_lit_mem b hb (by rw [hrb]; exact hne) (by rw [hrb]; exact hlg)
    rw [hrb] at hmem
    rcases hri.2.2 _ hmem with heq | ⟨_, hff⟩ | ⟨m, hm, hmeq, _⟩
    · have := hw.trail_vars_nodup b a hb ha (by rw [heq]); omega
    · have htr := hw.trail_vals_true b hb; rw [htr] at hff; cases hff
    · have := hw.trail_vars_nodup m b (by omega) hb (by rw [hmeq, nat_xor1_div2]); omega
  rcases Nat.lt_trichotomy i1 i2 with hlt | rfl | hgt
  · exact False.elim (hgo i1 i2 hi1 hi2 hlt hr1 hr2)
  · rfl
  · exact False.elim (hgo i2 i1 hi2 hi1 hgt hr2 hr1)

public theorem denseHdrBounds_to_arenaOk {h : FullHdr} {ar : List (BitVec 32)}
    (hb : DenseHdrBounds h) (har : ar.length = h.arena_cap.toNat) :
    ArenaOk h ar := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  exact ⟨hb.arena_len_le, har, by have := hb.arena_cap_lt; omega⟩

public theorem denseHdrBounds_to_watchArenaBounds {h : FullHdr} (hb : DenseHdrBounds h) :
    WatchArenaBounds h :=
  ⟨denseHdrBounds_to_watch hb, hb.arena_cap_lt, hb.arena_len_le⟩

public theorem denseHdrBounds_with_wlen {h : FullHdr} (hb : DenseHdrBounds h)
    {wlen' wu' nb' : BitVec 64} (hw : WatchHdrBounds (collectFlushHdr h wlen' wu' nb')) :
    DenseHdrBounds (collectFlushHdr h wlen' wu' nb') :=
  { hb with
    max_vars_lt := hw.max_vars_lt
    wcap_lt := hw.wcap_lt
    cur_vars_le := hw.cur_vars_le
    wlen_le := hw.wlen_le }

public theorem denseHdrBounds_of_frame {h h' : FullHdr}
    (hb : DenseHdrBounds h) (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len.toNat ≤ h'.arena_cap.toNat)
    (hwl : h'.wlen.toNat ≤ h'.wcap.toNat) (hte : h'.trail_end.toNat ≤ h'.cur_vars.toNat)
    (hprop : h'.propagated.toNat ≤ h'.trail_end.toNat) :
    DenseHdrBounds h' := by
  have hc_mv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hc_ac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hc_wc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  exact ⟨hc_mv ▸ hb.max_vars_lt, hc_ac ▸ hb.arena_cap_lt, hc_wc ▸ hb.wcap_lt,
    by rw [hcv, hc_mv]; exact hb.cur_vars_le, hal, hwl, hte, hprop⟩

public theorem arrLensOk_sparse_set_arena {h : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} (hlen : ArrLensOk h sparseCollectArrs vs)
    (har' : ar'.length = h.arena_cap.toNat) :
    ArrLensOk h sparseCollectArrs (vs.set .arena ar') :=
  arrLensOk_set hlen .arena ar' har'

public theorem arrLensOk_sparse_set_ll {h : FullHdr} {vs : ArrVals}
    {ll' : List (BitVec 32)} (hlen : ArrLensOk h sparseCollectArrs vs)
    (hll' : ll'.length = 16) :
    ArrLensOk h sparseCollectArrs (vs.set .last_learned ll') :=
  arrLensOk_set hlen .last_learned ll' hll'

public theorem arrLensOk_sparse_to_rewatch {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h sparseCollectArrs vs) :
    ArrLensOk h collectRewatchArrs vs :=
  arrLensOk_subset collectRewatchArrs_sub_sparse hlen

private theorem coreWitnessInv_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h' : FullHdr} {vs0 vs' : ArrVals}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hcv : h'.cur_vars = h0.cur_vars) (hte : h'.trail_end = h0.trail_end)
    (hcl : h'.cur_level = h0.cur_level) (hinc : h'.inconsistent = h0.inconsistent)
    (hv : vs'.values = vs0.values) (hlv : vs'.level = vs0.level)
    (htr : vs'.trail = vs0.trail) (htp : vs'.trail_pos = vs0.trail_pos)
    (hft : vs'.frame_trail = vs0.frame_trail)
    (ha' : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena)
    (hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena)
    (hwat' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hdec : ∀ i j, i < h0.trail_end.toNat → j < h0.trail_end.toNat →
      (vs0.level[(vs0.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        (vs0.level[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
      0 < (vs0.level[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
        vs'.reason[(vs0.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      j ≤ i)
    (hlv0 : ∀ l < 2 * h0.cur_vars.toNat, vs0.values[l]?.getD 0#8 = 1#8 →
      (vs0.level[l / 2]?.getD 0#32).toNat = 0 →
      vs'.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hrinv : ∀ idx < h0.trail_end.toNat,
      let p := (vs0.trail[idx]?.getD 0#32).toNat
      let rsn := vs'.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h0.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vs0.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs0.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (vs0.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs0.level[ot / 2]?.getD 0#32).toNat ≤ (vs0.level[p / 2]?.getD 0#32).toNat)
      else
        rsn.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
        arenaClauseGarb vs'.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs'.arena rsn.toNat,
          q = p ∨
          ((vs0.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs0.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (vs0.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs0.level[q / 2]?.getD 0#32).toNat ≤ (vs0.level[p / 2]?.getD 0#32).toNat)
    (hrmem : ∀ idx < h0.trail_end.toNat,
      let p := (vs0.trail[idx]?.getD 0#32).toNat
      let rsn := vs'.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      p ∈ arenaClauseLits vs'.arena rsn.toNat) : CoreWitnessInv F0 F_cur h' vs' :=
  { ext_sound := by rw [hcv]; exact hw0.ext_sound
    inconsistent_sound := fun hi => hw0.inconsistent_sound (hinc ▸ hi)
    arena := ha', srch_ok := hsrch', watches := hwat'
    cur_level_le := by rw [hcl, hte]; exact hw0.cur_level_le
    trail_lits_lt := fun i hi => by rw [htr, hcv]; exact hw0.trail_lits_lt i (hte ▸ hi)
    trail_vars_nodup := fun i j hi hj => by
      rw [htr]; exact hw0.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj)
    vals_domain := fun l hl => by rw [hv]; exact hw0.vals_domain l (hcv ▸ hl)
    vals_neg_iff := fun l hl => by rw [hv]; exact hw0.vals_neg_iff l (hcv ▸ hl)
    trail_vals_true := fun i hi => by rw [hv, htr]; exact hw0.trail_vals_true i (hte ▸ hi)
    vals_pos_on_trail := fun l hl hv1 hp0 => by
      obtain ⟨i, hi, hti⟩ := hw0.vals_pos_on_trail l (hcv ▸ hl) (hv ▸ hv1) (hlv ▸ hp0)
      exact ⟨i, hte.symm ▸ hi, htr.symm ▸ hti⟩
    vals_lvl_le := fun l hl hv1 => by
      rw [hlv, hcl]; exact hw0.vals_lvl_le l (hcv ▸ hl) (hv ▸ hv1)
    dec_earliest := fun i j hi hj hlv_eq hd => by
      rw [hlv, htr] at hlv_eq hd; exact hdec i j (hte ▸ hi) (hte ▸ hj) hlv_eq hd
    levels_inhabited := fun L h1 h2 => by
      rw [hte, hlv, htr]; exact hw0.levels_inhabited L h1 (hcl ▸ h2)
    vals_level0_sound := fun l hl hv1 hz =>
      hw0.vals_level0_sound l (hcv ▸ hl) (hv ▸ hv1) (hlv ▸ hz)
    trail_pos_inv := fun i hi => by rw [htp, htr]; exact hw0.trail_pos_inv i (hte ▸ hi)
    vals_level0_rsn_none := fun l hl hv1 hz => hlv0 l (hcv ▸ hl) (hv ▸ hv1) (hlv ▸ hz)
    frame_trail_lt := fun L hL => by rw [hft, hte]; exact hw0.frame_trail_lt L (hcl ▸ hL)
    frame_trail_mono := fun L1 L2 h1 h2 => by
      rw [hft]; exact hw0.frame_trail_mono L1 L2 h1 (hcl ▸ h2)
    frame_trail_before_lt := fun L h1 h2 i hi => by
      rw [hlv, htr]; exact hw0.frame_trail_before_lt L h1 (hcl ▸ h2) i (hft ▸ hi)
    reason_inv := fun idx hidx hne => by
      rw [htr] at hne; rw [htr, hv, hcv, hlv]; exact hrinv idx (hte ▸ hidx) hne
    reason_lit_mem := fun idx hidx hne hlg => by
      rw [htr] at hne hlg ⊢; exact hrmem idx (hte ▸ hidx) hne hlg }

public theorem coreWitnessInv_zero_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {dst : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hcl0 : h0.cur_level = 0#64) (hclL : hL.cur_level = h0.cur_level)
    (hcvL : hL.cur_vars = h0.cur_vars) (hteL : hL.trail_end = h0.trail_end)
    (hincL : hL.inconsistent = h0.inconsistent) (hdst_lt : dst < 2 ^ 64)
    (hvL : vsL.values = vs0.values) (hlvL : vsL.level = vs0.level)
    (htrL : vsL.trail = vs0.trail) (htpL : vsL.trail_pos = vs0.trail_pos)
    (hftL : vsL.frame_trail = vs0.frame_trail)
    (hrsn_ff : ∀ v < h0.cur_vars.toNat,
      vs0.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      vsL.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (ha' : ArenaClausesInv F_cur hL.cur_vars.toNat dst vsL.arena)
    (hsrch' : arenaLargeSrchOk (arenaClauseRefs vsL.arena dst) vsL.arena)
    (hwat' : ModeWatchesInv F_cur hL.cur_vars.toNat dst hL.wlen.toNat hL.dense_mode
      vsL.arena vsL.watch_vec vsL.watch_stk) :
    CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst)) vsL := by
  have hdst_tn : (BitVec.ofNat 64 dst).toNat = dst := Nat.mod_eq_of_lt hdst_lt
  have hno_rsn : ∀ idx < h0.trail_end.toNat,
      vsL.reason[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hidx =>
      have hl_lt := hw0.trail_lits_lt idx hidx
      have hlv_le := hw0.vals_lvl_le _ hl_lt (hw0.trail_vals_true idx hidx)
      have hz : (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
        rw [hcl0] at hlv_le; simpa using hlv_le
      hrsn_ff _ (by omega) (hw0.level0_rsn_none idx hidx hz)
  exact coreWitnessInv_upd hw0 (by cases hL; exact hcvL) (by cases hL; exact hteL)
    (by cases hL; exact hclL) (by cases hL; exact hincL) hvL hlvL htrL htpL hftL
    (by cases hL; exact hdst_tn.symm ▸ ha')
    (by cases hL; exact hdst_tn.symm ▸ hsrch')
    (by cases hL; exact hdst_tn.symm ▸ hwat')
    (fun i j hi hj hlt hdec => by
      have hlv_le := hw0.lvl_le j hj; rw [hcl0] at hlv_le
      exact hw0.dec_earliest i j hi hj hlt
        ⟨hdec.1, hw0.level0_rsn_none j hj (by simpa using hlv_le)⟩)
    (fun l hl hv hz => hrsn_ff (l / 2) (by omega) (hw0.vals_level0_rsn_none l hl hv hz))
    (fun idx hidx hne => absurd (hno_rsn idx hidx) hne)
    (fun idx hidx hne _ => absurd (hno_rsn idx hidx) hne)

public theorem denseWatchSlice_to_watch {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hb hn hl he _ ih => exact .bin hp hb hn hl he ih
  | occ hp hp1 hf _ hl hr _ ih => exact .large hp hp1 hf hl hr ih

public theorem sc_modeWatches_of_dm {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm0 : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hw : ModeWatchesInv F_cur cv al wl dm0 ar wvec wstk) :
    ModeWatchesInv F_cur cv al wl 0#64 ar wvec wstk := by
  by_cases hdm0 : dm0 = 0#64
  · rwa [hdm0] at hw
  · unfold ModeWatchesInv at hw ⊢
    rw [ite_eq_right hdm0] at hw
    rw [ite_eq_left rfl]
    exact ⟨hw.layout, fun l hl => denseWatchSlice_to_watch (hw.slices l hl)⟩

public theorem sc_coreWitnessInv_of_dm_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {dm0 oom0 : BitVec 64}
    (hdm : h.dense_mode = 0#64)
    (hw : CoreWitnessInv F0 F_cur ((h.set_dense_mode dm0).set_oom oom0) vs) :
    CoreWitnessInv F0 F_cur h vs :=
  coreWitnessInv_upd hw (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
    rfl rfl rfl rfl rfl (by cases h; exact hw.arena) (by cases h; exact hw.srch_ok)
    (by rw [hdm]; cases h; exact sc_modeWatches_of_dm hw.watches)
    (by cases h; exact hw.dec_earliest) (by cases h; exact hw.vals_level0_rsn_none)
    (by cases h; exact hw.reason_inv) (by cases h; exact hw.reason_lit_mem)

public theorem coreWitnessInv_of_mode_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {dm0 oom0 : BitVec 64} {vs : ArrVals}
    (hdm : h.dense_mode = 0#64)
    (hw : CoreWitnessInv F0 F_cur ((h.set_dense_mode dm0).set_oom oom0) vs) :
    CoreWitnessInv F0 F_cur h vs :=
  sc_coreWitnessInv_of_dm_oom hdm hw

public theorem bv32_mask_00880000_props (x : BitVec 32)
    (h : (x &&& 0x00880000#32) = 0#32) :
    (x &&& 0x00800000#32) = 0#32 ∧ (x &&& 0x00080000#32) = 0#32 := by
  have h1 : (x &&& (0x00880000#32 &&& 0x00800000#32)) = 0#32 := by
    rw [← BitVec.and_assoc, h, BitVec.zero_and]
  have h2 : (x &&& (0x00880000#32 &&& 0x00080000#32)) = 0#32 := by
    rw [← BitVec.and_assoc, h, BitVec.zero_and]
  exact ⟨by rwa [show (0x00880000#32 &&& 0x00800000#32) = 0x00800000#32 from rfl] at h1,
    by rwa [show (0x00880000#32 &&& 0x00080000#32) = 0x00080000#32 from rfl] at h2⟩

public theorem arenaScanRefs_fuel_ge {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {f1 f2 pos : Nat}, alen - pos ≤ f1 → f1 ≤ f2 →
      arenaScanRefs ar alen pos f1 = arenaScanRefs ar alen pos f2
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, pos, h1, _ => by
    have hge : alen ≤ pos := by omega
    unfold arenaScanRefs; simp [show ¬ (pos + 3 ≤ alen) by omega]
  | _ + 1, 0, _, _, h12 => by omega
  | f1 + 1, f2 + 1, pos, h1, h12 => by
    unfold arenaScanRefs
    split
    · rename_i hp
      have hb := (arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hp).1
      congr 1; exact arenaScanRefs_fuel_ge (by omega) (by omega)
    · rfl

private theorem arenaSkipShrk_extend {ar ar' : List (BitVec 32)} {alen1 alen2 t : Nat}
    (hle : alen1 ≤ alen2) (ht : t < alen1) (hsent : ar[t]? = some 0xFFFFFFFF#32)
    (hpre : ∀ i < alen1, ar'[i]? = ar[i]?) :
    ∀ {f1 f2 p : Nat}, p ≤ t → t - p < f1 → t - p < f2 →
      arenaSkipShrk ar' alen2 p f2 = arenaSkipShrk ar alen1 p f1
  | 0, _, _, _, hf1, _ => by omega
  | _, 0, _, _, _, hf2 => by omega
  | f1 + 1, f2 + 1, p, hpt, hf1, hf2 => by
    have hp1 : p < alen1 := by omega
    have hp2 : p < alen2 := by omega
    have hpe : ar'[p]? = ar[p]? := hpre p hp1
    unfold arenaSkipShrk
    simp only [hp1, hp2, ↓reduceIte, hpe]
    split
    · rename_i hne
      have hpne : p ≠ t := fun he => by subst he; simp [hsent] at hne
      exact arenaSkipShrk_extend hle ht hsent hpre (by omega) (by omega) (by omega)
    · rfl

public theorem arenaNextOff_extend {F_cur : List (List Nat)} {cv alen1 alen2 : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv alen1 ar) (hle : alen1 ≤ alen2)
    (hpre : ∀ i < alen1, ar'[i]? = ar[i]?) :
    ∀ r ∈ arenaClauseRefs ar alen1, arenaNextOff ar' alen2 r = arenaNextOff ar alen1 r := by
  intro r hr
  have hwf := ha.refs_wf r hr
  have hr3 : ¬ (r + 3 > alen1) := by omega
  have hr3' : ¬ (r + 3 > alen2) := by omega
  have hsz_e : ar'[r + 2]? = ar[r + 2]? := hpre (r + 2) (by omega)
  have hsz_eq : (ar'[r + 2]?.getD 0#32).toNat = (ar[r + 2]?.getD 0#32).toNat := by rw [hsz_e]
  have hfit1 : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen1) := by
    unfold arenaClauseSize at hwf; omega
  have hfit2' : ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen2) := by omega
  unfold arenaNextOff
  rw [ite_eq_right (fun h => absurd h hr3), ite_eq_right (fun h => absurd h hr3'),
    hsz_eq, ite_eq_right (fun h => absurd h hfit1), ite_eq_right (fun h => absurd h hfit2'),
    hpre r (by omega)]
  by_cases hsh : (ar[r]?.getD 0#32 &&& 0x00800000#32) = 0#32
  · simp [hsh]
  · simp only [hsh, ↓reduceIte, ne_eq, not_false_eq_true]
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh
    unfold arenaClauseSize at ht1
    exact arenaSkipShrk_extend hle ht2 hsent hpre ht1 (by omega) (by omega)

public theorem moveRangeChain_three_le {ar : List (BitVec 32)} {lo hi rw : Nat}
    (h : MoveRangeChain ar lo hi rw) (hlt : lo < hi) : lo + 3 ≤ hi := by
  cases h with | empty => omega | step h3 => exact h3

public theorem moveRangeChain_scanRefs {ar : List (BitVec 32)} {lo hi rw : Nat}
    (hmv : MoveRangeChain ar lo hi rw) :
    ∀ fuel, hi - lo ≤ fuel → ∀ r ∈ arenaScanRefs ar hi lo fuel, RefInChain ar lo hi r := by
  induction hmv with
  | empty =>
    intro fuel _ r hr
    cases fuel with
    | zero => simp [arenaScanRefs] at hr
    | succ f =>
      rw [arenaScanRefs.eq_2, ite_eq_right (fun h => absurd h (by omega))] at hr
      contradiction
  | @step p hi rw h3 hfl hsz hfit htl ih =>
    intro fuel hf r hr
    cases fuel with
    | zero => omega
    | succ f =>
      have hsh : (ar[p]?.getD 0#32 &&& 0x00800000#32) = 0#32 :=
        (bv32_mask_00880000_props _ hfl).1
      have hnx : arenaNextOff ar hi p = p + 3 + (ar[p + 2]?.getD 0#32).toNat := by
        unfold arenaNextOff
        simp [show ¬ (p + 3 > hi) by omega, show ¬ (p + 3 + (ar[p + 2]?.getD 0#32).toNat > hi) by
          omega, hsh]
      rw [arenaScanRefs.eq_2] at hr
      simp only [h3, ↓reduceIte, hnx, List.mem_cons] at hr
      rcases hr with rfl | hrest
      · exact .head h3 hfl hsz hfit
      · exact .tail h3 hfl hsz hfit (ih f (by omega) r hrest)

public theorem refInChain_in_refs {F_cur : List (List Nat)} {cv dst : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv dst ar) :
    ∀ {p}, p ∈ arenaClauseRefs ar dst → ∀ {r}, RefInChain ar p dst r →
      r ∈ arenaClauseRefs ar dst := by
  intro p hp r hr
  revert ha hp
  induction hr with
  | head => exact fun _ hp => hp
  | tail h3 hfl hsz hfit hr' ih =>
    intro ha hp
    rename_i p0 hi0 _
    have hsh : (ar[p0]?.getD 0#32 &&& 0x00800000#32) = 0#32 :=
      (bv32_mask_00880000_props _ hfl).1
    have hnx : arenaNextOff ar hi0 p0 = p0 + 3 + (ar[p0 + 2]?.getD 0#32).toNat := by
      unfold arenaNextOff
      simp [show ¬ (p0 + 3 > hi0) by omega,
        show ¬ (p0 + 3 + (ar[p0 + 2]?.getD 0#32).toNat > hi0) by omega, hsh]
    have hor := arenaClauseRefs_next_mem ha hp
    rw [hnx] at hor
    exact ih ha (hor.resolve_left (by have := refInChain_bounds hr'; omega))

end LeanQbe.T.Examples.Kissat.Proofs.Collect
