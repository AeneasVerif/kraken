/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_sweep_clause
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Helpers for `kissat_sparse_sweep_clause` (`Proofs.Collect.SweepClauseHelpers`)

Small-footprint header, `ArrLensOk`, `Level0WitnessInv`, `BinOnlyWatchesInv`, and clause
filtering helpers for `Proofs.Collect.kissat_sparse_sweep_clause` (`0` `Src.*`, `0` `Proof.*`,
`0` `FullMem`, `0` `public section`).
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
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Header & `ArrLensOk` Helpers -/

public theorem collectSweepClauseHdr_cfgEq (h : FullHdr)
    (unass' unfl' te' wlen' wu' nb' oom' : BitVec 64) :
    h.CfgEq (collectSweepClauseHdr h unass' unfl' te' wlen' wu' nb' oom') := rfl

public theorem collectSweepClauseHdr_self (h : FullHdr) :
    collectSweepClauseHdr h h.unassigned h.unflushed h.trail_end h.wlen h.wusable h.num_binary
      h.oom = h := by
  cases h; rfl

public theorem collectSweepClauseHdr_pushWatch (h : FullHdr) (wlen' wu' : BitVec 64) :
    pushWatchHdr h wlen' wu' =
      collectSweepClauseHdr h h.unassigned h.unflushed h.trail_end wlen' wu'
        h.num_binary h.oom := by
  cases h; rfl

public theorem collectSweepClauseHdr_popWatch (h : FullHdr) (wlen' wu' : BitVec 64) :
    (pushWatchHdr h wlen' wu').set_wusable wu' =
      collectSweepClauseHdr h h.unassigned h.unflushed h.trail_end wlen' wu'
        h.num_binary h.oom := by
  cases h; rfl

public theorem collectSweepClauseHdr_set_oom (h : FullHdr) (wlen' wu' oom' : BitVec 64) :
    (pushWatchHdr h wlen' wu').set_oom oom' =
      collectSweepClauseHdr h h.unassigned h.unflushed h.trail_end wlen' wu' h.num_binary oom' := by
  cases h; rfl

public theorem collectSweepClauseHdr_inc_nb (h : FullHdr) (wlen' wu' nb' : BitVec 64) :
    (pushWatchHdr h wlen' wu').set_num_binary nb' =
      collectSweepClauseHdr h h.unassigned h.unflushed h.trail_end wlen' wu' nb' h.oom := by
  cases h; rfl

public theorem collectSweepClauseHdr_assign0 (h : FullHdr) (lit : BitVec 32)
    (fl : List (BitVec 32)) :
    assignHdrSet h lit fl 0#32 =
      collectSweepClauseHdr h (assignHdrSet h lit fl 0#32).unassigned (h.unflushed + 1#64)
        (h.trail_end + 1#64) h.wlen h.wusable h.num_binary h.oom := by
  cases h; simp only [assignHdrSet, collectSweepClauseHdr, ↓reduceIte]; rfl

public theorem denseHdrBounds_to_watch {h : FullHdr} (hb : DenseHdrBounds h) :
    WatchHdrBounds h :=
  ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩

public theorem denseHdrBounds_with_watch {h : FullHdr} (hb : DenseHdrBounds h)
    {wlen' wu' nb' oom' : BitVec 64} (hwl : wlen'.toNat ≤ h.wcap.toNat) :
    DenseHdrBounds (collectSweepClauseHdr h h.unassigned h.unflushed h.trail_end wlen' wu' nb'
      oom') :=
  { hb with wlen_le := hwl }

public theorem arrLensOk_sweep_set_arena {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h collectSweepClauseArrs vs) {ar : List (BitVec 32)}
    (har : ar.length = h.arena_cap.toNat) :
    ArrLensOk h collectSweepClauseArrs (vs.set .arena ar) :=
  col_arrLensOk_set hlen (a := .arena) har

public theorem arrLensOk_sweep_to_denseProp {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h collectSweepClauseArrs vs) :
    ArrLensOk h densePropArrs vs :=
  col_arrLensOk_mono (by decide) hlen

public theorem arrLensOk_sweep_of_assign0 {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h collectSweepClauseArrs vs)
    {lit : BitVec 32} {fl' : List (BitVec 32)} {ph' : List (BitVec 8)}
    (hfl : fl'.length = h.max_vars.toNat) (hph : ph'.length = h.max_vars.toNat)
    {h' : FullHdr} (hc : h.CfgEq h') :
    let v := lit.toNat / 2
    let vs' := ((((((vs.set .values ((vs.values.set lit.toNat 1#8).set
      (lit.toNat ^^^ 1) 0xFF#8)).set .phases ph').set .flags fl').set
      .level (vs.level.set v 0#32)).set .reason (vs.reason.set v 0xFFFFFFFF#32)).set
      .trail (vs.trail.set h.trail_end.toNat lit)).set
      .trail_pos (vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat))
    ArrLensOk h' collectSweepClauseArrs vs' := by
  intro v vs'
  have h1 := col_arrLensOk_set hlen (a := .values)
    (xs := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8)
    (List.length_set.trans (List.length_set.trans (hlen .values (by decide))))
  have h2 := col_arrLensOk_set h1 (a := .phases) (xs := ph') hph
  have h3 := col_arrLensOk_set h2 (a := .flags) (xs := fl') hfl
  have h4 := col_arrLensOk_set h3 (a := .level) (xs := vs.level.set v 0#32)
    (List.length_set.trans (hlen .level (by decide)))
  have h5 := col_arrLensOk_set h4 (a := .reason) (xs := vs.reason.set v 0xFFFFFFFF#32)
    (List.length_set.trans (hlen .reason (by decide)))
  have h6 := col_arrLensOk_set h5 (a := .trail) (xs := vs.trail.set h.trail_end.toNat lit)
    (List.length_set.trans (hlen .trail (by decide)))
  have h7 := col_arrLensOk_set h6 (a := .trail_pos)
    (xs := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat))
    (List.length_set.trans (hlen .trail_pos (by decide)))
  exact col_arrLensOk_congr_hdr hc h7

/-! ## 2. `BitVec` & `List` Helpers -/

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
  have hl31 : l.toNat < 2 ^ 31 := by omega
  have hand : l &&& 0x7FFFFFFF#32 = l := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hl31]
  have hlo : w &&& 0x7FFFFFFF#32 = l := by
    dsimp only [w]
    rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
      show (0x7FFFFFFF#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0x7FFFFFFF#32 from rfl,
      show (0x80000000#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero, hand]
  have hhi : w &&& 0x80000000#32 = 0x80000000#32 := by
    dsimp only [w]
    rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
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

/-! ## 3. Small-Footprint `Level0WitnessInv` & `BinOnlyWatchesInv` Helpers -/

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
      fun k hk1 hk2 => hpre k (Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1)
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
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih

public theorem binOnlyWatchSliceOk_to_dense {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    DenseWatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih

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
  rw [hs_eq] at hw
  rw [hs'_eq]
  have ha0 : ArenaClausesInv F_cur h.cur_vars.toNat dst vs.arena := by
    have ha := hw.arena; dsimp only at ha; rwa [hdst_eq] at ha
  have ha1 : ArenaClausesInv F_cur h'.cur_vars.toNat dst vs'.arena := by
    rw [hcv]; exact arenaClausesInv_of_prefix_agree ha0 (by omega) (by omega) hpre
  have hrefs_srch : arenaClauseRefs vs'.arena dst = arenaClauseRefs vs.arena dst :=
    arenaClauseRefs_congr fun r hr => by
      have hwf := ha0.refs_wf r hr
      exact arenaNextOff_congr_block (hpre r (by omega)) (hpre (r + 2) (by omega))
        fun k hk1 hk2 => hpre k (Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1)
  exact
    { cur_level_zero := by dsimp only; rw [hcl]; exact hw.cur_level_zero
      ext_sound := by dsimp only; rw [hcv]; exact hw.ext_sound
      inconsistent_sound := fun hi => hw.inconsistent_sound (by dsimp only at hi ⊢; rwa [← hinc])
      arena := by dsimp only; rwa [hdst_eq]
      srch_ok := fun r hr hng => by
        dsimp only at hr
        rw [hdst_eq, hrefs_srch] at hr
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
      vals_true_iff := fun l hl => by
        dsimp only at hl ⊢; rw [hcv] at hl; rw [hva, htl, hte]; exact hw.vals_true_iff l hl
      vals_false_iff := fun l hl => by
        dsimp only at hl ⊢; rw [hcv] at hl; rw [hva, htl, hte]; exact hw.vals_false_iff l hl
      lvl_zero := fun i hi => by
        dsimp only at hi ⊢; rw [hte] at hi; rw [hlv, htl]; exact hw.lvl_zero i hi
      level0_sound := fun i hi => by
        dsimp only at hi ⊢; rw [hte] at hi; rw [htl]; exact hw.level0_sound i hi
      trail_pos_inv := fun i hi => by
        dsimp only at hi ⊢; rw [hte] at hi; rw [htp, htl]; exact hw.trail_pos_inv i hi
      level0_rsn_none := fun i hi => by
        dsimp only at hi ⊢; rw [hte] at hi; rw [hrs, htl]; exact hw.level0_rsn_none i hi }

/-! ## 4. Clause Filtering & Post-Return Helpers for `at_root = true` -/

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
  rcases hl with hl_prev | rfl
  · exact hdrop l hl_prev
  · right
    rw [List.getElem?_eq_getElem hs_lt, Option.getD_some] at hlit_lt hff
    exact ⟨hlit_lt, hff⟩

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
  intro ar'
  let pos := dst + 3 + new_sz
  have hpos_lt : pos < arL.length := by omega
  have hs_lt : src + 3 + i < vs.arena.length := by omega
  have hlit_get : vs.arena[src + 3 + i]'hs_lt = lit := by
    rw [List.getElem?_eq_getElem hs_lt] at hlit_eq; exact Option.some.inj hlit_eq
  have hdrop_pre : (ar'.drop (dst + 3)).take new_sz = (arL.drop (dst + 3)).take new_sz := by
    refine List.ext_getElem (by simp [ar']) fun j hj1 _ => ?_
    simp only [List.getElem_take, List.getElem_drop, ar']
    have hj_lt : j < new_sz := by simp [ar'] at hj1; omega
    rw [List.getElem_set_ne (by omega)]
  have htake_ar' : ((ar'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat =
      ((arL.drop (dst + 3)).take new_sz).map BitVec.toNat ++ [lit.toNat] := by
    have hbd : pos < ar'.length := by simp [ar', pos]; omega
    rw [sc_drop_take_add_one _ hbd, hdrop_pre, List.map_append, List.map_singleton]
    have hel : ar'[pos]'hbd = lit := List.getElem_set_self hbd
    simp only [pos] at hel; rw [hel]
  have htake_src : (((vs.arena.drop (src + 3)).take (i + 1)).map BitVec.toNat) =
      (((vs.arena.drop (src + 3)).take i).map BitVec.toNat) ++ [lit.toNat] := by
    rw [sc_drop_take_add_one _ hs_lt, hlit_get, List.map_append, List.map_singleton]
  refine ⟨by simp [ar', harL], fun k hk => ?_, fun j hj => ?_, ?_, fun l hl => ?_⟩
  · by_cases hke : k = pos
    · rw [hke] at hk; dsimp [pos] at hk; omega
    · dsimp only [ar']
      rw [List.getElem?_set_ne (Ne.symm hke)]
      exact hout k (by dsimp [pos] at hke; omega)
  · by_cases hjn : j = new_sz
    · subst hjn; simp only [ar', pos, List.getElem?_set_self hpos_lt, Option.getD_some]
      exact hlit_lt
    · simp only [ar', List.getElem?_set_ne (by omega : dst + 3 + new_sz ≠ dst + 3 + j)]
      exact hlits j (by omega)
  · rw [htake_ar', htake_src]; exact hsub.append (List.Sublist.refl _)
  · rw [htake_src, List.mem_append, List.mem_singleton] at hl
    rw [htake_ar', List.mem_append, List.mem_singleton]
    rcases hl with hl_prev | rfl
    · rcases hdrop l hl_prev with hin | hfl
      · exact Or.inl (Or.inl hin)
      · exact Or.inr hfl
    · exact Or.inl (Or.inr rfl)

public theorem sc_entails_swap2 {F : CNF Nat} {a b : Nat}
    (h : F.EntailsClause (cnfClause [a, b])) : F.EntailsClause (cnfClause [b, a]) := by
  rw [CNF.entails_clause_def] at h ⊢
  intro α hα
  have hs := (clauseEvalVal_iff α _).mpr (h α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at hs ⊢
  rw [Bool.or_comm]; exact hs

/-! ## 5. Arena Scan, `CoreWitnessInv`, & `CompactPrefixOk` Helpers -/

public theorem bv32_mask_00C80000_props (x : BitVec 32)
    (h : (x &&& 0x00C80000#32) = 0#32) :
    (x &&& 0x00800000#32) = 0#32 ∧ (x &&& 0x00080000#32) = 0#32 ∧
    (x &&& 0x00400000#32) = 0#32 ∧ (x &&& 0x00880000#32) = 0#32 := by
  have hbit : ∀ m : BitVec 32, (0x00C80000#32 &&& m) = m → (x &&& m) = 0#32 := fun m hm => by
    have h1 : (x &&& (0x00C80000#32 &&& m)) = 0#32 := by
      rw [← BitVec.and_assoc, h, BitVec.zero_and]
    rwa [hm] at h1
  exact ⟨hbit 0x00800000#32 rfl, hbit 0x00080000#32 rfl,
    hbit 0x00400000#32 rfl, hbit 0x00880000#32 rfl⟩

public theorem bv32_clear_shrk_rsn (hdr : BitVec 32)
    (hng : (hdr &&& 0x00080000#32) = 0#32) :
    let nhdr := hdr &&& ~~~0x00A00000#32
    (nhdr &&& 0x00800000#32) = 0#32 ∧ (nhdr &&& 0x00080000#32) = 0#32 ∧
    (nhdr &&& 0x00880000#32) = 0#32 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.and_assoc, show (~~~0x00A00000#32 &&& 0x00800000#32) = 0#32 from rfl,
      BitVec.and_zero]
  · rw [BitVec.and_assoc,
      show (~~~0x00A00000#32 &&& 0x00080000#32) = 0x00080000#32 from rfl]
    exact hng
  · rw [BitVec.and_assoc,
      show (~~~0x00A00000#32 &&& 0x00880000#32) = 0x00080000#32 from rfl]
    exact hng

public theorem bv32_nhdr_bits (hdr0 : BitVec 32) (hng : (hdr0 &&& 0x00080000#32) = 0#32) :
    let nh := hdr0 &&& ~~~0x00A00000#32
    ((nh ||| 0x00200000#32) &&& 0x00800000#32) = 0#32 ∧
    ((nh ||| 0x00200000#32) &&& 0x00080000#32) = 0#32 ∧
    (nh &&& 0x00880000#32) = 0#32 ∧
    ((nh ||| 0x00200000#32) &&& 0x00880000#32) = 0#32 ∧
    (nh &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32) ∧
    ((nh ||| 0x00200000#32) &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32) := by
  have h1 := bv32_clear_shrk_rsn hdr0 hng
  refine ⟨?_, ?_, h1.2.2, ?_, ?_, ?_⟩
  · rw [BitVec.and_or_distrib_right, h1.1,
      show (0x00200000#32 &&& 0x00800000#32) = 0#32 from rfl]; simp
  · rw [BitVec.and_or_distrib_right, h1.2.1,
      show (0x00200000#32 &&& 0x00080000#32) = 0#32 from rfl]; simp
  · rw [BitVec.and_or_distrib_right, h1.2.2,
      show (0x00200000#32 &&& 0x00880000#32) = 0#32 from rfl]; simp
  · rw [BitVec.and_assoc,
      show (~~~0x00A00000#32 &&& 0x00400000#32) = 0x00400000#32 from rfl]
  · rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
      show (~~~0x00A00000#32 &&& 0x00400000#32) = 0x00400000#32 from rfl,
      show (0x00200000#32 &&& 0x00400000#32) = 0#32 from rfl]; simp

public theorem bv32_bit21_clear_pres (w : BitVec 32) :
    ((w &&& ~~~0x00200000#32) &&& 0x00080000#32) = (w &&& 0x00080000#32) ∧
    ((w &&& ~~~0x00200000#32) &&& 0x00800000#32) = (w &&& 0x00800000#32) ∧
    ((w &&& ~~~0x00200000#32) &&& 0x00C80000#32) = (w &&& 0x00C80000#32) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [BitVec.and_assoc] <;> rfl

public theorem bv32_lt_highbit_iff (x : BitVec 32) :
    x.toNat < 0x80000000 ↔ (x &&& 0x80000000#32) = 0#32 := by
  constructor
  · intro hx
    have hx_eq : x = x &&& 0x7FFFFFFF#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
    have h1 : ((x &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := (bv32_mask_7fffffff_basic x).1
    rwa [← hx_eq] at h1
  · intro hand
    have h31 : x[31] = false := by
      have hc := congrArg (·[31]) hand
      simpa [show (0x80000000#32)[31] = true by decide] using hc
    have htb := BitVec.getElem_eq_testBit_toNat (x := x) (i := 31) (by decide)
    rw [h31] at htb
    have hmod : (x.toNat / 2 ^ 31) % 2 = 0 := by
      simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using htb.symm
    have hlt := x.isLt
    omega

/-! ## 2. `arenaScanRefs` & `arenaClauseRefs` Prefix / Append Helpers -/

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
  have hfit2 : ¬ (r + 3 + (ar'[r + 2]?.getD 0#32).toNat > alen2) := by rw [hsz_eq]; omega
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

public theorem arenaClauseRefs_mono_prefix {F_cur : List (List Nat)} {cv alen1 alen2 : Nat}
    {ar : List (BitVec 32)} (hle : alen1 ≤ alen2) (ha1 : ArenaClausesInv F_cur cv alen1 ar) :
    ∀ r ∈ arenaClauseRefs ar alen1,
      r ∈ arenaClauseRefs ar alen2 ∧
      arenaClauseGarb ar r = arenaClauseGarb ar r ∧
      arenaClauseLits ar r = arenaClauseLits ar r := by
  have go : ∀ fuel pos,
      (∀ q ∈ arenaScanRefs ar alen1 pos fuel,
        arenaNextOff ar alen2 q = arenaNextOff ar alen1 q) →
      ∀ r ∈ arenaScanRefs ar alen1 pos fuel,
        r ∈ arenaScanRefs ar alen2 pos (fuel + (alen2 - alen1)) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ r hr; simp [arenaScanRefs] at hr
    | succ f ih =>
      intro pos hnx r hr
      unfold arenaScanRefs at hr
      split at hr
      · rename_i hp1
        have hp2 : pos + 3 ≤ alen2 := by omega
        have hnxt := hnx pos (by simp [arenaScanRefs, hp1])
        have hstep : f + 1 + (alen2 - alen1) = (f + (alen2 - alen1)) + 1 := by omega
        rw [hstep]; unfold arenaScanRefs
        simp only [hp2, ↓reduceIte, hnxt, List.mem_cons]
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hrest
        · exact Or.inl rfl
        · right
          exact ih (arenaNextOff ar alen1 pos)
            (fun q hq => hnx q (by simp [arenaScanRefs, hp1, hq])) r hrest
      · simp at hr
  intro r hr
  have hnext := arenaNextOff_extend ha1 hle (fun _ _ => rfl)
  have hr2 := go alen1 0 hnext r hr
  rw [arenaScanRefs_fuel_ge (ar := ar) (alen := alen2) (f1 := alen1 + (alen2 - alen1))
    (f2 := alen2) (by omega) (by omega)] at hr2
  exact ⟨hr2, rfl, rfl⟩

public theorem arenaClauseRefs_append {F_cur : List (List Nat)} {cv dst new_sz : Nat}
    {ar ar' : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv dst ar) (hge3 : 3 ≤ new_sz)
    (hhold : ∀ i < dst, ar'[i]? = ar[i]?)
    (hnoshrk : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = new_sz) :
    arenaClauseRefs ar' (dst + 3 + new_sz) = arenaClauseRefs ar dst ++ [dst] := by
  have hnxt_hold := arenaNextOff_extend ha (alen2 := dst + 3 + new_sz) (by omega) hhold
  have go : ∀ fuel pos, dst - pos ≤ fuel →
      (pos = dst ∨ (pos + 3 ≤ dst ∧ pos ∈ arenaClauseRefs ar dst)) →
      arenaScanRefs ar' (dst + 3 + new_sz) pos (fuel + (3 + new_sz)) =
        arenaScanRefs ar dst pos fuel ++ [dst] := by
    intro fuel
    induction fuel with
    | zero =>
      intro pos hf hpos
      have hpd : pos = dst := by
        rcases hpos with rfl | ⟨hp3, _⟩; rfl; omega
      rcases hpd with rfl
      have h0 : arenaScanRefs ar pos pos 0 = [] := rfl
      rw [h0, List.nil_append]
      have hnxt_d : arenaNextOff ar' (pos + 3 + new_sz) pos = pos + 3 + new_sz := by
        unfold arenaNextOff
        simp [show ¬ (pos + 3 > pos + 3 + new_sz) by omega, hsz, hnoshrk]
      have hge1 : 3 + new_sz = (2 + new_sz) + 1 := by omega
      rw [hge1]; unfold arenaScanRefs
      simp only [show pos + 3 ≤ pos + 3 + new_sz by omega, ↓reduceIte, hnxt_d]
      cases hrem : 2 + new_sz with
      | zero => omega
      | succ k => unfold arenaScanRefs; simp
    | succ f ih =>
      intro pos hf hpos
      rcases hpos with rfl | ⟨hp3, hmem⟩
      · have h0 : arenaScanRefs ar pos pos (f + 1) = [] := by
          unfold arenaScanRefs; simp [show ¬ (pos + 3 ≤ pos) by omega]
        rw [h0, List.nil_append]
        have hnxt_d : arenaNextOff ar' (pos + 3 + new_sz) pos = pos + 3 + new_sz := by
          unfold arenaNextOff
          simp [show ¬ (pos + 3 > pos + 3 + new_sz) by omega, hsz, hnoshrk]
        have hplus : f + 1 + (3 + new_sz) = (f + (3 + new_sz)) + 1 := by omega
        rw [hplus]; unfold arenaScanRefs
        simp only [show pos + 3 ≤ pos + 3 + new_sz by omega, ↓reduceIte, hnxt_d]
        have hnot : ¬ (pos + 3 + new_sz + 3 ≤ pos + 3 + new_sz) := by omega
        cases hrem : f + (3 + new_sz) with
        | zero => omega
        | succ k => unfold arenaScanRefs; simp [hnot]
      · have hloc := hnxt_hold pos hmem
        have hwf := ha.refs_wf pos hmem
        have hb := (arenaNextOff_bounds (ar := ar) (alen := dst) hp3).1
        have hplus : f + 1 + (3 + new_sz) = (f + (3 + new_sz)) + 1 := by omega
        have hL : arenaScanRefs ar' (dst + 3 + new_sz) pos (f + 1 + (3 + new_sz)) =
            pos :: arenaScanRefs ar' (dst + 3 + new_sz) (arenaNextOff ar dst pos)
              (f + (3 + new_sz)) := by
          rw [hplus, arenaScanRefs.eq_2]; simp only [show pos + 3 ≤ dst + 3 + new_sz by omega,
            ↓reduceIte, hloc]
        have hR : arenaScanRefs ar dst pos (f + 1) =
            pos :: arenaScanRefs ar dst (arenaNextOff ar dst pos) f := by
          rw [arenaScanRefs.eq_2]; simp only [hp3, ↓reduceIte]
        rw [hL, hR, List.cons_append]
        congr 1
        refine ih (arenaNextOff ar dst pos) (by omega) ?_
        rcases arenaClauseRefs_next_mem ha hmem with he | hm
        · exact Or.inl he
        · exact Or.inr ⟨(ha.refs_wf _ hm).1, hm⟩
  rcases ha.len_ok with h0 | h3
  · rcases h0 with rfl
    have hgo := go 0 0 (Nat.le_refl _) (Or.inl rfl)
    simpa [arenaClauseRefs, arenaScanRefs] using hgo
  · have h0_mem : 0 ∈ arenaClauseRefs ar dst := arenaClauseRefs_zero_mem ha (by omega)
    have hgo := go dst 0 (Nat.le_refl _) (Or.inr ⟨by omega, h0_mem⟩)
    unfold arenaClauseRefs
    rwa [arenaScanRefs_fuel_ge (ar := ar') (alen := dst + 3 + new_sz) (pos := 0)
      (f1 := dst + 3 + new_sz) (f2 := dst + (3 + new_sz)) (by omega) (by omega)]

public theorem arenaClausesInv_zero {F_cur : List (List Nat)} {cv : Nat} {ar : List (BitVec 32)} :
    ArenaClausesInv F_cur cv 0 ar := by
  have hrefs : arenaClauseRefs ar 0 = [] := by simp [arenaClauseRefs, arenaScanRefs]
  exact ⟨Or.inl rfl, fun r hr => by simp [hrefs] at hr, fun r hr => by simp [hrefs] at hr,
    fun r hr => by simp [hrefs] at hr, fun r hr => by simp [hrefs] at hr⟩

public theorem arenaVarsNodup_of_perm_hdr {alen : Nat} {ar ar' : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hnd : ArenaVarsNodup alen ar) :
    ArenaVarsNodup alen ar' := by
  intro r hr hng
  rw [hperm.1] at hr
  obtain ⟨_, hgb, hp⟩ := hperm.2 r hr
  have hgb0 : arenaClauseGarb ar r = false := by rw [← hgb]; exact hng
  exact (hp.symm.map (· / 2)).nodup (hnd r hr hgb0)

/-! ## 3. `CoreWitnessInv` Helpers & `CompactPrefixOk` -/

public theorem coreWitnessInv_to_level0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hcl0 : h.cur_level = 0#64)
    (hw : CoreWitnessInv F0 F_cur h vs) : Level0WitnessInv F0 F_cur h vs :=
  { cur_level_zero := hcl0
    ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := hw.arena
    srch_ok := hw.srch_ok
    watches := hw.watches
    trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup
    vals_domain := hw.vals_domain
    vals_true_iff := hw.vals_true_iff
    vals_false_iff := hw.vals_false_iff
    lvl_zero := fun i hi => by
      have hle := hw.lvl_le i hi; rw [hcl0] at hle; exact Nat.eq_zero_of_le_zero hle
    level0_sound := fun i hi => hw.level0_sound i hi (by
      have hle := hw.lvl_le i hi; rw [hcl0] at hle; exact Nat.eq_zero_of_le_zero hle)
    trail_pos_inv := hw.trail_pos_inv
    level0_rsn_none := fun i hi => hw.level0_rsn_none i hi (by
      have hle := hw.lvl_le i hi; rw [hcl0] at hle; exact Nat.eq_zero_of_le_zero hle) }

public theorem coreWitnessInv_arena_zero {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hcl0 : h.cur_level = 0#64)
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hbin : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk) :
    CoreWitnessInv F0 F_cur (h.set_arena_len 0#64) vs :=
  { hw with
    arena := arenaClausesInv_zero
    srch_ok := fun _ hr => by
      have hrefs : arenaClauseRefs vs.arena 0 = [] := by simp [arenaClauseRefs, arenaScanRefs]
      simp [FullHdr.set_arena_len, hrefs] at hr
    watches := by
      have hw0 := binOnlyWatchesInv_to_mode (dm := h.dense_mode) (ar := vs.arena) (al := 0) hbin
      simpa [FullHdr.set_arena_len] using hw0
    cur_level_le := by simp [FullHdr.set_arena_len, hcl0]
    reason_inv := fun i hi hne => absurd (hw.level0_rsn_none i hi (by
      have hle := hw.lvl_le i hi; rw [hcl0] at hle; exact Nat.eq_zero_of_le_zero hle)) hne
    reason_lit_mem := fun i hi hne => absurd (hw.level0_rsn_none i hi (by
      have hle := hw.lvl_le i hi; rw [hcl0] at hle; exact Nat.eq_zero_of_le_zero hle)) hne }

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
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal_lt]
      exact binOnlyWatchesInv_to_mode hbin
    reason_inv := fun i hi hne => absurd (hw.level0_rsn_none i hi (by
      have := hw.lvl_le i hi
      change (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        h.cur_level.toNat at this
      rw [hcl0] at this; exact Nat.eq_zero_of_le_zero this)) hne
    reason_lit_mem := fun i hi hne => absurd (hw.level0_rsn_none i hi (by
      have := hw.lvl_le i hi
      change (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        h.cur_level.toNat at this
      rw [hcl0] at this; exact Nat.eq_zero_of_le_zero this)) hne }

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
    rcases hri.2.2 _ hmem with heq | ⟨m, hm, hmeq, _⟩
    · have := hw.trail_vars_nodup b a hb ha (by rw [heq]); omega
    · have := hw.trail_vars_nodup m b (by omega) hb (by rw [hmeq, nat_xor1_div2]); omega
  rcases Nat.lt_trichotomy i1 i2 with hlt | rfl | hgt
  · exact False.elim (hgo i1 i2 hi1 hi2 hlt hr1 hr2)
  · rfl
  · exact False.elim (hgo i2 i1 hi2 hi1 hgt hr2 hr1)

/-- Compacted arena prefix invariant at length `dst`. -/
public structure CompactPrefixOk (F_cur : List (List Nat)) (cv dst : Nat)
    (ar : List (BitVec 32)) : Prop where
  arena : ArenaClausesInv F_cur cv dst ar
  no_shrk_garb : ∀ r ∈ arenaClauseRefs ar dst,
    (arenaHdr ar r &&& 0x00800000#32) = 0#32 ∧ arenaClauseGarb ar r = false
  nodup : ArenaVarsNodup dst ar
  srch_ok : Arena.arenaLargeSrchOk (arenaClauseRefs ar dst) ar

public theorem compactPrefix_zero {F_cur : List (List Nat)} {cv : Nat}
    {ar : List (BitVec 32)} : CompactPrefixOk F_cur cv 0 ar :=
  have hrefs : arenaClauseRefs ar 0 = [] := by simp [arenaClauseRefs, arenaScanRefs]
  ⟨arenaClausesInv_zero, fun _ hr => by simp [hrefs] at hr,
    fun _ hr => by simp [hrefs] at hr, fun _ hr => by simp [hrefs] at hr⟩

public theorem compactPrefix_of_prefix_agree {F_cur : List (List Nat)} {cv dst : Nat}
    {ar ar' : List (BitVec 32)} (hcmp : CompactPrefixOk F_cur cv dst ar)
    (har : dst ≤ ar.length) (har' : dst ≤ ar'.length) (hpre : ∀ i < dst, ar'[i]? = ar[i]?) :
    CompactPrefixOk F_cur cv dst ar' ∧
    arenaClauseRefs ar' dst = arenaClauseRefs ar dst ∧
    ∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := by
  have hnxt : ∀ r ∈ arenaClauseRefs ar dst, arenaNextOff ar' dst r = arenaNextOff ar dst r :=
    fun r hr => by
      have hwf := hcmp.arena.refs_wf r hr
      exact arenaNextOff_congr_block (hpre r (by omega)) (hpre (r + 2) (by omega))
        fun k hk1 hk2 => hpre k (Nat.lt_of_lt_of_le hk2 hwf.2.2.2.1)
  have hrefs : arenaClauseRefs ar' dst = arenaClauseRefs ar dst := arenaClauseRefs_congr hnxt
  have ha' := arenaClausesInv_of_prefix_agree hcmp.arena har har' hpre
  have hcl : ∀ r ∈ arenaClauseRefs ar dst,
      arenaHdr ar' r = arenaHdr ar r ∧ arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := fun r hr => by
    have hwf := hcmp.arena.refs_wf r hr
    have h0 := hpre r (by omega)
    have h2 := hpre (r + 2) (by omega)
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by unfold arenaClauseSize; rw [h2]
    refine ⟨by unfold arenaHdr; rw [h0], by unfold arenaClauseGarb arenaHdr; rw [h0],
      arenaClauseLits_eq_of_hold (by unfold arenaClauseSize at hwf ⊢; omega)
        (by unfold arenaClauseSize at hwf hsz ⊢; rw [hsz]; omega) hsz
        fun j hj => hpre (r + 3 + j) (by omega)⟩
  refine ⟨⟨ha', fun r hr => ?_, fun r hr hng => ?_, fun r hr hng => ?_⟩, hrefs,
    fun r hr => (hcl r hr).2⟩
  · rw [hrefs] at hr; rw [(hcl r hr).1, (hcl r hr).2.1]; exact hcmp.no_shrk_garb r hr
  · rw [hrefs] at hr; rw [(hcl r hr).2.1] at hng; rw [(hcl r hr).2.2]; exact hcmp.nodup r hr hng
  · rw [hrefs] at hr
    have hwf := hcmp.arena.refs_wf r hr
    have hgb_eq : arenaClauseGarb ar' r = arenaClauseGarb ar r := (hcl r hr).2.1
    have hgb0 : arenaClauseGarb ar r = false := by
      rw [← hgb_eq]; unfold arenaClauseGarb arenaHdr; exact hng
    have hs := hcmp.srch_ok r hr (by simpa [arenaClauseGarb, arenaHdr] using hgb0)
    simpa [hpre r (by omega), hpre (r + 1) (by omega), hpre (r + 2) (by omega)] using hs

public theorem compactPrefix_refs_lt {F_cur : List (List Nat)} {cv p alen : Nat}
    {ar : List (BitVec 32)} (hcmp : CompactPrefixOk F_cur cv p ar) (hle : p ≤ alen) :
    ∀ r ∈ arenaClauseRefs ar alen, r < p → r ∈ arenaClauseRefs ar p := by
  intro r hr hrlt
  have hp_pos : 0 < p := by omega
  have hp3 : 3 ≤ p := hcmp.arena.len_ok.elim (fun h0 => by omega) id
  have hnext := arenaNextOff_extend hcmp.arena hle (fun _ _ => rfl)
  have go : ∀ fuel pos, p - pos ≤ fuel → pos ≤ p →
      (pos = p ∨ (pos + 3 ≤ p ∧ pos ∈ arenaClauseRefs ar p)) →
      arenaScanRefs ar alen pos (fuel + (alen - p)) =
        arenaScanRefs ar p pos fuel ++ arenaScanRefs ar alen p (alen - p) := by
    intro fuel
    induction fuel with
    | zero =>
      intro pos _ _ hpos
      rcases hpos with rfl | ⟨_, _⟩
      · simp [arenaScanRefs]
      · omega
    | succ f ih =>
      intro pos hf hle_p hpos
      rcases hpos with rfl | ⟨hp3_p, hmem⟩
      · have h0 : arenaScanRefs ar pos pos (f + 1) = [] := by
          unfold arenaScanRefs; simp [show ¬ (pos + 3 ≤ pos) by omega]
        rw [h0, List.nil_append]
        have h1 := arenaScanRefs_fuel_ge (ar := ar) (alen := alen) (pos := pos)
          (f1 := alen - pos) (f2 := f + 1 + (alen - pos)) (Nat.le_refl _) (by omega)
        have h2 := arenaScanRefs_fuel_ge (ar := ar) (alen := alen) (pos := pos)
          (f1 := alen - pos) (f2 := alen - pos) (Nat.le_refl _) (Nat.le_refl _)
        exact h1.symm.trans h2
      · have hp_al : pos + 3 ≤ alen := by omega
        have hloc := hnext pos hmem
        have hwf := hcmp.arena.refs_wf pos hmem
        have hplus : f + 1 + (alen - p) = (f + (alen - p)) + 1 := by omega
        have hL : arenaScanRefs ar alen pos (f + 1 + (alen - p)) =
            pos :: arenaScanRefs ar alen (arenaNextOff ar p pos) (f + (alen - p)) := by
          rw [hplus, arenaScanRefs.eq_2]; simp only [hp_al, ↓reduceIte, hloc]
        have hR : arenaScanRefs ar p pos (f + 1) =
            pos :: arenaScanRefs ar p (arenaNextOff ar p pos) f := by
          rw [arenaScanRefs.eq_2]; simp only [hp3_p, ↓reduceIte]
        rw [hL, hR, List.cons_append]
        congr 1
        have hgt := (arenaNextOff_bounds (ar := ar) hp3_p).1
        refine ih (arenaNextOff ar p pos) (by omega) hwf.2.2.2.1 ?_
        rcases arenaClauseRefs_next_mem hcmp.arena hmem with he | hm
        · exact Or.inl he
        · exact Or.inr ⟨(hcmp.arena.refs_wf _ hm).1, hm⟩
  have h0_mem : 0 ∈ arenaClauseRefs ar p := arenaClauseRefs_zero_mem hcmp.arena (by omega)
  have hsp := go p 0 (Nat.le_refl _) (Nat.zero_le _) (Or.inr ⟨by omega, h0_mem⟩)
  unfold arenaClauseRefs at hr ⊢
  rw [arenaScanRefs_fuel_ge (ar := ar) (alen := alen) (pos := 0) (f1 := alen)
    (f2 := p + (alen - p)) (Nat.le_refl _) (by omega), hsp, List.mem_append] at hr
  exact hr.elim id fun hr_tail => False.elim (by
    have := (arenaScanRefs_mem_bounds hr_tail).1; omega)

public theorem compactPrefix_append_block {F_cur : List (List Nat)} {cv dst new_sz : Nat}
    {ar ar' : List (BitVec 32)} (hcmp : CompactPrefixOk F_cur cv dst ar) (hge3 : 3 ≤ new_sz)
    (hlen : dst ≤ ar.length) (hlen' : dst + 3 + new_sz ≤ ar'.length)
    (hhold : ∀ i < dst, ar'[i]? = ar[i]?)
    (hnoshrk : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hnogarb : (ar'[dst]?.getD 0#32 &&& 0x00080000#32) = 0#32)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = new_sz)
    (hlits_lt : ∀ j < new_sz, (ar'[dst + 3 + j]?.getD 0#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((ar'.drop (dst + 3)).take new_sz).map BitVec.toNat)))
    (hnodup_new : ((((ar'.drop (dst + 3)).take new_sz).map BitVec.toNat).map (· / 2)).Nodup)
    (hsrch_new : 2 ≤ (ar'[dst + 1]?.getD 0#32).toNat ∧
      (ar'[dst + 1]?.getD 0#32).toNat < new_sz) :
    arenaClauseRefs ar' (dst + 3 + new_sz) = arenaClauseRefs ar dst ++ [dst] ∧
    CompactPrefixOk F_cur cv (dst + 3 + new_sz) ar' ∧
    (∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r) := by
  have hnxt_hold := arenaNextOff_extend hcmp.arena (alen2 := dst + 3 + new_sz) (by omega) hhold
  have hrefs := arenaClauseRefs_append hcmp.arena hge3 hhold hnoshrk hsz
  have hold_cl : ∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := fun r hr => by
    have hwf := hcmp.arena.refs_wf r hr
    have hszr : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hhold (r + 2) (by omega)]
    refine ⟨hszr, by unfold arenaClauseGarb arenaHdr; rw [hhold r (by omega)],
      arenaClauseLits_eq_of_hold (by unfold arenaClauseSize at hwf ⊢; omega)
        (by unfold arenaClauseSize at hwf hszr ⊢; rw [hszr]; omega) hszr
        fun j hj => hhold (r + 3 + j) (by omega)⟩
  have hno_new : ∀ r ∈ arenaClauseRefs ar' (dst + 3 + new_sz),
      (arenaHdr ar' r &&& 0x00800000#32) = 0#32 ∧ arenaClauseGarb ar' r = false := by
    intro r hr; rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · have h0 := hhold r (by have := (hcmp.arena.refs_wf r hr).1; omega)
      have ho := hcmp.no_shrk_garb r hr
      exact ⟨by unfold arenaHdr; rw [h0]; exact ho.1,
        by unfold arenaClauseGarb arenaHdr; rw [h0]; exact ho.2⟩
    · exact ⟨hnoshrk, by unfold arenaClauseGarb arenaHdr; simp [hnogarb]⟩
  have hnew_lits_eq : arenaClauseLits ar' dst =
      ((ar'.drop (dst + 3)).take new_sz).map BitVec.toNat := by
    unfold arenaClauseLits; rw [show arenaClauseSize ar' dst = new_sz from hsz]
  have ha' : ArenaClausesInv F_cur cv (dst + 3 + new_sz) ar' := by
    refine ⟨Or.inr (by omega), ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | h_eq
      · have hwf := hcmp.arena.refs_wf r hr
        rw [hnxt_hold r hr, (hold_cl r hr).1]
        exact ⟨by omega, hwf.2.1, hwf.2.2.1, by omega,
          Or.inr (by rcases hwf.2.2.2.2 with he | h3 <;> omega)⟩
      · subst r
        have hnxt_d : arenaNextOff ar' (dst + 3 + new_sz) dst = dst + 3 + new_sz := by
          unfold arenaNextOff
          simp [show ¬ (dst + 3 > dst + 3 + new_sz) by omega, hsz, hnoshrk]
        rw [hnxt_d, show arenaClauseSize ar' dst = new_sz from hsz]
        exact ⟨by omega, hge3, by omega, by omega, Or.inl rfl⟩
    · intro r hr hsh; exact absurd (hno_new r hr).1 hsh
    · intro r hr hng l hl; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | h_eq
      · rw [(hold_cl r hr).2.1] at hng; rw [(hold_cl r hr).2.2] at hl
        exact hcmp.arena.lits_lt r hr hng l hl
      · subst r; rw [hnew_lits_eq] at hl
        have hbd : dst + 3 + arenaClauseSize ar' dst ≤ ar'.length := by
          rw [show arenaClauseSize ar' dst = new_sz from hsz]; exact hlen'
        rw [← hnew_lits_eq, arenaClauseLits_mem_iff hbd] at hl
        obtain ⟨j, hj, rfl⟩ := hl
        rw [show arenaClauseSize ar' dst = new_sz from hsz] at hj
        exact hlits_lt j hj
    · intro r hr hng; rw [hrefs, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | h_eq
      · rw [(hold_cl r hr).2.1] at hng; rw [(hold_cl r hr).2.2]; exact hcmp.arena.entails r hr hng
      · subst r; rw [hnew_lits_eq]; exact hent
  refine ⟨hrefs, ⟨ha', hno_new, fun r hr _ => ?_, fun r hr _ => ?_⟩, hold_cl⟩
  · rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | h_eq
    · rw [(hold_cl r hr).2.2]; exact hcmp.nodup r hr (hcmp.no_shrk_garb r hr).2
    · subst r; rw [hnew_lits_eq]; exact hnodup_new
  · rw [hrefs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | h_eq
    · have hwf := hcmp.arena.refs_wf r hr
      have hs := hcmp.srch_ok r hr (by
        simpa [arenaClauseGarb, arenaHdr] using (hcmp.no_shrk_garb r hr).2)
      simpa [hhold r (by omega), hhold (r + 1) (by omega), hhold (r + 2) (by omega)] using hs
    · subst r
      exact ⟨hsrch_new.1, by simpa [hsz] using hsrch_new.2⟩

public theorem compactPrefix_set_hdr_at_ref {F_cur : List (List Nat)} {cv cp dst : Nat}
    {ar : List (BitVec 32)} {newHdr : BitVec 32} (hcmp : CompactPrefixOk F_cur cv dst ar)
    (hdst_le : dst ≤ ar.length) (hcp_mem : cp ∈ arenaClauseRefs ar dst)
    (hsh : (newHdr &&& 0x00800000#32) = 0#32)
    (hgb : (newHdr &&& 0x00080000#32) = 0#32) :
    let ar' := ar.set cp newHdr
    CompactPrefixOk F_cur cv dst ar' ∧
    arenaClauseRefs ar' dst = arenaClauseRefs ar dst ∧
    (∀ r ∈ arenaClauseRefs ar dst,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = false ∧
      arenaClauseLits ar' r = arenaClauseLits ar r) := by
  intro ar'
  have hwf_cp := hcmp.arena.refs_wf cp hcp_mem
  have hcp_lt : cp < ar.length := by omega
  have hsh0_cp : (ar[cp]?.getD 0#32 &&& 0x00800000#32) = 0#32 :=
    (hcmp.no_shrk_garb cp hcp_mem).1
  have hnxt : ∀ r ∈ arenaClauseRefs ar dst, arenaNextOff ar' dst r = arenaNextOff ar dst r :=
    fun r hr => by
      by_cases hrc : r = cp
      · subst r
        have h0 : (ar'[cp]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
          simp [ar', List.getElem?_set_self hcp_lt, hsh]
        have h2 : ar'[cp + 2]? = ar[cp + 2]? := List.getElem?_set_ne (by omega)
        unfold arenaNextOff
        simp [show ¬ (cp + 3 > dst) by omega, h2,
          show ¬ (cp + 3 + (ar[cp + 2]?.getD 0#32).toNat > dst) by
            unfold arenaClauseSize at hwf_cp; omega,
          h0, hsh0_cp]
      · have hwf := hcmp.arena.refs_wf r hr
        rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have hdisj := arenaScanRefs_disjoint hr hcp_mem hlt
          exact arenaNextOff_congr_block (List.getElem?_set_ne (by omega))
            (List.getElem?_set_ne (by omega)) (fun i _ hi2 => List.getElem?_set_ne (by omega))
        · have hdisj := arenaScanRefs_disjoint hcp_mem hr hgt
          have hnx_cp : arenaNextOff ar dst cp = cp + 3 + (ar[cp + 2]?.getD 0#32).toNat := by
            unfold arenaNextOff
            simp [show ¬ (cp + 3 > dst) by omega,
              show ¬ (cp + 3 + (ar[cp + 2]?.getD 0#32).toNat > dst) by
                unfold arenaClauseSize at hwf_cp; omega,
              hsh0_cp]
          rw [hnx_cp] at hdisj
          exact arenaNextOff_congr_block (List.getElem?_set_ne (by omega))
            (List.getElem?_set_ne (by omega)) (fun i _ hi2 => List.getElem?_set_ne (by omega))
  have hrefs : arenaClauseRefs ar' dst = arenaClauseRefs ar dst := arenaClauseRefs_congr hnxt
  have hcl : ∀ r ∈ arenaClauseRefs ar dst,
      (arenaHdr ar' r &&& 0x00800000#32) = 0#32 ∧
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = false ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := fun r hr => by
    have hwf := hcmp.arena.refs_wf r hr
    have hdisj_off : ∀ off, (off = r + 2 ∨ ∃ j < arenaClauseSize ar r, off = r + 3 + j) →
        off ≠ cp := by
      intro off hoff heq
      by_cases hrc : r = cp
      · subst r; rcases hoff with rfl | ⟨j, _, rfl⟩ <;> omega
      · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaScanRefs_disjoint hr hcp_mem hlt
          unfold arenaClauseSize at hwf hoff
          rcases hoff with rfl | ⟨j, _, rfl⟩ <;> omega
        · have := arenaScanRefs_disjoint hcp_mem hr hgt
          have h3_cp : cp + 3 ≤ arenaNextOff ar dst cp :=
            (arenaNextOff_bounds (ar := ar) (alen := dst) (cref := cp) hwf_cp.1).1
          rcases hoff with rfl | ⟨j, _, rfl⟩ <;> omega
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize
      rw [List.getElem?_set_ne (Ne.symm (hdisj_off (r + 2) (Or.inl rfl)))]
    have hlits : arenaClauseLits ar' r = arenaClauseLits ar r :=
      arenaClauseLits_eq_of_hold (by unfold arenaClauseSize at hwf ⊢; omega)
        (by unfold arenaClauseSize at hwf hsz ⊢; simp [ar', hsz]; omega) hsz
        fun j hj => List.getElem?_set_ne (Ne.symm (hdisj_off (r + 3 + j) (Or.inr ⟨j, hj, rfl⟩)))
    by_cases hrc : r = cp
    · subst r
      refine ⟨by unfold arenaHdr; simp [ar', List.getElem?_set_self hcp_lt, hsh], hsz,
        by unfold arenaClauseGarb arenaHdr; simp [ar', List.getElem?_set_self hcp_lt, hgb], hlits⟩
    · have h0 : arenaHdr ar' r = arenaHdr ar r := by
        unfold arenaHdr; rw [List.getElem?_set_ne (Ne.symm hrc)]
      exact ⟨by rw [h0]; exact (hcmp.no_shrk_garb r hr).1, hsz,
        by unfold arenaClauseGarb; rw [h0]; exact (hcmp.no_shrk_garb r hr).2, hlits⟩
  refine ⟨⟨⟨hcmp.arena.len_ok, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun r hr _ => ?_⟩, hrefs,
    fun r hr => (hcl r hr).2⟩
  · intro r hr; rw [hrefs] at hr; have hwf := hcmp.arena.refs_wf r hr
    rw [hnxt r hr, (hcl r hr).2.1]; exact hwf
  · intro r hr hsh'; rw [hrefs] at hr; exact absurd (hcl r hr).1 hsh'
  · intro r hr hng l hl; rw [hrefs] at hr
    rw [(hcl r hr).2.2.2] at hl
    exact hcmp.arena.lits_lt r hr (hcmp.no_shrk_garb r hr).2 l hl
  · intro r hr hng; rw [hrefs] at hr
    rw [(hcl r hr).2.2.2]
    exact hcmp.arena.entails r hr (hcmp.no_shrk_garb r hr).2
  · intro r hr; rw [hrefs] at hr; exact ⟨(hcl r hr).1, (hcl r hr).2.2.1⟩
  · intro r hr hng; rw [hrefs] at hr; rw [(hcl r hr).2.2.2]
    exact hcmp.nodup r hr (hcmp.no_shrk_garb r hr).2
  · rw [hrefs] at hr
    have hwf := hcmp.arena.refs_wf r hr
    have hs := hcmp.srch_ok r hr
      (by simpa [arenaClauseGarb, arenaHdr] using (hcmp.no_shrk_garb r hr).2)
    have h1 : ar'[r + 1]? = ar[r + 1]? := List.getElem?_set_ne (by
      intro heq
      by_cases hrc : r = cp
      · omega
      · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaScanRefs_disjoint hr hcp_mem hlt; omega
        · have := arenaScanRefs_disjoint hcp_mem hr hgt
          have h3_cp := (arenaNextOff_bounds (ar := ar) (alen := dst) (cref := cp) hwf_cp.1).1
          omega)
    have h2 : (ar'[r + 2]?.getD 0#32).toNat = (ar[r + 2]?.getD 0#32).toNat := by
      simpa [arenaClauseSize] using (hcl r hr).2.1
    simpa [h1, h2] using hs

public theorem bv32_mask_00880000_props (x : BitVec 32)
    (h : (x &&& 0x00880000#32) = 0#32) :
    (x &&& 0x00800000#32) = 0#32 ∧ (x &&& 0x00080000#32) = 0#32 := by
  have h1 : (x &&& (0x00880000#32 &&& 0x00800000#32)) = 0#32 := by
    rw [← BitVec.and_assoc, h, BitVec.zero_and]
  have h2 : (x &&& (0x00880000#32 &&& 0x00080000#32)) = 0#32 := by
    rw [← BitVec.and_assoc, h, BitVec.zero_and]
  exact ⟨by rwa [show (0x00880000#32 &&& 0x00800000#32) = 0x00800000#32 from rfl] at h1,
    by rwa [show (0x00880000#32 &&& 0x00080000#32) = 0x00080000#32 from rfl] at h2⟩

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
      rename_i lo'
      rw [arenaScanRefs.eq_2, ite_eq_right (fun h => absurd h (by omega))] at hr
      contradiction
  | @step p hi rw h3 hfl hsz hfit htl ih =>
    intro fuel hf r hr
    cases fuel with
    | zero => omega
    | succ f =>
      have hsh : (ar[p]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
        have h1 : (ar[p]?.getD 0#32 &&& (0x00880000#32 &&& 0x00800000#32)) = 0#32 := by
          rw [← BitVec.and_assoc, hfl, BitVec.zero_and]
        rwa [show (0x00880000#32 &&& 0x00800000#32) = 0x00800000#32 from rfl] at h1
      have hnx : arenaNextOff ar hi p = p + 3 + (ar[p + 2]?.getD 0#32).toNat := by
        unfold arenaNextOff
        simp [show ¬ (p + 3 > hi) by omega, show ¬ (p + 3 + (ar[p + 2]?.getD 0#32).toNat > hi) by
          omega, hsh]
      rw [arenaScanRefs.eq_2] at hr
      simp only [h3, ↓reduceIte, hnx, List.mem_cons] at hr
      rcases hr with rfl | hrest
      · exact .head h3 hfl hsz hfit
      · exact .tail h3 hfl hsz hfit (ih f (by omega) r hrest)

private theorem scanRefs_split_at' {ar : List (BitVec 32)} {alen fp : Nat} (hfp : fp ≤ alen) :
    ∀ fuel pos, fp - pos ≤ fuel →
      (pos = fp ∨ (pos + 3 ≤ fp ∧
        (∀ r ∈ arenaScanRefs ar fp pos fuel,
          arenaNextOff ar alen r = arenaNextOff ar fp r ∧
          (arenaNextOff ar fp r = fp ∨ arenaNextOff ar fp r + 3 ≤ fp)))) →
      arenaScanRefs ar alen pos (fuel + (alen - fp)) =
        arenaScanRefs ar fp pos fuel ++ arenaScanRefs ar alen fp (alen - fp) := by
  intro fuel; induction fuel with
  | zero =>
    intro pos _ hpos; rcases hpos with rfl | ⟨_, _⟩
    · simp [arenaScanRefs]
    · omega
  | succ f ih =>
    intro pos hf hpos; rcases hpos with rfl | ⟨hle, hstep⟩
    · have h0 : arenaScanRefs ar pos pos (f + 1) = [] := by
        rw [arenaScanRefs.eq_2]; simp [show ¬ (pos + 3 ≤ pos) by omega]
      rw [h0, List.nil_append]
      exact (arenaScanRefs_fuel_ge (ar := ar) (alen := alen) (pos := pos)
        (f1 := alen - pos) (f2 := f + 1 + (alen - pos)) (Nat.le_refl _) (by omega)).symm
    · have hp_al : pos + 3 ≤ alen := by omega
      have hmem : pos ∈ arenaScanRefs ar fp pos (f + 1) := by
        rw [arenaScanRefs.eq_2]; simp [hle]
      have hloc := hstep pos hmem
      have hb := arenaNextOff_bounds (ar := ar) (alen := fp) (cref := pos) hle
      have hL : arenaScanRefs ar alen pos (f + 1 + (alen - fp)) =
          pos :: arenaScanRefs ar alen (arenaNextOff ar fp pos) (f + (alen - fp)) := by
        rw [show f + 1 + (alen - fp) = (f + (alen - fp)) + 1 by omega, arenaScanRefs.eq_2]
        simp [hp_al, hloc.1]
      have hR : arenaScanRefs ar fp pos (f + 1) =
          pos :: arenaScanRefs ar fp (arenaNextOff ar fp pos) f := by
        rw [arenaScanRefs.eq_2]; simp [hle]
      rw [hL, hR, List.cons_append]; congr 1
      refine ih (arenaNextOff ar fp pos) (by omega) ?_
      rcases hloc.2 with heq | h3
      · exact Or.inl heq
      · exact Or.inr ⟨h3, fun r hr => hstep r (by rw [hR, List.mem_cons]; exact Or.inr hr)⟩

public theorem moveRangeChain_partition_refs {F_cur : List (List Nat)} {cv fr dst rw : Nat}
    {ar : List (BitVec 32)} (ha_fr : ArenaClausesInv F_cur cv fr ar)
    (hmv : MoveRangeChain ar fr dst rw) :
    ∀ r ∈ arenaClauseRefs ar dst,
      (r < fr ∧ r ∈ arenaClauseRefs ar fr) ∨ (fr ≤ r ∧ RefInChain ar fr dst r) := by
  have hfr_le : fr ≤ dst := (moveRangeChain_le hmv).1
  have hsplit : arenaClauseRefs ar dst =
      arenaClauseRefs ar fr ++ arenaScanRefs ar dst fr (dst - fr) := by
    unfold arenaClauseRefs
    rw [arenaScanRefs_fuel_ge (ar := ar) (alen := dst) (pos := 0) (f1 := dst)
      (f2 := fr + (dst - fr)) (Nat.le_refl _) (by omega)]
    exact scanRefs_split_at' hfr_le fr 0 (Nat.le_refl fr)
      (match ha_fr.len_ok with
      | Or.inl h0 => Or.inl h0.symm
      | Or.inr h3 => Or.inr ⟨h3, fun q hq => by
        have hwf := ha_fr.refs_wf q hq
        have hnx := arenaNextOff_extend ha_fr hfr_le (fun _ _ => rfl) q hq
        exact ⟨hnx, hwf.2.2.2.2⟩⟩)
  intro r hr; rw [hsplit, List.mem_append] at hr
  rcases hr with hr1 | hr2
  · exact Or.inl ⟨by have := (ha_fr.refs_wf r hr1).1; omega, hr1⟩
  · have hch := moveRangeChain_scanRefs hmv (dst - fr) (Nat.le_refl _) r hr2
    exact Or.inr ⟨(refInChain_bounds hch).1, hch⟩

public theorem compactPrefix_extend_move_chain {F_cur : List (List Nat)}
    {cv fr dst rw : Nat} {arE arM : List (BitVec 32)}
    (hcmpE : CompactPrefixOk F_cur cv dst arE)
    (hcmpM_fr : CompactPrefixOk F_cur cv fr arM)
    (harE_len : dst ≤ arE.length) (harM_len : dst ≤ arM.length)
    (hmv : MoveRangeChain arM fr dst rw)
    (hmap : ∀ r, RefInChain arM fr dst r →
      ∃ src ∈ arenaClauseRefs arE dst, arenaClauseGarb arE src = false ∧
        (arM[r + 1]? = some 2#32 ∨ arM[r + 1]? = arE[src + 1]?) ∧
        (arM[r + 2]?.getD 0#32).toNat = (arE[src + 2]?.getD 0#32).toNat ∧
        ∀ j < (arE[src + 2]?.getD 0#32).toNat, arM[r + 3 + j]? = arE[src + 3 + j]?) :
    CompactPrefixOk F_cur cv dst arM ∧
    (∀ r, RefInChain arM fr dst r →
      r ∈ arenaClauseRefs arM dst ∧ arenaClauseGarb arM r = false ∧
      ∃ src ∈ arenaClauseRefs arE dst, arenaClauseLits arM r = arenaClauseLits arE src) := by
  induction hmv with
  | empty =>
    exact ⟨hcmpM_fr, fun _ hr => by exfalso; have := refInChain_bounds hr; omega⟩
  | @step p hi rw h3 hfl hsz hfit htl ih =>
    have hfl_bits := bv32_mask_00880000_props _ hfl
    obtain ⟨src, hsrc_mem, hsrc_ng, hsrch_p1, hsz_src, hlits_src⟩ :=
      hmap p (.head h3 hfl hsz hfit)
    have hbdE := hcmpE.arena.refs_wf src hsrc_mem
    have hlits_eq : arenaClauseLits arM p = arenaClauseLits arE src := by
      unfold arenaClauseLits
      rw [show arenaClauseSize arM p = (arM[p + 2]?.getD 0#32).toNat from rfl,
        show arenaClauseSize arE src = (arE[src + 2]?.getD 0#32).toNat from rfl, hsz_src]
      congr 1; apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]
        rw [Nat.min_eq_left (by omega),
          Nat.min_eq_left (by unfold arenaClauseSize at hbdE; omega)]
      · intro j hj1 _; have hj : j < (arE[src + 2]?.getD 0#32).toNat := by
          simp only [List.length_take, List.length_drop] at hj1
          exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
        simp only [List.getElem_take, List.getElem_drop]
        have h1 := hlits_src j hj
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by unfold arenaClauseSize at hbdE; omega)] at h1
        exact Option.some.inj h1
    have hdrop_eq : ((arM.drop (p + 3)).take (arM[p + 2]?.getD 0#32).toNat).map BitVec.toNat =
        arenaClauseLits arE src := by
      rw [← hlits_eq]; rfl
    have hsrch_new : 2 ≤ (arM[p + 1]?.getD 0#32).toNat ∧
        (arM[p + 1]?.getD 0#32).toNat < (arM[p + 2]?.getD 0#32).toNat := by
      rcases hsrch_p1 with h2 | heq
      · simp only [h2, Option.getD_some]
        rw [show (2#32 : BitVec 32).toNat = 2 from rfl]
        exact ⟨Nat.le_refl 2, by omega⟩
      · have hsE := hcmpE.srch_ok src hsrc_mem
          (by simpa [arenaClauseGarb, arenaHdr] using hsrc_ng)
        rw [heq]
        exact ⟨hsE.1, by simpa [hsz_src] using hsE.2⟩
    have hcmpM_nxt := compactPrefix_append_block hcmpM_fr hsz (by omega) (by omega)
      (fun _ _ => rfl) hfl_bits.1 hfl_bits.2 rfl
      (fun j hj => by
        rw [hlits_src j (by omega)]
        apply hcmpE.arena.lits_lt src hsrc_mem hsrc_ng
        unfold arenaClauseLits
        have hszE : (arE[src + 2]?.getD 0#32).toNat = arenaClauseSize arE src := rfl
        have hltE : src + 3 + j < arE.length := by unfold arenaClauseSize at hbdE; omega
        rw [List.mem_map]
        refine ⟨arE[src + 3 + j]'hltE, ?_, by rw [List.getElem?_eq_getElem hltE, Option.getD_some]⟩
        rw [List.mem_take_iff_getElem]
        exact ⟨j, by simp only [List.length_drop]; omega, by simp⟩)
      (by rw [hdrop_eq]; exact hcmpE.arena.entails src hsrc_mem hsrc_ng)
      (by rw [hdrop_eq]; exact hcmpE.nodup src hsrc_mem hsrc_ng)
      hsrch_new
    obtain ⟨hcmp_hi, hch_hi⟩ := ih hcmpE hcmpM_nxt.2.1 harE_len harM_len
      (fun r hr => hmap r (.tail h3 hfl hsz hfit hr))
    refine ⟨hcmp_hi, fun r hr => ?_⟩
    cases hr with
    | head =>
      have hp_mem : p ∈ arenaClauseRefs arM hi :=
        (arenaClauseRefs_mono_prefix hfit hcmpM_nxt.2.1.arena p
          (by rw [hcmpM_nxt.1, List.mem_append, List.mem_singleton]; exact Or.inr rfl)).1
      exact ⟨hp_mem, by unfold arenaClauseGarb arenaHdr; simp [hfl_bits.2],
        src, hsrc_mem, hlits_eq⟩
    | tail _ _ _ _ hr' => exact hch_hi r hr'

public theorem lastLearnedWf_of_all_sentinel {alen : Nat} {ar ll : List (BitVec 32)}
    (h : ∀ j < 16, ll[j]? = some 0xFFFFFFFF#32) : LastLearnedWf alen ar ll :=
  fun i hi => Or.inl (by rw [h i (by omega), Option.getD_some])

end LeanQbe.T.Examples.Kissat.Proofs.Collect
