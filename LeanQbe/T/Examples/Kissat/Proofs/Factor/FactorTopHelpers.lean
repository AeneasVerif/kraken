/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_steps_cap
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_connect_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_down
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_try_literal
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_update_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs

/-!
# Helpers for `kissat_factor` (`Proofs.Factor.FactorTopHelpers`)

Pure `FullHdr`, `BitVec`, `ArrSet`, `FactorWitnessInv`, and touched-literal scan helpers
for `kissat_factor` (`0` `public section`, `0` `FullMem`, `0` `Src.*` / `Proof.*` imports,
`0` `*_wp` theorems).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. Header Equalities & `FactorHdrBounds` Preservation -/

public theorem factorAllHdr_self (h : FullHdr) :
    factorAllHdr h h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end
      h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last
      h.inconsistent h.oom h.bva_cnt h.q_cur_stamp h.q_search_idx h.q_search_stamp
      h.ant_sz h.res_sz = h := by
  cases h; rfl

public theorem factorFlushHdr_oom_to_tryLitHdr (h : FullHdr)
    (wl' wu' oom' : BitVec 64) :
    (factorFlushHdr h wl' wu').set_oom oom' =
      factorTryLitHdr h h.cur_vars h.arena_len h.arena_garbage wl' wu' h.trail_end
        h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last
        h.inconsistent oom' h.bva_cnt h.ant_sz h.res_sz := by
  cases h; rfl

public theorem factorTryLitHdr_set_ant_sz (h : FullHdr)
    (cv al ag wl wu te ua uf ni nb hl qf ql inc om bv asz rsz asz' : BitVec 64) :
    (factorTryLitHdr h cv al ag wl wu te ua uf ni nb hl qf ql inc om bv asz rsz).set_ant_sz
        asz' =
      factorTryLitHdr h cv al ag wl wu te ua uf ni nb hl qf ql inc om bv asz' rsz := by
  cases h; rfl

private theorem factorFlushHdr_oom_flush_to_allHdr (h : FullHdr)
    (wl1 wu1 om1 wl2 wu2 : BitVec 64) :
    factorFlushHdr ((factorFlushHdr h wl1 wu1).set_oom om1) wl2 wu2 =
      factorAllHdr h h.cur_vars h.arena_len h.arena_garbage wl2 wu2 h.trail_end
        h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last
        h.inconsistent om1 h.bva_cnt h.q_cur_stamp h.q_search_idx h.q_search_stamp
        h.ant_sz h.res_sz := by
  cases h; rfl

/-! ## 2. Pure `BitVec`, Measure & Arithmetic Helpers -/

public theorem fac_bv64_shl1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 31) :
    (x <<< 1#64).toNat = 2 * x.toNat :=
  bv64_shl1_bv_toNat (by omega)

public theorem fac_bv32_of_u64_shl1 {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    (BitVec.setWidth 32 (v <<< 1#64)).toNat = 2 * v.toNat := by
  rw [BitVec.toNat_setWidth, fac_bv64_shl1_toNat (by omega), Nat.mod_eq_of_lt (by omega)]

public theorem fac_bv32_shl1_or1 {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    (BitVec.setWidth 32 (v <<< 1#64) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem fac_bv64_pack_hi (a b : BitVec 32) :
    (((a.setWidth 64) <<< 32#64 ||| b.setWidth 64) >>> 32#64).setWidth 32 = a := by
  simpa [u64ToU32Hi, u32PairToU64] using u64ToU32Hi_u32PairToU64 b a

public theorem fac_bv64_pack_lo (a b : BitVec 32) :
    ((a.setWidth 64) <<< 32#64 ||| b.setWidth 64).setWidth 32 = b := by
  simp

@[expose] public def factorMainMeasure (mv cv hsz : Nat) : Nat :=
  (mv - cv) * (2 * mv + 1) + hsz

public theorem factorMainMeasure_lt_of_cv {mv cv cv' hsz hsz' : Nat}
    (hcv : cv < cv') (hcv' : cv' ≤ mv) (hhsz' : hsz' ≤ 2 * mv) :
    factorMainMeasure mv cv' hsz' < factorMainMeasure mv cv hsz := by
  unfold factorMainMeasure
  have h1 : mv - cv' + 1 ≤ mv - cv := by omega
  have h2 : (mv - cv' + 1) * (2 * mv + 1) ≤ (mv - cv) * (2 * mv + 1) :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

public theorem factorMainMeasure_lt_of_hsz {mv cv hsz hsz' : Nat}
    (hhsz : hsz' < hsz) :
    factorMainMeasure mv cv hsz' < factorMainMeasure mv cv hsz := by
  unfold factorMainMeasure; omega

/-! ## 3. Witness, Arena & Mark Transitions -/

public theorem level0WitnessInv_watchValsSound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs) :
    WatchLevel0ValsSound F_cur h.cur_vars.toNat vs.values where
  domain := hw.vals_domain
  false_sound l hl hf := by
    have hneg : l ^^^ 1 < 2 * h.cur_vars.toNat := by
      change Ref.litNeg l < 2 * h.cur_vars.toNat
      rw [Ref.litNeg_eq]; split <;> omega
    exact hw.vals_level0_sound _ hneg ((hw.vals_neg_iff l hl).mp hf)

private theorem fac_witnessInv_of_connect {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h1 : FullHdr} {vs vs1 : ArrVals} (hlw : Level0WitnessInv F0 F_cur h vs)
    (hcl : h1.cur_level = 0#64) (hcv : h1.cur_vars = h.cur_vars)
    (hinc : h1.inconsistent = h.inconsistent) (hal : h1.arena_len = h.arena_len)
    (hte : h1.trail_end = h.trail_end)
    (har : vs1.arena = vs.arena) (hval : vs1.values = vs.values)
    (htrl : vs1.trail = vs.trail) (hlvl : vs1.level = vs.level)
    (htpos : vs1.trail_pos = vs.trail_pos) (hrsn : vs1.reason = vs.reason)
    (hfw : FactorWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat
      vs1.arena vs1.watch_vec vs1.watch_stk) :
    FactorWitnessInv F0 F_cur h1 vs1 :=
  { cur_level_zero := hcl
    ext_sound := hcv ▸ hlw.ext_sound
    inconsistent_sound := fun hne => hlw.inconsistent_sound (hinc ▸ hne)
    arena := hcv ▸ hal ▸ har ▸ hlw.arena
    watches := hfw
    trail_lits_lt := fun i hi => by
      rw [htrl, hcv]; exact hlw.trail_lits_lt i (hte ▸ hi)
    trail_vars_nodup := fun i j hi hj => by
      rw [htrl]; exact hlw.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj)
    vals_domain := fun l hl => by
      rw [hval]; exact hlw.vals_domain l (hcv ▸ hl)
    vals_neg_iff := fun l hl => by
      rw [hval]; exact hlw.vals_neg_iff l (hcv ▸ hl)
    trail_vals_true := fun i hi => by
      rw [hval, htrl]; exact hlw.trail_vals_true i (hte ▸ hi)
    vals_lvl_zero := fun l hl => by
      rw [hlvl, hval]; exact hlw.vals_lvl_zero l (hcv ▸ hl)
    vals_level0_sound := fun l hl => by
      rw [hval]; exact hlw.vals_level0_sound l (hcv ▸ hl)
    trail_pos_inv := fun i hi => by
      rw [htpos, htrl]; exact hlw.trail_pos_inv i (hte ▸ hi)
    vals_level0_rsn_none := fun l hl => by
      rw [hrsn, hval]; exact hlw.vals_level0_rsn_none l (hcv ▸ hl)
    srch_ok := hal ▸ har ▸ hlw.srch_ok }

public theorem fac_witnessInv_of_flush_exit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    (hcl : h'.cur_level = 0#64) (hcv : h'.cur_vars = h.cur_vars)
    (hinc : h'.inconsistent = h.inconsistent) (hal : h'.arena_len = h.arena_len)
    (hte : h'.trail_end = h.trail_end) (hdm : h'.dense_mode ≠ 0#64)
    (har : vs'.arena = vs.arena) (hval : vs'.values = vs.values)
    (htrl : vs'.trail = vs.trail) (hlvl : vs'.level = vs.level)
    (htpos : vs'.trail_pos = vs.trail_pos) (hrsn : vs'.reason = vs.reason)
    (hdw : DenseWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk) :
    Level0WitnessInv F0 F_cur h' vs' :=
  have hmw : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    unfold ModeWatchesInv; rw [ite_eq_right hdm]; exact hdw
  { cur_level_zero := hcl
    ext_sound := hcv ▸ hw.ext_sound
    inconsistent_sound := fun hne => hw.inconsistent_sound (hinc ▸ hne)
    arena := hcv ▸ hal ▸ har ▸ hw.arena
    watches := hmw
    trail_lits_lt := fun i hi => by
      rw [htrl, hcv]; exact hw.trail_lits_lt i (hte ▸ hi)
    trail_vars_nodup := fun i j hi hj => by
      rw [htrl]; exact hw.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj)
    vals_domain := fun l hl => by
      rw [hval]; exact hw.vals_domain l (hcv ▸ hl)
    vals_neg_iff := fun l hl => by
      rw [hval]; exact hw.vals_neg_iff l (hcv ▸ hl)
    trail_vals_true := fun i hi => by
      rw [hval, htrl]; exact hw.trail_vals_true i (hte ▸ hi)
    vals_lvl_zero := fun l hl => by
      rw [hlvl, hval]; exact hw.vals_lvl_zero l (hcv ▸ hl)
    vals_level0_sound := fun l hl => by
      rw [hval]; exact hw.vals_level0_sound l (hcv ▸ hl)
    trail_pos_inv := fun i hi => by
      rw [htpos, htrl]; exact hw.trail_pos_inv i (hte ▸ hi)
    vals_level0_rsn_none := fun l hl => by
      rw [hrsn, hval]; exact hw.vals_level0_rsn_none l (hcv ▸ hl)
    srch_ok := hal ▸ har ▸ hw.srch_ok }

public theorem fac_witnessInv_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    (hcl : h'.cur_level = 0#64) (hcv : h'.cur_vars = h.cur_vars)
    (hinc : h'.inconsistent = h.inconsistent) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end) :
    FactorWitnessInv F0 F_cur h' vs :=
  factorWitnessInv_hdr_update hw hcl hcv hinc hal hwl hte

public theorem fac_witnessInv_arrs {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    (har : vs'.arena = vs.arena) (hval : vs'.values = vs.values)
    (htrl : vs'.trail = vs.trail) (hlvl : vs'.level = vs.level)
    (htpos : vs'.trail_pos = vs.trail_pos) (hrsn : vs'.reason = vs.reason)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk) :
    FactorWitnessInv F0 F_cur h vs' :=
  factorWitnessInv_update_watches hw hw.cur_level_zero rfl rfl rfl rfl
    har hval htrl hlvl htpos hrsn (by simpa [har, hwv, hws] using hw.watches)

public theorem fac_arenaClauseRefs_mono_trans {ar0 ar1 ar2 : List (BitVec 32)}
    {al0 al1 al2 : Nat}
    (h01 : ∀ r ∈ arenaClauseRefs ar0 al0, r ∈ arenaClauseRefs ar1 al1)
    (h12 : ∀ r ∈ arenaClauseRefs ar1 al1, r ∈ arenaClauseRefs ar2 al2) :
    ∀ r ∈ arenaClauseRefs ar0 al0, r ∈ arenaClauseRefs ar2 al2 :=
  fun r hr => h12 r (h01 r hr)

/-! ## 4. `ArrSet` Footprints, Carve/Merge & `ArrVals` Helpers -/

@[expose] public def facZeroArrs : List ArrayFieldTag :=
  [.wsort, .tarjan_mark, .tarjan_reach]

@[expose] public def facMainArrs : List ArrayFieldTag :=
  [.values, .flags, .repr, .tarjan_mark, .tarjan_reach]

@[expose] public def facTouchArrs : List ArrayFieldTag :=
  [.lit_mark, .arena, .work_stk2, .scratch_buf]

@[expose] public def facClearArrs : List ArrayFieldTag :=
  [.lit_mark, .work_stk2]

@[expose] public def facUpdLoopArrs : List ArrayFieldTag :=
  [.watch_vec, .repr, .tarjan_mark, .tarjan_reach, .work_stk2]

@[expose] public def facEndZeroArrs : List ArrayFieldTag :=
  [.tarjan_mark, .tarjan_reach]

@[expose] public def facStampArrs : List ArrayFieldTag :=
  [.q_next, .q_stamp]

@[expose] public def facHeapArrs : List ArrayFieldTag :=
  [.heap, .pos, .score]

public theorem facZeroArrs_sub : facZeroArrs ⊆ factorAllArrs := by decide
public theorem facZeroArrs_nodup : facZeroArrs.Nodup := by decide
public theorem facMainArrs_sub : facMainArrs ⊆ factorAllArrs := by decide
public theorem facMainArrs_nodup : facMainArrs.Nodup := by decide
public theorem facTouchArrs_sub : facTouchArrs ⊆ factorAllArrs := by decide
public theorem facTouchArrs_nodup : facTouchArrs.Nodup := by decide
public theorem facClearArrs_sub : facClearArrs ⊆ factorAllArrs := by decide
public theorem facClearArrs_nodup : facClearArrs.Nodup := by decide
public theorem facUpdLoopArrs_sub : facUpdLoopArrs ⊆ factorAllArrs := by decide
public theorem facUpdLoopArrs_nodup : facUpdLoopArrs.Nodup := by decide
public theorem facEndZeroArrs_sub : facEndZeroArrs ⊆ factorAllArrs := by decide
public theorem facEndZeroArrs_nodup : facEndZeroArrs.Nodup := by decide
public theorem facStampArrs_sub : facStampArrs ⊆ factorAllArrs := by decide
public theorem facStampArrs_nodup : facStampArrs.Nodup := by decide
public theorem facHeapArrs_sub : facHeapArrs ⊆ factorAllArrs := by decide
public theorem facHeapArrs_nodup : facHeapArrs.Nodup := by decide

public theorem fac_arrLensOk_congr {h h' : FullHdr} {arrs : List ArrayFieldTag}
    {vs vs' : ArrVals} (hcfg : h.CfgEq h') (hl : ArrLensOk h arrs vs)
    (hlen : ∀ a ∈ arrs, (vs'.get a).length = (vs.get a).length) :
    ArrLensOk h' arrs vs' := by
  intro a ha
  have hs := expectedArrLen_congr_hdr hcfg a
  change (vs'.get a).length = expectedArrLen h' a
  rw [hlen a ha, hl a ha, hs]

public theorem fac_heapUp_arr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    {hp : BitVec 64} {h : FullHdr} {fl rp tm tr : List (BitVec 32)}
    {vals8 : List (BitVec 8)} {R : Mem 64 → Prop} {m' : Mem 64} {p : BitVec 32} {bnd : Nat}
    {k : Tup Val [] → Expr Val Cont rs}
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hrp : rp.length = 2 * h.max_vars.toNat) (htm : tm.length = 2 * h.max_vars.toNat)
    (htr : tr.length = 2 * h.max_vars.toNat) (hbnd : bnd ≤ 2 * h.cur_vars.toNat)
    (hp_lt : p.toNat < bnd)
    (htm_lt : ∀ i ≤ p.toNat, (tm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vals8 ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.repr rp ⋆ array (t := i32) h.tarjan_mark tm ⋆
      array (t := i32) h.tarjan_reach tr ⋆ R) m')
    (hk : ∀ tm' tr' m'',
      tm'.length = 2 * h.max_vars.toNat → tr'.length = 2 * h.max_vars.toNat →
      (∀ i ≤ p.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals8 ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.repr rp ⋆ array (t := i32) h.tarjan_mark tm' ⋆
        array (t := i32) h.tarjan_reach tr' ⋆ R) m'' →
      wp Γ Q X (k ()) m'') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i32]) (bs := []) "kissat_factor_heap_up"
      (Arg.var h.tarjan_mark, Arg.var h.tarjan_reach, Arg.var h.repr, Arg.var p, ()) k) m' := by
  unfold dimacsBound at hmx
  apply wp_call_of_spec
  dsimp only [LeanQbe.T.vals, Arg.val]
  apply hUp
  refine ⟨2 * h.cur_vars.toNat, tm, tr, rp,
    Eq (h.At hp) ⋆ array (t := i8) h.values vals8 ⋆ array (t := i32) h.flags fl ⋆ R,
    by omega, by omega, by omega, by omega, by omega, htm_lt,
    by framecalc using hm, ?_⟩
  intro tm' tr' m'' htm' htr' hperm_lo _ hm''
  refine hk tm' tr' m'' (htm'.trans htm) (htr'.trans htr) ?_ (by framecalc using hm'')
  intro i hi
  rcases hperm_lo i hi with ⟨j, hj, hji⟩
  rw [hji]
  exact htm_lt j hj

public theorem fac_heapDown_arr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    {hp : BitVec 64} {h : FullHdr} {fl rp tm tr : List (BitVec 32)}
    {vals8 : List (BitVec 8)} {R : Mem 64 → Prop} {m' : Mem 64} {p n : BitVec 32}
    {k : Tup Val [] → Expr Val Cont rs}
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hrp : rp.length = 2 * h.max_vars.toNat) (htm : tm.length = 2 * h.max_vars.toNat)
    (htr : tr.length = 2 * h.max_vars.toNat) (hn : n.toNat ≤ 2 * h.cur_vars.toNat)
    (hp_lt : p.toNat < n.toNat)
    (htm_lt : ∀ i < n.toNat, (tm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vals8 ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.repr rp ⋆ array (t := i32) h.tarjan_mark tm ⋆
      array (t := i32) h.tarjan_reach tr ⋆ R) m')
    (hk : ∀ tm' tr' m'',
      tm'.length = 2 * h.max_vars.toNat → tr'.length = 2 * h.max_vars.toNat →
      (∀ i < n.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals8 ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.repr rp ⋆ array (t := i32) h.tarjan_mark tm' ⋆
        array (t := i32) h.tarjan_reach tr' ⋆ R) m'' →
      wp Γ Q X (k ()) m'') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i32, i32]) (bs := [])
      "kissat_factor_heap_down"
      (Arg.var h.tarjan_mark, Arg.var h.tarjan_reach, Arg.var h.repr, Arg.var p, Arg.var n, ())
      k) m' := by
  unfold dimacsBound at hmx
  apply wp_call_of_spec
  dsimp only [LeanQbe.T.vals, Arg.val]
  apply hDown
  refine ⟨2 * h.cur_vars.toNat, tm, tr, rp,
    Eq (h.At hp) ⋆ array (t := i8) h.values vals8 ⋆ array (t := i32) h.flags fl ⋆ R,
    by omega, by omega, by omega, by omega, hp_lt, hn, htm_lt,
    by framecalc using hm, ?_⟩
  intro tm' tr' m'' htm' htr' hperm_lo _ hm''
  refine hk tm' tr' m'' (htm'.trans htm) (htr'.trans htr) ?_ (by framecalc using hm'')
  intro i hi
  rcases hperm_lo i hi with ⟨j, hj, hji⟩
  rw [hji]
  exact htm_lt j hj

/-! ## 5. Touched-Literals Scan & Clear Invariants -/

@[expose] public def FactorTouchInv (cur_nl max_vars nt : Nat)
    (tmk : List (BitVec 8)) (tlits : List (BitVec 32)) : Prop :=
  tmk.length = 2 * max_vars ∧
  tlits.length = 2 * max_vars ∧
  nt ≤ cur_nl ∧
  (∀ i < nt, (tlits[i]?.getD 0#32).toNat < cur_nl) ∧
  (∀ l < 2 * max_vars, tmk[l]?.getD 0#8 ≠ 0#8 →
    ∃ i < nt, (tlits[i]?.getD 0#32).toNat = l)

public theorem factorTouchInv_init {h : FullHdr} {vs : ArrVals}
    (hlen_lm : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (hlen_ws2 : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (hlm : LmZero h vs) :
    FactorTouchInv (2 * h.cur_vars.toNat) h.max_vars.toNat 0 vs.lit_mark vs.work_stk2 :=
  ⟨hlen_lm, hlen_ws2, Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun l hl hne => absurd (hlm l hl) hne⟩

public theorem factorTouchInv_push {cur_nl max_vars nt : Nat}
    {tmk : List (BitVec 8)} {tlits : List (BitVec 32)}
    (hinv : FactorTouchInv cur_nl max_vars nt tmk tlits)
    (hle : cur_nl ≤ 2 * max_vars) {x : BitVec 32}
    (hx : x.toNat < cur_nl) (hnt : nt < cur_nl) :
    FactorTouchInv cur_nl max_vars (nt + 1)
      (tmk.set x.toNat 1#8) (tlits.set nt x) := by
  rcases hinv with ⟨hlm, hws, _, hilt, hcov⟩
  refine ⟨by simp [hlm], by simp [hws], Nat.succ_le_of_lt hnt, fun i hi => ?_, fun l hl hne => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl
    · rw [list_getElem_set_ne' tlits (by omega)]
      exact hilt i hi_lt
    · rw [list_getElem_set_self' tlits (by rw [hws]; omega)]
      exact hx
  · by_cases hlx : l = x.toNat
    · refine ⟨nt, Nat.lt_succ_self _, ?_⟩
      rw [hlx, list_getElem_set_self' tlits (by rw [hws]; omega)]
    · have hne0 : tmk[l]?.getD 0#8 ≠ 0#8 := by
        rwa [list_getElem_set_ne' tmk (Ne.symm hlx)] at hne
      obtain ⟨i, hi_lt, hi_eq⟩ := hcov l hl hne0
      refine ⟨i, Nat.lt_succ_of_lt hi_lt, ?_⟩
      rwa [list_getElem_set_ne' tlits (by omega)]

@[expose] public def FactorTouchClearInv (max_vars ui nt : Nat)
    (tmk : List (BitVec 8)) (tlits : List (BitVec 32)) : Prop :=
  tmk.length = 2 * max_vars ∧
  ui ≤ nt ∧
  (∀ i < nt, (tlits[i]?.getD 0#32).toNat < 2 * max_vars) ∧
  (∀ l < 2 * max_vars, tmk[l]?.getD 0#8 ≠ 0#8 →
    ∃ i, ui ≤ i ∧ i < nt ∧ (tlits[i]?.getD 0#32).toNat = l)

public theorem factorTouchInv_to_clear {cur_nl max_vars nt : Nat}
    {tmk : List (BitVec 8)} {tlits : List (BitVec 32)}
    (hinv : FactorTouchInv cur_nl max_vars nt tmk tlits)
    (hle : cur_nl ≤ 2 * max_vars) :
    FactorTouchClearInv max_vars 0 nt tmk tlits :=
  ⟨hinv.1, Nat.zero_le _, fun i hi => Nat.lt_of_lt_of_le (hinv.2.2.2.1 i hi) hle,
    fun l hl hne =>
      let ⟨i, hi, he⟩ := hinv.2.2.2.2 l hl hne
      ⟨i, Nat.zero_le _, hi, he⟩⟩

public theorem factorTouchClearInv_step {max_vars ui nt : Nat}
    {tmk : List (BitVec 8)} {tlits : List (BitVec 32)}
    (hinv : FactorTouchClearInv max_vars ui nt tmk tlits) (hui : ui < nt) :
    FactorTouchClearInv max_vars (ui + 1) nt
      (tmk.set (tlits[ui]?.getD 0#32).toNat 0#8) tlits := by
  rcases hinv with ⟨hlm, _, hlt, hcov⟩
  refine ⟨by simp [hlm], Nat.succ_le_of_lt hui, hlt, fun l hl hne => ?_⟩
  have hneq : l ≠ (tlits[ui]?.getD 0#32).toNat := by
    intro heq
    rw [heq, list_getElem_set_self' tmk (by rw [← heq, hlm]; exact hl)] at hne
    exact hne rfl
  have hne0 : tmk[l]?.getD 0#8 ≠ 0#8 := by
    rwa [list_getElem_set_ne' tmk hneq.symm] at hne
  obtain ⟨i, hi_ge, hi_lt, hi_eq⟩ := hcov l hl hne0
  have hine : i ≠ ui := by
    intro hiu
    subst hiu
    exact hneq hi_eq.symm
  exact ⟨i, by omega, hi_lt, hi_eq⟩

public theorem factorTouchClearInv_done {h : FullHdr} {nt : Nat}
    {vs : ArrVals} {tmk : List (BitVec 8)} {tlits : List (BitVec 32)}
    (hinv : FactorTouchClearInv h.max_vars.toNat nt nt tmk tlits)
    (heq : vs.lit_mark = tmk) : LmZero h vs := by
  intro l hl
  rw [heq]
  by_cases h0 : tmk[l]?.getD 0#8 = 0#8
  · exact h0
  · obtain ⟨i, hi_ge, hi_lt, _⟩ := hinv.2.2.2 l hl h0
    omega

/-! ## 6. `ArrVals` Reconstruction Helpers for `factorAllArrs` Subsets -/

@[expose] public def facSetConnect (vs : ArrVals)
    (fl wv rp ws wsr w1 w2 tm : List (BitVec 32)) : ArrVals :=
  { vs with
    flags := fl, watch_vec := wv, repr := rp, watch_stk := ws,
    wsort := wsr, work_stk1 := w1, work_stk2 := w2, tarjan_mark := tm }

private theorem facSetConnect_out {vs : ArrVals} {fl wv rp ws wsr w1 w2 tm} :
    ∀ a ∈ factorAllArrs, a ∉ factorConnectArrs →
      (facSetConnect vs fl wv rp ws wsr w1 w2 tm).get a = vs.get a := by
  intro a _ hna
  cases a <;> first | rfl | exact absurd (by decide : _ ∈ factorConnectArrs) hna

@[expose] public def facSetZero (vs : ArrVals)
    (ws tm tr : List (BitVec 32)) : ArrVals :=
  { vs with wsort := ws, tarjan_mark := tm, tarjan_reach := tr }

private theorem facSetZero_eq_set (vs : ArrVals) (ws tm tr : List (BitVec 32)) :
    facSetZero vs ws tm tr = ((vs.set .wsort ws).set .tarjan_mark tm).set .tarjan_reach tr := by
  cases vs; rfl

private theorem facSetZero_out {vs : ArrVals} {ws tm tr} :
    ∀ a ∈ factorAllArrs, a ∉ facZeroArrs →
      (facSetZero vs ws tm tr).get a = vs.get a := fun a _ hna => by
  rw [facSetZero_eq_set,
    ArrVals.get_set_ne_get _ (fun h : a = .tarjan_reach => hna (by subst h; decide)) tr,
    ArrVals.get_set_ne_get _ (fun h : a = .tarjan_mark => hna (by subst h; decide)) tm,
    ArrVals.get_set_ne_get _ (fun h : a = .wsort => hna (by subst h; decide)) ws]

public theorem arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hal : ArrLensOk h as vs) (a : ArrayFieldTag) (xs : List (Val a.elemTy))
    (hlen : xs.length = expectedArrLen h a) : ArrLensOk h as (vs.set a xs) := by
  intro b hb
  by_cases hba : b = a
  · subst hba; simpa only [ArrVals.get_set_self] using hlen
  · rw [ArrVals.get_set_ne vs hba xs]; exact hal b hb

private theorem facSetZero_arrLensOk {h : FullHdr} {vs : ArrVals} {ws tm tr : List (BitVec 32)}
    (hlen : ArrLensOk h factorAllArrs vs)
    (hws : ws.length = 2 * h.max_vars.toNat)
    (htm : tm.length = 2 * h.max_vars.toNat)
    (htr : tr.length = 2 * h.max_vars.toNat) :
    ArrLensOk h factorAllArrs (facSetZero vs ws tm tr) := by
  rw [facSetZero_eq_set]
  exact arrLensOk_set (arrLensOk_set (arrLensOk_set hlen .wsort ws hws) .tarjan_mark tm htm)
    .tarjan_reach tr htr

@[expose] public def facSetMain (vs : ArrVals) (fl tm tr : List (BitVec 32)) : ArrVals :=
  { vs with flags := fl, tarjan_mark := tm, tarjan_reach := tr }

private theorem facSetMain_eq_set (vs : ArrVals) (fl tm tr : List (BitVec 32)) :
    facSetMain vs fl tm tr = ((vs.set .flags fl).set .tarjan_mark tm).set .tarjan_reach tr := by
  cases vs; rfl

public theorem facSetMain_out {vs : ArrVals} {fl tm tr} :
    ∀ a ∈ factorAllArrs, a ∉ facMainArrs →
      (facSetMain vs fl tm tr).get a = vs.get a := fun a _ hna => by
  rw [facSetMain_eq_set,
    ArrVals.get_set_ne_get _ (fun h : a = .tarjan_reach => hna (by subst h; decide)) tr,
    ArrVals.get_set_ne_get _ (fun h : a = .tarjan_mark => hna (by subst h; decide)) tm,
    ArrVals.get_set_ne_get _ (fun h : a = .flags => hna (by subst h; decide)) fl]

public theorem facSetMain_arrLensOk {h : FullHdr} {vs : ArrVals}
    {fl tm tr : List (BitVec 32)} (hlen : ArrLensOk h factorAllArrs vs)
    (hfl : fl.length = h.max_vars.toNat)
    (htm : tm.length = 2 * h.max_vars.toNat)
    (htr : tr.length = 2 * h.max_vars.toNat) :
    ArrLensOk h factorAllArrs (facSetMain vs fl tm tr) := by
  rw [facSetMain_eq_set]
  exact arrLensOk_set (arrLensOk_set (arrLensOk_set hlen .flags fl hfl) .tarjan_mark tm htm)
    .tarjan_reach tr htr

@[expose] public def facSetTryLit (vs_sub vs_old : ArrVals) : ArrVals :=
  { vs_sub with tarjan_mark := vs_old.tarjan_mark, tarjan_reach := vs_old.tarjan_reach }

public theorem facSetTryLit_in {vs_sub vs_old : ArrVals} :
    ∀ a ∈ factorTryLitArrs, (facSetTryLit vs_sub vs_old).get a = vs_sub.get a := by
  intro a ha
  cases a <;> first | rfl | exact absurd ha (by decide)

public theorem facSetTryLit_out {vs_sub vs_old : ArrVals} :
    ∀ a ∈ factorAllArrs, a ∉ factorTryLitArrs →
      (facSetTryLit vs_sub vs_old).get a = vs_old.get a := by
  intro a ha hna
  cases a <;> first
    | exact absurd (by decide : _ ∈ factorTryLitArrs) hna
    | exact absurd ha (by decide)
    | rfl

public theorem facSetTryLit_arrLensOk {h h' : FullHdr} {vs_sub vs_old : ArrVals}
    (hcfg : h.CfgEq h')
    (hlen_sub : ArrLensOk h' factorTryLitArrs vs_sub)
    (hlen_old : ArrLensOk h factorAllArrs vs_old) :
    ArrLensOk h' factorAllArrs (facSetTryLit vs_sub vs_old) := by
  intro a ha
  by_cases ht : a ∈ factorTryLitArrs
  · change ((facSetTryLit vs_sub vs_old).get a).length = expectedArrLen h' a
    rw [facSetTryLit_in a ht]; exact hlen_sub a ht
  · change ((facSetTryLit vs_sub vs_old).get a).length = expectedArrLen h' a
    rw [facSetTryLit_out a ha ht, hlen_old a ha, expectedArrLen_congr_hdr hcfg a]

@[expose] public def facSetClear (vs : ArrVals)
    (lm : List (BitVec 8)) (ws2 : List (BitVec 32)) : ArrVals :=
  { vs with lit_mark := lm, work_stk2 := ws2 }

private theorem facSetClear_eq_set (vs : ArrVals)
    (lm : List (BitVec 8)) (ws2 : List (BitVec 32)) :
    facSetClear vs lm ws2 = (vs.set .lit_mark lm).set .work_stk2 ws2 := by
  cases vs; rfl

public theorem facSetClear_touch_out {vs : ArrVals} {lm ws2} :
    ∀ a ∈ factorAllArrs, a ∉ facTouchArrs →
      (facSetClear vs lm ws2).get a = vs.get a := fun a _ hna => by
  rw [facSetClear_eq_set,
    ArrVals.get_set_ne_get _ (fun h : a = .work_stk2 => hna (by subst h; decide)) ws2,
    ArrVals.get_set_ne_get _ (fun h : a = .lit_mark => hna (by subst h; decide)) lm]

public theorem facSetClear_clear_out {vs : ArrVals} {lm ws2} :
    ∀ a ∈ factorAllArrs, a ∉ facClearArrs →
      (facSetClear vs lm ws2).get a = vs.get a := fun a _ hna => by
  rw [facSetClear_eq_set,
    ArrVals.get_set_ne_get _ (fun h : a = .work_stk2 => hna (by subst h; decide)) ws2,
    ArrVals.get_set_ne_get _ (fun h : a = .lit_mark => hna (by subst h; decide)) lm]

public theorem facSetClear_arrLensOk {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {ws2 : List (BitVec 32)}
    (hlen : ArrLensOk h factorAllArrs vs)
    (hlm : lm.length = 2 * h.max_vars.toNat)
    (hws2 : ws2.length = 2 * h.max_vars.toNat) :
    ArrLensOk h factorAllArrs (facSetClear vs lm ws2) := by
  rw [facSetClear_eq_set]
  exact arrLensOk_set (arrLensOk_set hlen .lit_mark lm hlm) .work_stk2 ws2 hws2

@[expose] public def facSetUpd (vs : ArrVals) (rp tm tr : List (BitVec 32)) : ArrVals :=
  { vs with repr := rp, tarjan_mark := tm, tarjan_reach := tr }

private theorem facSetUpd_eq_set (vs : ArrVals) (rp tm tr : List (BitVec 32)) :
    facSetUpd vs rp tm tr = ((vs.set .repr rp).set .tarjan_mark tm).set .tarjan_reach tr := by
  cases vs; rfl

public theorem facSetUpd_out {vs : ArrVals} {rp tm tr} :
    ∀ a ∈ factorAllArrs, a ∉ facUpdLoopArrs →
      (facSetUpd vs rp tm tr).get a = vs.get a := fun a _ hna => by
  rw [facSetUpd_eq_set,
    ArrVals.get_set_ne_get _ (fun h : a = .tarjan_reach => hna (by subst h; decide)) tr,
    ArrVals.get_set_ne_get _ (fun h : a = .tarjan_mark => hna (by subst h; decide)) tm,
    ArrVals.get_set_ne_get _ (fun h : a = .repr => hna (by subst h; decide)) rp]

public theorem facSetUpd_arrLensOk {h : FullHdr} {vs : ArrVals}
    {rp tm tr : List (BitVec 32)} (hlen : ArrLensOk h factorAllArrs vs)
    (hrp : rp.length = 2 * h.max_vars.toNat)
    (htm : tm.length = 2 * h.max_vars.toNat)
    (htr : tr.length = 2 * h.max_vars.toNat) :
    ArrLensOk h factorAllArrs (facSetUpd vs rp tm tr) := by
  rw [facSetUpd_eq_set]
  exact arrLensOk_set (arrLensOk_set (arrLensOk_set hlen .repr rp hrp) .tarjan_mark tm htm)
    .tarjan_reach tr htr

@[expose] public def facSetTmTr (vs : ArrVals) (tm tr : List (BitVec 32)) : ArrVals :=
  { vs with tarjan_mark := tm, tarjan_reach := tr }

private theorem facSetTmTr_eq_set (vs : ArrVals) (tm tr : List (BitVec 32)) :
    facSetTmTr vs tm tr = (vs.set .tarjan_mark tm).set .tarjan_reach tr := by
  cases vs; rfl

public theorem facSetTmTr_out {vs : ArrVals} {tm tr} :
    ∀ a ∈ factorAllArrs, a ∉ facEndZeroArrs →
      (facSetTmTr vs tm tr).get a = vs.get a := fun a _ hna => by
  rw [facSetTmTr_eq_set,
    ArrVals.get_set_ne_get _ (fun h : a = .tarjan_reach => hna (by subst h; decide)) tr,
    ArrVals.get_set_ne_get _ (fun h : a = .tarjan_mark => hna (by subst h; decide)) tm]

public theorem facSetTmTr_arrLensOk {h : FullHdr} {vs : ArrVals}
    {tm tr : List (BitVec 32)} (hlen : ArrLensOk h factorAllArrs vs)
    (htm : tm.length = 2 * h.max_vars.toNat)
    (htr : tr.length = 2 * h.max_vars.toNat) :
    ArrLensOk h factorAllArrs (facSetTmTr vs tm tr) := by
  rw [facSetTmTr_eq_set]
  exact arrLensOk_set (arrLensOk_set hlen .tarjan_mark tm htm) .tarjan_reach tr htr

@[expose] public def facSetHeap (vs : ArrVals) (hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) : ArrVals :=
  { vs with heap := hp, pos := ps, score := sc }

private theorem facSetHeap_eq_set (vs : ArrVals) (hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) :
    facSetHeap vs hp ps sc = ((vs.set .heap hp).set .pos ps).set .score sc := by
  cases vs; rfl

public theorem facSetHeap_out {vs : ArrVals} {hp ps sc} :
    ∀ a ∈ factorAllArrs, a ∉ facHeapArrs →
      (facSetHeap vs hp ps sc).get a = vs.get a := fun a _ hna => by
  rw [facSetHeap_eq_set,
    ArrVals.get_set_ne_get _ (fun h : a = .score => hna (by subst h; decide)) sc,
    ArrVals.get_set_ne_get _ (fun h : a = .pos => hna (by subst h; decide)) ps,
    ArrVals.get_set_ne_get _ (fun h : a = .heap => hna (by subst h; decide)) hp]

public theorem facSetHeap_arrLensOk {h : FullHdr} {vs : ArrVals}
    {hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    (hlen : ArrLensOk h factorAllArrs vs)
    (hhp : hp.length = h.max_vars.toNat)
    (hps : ps.length = h.max_vars.toNat)
    (hsc : sc.length = h.max_vars.toNat) :
    ArrLensOk h factorAllArrs (facSetHeap vs hp ps sc) := by
  rw [facSetHeap_eq_set]
  exact arrLensOk_set (arrLensOk_set (arrLensOk_set hlen .heap hp hhp) .pos ps hps) .score sc hsc

public theorem facSetQStamp_out {vs : ArrVals} {qs : List (BitVec 32)} :
    ∀ a ∈ factorAllArrs, a ∉ facStampArrs →
      (vs.set .q_stamp qs).get a = vs.get a := fun a _ hna =>
  ArrVals.get_set_ne_get _ (fun h : a = .q_stamp => hna (by subst h; decide)) qs

public theorem facSetQStamp_arrLensOk {h h' : FullHdr} {vs : ArrVals}
    {qs : List (BitVec 32)} (hcfg : h.CfgEq h') (hlen : ArrLensOk h factorAllArrs vs)
    (hqs : qs.length = h.max_vars.toNat) :
    ArrLensOk h' factorAllArrs (vs.set .q_stamp qs) :=
  arrLensOk_set (arrLensOk_congr_hdr hcfg hlen) .q_stamp qs
    (hqs.trans (expectedArrLen_congr_hdr hcfg .q_stamp).symm)


public theorem fac_conn_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {hp : BitVec 64}
    (hlen : ArrLensOk h factorAllArrs vs)
    (hlw : Level0WitnessInv F0 F_cur h vs) (hnod : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hmrk : MrkZero h vs) (hlm : LmZero h vs) (hdm : h.dense_mode ≠ 0#64)
    {wlen1 wu1 oom1 : BitVec 64}
    {fl1 wvec1 rp1 wstk1 ws1 ws1_1 ws2_1 tm1 : List (BitVec 32)}
    {m1 : Mem 64} {h1 : FullHdr} {vs1_raw : ArrVals}
    (hh1_eq : h1 = (factorFlushHdr h wlen1 wu1).set_oom oom1)
    (hvs1_eq : vs1_raw = facSetConnect vs fl1 wvec1 rp1 wstk1 ws1 ws1_1 ws2_1 tm1)
    (hlen1 : ArrLensOk h1 factorConnectArrs vs1_raw)
    (hfw1 : FactorWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat
      vs1_raw.arena vs1_raw.watch_vec vs1_raw.watch_stk)
    (hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 factorConnectArrs vs1_raw ⋆
      (ArrSet h (factorAllArrs.filter fun x => decide ¬x ∈ factorConnectArrs) vs ⋆ R)) m1) :
    let vs1 := facSetConnect vs fl1 wvec1 rp1 wstk1 ws1 ws1_1 ws2_1 tm1
    h.CfgEq h1 ∧ ArrLensOk h1 factorAllArrs vs1 ∧ FactorWitnessInv F0 F_cur h1 vs1 ∧
      ArenaVarsNodup h1.arena_len.toNat vs1.arena ∧ MrkZero h1 vs1 ∧ LmZero h1 vs1 ∧
      h1.dense_mode ≠ 0#64 ∧ (Eq (h1.At hp) ⋆ ArrSet h1 factorAllArrs vs1 ⋆ R) m1 := by
  let vs1 := facSetConnect vs fl1 wvec1 rp1 wstk1 ws1 ws1_1 ws2_1 tm1
  subst hh1_eq
  rw [hvs1_eq] at hlen1 hfw1 hm1
  have hcfg1 : h.CfgEq ((factorFlushHdr h wlen1 wu1).set_oom oom1) := by
    rw [factorFlushHdr_oom_to_tryLitHdr]; exact factorTryLitHdr_cfgEq ..
  have hlen1_all : ArrLensOk ((factorFlushHdr h wlen1 wu1).set_oom oom1) factorAllArrs vs1 := by
    intro a ha
    by_cases hc : a ∈ factorConnectArrs
    · exact hlen1 a hc
    · have heq : vs1.get a = vs.get a := facSetConnect_out a ha hc
      change (vs1.get a).length = expectedArrLen _ a
      rw [heq, hlen a ha, expectedArrLen_congr_hdr hcfg1 a]
  have hm1_all := arrSet_uncarve_sep factorConnectArrs_sub_all factorAllArrs_nodup
    factorConnectArrs_nodup hcfg1 (fun a ha hna => facSetConnect_out a ha hna) hm1
  have hw1 : FactorWitnessInv F0 F_cur ((factorFlushHdr h wlen1 wu1).set_oom oom1) vs1 :=
    fac_witnessInv_of_connect hlw hlw.cur_level_zero rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl hfw1
  exact ⟨hcfg1, hlen1_all, hw1, hnod, mrkZero_of_eq hmrk rfl (fun _ _ => rfl),
    lmZero_of_eq hlm rfl (fun _ _ => rfl), hdm, hm1_all⟩

public theorem fac_oom_flush_q {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h1 h2 : FullHdr} {vs vs1 vs2 : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {hp wlen1 wu1 oom1 wlen2 wu2 : BitVec 64} {m2 : Mem 64}
    (hh1_eq : h1 = (factorFlushHdr h wlen1 wu1).set_oom oom1)
    (hh2_eq : h2 = factorFlushHdr h1 wlen2 wu2)
    (hlw0 : h.cur_level = 0#64) (hb1 : FactorHdrBounds h1)
    (hw1 : FactorWitnessInv F0 F_cur h1 vs1) (hnod1 : ArenaVarsNodup h1.arena_len.toNat vs1.arena)
    (hmrk1 : MrkZero h1 vs1) (hlm1 : LmZero h1 vs1) (hdm1 : h1.dense_mode ≠ 0#64)
    (hb2 : WatchHdrBounds h2) (hlen2 : ArrLensOk h2 factorAllArrs vs2)
    (hdw2 : DenseWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      vs2.arena vs2.watch_vec vs2.watch_stk)
    (harena1 : vs1.arena = vs.arena)
    (hm2 : (Eq (h2.At hp) ⋆ ArrSet h2 factorAllArrs vs2 ⋆ R) m2)
    (harena2 : vs2.arena = vs1.arena) (hvals2 : vs2.values = vs1.values)
    (htrail2 : vs2.trail = vs1.trail) (hlevel2 : vs2.level = vs1.level)
    (htp2 : vs2.trail_pos = vs1.trail_pos) (hrsn2 : vs2.reason = vs1.reason)
    (hmrk2_eq : ∀ i : Nat, vs2.mark[i]? = vs1.mark[i]?)
    (hlm2_eq : ∀ i : Nat, vs2.lit_mark[i]? = vs1.lit_mark[i]?)
    (hgu2 : vs2.glue_used[23]? = vs.glue_used[23]?)
    (hQ : ∀ (res cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
        qcs' qsi' qss' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' qcs' qsi' qss' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorAllArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? → res = 1#64 →
        (Eq (h'.At hp) ⋆ ArrSet h' factorAllArrs vs' ⋆ R) m' → Q (res, ()) m') :
    Q (1#64, ()) m2 := by
  subst hh2_eq
  have hb2' : FactorHdrBounds (factorFlushHdr h1 wlen2 wu2) := factorHdrBounds_ofWatch hb1 hb2
  have hflush_eq : factorFlushHdr h1 wlen2 wu2 = factorAllHdr h h.cur_vars h.arena_len
      h.arena_garbage wlen2 wu2 h.trail_end h.unassigned h.unflushed h.num_irred h.num_binary
      h.heap_len h.q_first h.q_last h.inconsistent oom1 h.bva_cnt h.q_cur_stamp h.q_search_idx
      h.q_search_stamp h.ant_sz h.res_sz := by
    rw [hh1_eq]; exact factorFlushHdr_oom_flush_to_allHdr h wlen1 wu1 oom1 wlen2 wu2
  have hlw2 : Level0WitnessInv F0 F_cur (factorFlushHdr h1 wlen2 wu2) vs2 :=
    fac_witnessInv_of_flush_exit hw1
      (by change h1.cur_level = 0#64; rw [hh1_eq]; exact hlw0)
      (by change h1.cur_vars = h1.cur_vars; rfl)
      (by change h1.inconsistent = h1.inconsistent; rfl)
      (by change h1.arena_len = h1.arena_len; rfl)
      (by change h1.trail_end = h1.trail_end; rfl)
      (by change h1.dense_mode ≠ 0#64; exact hdm1)
      harena2 hvals2 htrail2 hlevel2 htp2 hrsn2 hdw2
  have hnod2 : ArenaVarsNodup (factorFlushHdr h1 wlen2 wu2).arena_len.toNat vs2.arena := by
    change ArenaVarsNodup h1.arena_len.toNat vs2.arena
    rw [harena2]; exact hnod1
  have hmv2 : (factorFlushHdr h1 wlen2 wu2).max_vars = h1.max_vars := rfl
  have hdm2 : (factorFlushHdr h1 wlen2 wu2).dense_mode ≠ 0#64 := hdm1
  have h_ref : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
      r ∈ arenaClauseRefs vs2.arena (factorFlushHdr h1 wlen2 wu2).arena_len.toNat := by
    intro r hr
    change r ∈ arenaClauseRefs vs2.arena h1.arena_len.toNat
    rw [harena2, harena1, show h1.arena_len = h.arena_len from by rw [hh1_eq]; rfl]
    exact hr
  exact hQ 1#64 h.cur_vars h.arena_len h.arena_garbage wlen2 wu2 h.trail_end h.unassigned
    h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last h.inconsistent oom1
    h.bva_cnt h.q_cur_stamp h.q_search_idx h.q_search_stamp h.ant_sz h.res_sz vs2 m2
    (hflush_eq ▸ hb2') (hflush_eq ▸ hlen2) ⟨F_cur, hflush_eq ▸ hlw2⟩
    (hflush_eq ▸ hnod2) (hflush_eq ▸ mrkZero_of_eq hmrk1 hmv2 (fun i _ => hmrk2_eq i))
    (hflush_eq ▸ lmZero_of_eq hlm1 hmv2 (fun i _ => hlm2_eq i))
    (hflush_eq ▸ hdm2) (Nat.le_refl _) (Nat.le_refl _) (hflush_eq ▸ h_ref) (Nat.le_refl _)
    hgu2 rfl (by simpa only [hflush_eq, sep_assoc] using hm2)

public theorem fac_zero_exit_prep {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h1 : FullHdr} {vs1 : ArrVals} {R : Mem 64 → Prop} {hp budget oom1 wlen1 wu1 : BitVec 64}
    {ws_z tm_z tr_z : List (BitVec 32)} {mz : Mem 64}
    (hh1_eq : h1 = (factorFlushHdr h wlen1 wu1).set_oom oom1)
    (hcfg1 : h.CfgEq h1) (hlw0 : h.cur_level = 0#64)
    (hlen1_all : ArrLensOk h1 factorAllArrs vs1)
    (hw1 : FactorWitnessInv F0 F_cur h1 vs1) (hmrk1 : MrkZero h1 vs1) (hlm1 : LmZero h1 vs1)
    (hwsz : ws_z.length = 2 * h.max_vars.toNat)
    (htmz : tm_z.length = 2 * h.max_vars.toNat)
    (htrz : tr_z.length = 2 * h.max_vars.toNat)
    (hmz : (Eq ((h1.set_ant_sz budget).At hp) ⋆
      array (t := i32) (h1.set_ant_sz budget).wsort ws_z ⋆
      array (t := i32) (h1.set_ant_sz budget).tarjan_mark tm_z ⋆
      array (t := i32) (h1.set_ant_sz budget).tarjan_reach tr_z ⋆
      (ArrSet (h1.set_ant_sz budget)
        (factorAllArrs.filter fun x => decide ¬x ∈ facZeroArrs) vs1 ⋆ R)) mz) :
    let h1a := h1.set_ant_sz budget
    let vs_z := facSetZero vs1 ws_z tm_z tr_z
    h1.CfgEq h1a ∧ h.CfgEq h1a ∧ h1a.max_vars = h.max_vars ∧ h1a.cur_vars = h.cur_vars ∧
      h1a.cur_level = 0#64 ∧ ArrLensOk h1a factorAllArrs vs_z ∧
      FactorWitnessInv F0 F_cur h1a vs_z ∧ MrkZero h1a vs_z ∧ LmZero h1a vs_z ∧
      (Eq (h1a.At hp) ⋆ ArrSet h1a facMainArrs vs_z ⋆
        (ArrSet h1a (factorAllArrs.filter fun x => decide ¬x ∈ facMainArrs) vs_z ⋆ R)) mz := by
  subst hh1_eq
  let h1 := (factorFlushHdr h wlen1 wu1).set_oom oom1
  let h1a := h1.set_ant_sz budget
  let vs_z := facSetZero vs1 ws_z tm_z tr_z
  have hcfg1a : h1.CfgEq h1a := by
    dsimp only [h1a, h1]
    rw [factorFlushHdr_oom_to_tryLitHdr, factorTryLitHdr_set_ant_sz]
    have := factorTryLitHdr_cfgEq h h.cur_vars h.arena_len h.arena_garbage wlen1 wu1
      h.trail_end h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first
      h.q_last h.inconsistent oom1 h.bva_cnt budget h.res_sz
    exact FullHdr.CfgEq.trans (FullHdr.CfgEq.symm hcfg1) this
  have hh1a_mv : h1a.max_vars = h.max_vars := rfl
  have hh1a_cv : h1a.cur_vars = h.cur_vars := rfl
  have hh1a_lvl : h1a.cur_level = 0#64 := hlw0
  have hm_z_un := arrSet_uncarve_sep facZeroArrs_sub factorAllArrs_nodup facZeroArrs_nodup
    (FullHdr.CfgEq.refl h1a) (fun a ha hna => facSetZero_out a ha hna) (by
      simpa only [facZeroArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp, sep_assoc,
        vs_z, facSetZero] using hmz)
  have hlen_z : ArrLensOk h1a factorAllArrs vs_z :=
    facSetZero_arrLensOk (arrLensOk_congr_hdr hcfg1a hlen1_all)
      (by rw [hh1a_mv]; exact hwsz) (by rw [hh1a_mv]; exact htmz)
      (by rw [hh1a_mv]; exact htrz)
  have hw_z : FactorWitnessInv F0 F_cur h1a vs_z :=
    fac_witnessInv_arrs (fac_witnessInv_hdr hw1 hh1a_lvl rfl rfl rfl rfl rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hcfg1a, FullHdr.CfgEq.trans hcfg1 hcfg1a, hh1a_mv, hh1a_cv, hh1a_lvl, hlen_z, hw_z,
    mrkZero_of_eq hmrk1 rfl (fun _ _ => rfl), lmZero_of_eq hlm1 rfl (fun _ _ => rfl),
    arrSet_carve_sep facMainArrs_sub factorAllArrs_nodup facMainArrs_nodup hm_z_un⟩

public theorem fac_heap_push_lists {mv cv idx1 idx2 : Nat} {hsz l : BitVec 32}
    {tm tr pk_tm pk_tr : List (BitVec 32)}
    (hcv_le : cv ≤ mv) (hidx1 : idx1 = hsz.toNat)
    (htm : tm.length = 2 * mv) (htr : tr.length = 2 * mv)
    (hlt : l.toNat < 2 * cv) (hhsz_lt : hsz.toNat < 2 * cv)
    (htm_lt : ∀ i < hsz.toNat, (tm[i]?.getD 0#32).toNat < 2 * cv)
    (hpk_tm : pk_tm = tm.set idx1 l) (hpk_tr : pk_tr = tr.set idx2 hsz) :
    pk_tm.length = 2 * mv ∧ pk_tr.length = 2 * mv ∧
      ∀ i ≤ hsz.toNat, (pk_tm[i]?.getD 0#32).toNat < 2 * cv := by
  refine ⟨by rw [hpk_tm, List.length_set, htm], by rw [hpk_tr, List.length_set, htr], ?_⟩
  intro i hi
  rw [hpk_tm, hidx1]
  by_cases h_eq : i = hsz.toNat
  · rw [h_eq]
    have hi_lt : hsz.toNat < tm.length := by rw [htm]; omega
    rw [List.getElem?_set_self hi_lt]
    simpa only [Option.getD_some] using hlt
  · rw [List.getElem?_set_ne (Ne.symm h_eq)]
    exact htm_lt i (by omega)

public theorem fac_steps_cap_le_div3 (n : Nat) : 3 * factorStepsCap n ≤ n := by
  unfold factorStepsCap
  repeat (first | omega | split)

public theorem fac_touch_carve_swap {P1 P2 P3 P4 P5 R1 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (P5 ⋆ R1))))) m) :
    (P2 ⋆ (P4 ⋆ (P3 ⋆ (P5 ⋆ (P1 ⋆ R1))))) m := by
  have h1 : (P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (P5 ⋆ R1))))) =
      (P2 ⋆ (P4 ⋆ (P3 ⋆ (P5 ⋆ (P1 ⋆ R1))))) := by ac_rfl
  exact h1 ▸ h

public theorem fac_touch_uncarve_swap {P1 P2 P3 P4 P5 R1 : Mem 64 → Prop} {m : Mem 64}
    (h : (P2 ⋆ (P4 ⋆ (P3 ⋆ (P5 ⋆ (P1 ⋆ R1))))) m) :
    (P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (P5 ⋆ R1))))) m := by
  have h1 : (P2 ⋆ (P4 ⋆ (P3 ⋆ (P5 ⋆ (P1 ⋆ R1))))) =
      (P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (P5 ⋆ R1))))) := by ac_rfl
  exact h1 ▸ h

@[expose] public def facFilterArrs : List ArrayFieldTag := [.values, .flags, .repr]
public theorem facFilterArrs_sub : facFilterArrs ⊆ factorAllArrs := by decide
public theorem facFilterArrs_nodup : facFilterArrs.Nodup := by decide

public theorem facSetFlags_out {vs : ArrVals} {fl : List (BitVec 32)} :
    ∀ a ∈ factorAllArrs, a ∉ facFilterArrs → (vs.set .flags fl).get a = vs.get a :=
  fun a _ hna => ArrVals.get_set_ne_get _ (fun h : a = .flags => hna (by subst h; decide)) fl

@[expose] public def MainLoopInv (F0 : CNF Nat) (h : FullHdr) (vs : ArrVals) (hp : BitVec 64)
    (R : Mem 64 → Prop) (st : Nat × BitVec 32) (mx : Mem 64) : Prop :=
  ∃ (F_m : List (List Nat)) (h_m : FullHdr) (vs_m : ArrVals),
    h_m.cur_vars.toNat = st.1 ∧
    FactorHdrBounds h_m ∧
    ArrLensOk h_m factorAllArrs vs_m ∧
    FactorWitnessInv F0 F_m h_m vs_m ∧
    ArenaVarsNodup h_m.arena_len.toNat vs_m.arena ∧
    MrkZero h_m vs_m ∧ LmZero h_m vs_m ∧
    h_m.dense_mode ≠ 0#64 ∧
    h.cur_vars.toNat ≤ h_m.cur_vars.toNat ∧
    h.arena_len.toNat ≤ h_m.arena_len.toNat ∧
    (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs_m.arena h_m.arena_len.toNat) ∧
    h.trail_end.toNat ≤ h_m.trail_end.toNat ∧
    vs_m.glue_used[23]? = vs.glue_used[23]? ∧
    h_m.cur_level = 0#64 ∧
    h_m = factorAllHdr h h_m.cur_vars h_m.arena_len h_m.arena_garbage h_m.wlen h_m.wusable
      h_m.trail_end h_m.unassigned h_m.unflushed h_m.num_irred h_m.num_binary h_m.heap_len
      h_m.q_first h_m.q_last h_m.inconsistent h_m.oom h_m.bva_cnt h_m.q_cur_stamp
      h_m.q_search_idx h_m.q_search_stamp h_m.ant_sz h_m.res_sz ∧
    st.2.toNat ≤ 2 * h_m.cur_vars.toNat ∧
    (∀ i < st.2.toNat, (vs_m.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat) ∧
    (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_m ⋆ R) mx

public theorem fac_tryLitHdr_of_allHdr (h h_m : FullHdr)
    (hm : h_m = factorAllHdr h h_m.cur_vars h_m.arena_len h_m.arena_garbage h_m.wlen h_m.wusable
      h_m.trail_end h_m.unassigned h_m.unflushed h_m.num_irred h_m.num_binary h_m.heap_len
      h_m.q_first h_m.q_last h_m.inconsistent h_m.oom h_m.bva_cnt h_m.q_cur_stamp
      h_m.q_search_idx h_m.q_search_stamp h_m.ant_sz h_m.res_sz)
    (cv' al' ag' wl' wu' te' ua' uf' ni' nb' hl' qf' ql' inc' oom' bva' asz' rsz' :
      BitVec 64) :
    let ht := factorTryLitHdr h_m cv' al' ag' wl' wu' te' ua' uf' ni' nb' hl' qf' ql'
      inc' oom' bva' asz' rsz'
    ht = factorAllHdr h ht.cur_vars ht.arena_len ht.arena_garbage ht.wlen ht.wusable
      ht.trail_end ht.unassigned ht.unflushed ht.num_irred ht.num_binary ht.heap_len
      ht.q_first ht.q_last ht.inconsistent ht.oom ht.bva_cnt ht.q_cur_stamp
      ht.q_search_idx ht.q_search_stamp ht.ant_sz ht.res_sz := by
  dsimp only
  rw [hm]
  unfold factorAllHdr factorTryLitHdr factorCommitHdr
  rfl

public theorem fac_h1a_allHdr (h : FullHdr) (wl1 wu1 oom1 budget : BitVec 64) :
    let h1a := ((factorFlushHdr h wl1 wu1).set_oom oom1).set_ant_sz budget
    h1a = factorAllHdr h h1a.cur_vars h1a.arena_len h1a.arena_garbage h1a.wlen h1a.wusable
      h1a.trail_end h1a.unassigned h1a.unflushed h1a.num_irred h1a.num_binary h1a.heap_len
      h1a.q_first h1a.q_last h1a.inconsistent h1a.oom h1a.bva_cnt h1a.q_cur_stamp
      h1a.q_search_idx h1a.q_search_stamp h1a.ant_sz h1a.res_sz := by
  dsimp only
  rw [factorFlushHdr_oom_to_tryLitHdr, factorTryLitHdr_set_ant_sz]
  unfold factorAllHdr factorTryLitHdr factorCommitHdr
  rfl

end LeanQbe.T.Examples.Kissat.Proofs.Factor
