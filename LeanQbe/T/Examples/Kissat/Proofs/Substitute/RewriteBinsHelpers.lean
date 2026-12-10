/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Pure Helpers, Spatial Carvers & Loop Invariants for `kissat_substitute_binaries`
(`Proofs.Substitute.RewriteBinsHelpers`)

Provides FrameCalc spatial carving (`RbScanOpen`, `rb_open_scan`, `rb_close_scan`,
`rb_carve_pushWatch`, `rb_uncarve_pushWatch`) and pure `FullHdr` + `ArrVals` step transitions for
all loops of V2 `kissat_substitute_binaries` (`set_option framecalc.check true`, zero `Src.*`
imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Spatial Carvers & Scan Header Equivalence -/

/-- `8`-array footprint directly read/written during scan, clear, trim, push, and defrag loops. -/
@[expose] public def rbScanArrs : List ArrayFieldTag :=
  [.lit_mark, .watch_vec, .repr, .watch_stk, .wsort, .shrink_stk, .scratch_buf, .flags]

/-- Complement of `rbScanArrs` inside `substBinsArrs`. -/
@[expose] public def rbScanRest : List ArrayFieldTag :=
  substBinsArrs.filter (· ∉ rbScanArrs)

/-- Header fields allowed to change during scan, `push_watch`, and `defrag_vectors`. -/
@[expose] public def RbHdrEq (h_out h : FullHdr) : Prop :=
  h = (((h_out.set_num_binary h.num_binary).set_wlen h.wlen).set_wusable h.wusable).set_oom h.oom

public theorem rbHdrEq_refl (h : FullHdr) : RbHdrEq h h := by cases h; rfl

public theorem rbHdrEq_trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : RbHdrEq h₁ h₂) (h₂₃ : RbHdrEq h₂ h₃) : RbHdrEq h₁ h₃ := by
  unfold RbHdrEq at h₁₂ h₂₃ ⊢
  have h2' : (((h₂.set_num_binary h₃.num_binary).set_wlen h₃.wlen).set_wusable
      h₃.wusable).set_oom h₃.oom =
    (((h₁.set_num_binary h₃.num_binary).set_wlen h₃.wlen).set_wusable
      h₃.wusable).set_oom h₃.oom := by
    rw [h₁₂]; cases h₁; rfl
  exact h₂₃.trans h2'

public theorem rbHdrEq_set_num_binary {h_out h : FullHdr} (heq : RbHdrEq h_out h) (nb : BitVec 64) :
    RbHdrEq h_out (h.set_num_binary nb) := by
  unfold RbHdrEq at heq ⊢; rw [heq]; cases h_out; rfl

public theorem rbHdrEq_set_wusable {h_out h : FullHdr} (heq : RbHdrEq h_out h) (wu : BitVec 64) :
    RbHdrEq h_out (h.set_wusable wu) := by
  unfold RbHdrEq at heq ⊢; rw [heq]; cases h_out; rfl

public theorem rbHdrEq_set_oom {h_out h : FullHdr} (heq : RbHdrEq h_out h) (oom : BitVec 64) :
    RbHdrEq h_out (h.set_oom oom) := by
  unfold RbHdrEq at heq ⊢; rw [heq]; cases h_out; rfl

public theorem rbHdrEq_pushWatch {h_out h : FullHdr} (heq : RbHdrEq h_out h)
    (wlen' wu' : BitVec 64) : RbHdrEq h_out (Spec.Watch.pushWatchHdr h wlen' wu') := by
  dsimp only [Spec.Watch.pushWatchHdr]; unfold RbHdrEq at heq ⊢; rw [heq]; cases h_out; rfl

public theorem rbHdrEq_defrag {h_out h : FullHdr} (heq : RbHdrEq h_out h) (wlen' : BitVec 64) :
    RbHdrEq h_out (Spec.Watch.defragHdr h wlen') := by
  dsimp only [Spec.Watch.defragHdr]; unfold RbHdrEq at heq ⊢; rw [heq]; cases h_out; rfl

public theorem rbHdrEq_denseFrame {h_out h : FullHdr} (heq : RbHdrEq h_out h) :
    DenseHdrFrame h_out h := by
  rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem rbHdrEq_bounds {h_out h : FullHdr} (heq : RbHdrEq h_out h)
    (hb : SubstHdrBounds h_out) (hwl : h.wlen.toNat ≤ h_out.wcap.toNat) :
    SubstHdrBounds h := by
  have hfr := rbHdrEq_denseFrame heq
  exact substHdrBounds_of_denseFrame hfr
    (by rw [heq]; exact { hb.dense with
          wlen_le := by simpa [FullHdr.set_num_binary, FullHdr.set_wlen,
            FullHdr.set_wusable, FullHdr.set_oom] using hwl })
    hb

/-- Expanded `8`-array + `M6HdrExt` + `rbScanRest` spatial view during scan/clear/trim/push. -/
public abbrev RbScanOpen (F : SubstExtraFrame) (hp : BitVec 64) (ext : List (BitVec 64))
    (h_out h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h_out.lit_mark vs.lit_mark ⋆
  array (t := i32) h_out.watch_vec vs.watch_vec ⋆ array (t := i32) h_out.repr vs.repr ⋆
  array (t := i32) h_out.watch_stk vs.watch_stk ⋆ array (t := i32) h_out.wsort vs.wsort ⋆
  array (t := i32) h_out.shrink_stk vs.shrink_stk ⋆
  array (t := i32) h_out.scratch_buf vs.scratch_buf ⋆
  array (t := i32) h_out.flags vs.flags ⋆
  array64 (hp - 2304#64) ext ⋆ ArrSet h_out rbScanRest vs ⋆ F hp h_out ⋆ R

public theorem rb_open_scan {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {ext : List (BitVec 64)} {h_out h : FullHdr} (heq : RbHdrEq h_out h)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstM6Mem hp h ext substBinsArrs vs ⋆ F hp h ⋆ R) m) :
    RbScanOpen F hp ext h_out h vs R m := by
  have hfr := rbHdrEq_denseFrame heq
  rw [← hF hp h_out h hfr] at hm
  have hm1 := substM6Mem_carve_sub substBinsArrs_nodup (sub := rbScanArrs) (by decide) (by decide)
    hp h ext vs (F hp h_out ⋆ R) (by simpa only [sep_assoc] using hm)
  have h1 : h.lit_mark = h_out.lit_mark := congrArg FullHdrCfg.lit_mark hfr.cfg
  have h2 : h.watch_vec = h_out.watch_vec := congrArg FullHdrCfg.watch_vec hfr.cfg
  have h3 : h.repr = h_out.repr := congrArg FullHdrCfg.repr hfr.cfg
  have h4 : h.watch_stk = h_out.watch_stk := congrArg FullHdrCfg.watch_stk hfr.cfg
  have h5 : h.wsort = h_out.wsort := congrArg FullHdrCfg.wsort hfr.cfg
  have h6 : h.shrink_stk = h_out.shrink_stk := congrArg FullHdrCfg.shrink_stk hfr.cfg
  have h7 : h.scratch_buf = h_out.scratch_buf := congrArg FullHdrCfg.scratch_buf hfr.cfg
  have h8 : h.flags = h_out.flags := congrArg FullHdrCfg.flags hfr.cfg
  have hr : ArrSet h (substBinsArrs.filter (· ∉ rbScanArrs)) vs = ArrSet h_out rbScanRest vs :=
    ArrSet.congr_hdr hfr.cfg.symm
  rw [hr] at hm1
  simp only [SubstM6Mem, rbScanArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc,
    h1, h2, h3, h4, h5, h6, h7, h8] at hm1
  unfold RbScanOpen; framecalc using hm1

public theorem rb_close_scan {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {ext : List (BitVec 64)} {h_out h : FullHdr} (heq : RbHdrEq h_out h)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RbScanOpen F hp ext h_out h vs R m) :
    (SubstM6Mem hp h ext substBinsArrs vs ⋆ F hp h ⋆ R) m := by
  have hfr := rbHdrEq_denseFrame heq
  rw [← hF hp h_out h hfr]
  have h1 : h.lit_mark = h_out.lit_mark := congrArg FullHdrCfg.lit_mark hfr.cfg
  have h2 : h.watch_vec = h_out.watch_vec := congrArg FullHdrCfg.watch_vec hfr.cfg
  have h3 : h.repr = h_out.repr := congrArg FullHdrCfg.repr hfr.cfg
  have h4 : h.watch_stk = h_out.watch_stk := congrArg FullHdrCfg.watch_stk hfr.cfg
  have h5 : h.wsort = h_out.wsort := congrArg FullHdrCfg.wsort hfr.cfg
  have h6 : h.shrink_stk = h_out.shrink_stk := congrArg FullHdrCfg.shrink_stk hfr.cfg
  have h7 : h.scratch_buf = h_out.scratch_buf := congrArg FullHdrCfg.scratch_buf hfr.cfg
  have h8 : h.flags = h_out.flags := congrArg FullHdrCfg.flags hfr.cfg
  have hr : ArrSet h_out rbScanRest vs = ArrSet h (substBinsArrs.filter (· ∉ rbScanArrs)) vs :=
    ArrSet.congr_hdr hfr.cfg
  have hm1 : (SubstM6Mem hp h ext rbScanArrs vs ⋆ ArrSet h_out rbScanRest vs ⋆
      (F hp h_out ⋆ R)) m := by
    simp only [SubstM6Mem, rbScanArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc,
      h1, h2, h3, h4, h5, h6, h7, h8]
    unfold RbScanOpen at hm; framecalc using hm
  rw [hr] at hm1
  have hm2 := substM6Mem_merge_sub substBinsArrs_nodup (sub := rbScanArrs) (by decide) (by decide)
    hp rfl (vs := vs) (vs' := vs) hm1
  have hvs : mergeArrVals rbScanArrs vs vs = vs := by cases vs; rfl
  rw [hvs] at hm2; framecalc using hm2

public theorem rb_arrSet_scanRest_congr {h_out : FullHdr} {vs vs' : ArrVals}
    (h : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs' a = vs a) :
    ArrSet h_out rbScanRest vs' = ArrSet h_out rbScanRest vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [rbScanRest, List.mem_filter, decide_eq_true_eq] at ha
    exact h a ha.1 ha.2

/-! ## 2. Pure Watch-Slice & `DenseWatchLargeOk` Helpers -/

public theorem rb_u64_shl1_toNat (x : BitVec 64) (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64).toNat = 2 * x.toNat := by grind

public theorem rb_outer_watches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hinv : SubstCoreInvW F0 F_cur h vs) :
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
  have hm := hinv.witness.watches; unfold ModeWatchesInv at hm
  simp only [hinv.dense_zero, ↓reduceIte] at hm; exact hm

public theorem arenaWatchLargePairs_eq_nil_of_bin {wstk : List (BitVec 32)} :
    ∀ {p rem : Nat},
      (∀ idx, p ≤ idx → idx < p + rem → (wstk[idx]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) →
      Spec.Arena.arenaWatchLargePairs wstk p rem = []
  | p, 0, _ => rfl
  | p, rem + 1, hbin => by
    have h0 := hbin p (Nat.le_refl _) (by omega)
    unfold Spec.Arena.arenaWatchLargePairs
    rw [ite_eq_right h0]
    exact arenaWatchLargePairs_eq_nil_of_bin fun idx hi1 hi2 => hbin idx (by omega) (by omega)

public theorem denseWatchLargeOk_of_no_large {h : FullHdr} {vs : ArrVals}
    (hzero : ∀ l < 2 * h.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l) = []) :
    DenseWatchLargeOk h vs := by
  intro _ l hl
  rw [hzero l hl]
  exact ⟨by decide, fun _ hmem => by cases hmem⟩

public theorem watchesInv_zero_off {F_cur : List (List Nat)} {cv al wl max_vars : Nat}
    {ar wvec wstk : List (BitVec 32)} {l : Nat}
    (hwat : WatchesInv F_cur cv al wl ar wvec wstk)
    (hcv_le : cv ≤ max_vars) (hwvl : wvec.length = 4 * max_vars)
    (hl : l < 2 * cv) (hsz0 : watchSize wvec l = 0) :
    WatchesInv F_cur cv al wl ar (wvec.set (2 * l) 0#32) wstk := by
  let wvec' := wvec.set (2 * l) 0#32
  have hoff_l' : watchOff wvec' l = 0 := by
    unfold watchOff; rw [List.getElem?_set_self (by omega)]; rfl
  have hsz_l' : watchSize wvec' l = 0 := by
    unfold watchSize; rw [List.getElem?_set_ne (by omega)]; exact hsz0
  have hother : ∀ l' ≠ l, watchOff wvec' l' = watchOff wvec l' ∧
      watchSize wvec' l' = watchSize wvec l' := fun l' hne => by
    unfold watchOff watchSize
    exact ⟨by rw [List.getElem?_set_ne (by omega)], by rw [List.getElem?_set_ne (by omega)]⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l' hl'
    change watchOff wvec' l' + watchSize wvec' l' ≤ wl
    by_cases hll : l' = l
    · subst hll; rw [hoff_l', hsz_l']; omega
    · obtain ⟨ho, hs⟩ := hother l' hll; rw [ho, hs]; exact hwat.layout.bounds l' hl'
  · intro l' hl' hp
    change 0 < watchSize wvec' l' at hp; change 1 ≤ watchOff wvec' l'
    by_cases hll : l' = l
    · subst hll; rw [hsz_l'] at hp; omega
    · obtain ⟨ho, hs⟩ := hother l' hll; rw [ho]; rw [hs] at hp
      exact hwat.layout.pos_off l' hl' hp
  · intro l1 l2 h1 h2 hne hp1 hp2
    change 0 < watchSize wvec' l1 at hp1; change 0 < watchSize wvec' l2 at hp2
    change watchOff wvec' l1 + watchSize wvec' l1 ≤ watchOff wvec' l2 ∨
      watchOff wvec' l2 + watchSize wvec' l2 ≤ watchOff wvec' l1
    have hne1 : l1 ≠ l := by rintro rfl; rw [hsz_l'] at hp1; omega
    have hne2 : l2 ≠ l := by rintro rfl; rw [hsz_l'] at hp2; omega
    obtain ⟨ho1, hs1⟩ := hother l1 hne1; obtain ⟨ho2, hs2⟩ := hother l2 hne2
    rw [ho1, hs1, ho2, hs2]; rw [hs1] at hp1; rw [hs2] at hp2
    exact hwat.layout.disjoint l1 l2 h1 h2 hne hp1 hp2
  · intro l' hl' idx hidx
    by_cases hll : l' = l
    · subst hll; rw [hsz_l'] at hidx; omega
    · obtain ⟨ho, hs⟩ := hother l' hll; rw [ho]; rw [hs] at hidx
      exact hwat.layout.no_sentinel l' hl' idx hidx
  · intro l' hl'
    by_cases hll : l' = l
    · subst hll; rw [hsz_l']; exact .empty
    · obtain ⟨ho, hs⟩ := hother l' hll; rw [ho, hs]; exact hwat.slices l' hl'

public theorem watchesInv_clear_empty_slice {F_cur : List (List Nat)} {cv al wl max_vars : Nat}
    {ar wvec wstk : List (BitVec 32)} {l : Nat}
    (hwat : WatchesInv F_cur cv al wl ar wvec wstk)
    (hcv_le : cv ≤ max_vars) (hwvl : wvec.length = 4 * max_vars)
    (hl : l < 2 * cv) (hsz0 : watchSize wvec l = 0) :
    WatchesInv F_cur cv al wl ar ((wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32) wstk := by
  let wv1 := wvec.set (2 * l) 0#32
  have hw1 := watchesInv_zero_off hwat hcv_le hwvl hl hsz0
  have hwvl1 : wv1.length = 4 * max_vars := by rw [List.length_set, hwvl]
  have hsz1 : watchSize wv1 l = 0 := by
    unfold watchSize; dsimp only [wv1]; rw [List.getElem?_set_ne (by omega)]; exact hsz0
  have h1 : wv1.set (2 * l + 1) 0#32 = wv1 := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    by_cases he : i = 2 * l + 1
    · subst he
      have hi_lt : 2 * l + 1 < wvec.length := by omega
      have hget := List.getElem?_eq_getElem (i := 2 * l + 1) (l := wv1)
        (by rw [List.length_set]; exact hi_lt)
      unfold watchSize at hsz1
      rw [hget, Option.getD_some] at hsz1
      have hz : wv1[2 * l + 1]'(by rw [List.length_set]; exact hi_lt) = 0#32 :=
        BitVec.eq_of_toNat_eq (by simpa using hsz1)
      rw [List.getElem_set_self, hz]
    · rw [List.getElem_set_ne (Ne.symm he)]
  rw [h1]; exact hw1

public theorem watchSlice_drop_large {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : WatchSliceOk F_cur cv al ar wstk lit p rem) (hgt : 0 < rem)
    (hw0 : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32) :
    (p + 1 < p + rem →
      WatchSliceOk F_cur cv al ar wstk lit (p + 2) (rem - 2)) ∧
    (¬ p + 1 < p + rem → rem = 1) := by
  cases hs with
  | empty => omega
  | bin hp hf =>
    exfalso; rw [hp, Option.getD_some] at hw0; exact hf hw0
  | @large p rem' _ _ _ _ _ _ _ hrest =>
    exact ⟨fun _ => by simpa [Nat.add_sub_cancel] using hrest, fun h => by omega⟩

/-! ## 3. Opaque Pure Loop State Bundles -/

public structure RbOuterPure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h : FullHdr) (vs0 vs : ArrVals) (l un : Nat) : Prop where
  hdr_eq : RbHdrEq h0 h
  hb : SubstHdrBounds h
  len : ArrLensOk h substBinsArrs vs
  inv_core : SubstCoreInvW F0 F_cur h vs
  wat : DenseWatchLargeOk (h.set_oom 1#64) vs
  oom_z : h.oom = 0#64
  fuel_eq : h.fuel = h0.fuel
  alen_eq : h.arena_len = h0.arena_len
  ar_eq : vs.arena = vs0.arena
  repr_ok : ReprEquiv F_cur h.cur_vars.toNat vs.repr
  l_le : l ≤ 2 * h0.cur_vars.toNat
  un_le : un ≤ h0.max_vars.toNat
  ustk_ok : ∀ k < un,
    (vs.shrink_stk[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs.shrink_stk[k]?.getD 0#32).toNat])
  lm_cov : ∀ x < 2 * h0.max_vars.toNat, vs.lit_mark[x]?.getD 0#8 ≠ 0#8 →
    ∃ k < un, (vs.shrink_stk[k]?.getD 0#32).toNat = x
  cleared_below : ∀ l' < l,
    Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l')
      (watchSize vs.watch_vec l') = []
  rest_eq : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs a = vs0 a

@[expose] public def RbDbufOk (F_cur : List (List Nat)) (h_out : FullHdr)
    (vs1 : ArrVals) (rl_n dn : Nat) : Prop :=
  ∀ i < dn,
    let w := vs1.scratch_buf[i]?.getD 0#32
    (w &&& 0x80000000#32) ≠ 0#32 ∧ w ≠ 0xFFFFFFFF#32 ∧
    (w &&& 0x7FFFFFFF#32).toNat < 2 * h_out.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [rl_n, (w &&& 0x7FFFFFFF#32).toNat])

public structure RbInner1Pure (F_cur : List (List Nat)) (h_out h1 : FullHdr)
    (vs_out vs1 : ArrVals) (l off sz dn un p q : Nat) : Prop where
  hdr_eq : RbHdrEq h_out h1
  wlen_eq : h1.wlen = h_out.wlen
  oom_z : h1.oom = 0#64
  len : ArrLensOk h1 substBinsArrs vs1
  wvec_eq : vs1.watch_vec = vs_out.watch_vec
  repr_eq : vs1.repr = vs_out.repr
  rest_eq : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs1 a = vs_out a
  q_lo : off ≤ q
  qp : q ≤ p
  p_hi : p ≤ off + sz
  dn_le : dn ≤ h_out.scratch_cap.toNat
  un_le : un ≤ h_out.max_vars.toNat
  tail_eq : ∀ idx, p ≤ idx → vs1.watch_stk[idx]? = vs_out.watch_stk[idx]?
  out_eq : ∀ idx, (idx < off ∨ off + sz ≤ idx) → vs1.watch_stk[idx]? = vs_out.watch_stk[idx]?
  rem : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
    vs_out.watch_stk l p (off + sz - p)
  kept : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
    vs1.watch_stk l off (q - off)
  kept_bin : ∀ idx, off ≤ idx → idx < q →
    (vs1.watch_stk[idx]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
  dbuf_ok : RbDbufOk F_cur h_out vs1 (vs_out.repr[l]?.getD 0#32).toNat dn
  ustk_ok : ∀ k < un,
    (vs1.shrink_stk[k]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs1.shrink_stk[k]?.getD 0#32).toNat])
  lm_cov : ∀ x < 2 * h_out.max_vars.toNat, vs1.lit_mark[x]?.getD 0#8 ≠ 0#8 →
    ∃ k < un, (vs1.shrink_stk[k]?.getD 0#32).toNat = x

public structure RbTrimPure (h_out h1 h3 : FullHdr) (vs_out vs1 vs3 : ArrVals)
    (q_n off sz ci3 : Nat) : Prop where
  hdr_eq : RbHdrEq h_out h3
  wlen_eq : h3.wlen = h_out.wlen
  oom_z : h3.oom = 0#64
  len : ArrLensOk h3 substBinsArrs vs3
  wvec_eq : vs3.watch_vec = vs_out.watch_vec
  repr_eq : vs3.repr = vs_out.repr
  lm_eq : vs3.lit_mark = vs1.lit_mark
  ustk_eq : vs3.shrink_stk = vs1.shrink_stk
  dbuf_eq : vs3.scratch_buf = vs1.scratch_buf
  nb_eq : h3.num_binary = h1.num_binary
  rest_eq : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs3 a = vs_out a
  ci3_lo : q_n ≤ ci3
  ci3_hi : ci3 ≤ off + sz
  out_eq : ∀ idx, (idx < q_n ∨ off + sz ≤ idx) → vs3.watch_stk[idx]? = vs1.watch_stk[idx]?

public structure RbPushPure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h4 : FullHdr) (vs0 vs4 : ArrVals) (l rl_n dn un c : Nat) : Prop where
  hdr_eq : RbHdrEq h0 h4
  hb : SubstHdrBounds h4
  len : ArrLensOk h4 substBinsArrs vs4
  inv_core : SubstCoreInvW F0 F_cur h4 vs4
  wat : DenseWatchLargeOk (h4.set_oom 1#64) vs4
  oom_z : h4.oom = 0#64
  fuel_eq : h4.fuel = h0.fuel
  alen_eq : h4.arena_len = h0.arena_len
  ar_eq : vs4.arena = vs0.arena
  repr_ok : ReprEquiv F_cur h4.cur_vars.toNat vs4.repr
  c_le : c ≤ dn
  dn_le : dn ≤ h4.scratch_cap.toNat
  un_le : un ≤ h4.max_vars.toNat
  dbuf_ok : RbDbufOk F_cur h4 vs4 rl_n dn
  ustk_ok : ∀ k < un,
    (vs4.shrink_stk[k]?.getD 0#32).toNat < 2 * h4.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs4.shrink_stk[k]?.getD 0#32).toNat])
  lm_cov : ∀ x < 2 * h4.max_vars.toNat, vs4.lit_mark[x]?.getD 0#8 ≠ 0#8 →
    ∃ k < un, (vs4.shrink_stk[k]?.getD 0#32).toNat = x
  cleared_below : ∀ l' ≤ l,
    Spec.Arena.arenaWatchLargePairs vs4.watch_stk (watchOff vs4.watch_vec l')
      (watchSize vs4.watch_vec l') = []
  rest_eq : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs4 a = vs0 a

public structure RbClearLmPure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h5 : FullHdr) (vs0 vs5 : ArrVals) (un k : Nat) : Prop where
  hdr_eq : RbHdrEq h0 h5
  hb : SubstHdrBounds h5
  len : ArrLensOk h5 substBinsArrs vs5
  inv_core : SubstCoreInvW F0 F_cur h5 vs5
  wat : DenseWatchLargeOk (h5.set_oom 1#64) vs5
  fuel_eq : h5.fuel = h0.fuel
  alen_eq : h5.arena_len = h0.arena_len
  ar_eq : vs5.arena = vs0.arena
  repr_ok : ReprEquiv F_cur h5.cur_vars.toNat vs5.repr
  k_le : k ≤ un
  un_le : un ≤ h0.max_vars.toNat
  ustk_ok : ∀ i < un,
    (vs5.shrink_stk[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs5.shrink_stk[i]?.getD 0#32).toNat])
  lm_cov : ∀ x < 2 * h0.max_vars.toNat, vs5.lit_mark[x]?.getD 0#8 ≠ 0#8 →
    ∃ i, k ≤ i ∧ i < un ∧ (vs5.shrink_stk[i]?.getD 0#32).toNat = x
  rest_eq : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs5 a = vs0 a

public structure RbEmitPure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h6 : FullHdr) (vs0 vs_u vs6 : ArrVals) (un k : Nat) : Prop where
  fr : DenseHdrFrame h0 h6
  hb : SubstHdrBounds h6
  len : ArrLensOk h6 substBinsArrs vs6
  inv : SubstRewriteInvW F0 F_cur h6 vs6
  wat_oom : DenseWatchLargeOk (h6.set_oom 1#64) vs6
  wat_full : DenseWatchLargeOk h6 vs6
  fl_le : h6.fuel.toNat ≤ h0.fuel.toNat
  alen_eq : h6.arena_len = h0.arena_len
  fred_eq : h6.first_reducible = h0.first_reducible
  ar_eq : vs6.arena = vs0.arena
  repr_ok : ReprEquiv F_cur h6.cur_vars.toNat vs6.repr
  ustk_eq : vs6.shrink_stk = vs_u.shrink_stk
  k_le : k ≤ un
  un_le : un ≤ h0.max_vars.toNat
  ustk_ok : ∀ i < un,
    (vs_u.shrink_stk[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs_u.shrink_stk[i]?.getD 0#32).toNat])
  no_large : ∀ l < 2 * h6.cur_vars.toNat,
    Spec.Arena.arenaWatchLargePairs vs6.watch_stk (watchOff vs6.watch_vec l)
      (watchSize vs6.watch_vec l) = []
  gu_eq : vs6.glue_used = vs0.glue_used

/-! ## 4. Pure Step Transition Lemmas -/

private theorem rb_coreWitnessInv_upd_watches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h1 h2 : FullHdr} {vs1 vs2 : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h1 vs1)
    (hcv : h2.cur_vars = h1.cur_vars) (hinc : h2.inconsistent = h1.inconsistent)
    (hal : h2.arena_len = h1.arena_len) (hcl : h2.cur_level = h1.cur_level)
    (hte : h2.trail_end = h1.trail_end)
    (hva : vs2.values = vs1.values) (hlv : vs2.level = vs1.level)
    (hrs : vs2.reason = vs1.reason) (htr : vs2.trail = vs1.trail)
    (htp : vs2.trail_pos = vs1.trail_pos) (hft : vs2.frame_trail = vs1.frame_trail)
    (har : vs2.arena = vs1.arena)
    (hwat : ModeWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      h2.dense_mode vs2.arena vs2.watch_vec vs2.watch_stk) :
    CoreWitnessInv F0 F_cur h2 vs2 :=
  { ext_sound := hcv.symm ▸ hw.ext_sound
    inconsistent_sound := hinc.symm ▸ hw.inconsistent_sound
    arena := har.symm ▸ hcv.symm ▸ hal.symm ▸ hw.arena, watches := hwat
    cur_level_le := hcl.symm ▸ hte.symm ▸ hw.cur_level_le
    trail_lits_lt := htr.symm ▸ hte.symm ▸ hcv.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := htr.symm ▸ hte.symm ▸ hw.trail_vars_nodup
    vals_domain := hva.symm ▸ hcv.symm ▸ hw.vals_domain
    vals_neg_iff := hva.symm ▸ hcv.symm ▸ hw.vals_neg_iff
    trail_vals_true := hva.symm ▸ htr.symm ▸ hte.symm ▸ hw.trail_vals_true
    vals_pos_on_trail := hva.symm ▸ hlv.symm ▸ htr.symm ▸ hcv.symm ▸ hte.symm ▸ hw.vals_pos_on_trail
    vals_lvl_le := hva.symm ▸ hlv.symm ▸ hcv.symm ▸ hcl.symm ▸ hw.vals_lvl_le
    dec_earliest := hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hte.symm ▸ hw.dec_earliest
    levels_inhabited := hlv.symm ▸ htr.symm ▸ hcl.symm ▸ hte.symm ▸ hw.levels_inhabited
    vals_level0_sound := hva.symm ▸ hlv.symm ▸ hcv.symm ▸ hw.vals_level0_sound
    trail_pos_inv := htp.symm ▸ htr.symm ▸ hte.symm ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hva.symm ▸ hlv.symm ▸ hrs.symm ▸ hcv.symm ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hft.symm ▸ hcl.symm ▸ hte.symm ▸ hw.frame_trail_lt
    frame_trail_mono := hft.symm ▸ hcl.symm ▸ hw.frame_trail_mono
    frame_trail_before_lt := hft.symm ▸ hlv.symm ▸ htr.symm ▸ hcl.symm ▸ hw.frame_trail_before_lt
    reason_inv := htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hva.symm ▸
      hte.symm ▸ hcv.symm ▸ hal.symm ▸ hw.reason_inv
    reason_lit_mem := htr.symm ▸ hrs.symm ▸ har.symm ▸ hte.symm ▸ hw.reason_lit_mem
    srch_ok := har.symm ▸ hal.symm ▸ hw.srch_ok }

public theorem rb_sz0_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out : ArrVals} {l un : Nat}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l un)
    (hl_lt : l < 2 * h0.cur_vars.toNat) (hsz0 : watchSize vs_out.watch_vec l = 0) :
    let vs1 := { vs_out with watch_vec := vs_out.watch_vec.set (2 * l) 0#32 }
    RbOuterPure F0 F_cur h0 h_out vs0 vs1 (l + 1) un := by
  have hfr := rbHdrEq_denseFrame ho.hdr_eq
  have hmv : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hwvl : vs_out.watch_vec.length = 4 * h0.max_vars.toNat := by
    rw [← hmv]; exact ho.len .watch_vec (by decide)
  have hcv_le := ho.hb.dense.cur_vars_le
  have hl_o : l < 2 * h_out.cur_vars.toNat := by rw [hfr.cur_vars]; exact hl_lt
  let wv1 := vs_out.watch_vec.set (2 * l) 0#32
  let vs1 := { vs_out with watch_vec := wv1 }
  have hlen1 : ArrLensOk h_out substBinsArrs vs1 := fun a ha => by
    by_cases hwv : a = .watch_vec
    · subst hwv; change wv1.length = 4 * h_out.max_vars.toNat; rw [List.length_set, hwvl, hmv]
    · have : vs1 a = vs_out a := by cases a <;> first | rfl | exact absurd rfl hwv
      rw [this]; exact ho.len a ha
  have hwat_z : WatchesInv F_cur h_out.cur_vars.toNat h_out.arena_len.toNat h_out.wlen.toNat
      vs_out.arena wv1 vs_out.watch_stk :=
    watchesInv_zero_off (rb_outer_watches ho.inv_core) hcv_le (by rw [hwvl, hmv]) hl_o hsz0
  have hw1 : CoreWitnessInv F0 F_cur h_out vs1 :=
    rb_coreWitnessInv_upd_watches ho.inv_core.witness rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl
      (by unfold ModeWatchesInv; simp only [ho.inv_core.dense_zero, ↓reduceIte]; exact hwat_z)
  have hother : ∀ l', l' < 2 * h_out.cur_vars.toNat → l' ≠ l →
      Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (watchOff wv1 l') (watchSize wv1 l') =
      Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (watchOff vs_out.watch_vec l')
        (watchSize vs_out.watch_vec l') := by
    intro l' _ hne
    have ho' : watchOff wv1 l' = watchOff vs_out.watch_vec l' := by
      unfold watchOff; dsimp only [wv1]; rw [List.getElem?_set_ne (by omega)]
    have hs' : watchSize wv1 l' = watchSize vs_out.watch_vec l' := by
      unfold watchSize; dsimp only [wv1]; rw [List.getElem?_set_ne (by omega)]
    rw [ho', hs']
  have hl_nil : Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (watchOff wv1 l)
      (watchSize wv1 l) = [] := by
    have hs' : watchSize wv1 l = 0 := by
      unfold watchSize; dsimp only [wv1]; rw [List.getElem?_set_ne (by omega)]; exact hsz0
    rw [hs']; rfl
  have hwat_lg : DenseWatchLargeOk (h_out.set_oom 1#64) vs1 := by
    refine denseWatchLargeOk_set_oom_of_sublist ho.wat rfl rfl rfl rfl fun l' hl' => ?_
    by_cases hll : l' = l
    · subst hll; change (Spec.Arena.arenaWatchLargePairs vs_out.watch_stk _ _).Sublist _
      rw [hl_nil]; exact List.nil_sublist _
    · change (Spec.Arena.arenaWatchLargePairs vs_out.watch_stk _ _).Sublist _
      rw [hother l' hl' hll]; exact List.Sublist.refl _
  exact
    ⟨ho.hdr_eq, ho.hb, hlen1, ⟨hw1, ho.inv_core.cur_level_zero, ho.inv_core.arena_nodup,
      ho.inv_core.dense_zero⟩, hwat_lg, ho.oom_z, ho.fuel_eq, ho.alen_eq, ho.ar_eq,
     ho.repr_ok, by omega, ho.un_le, ho.ustk_ok, ho.lm_cov,
     fun l' hl' => by
       by_cases hll : l' = l
       · subst hll; exact hl_nil
       · change Spec.Arena.arenaWatchLargePairs vs_out.watch_stk _ _ = []
         rw [hother l' (by rw [hfr.cur_vars]; omega) hll]; exact ho.cleared_below l' (by omega),
     fun a ha hnot => by
       have : vs1 a = vs_out a := by cases a <;> first | rfl | exact absurd (by decide) hnot
       rw [this]; exact ho.rest_eq a ha hnot⟩

public theorem rb_inner1_init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out : ArrVals} {l un : Nat}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l un) (hl_lt : l < 2 * h0.cur_vars.toNat) :
    let off := watchOff vs_out.watch_vec l
    let sz := watchSize vs_out.watch_vec l
    off + sz ≤ h_out.wlen.toNat ∧
    RbInner1Pure F_cur h_out h_out vs_out vs_out l off sz 0 un off off := by
  have hfr := rbHdrEq_denseFrame ho.hdr_eq
  have hmv : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hwat := rb_outer_watches ho.inv_core
  have hl' : l < 2 * h_out.cur_vars.toNat := by rw [hfr.cur_vars]; exact hl_lt
  refine ⟨hwat.layout.bounds l hl',
    rbHdrEq_refl h_out, rfl, ho.oom_z, ho.len, rfl, rfl, fun _ _ _ => rfl,
    Nat.le_refl _, Nat.le_refl _, Nat.le_add_right _ _, Nat.zero_le _,
    by rw [hmv]; exact ho.un_le,
    fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, fun _ h1 h2 => by omega,
    fun _ h => by omega, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]; exact hwat.slices l hl'
  · rw [Nat.sub_self]; exact .empty
  · intro k hk; rw [hfr.cur_vars]; exact ho.ustk_ok k hk
  · intro x hx hnz; rw [hmv] at hx; exact ho.lm_cov x hx hnz

public theorem rb_nonbin_drop_step {F_cur : List (List Nat)} {h_out h1 : FullHdr}
    {vs_out vs1 : ArrVals} {l off sz dn un p q : Nat} {w0 : BitVec 32}
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz dn un p q)
    (hp_lt : p < off + sz) (hw0_eq : vs_out.watch_stk[p]? = some w0)
    (hfl0 : (w0 &&& 0x80000000#32) = 0#32) :
    let p' := if p + 1 < off + sz then p + 2 else p + 1
    RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz dn un p' q := by
  have hw0_s : vs_out.watch_stk[p]?.getD 0#32 = w0 := by rw [hw0_eq, Option.getD_some]
  have hfl0' : (vs_out.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
    rw [hw0_s]; exact hfl0
  obtain ⟨hrem2, heq1⟩ := watchSlice_drop_large hin.rem (by omega) hfl0'
  by_cases hp1 : p + 1 < off + sz
  · simp only [hp1, ↓reduceIte]
    have hrem' : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
        vs_out.watch_stk l (p + 2) (off + sz - (p + 2)) := by
      have h := hrem2 (by omega)
      have hp_eq : p + 1 + 1 = p + 2 := by omega
      have hs_eq : off + sz - p - 2 = off + sz - (p + 2) := by omega
      have hp_rem : p + 1 < p + (off + sz - p) := by omega
      simpa only [hp_eq, hs_eq] using hrem2 hp_rem
    exact ⟨hin.hdr_eq, hin.wlen_eq, hin.oom_z, hin.len, hin.wvec_eq, hin.repr_eq, hin.rest_eq,
      hin.q_lo, by have := hin.qp; omega, by omega, hin.dn_le, hin.un_le,
      fun idx hidx => hin.tail_eq idx (by omega), hin.out_eq, hrem', hin.kept, hin.kept_bin,
      hin.dbuf_ok, hin.ustk_ok, hin.lm_cov⟩
  · have hsz_p : off + sz - p = 1 := heq1 (by omega)
    simp only [hp1, ↓reduceIte]
    exact ⟨hin.hdr_eq, hin.wlen_eq, hin.oom_z, hin.len, hin.wvec_eq, hin.repr_eq, hin.rest_eq,
      hin.q_lo, by have := hin.qp; omega, by omega, hin.dn_le, hin.un_le,
      fun idx hidx => hin.tail_eq idx (by omega), hin.out_eq,
      (by rw [show off + sz - (p + 1) = 0 by omega]; exact .empty),
      hin.kept, hin.kept_bin, hin.dbuf_ok, hin.ustk_ok, hin.lm_cov⟩

public theorem rb_bin_prep {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out h1 : FullHdr} {vs0 vs_out vs1 : ArrVals} {l off sz dn un_out un p q : Nat}
    {w0 : BitVec 32}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l un_out)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz dn un p q)
    (hl_lt : l < 2 * h_out.cur_vars.toNat) (hp_lt : p < off + sz)
    (hw0_eq : vs_out.watch_stk[p]? = some w0) (hfl_ne : (w0 &&& 0x80000000#32) ≠ 0#32) :
    let ot := w0 &&& 0x7FFFFFFF#32
    let rot := vs1.repr[ot.toNat]?.getD 0#32
    let rl := vs_out.repr[l]?.getD 0#32
    w0 ≠ 0xFFFFFFFF#32 ∧ ot.toNat < 2 * h_out.cur_vars.toNat ∧
    rot.toNat < 2 * h_out.cur_vars.toNat ∧ rl.toNat < 2 * h_out.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l, ot.toNat]) ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, rot.toNat]) ∧
    WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      vs_out.watch_stk l (p + 1) (off + sz - (p + 1)) := by
  obtain ⟨w0', hw0_s, _, hne_ff, hot_lt, hent_bin, hrem_next, _⟩ :=
    watchSlice_step_bin hin.rem (by omega) (by rw [hw0_eq, Option.getD_some]; exact hfl_ne)
  have hw0_id : w0' = w0 := Option.some.inj (hw0_s.symm.trans hw0_eq)
  rcases hw0_id with rfl
  let ot := w0' &&& 0x7FFFFFFF#32
  have hrot_eq : vs1.repr[ot.toNat]?.getD 0#32 = vs_out.repr[ot.toNat]?.getD 0#32 := by
    rw [hin.repr_eq]
  have hrot_lt : (vs1.repr[ot.toNat]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat := by
    rw [hrot_eq]; exact reprEquiv_lt ho.repr_ok hot_lt
  have hrl_lt : (vs_out.repr[l]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat :=
    reprEquiv_lt ho.repr_ok hl_lt
  have hrot_eqv : LitEquiv (cnfOfClauses F_cur) ot.toNat (vs1.repr[ot.toNat]?.getD 0#32).toNat := by
    rw [hrot_eq]; exact reprEquiv_litEquiv ho.repr_ok hot_lt
  have hrl_eqv : LitEquiv (cnfOfClauses F_cur) l (vs_out.repr[l]?.getD 0#32).toNat :=
    reprEquiv_litEquiv ho.repr_ok hl_lt
  refine ⟨hne_ff, hot_lt, hrot_lt, hrl_lt, hent_bin,
    entails_bin_subst hrl_eqv hrot_eqv hent_bin, ?_⟩
  rw [show off + sz - (p + 1) = off + sz - p - 1 by omega]; exact hrem_next

public theorem rb_inner1_set_flags {F_cur : List (List Nat)} {h_out h1 : FullHdr}
    {vs_out vs1 : ArrVals} {l off sz dn un p q : Nat} {fl' : List (BitVec 32)}
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz dn un p q)
    (hfl' : fl'.length = vs1.flags.length) :
    RbInner1Pure F_cur h_out h1 vs_out { vs1 with flags := fl' } l off sz dn un p q :=
  ⟨hin.hdr_eq, hin.wlen_eq, hin.oom_z,
   fun a ha => by
     cases a with
     | flags => exact hfl'.trans (hin.len .flags (by decide))
     | _ => exact hin.len _ ha,
   hin.wvec_eq, hin.repr_eq,
   fun a ha hnot => by
     have hne : a ≠ .flags := fun h => hnot (h ▸ by decide)
     have heq : ({ vs1 with flags := fl' } : ArrVals) a = vs1 a := by
       cases a <;> first | exact False.elim (hne rfl) | rfl
     rw [heq]; exact hin.rest_eq a ha hnot,
   hin.q_lo, hin.qp, hin.p_hi, hin.dn_le, hin.un_le, hin.tail_eq, hin.out_eq, hin.rem,
   hin.kept, hin.kept_bin, hin.dbuf_ok, hin.ustk_ok, hin.lm_cov⟩

public theorem rb_bin_drop_step {F_cur : List (List Nat)} {h_out h1 : FullHdr}
    {vs_out vs1 : ArrVals} {l off sz dn un p q : Nat} {nb' : BitVec 64}
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz dn un p q)
    (hp_lt : p < off + sz)
    (hrem_p1 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      vs_out.watch_stk l (p + 1) (off + sz - (p + 1))) :
    RbInner1Pure F_cur h_out (h1.set_num_binary nb') vs_out vs1 l off sz dn un (p + 1) q :=
  ⟨rbHdrEq_set_num_binary hin.hdr_eq nb', hin.wlen_eq, hin.oom_z,
   fun a ha => by rw [expectedArrLen_congr_hdr (h := h1) (h' := h1.set_num_binary nb') rfl]
                  exact hin.len a ha,
   hin.wvec_eq, hin.repr_eq, hin.rest_eq, hin.q_lo, by have := hin.qp; omega, by omega,
   hin.dn_le, hin.un_le, fun idx hidx => hin.tail_eq idx (by omega), hin.out_eq, hrem_p1,
   hin.kept, hin.kept_bin, hin.dbuf_ok, hin.ustk_ok, hin.lm_cov⟩

public theorem rb_bin_unit_step {F_cur : List (List Nat)} {h_out h1 : FullHdr}
    {vs_out vs1 : ArrVals} {l off sz dn un p q : Nat} {rl : BitVec 32} {nb' : BitVec 64}
    (hb_out : SubstHdrBounds h_out)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz dn un p q)
    (hp_lt : p < off + sz) (hun_lt : un < h_out.max_vars.toNat)
    (hrl_lt : rl.toNat < 2 * h_out.cur_vars.toNat)
    (hent_unit : (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat]))
    (hrem_p1 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      vs_out.watch_stk l (p + 1) (off + sz - (p + 1))) :
    let lm' := vs1.lit_mark.set rl.toNat 1#8
    let us' := vs1.shrink_stk.set un rl
    RbInner1Pure F_cur h_out (h1.set_num_binary nb') vs_out
      { vs1 with lit_mark := lm', shrink_stk := us' } l off sz dn (un + 1) (p + 1) q := by
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hmv1 : h1.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
  have hlml1 : vs1.lit_mark.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact hin.len .lit_mark (by decide)
  have husl1 : vs1.shrink_stk.length = h_out.max_vars.toNat := by
    change (vs1.get .shrink_stk).length = expectedArrLen h_out .shrink_stk
    rw [← expectedArrLen_congr_hdr hfr1.cfg]; exact hin.len .shrink_stk (by decide)
  have hcv_le := hb_out.dense.cur_vars_le
  let lm' := vs1.lit_mark.set rl.toNat 1#8
  let us' := vs1.shrink_stk.set un rl
  let vs2 : ArrVals := { vs1 with lit_mark := lm', shrink_stk := us' }
  have hlen2 : ArrLensOk (h1.set_num_binary nb') substBinsArrs vs2 := fun a ha => by
    by_cases hlm : a = .lit_mark
    · subst hlm; change lm'.length = 2 * h1.max_vars.toNat
      dsimp only [lm']; rw [List.length_set, hlml1, hmv1]
    · by_cases hus : a = .shrink_stk
      · subst hus
        change us'.length = expectedArrLen (h1.set_num_binary nb') .shrink_stk
        dsimp only [expectedArrLen, us']
        rw [List.length_set, husl1, ← hmv1]; rfl
      · have : vs2 a = vs1 a := by
          cases a <;> first | rfl | exact absurd rfl hlm | exact absurd rfl hus
        rw [this, expectedArrLen_congr_hdr (h := h1) (h' := h1.set_num_binary nb') rfl]
        exact hin.len a ha
  have hustk2 : ∀ k < un + 1,
      (us'[k]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(us'[k]?.getD 0#32).toNat]) := by
    intro k hk; dsimp only [us']
    by_cases hku : k = un
    · subst hku; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact ⟨hrl_lt, hent_unit⟩
    · rw [List.getElem?_set_ne (Ne.symm hku)]; exact hin.ustk_ok k (by omega)
  have hlm2 : ∀ x < 2 * h_out.max_vars.toNat, lm'[x]?.getD 0#8 ≠ 0#8 →
      ∃ k < un + 1, (us'[k]?.getD 0#32).toNat = x := by
    intro x hx hnz; dsimp only [lm', us'] at hnz ⊢
    by_cases hxr : x = rl.toNat
    · subst hxr; refine ⟨un, by omega, ?_⟩
      rw [List.getElem?_set_self (by omega), Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hxr)] at hnz
      obtain ⟨k, hk, heq⟩ := hin.lm_cov x hx hnz
      refine ⟨k, by omega, ?_⟩; rw [List.getElem?_set_ne (by omega)]; exact heq
  exact ⟨rbHdrEq_set_num_binary hin.hdr_eq nb', hin.wlen_eq, hin.oom_z, hlen2, hin.wvec_eq,
    hin.repr_eq,
    fun a ha hnot => by
      have : vs2 a = vs1 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact hin.rest_eq a ha hnot,
    hin.q_lo, by have := hin.qp; omega, by omega, hin.dn_le, by omega,
    fun idx hidx => hin.tail_eq idx (by omega), hin.out_eq, hrem_p1, hin.kept, hin.kept_bin,
    hin.dbuf_ok, hustk2, hlm2⟩

private theorem bv32_mask31_of_lt {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x &&& 0x7FFFFFFF#32) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 31).trans (Nat.mod_eq_of_lt hx)

private theorem bv32_set31_mask31 {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    ((x ||| 0x80000000#32) &&& 0x7FFFFFFF#32) = x := by
  rw [BitVec.and_or_distrib_right, bv32_mask31_of_lt hx]
  have hz : (0x80000000#32 &&& 0x7FFFFFFF#32) = 0#32 := by decide
  rw [hz, BitVec.or_zero]

public theorem rb_bin_keep_same_step {F_cur : List (List Nat)} {h_out h1 : FullHdr}
    {vs_out vs1 : ArrVals} {l off sz dn un p q : Nat} {dst rot : BitVec 32}
    (hb_out : SubstHdrBounds h_out)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz dn un p q)
    (hdst_def : dst = (rot &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
    (hp_lt : p < off + sz) (hend_le : off + sz ≤ h_out.wcap.toNat)
    (hrot_lt : rot.toNat < 2 * h_out.cur_vars.toNat)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause (cnfClause [l, rot.toNat]))
    (hrem_p1 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      vs_out.watch_stk l (p + 1) (off + sz - (p + 1))) :
    let ws2 := vs1.watch_stk.set q dst
    RbInner1Pure F_cur h_out h1 vs_out { vs1 with watch_stk := ws2 } l off sz dn un (p + 1)
      (q + 1) := by
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
  have hwsl1 : vs1.watch_stk.length = h_out.wcap.toNat := by
    rw [← hwc1]; exact hin.len .watch_stk (by decide)
  have hcv_le := hb_out.dense.cur_vars_le
  have hmx := hb_out.dense.max_vars_lt; unfold dimacsBound at hmx
  have hrot_mask : (rot &&& 0x7FFFFFFF#32) = rot := bv32_mask31_of_lt (by omega)
  have hdst_lit : (dst &&& 0x7FFFFFFF#32) = rot := by
    rw [hdst_def, hrot_mask]; exact bv32_set31_mask31 (by omega)
  have hdst_fl : (dst &&& 0x80000000#32) ≠ 0#32 := by
    rw [hdst_def]; intro h; have := congrArg (·.getLsbD 31) h; simp at this
  have hdst_ne : dst ≠ 0xFFFFFFFF#32 := by
    intro heq
    have hrot_ff : (dst &&& 0x7FFFFFFF#32).toNat = 0x7FFFFFFF := by rw [heq]; rfl
    rw [hdst_lit] at hrot_ff; omega
  have hq_lo := hin.q_lo; have hqp := hin.qp
  let ws2 := vs1.watch_stk.set q dst
  let vs2 : ArrVals := { vs1 with watch_stk := ws2 }
  have hlen2 : ArrLensOk h1 substBinsArrs vs2 := fun a ha => by
    cases a with
    | watch_stk =>
      change ws2.length = h1.wcap.toNat; dsimp only [ws2]; rw [List.length_set, hwsl1, hwc1]
    | _ => exact hin.len _ ha
  have hkept2 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      ws2 l off (q + 1 - off) := by
    rw [show q + 1 - off = (q - off) + 1 by omega]
    exact wsAppendBin (Nat.le_refl _) (fun _ r => r)
      (fun idx hidx => by dsimp only [ws2]; rw [List.getElem?_set_ne (by omega)])
      hin.kept
      (by dsimp only [ws2]; rw [show off + (q - off) = q by omega]
          exact List.getElem?_set_self (by omega))
      hdst_fl hdst_ne (by rw [hdst_lit]; exact hrot_lt) (by rw [hdst_lit]; exact hent_bin)
  have hkbin2 : ∀ idx, off ≤ idx → idx < q + 1 →
      (ws2[idx]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
    intro idx hi1 hi2; dsimp only [ws2]
    by_cases hq : idx = q
    · subst hq; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hdst_fl
    · rw [List.getElem?_set_ne (Ne.symm hq)]; exact hin.kept_bin idx hi1 (by omega)
  exact ⟨hin.hdr_eq, hin.wlen_eq, hin.oom_z, hlen2, hin.wvec_eq, hin.repr_eq,
    fun a ha hnot => by
      have : vs2 a = vs1 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact hin.rest_eq a ha hnot,
    by omega, by omega, by omega, hin.dn_le, hin.un_le,
    fun idx hidx => by
      dsimp only [vs2, ws2]; rw [List.getElem?_set_ne (by omega)]; exact hin.tail_eq idx (by omega),
    fun idx hidx => by
      dsimp only [vs2, ws2]; rw [List.getElem?_set_ne (by omega)]; exact hin.out_eq idx hidx,
    hrem_p1, hkept2, hkbin2, hin.dbuf_ok, hin.ustk_ok, hin.lm_cov⟩

public theorem rb_bin_keep_buf_step {F_cur : List (List Nat)} {h_out h1 : FullHdr}
    {vs_out vs1 : ArrVals} {l off sz dn un p q : Nat} {dst rot : BitVec 32}
    (hb_out : SubstHdrBounds h_out)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz dn un p q)
    (hdst_def : dst = (rot &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
    (hp_lt : p < off + sz) (hdn_lt : dn < h_out.scratch_cap.toNat)
    (hrot_lt : rot.toNat < 2 * h_out.cur_vars.toNat)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs_out.repr[l]?.getD 0#32).toNat, rot.toNat]))
    (hrem_p1 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      vs_out.watch_stk l (p + 1) (off + sz - (p + 1))) :
    let db2 := vs1.scratch_buf.set dn dst
    RbInner1Pure F_cur h_out h1 vs_out { vs1 with scratch_buf := db2 } l off sz (dn + 1) un
      (p + 1) q := by
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hsc1 : h1.scratch_cap = h_out.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr1.cfg
  have hdbl1 : vs1.scratch_buf.length = h_out.scratch_cap.toNat := by
    rw [← hsc1]; exact hin.len .scratch_buf (by decide)
  have hmx := hb_out.dense.max_vars_lt; have hcv_le := hb_out.dense.cur_vars_le
  unfold dimacsBound at hmx
  have hrot_mask : (rot &&& 0x7FFFFFFF#32) = rot := bv32_mask31_of_lt (by omega)
  have hdst_lit : (dst &&& 0x7FFFFFFF#32) = rot := by
    rw [hdst_def, hrot_mask]; exact bv32_set31_mask31 (by omega)
  have hdst_fl : (dst &&& 0x80000000#32) ≠ 0#32 := by
    rw [hdst_def]; intro h; have := congrArg (·.getLsbD 31) h; simp at this
  have hdst_ne : dst ≠ 0xFFFFFFFF#32 := by
    intro heq
    have hrot_ff : (dst &&& 0x7FFFFFFF#32).toNat = 0x7FFFFFFF := by rw [heq]; rfl
    rw [hdst_lit] at hrot_ff; omega
  let db2 := vs1.scratch_buf.set dn dst
  let vs2 : ArrVals := { vs1 with scratch_buf := db2 }
  have hlen2 : ArrLensOk h1 substBinsArrs vs2 := fun a ha => by
    cases a with
    | scratch_buf =>
      change db2.length = h1.scratch_cap.toNat
      dsimp only [db2]; rw [List.length_set, hdbl1, hsc1]
    | _ => exact hin.len _ ha
  have hdb2 : RbDbufOk F_cur h_out vs2 (vs_out.repr[l]?.getD 0#32).toNat (dn + 1) := by
    intro i hi; dsimp only [vs2, db2]
    by_cases hid : i = dn
    · subst hid; rw [List.getElem?_set_self (by omega), Option.getD_some]
      exact ⟨hdst_fl, hdst_ne, by rw [hdst_lit]; exact hrot_lt, by rw [hdst_lit]; exact hent_bin⟩
    · rw [List.getElem?_set_ne (Ne.symm hid)]; exact hin.dbuf_ok i (by omega)
  exact ⟨hin.hdr_eq, hin.wlen_eq, hin.oom_z, hlen2, hin.wvec_eq, hin.repr_eq,
    fun a ha hnot => by
      have : vs2 a = vs1 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact hin.rest_eq a ha hnot,
    hin.q_lo, by have := hin.qp; omega, by omega, by omega, hin.un_le,
    fun idx hidx => hin.tail_eq idx (by omega), hin.out_eq, hrem_p1, hin.kept, hin.kept_bin,
    hdb2, hin.ustk_ok, hin.lm_cov⟩

public theorem rb_inner1_to_trim {F_cur : List (List Nat)} {h_out h1 : FullHdr}
    {vs_out vs1 : ArrVals} {l off sz dn un p q : Nat}
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz dn un p q) (hqp : q ≤ off + sz) :
    RbTrimPure h_out h1 h1 vs_out vs1 vs1 q off sz q :=
  ⟨hin.hdr_eq, hin.wlen_eq, hin.oom_z, hin.len, hin.wvec_eq, hin.repr_eq, rfl, rfl, rfl, rfl,
   hin.rest_eq, Nat.le_refl _, hqp, fun _ _ => rfl⟩

public theorem rb_trim_step {h_out h1 h3 : FullHdr} {vs_out vs1 vs3 : ArrVals}
    {q_n off sz ci3 : Nat} (ht : RbTrimPure h_out h1 h3 vs_out vs1 vs3 q_n off sz ci3)
    (hci3_lt : ci3 < off + sz) :
    RbTrimPure h_out h1 h3 vs_out vs1
      { vs3 with watch_stk := vs3.watch_stk.set ci3 0xFFFFFFFF#32 } q_n off sz (ci3 + 1) := by
  have hfr := rbHdrEq_denseFrame ht.hdr_eq
  have hwc : h3.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr.cfg
  have hwsl : vs3.watch_stk.length = h_out.wcap.toNat := by
    rw [← hwc]; exact ht.len .watch_stk (by decide)
  let vs' : ArrVals := { vs3 with watch_stk := vs3.watch_stk.set ci3 0xFFFFFFFF#32 }
  have hlen' : ArrLensOk h3 substBinsArrs vs' := fun a ha => by
    cases a with
    | watch_stk =>
      change (vs3.watch_stk.set ci3 0xFFFFFFFF#32).length = h3.wcap.toNat
      rw [List.length_set, hwsl, hwc]
    | _ => exact ht.len _ ha
  exact ⟨ht.hdr_eq, ht.wlen_eq, ht.oom_z, hlen', ht.wvec_eq, ht.repr_eq, ht.lm_eq, ht.ustk_eq,
    ht.dbuf_eq, ht.nb_eq,
    fun a ha hnot => by
      have : vs' a = vs3 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact ht.rest_eq a ha hnot,
    by have := ht.ci3_lo; omega, by omega, fun idx hidx => by
      have hne : ci3 ≠ idx := by have := ht.ci3_lo; omega
      dsimp only [vs']; rw [List.getElem?_set_ne hne]; exact ht.out_eq idx hidx⟩

public theorem rb_trim_commit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out h1 h3 : FullHdr} {vs0 vs_out vs1 vs3 : ArrVals}
    {l dn un_out un p q ci3 : Nat} {wu4 : BitVec 64}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l un_out)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l (watchOff vs_out.watch_vec l)
      (watchSize vs_out.watch_vec l) dn un p q)
    (ht : RbTrimPure h_out h1 h3 vs_out vs1 vs3 q (watchOff vs_out.watch_vec l)
      (watchSize vs_out.watch_vec l) ci3)
    (hl_lt : l < 2 * h0.cur_vars.toNat) (hq_hi : q ≤ watchOff vs_out.watch_vec l +
      watchSize vs_out.watch_vec l) :
    let off := watchOff vs_out.watch_vec l
    let h4 := h3.set_wusable wu4
    let wv4 := if q = off then (vs3.watch_vec.set (2 * l) 0#32).set (2 * l + 1) 0#32
      else vs3.watch_vec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))
    let vs4 : ArrVals := { vs3 with watch_vec := wv4 }
    RbPushPure F0 F_cur h0 h4 vs0 vs4 l (vs_out.repr[l]?.getD 0#32).toNat dn un 0 := by
  let off := watchOff vs_out.watch_vec l
  let sz := watchSize vs_out.watch_vec l
  let h4 := h3.set_wusable wu4
  let wv4 := if q = off then (vs3.watch_vec.set (2 * l) 0#32).set (2 * l + 1) 0#32
    else vs3.watch_vec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))
  let vs4 : ArrVals := { vs3 with watch_vec := wv4 }
  have heq04 : RbHdrEq h0 h4 :=
    rbHdrEq_trans ho.hdr_eq (rbHdrEq_set_wusable ht.hdr_eq wu4)
  have hfr04 := rbHdrEq_denseFrame heq04
  have hfr_o3 := rbHdrEq_denseFrame ht.hdr_eq
  have hfr_o4 := rbHdrEq_denseFrame (rbHdrEq_set_wusable ht.hdr_eq wu4)
  have hwl4 : h4.wlen = h_out.wlen := ht.wlen_eq
  have hwc_o : h_out.wcap = h0.wcap := congrArg FullHdrCfg.wcap (rbHdrEq_denseFrame ho.hdr_eq).cfg
  have hb4 : SubstHdrBounds h4 := rbHdrEq_bounds (rbHdrEq_set_wusable ht.hdr_eq wu4) ho.hb
    (by change h4.wlen.toNat ≤ h_out.wcap.toNat; rw [hwl4]; exact ho.hb.dense.wlen_le)
  have hmv3 : h3.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr_o3.cfg
  have hmv4 : h4.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr_o4.cfg
  have hmv_o : h_out.max_vars = h0.max_vars :=
    congrArg FullHdrCfg.max_vars (rbHdrEq_denseFrame ho.hdr_eq).cfg
  have hmv04 : h4.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr04.cfg
  have hsc04 : h4.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr04.cfg
  have hwvl3 : vs3.watch_vec.length = 4 * h_out.max_vars.toNat := by
    rw [← hmv3]; exact ht.len .watch_vec (by decide)
  have hwv4_len : wv4.length = 4 * h_out.max_vars.toNat := by
    dsimp only [wv4]; split <;> simp [hwvl3]
  have hlen4 : ArrLensOk h4 substBinsArrs vs4 := fun a ha => by
    by_cases hwv : a = .watch_vec
    · subst hwv
      change wv4.length = 4 * h4.max_vars.toNat
      rw [hwv4_len, hmv4]
    · have : vs4 a = vs3 a := by cases a <;> first | rfl | exact absurd rfl hwv
      rw [this, expectedArrLen_congr_hdr (h := h3) (h' := h4) rfl]; exact ht.len a ha
  have hl_o : l < 2 * h_out.cur_vars.toNat := by rw [← hfr_o4.cur_vars, hfr04.cur_vars]; exact hl_lt
  have hcv_le := ho.hb.dense.cur_vars_le
  have hwc := ho.hb.dense.wcap_lt; unfold dimacsBound at hwc
  have hrefl : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  have hslice4 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      vs3.watch_stk l off (q - off) :=
    watchSliceOk_mono hrefl (Nat.le_refl _) (fun _ r => r)
      (fun idx hidx => ht.out_eq (off + idx) (Or.inl (by omega))) hin.kept
  have hout4 : ∀ idx, (idx < off ∨ off + sz ≤ idx) →
      vs3.watch_stk[idx]? = vs_out.watch_stk[idx]? := fun idx hidx => by
    have hidx' : idx < q ∨ off + sz ≤ idx :=
      hidx.elim (fun h1 => Or.inl (by have := hin.q_lo; omega)) Or.inr
    rw [ht.out_eq idx hidx']; exact hin.out_eq idx hidx
  have hwat_out := rb_outer_watches ho.inv_core
  have hwat_base : WatchesInv F_cur h_out.cur_vars.toNat h_out.arena_len.toNat h_out.wlen.toNat
      vs_out.arena (vs3.watch_vec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) vs3.watch_stk := by
    rw [ht.wvec_eq]
    exact watchesInv_update_slice hwat_out hcv_le (by rw [← ht.wvec_eq]; exact hwvl3)
      hl_o hin.q_lo hq_hi hout4 hslice4
  have hwat4 : WatchesInv F_cur h_out.cur_vars.toNat h_out.arena_len.toNat h_out.wlen.toNat
      vs_out.arena wv4 vs3.watch_stk := by
    dsimp only [wv4]
    split
    · next hqoff =>
      have hsub : vs3.watch_vec.set (2 * l + 1) (BitVec.ofNat 32 (q - off)) =
          vs3.watch_vec.set (2 * l + 1) 0#32 := by rw [hqoff, Nat.sub_self]
      have hcomm : (vs3.watch_vec.set (2 * l) 0#32).set (2 * l + 1) 0#32 =
          (vs3.watch_vec.set (2 * l + 1) 0#32).set (2 * l) 0#32 := by
        rw [List.set_comm]; omega
      rw [hcomm]; rw [hsub] at hwat_base
      have hsz0 : watchSize (vs3.watch_vec.set (2 * l + 1) 0#32) l = 0 := by
        unfold watchSize; rw [List.getElem?_set_self (by omega)]; rfl
      exact watchesInv_zero_off hwat_base hcv_le (by rw [List.length_set]; exact hwvl3) hl_o hsz0
    · exact hwat_base
  have hrest4 : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs4 a = vs0 a := fun a ha hnot => by
    have : vs4 a = vs3 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
    rw [this]; exact (ht.rest_eq a ha hnot).trans (ho.rest_eq a ha hnot)
  have har_o : vs4.arena = vs_out.arena :=
    (hrest4 .arena (by decide) (by decide)).trans (ho.rest_eq .arena (by decide) (by decide)).symm
  have hw4 : CoreWitnessInv F0 F_cur h_out vs4 :=
    rb_coreWitnessInv_upd_watches ho.inv_core.witness rfl rfl rfl rfl rfl
      ((hrest4 .values (by decide) (by decide)).trans
        (ho.rest_eq .values (by decide) (by decide)).symm)
      ((hrest4 .level (by decide) (by decide)).trans
        (ho.rest_eq .level (by decide) (by decide)).symm)
      ((hrest4 .reason (by decide) (by decide)).trans
        (ho.rest_eq .reason (by decide) (by decide)).symm)
      ((hrest4 .trail (by decide) (by decide)).trans
        (ho.rest_eq .trail (by decide) (by decide)).symm)
      ((hrest4 .trail_pos (by decide) (by decide)).trans
        (ho.rest_eq .trail_pos (by decide) (by decide)).symm)
      ((hrest4 .frame_trail (by decide) (by decide)).trans
        (ho.rest_eq .frame_trail (by decide) (by decide)).symm)
      har_o
      (by unfold ModeWatchesInv; simp only [ho.inv_core.dense_zero, ↓reduceIte]
          rw [har_o]; exact hwat4)
  have hht := ht.hdr_eq
  unfold RbHdrEq at hht
  have hinc4 : h4.inconsistent = h_out.inconsistent := by
    dsimp only [h4]; rw [hht]; cases h_out; rfl
  have hal4 : h4.arena_len = h_out.arena_len := by
    dsimp only [h4]; rw [hht]; cases h_out; rfl
  have hdm4 : h4.dense_mode = h_out.dense_mode := by
    dsimp only [h4]; rw [hht]; cases h_out; rfl
  have hcl4 : h4.cur_level = h_out.cur_level := by
    dsimp only [h4]; rw [hht]; cases h_out; rfl
  have hte4 : h4.trail_end = h_out.trail_end := by
    dsimp only [h4]; rw [hht]; cases h_out; rfl
  have har_o : vs4.arena = vs_out.arena :=
    (hrest4 .arena (by decide) (by decide)).trans (ho.rest_eq .arena (by decide) (by decide)).symm
  have hinv4 : SubstCoreInvW F0 F_cur h4 vs4 :=
    { witness := coreWitnessInv_congr_hdr hfr_o4.cur_vars hinc4 hal4 hwl4 hdm4 hcl4 hte4 hw4
      cur_level_zero := hcl4.trans ho.inv_core.cur_level_zero
      arena_nodup := by rw [hal4, har_o]; exact ho.inv_core.arena_nodup
      dense_zero := hdm4.trans ho.inv_core.dense_zero }
  have hsc_o4 : h4.scratch_cap = h_out.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr_o4.cfg
  have hfl_o4 : h4.fuel = h_out.fuel := by dsimp only [h4]; rw [hht]; cases h_out; rfl
  have hcleared4 : ∀ l' ≤ l,
      Spec.Arena.arenaWatchLargePairs vs4.watch_stk (watchOff vs4.watch_vec l')
        (watchSize vs4.watch_vec l') = [] := by
    intro l' hl'
    by_cases hll : l' = l
    · subst hll
      dsimp only [vs4, wv4]
      split
      · have hs' : watchSize ((vs3.watch_vec.set (2 * l') 0#32).set (2 * l' + 1) 0#32) l' = 0 := by
          unfold watchSize
          rw [List.getElem?_set_self (by rw [List.length_set, hwvl3]; have := hcv_le; omega)]; rfl
        rw [hs']; rfl
      · have ho' :
            watchOff (vs3.watch_vec.set (2 * l' + 1) (BitVec.ofNat 32 (q - off))) l' = off := by
          unfold watchOff; rw [List.getElem?_set_ne (by omega), ht.wvec_eq]; rfl
        have hs' : watchSize (vs3.watch_vec.set (2 * l' + 1) (BitVec.ofNat 32 (q - off))) l' =
            q - off := by
          unfold watchSize
          rw [List.getElem?_set_self (by rw [hwvl3]; have := hcv_le; omega), Option.getD_some]
          have hbd := hwat_out.layout.bounds l' hl_o
          have hwl_lt := ho.hb.dense.wlen_le
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [ho', hs']
        exact arenaWatchLargePairs_eq_nil_of_bin fun idx hi1 hi2 => by
          have hkeq := ht.out_eq idx (Or.inl (by omega))
          have hkb := hin.kept_bin idx hi1 (by omega)
          rwa [hkeq]
    · have ho' : watchOff wv4 l' = watchOff vs_out.watch_vec l' := by
        unfold watchOff; dsimp only [wv4]; split <;> rw [List.getElem?_set_ne (by omega)]
        · rw [List.getElem?_set_ne (by omega), ht.wvec_eq]
        · exact congrArg (fun l => (l[2 * l']?.getD 0#32).toNat) ht.wvec_eq
      have hs' : watchSize wv4 l' = watchSize vs_out.watch_vec l' := by
        unfold watchSize; dsimp only [wv4]; split
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ht.wvec_eq]
        · rw [List.getElem?_set_ne (by omega)]
          exact congrArg (fun l => (l[2 * l' + 1]?.getD 0#32).toNat) ht.wvec_eq
      change Spec.Arena.arenaWatchLargePairs vs3.watch_stk (watchOff wv4 l') (watchSize wv4 l') = []
      rw [ho', hs']
      cases hsz0 : watchSize vs_out.watch_vec l' with
      | zero => rfl
      | succ s0 =>
        have hcon : Spec.Arena.arenaWatchLargePairs vs3.watch_stk (watchOff vs_out.watch_vec l')
            (s0 + 1) = Spec.Arena.arenaWatchLargePairs vs_out.watch_stk
            (watchOff vs_out.watch_vec l') (s0 + 1) := by
          by_cases hsz_p : 0 < sz
          · have hdis := hwat_out.layout.disjoint l' l (by omega) hl_o hll (by omega) hsz_p
            exact arenaWatchLargePairs_congr fun k hk =>
              hout4 _ (by rcases hdis with h1' | h2' <;> omega)
          · exact arenaWatchLargePairs_congr fun k hk => hout4 _ (by omega)
        rw [hcon, ← hsz0]; exact ho.cleared_below l' (by omega)
  have hwat_lg : DenseWatchLargeOk (h4.set_oom 1#64) vs4 := by
    refine denseWatchLargeOk_set_oom_of_sublist ho.wat hdm4 hfr_o4.cur_vars hal4 har_o
      fun l' hl' => ?_
    by_cases hle : l' ≤ l
    · change (Spec.Arena.arenaWatchLargePairs vs4.watch_stk _ _).Sublist _
      rw [hcleared4 l' hle]; exact List.nil_sublist _
    · have ho' : watchOff wv4 l' = watchOff vs_out.watch_vec l' := by
        unfold watchOff; dsimp only [wv4]; split <;> rw [List.getElem?_set_ne (by omega)]
        · rw [List.getElem?_set_ne (by omega), ht.wvec_eq]
        · exact congrArg (fun l => (l[2 * l']?.getD 0#32).toNat) ht.wvec_eq
      have hs' : watchSize wv4 l' = watchSize vs_out.watch_vec l' := by
        unfold watchSize; dsimp only [wv4]; split
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ht.wvec_eq]
        · rw [List.getElem?_set_ne (by omega)]
          exact congrArg (fun l => (l[2 * l' + 1]?.getD 0#32).toNat) ht.wvec_eq
      change (Spec.Arena.arenaWatchLargePairs vs3.watch_stk _ _).Sublist _
      rw [ho', hs']
      cases hsz0 : watchSize vs_out.watch_vec l' with
      | zero => exact List.nil_sublist _
      | succ s0 =>
        have hcon : Spec.Arena.arenaWatchLargePairs vs3.watch_stk (watchOff vs_out.watch_vec l')
            (s0 + 1) = Spec.Arena.arenaWatchLargePairs vs_out.watch_stk
            (watchOff vs_out.watch_vec l') (s0 + 1) := by
          by_cases hsz_pos : 0 < sz
          · have hdis := hwat_out.layout.disjoint l' l hl' hl_o (by omega) (by omega) hsz_pos
            exact arenaWatchLargePairs_congr fun k hk =>
              hout4 _ (by rcases hdis with h1' | h2' <;> omega)
          · exact arenaWatchLargePairs_congr fun k hk => hout4 _ (by omega)
        rw [hcon]; exact List.Sublist.refl _
  exact
    ⟨heq04, hb4, hlen4, hinv4, hwat_lg, ht.oom_z,
     (by rw [hfl_o4]; exact ho.fuel_eq), hal4.trans ho.alen_eq,
     har_o.trans ho.ar_eq,
     (by change ReprEquiv F_cur h4.cur_vars.toNat vs3.repr
         rw [hfr_o4.cur_vars, ht.repr_eq]
         exact ho.repr_ok),
     Nat.zero_le _, by rw [hsc_o4]; exact hin.dn_le,
     by rw [hmv4]; exact hin.un_le,
     (by intro i hi; change (vs3.scratch_buf[i]?.getD 0#32 &&& _) ≠ 0#32 ∧ _
         have heq_r : h4.cur_vars = h_out.cur_vars := hfr_o4.cur_vars
         have heq_r2 : vs4.repr[l]?.getD 0#32 = vs_out.repr[l]?.getD 0#32 := by
           change vs3.repr[l]?.getD 0#32 = _; rw [ht.repr_eq]
         rw [ht.dbuf_eq, heq_r]; exact hin.dbuf_ok i hi),
     (by intro k hk; change (vs3.shrink_stk[k]?.getD 0#32).toNat < 2 * h4.cur_vars.toNat ∧ _
         rw [ht.ustk_eq, hfr_o4.cur_vars]; exact hin.ustk_ok k hk),
     (by intro x hx hnz; change vs3.lit_mark[x]?.getD 0#8 ≠ 0#8 at hnz
         rw [ht.lm_eq] at hnz
         rw [hmv4] at hx
         obtain ⟨k, hk, heq⟩ := hin.lm_cov x hx hnz
         refine ⟨k, hk, ?_⟩; change (vs3.shrink_stk[k]?.getD 0#32).toNat = x
         rw [ht.ustk_eq]; exact heq),
     hcleared4, hrest4⟩

public theorem rb_push_step_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h4 : FullHdr} {vs0 vs4 : ArrVals} {l rl_n dn un c : Nat}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hp : RbPushPure F0 F_cur h0 h4 vs0 vs4 l rl_n dn un c) (hc_lt : c < dn)
    (hl_lt : l < 2 * h4.cur_vars.toNat) (hrl_lt : rl_n < 2 * h4.cur_vars.toNat)
    (hwb' : Spec.Watch.WatchHdrBounds (Spec.Watch.pushWatchHdr h4 wlen' wu'))
    (hlen' : ArrLensOk (Spec.Watch.pushWatchHdr h4 wlen' wu') substBinsArrs
      (((vs4.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay' : WatchStackLayout (Spec.Watch.pushWatchHdr h4 wlen' wu').cur_vars.toNat
      (Spec.Watch.pushWatchHdr h4 wlen' wu').wlen.toNat wvec' wstk')
    (hoth : ∀ l' < 2 * h4.cur_vars.toNat, l' ≠ rl_n →
      watchSize wvec' l' = watchSize vs4.watch_vec l' ∧
      ∀ k < watchSize vs4.watch_vec l',
        wstk'[watchOff wvec' l' + k]? = vs4.watch_stk[watchOff vs4.watch_vec l' + k]?)
    (hsz_rl : watchSize wvec' rl_n = watchSize vs4.watch_vec rl_n + 1)
    (hkeep_rl : ∀ k < watchSize vs4.watch_vec rl_n,
      wstk'[watchOff wvec' rl_n + k]? = vs4.watch_stk[watchOff vs4.watch_vec rl_n + k]?)
    (happ_rl : wstk'[watchOff wvec' rl_n + watchSize vs4.watch_vec rl_n]? =
      some (vs4.scratch_buf[c]?.getD 0#32)) :
    let h' := Spec.Watch.pushWatchHdr h4 wlen' wu'
    let vs' := ((vs4.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    RbPushPure F0 F_cur h0 h' vs0 vs' l rl_n dn un (c + 1) := by
  let h' := Spec.Watch.pushWatchHdr h4 wlen' wu'
  let vs' := ((vs4.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hfr04 := rbHdrEq_denseFrame hp.hdr_eq
  have heq0' : RbHdrEq h0 h' :=
    rbHdrEq_trans hp.hdr_eq (rbHdrEq_pushWatch (rbHdrEq_refl h4) wlen' wu')
  have hfr4' := rbHdrEq_denseFrame (rbHdrEq_pushWatch (rbHdrEq_refl h4) wlen' wu')
  have hb' : SubstHdrBounds h' := substHdrBounds_of_denseFrame hfr4'
    { hp.hb.dense with wlen_le := hwb'.wlen_le } hp.hb
  obtain ⟨hw_fl, hw_ne, hw_lt, hw_ent⟩ := hp.dbuf_ok c hc_lt
  have hwat4 := rb_outer_watches hp.inv_core
  have hcv' : h'.cur_vars = h4.cur_vars := rfl
  have hal' : h'.arena_len = h4.arena_len := rfl
  have har' : vs'.arena = vs4.arena := rfl
  have hwat' : WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena wvec' wstk' := by
    rw [hcv', hal', har']
    refine ⟨hlay', fun l' hl' => ?_⟩
    by_cases hlr : l' = rl_n
    · subst hlr; rw [hsz_rl]
      exact wsAppendBin (Nat.le_refl _) (fun _ r => r) hkeep_rl (hwat4.slices l' hl')
        happ_rl hw_fl hw_ne hw_lt hw_ent
    · obtain ⟨hs, hk⟩ := hoth l' hl' hlr
      rw [hs]
      exact watchSliceOk_relocate hk (hwat4.slices l' hl')
  have hdm' : h'.dense_mode = h4.dense_mode := rfl
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    rb_coreWitnessInv_upd_watches hp.inv_core.witness rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
      (by unfold ModeWatchesInv; simp only [hdm', hp.inv_core.dense_zero, ↓reduceIte]; exact hwat')
  have hpairs_eq : ∀ l' < 2 * h4.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l') (watchSize wvec' l') =
      Spec.Arena.arenaWatchLargePairs vs4.watch_stk (watchOff vs4.watch_vec l')
        (watchSize vs4.watch_vec l') := by
    intro l' hl'
    by_cases hlr : l' = rl_n
    · subst hlr
      have hcon : Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l')
          (watchSize vs4.watch_vec l') =
          Spec.Arena.arenaWatchLargePairs vs4.watch_stk (watchOff vs4.watch_vec l')
            (watchSize vs4.watch_vec l') :=
        arenaWatchLargePairs_congr fun k hk => hkeep_rl k hk
      have hslice_w' : WatchSliceOk F_cur h4.cur_vars.toNat h4.arena_len.toNat vs4.arena
          wstk' l' (watchOff wvec' l') (watchSize vs4.watch_vec l') :=
        watchSliceOk_relocate hkeep_rl (hwat4.slices l' hl')
      rw [hsz_rl, ← hcon]
      exact arenaWatchLargePairs_append_bin_of_ws hslice_w' happ_rl hw_fl
    · obtain ⟨hs, hk⟩ := hoth l' hl' hlr
      rw [hs]; exact arenaWatchLargePairs_congr hk
  have hwat_lg : DenseWatchLargeOk (h'.set_oom 1#64) vs' := by
    refine denseWatchLargeOk_set_oom_of_sublist hp.wat rfl rfl rfl rfl fun l' hl' => ?_
    change
      (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l') (watchSize wvec' l')).Sublist _
    rw [hpairs_eq l' hl']; exact List.Sublist.refl _
  exact
    ⟨heq0', hb', hlen', ⟨hw', hp.inv_core.cur_level_zero, hp.inv_core.arena_nodup,
      hp.inv_core.dense_zero⟩, hwat_lg, hp.oom_z, hp.fuel_eq, hp.alen_eq, hp.ar_eq,
     hp.repr_ok, by omega, hp.dn_le, hp.un_le, hp.dbuf_ok, hp.ustk_ok, hp.lm_cov,
    (fun l' hl' => by
       have hl_v : l' < 2 * h4.cur_vars.toNat := by omega
       change Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l') (watchSize wvec' l') = []
       rw [hpairs_eq l' hl_v]; exact hp.cleared_below l' hl'),
     fun a ha hnot => by
       have : vs' a = vs4 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
       rw [this]; exact hp.rest_eq a ha hnot⟩

public theorem rb_push_step_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h4 : FullHdr} {vs0 vs4 : ArrVals} {l rl_n dn un c : Nat}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hp : RbPushPure F0 F_cur h0 h4 vs0 vs4 l rl_n dn un c)
    (_hl_lt : l < 2 * h4.cur_vars.toNat)
    (hwb' : Spec.Watch.WatchHdrBounds (Spec.Watch.pushWatchHdr h4 wlen' wu'))
    (hlen' : ArrLensOk (Spec.Watch.pushWatchHdr h4 wlen' wu') substBinsArrs
      (((vs4.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay' : WatchStackLayout (Spec.Watch.pushWatchHdr h4 wlen' wu').cur_vars.toNat
      (Spec.Watch.pushWatchHdr h4 wlen' wu').wlen.toNat wvec' wstk')
    (hoth : ∀ l' < 2 * h4.cur_vars.toNat, l' ≠ rl_n →
      watchSize wvec' l' = watchSize vs4.watch_vec l' ∧
      ∀ k < watchSize vs4.watch_vec l',
        wstk'[watchOff wvec' l' + k]? = vs4.watch_stk[watchOff vs4.watch_vec l' + k]?)
    (hfail_rl : rl_n < 2 * h4.cur_vars.toNat →
      watchSize wvec' rl_n = watchSize vs4.watch_vec rl_n ∧
      ∀ k < watchSize vs4.watch_vec rl_n,
        wstk'[watchOff wvec' rl_n + k]? = vs4.watch_stk[watchOff vs4.watch_vec rl_n + k]?) :
    let h' := Spec.Watch.pushWatchHdr h4 wlen' wu'
    let vs' := ((vs4.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    RbClearLmPure F0 F_cur h0 h' vs0 vs' un 0 := by
  let h' := Spec.Watch.pushWatchHdr h4 wlen' wu'
  let vs' := ((vs4.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hfr04 := rbHdrEq_denseFrame hp.hdr_eq
  have heq0' : RbHdrEq h0 h' :=
    rbHdrEq_trans hp.hdr_eq (rbHdrEq_pushWatch (rbHdrEq_refl h4) wlen' wu')
  have hfr4' := rbHdrEq_denseFrame (rbHdrEq_pushWatch (rbHdrEq_refl h4) wlen' wu')
  have hb' : SubstHdrBounds h' := substHdrBounds_of_denseFrame hfr4'
    { hp.hb.dense with wlen_le := hwb'.wlen_le } hp.hb
  have hpres : ∀ l' < 2 * h4.cur_vars.toNat,
      watchSize wvec' l' = watchSize vs4.watch_vec l' ∧
      ∀ k < watchSize vs4.watch_vec l',
        wstk'[watchOff wvec' l' + k]? = vs4.watch_stk[watchOff vs4.watch_vec l' + k]? := by
    intro l' hl'
    by_cases hlr : l' = rl_n
    · subst hlr; exact hfail_rl hl'
    · exact hoth l' hl' hlr
  have hwat4 := rb_outer_watches hp.inv_core
  have hcv' : h'.cur_vars = h4.cur_vars := rfl
  have hal' : h'.arena_len = h4.arena_len := rfl
  have har' : vs'.arena = vs4.arena := rfl
  have hwat' : WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena wvec' wstk' := by
    rw [hcv', hal', har']
    refine ⟨hlay', fun l' hl' => ?_⟩
    obtain ⟨hs, hk⟩ := hpres l' hl'
    rw [hs]; exact watchSliceOk_relocate hk (hwat4.slices l' hl')
  have hdm' : h'.dense_mode = h4.dense_mode := rfl
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    rb_coreWitnessInv_upd_watches hp.inv_core.witness rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
      (by unfold ModeWatchesInv; simp only [hdm', hp.inv_core.dense_zero, ↓reduceIte]; exact hwat')
  have hwat_lg : DenseWatchLargeOk (h'.set_oom 1#64) vs' := by
    refine denseWatchLargeOk_set_oom_of_sublist hp.wat rfl rfl rfl rfl fun l' hl' => ?_
    obtain ⟨hs, hk⟩ := hpres l' hl'
    change
      (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l') (watchSize wvec' l')).Sublist _
    rw [hs, arenaWatchLargePairs_congr hk]; exact List.Sublist.refl _
  have hmv04 : h4.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr04.cfg
  exact
    ⟨heq0', hb', hlen', ⟨hw', hp.inv_core.cur_level_zero, hp.inv_core.arena_nodup,
      hp.inv_core.dense_zero⟩, hwat_lg, hp.fuel_eq, hp.alen_eq, hp.ar_eq, hp.repr_ok,
     Nat.zero_le _, by rw [← hmv04]; exact hp.un_le,
     (by intro i hi; rw [← hfr04.cur_vars]; exact hp.ustk_ok i hi),
     (by intro x hx hnz; rw [← hmv04] at hx
         obtain ⟨i, hi, heq⟩ := hp.lm_cov x hx hnz; exact ⟨i, Nat.zero_le _, hi, heq⟩),
     fun a ha hnot => by
       have : vs' a = vs4 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
       rw [this]; exact hp.rest_eq a ha hnot⟩

public theorem rb_clear_lm_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h5 : FullHdr} {vs0 vs5 : ArrVals} {un k : Nat}
    (hc : RbClearLmPure F0 F_cur h0 h5 vs0 vs5 un k) (hk_lt : k < un) :
    let ulit := (vs5.shrink_stk[k]?.getD 0#32).toNat
    ulit < 2 * h0.cur_vars.toNat ∧
    RbClearLmPure F0 F_cur h0 h5 vs0
      { vs5 with lit_mark := vs5.lit_mark.set ulit 0#8 } un (k + 1) := by
  have hfr := rbHdrEq_denseFrame hc.hdr_eq
  have hmv : h5.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hlml : vs5.lit_mark.length = 2 * h0.max_vars.toNat := by
    rw [← hmv]; exact hc.len .lit_mark (by decide)
  have hcv_le := hc.hb.dense.cur_vars_le
  have hcv_eq : h5.cur_vars = h0.cur_vars := hfr.cur_vars
  have hu_lt : (vs5.shrink_stk[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat :=
    (hc.ustk_ok k hk_lt).1
  refine ⟨hu_lt, ?_⟩
  let ulit := (vs5.shrink_stk[k]?.getD 0#32).toNat
  let lm' := vs5.lit_mark.set ulit 0#8
  let vs' := { vs5 with lit_mark := lm' }
  have hlen' : ArrLensOk h5 substBinsArrs vs' := fun a ha => by
    cases a with
    | lit_mark =>
      change lm'.length = 2 * h5.max_vars.toNat; dsimp only [lm']; rw [List.length_set, hlml, hmv]
    | _ => exact hc.len _ ha
  have hw' : CoreWitnessInv F0 F_cur h5 vs' :=
    coreWitnessInv_congr_vals (vs₁ := vs5) (vs₂ := vs') rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hc.inv_core.witness
  have hlm' : ∀ x < 2 * h0.max_vars.toNat, lm'[x]?.getD 0#8 ≠ 0#8 →
      ∃ i, k + 1 ≤ i ∧ i < un ∧ (vs5.shrink_stk[i]?.getD 0#32).toNat = x := by
    intro x hx hnz; dsimp only [lm'] at hnz
    by_cases hxu : x = ulit
    · subst hxu
      have hul : ulit < vs5.lit_mark.length := by
        rw [hlml]; rw [hcv_eq, hmv] at hcv_le; omega
      rw [List.getElem?_set_self hul, Option.getD_some] at hnz
      exact absurd rfl hnz
    · rw [List.getElem?_set_ne (Ne.symm hxu)] at hnz
      obtain ⟨i, hi1, hi2, heq⟩ := hc.lm_cov x hx hnz
      have hne : i ≠ k := by rintro rfl; exact hxu heq.symm
      exact ⟨i, by omega, hi2, heq⟩
  exact ⟨hc.hdr_eq, hc.hb, hlen', ⟨hw', hc.inv_core.cur_level_zero, hc.inv_core.arena_nodup,
    hc.inv_core.dense_zero⟩, hc.wat, hc.fuel_eq, hc.alen_eq, hc.ar_eq, hc.repr_ok,
    by omega, hc.un_le, hc.ustk_ok, hlm',
    fun a ha hnot => by
      have : vs' a = vs5 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact hc.rest_eq a ha hnot⟩

public theorem rb_clear_lm_zero {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h5 : FullHdr} {vs0 vs5 : ArrVals} {un k : Nat}
    (hc : RbClearLmPure F0 F_cur h0 h5 vs0 vs5 un k) (hge : un ≤ k) :
    LitMarkZero h5 vs5.lit_mark := by
  have hmv : h5.max_vars = h0.max_vars :=
    congrArg FullHdrCfg.max_vars (rbHdrEq_denseFrame hc.hdr_eq).cfg
  intro x hx
  exact Classical.byContradiction fun hnz => by
    obtain ⟨i, hi1, hi2, _⟩ := hc.lm_cov x (hmv ▸ hx) hnz; omega

public theorem rb_defrag_after {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h5 : FullHdr} {vs0 vs5 : ArrVals} {un k : Nat}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    (hc : RbClearLmPure F0 F_cur h0 h5 vs0 vs5 un k) (hge : un ≤ k) (_hoom5 : h5.oom = 0#64)
    (hcleared : ∀ l < 2 * h5.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs5.watch_stk (watchOff vs5.watch_vec l)
        (watchSize vs5.watch_vec l) = [])
    (hwb' : Spec.Watch.WatchHdrBounds (Spec.Watch.defragHdr h5 wlen'))
    (hlen' : ArrLensOk (Spec.Watch.defragHdr h5 wlen') substBinsArrs
      (((vs5.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hlay' : WatchStackLayout (Spec.Watch.defragHdr h5 wlen').cur_vars.toNat
      (Spec.Watch.defragHdr h5 wlen').wlen.toNat wvec' wstk')
    (hslices : ∀ l < 2 * h5.cur_vars.toNat,
      watchSize wvec' l = watchSize vs5.watch_vec l ∧
      ∀ idx < watchSize vs5.watch_vec l,
        wstk'[watchOff wvec' l + idx]? = vs5.watch_stk[watchOff vs5.watch_vec l + idx]?) :
    let h' := Spec.Watch.defragHdr h5 wlen'
    let vs' := ((vs5.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    RbEmitPure F0 F_cur h0 h' vs0 vs5 vs' un 0 := by
  let h' := Spec.Watch.defragHdr h5 wlen'
  let vs' := ((vs5.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have heq0' : RbHdrEq h0 h' := rbHdrEq_trans hc.hdr_eq (rbHdrEq_defrag (rbHdrEq_refl h5) wlen')
  have hfr0' := rbHdrEq_denseFrame heq0'
  have hfr5' := rbHdrEq_denseFrame (rbHdrEq_defrag (rbHdrEq_refl h5) wlen')
  have hb' : SubstHdrBounds h' := substHdrBounds_of_denseFrame hfr5'
    { hc.hb.dense with wlen_le := hwb'.wlen_le } hc.hb
  have hwat5 := rb_outer_watches hc.inv_core
  have hcv' : h'.cur_vars = h5.cur_vars := rfl
  have hal' : h'.arena_len = h5.arena_len := rfl
  have har' : vs'.arena = vs5.arena := rfl
  have hwat' : WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena wvec' wstk' := by
    rw [hcv', hal', har']
    refine ⟨hlay', fun l hl => ?_⟩
    obtain ⟨hs, hk⟩ := hslices l hl
    rw [hs]; exact watchSliceOk_relocate hk (hwat5.slices l hl)
  have hdm' : h'.dense_mode = h5.dense_mode := rfl
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    rb_coreWitnessInv_upd_watches hc.inv_core.witness rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
      (by unfold ModeWatchesInv; simp only [hdm', hc.inv_core.dense_zero, ↓reduceIte]; exact hwat')
  have hzero' : ∀ l < 2 * h'.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l) = [] := by
    intro l hl
    obtain ⟨hs, hk⟩ := hslices l hl
    change Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) = []
    rw [hs, arenaWatchLargePairs_congr hk]; exact hcleared l hl
  have hwat_full : DenseWatchLargeOk h' vs' := denseWatchLargeOk_of_no_large hzero'
  have hwat_oom : DenseWatchLargeOk (h'.set_oom 1#64) vs' := denseWatchLargeOk_of_no_large hzero'
  exact
    ⟨hfr0', hb', hlen',
     ⟨⟨hw', hc.inv_core.cur_level_zero, hc.inv_core.arena_nodup, hc.inv_core.dense_zero⟩,
       fun x hx => rb_clear_lm_zero hc hge x hx⟩,
     hwat_oom, hwat_full,
     by rw [show h'.fuel = h5.fuel from rfl, hc.fuel_eq]; exact Nat.le_refl _,
     hc.alen_eq,
     by rw [show h'.first_reducible = h5.first_reducible from rfl,
            show RbHdrEq h0 h5 from hc.hdr_eq]; rfl,
     hc.ar_eq, hc.repr_ok, rfl, Nat.zero_le _, hc.un_le, hc.ustk_ok, hzero',
     hc.rest_eq .glue_used (by decide) (by decide)⟩

public theorem rb_no_defrag_to_emit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h5 : FullHdr} {vs0 vs5 : ArrVals} {un k : Nat}
    (hc : RbClearLmPure F0 F_cur h0 h5 vs0 vs5 un k) (hge : un ≤ k)
    (hcleared : ∀ l < 2 * h5.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs5.watch_stk (watchOff vs5.watch_vec l)
        (watchSize vs5.watch_vec l) = []) :
    RbEmitPure F0 F_cur h0 h5 vs0 vs5 vs5 un 0 :=
  ⟨rbHdrEq_denseFrame hc.hdr_eq, hc.hb, hc.len, ⟨hc.inv_core, rb_clear_lm_zero hc hge⟩,
   hc.wat, denseWatchLargeOk_of_no_large hcleared,
   by rw [hc.fuel_eq]; exact Nat.le_refl _, hc.alen_eq,
   by rw [show RbHdrEq h0 h5 from hc.hdr_eq]; rfl,
   hc.ar_eq, hc.repr_ok, rfl, Nat.zero_le _, hc.un_le, hc.ustk_ok, hcleared,
   hc.rest_eq .glue_used (by decide) (by decide)⟩

public theorem rb_emit_after_unit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h6 h7 : FullHdr} {vs0 vs_u vs6 vs7 : ArrVals} {un k : Nat}
    (he : RbEmitPure F0 F_cur h0 h6 vs0 vs_u vs6 un k) (hk_lt : k < un)
    (hfr : DenseHdrFrame h6 h7) (hb7 : SubstHdrBounds h7) (hlen7 : ArrLensOk h7 substBinsArrs vs7)
    (hw7 : CoreWitnessInv F0 F_cur h7 vs7)
    (hwat_f : DenseWatchLargeOk h6 vs6 → DenseWatchLargeOk h7 vs7)
    (hwat_o : DenseWatchLargeOk (h6.set_oom 1#64) vs6 → DenseWatchLargeOk (h7.set_oom 1#64) vs7)
    (hl07 : h7.cur_level = 0#64) (hdm7 : h7.dense_mode = 0#64)
    (hfl7 : h7.fuel = h6.fuel) (hal7 : h7.arena_len = h6.arena_len)
    (hfrd7 : h7.first_reducible = h6.first_reducible) (har7 : vs7.arena = vs6.arena)
    (hpres : ∀ a ∈ substBinsArrs, a ∉ Spec.Clause.assignUnitArrs → vs7 a = vs6 a) :
    RbEmitPure F0 F_cur h0 h7 vs0 vs_u vs7 un (k + 1) := by
  have hlm7 : vs7.lit_mark = vs6.lit_mark := hpres .lit_mark (by decide) (by decide)
  have hrp7 : vs7.repr = vs6.repr := hpres .repr (by decide) (by decide)
  have hus7 : vs7.shrink_stk = vs6.shrink_stk := hpres .shrink_stk (by decide) (by decide)
  have hwv7 : vs7.watch_vec = vs6.watch_vec := hpres .watch_vec (by decide) (by decide)
  have hws7 : vs7.watch_stk = vs6.watch_stk := hpres .watch_stk (by decide) (by decide)
  have hmv : h7.max_vars = h6.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  exact
    ⟨DenseHdrFrame.trans he.fr hfr, hb7, hlen7,
     ⟨⟨hw7, hl07, by rw [hal7, har7]; exact he.inv.core.arena_nodup, hdm7⟩,
      fun x hx => by rw [hlm7]; exact he.inv.lit_mark_zero x (by rw [← hmv]; exact hx)⟩,
     hwat_o he.wat_oom, hwat_f he.wat_full,
     by rw [hfl7]; exact he.fl_le, hal7.trans he.alen_eq, hfrd7.trans he.fred_eq,
     har7.trans he.ar_eq,
     by rw [hfr.cur_vars, hrp7]; exact he.repr_ok,
     hus7.trans he.ustk_eq, by omega, he.un_le, he.ustk_ok,
     fun l hl => by
       rw [hws7, hwv7]; exact he.no_large l (by rw [← hfr.cur_vars]; exact hl),
     (hpres .glue_used (by decide) (by decide)).trans he.gu_eq⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute