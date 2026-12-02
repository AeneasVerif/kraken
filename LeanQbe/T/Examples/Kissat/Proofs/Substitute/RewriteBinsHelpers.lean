/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Pure Helpers, Spatial Carvers & Loop Invariants for `kissat_substitute_binaries`
(`Proofs.Substitute.RewriteBinsHelpers`)

Provides FrameCalc spatial carving (`RbScanOpen`, `rb_open_scan`, `rb_close_scan`,
`rb_carve_emit`, `rb_uncarve_emit`) and pure `FullHdr` + `ArrVals` step transitions for all
loops of `kissat_substitute_binaries` (`set_option framecalc.check true`, zero `Src.*` imports,
zero `Proof.*` imports, zero `FullMem`, zero `public section`).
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

/-- `6`-array footprint directly read/written during binary-watch scan, clear, and trim loops. -/
@[expose] public def rbScanArrs : List ArrayFieldTag :=
  [.lit_mark, .watch_vec, .repr, .watch_stk, .work_stk1, .work_stk2]

/-- Complement of `rbScanArrs` inside `substBinsArrs`. -/
@[expose] public def rbScanRest : List ArrayFieldTag :=
  substBinsArrs.filter (· ∉ rbScanArrs)

/-- `2`-array footprint read during the emit loop (`pa`/`pb` = `work_stk1`/`work_stk2`). -/
@[expose] public def rbEmitArrs : List ArrayFieldTag :=
  [.work_stk1, .work_stk2]

/-- Complement of `rbEmitArrs` inside `substBinsArrs`. -/
@[expose] public def rbEmitRest : List ArrayFieldTag :=
  substBinsArrs.filter (· ∉ rbEmitArrs)

/-- Header fields allowed to change during a single watch-slice rewrite (`num_binary`, `wusable`,
`oom`). -/
@[expose] public def RbHdrEq (h_out h : FullHdr) : Prop :=
  h = ((h_out.set_num_binary h.num_binary).set_wusable h.wusable).set_oom h.oom

public theorem rbHdrEq_refl (h : FullHdr) : RbHdrEq h h := by cases h; rfl

public theorem rbHdrEq_set_num_binary {h_out h : FullHdr} (heq : RbHdrEq h_out h) (nb : BitVec 64) :
    RbHdrEq h_out (h.set_num_binary nb) := by
  unfold RbHdrEq at heq ⊢; rw [heq]; cases h_out; rfl

public theorem rbHdrEq_set_wusable {h_out h : FullHdr} (heq : RbHdrEq h_out h) (wu : BitVec 64) :
    RbHdrEq h_out (h.set_wusable wu) := by
  unfold RbHdrEq at heq ⊢; rw [heq]; cases h_out; rfl

public theorem rbHdrEq_set_oom {h_out h : FullHdr} (heq : RbHdrEq h_out h) (oom : BitVec 64) :
    RbHdrEq h_out (h.set_oom oom) := by
  unfold RbHdrEq at heq ⊢; rw [heq]; cases h_out; rfl

public theorem rbHdrEq_denseFrame {h_out h : FullHdr} (heq : RbHdrEq h_out h) :
    DenseHdrFrame h_out h := by
  rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem rbHdrEq_bounds {h_out h : FullHdr} (heq : RbHdrEq h_out h)
    (hb : SubstHdrBounds h_out) : SubstHdrBounds h := by
  have hfr := rbHdrEq_denseFrame heq
  exact substHdrBounds_of_denseFrame hfr (by rw [heq]; exact { hb.dense with }) hb

/-- Expanded `6`-array + `rbScanRest` spatial view of `substBinsArrs` during scan/clear/trim. -/
public abbrev RbScanOpen (F : SubstExtraFrame) (hp : BitVec 64) (h_out h : FullHdr)
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h_out.lit_mark vs.lit_mark ⋆
  array (t := i32) h_out.watch_vec vs.watch_vec ⋆ array (t := i32) h_out.repr vs.repr ⋆
  array (t := i32) h_out.watch_stk vs.watch_stk ⋆ array (t := i32) h_out.work_stk1 vs.work_stk1 ⋆
  array (t := i32) h_out.work_stk2 vs.work_stk2 ⋆ ArrSet h_out rbScanRest vs ⋆ F hp h_out ⋆ R

public theorem rb_open_scan {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h_out h : FullHdr} (heq : RbHdrEq h_out h) {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstMem hp h substBinsArrs vs ⋆ F hp h ⋆ R) m) :
    RbScanOpen F hp h_out h vs R m := by
  have hfr := rbHdrEq_denseFrame heq
  rw [← hF hp h_out h hfr] at hm
  have hm1 := substMem_carve_sub substBinsArrs_nodup (sub := rbScanArrs) (by decide) (by decide)
    hp h vs (F hp h_out ⋆ R) (by simpa only [sep_assoc] using hm)
  have h1 : h.lit_mark = h_out.lit_mark := congrArg FullHdrCfg.lit_mark hfr.cfg
  have h2 : h.watch_vec = h_out.watch_vec := congrArg FullHdrCfg.watch_vec hfr.cfg
  have h3 : h.repr = h_out.repr := congrArg FullHdrCfg.repr hfr.cfg
  have h4 : h.watch_stk = h_out.watch_stk := congrArg FullHdrCfg.watch_stk hfr.cfg
  have h5 : h.work_stk1 = h_out.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr.cfg
  have h6 : h.work_stk2 = h_out.work_stk2 := congrArg FullHdrCfg.work_stk2 hfr.cfg
  have hr : ArrSet h (substBinsArrs.filter (· ∉ rbScanArrs)) vs = ArrSet h_out rbScanRest vs :=
    ArrSet.congr_hdr hfr.cfg.symm
  rw [hr] at hm1
  simp only [SubstMem, rbScanArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
    h1, h2, h3, h4, h5, h6] at hm1
  unfold RbScanOpen; framecalc using hm1

public theorem rb_close_scan {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h_out h : FullHdr} (heq : RbHdrEq h_out h) {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RbScanOpen F hp h_out h vs R m) :
    (SubstMem hp h substBinsArrs vs ⋆ F hp h ⋆ R) m := by
  have hfr := rbHdrEq_denseFrame heq
  rw [← hF hp h_out h hfr]
  have h1 : h.lit_mark = h_out.lit_mark := congrArg FullHdrCfg.lit_mark hfr.cfg
  have h2 : h.watch_vec = h_out.watch_vec := congrArg FullHdrCfg.watch_vec hfr.cfg
  have h3 : h.repr = h_out.repr := congrArg FullHdrCfg.repr hfr.cfg
  have h4 : h.watch_stk = h_out.watch_stk := congrArg FullHdrCfg.watch_stk hfr.cfg
  have h5 : h.work_stk1 = h_out.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr.cfg
  have h6 : h.work_stk2 = h_out.work_stk2 := congrArg FullHdrCfg.work_stk2 hfr.cfg
  have hr : ArrSet h_out rbScanRest vs = ArrSet h (substBinsArrs.filter (· ∉ rbScanArrs)) vs :=
    ArrSet.congr_hdr hfr.cfg
  have hm1 : (SubstMem hp h rbScanArrs vs ⋆ ArrSet h_out rbScanRest vs ⋆ (F hp h_out ⋆ R)) m := by
    simp only [SubstMem, rbScanArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
      h1, h2, h3, h4, h5, h6]
    unfold RbScanOpen at hm; framecalc using hm
  rw [hr] at hm1
  have hm2 := substMem_merge_sub substBinsArrs_nodup (sub := rbScanArrs) (by decide) (by decide)
    hp rfl (vs := vs) (vs' := vs) hm1
  have hvs : mergeArrVals rbScanArrs vs vs = vs := by cases vs; rfl
  rw [hvs] at hm2; framecalc using hm2

public theorem rb_carve_emit {F : SubstExtraFrame} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstMem hp h substBinsArrs vs ⋆ F hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆ ArrSet h rbEmitRest vs ⋆ F hp h ⋆ R) m := by
  have hm1 := substMem_carve_sub substBinsArrs_nodup (sub := rbEmitArrs) (by decide) (by decide)
    hp h vs (F hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  have hr : ArrSet h (substBinsArrs.filter (· ∉ rbEmitArrs)) vs = ArrSet h rbEmitRest vs := rfl
  rw [hr] at hm1
  simp only [SubstMem, rbEmitArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm1
  framecalc using hm1

public theorem rb_uncarve_emit {F : SubstExtraFrame} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆ ArrSet h rbEmitRest vs ⋆ F hp h ⋆ R) m) :
    (SubstMem hp h substBinsArrs vs ⋆ F hp h ⋆ R) m := by
  have hm1 : (SubstMem hp h rbEmitArrs vs ⋆ ArrSet h rbEmitRest vs ⋆ (F hp h ⋆ R)) m := by
    simp only [SubstMem, rbEmitArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
    framecalc using hm
  have hr : ArrSet h rbEmitRest vs = ArrSet h (substBinsArrs.filter (· ∉ rbEmitArrs)) vs := rfl
  rw [hr] at hm1
  have hm2 := substMem_merge_sub substBinsArrs_nodup (sub := rbEmitArrs) (by decide) (by decide)
    hp rfl (vs := vs) (vs' := vs) hm1
  have hvs : mergeArrVals rbEmitArrs vs vs = vs := by cases vs; rfl
  rw [hvs] at hm2; framecalc using hm2

public theorem rb_arrSet_scanRest_congr {h_out : FullHdr} {vs vs' : ArrVals}
    (h : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs' a = vs a) :
    ArrSet h_out rbScanRest vs' = ArrSet h_out rbScanRest vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [rbScanRest, List.mem_filter, decide_eq_true_eq] at ha
    exact h a ha.1 ha.2

/-! ## 2. Pure Watch-Slice & BitVec Helpers -/

public theorem rb_u64_shl1_toNat (x : BitVec 64) (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64).toNat = 2 * x.toNat := by grind

public theorem rb_bv8_trunc_or1 (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x ||| 1#32) = x ||| 1#8 := by
  ext i hi; simp [BitVec.getElem_or]

public theorem rb_bv8_trunc_or2 (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x ||| 2#32) = x ||| 2#8 := by
  ext i hi; simp [BitVec.getElem_or]

public theorem wsAppendLarge {F_cur : List (List Nat)} {cv cv' al al' : Nat}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 cref : BitVec 32}
    (hvars : cv ≤ cv')
    (hsub : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al')
    (hwstk : ∀ idx < rem, wstk'[p' + idx]? = wstk[p + idx]?)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0) (hcr : wstk'[p' + rem + 1]? = some cref)
    (hflag : (w0 &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs ar' al') :
    WatchSliceOk F_cur cv' al' ar' wstk' lit p' (rem + 2) := by
  induction h generalizing p' with
  | empty => exact .large (by simpa using hw0) (by simpa using hcr) hflag hlt href .empty
  | @bin p rem w hp hf hn hl he _ ih =>
    refine .bin (by simpa using (hwstk 0 (by omega)).trans hp) hf hn (by omega) he ?_
    exact ih (p' := p' + 1)
      (fun idx hi => by simpa [show p' + 1 + idx = p' + (idx + 1) by omega,
        show p + 1 + idx = p + (idx + 1) by omega] using hwstk (idx + 1) (by omega))
      (by simpa [show p' + 1 + rem = p' + (rem + 1) by omega] using hw0)
      (by simpa [show p' + 1 + rem + 1 = p' + (rem + 1) + 1 by omega] using hcr)
  | @large p rem w cr hp hp1 hf hl href0 _ ih =>
    refine .large (by simpa using (hwstk 0 (by omega)).trans hp)
      (by simpa using (hwstk 1 (by omega)).trans hp1) hf hl (hsub _ href0) ?_
    exact ih (p' := p' + 2)
      (fun idx hi => by simpa [show p' + 2 + idx = p' + (idx + 2) by omega,
        show p + 2 + idx = p + (idx + 2) by omega] using hwstk (idx + 2) (by omega))
      (by simpa [show p' + 2 + rem = p' + (rem + 2) by omega] using hw0)
      (by simpa [show p' + 2 + rem + 1 = p' + (rem + 2) + 1 by omega] using hcr)

public theorem rb_outer_watches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hinv : SubstRewriteInvW F0 F_cur h vs) :
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
  have hm := hinv.core.witness.watches; unfold ModeWatchesInv at hm
  simp only [hinv.core.dense_zero, ↓reduceIte] at hm; exact hm

/-! ## 3. Opaque Pure Loop State Bundles -/

public structure RbOuterPure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h : FullHdr) (vs0 vs : ArrVals) (l : Nat) : Prop where
  fr : DenseHdrFrame h0 h
  hb : SubstHdrBounds h
  len : ArrLensOk h substBinsArrs vs
  inv : SubstRewriteInvW F0 F_cur h vs
  wat : DenseWatchLargeOk (h.set_oom 1#64) vs
  fuel_eq : h.fuel = h0.fuel
  alen_eq : h.arena_len = h0.arena_len
  ar_eq : vs.arena = vs0.arena
  repr_ok : ReprEquiv F_cur h.cur_vars.toNat vs.repr
  l_le : l ≤ 2 * h0.cur_vars.toNat

@[expose] public def RbLmCov (h_out : FullHdr) (vs1 : ArrVals) (off q_n pn_n : Nat) : Prop :=
  ∀ x < 2 * h_out.max_vars.toNat, vs1.lit_mark[x]?.getD 0#8 ≠ 0#8 →
    (∃ idx, off ≤ idx ∧ idx < q_n ∧
      (vs1.watch_stk[idx]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
      (vs1.watch_stk[idx]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = x) ∨
    (∃ k, k < pn_n ∧ (vs1.work_stk2[k]?.getD 0#32).toNat = x)

@[expose] public def RbPaOk (F_cur : List (List Nat)) (h_out : FullHdr)
    (vs1 : ArrVals) (pn_n : Nat) : Prop :=
  ∀ k < pn_n,
    (vs1.work_stk1[k]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat ∧
    (vs1.work_stk2[k]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs1.work_stk1[k]?.getD 0#32).toNat,
                  (vs1.work_stk2[k]?.getD 0#32).toNat])

public structure RbInner1Pure (F_cur : List (List Nat)) (h_out h1 : FullHdr)
    (vs_out vs1 : ArrVals) (l off sz pn p q : Nat) : Prop where
  hdr_eq : RbHdrEq h_out h1
  len : ArrLensOk h1 substBinsArrs vs1
  wvec_eq : vs1.watch_vec = vs_out.watch_vec
  repr_eq : vs1.repr = vs_out.repr
  rest_eq : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs1 a = vs_out a
  q_lo : off ≤ q
  qp : q ≤ p
  p_hi : p ≤ off + sz
  pn_le : pn ≤ 2 * h_out.cur_vars.toNat
  tail_eq : ∀ idx, p ≤ idx → vs1.watch_stk[idx]? = vs_out.watch_stk[idx]?
  out_eq : ∀ idx, (idx < off ∨ off + sz ≤ idx) → vs1.watch_stk[idx]? = vs_out.watch_stk[idx]?
  rem : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
    vs_out.watch_stk l p (off + sz - p)
  kept : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
    vs1.watch_stk l off (q - off)
  large_sub :
    (Spec.Arena.arenaWatchLargePairs vs1.watch_stk off (q - off) ++
      Spec.Arena.arenaWatchLargePairs vs_out.watch_stk p (off + sz - p)).Sublist
      (Spec.Arena.arenaWatchLargePairs vs_out.watch_stk off sz)
  lm : RbLmCov h_out vs1 off q pn
  pa : RbPaOk F_cur h_out vs1 pn

public structure RbClear1Pure (h_out h1 h2 : FullHdr) (vs_out vs1 vs2 : ArrVals)
    (off q_n pn_n ci : Nat) : Prop where
  hdr_eq : RbHdrEq h_out h2
  len : ArrLensOk h2 substBinsArrs vs2
  wvec_eq : vs2.watch_vec = vs_out.watch_vec
  repr_eq : vs2.repr = vs_out.repr
  wstk_eq : vs2.watch_stk = vs1.watch_stk
  ws1_eq : vs2.work_stk1 = vs1.work_stk1
  ws2_eq : vs2.work_stk2 = vs1.work_stk2
  nb_eq : h2.num_binary = h1.num_binary
  rest_eq : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs2 a = vs_out a
  ci_lo : off ≤ ci
  ci_hi : ci ≤ q_n
  lm : ∀ x < 2 * h_out.max_vars.toNat, vs2.lit_mark[x]?.getD 0#8 ≠ 0#8 →
    (∃ idx, ci ≤ idx ∧ idx < q_n ∧
      (vs2.watch_stk[idx]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
      (vs2.watch_stk[idx]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = x) ∨
    (∃ k, k < pn_n ∧ (vs2.work_stk2[k]?.getD 0#32).toNat = x)

public structure RbClear2Pure (h_out h1 h2b : FullHdr) (vs_out vs1 vs2b : ArrVals)
    (pn_n ci2 : Nat) : Prop where
  hdr_eq : RbHdrEq h_out h2b
  len : ArrLensOk h2b substBinsArrs vs2b
  wvec_eq : vs2b.watch_vec = vs_out.watch_vec
  repr_eq : vs2b.repr = vs_out.repr
  wstk_eq : vs2b.watch_stk = vs1.watch_stk
  ws1_eq : vs2b.work_stk1 = vs1.work_stk1
  ws2_eq : vs2b.work_stk2 = vs1.work_stk2
  nb_eq : h2b.num_binary = h1.num_binary
  rest_eq : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs2b a = vs_out a
  ci2_le : ci2 ≤ pn_n
  lm : ∀ x < 2 * h_out.max_vars.toNat, vs2b.lit_mark[x]?.getD 0#8 ≠ 0#8 →
    ∃ k, ci2 ≤ k ∧ k < pn_n ∧ (vs2b.work_stk2[k]?.getD 0#32).toNat = x

public structure RbTrimPure (h_out h1 h3 : FullHdr) (vs_out vs1 vs2b vs3 : ArrVals)
    (q_n off sz ci3 : Nat) : Prop where
  hdr_eq : RbHdrEq h_out h3
  len : ArrLensOk h3 substBinsArrs vs3
  wvec_eq : vs3.watch_vec = vs_out.watch_vec
  repr_eq : vs3.repr = vs_out.repr
  lm_eq : vs3.lit_mark = vs2b.lit_mark
  ws1_eq : vs3.work_stk1 = vs1.work_stk1
  ws2_eq : vs3.work_stk2 = vs1.work_stk2
  nb_eq : h3.num_binary = h1.num_binary
  rest_eq : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs3 a = vs_out a
  ci3_lo : q_n ≤ ci3
  ci3_hi : ci3 ≤ off + sz
  out_eq : ∀ idx, (idx < q_n ∨ off + sz ≤ idx) → vs3.watch_stk[idx]? = vs1.watch_stk[idx]?

public structure RbEmitPure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h5 : FullHdr) (vs0 vs4 vs5 : ArrVals) (pn_n ci4 : Nat) : Prop where
  fr : DenseHdrFrame h0 h5
  hb : SubstHdrBounds h5
  len : ArrLensOk h5 substBinsArrs vs5
  inv : SubstRewriteInvW F0 F_cur h5 vs5
  wat : DenseWatchLargeOk (h5.set_oom 1#64) vs5
  fuel_eq : h5.fuel = h0.fuel
  alen_eq : h5.arena_len = h0.arena_len
  ar_eq : vs5.arena = vs0.arena
  repr_ok : ReprEquiv F_cur h5.cur_vars.toNat vs5.repr
  ws1_eq : vs5.work_stk1 = vs4.work_stk1
  ws2_eq : vs5.work_stk2 = vs4.work_stk2
  ci4_le : ci4 ≤ pn_n

/-! ## 4. Pure Step Transition Lemmas -/

public theorem rb_inner1_init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out : ArrVals} {l : Nat}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l) (hl_lt : l < 2 * h0.cur_vars.toNat) :
    let off := watchOff vs_out.watch_vec l
    let sz := watchSize vs_out.watch_vec l
    off + sz ≤ h_out.wlen.toNat ∧
    RbInner1Pure F_cur h_out h_out vs_out vs_out l off sz 0 off off := by
  have hwat := rb_outer_watches ho.inv
  have hl' : l < 2 * h_out.cur_vars.toNat := by rw [ho.fr.cur_vars]; exact hl_lt
  refine ⟨hwat.layout.bounds l hl',
    rbHdrEq_refl h_out, ho.len, rfl, rfl, fun _ _ _ => rfl, Nat.le_refl _, Nat.le_refl _,
    Nat.le_add_right _ _, Nat.zero_le _, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_,
    fun _ h => by omega⟩
  · rw [Nat.add_sub_cancel_left]; exact hwat.slices l hl'
  · rw [Nat.sub_self]; exact .empty
  · rw [Nat.sub_self, Nat.add_sub_cancel_left]; exact List.Sublist.refl _
  · intro x hx hnz; exact absurd (ho.inv.lit_mark_zero x hx) hnz

public theorem rb_nonbin_step {F_cur : List (List Nat)} {h_out h1 : FullHdr}
    {vs_out vs1 : ArrVals} {l off sz pn p q : Nat} {w0 : BitVec 32}
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz pn p q)
    (hp_lt : p < off + sz) (hend_le : off + sz ≤ h_out.wcap.toNat)
    (hw0_eq : vs_out.watch_stk[p]? = some w0)
    (hfl0 : (w0 &&& 0x80000000#32) = 0#32) :
    p + 1 < off + sz ∧
    ∃ cref, vs1.watch_stk[p + 1]? = some cref ∧
      let wstk2 := (vs1.watch_stk.set q w0).set (q + 1) cref
      RbInner1Pure F_cur h_out h1 vs_out { vs1 with watch_stk := wstk2 } l off sz pn
        (p + 2) (q + 2) := by
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
  have hwsl1 : vs1.watch_stk.length = h_out.wcap.toNat := by
    rw [← hwc1]; exact hin.len .watch_stk (by decide)
  have hq_lo := hin.q_lo; have hqp := hin.qp
  obtain ⟨w0', cref, h2le, hw0_s, hcr_s, _, hcr_lt, hcr_ref, hrem_next, _⟩ :=
    watchSlice_step_nonbin hin.rem (by omega) (by rw [hw0_eq, Option.getD_some]; exact hfl0)
  have hw0_id : w0' = w0 := Option.some.inj (hw0_s.symm.trans hw0_eq)
  have hcr_eq1 : vs1.watch_stk[p + 1]? = some cref := (hin.tail_eq (p + 1) (by omega)).trans hcr_s
  refine ⟨by omega, cref, hcr_eq1, ?_⟩
  let wstk2 := (vs1.watch_stk.set q w0).set (q + 1) cref
  let vs2 : ArrVals := { vs1 with watch_stk := wstk2 }
  have hlen2 : ArrLensOk h1 substBinsArrs vs2 := fun a ha => by
    cases a with
    | watch_stk =>
      change wstk2.length = h1.wcap.toNat
      dsimp only [wstk2]; rw [List.length_set, List.length_set, hwsl1, hwc1]
    | _ => exact hin.len _ ha
  have hkept2 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      wstk2 l off (q + 2 - off) := by
    rw [show q + 2 - off = (q - off) + 2 by omega]
    refine wsAppendLarge (Nat.le_refl _) (fun _ r => r) (fun idx hidx => by
        dsimp only [wstk2]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
      hin.kept
      (by dsimp only [wstk2]; rw [show off + (q - off) = q by omega,
            List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)])
      (by dsimp only [wstk2]; rw [show off + (q - off) + 1 = q + 1 by omega]
          exact List.getElem?_set_self (by rw [List.length_set, hwsl1]; omega))
      hfl0 hcr_lt hcr_ref
  have hlm2 : RbLmCov h_out vs2 off (q + 2) pn := by
    intro x hx hnz
    rcases hin.lm x hx hnz with ⟨idx, hi1, hi2, hf, hv⟩ | hpb
    · left; refine ⟨idx, hi1, by omega, ?_, ?_⟩ <;>
        (dsimp only [vs2, wstk2]; rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]; assumption)
    · exact Or.inr hpb
  have hlarge2 :
      (Spec.Arena.arenaWatchLargePairs wstk2 off (q + 2 - off) ++
        Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (p + 2) (off + sz - (p + 2))).Sublist
        (Spec.Arena.arenaWatchLargePairs vs_out.watch_stk off sz) := by
    have hrem_eq : Spec.Arena.arenaWatchLargePairs vs_out.watch_stk p (off + sz - p) =
        (w0, cref) :: Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (p + 2)
          (off + sz - (p + 2)) := by
      have hp_sum : off + sz - p = (off + sz - (p + 2)) + 1 + 1 := by omega
      have hw0_s' : vs_out.watch_stk[p]?.getD 0#32 = w0 := by rw [hw0_eq, Option.getD_some]
      have hcr_s' : vs_out.watch_stk[p + 1]?.getD 0#32 = cref := by rw [hcr_s, Option.getD_some]
      have hfl0_p : (vs_out.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
        rw [hw0_s']; exact hfl0
      generalize hrhs :
          Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (p + 2) (off + sz - (p + 2)) = rhs
      rw [hp_sum]
      unfold Spec.Arena.arenaWatchLargePairs
      rw [ite_eq_left hfl0_p]
      dsimp only
      rw [hw0_s', hcr_s', hrhs]
    have hkept_eq : Spec.Arena.arenaWatchLargePairs wstk2 off (q + 2 - off) =
        Spec.Arena.arenaWatchLargePairs vs1.watch_stk off (q - off) ++ [(w0, cref)] := by
      have hsub_eq : q + 2 - off = (q - off) + 2 := by omega
      have hcon : Spec.Arena.arenaWatchLargePairs wstk2 off (q - off) =
          Spec.Arena.arenaWatchLargePairs vs1.watch_stk off (q - off) :=
        arenaWatchLargePairs_congr fun k hk => by
          dsimp only [wstk2]
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      rw [hsub_eq, ← hcon]
      have hkept_w2 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
          wstk2 l off (q - off) :=
        watchSliceOk_mono (CNF.entails_refl _) (Nat.le_refl _) (fun _ h => h)
          (fun idx hidx => by
            dsimp only [wstk2]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]) hin.kept
      exact arenaWatchLargePairs_append_large_of_ws hkept_w2
        (by dsimp only [wstk2]; rw [show off + (q - off) = q by omega,
              List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)])
        (by dsimp only [wstk2]; rw [show off + (q - off) + 1 = q + 1 by omega]
            exact List.getElem?_set_self (by rw [List.length_set, hwsl1]; omega)) hfl0
    rw [hkept_eq, List.append_assoc]
    simpa [List.singleton_append, hrem_eq] using hin.large_sub
  exact ⟨hin.hdr_eq, hlen2, hin.wvec_eq, hin.repr_eq,
    fun a ha hnot => by
      have : vs2 a = vs1 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact hin.rest_eq a ha hnot,
    by omega, by omega, by omega, hin.pn_le,
    fun idx hidx => by
      dsimp only [vs2, wstk2]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hin.tail_eq idx (by omega),
    fun idx hidx => by
      dsimp only [vs2, wstk2]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hin.out_eq idx hidx,
    by rw [show off + sz - (p + 2) = off + sz - p - 2 by omega]; exact hrem_next,
    hkept2, hlarge2, hlm2, hin.pa⟩

public theorem rb_bin_prep {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out h1 : FullHdr} {vs0 vs_out vs1 : ArrVals} {l off sz pn p q : Nat} {w0 : BitVec 32}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz pn p q)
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

public theorem rb_bin_keep_step {F_cur : List (List Nat)} {h_out h1 : FullHdr}
    {vs_out vs1 : ArrVals} {l off sz pn p q : Nat} {w0 ot : BitVec 32}
    (hb_out : SubstHdrBounds h_out)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz pn p q)
    (hot_def : ot = w0 &&& 0x7FFFFFFF#32) (hp_lt : p < off + sz)
    (hend_le : off + sz ≤ h_out.wcap.toNat)
    (hfl_bin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne_ff : w0 ≠ 0xFFFFFFFF#32)
    (hot_lt : ot.toNat < 2 * h_out.cur_vars.toNat)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause (cnfClause [l, ot.toNat]))
    (hrem_p1 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      vs_out.watch_stk l (p + 1) (off + sz - (p + 1)))
    (hw0_p : (vs_out.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) :
    let lm2 := vs1.lit_mark.set ot.toNat (vs1.lit_mark[ot.toNat]?.getD 0#8 ||| 1#8)
    let ws2 := vs1.watch_stk.set q w0
    RbInner1Pure F_cur h_out h1 vs_out { vs1 with lit_mark := lm2, watch_stk := ws2 } l off sz pn
      (p + 1) (q + 1) := by
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hmv1 : h1.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
  have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
  have hlml1 : vs1.lit_mark.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact hin.len .lit_mark (by decide)
  have hwsl1 : vs1.watch_stk.length = h_out.wcap.toNat := by
    rw [← hwc1]; exact hin.len .watch_stk (by decide)
  have hcv_le := hb_out.dense.cur_vars_le
  have hq_lo := hin.q_lo; have hqp := hin.qp
  let lm2 := vs1.lit_mark.set ot.toNat (vs1.lit_mark[ot.toNat]?.getD 0#8 ||| 1#8)
  let ws2 := vs1.watch_stk.set q w0
  let vs2 : ArrVals := { vs1 with lit_mark := lm2, watch_stk := ws2 }
  have hlen2 : ArrLensOk h1 substBinsArrs vs2 := fun a ha => by
    cases a with
    | lit_mark =>
      change lm2.length = 2 * h1.max_vars.toNat
      dsimp only [lm2]; rw [List.length_set, hlml1, hmv1]
    | watch_stk =>
      change ws2.length = h1.wcap.toNat
      dsimp only [ws2]; rw [List.length_set, hwsl1, hwc1]
    | _ => exact hin.len _ ha
  have hkept2 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      ws2 l off (q + 1 - off) := by
    rw [show q + 1 - off = (q - off) + 1 by omega]
    exact wsAppendBin (Nat.le_refl _) (fun _ r => r)
      (fun idx hidx => by dsimp only [ws2]; rw [List.getElem?_set_ne (by omega)])
      hin.kept
      (by dsimp only [ws2]; rw [show off + (q - off) = q by omega]
          exact List.getElem?_set_self (by omega))
      hfl_bin hne_ff (by rwa [← hot_def]) (by rwa [← hot_def])
  have hlm2 : RbLmCov h_out vs2 off (q + 1) pn := by
    intro x hx hnz; dsimp only [vs2, lm2, ws2] at hnz ⊢
    by_cases hxot : x = ot.toNat
    · subst hxot; left; refine ⟨q, hq_lo, by omega, ?_, ?_⟩
      · rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hfl_bin
      · rw [List.getElem?_set_self (by omega), Option.getD_some, hot_def]
    · rw [List.getElem?_set_ne (Ne.symm hxot)] at hnz
      rcases hin.lm x hx hnz with ⟨idx, hi1, hi2, hf, hv⟩ | hpb
      · left; refine ⟨idx, hi1, by omega, ?_, ?_⟩ <;> rw [List.getElem?_set_ne (by omega)]
        · exact hf
        · exact hv
      · exact Or.inr hpb
  have hlarge2 :
      (Spec.Arena.arenaWatchLargePairs ws2 off (q + 1 - off) ++
        Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (p + 1) (off + sz - (p + 1))).Sublist
        (Spec.Arena.arenaWatchLargePairs vs_out.watch_stk off sz) := by
    have hrem_eq : Spec.Arena.arenaWatchLargePairs vs_out.watch_stk p (off + sz - p) =
        Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (p + 1) (off + sz - (p + 1)) := by
      generalize hrhs :
          Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (p + 1) (off + sz - (p + 1)) = rhs
      rw [show off + sz - p = (off + sz - (p + 1)) + 1 by omega]
      unfold Spec.Arena.arenaWatchLargePairs
      rw [ite_eq_right hw0_p, hrhs]
    have hkept_eq : Spec.Arena.arenaWatchLargePairs ws2 off (q + 1 - off) =
        Spec.Arena.arenaWatchLargePairs vs1.watch_stk off (q - off) := by
      have hsub_eq : q + 1 - off = (q - off) + 1 := by omega
      have hcon : Spec.Arena.arenaWatchLargePairs ws2 off (q - off) =
          Spec.Arena.arenaWatchLargePairs vs1.watch_stk off (q - off) :=
        arenaWatchLargePairs_congr fun k hk => by
          dsimp only [ws2]; rw [List.getElem?_set_ne (by omega)]
      rw [hsub_eq, ← hcon]
      have hkept_w2 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
          ws2 l off (q - off) :=
        watchSliceOk_mono (CNF.entails_refl _) (Nat.le_refl _) (fun _ h => h)
          (fun idx hidx => by dsimp only [ws2]; rw [List.getElem?_set_ne (by omega)]) hin.kept
      exact arenaWatchLargePairs_append_bin_of_ws hkept_w2
        (by dsimp only [ws2]; rw [show off + (q - off) = q by omega,
              List.getElem?_set_self (by omega)]) hfl_bin
    rw [hkept_eq, ← hrem_eq]; exact hin.large_sub
  exact ⟨hin.hdr_eq, hlen2, hin.wvec_eq, hin.repr_eq,
    fun a ha hnot => by
      have : vs2 a = vs1 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact hin.rest_eq a ha hnot,
    by omega, by omega, by omega, hin.pn_le,
    fun idx hidx => by
      dsimp only [vs2, ws2]; rw [List.getElem?_set_ne (by omega)]; exact hin.tail_eq idx (by omega),
    fun idx hidx => by
      dsimp only [vs2, ws2]; rw [List.getElem?_set_ne (by omega)]; exact hin.out_eq idx hidx,
    hrem_p1, hkept2, hlarge2, hlm2, hin.pa⟩

public theorem rb_bin_push_step {F_cur : List (List Nat)} {h_out h1 : FullHdr}
    {vs_out vs1 : ArrVals} {l off sz pn p q : Nat} {rl rot : BitVec 32} {nb' : BitVec 64}
    (hb_out : SubstHdrBounds h_out)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz pn p q)
    (hp_lt : p < off + sz) (hpn_lt : pn < 2 * h_out.cur_vars.toNat)
    (hrl_lt : rl.toNat < 2 * h_out.cur_vars.toNat) (hrot_lt : rot.toNat < 2 * h_out.cur_vars.toNat)
    (hent_sub : (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, rot.toNat]))
    (hrem_p1 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      vs_out.watch_stk l (p + 1) (off + sz - (p + 1)))
    (hw0_p : (vs_out.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) :
    let lm3 := vs1.lit_mark.set rot.toNat (vs1.lit_mark[rot.toNat]?.getD 0#8 ||| 2#8)
    let ws1' := vs1.work_stk1.set pn rl
    let ws2' := vs1.work_stk2.set pn rot
    RbInner1Pure F_cur h_out (h1.set_num_binary nb') vs_out
      { vs1 with lit_mark := lm3, work_stk1 := ws1', work_stk2 := ws2' }
      l off sz (pn + 1) (p + 1) q := by
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hmv1 : h1.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
  have hlml1 : vs1.lit_mark.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact hin.len .lit_mark (by decide)
  have hws1l : vs1.work_stk1.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact hin.len .work_stk1 (by decide)
  have hws2l : vs1.work_stk2.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact hin.len .work_stk2 (by decide)
  have hcv_le := hb_out.dense.cur_vars_le
  have hq_lo := hin.q_lo; have hqp := hin.qp
  let lm3 := vs1.lit_mark.set rot.toNat (vs1.lit_mark[rot.toNat]?.getD 0#8 ||| 2#8)
  let ws1' := vs1.work_stk1.set pn rl
  let ws2' := vs1.work_stk2.set pn rot
  let vs3 : ArrVals := { vs1 with lit_mark := lm3, work_stk1 := ws1', work_stk2 := ws2' }
  have hlen3 : ArrLensOk (h1.set_num_binary nb') substBinsArrs vs3 := fun a ha => by
    cases a with
    | lit_mark =>
      change lm3.length = 2 * h1.max_vars.toNat
      dsimp only [lm3]; rw [List.length_set, hlml1, hmv1]
    | work_stk1 =>
      change ws1'.length = 2 * h1.max_vars.toNat
      dsimp only [ws1']; rw [List.length_set, hws1l, hmv1]
    | work_stk2 =>
      change ws2'.length = 2 * h1.max_vars.toNat
      dsimp only [ws2']; rw [List.length_set, hws2l, hmv1]
    | _ => exact hin.len _ ha
  have hlm3 : RbLmCov h_out vs3 off q (pn + 1) := by
    intro x hx hnz; dsimp only [vs3, lm3, ws2'] at hnz ⊢
    by_cases hxr : x = rot.toNat
    · subst hxr; right; refine ⟨pn, by omega, ?_⟩
      rw [List.getElem?_set_self (by omega), Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hxr)] at hnz
      rcases hin.lm x hx hnz with h1' | ⟨k, hk, hkeq⟩
      · exact Or.inl h1'
      · right; refine ⟨k, by omega, ?_⟩; rw [List.getElem?_set_ne (by omega)]; exact hkeq
  have hpa3 : RbPaOk F_cur h_out vs3 (pn + 1) := by
    intro k hk; dsimp only [vs3, ws1', ws2']
    by_cases hkp : k = pn
    · subst hkp
      rw [List.getElem?_set_self (by omega), List.getElem?_set_self (by omega),
        Option.getD_some, Option.getD_some]
      exact ⟨hrl_lt, hrot_lt, hent_sub⟩
    · rw [List.getElem?_set_ne (Ne.symm hkp), List.getElem?_set_ne (Ne.symm hkp)]
      exact hin.pa k (by omega)
  have hlarge3 :
      (Spec.Arena.arenaWatchLargePairs vs1.watch_stk off (q - off) ++
        Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (p + 1) (off + sz - (p + 1))).Sublist
        (Spec.Arena.arenaWatchLargePairs vs_out.watch_stk off sz) := by
    have hrem_eq : Spec.Arena.arenaWatchLargePairs vs_out.watch_stk p (off + sz - p) =
        Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (p + 1) (off + sz - (p + 1)) := by
      generalize hrhs :
          Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (p + 1) (off + sz - (p + 1)) = rhs
      rw [show off + sz - p = (off + sz - (p + 1)) + 1 by omega]
      unfold Spec.Arena.arenaWatchLargePairs
      rw [ite_eq_right hw0_p, hrhs]
    rw [← hrem_eq]; exact hin.large_sub
  exact ⟨rbHdrEq_set_num_binary hin.hdr_eq nb', hlen3, hin.wvec_eq, hin.repr_eq,
    fun a ha hnot => by
      have : vs3 a = vs1 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact hin.rest_eq a ha hnot,
    hq_lo, by omega, by omega, by omega,
    fun idx hidx => hin.tail_eq idx (by omega), hin.out_eq, hrem_p1, hin.kept, hlarge3,
    hlm3, hpa3⟩

public theorem rb_bin_nb_step {F_cur : List (List Nat)} {h_out h1 : FullHdr}
    {vs_out vs1 : ArrVals} {l off sz pn p q : Nat} {nb' : BitVec 64}
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz pn p q)
    (hp_lt : p < off + sz)
    (hrem_p1 : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      vs_out.watch_stk l (p + 1) (off + sz - (p + 1)))
    (hw0_p : (vs_out.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) :
    RbInner1Pure F_cur h_out (h1.set_num_binary nb') vs_out vs1 l off sz pn (p + 1) q := by
  have hlarge :
      (Spec.Arena.arenaWatchLargePairs vs1.watch_stk off (q - off) ++
        Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (p + 1) (off + sz - (p + 1))).Sublist
        (Spec.Arena.arenaWatchLargePairs vs_out.watch_stk off sz) := by
    have hrem_eq : Spec.Arena.arenaWatchLargePairs vs_out.watch_stk p (off + sz - p) =
        Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (p + 1) (off + sz - (p + 1)) := by
      generalize hrhs :
          Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (p + 1) (off + sz - (p + 1)) = rhs
      rw [show off + sz - p = (off + sz - (p + 1)) + 1 by omega]
      unfold Spec.Arena.arenaWatchLargePairs
      rw [ite_eq_right hw0_p, hrhs]
    rw [← hrem_eq]; exact hin.large_sub
  exact ⟨rbHdrEq_set_num_binary hin.hdr_eq nb',
   fun a ha => by rw [expectedArrLen_congr_hdr (h := h1) (h' := h1.set_num_binary nb') rfl]
                  exact hin.len a ha,
   hin.wvec_eq, hin.repr_eq, hin.rest_eq, hin.q_lo, by have := hin.qp; omega, by omega, hin.pn_le,
   fun idx hidx => hin.tail_eq idx (by omega), hin.out_eq, hrem_p1, hin.kept, hlarge, hin.lm,
   hin.pa⟩

public theorem rb_inner1_to_clear1 {F_cur : List (List Nat)} {h_out h1 : FullHdr}
    {vs_out vs1 : ArrVals} {l off sz pn p q : Nat}
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l off sz pn p q) :
    RbClear1Pure h_out h1 h1 vs_out vs1 vs1 off q pn off :=
  ⟨hin.hdr_eq, hin.len, hin.wvec_eq, hin.repr_eq, rfl, rfl, rfl, rfl, hin.rest_eq,
   Nat.le_refl _, hin.q_lo, hin.lm⟩

public theorem rb_clear1_bin_step {F_cur : List (List Nat)} {h_out h1 h2 : FullHdr}
    {vs_out vs1 vs2 : ArrVals} {l off q_n pn_n ci : Nat}
    (hb_out : SubstHdrBounds h_out)
    (hkept : WatchSliceOk F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs_out.arena
      vs1.watch_stk l off (q_n - off))
    (hc2 : RbClear1Pure h_out h1 h2 vs_out vs1 vs2 off q_n pn_n ci)
    (hci_lt : ci < q_n)
    (hf_ne : (vs2.watch_stk[ci]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) :
    let lit_ci := vs2.watch_stk[ci]?.getD 0#32 &&& 0x7FFFFFFF#32
    lit_ci.toNat < 2 * h_out.cur_vars.toNat ∧
    RbClear1Pure h_out h1 h2 vs_out vs1 { vs2 with lit_mark := vs2.lit_mark.set lit_ci.toNat 0#8 }
      off q_n pn_n (ci + 1) := by
  have hfr2 := rbHdrEq_denseFrame hc2.hdr_eq
  have hmv2 : h2.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr2.cfg
  have hlml2 : vs2.lit_mark.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv2]; exact hc2.len .lit_mark (by decide)
  have hcv_le := hb_out.dense.cur_vars_le
  have hci_lo := hc2.ci_lo
  have hbin_lt : (vs2.watch_stk[ci]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat <
      2 * h_out.cur_vars.toNat := by
    rw [hc2.wstk_eq] at hf_ne ⊢
    exact wsBinLtOfFlag hkept ci hci_lo (by omega) hf_ne
  refine ⟨hbin_lt, ?_⟩
  let clit := (vs2.watch_stk[ci]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat
  let vs2' : ArrVals := { vs2 with lit_mark := vs2.lit_mark.set clit 0#8 }
  have hlen2' : ArrLensOk h2 substBinsArrs vs2' := fun a ha => by
    cases a with
    | lit_mark =>
      change (vs2.lit_mark.set clit 0#8).length = 2 * h2.max_vars.toNat
      rw [List.length_set, hlml2, hmv2]
    | _ => exact hc2.len _ ha
  refine ⟨hc2.hdr_eq, hlen2', hc2.wvec_eq, hc2.repr_eq, hc2.wstk_eq, hc2.ws1_eq, hc2.ws2_eq,
    hc2.nb_eq,
    fun a ha hnot => by
      have : vs2' a = vs2 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact hc2.rest_eq a ha hnot,
    by omega, by omega, fun x hx hnz => ?_⟩
  dsimp only [vs2'] at hnz ⊢
  by_cases hxc : x = clit
  · subst hxc; rw [List.getElem?_set_self (by omega), Option.getD_some] at hnz
    exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hxc)] at hnz
    rcases hc2.lm x hx hnz with ⟨idx, hi1, hi2, hf, hv⟩ | hpb
    · left; have hne_ci : idx ≠ ci := by rintro rfl; exact hxc hv.symm
      exact ⟨idx, by omega, hi2, hf, hv⟩
    · exact Or.inr hpb

public theorem rb_clear1_nonbin_step {h_out h1 h2 : FullHdr} {vs_out vs1 vs2 : ArrVals}
    {off q_n pn_n ci : Nat} (hc2 : RbClear1Pure h_out h1 h2 vs_out vs1 vs2 off q_n pn_n ci)
    (hci_lt : ci < q_n) (hf_eq : (vs2.watch_stk[ci]?.getD 0#32 &&& 0x80000000#32) = 0#32) :
    RbClear1Pure h_out h1 h2 vs_out vs1 vs2 off q_n pn_n (ci + 1) :=
  ⟨hc2.hdr_eq, hc2.len, hc2.wvec_eq, hc2.repr_eq, hc2.wstk_eq, hc2.ws1_eq, hc2.ws2_eq, hc2.nb_eq,
   hc2.rest_eq, by have := hc2.ci_lo; omega, by omega, fun x hx hnz => by
     rcases hc2.lm x hx hnz with ⟨idx, hi1, hi2, hf, hv⟩ | hpb
     · left; have hne_ci : idx ≠ ci := by rintro rfl; exact hf hf_eq
       exact ⟨idx, by omega, hi2, hf, hv⟩
     · exact Or.inr hpb⟩

public theorem rb_clear1_to_clear2 {h_out h1 h2 : FullHdr} {vs_out vs1 vs2 : ArrVals}
    {off q_n pn_n ci : Nat} (hc2 : RbClear1Pure h_out h1 h2 vs_out vs1 vs2 off q_n pn_n ci)
    (hge : q_n ≤ ci) : RbClear2Pure h_out h1 h2 vs_out vs1 vs2 pn_n 0 :=
  ⟨hc2.hdr_eq, hc2.len, hc2.wvec_eq, hc2.repr_eq, hc2.wstk_eq, hc2.ws1_eq, hc2.ws2_eq, hc2.nb_eq,
   hc2.rest_eq, Nat.zero_le _, fun x hx hnz => by
     rcases hc2.lm x hx hnz with ⟨idx, hi1, hi2, _⟩ | ⟨k, hk, heq⟩
     · omega
     · exact ⟨k, Nat.zero_le _, hk, heq⟩⟩

public theorem rb_clear2_step {F_cur : List (List Nat)} {h_out h1 h2b : FullHdr}
    {vs_out vs1 vs2b : ArrVals} {pn_n ci2 : Nat}
    (hb_out : SubstHdrBounds h_out) (hpa : RbPaOk F_cur h_out vs1 pn_n)
    (hc2b : RbClear2Pure h_out h1 h2b vs_out vs1 vs2b pn_n ci2) (hci2_lt : ci2 < pn_n) :
    let pblit := (vs2b.work_stk2[ci2]?.getD 0#32).toNat
    pblit < 2 * h_out.cur_vars.toNat ∧
    RbClear2Pure h_out h1 h2b vs_out vs1 { vs2b with lit_mark := vs2b.lit_mark.set pblit 0#8 }
      pn_n (ci2 + 1) := by
  have hfr := rbHdrEq_denseFrame hc2b.hdr_eq
  have hmv : h2b.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hlml : vs2b.lit_mark.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv]; exact hc2b.len .lit_mark (by decide)
  have hcv_le := hb_out.dense.cur_vars_le
  have hpb_lt : (vs2b.work_stk2[ci2]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat := by
    rw [hc2b.ws2_eq]; exact (hpa ci2 hci2_lt).2.1
  refine ⟨hpb_lt, ?_⟩
  let pblit := (vs2b.work_stk2[ci2]?.getD 0#32).toNat
  let vs' : ArrVals := { vs2b with lit_mark := vs2b.lit_mark.set pblit 0#8 }
  have hlen' : ArrLensOk h2b substBinsArrs vs' := fun a ha => by
    cases a with
    | lit_mark =>
      change (vs2b.lit_mark.set pblit 0#8).length = 2 * h2b.max_vars.toNat
      rw [List.length_set, hlml, hmv]
    | _ => exact hc2b.len _ ha
  refine ⟨hc2b.hdr_eq, hlen', hc2b.wvec_eq, hc2b.repr_eq, hc2b.wstk_eq, hc2b.ws1_eq, hc2b.ws2_eq,
    hc2b.nb_eq,
    fun a ha hnot => by
      have : vs' a = vs2b a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact hc2b.rest_eq a ha hnot,
    by omega, fun x hx hnz => ?_⟩
  dsimp only [vs'] at hnz ⊢
  by_cases hxp : x = pblit
  · subst hxp; rw [List.getElem?_set_self (by omega), Option.getD_some] at hnz
    exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hxp)] at hnz
    obtain ⟨k, hk1, hk2, hkeq⟩ := hc2b.lm x hx hnz
    have hne_k : k ≠ ci2 := by rintro rfl; exact hxp hkeq.symm
    exact ⟨k, by omega, hk2, hkeq⟩

public theorem rb_clear2_to_trim {h_out h1 h2b : FullHdr} {vs_out vs1 vs2b : ArrVals}
    {q_n off sz pn_n ci2 : Nat} (hc2b : RbClear2Pure h_out h1 h2b vs_out vs1 vs2b pn_n ci2)
    (hq_hi : q_n ≤ off + sz) (hge : pn_n ≤ ci2) :
    LitMarkZero h_out vs2b.lit_mark ∧
    RbTrimPure h_out h1 h2b vs_out vs1 vs2b vs2b q_n off sz q_n :=
  ⟨fun x hx => Classical.byContradiction fun hnz => by
     obtain ⟨k, hk1, hk2, _⟩ := hc2b.lm x hx hnz; omega,
   ⟨hc2b.hdr_eq, hc2b.len, hc2b.wvec_eq, hc2b.repr_eq, rfl, hc2b.ws1_eq, hc2b.ws2_eq, hc2b.nb_eq,
    hc2b.rest_eq, Nat.le_refl _, hq_hi, fun _ _ => by rw [hc2b.wstk_eq]⟩⟩

public theorem rb_trim_step {h_out h1 h3 : FullHdr} {vs_out vs1 vs2b vs3 : ArrVals}
    {q_n off sz ci3 : Nat} (ht : RbTrimPure h_out h1 h3 vs_out vs1 vs2b vs3 q_n off sz ci3)
    (hci3_lt : ci3 < off + sz) :
    RbTrimPure h_out h1 h3 vs_out vs1 vs2b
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
  exact ⟨ht.hdr_eq, hlen', ht.wvec_eq, ht.repr_eq, ht.lm_eq, ht.ws1_eq, ht.ws2_eq, ht.nb_eq,
    fun a ha hnot => by
      have : vs' a = vs3 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
      rw [this]; exact ht.rest_eq a ha hnot,
    by have := ht.ci3_lo; omega, by omega, fun idx hidx => by
      have hne : ci3 ≠ idx := by have := ht.ci3_lo; omega
      dsimp only [vs']; rw [List.getElem?_set_ne hne]; exact ht.out_eq idx hidx⟩

public theorem rb_finish_slice {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out h1 h3 : FullHdr} {vs0 vs_out vs1 vs2b vs3 : ArrVals}
    {l pn p q ci3 : Nat} {wu4 : BitVec 64}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l (watchOff vs_out.watch_vec l)
      (watchSize vs_out.watch_vec l) pn p q)
    (ht : RbTrimPure h_out h1 h3 vs_out vs1 vs2b vs3 q (watchOff vs_out.watch_vec l)
      (watchSize vs_out.watch_vec l) ci3)
    (hlm_zero : LitMarkZero h_out vs2b.lit_mark)
    (hl_lt : l < 2 * h_out.cur_vars.toNat) (hq_hi : q ≤ watchOff vs_out.watch_vec l +
      watchSize vs_out.watch_vec l) :
    let h4 := h3.set_wusable wu4
    let vs4 : ArrVals :=
      { vs3 with
        watch_vec := vs3.watch_vec.set (2 * l + 1)
          (BitVec.ofNat 32 (q - watchOff vs_out.watch_vec l)) }
    RbHdrEq h_out h4 ∧ DenseHdrFrame h0 h4 ∧ SubstHdrBounds h4 ∧
    ArrLensOk h4 substBinsArrs vs4 ∧ SubstRewriteInvW F0 F_cur h4 vs4 ∧
    DenseWatchLargeOk (h4.set_oom 1#64) vs4 ∧
    h4.fuel = h0.fuel ∧ h4.arena_len = h0.arena_len ∧ vs4.arena = vs0.arena ∧
    ReprEquiv F_cur h4.cur_vars.toNat vs4.repr ∧ RbPaOk F_cur h_out vs4 pn ∧
    RbEmitPure F0 F_cur h0 h4 vs0 vs4 vs4 pn 0 := by
  let off := watchOff vs_out.watch_vec l
  let sz := watchSize vs_out.watch_vec l
  let h4 := h3.set_wusable wu4
  let vs4 : ArrVals :=
    { vs3 with watch_vec := vs3.watch_vec.set (2 * l + 1) (BitVec.ofNat 32 (q - off)) }
  have heq4 : RbHdrEq h_out h4 := rbHdrEq_set_wusable ht.hdr_eq wu4
  have hfr_o4 : DenseHdrFrame h_out h4 := rbHdrEq_denseFrame heq4
  have hfr4 : DenseHdrFrame h0 h4 := DenseHdrFrame.trans ho.fr hfr_o4
  have hb4 : SubstHdrBounds h4 := rbHdrEq_bounds heq4 ho.hb
  have hmv3 : h3.max_vars = h_out.max_vars :=
    congrArg FullHdrCfg.max_vars (rbHdrEq_denseFrame ht.hdr_eq).cfg
  have hwvl3 : vs3.watch_vec.length = 4 * h_out.max_vars.toNat := by
    rw [← hmv3]; exact ht.len .watch_vec (by decide)
  have hlen4 : ArrLensOk h4 substBinsArrs vs4 := fun a ha => by
    by_cases hwv : a = .watch_vec
    · subst hwv
      change (vs3.watch_vec.set _ _).length = 4 * h4.max_vars.toNat
      rw [List.length_set, hwvl3]
      exact congrArg (4 * BitVec.toNat ·) (congrArg FullHdrCfg.max_vars hfr_o4.cfg).symm
    · have : vs4 a = vs3 a := by cases a <;> first | rfl | exact absurd rfl hwv
      rw [this, expectedArrLen_congr_hdr (h := h3) (h' := h4) rfl]; exact ht.len a ha
  have hwat_out := rb_outer_watches ho.inv
  have hwat4 : WatchesInv F_cur h_out.cur_vars.toNat h_out.arena_len.toNat h_out.wlen.toNat
      vs_out.arena vs4.watch_vec vs4.watch_stk := by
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
    dsimp only [vs4]; rw [ht.wvec_eq]
    exact watchesInv_update_slice hwat_out ho.hb.dense.cur_vars_le
      (by rw [← ht.wvec_eq]; exact hwvl3) hl_lt hin.q_lo hq_hi hout4 hslice4
  have hrest4 : ∀ a ∈ substBinsArrs, a ∉ rbScanArrs → vs4 a = vs_out a := fun a ha hnot => by
    have : vs4 a = vs3 a := by cases a <;> first | rfl | exact absurd (by decide) hnot
    rw [this]; exact ht.rest_eq a ha hnot
  have hw4_v : CoreWitnessInv F0 F_cur h_out vs4 := by
    have hw_old := ho.inv.core.witness
    have h1 : vs4.values = vs_out.values := hrest4 .values (by decide) (by decide)
    have h2 : vs4.level = vs_out.level := hrest4 .level (by decide) (by decide)
    have h3' : vs4.reason = vs_out.reason := hrest4 .reason (by decide) (by decide)
    have h4' : vs4.trail = vs_out.trail := hrest4 .trail (by decide) (by decide)
    have h5 : vs4.trail_pos = vs_out.trail_pos := hrest4 .trail_pos (by decide) (by decide)
    have h6 : vs4.frame_trail = vs_out.frame_trail := hrest4 .frame_trail (by decide) (by decide)
    have h7 : vs4.arena = vs_out.arena := hrest4 .arena (by decide) (by decide)
    exact
      { ext_sound := hw_old.ext_sound, inconsistent_sound := hw_old.inconsistent_sound
        arena := h7.symm ▸ hw_old.arena
        watches := by
          unfold ModeWatchesInv; simp only [ho.inv.core.dense_zero, ↓reduceIte]
          rw [h7]; exact hwat4
        cur_level_le := hw_old.cur_level_le, trail_lits_lt := h4'.symm ▸ hw_old.trail_lits_lt
        trail_vars_nodup := h4'.symm ▸ hw_old.trail_vars_nodup
        vals_domain := h1.symm ▸ hw_old.vals_domain
        vals_true_iff := h1.symm ▸ h4'.symm ▸ hw_old.vals_true_iff
        vals_false_iff := h1.symm ▸ h4'.symm ▸ hw_old.vals_false_iff
        lvl_le := h2.symm ▸ h4'.symm ▸ hw_old.lvl_le
        dec_earliest := h2.symm ▸ h3'.symm ▸ h4'.symm ▸ hw_old.dec_earliest
        levels_inhabited := h2.symm ▸ h4'.symm ▸ hw_old.levels_inhabited
        level0_sound := h2.symm ▸ h4'.symm ▸ hw_old.level0_sound
        trail_pos_inv := h5.symm ▸ h4'.symm ▸ hw_old.trail_pos_inv
        level0_rsn_none := h2.symm ▸ h3'.symm ▸ h4'.symm ▸ hw_old.level0_rsn_none
        frame_trail_lt := h6.symm ▸ hw_old.frame_trail_lt
        frame_trail_mono := h6.symm ▸ hw_old.frame_trail_mono
        frame_trail_before_lt := h6.symm ▸ h2.symm ▸ h4'.symm ▸ hw_old.frame_trail_before_lt
        reason_inv := h4'.symm ▸ h3'.symm ▸ h2.symm ▸ h7.symm ▸ hw_old.reason_inv
        reason_lit_mem := h4'.symm ▸ h3'.symm ▸ h7.symm ▸ hw_old.reason_lit_mem
        srch_ok := h7.symm ▸ hw_old.srch_ok }
  have hinc4 : h4.inconsistent = h_out.inconsistent := by rw [show RbHdrEq h_out h4 from heq4]; rfl
  have hal4 : h4.arena_len = h_out.arena_len := by rw [show RbHdrEq h_out h4 from heq4]; rfl
  have hwl4 : h4.wlen = h_out.wlen := by rw [show RbHdrEq h_out h4 from heq4]; rfl
  have hdm4 : h4.dense_mode = h_out.dense_mode := by rw [show RbHdrEq h_out h4 from heq4]; rfl
  have hcl4 : h4.cur_level = h_out.cur_level := by rw [show RbHdrEq h_out h4 from heq4]; rfl
  have hte4 : h4.trail_end = h_out.trail_end := by rw [show RbHdrEq h_out h4 from heq4]; rfl
  have hfl4 : h4.fuel = h0.fuel :=
    (by rw [show RbHdrEq h_out h4 from heq4]; rfl : h4.fuel = h_out.fuel).trans ho.fuel_eq
  have har4 : vs4.arena = vs0.arena := (hrest4 .arena (by decide) (by decide)).trans ho.ar_eq
  have har_o : vs4.arena = vs_out.arena := hrest4 .arena (by decide) (by decide)
  have hmv4 : h4.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr_o4.cfg
  have hinv4 : SubstRewriteInvW F0 F_cur h4 vs4 :=
    { core :=
        { witness := coreWitnessInv_congr_hdr hfr_o4.cur_vars hinc4 hal4 hwl4 hdm4 hcl4 hte4 hw4_v
          cur_level_zero := hcl4.trans ho.inv.core.cur_level_zero
          arena_nodup := by rw [hal4, har_o]; exact ho.inv.core.arena_nodup
          dense_zero := hdm4.trans ho.inv.core.dense_zero }
      lit_mark_zero := fun x hx => by
        change vs3.lit_mark[x]?.getD 0#8 = 0#8
        rw [ht.lm_eq]; exact hlm_zero x (by rw [hmv4] at hx; exact hx) }
  have hrepr4 : ReprEquiv F_cur h4.cur_vars.toNat vs4.repr := by
    change ReprEquiv F_cur h4.cur_vars.toNat vs3.repr
    rw [hfr_o4.cur_vars, ht.repr_eq]; exact ho.repr_ok
  have hpa4 : RbPaOk F_cur h_out vs4 pn := by
    intro k hk; change (vs3.work_stk1[k]?.getD 0#32).toNat < _ ∧ _
    rw [ht.ws1_eq, ht.ws2_eq]; exact hin.pa k hk
  have hwat4 : DenseWatchLargeOk (h4.set_oom 1#64) vs4 := by
    refine denseWatchLargeOk_set_oom_of_sublist ho.wat hdm4 hfr_o4.cur_vars hal4 har_o fun l' hl'
      => ?_
    by_cases hll : l' = l
    · subst hll
      have hwc : h_out.wcap.toNat < 2 * dimacsBound := ho.hb.dense.wcap_lt
      have hwl_le := ho.hb.dense.wlen_le
      have hcv_le := ho.hb.dense.cur_vars_le
      have hbd_l := hwat_out.layout.bounds l' hl'
      unfold dimacsBound at hwc
      have hoff4 : watchOff vs4.watch_vec l' = off := by
        dsimp only [vs4, watchOff, off]
        rw [ht.wvec_eq, List.getElem?_set_ne (by omega)]
      have hsz4 : watchSize vs4.watch_vec l' = q - off := by
        have hlt3 : 2 * l' + 1 < vs3.watch_vec.length := by rw [hwvl3]; omega
        have hqp : q - off < 2 ^ 32 := by
          have := hin.qp; have := hin.p_hi
          change watchOff vs_out.watch_vec l' + watchSize vs_out.watch_vec l' ≤
            h_out.wlen.toNat at hbd_l
          dsimp only [off, sz] at *; omega
        dsimp only [vs4, watchSize, off]
        rw [List.getElem?_set_self hlt3, Option.getD_some, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hqp]
      have hcon : Spec.Arena.arenaWatchLargePairs vs3.watch_stk off (q - off) =
          Spec.Arena.arenaWatchLargePairs vs1.watch_stk off (q - off) :=
        arenaWatchLargePairs_congr fun k hk => ht.out_eq (off + k) (Or.inl (by omega))
      change (Spec.Arena.arenaWatchLargePairs vs3.watch_stk (watchOff vs4.watch_vec l')
        (watchSize vs4.watch_vec l')).Sublist _
      rw [hoff4, hsz4, hcon]
      exact (List.sublist_append_left _ _).trans hin.large_sub
    · have hoff4 : watchOff vs4.watch_vec l' = watchOff vs_out.watch_vec l' := by
        dsimp only [vs4, watchOff]; rw [ht.wvec_eq, List.getElem?_set_ne (by omega)]
      have hsz4 : watchSize vs4.watch_vec l' = watchSize vs_out.watch_vec l' := by
        dsimp only [vs4, watchSize]; rw [ht.wvec_eq, List.getElem?_set_ne (by omega)]
      change (Spec.Arena.arenaWatchLargePairs vs3.watch_stk (watchOff vs4.watch_vec l')
        (watchSize vs4.watch_vec l')).Sublist _
      rw [hoff4, hsz4]
      cases hsz0 : watchSize vs_out.watch_vec l' with
      | zero => exact List.Sublist.refl _
      | succ sz0 =>
        have hout4 : ∀ idx, (idx < off ∨ off + sz ≤ idx) →
            vs3.watch_stk[idx]? = vs_out.watch_stk[idx]? := fun idx hidx => by
          rw [ht.out_eq idx (hidx.elim (fun h1 => Or.inl (by have := hin.q_lo; omega)) Or.inr)]
          exact hin.out_eq idx hidx
        by_cases hsz_pos : 0 < sz
        · have hdis := hwat_out.layout.disjoint l' l hl' hl_lt hll (by omega) hsz_pos
          have hdis' : watchOff vs_out.watch_vec l' + (sz0 + 1) ≤ off ∨
              off + sz ≤ watchOff vs_out.watch_vec l' := by
            simpa only [hsz0] using hdis
          rw [← hsz0, arenaWatchLargePairs_congr fun k hk => hout4 _ (by
            rcases hdis' with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega))]
          exact List.Sublist.refl _
        · rw [← hsz0, arenaWatchLargePairs_congr fun k hk =>
            hout4 _ (by dsimp only [sz] at hsz_pos; omega)]
          exact List.Sublist.refl _
  exact ⟨heq4, hfr4, hb4, hlen4, hinv4, hwat4, hfl4, hal4.trans ho.alen_eq, har4, hrepr4, hpa4,
    ⟨hfr4, hb4, hlen4, hinv4, hwat4, hfl4, hal4.trans ho.alen_eq, har4, hrepr4, rfl, rfl,
     Nat.zero_le _⟩⟩

public theorem rb_emit_after_unit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h5 h6 : FullHdr} {vs0 vs4 vs5 vs6 : ArrVals} {pn_n ci4 : Nat}
    (he : RbEmitPure F0 F_cur h0 h5 vs0 vs4 vs5 pn_n ci4)
    (hfr : DenseHdrFrame h5 h6) (hb6 : SubstHdrBounds h6) (hlen6 : ArrLensOk h6 substBinsArrs vs6)
    (hw6 : CoreWitnessInv F0 F_cur h6 vs6)
    (hwat_fn : DenseWatchLargeOk (h5.set_oom 1#64) vs5 → DenseWatchLargeOk (h6.set_oom 1#64) vs6)
    (hl06 : h6.cur_level = 0#64)
    (hdm6 : h6.dense_mode = 0#64) (hfl6 : h6.fuel = h5.fuel)
    (hal6 : h6.arena_len = h5.arena_len) (har6 : vs6.arena = vs5.arena)
    (hpres : ∀ a ∈ substBinsArrs, a ∉ denseUnitArrs → vs6 a = vs5 a) :
    RbEmitPure F0 F_cur h0 h6 vs0 vs4 vs6 pn_n ci4 := by
  have hlm6 : vs6.lit_mark = vs5.lit_mark := hpres .lit_mark (by decide) (by decide)
  have hrp6 : vs6.repr = vs5.repr := hpres .repr (by decide) (by decide)
  have hws1 : vs6.work_stk1 = vs5.work_stk1 := hpres .work_stk1 (by decide) (by decide)
  have hws2 : vs6.work_stk2 = vs5.work_stk2 := hpres .work_stk2 (by decide) (by decide)
  have hmv : h6.max_vars = h5.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  exact
    ⟨DenseHdrFrame.trans he.fr hfr, hb6, hlen6,
     ⟨⟨hw6, hl06, by rw [hal6, har6]; exact he.inv.core.arena_nodup, hdm6⟩,
      fun x hx => by rw [hlm6]; exact he.inv.lit_mark_zero x (by rw [← hmv]; exact hx)⟩,
     hwat_fn he.wat,
     hfl6.trans he.fuel_eq, hal6.trans he.alen_eq, har6.trans he.ar_eq,
     by rw [hfr.cur_vars, hrp6]; exact he.repr_ok,
     hws1.trans he.ws1_eq, hws2.trans he.ws2_eq, he.ci4_le⟩

public theorem rb_emit_after_bin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h5 h6 : FullHdr} {vs0 vs4 vs5 vs6 : ArrVals} {pn_n ci4 : Nat}
    (he : RbEmitPure F0 F_cur h0 h5 vs0 vs4 vs5 pn_n ci4)
    (hfr : DenseHdrFrame h5 h6) (hb6 : SubstHdrBounds h6) (hlen6 : ArrLensOk h6 substBinsArrs vs6)
    (hw6 : CoreWitnessInv F0 F_cur h6 vs6)
    (hwat_fn : DenseWatchLargeOk (h5.set_oom 1#64) vs5 → DenseWatchLargeOk (h6.set_oom 1#64) vs6)
    (hl06 : h6.cur_level = 0#64)
    (hdm6 : h6.dense_mode = 0#64) (hfl6 : h6.fuel = h5.fuel)
    (hal6 : h6.arena_len = h5.arena_len) (har6 : vs6.arena = vs5.arena)
    (hpres : ∀ a ∈ substBinsArrs, a ∉ addBinArrs → vs6 a = vs5 a) :
    RbEmitPure F0 F_cur h0 h6 vs0 vs4 vs6 pn_n ci4 := by
  have hlm6 : vs6.lit_mark = vs5.lit_mark := hpres .lit_mark (by decide) (by decide)
  have hrp6 : vs6.repr = vs5.repr := hpres .repr (by decide) (by decide)
  have hws1 : vs6.work_stk1 = vs5.work_stk1 := hpres .work_stk1 (by decide) (by decide)
  have hws2 : vs6.work_stk2 = vs5.work_stk2 := hpres .work_stk2 (by decide) (by decide)
  have hmv : h6.max_vars = h5.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  exact
    ⟨DenseHdrFrame.trans he.fr hfr, hb6, hlen6,
     ⟨⟨hw6, hl06, by rw [hal6, har6]; exact he.inv.core.arena_nodup, hdm6⟩,
      fun x hx => by rw [hlm6]; exact he.inv.lit_mark_zero x (by rw [← hmv]; exact hx)⟩,
     hwat_fn he.wat,
     hfl6.trans he.fuel_eq, hal6.trans he.alen_eq, har6.trans he.ar_eq,
     by rw [hfr.cur_vars, hrp6]; exact he.repr_ok,
     hws1.trans he.ws1_eq, hws2.trans he.ws2_eq, he.ci4_le⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
