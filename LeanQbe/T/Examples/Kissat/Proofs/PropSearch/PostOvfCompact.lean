/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_flush_delayed_slow
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Post-Scan Watch-Slice Compaction (`Proofs.PropSearch.PostOvfCompact`)

Structured QBE expressions and FrameCalc WP proofs for the `J2` watch-slice compaction and `J4`
`0xFFFFFFFF` sentinel-fill tail (`fillSentinelExpr`, `compactSliceExpr`) shared across the four
`PropSearch` propagation loops.

Zero `Proof.*` imports (`R3`), zero `Src.*` imports, zero hub imports (`R9`), zero
`public section` (`R2`), `framecalc.check = true` (`R7`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.ExtHashMap
open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Structured Expressions (`J2` / `J4`) -/

/-- `J4` loop filling `watch_stk[q1 ..< ed]` with `0xFFFFFFFF` sentinels before jumping to `j3`. -/
@[expose] public def fillSentinelExpr (wstkPtr q1 ed : BitVec 64)
    (j3 : Cont []) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun j4 =>
      Blocks.cons
        (fun b4 =>
          let k := b4.1
          cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide)) (Arg.var k, Arg.var ed, ())
            fun c =>
            Expr.jnz (Arg.var c.1)
              (cLet (OpCode.mul i64) (Arg.var k, Arg.imm 4, ()) fun koff =>
                cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var koff.1, ()) fun kaddr =>
                  cSt i32 (Arg.imm 4294967295) (Arg.var kaddr.1)
                    (cLet (OpCode.add i64) (Arg.var k, Arg.imm 1, ()) fun k1 =>
                      Expr.jump j4.1 (Arg.var k1.1, ())))
              (Expr.jump j3 ()))
        Blocks.nil)
    fun j4 => Expr.jump j4.1 (Arg.var q1, ())

/-- `J2` compaction + `watch_vec` length update + sentinel fill tail entering `kAfter`. -/
@[expose] public def compactSliceExpr (ctx : PropStaticCtx) (wstkPtr nl64 off p q ed : BitVec 64)
    (kAfter : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun j2 =>
      Blocks.cons
        (fun b2 =>
          let p' := b2.1
          let q' := b2.2.1
          cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide)) (Arg.var p', Arg.var ed, ())
            fun c =>
            Expr.jnz (Arg.var c.1)
              (cLet (OpCode.mul i64) (Arg.var q', Arg.imm 4, ()) fun qoff =>
                cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff.1, ()) fun qaddr =>
                  cLet (OpCode.mul i64) (Arg.var p', Arg.imm 4, ()) fun poff =>
                    cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var poff.1, ()) fun paddr =>
                      cLd i32 (Arg.var paddr.1) fun w =>
                        cSt i32 (Arg.var w) (Arg.var qaddr.1)
                          (cLet (OpCode.add i64) (Arg.var q', Arg.imm 1, ()) fun q1 =>
                            cLet (OpCode.add i64) (Arg.var p', Arg.imm 1, ()) fun p1 =>
                              Expr.jump j2.1 (Arg.var p1.1, Arg.var q1.1, ())))
              (cLet (OpCode.add i64) (Arg.var nl64, Arg.imm 1, ()) fun szidx =>
                cLet (OpCode.mul i64) (Arg.var szidx.1, Arg.imm 4, ()) fun szoff =>
                  cLet (OpCode.add i64) (Arg.var ctx.wvecPtr, Arg.var szoff.1, ()) fun szaddr =>
                    cLet (OpCode.sub i64) (Arg.var q', Arg.var off, ()) fun nsz64 =>
                      cLet (OpCode.trunc 64 32) (Arg.var nsz64.1, ()) fun nsz32 =>
                        cSt i32 (Arg.var nsz32.1) (Arg.var szaddr.1)
                          (Expr.group (sig := [[]])
                            (fun _ => Blocks.cons (fun _ => kAfter) Blocks.nil)
                            fun j3 =>
                            cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                              (Arg.var q', Arg.var ed, ()) fun hasDead =>
                              Expr.jnz (Arg.var hasDead.1)
                                (cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 464, ()) fun wua1 =>
                                  cLd i64 (Arg.var wua1.1) fun wu0 =>
                                    cLet (OpCode.sub i64) (Arg.var ed, Arg.var q', ()) fun freed =>
                                      cLet (OpCode.add i64) (Arg.var wu0, Arg.var freed.1, ())
                                        fun wu1 =>
                                        cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 464, ())
                                          fun wua2 =>
                                          cSt i64 (Arg.var wu1.1) (Arg.var wua2.1)
                                            (fillSentinelExpr wstkPtr q' ed j3.1))
                                (Expr.jump j3.1 ()))))
        Blocks.nil)
    fun j2 => Expr.jump j2.1 (Arg.var p, Arg.var q, ())

/-! ## 2. Slice Compaction Pure Helpers -/

private theorem watchSliceOk_concat {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n m : Nat}
    (h1 : WatchSliceOk F_cur cv al ar wstk lit p n)
    (h2 : WatchSliceOk F_cur cv al ar wstk lit (p + n) m) :
    WatchSliceOk F_cur cv al ar wstk lit p (n + m) := by
  induction h1 with
  | empty => simpa using h2
  | @bin p' rem' w0 hw0 hbin hne hlt hent htail ih =>
      rw [Nat.add_right_comm]
      have h2' : WatchSliceOk F_cur cv al ar wstk lit ((p' + 1) + rem') m := by
        rwa [show (p' + 1) + rem' = p' + (rem' + 1) by omega]
      exact WatchSliceOk.bin hw0 hbin hne hlt hent (ih h2')
  | @large p' rem' w0 cref hw0 hcr hfl hcr_lt hcr_ref htail ih =>
      rw [Nat.add_right_comm]
      have h2' : WatchSliceOk F_cur cv al ar wstk lit ((p' + 2) + rem') m := by
        rwa [show (p' + 2) + rem' = p' + (rem' + 2) by omega]
      exact WatchSliceOk.large hw0 hcr hfl hcr_lt hcr_ref (ih h2')

private theorem arenaWatchLargePairs_step_bin {wstk : List (BitVec 32)} {p n : Nat} {w0 : BitVec 32}
    (hw0 : wstk[p]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) :
    arenaWatchLargePairs wstk p (n + 1) = arenaWatchLargePairs wstk (p + 1) n := by
  cases n <;> simp [arenaWatchLargePairs, hw0, hbin]

private theorem arenaWatchLargePairs_step_large {wstk : List (BitVec 32)} {p n : Nat}
    {w0 cr : BitVec 32} (hw0 : wstk[p]? = some w0) (hcr : wstk[p + 1]? = some cr)
    (hfl : (w0 &&& 0x80000000#32) = 0#32) :
    arenaWatchLargePairs wstk p (n + 2) = (w0, cr) :: arenaWatchLargePairs wstk (p + 2) n := by
  simp [arenaWatchLargePairs, hw0, hcr, hfl]

private theorem arenaWatchLargePairs_concat {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n m : Nat}
    (h1 : WatchSliceOk F_cur cv al ar wstk lit p n) :
    arenaWatchLargePairs wstk p (n + m) =
      arenaWatchLargePairs wstk p n ++ arenaWatchLargePairs wstk (p + n) m := by
  induction h1 with
  | empty => simp [arenaWatchLargePairs]
  | @bin p' rem' w0 hw0 hbin _ _ _ _ ih =>
      rw [show rem' + 1 + m = (rem' + m) + 1 by omega,
        arenaWatchLargePairs_step_bin hw0 hbin, arenaWatchLargePairs_step_bin hw0 hbin,
        show p' + (rem' + 1) = (p' + 1) + rem' by omega]
      exact ih
  | @large p' rem' w0 cref hw0 hcr hfl _ _ _ ih =>
      have hfl0 : (w0 &&& 0x80000000#32) = 0#32 := by simpa [pwBinFlag] using hfl
      rw [show rem' + 2 + m = (rem' + m) + 2 by omega,
        arenaWatchLargePairs_step_large hw0 hcr hfl0,
        arenaWatchLargePairs_step_large hw0 hcr hfl0, List.cons_append,
        show p' + (rem' + 2) = (p' + 2) + rem' by omega]
      exact congrArg ((w0, cref) :: ·) ih

/-- Post-compaction preservation of `WatchStackLayout`, `WatchesInv`, `arenaWatchLargePairsOk`,
and `DelayedWatchesPairsOk` after closing the `[p0, ed)` gap into `[q0, q0 + (ed - p0))`. -/
public theorem compactSlice_post_invs {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk wstk' : List (BitVec 32)} {del : List (BitVec 32)} {oom : BitVec 64}
    {not_lit off q0 p0 ed dlen : Nat}
    (hsw : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q0 p0 ed)
    (hsp : SplitLargePairsOk cv al oom ar wstk not_lit off q0 p0 ed)
    (hdok : DelayedWatchesOk cv al ar del dlen not_lit)
    (hdp : DelayedWatchesPairsOk cv al ar wvec wstk del 0 dlen not_lit)
    (hnot : not_lit < 2 * cv) (h2n1 : 2 * not_lit + 1 < wvec.length)
    (hsz32 : q0 + (ed - p0) - off < 2 ^ 32)
    (_hlen' : wstk'.length = wstk.length)
    (hpre : ∀ idx < q0, wstk'[idx]? = wstk[idx]?)
    (hmid : ∀ j < ed - p0, wstk'[q0 + j]? = wstk[p0 + j]?)
    (_hdead : ∀ idx, q0 + (ed - p0) ≤ idx → idx < ed → wstk'[idx]? = some 0xFFFFFFFF#32)
    (hout : ∀ idx, ed ≤ idx → wstk'[idx]? = wstk[idx]?) :
    let q1 := q0 + (ed - p0)
    let wvec' := wvec.set (2 * not_lit + 1) (BitVec.ofNat 32 (q1 - off))
    WatchStackLayout cv wl wvec' wstk' ∧
    WatchesInv F_cur cv al wl ar wvec' wstk' ∧
    arenaWatchLargePairsOk (arenaClauseRefs ar al) ar oom cv not_lit
      (arenaWatchLargePairs wstk' (watchOff wvec' not_lit) (watchSize wvec' not_lit)) ∧
    (∀ l < 2 * cv, l ≠ not_lit →
      arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
        arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) ∧
    DelayedWatchesPairsOk cv al ar wvec' wstk' del 0 dlen not_lit := by
  intro q1 wvec'
  have hq_ge := hsw.q_ge
  have hq_le := hsw.q_le_p
  have hp_le := hsw.p_le_end
  have hend_wl : ed ≤ wl := by
    have := hsw.layout.bounds not_lit hnot; rw [hsw.off_eq, hsw.sz_eq] at this; omega
  have hns_kept : ∀ idx < q0 - off,
      wstk'[off + idx]? ≠ some 0xFFFFFFFF#32 := fun idx hidx => by
    rw [hpre (off + idx) (by omega)]
    have hlt := hsw.layout.no_sentinel not_lit hnot idx (by rw [hsw.sz_eq]; omega)
    simpa [hsw.off_eq] using hlt
  have hns_rem : ∀ idx < ed - p0,
      wstk'[q0 + idx]? ≠ some 0xFFFFFFFF#32 := fun idx hidx => by
    rw [hmid idx hidx]
    have h1 := hsw.layout.no_sentinel not_lit hnot ((p0 - off) + idx) (by rw [hsw.sz_eq]; omega)
    rw [hsw.off_eq, show off + ((p0 - off) + idx) = p0 + idx by omega] at h1
    exact h1
  have hns_q1 : ∀ idx < q1 - off,
      wstk'[watchOff wvec not_lit + idx]? ≠ some 0xFFFFFFFF#32 := fun idx hidx => by
    rw [hsw.off_eq]
    by_cases hlt : idx < q0 - off
    · exact hns_kept idx hlt
    · rw [show off + idx = q0 + (idx - (q0 - off)) by omega]
      exact hns_rem (idx - (q0 - off)) (by omega)
  have hout_slice : ∀ idx, idx < watchOff wvec not_lit ∨
      watchOff wvec not_lit + watchSize wvec not_lit ≤ idx → wstk'[idx]? = wstk[idx]? := by
    intro idx hbd
    rw [hsw.off_eq, hsw.sz_eq] at hbd
    rcases hbd with h1 | h2
    · exact hpre idx (by omega)
    · exact hout idx (by omega)
  have hlay' : WatchStackLayout cv wl wvec' wstk' :=
    watchStackLayout_shrink_slice hsw.layout hnot h2n1 (by rw [hsw.sz_eq]; omega)
      hsz32 hout_slice hns_q1
  have hkept' : WatchSliceOk F_cur cv al ar wstk' not_lit off (q0 - off) :=
    Dense.watchSliceOk_relocate (fun j hj => hpre (off + j) (by omega)) hsw.kept_slice
  have hrem' : WatchSliceOk F_cur cv al ar wstk' not_lit q0 (ed - p0) :=
    Dense.watchSliceOk_relocate (fun j hj => hmid j hj) hsw.rem_slice
  have hslice_n' : WatchSliceOk F_cur cv al ar wstk' not_lit off (q1 - off) := by
    rw [show q1 - off = (q0 - off) + (ed - p0) by omega]
    exact watchSliceOk_concat hkept' (by simpa [show off + (q0 - off) = q0 by omega] using hrem')
  have hother_eq : ∀ l < 2 * cv, l ≠ not_lit →
      ∀ j < watchSize wvec l, wstk'[watchOff wvec' l + j]? = wstk[watchOff wvec l + j]? := by
    intro l hl hne j hj
    dsimp only [wvec']
    rw [watchOff_set_size_other hne]
    have hdisj : watchOff wvec l + j < off ∨ ed ≤ watchOff wvec l + j := by
      rcases hsw.layout.disjoint l not_lit hl hnot hne (by omega)
          (by rw [hsw.sz_eq]; exact hsw.sz_pos) with h1 | h2
      · left; rw [hsw.off_eq] at h1; omega
      · right; rw [hsw.off_eq, hsw.sz_eq] at h2; omega
    rcases hdisj with h1 | h2
    · exact hpre _ (by omega)
    · exact hout _ h2
  have hw' : WatchesInv F_cur cv al wl ar wvec' wstk' := by
    refine ⟨hlay', fun l hl => ?_⟩
    by_cases hln : l = not_lit
    · subst l
      rw [watchOff_set_size_self, watchSize_set_size_self h2n1, bv32_ofNat_toNat hsz32, hsw.off_eq]
      exact hslice_n'
    · rw [watchOff_set_size_other hln, watchSize_set_size_other hln]
      refine Dense.watchSliceOk_relocate (fun j hj => ?_) (hsw.other_slices l hl hln)
      have h := hother_eq l hl hln j hj
      rwa [watchOff_set_size_other hln] at h
  have hlp' : arenaWatchLargePairsOk (arenaClauseRefs ar al) ar oom cv not_lit
      (arenaWatchLargePairs wstk' (watchOff wvec' not_lit) (watchSize wvec' not_lit)) := by
    rw [watchOff_set_size_self, watchSize_set_size_self h2n1, bv32_ofNat_toNat hsz32, hsw.off_eq,
      show q1 - off = (q0 - off) + (ed - p0) by omega,
      arenaWatchLargePairs_concat hkept',
      show off + (q0 - off) = q0 by omega,
      Dense.arenaWatchLargePairs_congr_slice (w1 := wstk') (w2 := wstk)
        (fun j hj => hpre (off + j) (by omega)),
      Dense.arenaWatchLargePairs_congr_slice (w1 := wstk') (w2 := wstk)
        (fun j hj => hmid j hj)]
    exact hsp
  have hother_pairs : ∀ l < 2 * cv, l ≠ not_lit →
      arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
        arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) := by
    intro l hl hne
    dsimp only [wvec']
    rw [watchSize_set_size_other hne]
    exact Dense.arenaWatchLargePairs_congr_slice fun j hj => hother_eq l hl hne j hj
  have hdp' : DelayedWatchesPairsOk cv al ar wvec' wstk' del 0 dlen not_lit := by
    refine ⟨hdp.1, fun j hj0 hj => ?_⟩
    have ⟨hw, hne, hnotin, hgarb⟩ := hdp.2 j hj0 hj
    have hrpl_lt := (hdok j hj).1
    refine ⟨hw, hne, ?_, hgarb⟩
    rw [hother_pairs _ hrpl_lt hne]
    exact hnotin
  exact ⟨hlay', hw', hlp', hother_pairs, hdp'⟩

/-- Compaction preserves large watch pairs on `not_lit`'s slice as the concatenation of the
kept prefix `[off, q0)` and the unvisited suffix `[p0, ed)`. -/
public theorem compactSlice_self_large_pairs {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk wstk' : List (BitVec 32)} {not_lit off q0 p0 ed : Nat}
    (hsw : SplitWatchesInv F_cur cv al wl ar wvec wstk not_lit off q0 p0 ed)
    (_hnot : not_lit < 2 * cv) (h2n1 : 2 * not_lit + 1 < wvec.length)
    (hsz32 : q0 + (ed - p0) - off < 2 ^ 32)
    (hpre : ∀ idx < q0, wstk'[idx]? = wstk[idx]?)
    (hmid : ∀ j < ed - p0, wstk'[q0 + j]? = wstk[p0 + j]?) :
    let q1 := q0 + (ed - p0)
    let wvec' := wvec.set (2 * not_lit + 1) (BitVec.ofNat 32 (q1 - off))
    arenaWatchLargePairs wstk' (watchOff wvec' not_lit) (watchSize wvec' not_lit) =
      arenaWatchLargePairs wstk off (q0 - off) ++
        arenaWatchLargePairs wstk p0 (ed - p0) := by
  intro q1 wvec'
  have hq_ge := hsw.q_ge
  have hq_le := hsw.q_le_p
  have hp_le := hsw.p_le_end
  have hkept' : WatchSliceOk F_cur cv al ar wstk' not_lit off (q0 - off) :=
    Dense.watchSliceOk_relocate (fun j hj => hpre (off + j) (by omega)) hsw.kept_slice
  rw [watchOff_set_size_self, watchSize_set_size_self h2n1, bv32_ofNat_toNat hsz32, hsw.off_eq,
    show q1 - off = (q0 - off) + (ed - p0) by omega,
    arenaWatchLargePairs_concat hkept',
    show off + (q0 - off) = q0 by omega,
    Dense.arenaWatchLargePairs_congr_slice (w1 := wstk') (w2 := wstk)
      (fun j hj => hpre (off + j) (by omega)),
    Dense.arenaWatchLargePairs_congr_slice (w1 := wstk') (w2 := wstk)
      (fun j hj => hmid j hj)]

/-- Weakening `arenaWatchLargePairsOk` under non-zero `oom2`. -/
public theorem arenaWatchLargePairsOk_weaken_oom {refs : List Nat} {ar : List (BitVec 32)}
    {oom1 oom2 : BitVec 64} {cv lit : Nat} {ps : List (BitVec 32 × BitVec 32)}
    (hoom : oom2 ≠ 0#64) (hok : arenaWatchLargePairsOk refs ar oom1 cv lit ps) :
    arenaWatchLargePairsOk refs ar oom2 cv lit ps :=
  ⟨hok.1, fun pr hpr =>
    let ⟨h1, h2, _⟩ := hok.2 pr hpr
    ⟨h1, h2, fun hz => absurd hz hoom⟩⟩

/-! ## 3. Separation Helpers -/

private theorem carve_wstk {hMem h : FullHdr} {vs : ArrVals} {wstkPtr ctx_hp : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hwstk : wstkPtr = h.watch_stk)
    (hm : (Eq (hMem.At ctx_hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) :
    (Eq (hMem.At ctx_hp) ⋆
      (array (t := i32) wstkPtr vs.watch_stk ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk])) vs) ⋆ R) m := by
  rw [ArrSet.carve [.watch_stk] (by decide) propSearchArrs_nodup (by decide),
    ArrSet.cons, ArrSet.nil, sep_emp] at hm
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get] at hm
  rwa [← hwstk] at hm

private theorem pack_wstk {hMem h : FullHdr} {vs : ArrVals} {wstkPtr ctx_hp : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {ws' : List (BitVec 32)}
    (hwstk : wstkPtr = h.watch_stk)
    (hm : (Eq (hMem.At ctx_hp) ⋆
      (array (t := i32) wstkPtr ws' ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk])) vs) ⋆ R) m) :
    (Eq (hMem.At ctx_hp) ⋆ ArrSet h propSearchArrs (vs.set .watch_stk ws') ⋆ R) m := by
  rw [ArrSet.carve [.watch_stk] (by decide) propSearchArrs_nodup (by decide)]
  have hrem := ArrSet.congr_vals (h := h) (as := propSearchArrs.filter (· ∉ [.watch_stk]))
    fun a ha => by
      have hne : a ≠ .watch_stk := fun heq => by
        have hm_f := of_decide_eq_true (List.mem_filter.mp ha).2
        subst heq; exact hm_f (by simp)
      exact ArrVals.get_set_ne vs hne ws'
  rw [hrem, ArrSet.cons, ArrSet.nil, sep_emp]
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
  have hset : (vs.set .watch_stk ws').watch_stk = ws' := ArrVals.get_set_self vs .watch_stk ws'
  rw [← hwstk, hset]
  exact hm

private theorem carve_wvec {hMem h : FullHdr} {vs : ArrVals} {wvecPtr ctx_hp : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hwvec : wvecPtr = h.watch_vec)
    (hm : (Eq (hMem.At ctx_hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) :
    (Eq (hMem.At ctx_hp) ⋆
      (array (t := i32) wvecPtr vs.watch_vec ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.watch_vec])) vs) ⋆ R) m := by
  rw [ArrSet.carve [.watch_vec] (by decide) propSearchArrs_nodup (by decide),
    ArrSet.cons, ArrSet.nil, sep_emp] at hm
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get] at hm
  rwa [← hwvec] at hm

private theorem pack_wvec {hMem h : FullHdr} {vs : ArrVals} {wvecPtr ctx_hp : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {wv' : List (BitVec 32)}
    (hwvec : wvecPtr = h.watch_vec)
    (hm : (Eq (hMem.At ctx_hp) ⋆
      (array (t := i32) wvecPtr wv' ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.watch_vec])) vs) ⋆ R) m) :
    (Eq (hMem.At ctx_hp) ⋆ ArrSet h propSearchArrs (vs.set .watch_vec wv') ⋆ R) m := by
  rw [ArrSet.carve [.watch_vec] (by decide) propSearchArrs_nodup (by decide)]
  have hrem := ArrSet.congr_vals (h := h) (as := propSearchArrs.filter (· ∉ [.watch_vec]))
    fun a ha => by
      have hne : a ≠ .watch_vec := fun heq => by
        have hm_f := of_decide_eq_true (List.mem_filter.mp ha).2
        subst heq; exact hm_f (by simp)
      exact ArrVals.get_set_ne vs hne wv'
  rw [hrem, ArrSet.cons, ArrSet.nil, sep_emp]
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
  have hset : (vs.set .watch_vec wv').watch_vec = wv' := ArrVals.get_set_self vs .watch_vec wv'
  rw [← hwvec, hset]
  exact hm

/-! ## 4. Compaction & Sentinel-Fill WP Proofs (`fillSentinelExpr_wp`, `compactSliceExpr_wp`) -/

private theorem fillSentinelExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hMem h : FullHdr} {vs : ArrVals} {wstkPtr ctx_hp q1 ed : BitVec 64}
    {R : Mem 64 → Prop} {j3 : Cont []}
    (hwstk : wstkPtr = h.watch_stk) (hwlen : vs.watch_stk.length = h.wcap.toNat)
    (hcap_lt : h.wcap.toNat < 2 * dimacsBound) (hend_le : ed.toNat ≤ vs.watch_stk.length)
    (hq1_le : q1.toNat ≤ ed.toNat)
    (hm : (Eq (hMem.At ctx_hp) ⋆
      (array (t := i32) wstkPtr vs.watch_stk ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk])) vs) ⋆ R) m)
    (hk : ∀ (ws' : List (BitVec 32)) (m' : Mem 64),
      ws'.length = vs.watch_stk.length →
      (∀ idx < q1.toNat, ws'[idx]? = vs.watch_stk[idx]?) →
      (∀ idx, q1.toNat ≤ idx → idx < ed.toNat → ws'[idx]? = some 0xFFFFFFFF#32) →
      (∀ idx, ed.toNat ≤ idx → ws'[idx]? = vs.watch_stk[idx]?) →
      (Eq (hMem.At ctx_hp) ⋆ ArrSet h propSearchArrs (vs.set .watch_stk ws') ⋆ R) m' →
      j3 () m') :
    wp Γ Q X (fillSentinelExpr wstkPtr q1 ed j3) m := by
  unfold fillSentinelExpr
  unfold dimacsBound at hcap_lt
  refine wp_while_state1 (t := i64)
    (fun st : BitVec 64 × List (BitVec 32) => st.1)
    (fun st => ed.toNat - st.1.toNat)
    (fun (k, ws) m' => q1.toNat ≤ k.toNat ∧ k.toNat ≤ ed.toNat ∧
      ws.length = vs.watch_stk.length ∧
      (∀ idx < q1.toNat, ws[idx]? = vs.watch_stk[idx]?) ∧
      (∀ idx, q1.toNat ≤ idx → idx < k.toNat → ws[idx]? = some 0xFFFFFFFF#32) ∧
      (∀ idx, ed.toNat ≤ idx → ws[idx]? = vs.watch_stk[idx]?) ∧
      (Eq (hMem.At ctx_hp) ⋆
        (array (t := i32) wstkPtr ws ⋆
          ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk])) vs) ⋆ R) m')
    (fun j4 hj4 => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hj4 (q1, vs.watch_stk) m
              ⟨Nat.le_refl _, hq1_le, rfl, fun _ _ => rfl, fun _ h1 h2 => absurd h2 (by omega),
                fun _ _ => rfl, hm⟩)
    (fun j4 (k, ws) m' ⟨hk_ge, hk_le, hlen_ws, hpre, hfill, hout, hm'⟩ hj4 => by
      rw [Blocks.get_here]; dsimp only [cLet, cSt]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hk_lt : k.toNat < ed.toNat := by assumption
            have hk_bd : k.toNat < ws.length := by omega
            have hws_lt61 : ws.length < 2 ^ 61 := by omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i m_next pk hpk _ hm_next
                  have hk1_to : (k + 1#64).toNat = k.toNat + 1 :=
                    bv64_add1_toNat (a := k) (by omega)
                  have hm_ws : (Eq (hMem.At ctx_hp) ⋆
                      (array (t := i32) wstkPtr (ws.set k.toNat 0xFFFFFFFF#32) ⋆
                        ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk])) vs) ⋆ R)
                      m_next := by
                    rw [hpk] at hm_next
                    framecalc
                  refine hj4 (k + 1#64, ws.set k.toNat 0xFFFFFFFF#32) m_next
                    (by dsimp only; rw [hk1_to]; omega)
                    ⟨by rw [hk1_to]; omega, by rw [hk1_to]; omega, by simp [hlen_ws],
                      fun idx hi => ?_, fun idx hi1 hi2 => ?_, fun idx hi => ?_, hm_ws⟩
                  · rw [List.getElem?_set_ne (by omega)]; exact hpre idx hi
                  · rw [hk1_to] at hi2
                    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi2) with hlt | rfl
                    · rw [List.getElem?_set_ne (by omega)]; exact hfill idx hi1 hlt
                    · rw [List.getElem?_set_self (by omega)]
                  · rw [List.getElem?_set_ne (by omega)]; exact hout idx hi
        · ftactic =>
            have hnk : ¬ k.toNat < ed.toNat := by assumption
            exact hk ws m' hlen_ws hpre (fun idx hi1 hi2 => hfill idx hi1 (by omega))
              hout (pack_wstk hwstk hm'))

/-- FrameCalc WP proof for `compactSliceExpr`: compacts `[p, ed)` into `[q, q + (ed - p))`,
updates `watch_vec[2 * not_lit + 1]`, updates `wusable`, and fills freed slots with `0xFFFFFFFF`. -/
public theorem compactSliceExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {F_cur : List (List Nat)}
    {ctx : PropStaticCtx} {hMem h : FullHdr} {vs : ArrVals}
    {wstkPtr nl64 off p q ed : BitVec 64} {notLit32 : BitVec 32} {R : Mem 64 → Prop}
    {kAfter : Expr Val Cont [i64]}
    (hm_ctx : ctx.wvecPtr = h.watch_vec) (hnl64 : nl64.toNat = 2 * notLit32.toNat)
    (hwstk : wstkPtr = h.watch_stk) (hmem_wu : hMem.wusable = h.wusable)
    (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hwvec_bd : 2 * notLit32.toNat + 1 < vs.watch_vec.length)
    (hnot : notLit32.toNat < 2 * h.cur_vars.toNat)
    (hsw : SplitWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk notLit32.toNat off.toNat q.toNat p.toNat ed.toNat)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m)
    (hk : ∀ (wu' : BitVec 64) (ws' : List (BitVec 32)) (m' : Mem 64),
      ws'.length = vs.watch_stk.length →
      (∀ idx < q.toNat, ws'[idx]? = vs.watch_stk[idx]?) →
      (∀ j < ed.toNat - p.toNat, ws'[q.toNat + j]? = vs.watch_stk[p.toNat + j]?) →
      (∀ idx, q.toNat + (ed.toNat - p.toNat) ≤ idx → idx < ed.toNat →
        ws'[idx]? = some 0xFFFFFFFF#32) →
      (∀ idx, ed.toNat ≤ idx → ws'[idx]? = vs.watch_stk[idx]?) →
      (Eq ((hMem.set_wusable wu').At ctx.hp) ⋆ ArrSet (h.set_wusable wu') propSearchArrs
        ((vs.set .watch_stk ws').set .watch_vec
          (vs.watch_vec.set (2 * notLit32.toNat + 1)
            (BitVec.ofNat 32 (q.toNat + (ed.toNat - p.toNat) - off.toNat)))) ⋆ R) m' →
      wp Γ Q X kAfter m') :
    wp Γ Q X (compactSliceExpr ctx wstkPtr nl64 off p q ed kAfter) m := by
  unfold compactSliceExpr
  have hwlen : vs.watch_stk.length = h.wcap.toNat := hl .watch_stk (by decide)
  have hwvlen : vs.watch_vec.length = 4 * h.max_vars.toNat := hl .watch_vec (by decide)
  have hend_le := SplitWatchesInv.end_le_wlen hsw hnot
  have hwlen_le := hb.dense.wlen_le
  have hwcap_lt := hb.dense.wcap_lt
  have hmv_lt := hb.dense.max_vars_lt
  unfold dimacsBound at hwcap_lt hmv_lt
  have hq_ge := hsw.q_ge
  have hq_le := hsw.q_le_p
  have hp_le := hsw.p_le_end
  have hm_carve := carve_wstk hwstk hm
  refine wp_while_state (ts := [i64, i64])
    (fun st : BitVec 64 × BitVec 64 × List (BitVec 32) => (st.1, st.2.1, ()))
    (fun st => ed.toNat - st.1.toNat)
    (fun (p', q', ws) m' =>
      p.toNat ≤ p'.toNat ∧ p'.toNat ≤ ed.toNat ∧
      q'.toNat - q.toNat = p'.toNat - p.toNat ∧ q.toNat ≤ q'.toNat ∧
      ws.length = vs.watch_stk.length ∧
      (∀ idx < q.toNat, ws[idx]? = vs.watch_stk[idx]?) ∧
      (∀ j < p'.toNat - p.toNat, ws[q.toNat + j]? = vs.watch_stk[p.toNat + j]?) ∧
      (∀ idx, p'.toNat ≤ idx → idx < ed.toNat → ws[idx]? = vs.watch_stk[idx]?) ∧
      (∀ idx, ed.toNat ≤ idx → ws[idx]? = vs.watch_stk[idx]?) ∧
      (Eq (hMem.At ctx.hp) ⋆
        (array (t := i32) wstkPtr ws ⋆
          ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk])) vs) ⋆ R) m')
    (fun j2 hj2 => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hj2 (p, q, vs.watch_stk) m
              ⟨Nat.le_refl _, hp_le, by simp, Nat.le_refl _, rfl, fun _ _ => rfl,
                fun _ hj => absurd hj (by omega), fun _ _ _ => rfl, fun _ _ => rfl, hm_carve⟩)
    (fun j2 (p', q', ws) m' ⟨hp_ge', hp_le', hdiff, hq_ge', hlen_ws, hpre, hmid, hrem, hout, hm'⟩
        hj2 => by
      rw [Blocks.get_here]; dsimp only [cLet, cLd, cSt]
      have hq_le_p' : q'.toNat ≤ p'.toNat := by omega
      have hws_lt61 : ws.length < 2 ^ 61 := by omega
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hp_lt' : p'.toNat < ed.toNat := by assumption
            have hp_bd' : p'.toNat < ws.length := by omega
            have hq_bd' : q'.toNat < ws.length := by omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i m_next pk hpk _ hm_next
                  have hp1_to : (p' + 1#64).toNat = p'.toNat + 1 :=
                    bv64_add1_toNat (a := p') (by omega)
                  have hq1_to : (q' + 1#64).toNat = q'.toNat + 1 :=
                    bv64_add1_toNat (a := q') (by omega)
                  have hm_ws : (Eq (hMem.At ctx.hp) ⋆
                      (array (t := i32) wstkPtr (ws.set q'.toNat (ws[p'.toNat]'hp_bd')) ⋆
                        ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk])) vs) ⋆ R)
                      m_next := by
                    rw [hpk] at hm_next
                    framecalc
                  refine hj2 (p' + 1#64, q' + 1#64, ws.set q'.toNat (ws[p'.toNat]'hp_bd'))
                    m_next (by dsimp only; rw [hp1_to]; omega) ?_
                  dsimp only
                  rw [hp1_to, hq1_to]
                  refine ⟨by omega, by omega, by omega, by omega, by simp [hlen_ws],
                    fun idx hi => ?_, fun j hj => ?_, fun idx hi1 hi2 => ?_,
                    fun idx hi => ?_, hm_ws⟩
                  · rw [List.getElem?_set_ne (by omega)]; exact hpre idx hi
                  · rw [show p'.toNat + 1 - p.toNat = (p'.toNat - p.toNat) + 1 by omega] at hj
                    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
                    · rw [List.getElem?_set_ne (by omega)]; exact hmid j hlt
                    · rw [show q.toNat + (p'.toNat - p.toNat) = q'.toNat by omega,
                        show p.toNat + (p'.toNat - p.toNat) = p'.toNat by omega,
                        List.getElem?_set_self (by omega), ← List.getElem?_eq_getElem hp_bd']
                      exact hrem p'.toNat (Nat.le_refl _) hp_lt'
                  · rw [List.getElem?_set_ne (by omega)]; exact hrem idx (by omega) hi2
                  · rw [List.getElem?_set_ne (by omega)]; exact hout idx hi
        · ftactic =>
            have hnp' : ¬ p'.toNat < ed.toNat := by assumption
            have hp_eq : p'.toNat = ed.toNat := by omega
            have hq_eq : q'.toNat = q.toNat + (ed.toNat - p.toNat) := by omega
            have hm_pack := pack_wstk hwstk hm'
            have hm_wv := carve_wvec hm_ctx hm_pack
            have hwv_mid : (vs.set .watch_stk ws).watch_vec = vs.watch_vec := rfl
            rw [hwv_mid] at hm_wv
            have hnl_bd : nl64.toNat + 1 < 2 ^ 64 := by omega
            have hnl1 : (nl64 + 1#64).toNat = 2 * notLit32.toNat + 1 :=
              by simpa [hnl64] using bv64_add1_toNat (a := nl64) hnl_bd
            have hnl1_bd : (nl64 + 1#64).toNat < vs.watch_vec.length := by rw [hnl1]; omega
            have hwv_lt61 : vs.watch_vec.length < 2 ^ 61 := by omega
            have hnsz : BitVec.setWidth 32 (q' - off) =
                BitVec.ofNat 32 (q.toNat + (ed.toNat - p.toNat) - off.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
              have hq_sub_bd : q.toNat + (ed.toNat - p.toNat) - off.toNat < 2 ^ 32 := by omega
              rw [Nat.mod_eq_of_lt hq_sub_bd]
              omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i m_mid pk_wv hpk_wv _ hm_step
                  let wv' := vs.watch_vec.set (2 * notLit32.toNat + 1)
                    (BitVec.ofNat 32 (q.toNat + (ed.toNat - p.toNat) - off.toNat))
                  let vs_mid := (vs.set .watch_stk ws).set .watch_vec wv'
                  have hm_mid :
                      (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs_mid ⋆ R) m_mid := by
                    have hpre_wv : (Eq (hMem.At ctx.hp) ⋆
                        (array (t := i32) ctx.wvecPtr wv' ⋆
                          ArrSet h (propSearchArrs.filter (· ∉ [.watch_vec]))
                            (vs.set .watch_stk ws)) ⋆ R) m_mid := by
                      have hnl_plus : nl64.toNat + 1 = 2 * notLit32.toNat + 1 := by omega
                      rw [hpk_wv, hnl_plus, hnsz] at hm_step
                      framecalc
                    exact pack_wvec hm_ctx hpre_wv
                  clear hm_step hm_wv hm_pack hm'
                  let J3Inv : Mem 64 → Prop := fun m'' =>
                    ∃ (wu' : BitVec 64) (ws' : List (BitVec 32)),
                      ws'.length = vs.watch_stk.length ∧
                      (∀ idx < q.toNat, ws'[idx]? = vs.watch_stk[idx]?) ∧
                      (∀ j < ed.toNat - p.toNat, ws'[q.toNat + j]? = vs.watch_stk[p.toNat + j]?) ∧
                      (∀ idx, q.toNat + (ed.toNat - p.toNat) ≤ idx → idx < ed.toNat →
                        ws'[idx]? = some 0xFFFFFFFF#32) ∧
                      (∀ idx, ed.toNat ≤ idx → ws'[idx]? = vs.watch_stk[idx]?) ∧
                      (Eq ((hMem.set_wusable wu').At ctx.hp) ⋆
                        ArrSet (h.set_wusable wu') propSearchArrs
                          ((vs.set .watch_stk ws').set .watch_vec wv') ⋆ R) m''
                  refine wp_join0 J3Inv ?_ ?_
                  · intro j3 m'' ⟨wu', ws', hlen', hpre', hmid', hdead', hout', hm''⟩
                    rw [Blocks.get_here]
                    exact hk wu' ws' m'' hlen' hpre' hmid' hdead' hout' hm''
                  · intro j3 hj3
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m_wu hm_wu
                          have hq_lt_ed : q'.toNat < ed.toNat := by assumption
                          let wu1 := hMem.wusable + (ed - q')
                          let hMem1 := hMem.set_wusable wu1
                          let h1 := h.set_wusable wu1
                          have hcfg_1 : h.CfgEq h1 := rfl
                          have hm1 : (Eq (hMem1.At ctx.hp) ⋆
                              (array (t := i32) wstkPtr vs_mid.watch_stk ⋆
                                ArrSet h1 (propSearchArrs.filter (· ∉ [.watch_stk])) vs_mid) ⋆
                              R) m_wu := by
                            have h0 : (Eq (hMem1.At ctx.hp) ⋆
                                ArrSet h1 propSearchArrs vs_mid ⋆ R) m_wu := by
                              rw [ArrSet.congr_hdr hcfg_1.symm]
                              framecalc
                            exact carve_wstk hwstk h0
                          have hws_mid : vs_mid.watch_stk = ws := rfl
                          refine fillSentinelExpr_wp (h := h1) hwstk
                            (by rw [hws_mid, hlen_ws, hwlen]; rfl) hwcap_lt
                            (by rw [hws_mid]; omega) (by omega) hm1 ?_
                          intro ws' m'' hlen' hpre' hfill' hout' hm''
                          have hvs_fin : vs_mid.set .watch_stk ws' =
                              (vs.set .watch_stk ws').set .watch_vec wv' := rfl
                          rw [hws_mid] at hlen'
                          rw [hvs_fin] at hm''
                          refine hj3 m'' ⟨wu1, ws', hlen'.trans hlen_ws,
                            fun idx hi => ?_, fun j hj => ?_, fun idx hi1 hi2 => ?_,
                            fun idx hi => ?_, hm''⟩
                          · rw [hpre' idx (by omega)]; exact hpre idx hi
                          · rw [hpre' (q.toNat + j) (by omega)]
                            exact hmid j (by omega)
                          · exact hfill' idx (by omega) hi2
                          · rw [hout' idx hi]; exact hout idx hi
                      · ftactic =>
                          have hnq : ¬ q'.toNat < ed.toNat := by assumption
                          have hq_eq_ed : q.toNat + (ed.toNat - p.toNat) = ed.toNat := by omega
                          have hmem_self : hMem.set_wusable hMem.wusable = hMem := by
                            cases hMem; rfl
                          have hh_self : h.set_wusable hMem.wusable = h := by
                            rw [hmem_wu]; cases h; rfl
                          refine ⟨hMem.wusable, ws, hlen_ws, hpre,
                            by simpa [hp_eq] using hmid,
                            fun idx hi1 hi2 => absurd hi2 (by omega), hout, ?_⟩
                          rw [hmem_self, hh_self]
                          exact hm_mid)

/-! ## 4. Header & Delayed-Flush Tail Composition Helpers -/

public theorem flushTail_compose_post {F_cur : List (List Nat)} {h0 hL h' : FullHdr}
    {vs0 vs' : ArrVals} {wvec wstk : List (BitVec 32)} {idx dlen skip_lit : Nat}
    (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hp1 : FlushWatchesPost F_cur hL h' (flushVals vs0 wvec wstk vs0.wsort) vs' idx dlen skip_lit) :
    FlushWatchesPost F_cur h0 h' vs0 vs' 0 dlen skip_lit where
  bounds := hp1.bounds
  lens := hp1.lens
  layout := hp1.layout
  watches_pres := fun hw => hp1.watches_pres (hfl.watches_pres hw)
  split_pres := fun hsk off q p end_v hsw0 => by
    dsimp only
    have hcv : hL.cur_vars = h0.cur_vars := by rw [heqL]; rfl
    have hsw1 := hfl.split_pres hsk off q p end_v hsw0
    have hsw2 := hp1.split_pres (by rwa [hcv]) _ _ _ _ hsw1
    simp only [Nat.add_sub_cancel_left] at hsw2
    exact hsw2
  pairs_pres := fun hdp0 hsl0 hwlp0 =>
    have ⟨hdp1, hwlp1⟩ := hfl.pairs_pres hdp0 hsl0 hwlp0
    hp1.pairs_pres hdp1 (hfl.other_slices_pres hsl0) hwlp1
  skip_pres := fun hsk =>
    have hcv : hL.cur_vars = h0.cur_vars := by rw [heqL]; rfl
    have ⟨hs1, hk1⟩ := hfl.skip_pres hsk
    have ⟨hs2, hk2⟩ := hp1.skip_pres (by rwa [hcv])
    ⟨hs2.trans hs1, fun k hk => (hk2 k (by rwa [hs1])).trans (hk1 k hk)⟩

public theorem flushWatchesPost_congr_hdr {F_cur : List (List Nat)}
    {hM0 hM1 h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {idx dlen skip_lit : Nat}
    (hcv0 : hM0.cur_vars = h0.cur_vars) (hal0 : hM0.arena_len = h0.arena_len)
    (hwl0 : hM0.wlen = h0.wlen)
    (hcv1 : hM1.cur_vars = h1.cur_vars) (hal1 : hM1.arena_len = h1.arena_len)
    (hwl1 : hM1.wlen = h1.wlen)
    (hb1 : PropSearchHdrBounds h1) (hl1 : ArrLensOk h1 delayedFlushArrs vs1)
    (hp : FlushWatchesPost F_cur hM0 hM1 vs0 vs1 idx dlen skip_lit) :
    FlushWatchesPost F_cur h0 h1 vs0 vs1 idx dlen skip_lit where
  bounds := hb1
  lens := hl1
  layout := by rw [← hcv1, ← hwl1]; exact hp.layout
  watches_pres := fun hw => by
    rw [← hcv1, ← hal1, ← hwl1]
    exact hp.watches_pres (by rwa [hcv0, hal0, hwl0])
  split_pres := fun hsk off q p end_v hsw => by
    dsimp only
    rw [← hcv1, ← hal1, ← hwl1]
    exact hp.split_pres (by rwa [hcv0]) off q p end_v (by rwa [hcv0, hal0, hwl0])
  pairs_pres := fun hdp hsl hwlp l hl hne => by
    have hres := hp.pairs_pres (by rwa [hcv0, hal0])
      (fun l' hl' hne' => by rw [hcv0, hal0]; exact hsl l' (hcv0 ▸ hl') hne')
      (fun l' hl' hne' => by rw [hcv0, hal0]; exact hwlp l' (hcv0 ▸ hl') hne')
      l (hcv1 ▸ hl) hne
    rwa [hcv1, hal1] at hres
  skip_pres := fun hsk => hp.skip_pres (by rwa [hcv0])

public theorem flushTail_arrLens {h0 h' : FullHdr} {vs0 vs' : ArrVals}
    (hh' : h' = flushHdr h0 h'.wlen h'.wusable)
    (hl0 : ArrLensOk h0 propSearchArrs vs0)
    (hdel : ArrLensOk h' delayedFlushArrs vs')
    (hother : ∀ a, a ∉ delayedFlushArrs → vs'.get a = vs0.get a) :
    ArrLensOk h' propSearchArrs vs' := fun a ha => by
  by_cases hd : a ∈ delayedFlushArrs
  · exact hdel a hd
  · rw [hother a hd]
    have h0a := hl0 a ha
    rw [hh']
    cases a <;> exact h0a

public theorem arrLensOk_congr_all {h0 h1 : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hc : h0.CfgEq h1) (hl : ArrLensOk h0 as vs) : ArrLensOk h1 as vs := fun a ha => by
  have h0a := hl a ha
  have hmv : h1.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hc
  have hac : h1.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hc
  have hwc : h1.wcap = h0.wcap := congrArg FullHdrCfg.wcap hc
  have hdc : h1.delayed_cap = h0.delayed_cap := congrArg FullHdrCfg.delayed_cap hc
  have hmd : h1.min_depth = h0.min_depth := congrArg FullHdrCfg.min_depth hc
  have hrc : h1.red_cap = h0.red_cap := congrArg FullHdrCfg.red_cap hc
  have hec : h1.extend_cap = h0.extend_cap := congrArg FullHdrCfg.extend_cap hc
  have hsc : h1.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hc
  cases a <;> simp only [expectedArrLen] at h0a ⊢ <;>
    first | exact h0a | (rw [hmv]; exact h0a) | (rw [hac]; exact h0a) |
      (rw [hwc]; exact h0a) | (rw [hdc]; exact h0a) | (rw [hmd]; exact h0a) |
      (rw [hrc]; exact h0a) | (rw [hec]; exact h0a) | (rw [hsc]; exact h0a)

public theorem fullHdr_wlen_flushHdr (h : FullHdr) (wl wu : BitVec 64) :
    (flushHdr h wl wu).wlen = wl := by
  cases h; simp only [flushHdr, FullHdr.set_wlen, FullHdr.set_wusable]

public theorem fullHdr_wusable_flushHdr (h : FullHdr) (wl wu : BitVec 64) :
    (flushHdr h wl wu).wusable = wu := by
  cases h; simp only [flushHdr, FullHdr.set_wlen, FullHdr.set_wusable]

public theorem cfgEq_watch_stk {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h0.watch_stk = h1.watch_stk :=
  (congrArg FullHdrCfg.watch_stk hc).symm

public theorem fullHdr_watch_stk_flushHdr (h : FullHdr) (wl wu : BitVec 64) :
    (flushHdr h wl wu).watch_stk = h.watch_stk := by
  cases h; simp only [flushHdr, FullHdr.set_wlen, FullHdr.set_wusable]

public theorem fullHdr_cfgEq_set_wusable (h : FullHdr) (wu : BitVec 64) :
    h.CfgEq (h.set_wusable wu) := by
  cases h; simp only [FullHdr.CfgEq, FullHdr.set_wusable]

public theorem fullHdr_wcap_set_wusable (h : FullHdr) (wu : BitVec 64) :
    (h.set_wusable wu).wcap = h.wcap := by
  cases h; simp only [FullHdr.set_wusable]

public theorem fullHdr_max_vars_set_wusable (h : FullHdr) (wu : BitVec 64) :
    (h.set_wusable wu).max_vars = h.max_vars := by
  cases h; simp only [FullHdr.set_wusable]

public theorem fullHdr_set_wusable_wlen_wusable (h : FullHdr) (wu1 wl wu2 : BitVec 64) :
    ((h.set_wusable wu1).set_wlen wl).set_wusable wu2 = (h.set_wlen wl).set_wusable wu2 := by
  cases h; simp only [FullHdr.set_wusable, FullHdr.set_wlen]

public theorem fullHdr_wlen_set_wusable (h : FullHdr) (wu : BitVec 64) :
    (h.set_wusable wu).wlen = h.wlen := by
  cases h; simp only [FullHdr.set_wusable]

public theorem fullHdr_wusable_set_wusable (h : FullHdr) (wu : BitVec 64) :
    (h.set_wusable wu).wusable = wu := by
  cases h; simp only [FullHdr.set_wusable]

public theorem fullHdr_trail_end_set_wusable (h : FullHdr) (wu : BitVec 64) :
    (h.set_wusable wu).trail_end = h.trail_end := by
  cases h; simp only [FullHdr.set_wusable]

public theorem fullHdr_propagated_set_wusable (h : FullHdr) (wu : BitVec 64) :
    (h.set_wusable wu).propagated = h.propagated := by
  cases h; simp only [FullHdr.set_wusable]

public theorem fullHdr_cur_vars_set_wusable (h : FullHdr) (wu : BitVec 64) :
    (h.set_wusable wu).cur_vars = h.cur_vars := by
  cases h; simp only [FullHdr.set_wusable]

public theorem fullHdr_arena_len_set_wusable (h : FullHdr) (wu : BitVec 64) :
    (h.set_wusable wu).arena_len = h.arena_len := by
  cases h; simp only [FullHdr.set_wusable]

public theorem fullHdr_cur_vars_flushHdr (h : FullHdr) (wl wu : BitVec 64) :
    (flushHdr h wl wu).cur_vars = h.cur_vars := by
  cases h; simp only [flushHdr, FullHdr.set_wlen, FullHdr.set_wusable]

public theorem fullHdr_arena_len_flushHdr (h : FullHdr) (wl wu : BitVec 64) :
    (flushHdr h wl wu).arena_len = h.arena_len := by
  cases h; simp only [flushHdr, FullHdr.set_wlen, FullHdr.set_wusable]

public theorem propSearchHdrBounds_set_wusable {h : FullHdr} (hb : PropSearchHdrBounds h)
    (wu : BitVec 64) : PropSearchHdrBounds (h.set_wusable wu) :=
  { dense :=
      { max_vars_lt := hb.dense.max_vars_lt
        arena_cap_lt := hb.dense.arena_cap_lt
        wcap_lt := hb.dense.wcap_lt
        cur_vars_le := hb.dense.cur_vars_le
        arena_len_le := hb.dense.arena_len_le
        wlen_le := hb.dense.wlen_le
        trail_end_le := hb.dense.trail_end_le
        propagated_le := hb.dense.propagated_le }
    delayed_cap_lt := hb.delayed_cap_lt }

public theorem arrLensOk_prop_set_stk_vec {h : FullHdr} {vs : ArrVals}
    {ws1 wv1 : List (BitVec 32)} {wu1 : BitVec 64}
    (hl : ArrLensOk h propSearchArrs vs)
    (hws : ws1.length = h.wcap.toNat) (hwv : wv1.length = 4 * h.max_vars.toNat) :
    ArrLensOk (h.set_wusable wu1) propSearchArrs ((vs.set .watch_stk ws1).set .watch_vec wv1) :=
  propArrLensOk_set
    (propArrLensOk_set (arrLensOk_congr_all (fullHdr_cfgEq_set_wusable h wu1) hl)
      (a := .watch_stk) (by
        dsimp only [ArrVals.get, ArrVals.set, expectedArrLen]
        rw [fullHdr_wcap_set_wusable]; exact hws))
    (a := .watch_vec) (by
      dsimp only [ArrVals.get, ArrVals.set, expectedArrLen]
      rw [fullHdr_max_vars_set_wusable]; exact hwv)

public theorem flushVals_unowned (vs : ArrVals) (wvec' wstk' wsort' : List (BitVec 32)) :
    ∀ a, a ∉ delayedFlushArrs → (flushVals vs wvec' wstk' wsort').get a = vs.get a :=
  fun a ha => by
    dsimp only [flushVals]
    cases a <;> first
      | exact absurd (by decide : ArrayFieldTag.watch_vec ∈ delayedFlushArrs) ha
      | exact absurd (by decide : ArrayFieldTag.watch_stk ∈ delayedFlushArrs) ha
      | exact absurd (by decide : ArrayFieldTag.wsort ∈ delayedFlushArrs) ha
      | rfl

public theorem arrVals_set_stk_vec_get (vs : ArrVals) (ws1 wv1 : List (BitVec 32)) :
    ∀ a, a ∉ propSearchArrs →
      ((vs.set .watch_stk ws1).set .watch_vec wv1).get a = vs.get a :=
  fun a ha => by
    cases a <;> first
      | exact absurd (by decide : ArrayFieldTag.arena ∈ propSearchArrs) ha
      | exact absurd (by decide : ArrayFieldTag.delayed ∈ propSearchArrs) ha
      | exact absurd (by decide : ArrayFieldTag.watch_vec ∈ propSearchArrs) ha
      | exact absurd (by decide : ArrayFieldTag.watch_stk ∈ propSearchArrs) ha
      | exact absurd (by decide : ArrayFieldTag.wsort ∈ propSearchArrs) ha
      | rfl

public theorem flushVals_arena (vs : ArrVals) (wvec' wstk' wsort' : List (BitVec 32)) :
    (flushVals vs wvec' wstk' wsort').arena = vs.arena := rfl

public theorem arrVals_set_stk_vec_arena (vs : ArrVals) (ws1 wv1 : List (BitVec 32)) :
    ((vs.set .watch_stk ws1).set .watch_vec wv1).arena = vs.arena := rfl

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
