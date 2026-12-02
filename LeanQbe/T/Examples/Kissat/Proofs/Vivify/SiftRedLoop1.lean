/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SortHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_sift
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Mode-10 Loop-1 WP Helpers for `kissat_vivify_sort_sift`
(`Proofs.Vivify.SiftRedLoop1`)

Proves the `bi = 0 .. bn` incremental literal-sort, best-watch selection, and large
rewatch loop for `mode = 10#64`. Zero `public section`, zero `Proof.*` imports,
zero `FullMem`, `framecalc.check = true`, `framecalc.canonAddr = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Src.Vivify

public abbrev qL {ts rs : List Ty} (op : OpCode ts rs) (args : Tup (Arg Val) ts)
    (k : Tup Val rs → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.let_ { sig := ts, code := op, args := args } k

public abbrev qZ32 (a : Arg Val i32) := qL (OpCode.zext 32 64) (a, ())
public abbrev qA64 (a b : Arg Val i64) := qL (OpCode.add i64) (a, b, ())
public abbrev qM64 (a b : Arg Val i64) := qL (OpCode.mul i64) (a, b, ())
public abbrev qA32 (a b : Arg Val i32) := qL (OpCode.add i32) (a, b, ())
public abbrev qC32 (c : CmpOp) (a b : Arg Val i32) :=
  qL (OpCode.cmp c i32 Ty.bool rfl) (a, b, ())
public abbrev qC64 (c : CmpOp) (a b : Arg Val i64) :=
  qL (OpCode.cmp c i64 Ty.bool rfl) (a, b, ())

public abbrev RedMem (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
    array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
    array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.scratch_buf vs.scratch_buf

private theorem red_arrset_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivSortSiftArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.red_refs vs.red_refs ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [vivSortSiftArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem red_arrset_redmem (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivSortSiftArrs vs = RedMem h vs :=
  red_arrset_eq h vs

private theorem vivSiftCounts_sub : vivSiftCountsArrs ⊆ vivSortSiftArrs := by decide
private theorem vivWatchRank_sub : vivWatchRankArrs ⊆ vivSortSiftArrs := by decide

private def RedLoop1Inv (F_cur : List (List Nat)) (h0 : FullHdr) (hp bn : BitVec 64)
    (vs0 : ArrVals) (R : Mem 64 → Prop) (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop :=
  h = ((h0.set_wlen h.wlen).set_wusable h.wusable).set_oom h.oom ∧
  h.wlen.toNat ≤ h0.wcap.toNat ∧
  ArrLensOk h vivSortSiftArrs vs ∧
  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
  ArenaVarsNodup h.arena_len.toNat vs.arena ∧
  ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
    vs.arena vs.watch_vec vs.watch_stk ∧
  ArenaPermEq h0.arena_len.toNat vs0.arena vs.arena ∧
  (∀ k < bn.toNat, (vs.red_refs[k]?.getD 0#32).toNat ∈
    arenaClauseRefs vs.arena h.arena_len.toNat) ∧
  (∀ a, (a ∉ vivSortSiftArrs ∨ a = .values ∨ a = .level) → vs a = vs0 a) ∧
  (Eq (h.At hp) ⋆ RedMem h vs ⋆ R) m

private theorem red_oth_mono (vs vs1 : ArrVals) {vs0 : ArrVals} {tags : List ArrayFieldTag}
    (hsub : tags ⊆ vivSortSiftArrs) (hval : .values ∉ tags) (hlvl : .level ∉ tags)
    (hch : ∀ a, a ∉ tags → vs a = vs1 a)
    (h1 : ∀ a, (a ∉ vivSortSiftArrs ∨ a = .values ∨ a = .level) → vs1 a = vs0 a) :
    ∀ a, (a ∉ vivSortSiftArrs ∨ a = .values ∨ a = .level) → vs a = vs0 a := by
  intro a ha
  have ha' : a ∉ tags := by
    rcases ha with ha | rfl | rfl
    · exact fun hm => ha (hsub hm)
    · exact hval
    · exact hlvl
  exact (hch a ha').trans (h1 a ha)

private theorem red_hdr_cfg {h0 h : FullHdr}
    (heq : h = ((h0.set_wlen h.wlen).set_wusable h.wusable).set_oom h.oom) :
    h0.CfgEq h ∧ h.max_vars = h0.max_vars ∧ h.cur_vars = h0.cur_vars ∧
    h.arena_cap = h0.arena_cap ∧ h.arena_len = h0.arena_len ∧ h.wcap = h0.wcap ∧
    h.red_cap = h0.red_cap ∧ h.scratch_cap = h0.scratch_cap ∧
    h.dense_mode = h0.dense_mode ∧ h.arena = h0.arena ∧ h.values = h0.values ∧
    h.tmp_lits = h0.tmp_lits ∧ h.red_refs = h0.red_refs := by
  have hc : h0.CfgEq h := by rw [heq]; rfl
  refine ⟨hc, ?_⟩
  rw [heq]; cases h0 <;> simp [FullHdr.set_wlen, FullHdr.set_wusable, FullHdr.set_oom]

private theorem red_hdr_eq_trans {h0 h1 h2 : FullHdr}
    (h1eq : h1 = ((h0.set_wlen h1.wlen).set_wusable h1.wusable).set_oom h1.oom)
    (h2eq : h2 = ((h1.set_wlen h2.wlen).set_wusable h2.wusable).set_oom h2.oom) :
    h2 = ((h0.set_wlen h2.wlen).set_wusable h2.wusable).set_oom h2.oom := by
  rw [h2eq, h1eq]
  cases h0 <;> rfl

private theorem red_hdr_set_wusable {h0 h : FullHdr} (wu : BitVec 64)
    (heq : h = ((h0.set_wlen h.wlen).set_wusable h.wusable).set_oom h.oom) :
    h.set_wusable wu =
      ((h0.set_wlen (h.set_wusable wu).wlen).set_wusable
        (h.set_wusable wu).wusable).set_oom (h.set_wusable wu).oom := by
  rw [heq]; cases h0 <;> rfl

private theorem red_hdr_set_wlen_wu {h0 h : FullHdr} (wl wu : BitVec 64)
    (heq : h = ((h0.set_wlen h.wlen).set_wusable h.wusable).set_oom h.oom) :
    (h.set_wlen wl).set_wusable wu =
      ((h0.set_wlen ((h.set_wlen wl).set_wusable wu).wlen).set_wusable
        ((h.set_wlen wl).set_wusable wu).wusable).set_oom
        ((h.set_wlen wl).set_wusable wu).oom := by
  rw [heq]; cases h0 <;> rfl

private theorem red_hdr_set_oom {h0 h : FullHdr} (oom' : BitVec 64)
    (heq : h = ((h0.set_wlen h.wlen).set_wusable h.wusable).set_oom h.oom) :
    h.set_oom oom' =
      ((h0.set_wlen (h.set_oom oom').wlen).set_wusable
        (h.set_oom oom').wusable).set_oom (h.set_oom oom').oom := by
  rw [heq]; cases h0 <;> rfl

private theorem red_copy_perm_slice {ar0 ar1 tmp0 tmp1 : List (BitVec 32)} {cref sz : Nat}
    (har0 : cref + 3 + sz ≤ ar0.length) (har1 : ar1.length = ar0.length)
    (htmp0 : sz ≤ tmp0.length) (htmp1 : sz ≤ tmp1.length)
    (hcp0 : ∀ j < sz, tmp0[j]? = ar0[cref + 3 + j]?)
    (hperm : (tmp1.take sz).Perm (tmp0.take sz))
    (hcp1 : ∀ j < sz, ar1[cref + 3 + j]? = tmp1[j]?) :
    ((ar1.drop (cref + 3)).take sz).Perm ((ar0.drop (cref + 3)).take sz) := by
  have heq0 : tmp0.take sz = (ar0.drop (cref + 3)).take sz := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    simp only [List.length_take] at hi
    rw [List.getElem_take, List.getElem_take, List.getElem_drop]
    have hg := hcp0 i (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg
  have heq1 : (ar1.drop (cref + 3)).take sz = tmp1.take sz := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    simp only [List.length_take, List.length_drop] at hi
    rw [List.getElem_take, List.getElem_drop, List.getElem_take]
    have hg := hcp1 i (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg
  rw [heq1, ← heq0]; exact hperm

private theorem red_lit_lt {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar)
    {cr j : Nat} (hcr : cr ∈ arenaClauseRefs ar al) (hng : arenaClauseGarb ar cr = false)
    (hj : j < arenaClauseSize ar cr) (har : cr + 3 + j < ar.length) :
    (ar[cr + 3 + j]'har).toNat < 2 * cv := by
  refine ha.lits_lt cr hcr hng _ ?_
  unfold arenaClauseLits
  refine List.mem_map.mpr ⟨ar[cr + 3 + j]'har, ?_, rfl⟩
  have hmem : ar[cr + 3 + j]'har ∈ (ar.drop (cr + 3)).take (arenaClauseSize ar cr) := by
    have hget : ((ar.drop (cr + 3)).take (arenaClauseSize ar cr))[j]? =
        some (ar[cr + 3 + j]'har) := by
      rw [List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_eq_getElem har]
    exact List.mem_of_getElem? hget
  exact hmem

private theorem red_j0_blk {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[]] → Expr Val Cont []} {J0 : Cont []}
    (hb : J0 () m)
    (he : ∀ J : Cont [], (∀ u m', m' = m → J u m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.jump J0 ()) Blocks.nil) entry) m :=
  wp_join_state0 (α := Unit) (fun _ m' => m' = m)
    (fun _ _ m' hm => by subst hm; rw [Blocks.get_here, wp_jump]; exact hb) he

private theorem red_arrLens_set_ar_tmp {h : FullHdr} {vs : ArrVals}
    {ar' tmp' : List (BitVec 32)}
    (hlen : ArrLensOk h vivSortSiftArrs vs)
    (har : ar'.length = vs.arena.length) (htmp : tmp'.length = vs.tmp_lits.length) :
    ArrLensOk h vivSortSiftArrs { vs with arena := ar', tmp_lits := tmp' } := by
  intro a ha
  have h' := hlen a ha
  simp only [ArrVals.get, expectedArrLen] at h' ⊢
  cases a <;> first
    | exact absurd ha (by decide)
    | exact har.trans h'
    | exact htmp.trans h'
    | exact h'

private theorem red_arrLens_set_ar {h : FullHdr} {vs : ArrVals} {ar' : List (BitVec 32)}
    (hlen : ArrLensOk h vivSortSiftArrs vs) (har : ar'.length = vs.arena.length) :
    ArrLensOk h vivSortSiftArrs { vs with arena := ar' } := by
  intro a ha
  have h' := hlen a ha
  simp only [ArrVals.get, expectedArrLen] at h' ⊢
  cases a <;> first | exact absurd ha (by decide) | exact har.trans h' | exact h'

private theorem red_arrLens_set_unwatch {h0 h : FullHdr} (wu' : BitVec 64) {vs : ArrVals}
    {wv' ws' : List (BitVec 32)}
    (heq : h = ((h0.set_wlen h.wlen).set_wusable h.wusable).set_oom h.oom)
    (hlen : ArrLensOk h vivSortSiftArrs vs)
    (hwv : wv'.length = 4 * h.max_vars.toNat) (hws : ws'.length = h.wcap.toNat) :
    ArrLensOk (h.set_wusable wu') vivSortSiftArrs
      { vs with watch_vec := wv', watch_stk := ws' } := by
  intro a ha
  have _ := heq
  have h' := hlen a ha
  simp only [ArrVals.get, expectedArrLen, FullHdr.set_wusable] at h' ⊢
  cases a <;> first | exact absurd ha (by decide) | exact hwv | exact hws | exact h'

private theorem red_arrLens_set_push {h : FullHdr} {wl' wu' : BitVec 64} {vs : ArrVals}
    {wv' ws' wso' : List (BitVec 32)}
    (hlen : ArrLensOk h vivSortSiftArrs vs)
    (hwv : wv'.length = 4 * h.max_vars.toNat) (hws : ws'.length = h.wcap.toNat)
    (hwso : wso'.length = 2 * h.max_vars.toNat) :
    ArrLensOk ((h.set_wlen wl').set_wusable wu') vivSortSiftArrs
      { vs with watch_vec := wv', watch_stk := ws', wsort := wso' } := by
  intro a ha
  have h' := hlen a ha
  simp only [ArrVals.get, expectedArrLen, FullHdr.set_wlen, FullHdr.set_wusable] at h' ⊢
  cases a <;> first | exact absurd ha (by decide) | exact hwv | exact hws | exact hwso | exact h'

private theorem red_arrLens_set_oom {h : FullHdr} {oom' : BitVec 64} {vs : ArrVals}
    (hlen : ArrLensOk h vivSortSiftArrs vs) :
    ArrLensOk (h.set_oom oom') vivSortSiftArrs vs := by
  intro a ha
  have h' := hlen a ha
  simp only [ArrVals.get, expectedArrLen, FullHdr.set_oom] at h' ⊢
  exact h'

public abbrev redCopySortAst (h : FullHdr) (hp : BitVec 64) (cr sz : BitVec 32)
    (after : Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
    qC32 .ult (.var p.1) (.var sz) fun p1 => Expr.jnz (.var p1.1)
      (qZ32 (.var p.1) fun p2 => qM64 (.var p2.1) (.imm 4) fun p3 =>
      qA64 (.var h.tmp_lits) (.var p3.1) fun p4 =>
      qZ32 (.var cr) fun p5 => qA64 (.var p5.1) (.imm 3) fun p6 =>
      qZ32 (.var p.1) fun p7 => qA64 (.var p6.1) (.var p7.1) fun p8 =>
      qM64 (.var p8.1) (.imm 4) fun p9 => qA64 (.var h.arena) (.var p9.1) fun p10 =>
      Expr.load i32 (.var p10.1) fun ld =>
      Expr.store (t := i32) (.var ld) (.var p4.1)
        (qA32 (.var p.1) (.imm 1) fun pn => Expr.jump Js.1 (.var pn.1, ())))
      (Expr.call (as := [i64, i32]) (bs := []) "kissat_vivify_sort_by_counts"
        (.var hp, .var sz, ()) fun _ =>
       Expr.group (sig := [[i32]]) (fun Js2 => Blocks.cons (fun p =>
         qC32 .ult (.var p.1) (.var sz) fun p2 => Expr.jnz (.var p2.1)
           (qZ32 (.var cr) fun p3 => qA64 (.var p3.1) (.imm 3) fun p4 =>
           qZ32 (.var p.1) fun p5 => qA64 (.var p4.1) (.var p5.1) fun p6 =>
           qM64 (.var p6.1) (.imm 4) fun p7 => qA64 (.var h.arena) (.var p7.1) fun p8 =>
           qZ32 (.var p.1) fun p9 => qM64 (.var p9.1) (.imm 4) fun p10 =>
           qA64 (.var h.tmp_lits) (.var p10.1) fun p11 => Expr.load i32 (.var p11.1) fun ld =>
           Expr.store (t := i32) (.var ld) (.var p8.1)
             (qA32 (.var p.1) (.imm 1) fun pn => Expr.jump Js2.1 (.var pn.1, ())))
           after) Blocks.nil) fun Js2 => Expr.jump Js2.1 (.imm 0, ()))) Blocks.nil)
    fun Js => Expr.jump Js.1 (.imm 0, ())

private theorem red_copy_sort_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hSortCounts : Γ.Has "kissat_vivify_sort_by_counts" (vivSortCountsArrSetSpec vivSortSiftArrs))
    {F_cur : List (List Nat)} {h0 h1 : FullHdr} {hp bn : BitVec 64}
    {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {cr sz : BitVec 32} {m1 : Mem 64}
    {after : Expr Val Cont []}
    (hdb : DenseHdrBounds h0)
    (hinv1 : RedLoop1Inv F_cur h0 hp bn vs0 R h1 vs1 m1)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hng : arenaClauseGarb vs1.arena cr.toNat = false)
    (hsz_eq : arenaClauseSize vs1.arena cr.toNat = sz.toNat)
    (hsz_ge3 : 3 ≤ sz.toNat) (hsz_le_mx : sz.toNat ≤ h0.max_vars.toNat)
    (hcr_end : cr.toNat + 3 + sz.toNat ≤ vs1.arena.length)
    (hafter : ∀ vs2 m2, RedLoop1Inv F_cur h0 hp bn vs0 R h1 vs2 m2 →
      arenaClauseGarb vs2.arena cr.toNat = false →
      arenaClauseSize vs2.arena cr.toNat = sz.toNat →
      vs2.arena.length = vs1.arena.length →
      cr.toNat ∈ arenaClauseRefs vs2.arena h1.arena_len.toNat →
      wp Γ Q X after m2) :
    wp Γ Q X (redCopySortAst h0 hp cr sz after) m1 := by
  obtain ⟨h1eq, hwl1, hlen1, ha1, hnd1, hw1, hpe1, hrr1, hoth1, hm1⟩ := hinv1
  obtain ⟨hcfg1, hmv1, hcv1, hac1, hal1, hwc1, hrc1, hsc1, hdm1, har_p, hvl_p, htm_p, hrr_p⟩ :=
    red_hdr_cfg h1eq
  dsimp only [redCopySortAst]
  rw [← har_p, ← htm_p]
  have har1_len : vs1.arena.length = h1.arena_cap.toNat := hlen1 .arena (by decide)
  have htmp1_len : vs1.tmp_lits.length = h1.max_vars.toNat := hlen1 .tmp_lits (by decide)
  have hmv_bd : h1.max_vars.toNat < 2 * dimacsBound := hmv1 ▸ hdb.max_vars_lt
  have hac_bd : h1.arena_cap.toNat < 2 * dimacsBound := hac1 ▸ hdb.arena_cap_lt
  have hal_le : h1.arena_len.toNat ≤ vs1.arena.length := by
    rw [har1_len, hal1, hac1]; exact hdb.arena_len_le
  have hcr_lt_db : cr.toNat < 2 * dimacsBound := by
    unfold dimacsBound at hac_bd ⊢; omega
  have hsz_lt_mx : sz.toNat ≤ h1.max_vars.toNat := hmv1 ▸ hsz_le_mx
  let Cp0Inv : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun (k, tmpk) mk =>
    k.toNat ≤ sz.toNat ∧ tmpk.length = vs1.tmp_lits.length ∧
    (∀ j < k.toNat, tmpk[j]? = vs1.arena[cr.toNat + 3 + j]?) ∧
    (Eq (h1.At hp) ⋆ RedMem h1 { vs1 with tmp_lits := tmpk } ⋆ R) mk
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
    (fun s => (s.1, ())) (fun s => sz.toNat - s.1.toNat) Cp0Inv ?_ ?_
  · intro _ hLk
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hLk (0#32, vs1.tmp_lits) m1
          ⟨Nat.zero_le _, rfl, fun _ hj => absurd hj (by simp), by simpa using hm1⟩
  · rintro _ ⟨k, tmpk⟩ mk ⟨hk_le, htmpk_l, hcp0, hmk⟩ hLk
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < sz.toNat := by grind (instances := 0)
          have hk1 : (k + 1#32).toNat = k.toNat + 1 := by
            unfold dimacsBound at hmv_bd; grind (instances := 0)
          have hcr_idx : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k).toNat =
              cr.toNat + 3 + k.toNat := by
            unfold dimacsBound at hac_bd; grind (instances := 0)
          have hk_ar : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k).toNat <
              vs1.arena.length := by rw [hcr_idx]; omega
          have hk_tm : k.toNat < tmpk.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hLk (k + 1#32, tmpk.set k.toNat vs1.arena[cr.toNat + 3 + k.toNat]) _
                (by dsimp only; rw [hk1]; omega)
                ⟨by rw [hk1]; omega, by simp [htmpk_l], fun j hj => by
                  rw [hk1] at hj
                  by_cases hjk : j = k.toNat
                  · subst hjk
                    rw [List.getElem?_set_self hk_tm, List.getElem?_eq_getElem (by omega)]
                  · rw [List.getElem?_set_ne (Ne.symm hjk)]; exact hcp0 j (by omega), by
                    dsimp only [RedMem] at hmk ⊢
                    simp only [← hcr_idx]
                    framecalc⟩
      · ftactic =>
          have hk_eq : k.toNat = sz.toNat := by grind (instances := 0)
          rw [hk_eq] at hcp0
          let vsTmp : ArrVals := { vs1 with tmp_lits := tmpk }
          have hlen_tmp : ArrLensOk h1 vivSortSiftArrs vsTmp :=
            red_arrLens_set_ar_tmp hlen1 rfl htmpk_l
          have htm_lits : ∀ j < sz.toNat,
              (vsTmp.tmp_lits[j]?.getD 0#32).toNat < 2 * h1.max_vars.toNat := by
            intro j hj
            have hget := hcp0 j hj
            simp only [vsTmp, hget]
            have har_j : cr.toNat + 3 + j < vs1.arena.length := by omega
            rw [List.getElem?_eq_getElem har_j, Option.getD_some]
            have hlt := red_lit_lt ha1 hcr_mem hng (hsz_eq ▸ hj) har_j
            have hcv_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat := by
              rw [hcv1, hmv1]; exact hdb.cur_vars_le
            omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_of_spec _ _ (hSortCounts _ _ _ X ?_)
              change (Eq (h1.At hp) ⋆ RedMem h1 vsTmp ⋆ R) mk at hmk
              rw [← red_arrset_redmem] at hmk
              refine ⟨h1, vsTmp, R, hmv_bd, fun a ha => hlen_tmp a (vivSiftCounts_sub ha),
                hsz_lt_mx, htm_lits, hmk,
                fun tmpS mS htmpS_l hpermS hrestS hmS => ?_⟩
              rw [red_arrset_redmem] at hmS
              let Cp1Inv : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun (k2, ark) mk2 =>
                k2.toNat ≤ sz.toNat ∧ ark.length = vs1.arena.length ∧
                (∀ p, p < cr.toNat + 1 ∨ cr.toNat + 3 + sz.toNat ≤ p →
                  ark[p]? = vs1.arena[p]?) ∧
                ark[cr.toNat + 2]? = vs1.arena[cr.toNat + 2]? ∧
                (∀ j < k2.toNat, ark[cr.toNat + 3 + j]? = tmpS[j]?) ∧
                (Eq (h1.At hp) ⋆
                  RedMem h1 { vs1 with arena := ark, tmp_lits := tmpS } ⋆ R) mk2
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
                    (fun s => (s.1, ())) (fun s => sz.toNat - s.1.toNat) Cp1Inv ?_ ?_
                  · intro _ hLk2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hLk2 (0#32, vs1.arena) mS
                          ⟨Nat.zero_le _, rfl, fun _ _ => rfl, rfl,
                           fun _ hj => absurd hj (by simp), hmS⟩
                  · rintro _ ⟨k2, ark⟩ mk2 ⟨hk2_le, hark_l, hout_k, h2_k, hcp1, hmk2⟩ hLk2
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hk2_lt : k2.toNat < sz.toNat := by grind (instances := 0)
                          have hk2_1 : (k2 + 1#32).toNat = k2.toNat + 1 := by
                            unfold dimacsBound at hmv_bd; grind (instances := 0)
                          have hcr_idx2 :
                              (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k2).toNat =
                              cr.toNat + 3 + k2.toNat := by
                            unfold dimacsBound at hac_bd; grind (instances := 0)
                          have hk2_ar : cr.toNat + 3 + k2.toNat < ark.length := by omega
                          have hk2_tm : k2.toNat < tmpS.length := by omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine hLk2 (k2 + 1#32,
                                ark.set (cr.toNat + 3 + k2.toNat) (tmpS[k2.toNat]'hk2_tm)) _
                                (by dsimp only; rw [hk2_1]; omega)
                                ⟨by rw [hk2_1]; omega, by simp [hark_l], fun p hp => by
                                  rw [List.getElem?_set_ne (by omega)]; exact hout_k p hp, by
                                  rw [List.getElem?_set_ne (by omega)]; exact h2_k, fun j hj => by
                                  rw [hk2_1] at hj
                                  by_cases hjk : j = k2.toNat
                                  · subst hjk
                                    rw [List.getElem?_set_self hk2_ar,
                                      List.getElem?_eq_getElem hk2_tm]
                                  · rw [List.getElem?_set_ne (by omega)]
                                    exact hcp1 j (by omega), by
                                  dsimp only [RedMem] at hmk2 ⊢
                                  simp only [← hcr_idx2]
                                  framecalc⟩
                      · ftactic =>
                          have hk2_eq : k2.toNat = sz.toNat := by grind (instances := 0)
                          rw [hk2_eq] at hcp1
                          have hperm_ar := red_copy_perm_slice hcr_end hark_l
                            (by omega) (by omega) hcp0 hpermS hcp1
                          have ⟨ha2, hnd2, hpe_step⟩ := viv_sort_modifyClauseBody hal_le hark_l
                            ha1 hnd1 hcr_mem (by rw [hsz_eq]; exact hout_k) h2_k
                            (by rw [hsz_eq]; exact hperm_ar)
                          have hpe2 : ArenaPermEq h0.arena_len.toNat vs0.arena ark := by
                            rw [hal1] at hpe_step; exact arenaPermEq_trans hpe1 hpe_step
                          have hng2 : arenaClauseGarb ark cr.toNat = false := by
                            obtain ⟨_, hg, _⟩ := hpe_step.2 cr.toNat hcr_mem
                            rw [hg]; exact hng
                          have hsz2 : arenaClauseSize ark cr.toNat = sz.toNat := by
                            unfold arenaClauseSize; rw [h2_k]; exact hsz_eq
                          have hrefs_eq : arenaClauseRefs ark h1.arena_len.toNat =
                              arenaClauseRefs vs1.arena h1.arena_len.toNat := hpe_step.1
                          have hw2 := modeWatchesInv_with_refs hw1
                            (fun r hr => by rw [hrefs_eq]; exact hr)
                          have hrr2 : ∀ i < bn.toNat, (vs1.red_refs[i]?.getD 0#32).toNat ∈
                              arenaClauseRefs ark h1.arena_len.toNat := fun i hi => by
                            rw [hrefs_eq]; exact hrr1 i hi
                          have hlen2 : ArrLensOk h1 vivSortSiftArrs
                              { vs1 with arena := ark, tmp_lits := tmpS } :=
                            red_arrLens_set_ar_tmp hlen1 hark_l (by omega)
                          have hoth2 := red_oth_mono { vs1 with arena := ark, tmp_lits := tmpS } vs1
                            (tags := [.arena, .tmp_lits]) (by decide) (by decide) (by decide)
                            (fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl)
                            hoth1
                          exact hafter { vs1 with arena := ark, tmp_lits := tmpS } mk2
                            ⟨h1eq, hwl1, hlen2, ha2, hnd2, hw2, hpe2, hrr2, hoth2, hmk2⟩
                            hng2 hsz2 hark_l (by rw [hrefs_eq]; exact hcr_mem)

public abbrev redBestWatchAst (h : FullHdr) (hp : BitVec 64) (cr sz l0 l1 : BitVec 32)
    (Jbw : Cont [i32, i32]) : Expr Val Cont [] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.group (sig := [[i32]]) (fun Jp => Blocks.cons (fun p =>
      qC32 .ult (.var p.1) (.imm 2) fun p1 => Expr.jnz (.var p1.1)
        (qZ32 (.var cr) fun p2 => qA64 (.var p2.1) (.imm 3) fun p3 =>
        qZ32 (.var p.1) fun p4 => qA64 (.var p3.1) (.var p4.1) fun p5 =>
        qM64 (.var p5.1) (.imm 4) fun p6 => qA64 (.var h.arena) (.var p6.1) fun p7 =>
        Expr.load i32 (.var p7.1) fun ld =>
        Expr.call (as := [i64, i32]) (bs := [i64]) "kissat_vivify_watch_rank"
          (.var hp, .var ld, ()) fun p8 =>
        qA32 (.var p.1) (.imm 1) fun p9 =>
        Expr.group (sig := [[i32, i64, i32]]) (fun Jj => Blocks.cons (fun pj =>
          qC32 .ult (.var pj.2.2.1) (.var sz) fun q1 => Expr.jnz (.var q1.1)
            (qZ32 (.var cr) fun q2 => qA64 (.var q2.1) (.imm 3) fun q3 =>
            qZ32 (.var pj.2.2.1) fun q4 => qA64 (.var q3.1) (.var q4.1) fun q5 =>
            qM64 (.var q5.1) (.imm 4) fun q6 => qA64 (.var h.arena) (.var q6.1) fun q7 =>
            Expr.load i32 (.var q7.1) fun ldj =>
            Expr.call (as := [i64, i32]) (bs := [i64]) "kissat_vivify_watch_rank"
              (.var hp, .var ldj, ()) fun q8 =>
            Expr.group (sig := [[i32, i64]]) (fun _ => Blocks.cons (fun pb =>
              qA32 (.var pj.2.2.1) (.imm 1) fun q10 =>
              Expr.jump Jj.1 (.var pb.1, .var pb.2.1, .var q10.1, ())) Blocks.nil) fun Jb =>
            qC64 .ugt (.var q8.1) (.var pj.2.1) fun q9 => Expr.jnz (.var q9.1)
              (Expr.jump Jb.1 (.var pj.2.2.1, .var q8.1, ()))
              (Expr.jump Jb.1 (.var pj.1, .var pj.2.1, ())))
            (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              qA32 (.var p.1) (.imm 1) fun r0 => Expr.jump Jp.1 (.var r0.1, ())) Blocks.nil)
              fun Jsw =>
              qC32 .ne (.var pj.1) (.var p.1) fun r1 => Expr.jnz (.var r1.1)
                (qZ32 (.var cr) fun r2 => qA64 (.var r2.1) (.imm 3) fun r3 =>
                qZ32 (.var p.1) fun r4 => qA64 (.var r3.1) (.var r4.1) fun r5 =>
                qM64 (.var r5.1) (.imm 4) fun r6 => qA64 (.var h.arena) (.var r6.1) fun r7 =>
                Expr.load i32 (.var r7.1) fun ld_sw =>
                qZ32 (.var cr) fun s2 => qA64 (.var s2.1) (.imm 3) fun s3 =>
                qZ32 (.var p.1) fun s4 => qA64 (.var s3.1) (.var s4.1) fun s5 =>
                qM64 (.var s5.1) (.imm 4) fun s6 => qA64 (.var h.arena) (.var s6.1) fun s7 =>
                qZ32 (.var cr) fun t2 => qA64 (.var t2.1) (.imm 3) fun t3 =>
                qZ32 (.var pj.1) fun t4 => qA64 (.var t3.1) (.var t4.1) fun t5 =>
                qM64 (.var t5.1) (.imm 4) fun t6 => qA64 (.var h.arena) (.var t6.1) fun t7 =>
                Expr.load i32 (.var t7.1) fun ld_b =>
                Expr.store (t := i32) (.var ld_b) (.var s7.1)
                  (qZ32 (.var cr) fun u2 => qA64 (.var u2.1) (.imm 3) fun u3 =>
                  qZ32 (.var pj.1) fun u4 => qA64 (.var u3.1) (.var u4.1) fun u5 =>
                  qM64 (.var u5.1) (.imm 4) fun u6 => qA64 (.var h.arena) (.var u6.1) fun u7 =>
                  Expr.store (t := i32) (.var ld_sw) (.var u7.1) (Expr.jump Jsw.1 ())))
                (Expr.jump Jsw.1 ()))) Blocks.nil) fun Jj =>
          Expr.jump Jj.1 (.var p.1, .var p8.1, .var p9.1, ()))
        (qZ32 (.var cr) fun v1 => qA64 (.var v1.1) (.imm 3) fun v2 =>
        qM64 (.var v2.1) (.imm 4) fun v3 => qA64 (.var h.arena) (.var v3.1) fun v4 =>
        Expr.load i32 (.var v4.1) fun ld0 =>
        qZ32 (.var cr) fun w1 => qA64 (.var w1.1) (.imm 4) fun w2 =>
        qM64 (.var w2.1) (.imm 4) fun w3 => qA64 (.var h.arena) (.var w3.1) fun w4 =>
        Expr.load i32 (.var w4.1) fun ld1 =>
        Expr.jump Jbw (.var ld0, .var ld1, ()))) Blocks.nil)
      fun Jp => Expr.jump Jp.1 (.imm 0, ())) Blocks.nil) fun Js1 =>
  qZ32 (.var l0) fun z1 => qA64 (.var h.values) (.var z1.1) fun z2 =>
  Expr.load i8 (.var z2.1) fun lv0 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (.imm 0, ()) } fun z3 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (.var lv0, ()) } fun z4 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (.var z3.1, ()) } fun z5 =>
  qC32 .slt (.var z4.1) (.var z5.1) fun z6 =>
  Expr.jnz (.var z6.1) (Expr.jump Js1.1 ())
    (qZ32 (.var l1) fun y1 => qA64 (.var h.values) (.var y1.1) fun y2 =>
    Expr.load i8 (.var y2.1) fun lv1 =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (.imm 0, ()) } fun y3 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (.var lv1, ()) } fun y4 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (.var y3.1, ()) } fun y5 =>
    qC32 .slt (.var y4.1) (.var y5.1) fun y6 =>
    Expr.jnz (.var y6.1) (Expr.jump Js1.1 ()) (Expr.jump Jbw (.var l0, .var l1, ())))

private theorem red_best_watch_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hWatchRank : Γ.Has "kissat_vivify_watch_rank" (vivWatchRankArrSetSpec vivSortSiftArrs))
    {F_cur : List (List Nat)} {h0 h2 : FullHdr} {hp bn : BitVec 64}
    {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {cr sz l0 l1 : BitVec 32} {m2 : Mem 64}
    {Jbw : Cont [i32, i32]}
    (hdb : DenseHdrBounds h0)
    (hinv2 : RedLoop1Inv F_cur h0 hp bn vs0 R h2 vs2 m2)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hng : arenaClauseGarb vs2.arena cr.toNat = false)
    (hsz_eq : arenaClauseSize vs2.arena cr.toNat = sz.toNat)
    (hsz_ge3 : 3 ≤ sz.toNat)
    (hcr_end : cr.toNat + 3 + sz.toNat ≤ vs2.arena.length)
    (hl0_lt : l0.toNat < 2 * h2.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h2.cur_vars.toNat)
    (hJbw : ∀ l0' l1' vs3 m3, RedLoop1Inv F_cur h0 hp bn vs0 R h2 vs3 m3 →
      arenaClauseGarb vs3.arena cr.toNat = false →
      arenaClauseSize vs3.arena cr.toNat = sz.toNat →
      vs3.arena.length = vs2.arena.length →
      cr.toNat ∈ arenaClauseRefs vs3.arena h2.arena_len.toNat →
      l0'.toNat < 2 * h2.cur_vars.toNat → l1'.toNat < 2 * h2.cur_vars.toNat →
      Jbw (l0', l1', ()) m3) :
    wp Γ Q X (redBestWatchAst h0 hp cr sz l0 l1 Jbw) m2 := by
  obtain ⟨h2eq, hwl2, hlen2, ha2, hnd2, hw2, hpe2, hrr2, hoth2, hm2⟩ := hinv2
  obtain ⟨hcfg2, hmv2, hcv2, hac2, hal2, hwc2, hrc2, hsc2, hdm2, har_p2, hvl_p2, _, _⟩ :=
    red_hdr_cfg h2eq
  dsimp only [redBestWatchAst]
  rw [← har_p2, ← hvl_p2]
  have hmv_bd : h2.max_vars.toNat < 2 * dimacsBound := hmv2 ▸ hdb.max_vars_lt
  have hac_bd : h2.arena_cap.toNat < 2 * dimacsBound := hac2 ▸ hdb.arena_cap_lt
  have hcv_le : h2.cur_vars.toNat ≤ h2.max_vars.toNat := by
    rw [hcv2, hmv2]; exact hdb.cur_vars_le
  have har2_len : vs2.arena.length = h2.arena_cap.toNat := hlen2 .arena (by decide)
  have hval2_len : vs2.values.length = 2 * h2.max_vars.toNat := hlen2 .values (by decide)
  have hal_le : h2.arena_len.toNat ≤ vs2.arena.length := by
    rw [har2_len, hal2, hac2]; exact hdb.arena_len_le
  refine wp_join_state0 (α := Unit) (fun _ mk => mk = m2) ?_ ?_
  · rintro _ _ mk hmk
    subst mk; rw [Blocks.get_here]
    let PInv : BitVec 32 × ArrVals → Mem 64 → Prop := fun (pos, vsP) mp =>
      pos.toNat ≤ 2 ∧ vsP.arena.length = vs2.arena.length ∧
      RedLoop1Inv F_cur h0 hp bn vs0 R h2 vsP mp ∧
      arenaClauseGarb vsP.arena cr.toNat = false ∧
      arenaClauseSize vsP.arena cr.toNat = sz.toNat ∧
      cr.toNat ∈ arenaClauseRefs vsP.arena h2.arena_len.toNat
    refine wp_while_state (ts := [i32]) (α := BitVec 32 × ArrVals) (fun s => (s.1, ()))
      (fun s => 2 - s.1.toNat) PInv ?_ ?_
    · intro _ hLp
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hLp (0#32, vs2) m2
            ⟨Nat.zero_le _, rfl, ⟨h2eq, hwl2, hlen2, ha2, hnd2, hw2, hpe2, hrr2, hoth2, hm2⟩,
             hng, hsz_eq, hcr_mem⟩
    · rintro _ ⟨pos, vsP⟩ mp ⟨hpos_le, harP_len, hinvP, hngP, hszP, hcrP⟩ hLp
      rw [Blocks.get_here]; dsimp only
      obtain ⟨_, _, hlenP, haP, hndP, hwP, hpeP, hrrP, hothP, hmP⟩ := hinvP
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hpos_lt : pos.toNat < 2 := by grind (instances := 0)
            have hpos_sz : pos.toNat < sz.toNat := by omega
            have hpos1 : (pos + 1#32).toNat = pos.toNat + 1 := by grind (instances := 0)
            have hpos_idx : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 pos).toNat =
                cr.toNat + 3 + pos.toNat := by
              unfold dimacsBound at hac_bd; grind (instances := 0)
            have harP_pos : cr.toNat + 3 + pos.toNat < vsP.arena.length := by omega
            have hlit_pos : (vsP.arena[cr.toNat + 3 + pos.toNat]'harP_pos).toNat <
                2 * h2.cur_vars.toNat :=
              red_lit_lt haP hcrP hngP (hszP ▸ hpos_sz) harP_pos
            sym =>
              fsteps_nogrp
              ftactic =>
                rw [← hpos_idx] at harP_pos
                rw [← red_arrset_eq] at hmP
                refine wp_call_of_spec _ _ (hWatchRank _ _ _ X ?_)
                refine ⟨h2, vsP, R, hmv_bd, hcv_le, ?_,
                  fun a ha => hlenP a (vivWatchRank_sub ha), hmP, fun brank0 => ?_⟩
                · simpa [hpos_idx, Nat.add_right_comm] using hlit_pos
                · rw [red_arrset_eq] at hmP
                  let JInv : BitVec 32 × BitVec 64 × BitVec 32 → Mem 64 → Prop :=
                    fun (best, _br, j) mj =>
                      best.toNat < sz.toNat ∧ j.toNat ≤ sz.toNat ∧ mj = mp
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_while_state (ts := [i32, i64, i32])
                        (α := BitVec 32 × BitVec 64 × BitVec 32)
                        (fun s => (s.1, s.2.1, s.2.2, ()))
                        (fun s => sz.toNat - s.2.2.toNat) JInv ?_ ?_
                      · intro _ hLj
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hLj (pos, brank0, pos + 1#32) mp
                              ⟨hpos_sz, by rw [hpos1]; omega, rfl⟩
                      · rintro _ ⟨best, brank, j⟩ mj ⟨hbest_lt, hj_le, hmj⟩ hLj
                        subst mj
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hj_lt : j.toNat < sz.toNat := by grind (instances := 0)
                              have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                                unfold dimacsBound at hmv_bd; grind (instances := 0)
                              have hj_idx :
                                  (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 j).toNat =
                                  cr.toNat + 3 + j.toNat := by
                                unfold dimacsBound at hac_bd; grind (instances := 0)
                              have harP_j : cr.toNat + 3 + j.toNat < vsP.arena.length := by omega
                              have hlit_j : (vsP.arena[cr.toNat + 3 + j.toNat]'harP_j).toNat <
                                  2 * h2.cur_vars.toNat :=
                                red_lit_lt haP hcrP hngP (hszP ▸ hj_lt) harP_j
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rw [← red_arrset_eq] at hmP
                                  refine wp_call_of_spec _ _ (hWatchRank _ _ _ X ?_)
                                  refine ⟨h2, vsP, R, hmv_bd, hcv_le, ?_,
                                    fun a ha => hlenP a (vivWatchRank_sub ha), hmP, fun rk => ?_⟩
                                  · simpa [hj_idx, Nat.add_right_comm] using hlit_j
                                  · rw [red_arrset_eq] at hmP
                                    refine wp_join_state (ts := [i32, i64])
                                      (α := BitVec 32 × BitVec 64)
                                      (fun s => (s.1, s.2, ()))
                                      (fun s mj' => s.1.toNat < sz.toNat ∧ mj' = mp) ?_ ?_
                                    · rintro _ ⟨b', r'⟩ mj' ⟨hb', hmj'⟩
                                      subst mj'
                                      rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          exact hLj (b', r', j + 1#32) mp
                                            (by dsimp only; rw [hj1]; omega)
                                            ⟨hb', by rw [hj1]; omega, rfl⟩
                                    · intro _ hJb
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact hJb (j, rk) mp ⟨hj_lt, rfl⟩
                                        · ftactic => exact hJb (best, brank) mp ⟨hbest_lt, rfl⟩
                          · ftactic =>
                              refine wp_join_state0 (α := Unit)
                                (fun _ mk => ∃ vs', PInv (pos + 1#32, vs') mk) ?_ ?_
                              · rintro _ _ mk ⟨vs', hP'⟩
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hLp (pos + 1#32, vs') mk
                                      (by dsimp only; rw [hpos1]; omega) hP'
                              · intro _ hJsw
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hne : best ≠ pos := by assumption
                                      have harP_p : cr.toNat + 3 + pos.toNat < vsP.arena.length :=
                                        by omega
                                      have harP_b : cr.toNat + 3 + best.toNat < vsP.arena.length :=
                                        by omega
                                      have hbest_idx :
                                          (BitVec.setWidth 64 cr + 3#64 +
                                            BitVec.setWidth 64 best).toNat =
                                          cr.toNat + 3 + best.toNat := by
                                        unfold dimacsBound at hac_bd; grind (instances := 0)
                                      have ⟨haS, hndS, hpe_step⟩ :=
                                        viv_swap_lits_modifyClauseBody
                                          (by omega : h2.arena_len.toNat ≤ vsP.arena.length)
                                          haP hndP hcrP
                                          (by rw [hszP]; exact hpos_sz)
                                          (by rw [hszP]; exact hbest_lt)
                                          (by rw [hszP]; omega)
                                      let arS := (vsP.arena.set (cr.toNat + 3 + pos.toNat)
                                        (vsP.arena[cr.toNat + 3 + best.toNat]'harP_b)).set
                                        (cr.toNat + 3 + best.toNat)
                                        (vsP.arena[cr.toNat + 3 + pos.toNat]'harP_p)
                                      have harS_len : arS.length = vs2.arena.length := by
                                        simp [arS, harP_len]
                                      have hrefs_eq :
                                          arenaClauseRefs arS h2.arena_len.toNat =
                                          arenaClauseRefs vsP.arena h2.arena_len.toNat := hpe_step.1
                                      have hngS : arenaClauseGarb arS cr.toNat = false := by
                                        obtain ⟨_, hg, _⟩ := hpe_step.2 cr.toNat hcrP
                                        rw [hg]; exact hngP
                                      have hszS : arenaClauseSize arS cr.toNat = sz.toNat := by
                                        unfold arenaClauseSize
                                        rw [List.getElem?_set_ne (by omega),
                                          List.getElem?_set_ne (by omega)]
                                        exact hszP
                                      have hpeS : ArenaPermEq h0.arena_len.toNat vs0.arena arS := by
                                        rw [hal2] at hpe_step; exact arenaPermEq_trans hpeP hpe_step
                                      have hwS := modeWatchesInv_with_refs hwP
                                        (fun r hr => by rw [hrefs_eq]; exact hr)
                                      have hrrS : ∀ i < bn.toNat,
                                          (vsP.red_refs[i]?.getD 0#32).toNat ∈
                                          arenaClauseRefs arS h2.arena_len.toNat := fun i hi => by
                                        rw [hrefs_eq]; exact hrrP i hi
                                      have hlenS := red_arrLens_set_ar hlenP (ar' := arS)
                                        (by simp [arS])
                                      have hothS := red_oth_mono { vsP with arena := arS } vsP
                                        (tags := [.arena]) (by decide) (by decide) (by decide)
                                        (fun a ha => by
                                          cases a <;> first | exact absurd (by decide) ha | rfl)
                                        hothP
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine hJsw () _ ⟨{ vsP with arena := arS },
                                            by rw [hpos1]; omega, harS_len,
                                            ⟨h2eq, hwl2, hlenS, haS, hndS, hwS, hpeS, hrrS, hothS,
                                             ?_⟩,
                                            hngS, hszS, by rw [hrefs_eq]; exact hcrP⟩
                                          dsimp only [RedMem, arS] at hmP ⊢
                                          simp only [← hpos_idx, ← hbest_idx]
                                          framecalc
                                  · ftactic =>
                                      exact hJsw () mp ⟨vsP, by rw [hpos1]; omega, harP_len,
                                        ⟨h2eq, hwl2, hlenP, haP, hndP, hwP, hpeP, hrrP, hothP, hmP⟩,
                                        hngP, hszP, hcrP⟩
        · ftactic =>
            have h3_idx : (BitVec.setWidth 64 cr + 3#64).toNat = cr.toNat + 3 := by
              unfold dimacsBound at hac_bd; grind (instances := 0)
            have h4_idx : (BitVec.setWidth 64 cr + 4#64).toNat = cr.toNat + 4 := by
              unfold dimacsBound at hac_bd; grind (instances := 0)
            have har3 : cr.toNat + 3 < vsP.arena.length := by omega
            have har4 : cr.toNat + 4 < vsP.arena.length := by omega
            have hl0'_lt := red_lit_lt haP hcrP hngP (j := 0) (by rw [hszP]; omega) har3
            have hl1'_lt := red_lit_lt haP hcrP hngP (j := 1) (by rw [hszP]; omega) har4
            sym =>
              fsteps_nogrp
              ftactic =>
                refine hJbw _ _ vsP mp
                  ⟨h2eq, hwl2, hlenP, haP, hndP, hwP, hpeP, hrrP, hothP, hmP⟩
                  hngP hszP harP_len hcrP ?_ ?_
                · simpa [h3_idx] using hl0'_lt
                · simpa [h4_idx] using hl1'_lt
  · intro _ hJs1
    have hvl0_lt : l0.toNat < vs2.values.length := by omega
    have hvl1_lt : l1.toNat < vs2.values.length := by omega
    sym =>
      fsteps_nogrp
      · ftactic => exact hJs1 () m2 rfl
      · ftactic => exact hJs1 () m2 rfl
      · ftactic =>
          exact hJbw l0 l1 vs2 m2
            ⟨h2eq, hwl2, hlen2, ha2, hnd2, hw2, hpe2, hrr2, hoth2, hm2⟩
            hng hsz_eq rfl hcr_mem hl0_lt hl1_lt

public abbrev redRewatchAst (h : FullHdr) (hp : BitVec 64)
    (cr old0 old1 l0 l1 : BitVec 32) (Jskip2 : Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Jskip2 ()) Blocks.nil)
    fun Js =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
        (.var hp, .var old0, .var cr, ()) fun _ =>
      Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
        (.var hp, .var old1, .var cr, ()) fun _ =>
      qZ32 (.var cr) fun p5 => qA64 (.var p5.1) (.imm 1) fun p6 =>
      qM64 (.var p6.1) (.imm 4) fun p7 => qA64 (.var h.arena) (.var p7.1) fun p8 =>
      Expr.store (t := i32) (.imm 2) (.var p8.1)
        (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          qA64 (.var hp) (.imm 760) fun po =>
          Expr.store (t := i64) (.imm 1) (.var po.1) (Expr.ret ())) Blocks.nil) fun Js3 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                    args := (.var l1, .imm 2147483647, ()) } fun p9 =>
        Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
          (.var hp, .var l0, .var p9.1, .var cr, .imm 2, ()) fun p10 =>
        Expr.jnz (.var p10.1)
          (Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                       args := (.var l0, .imm 2147483647, ()) } fun p11 =>
          Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
            (.var hp, .var l1, .var p11.1, .var cr, .imm 2, ()) fun p12 =>
          Expr.jnz (.var p12.1) (Expr.jump Js.1 ()) (Expr.jump Js3.1 ()))
          (Expr.jump Js3.1 ()))) Blocks.nil) fun Js2 =>
    qC32 .eq (.var l0) (.var old1) fun p2 => Expr.jnz (.var p2.1)
      (qC32 .eq (.var l1) (.var old0) fun p =>
      Expr.jnz (.var p.1) (Expr.jump Js.1 ()) (Expr.jump Js2.1 ()))
      (Expr.jump Js2.1 ())) Blocks.nil) fun Js1 =>
  qC32 .eq (.var l0) (.var old0) fun p1 => Expr.jnz (.var p1.1)
    (qC32 .eq (.var l1) (.var old1) fun p =>
    Expr.jnz (.var p.1) (Expr.jump Js.1 ()) (Expr.jump Js1.1 ()))
    (Expr.jump Js1.1 ())

private theorem red_rewatch_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hUnwatch : Γ.Has "kissat_unwatch_large" (unwatchLargeArrSetSpec vivSortSiftArrs))
    (hWatchPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith vivSortSiftArrs denseEmpFrame))
    {F_cur : List (List Nat)} {h0 h3 : FullHdr} {hp bn : BitVec 64}
    {vs0 vs3 : ArrVals} {R : Mem 64 → Prop} {cr old0 old1 l0 l1 : BitVec 32} {m3 : Mem 64}
    {Jskip2 : Cont []}
    (hdb : DenseHdrBounds h0) (hdm0 : h0.dense_mode = 0#64)
    (hinv3 : RedLoop1Inv F_cur h0 hp bn vs0 R h3 vs3 m3)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat)
    (hJskip2 : ∀ h4 vs4 m4, RedLoop1Inv F_cur h0 hp bn vs0 R h4 vs4 m4 → Jskip2 () m4)
    (hQ : ∀ h' vs' m', RedLoop1Inv F_cur h0 hp bn vs0 R h' vs' m' → Q () m') :
    wp Γ Q X (redRewatchAst h0 hp cr old0 old1 l0 l1 Jskip2) m3 := by
  obtain ⟨h3eq, hwl3, hlen3, ha3, hnd3, hw3, hpe3, hrr3, hoth3, hm3⟩ := hinv3
  obtain ⟨hcfg3, hmv3, hcv3, hac3, hal3, hwc3, hrc3, hsc3, hdm3, har_p3, _, _, _⟩ :=
    red_hdr_cfg h3eq
  dsimp only [redRewatchAst]
  rw [← har_p3]
  have hmv_bd : h3.max_vars.toNat < 2 * dimacsBound := hmv3 ▸ hdb.max_vars_lt
  have hac_bd : h3.arena_cap.toNat < 2 * dimacsBound := hac3 ▸ hdb.arena_cap_lt
  have hwc_bd : h3.wcap.toNat < 2 * dimacsBound := hwc3 ▸ hdb.wcap_lt
  have hcv_le : h3.cur_vars.toNat ≤ h3.max_vars.toNat := by
    rw [hcv3, hmv3]; exact hdb.cur_vars_le
  have har3_len : vs3.arena.length = h3.arena_cap.toNat := hlen3 .arena (by decide)
  have hal_le : h3.arena_len.toNat ≤ vs3.arena.length := by
    rw [har3_len, hal3, hac3]; exact hdb.arena_len_le
  have hwl_3 : h3.wlen.toNat ≤ h3.wcap.toNat := hwc3 ▸ hwl3
  have hcr_bd := viv_sort_cref_bounds ha3 hal_le (by omega) hcr_mem
  have hcr1_64 : (BitVec.setWidth 64 cr + 1#64).toNat = cr.toNat + 1 := by
    unfold dimacsBound at hac_bd; grind (instances := 0)
  have hinv3 : RedLoop1Inv F_cur h0 hp bn vs0 R h3 vs3 m3 :=
    ⟨h3eq, hwl3, hlen3, ha3, hnd3, hw3, hpe3, hrr3, hoth3, hm3⟩
  refine wp_join_state0 (α := Unit) (fun _ mj =>
    ∃ h4 vs4, RedLoop1Inv F_cur h0 hp bn vs0 R h4 vs4 mj) ?_ ?_
  · rintro _ _ mj ⟨h4, vs4, hinv4⟩
    rw [Blocks.get_here, wp_jump]
    exact hJskip2 h4 vs4 mj hinv4
  intro _ hJdone
  refine wp_join_state0 (α := Unit) (fun _ mk => mk = m3) ?_ ?_
  · rintro _ _ mk hmk
    subst mk; rw [Blocks.get_here]
    refine wp_join_state0 (α := Unit) (fun _ mk2 => mk2 = m3) ?_ ?_
    · rintro _ _ mk2 hmk2
      subst mk2; rw [Blocks.get_here]
      rw [← red_arrset_redmem] at hm3
      refine wp_call_of_spec _ _ (hUnwatch _ _ _ X ?_)
      have hlay3 := modeWatchesInv_layout hw3
      refine ⟨h3, vs3, R, hmv_bd, hwc_bd, hcv_le, hwl_3, hlen3, hlay3, hm3,
        fun wu4 wv4 ws4 m4 hwv4 hws4 hlay4 hmw4 hm4 => ?_⟩
      let h4 := h3.set_wusable wu4
      let vs4 := { vs3 with watch_vec := wv4, watch_stk := ws4 }
      have h4eq := red_hdr_set_wusable wu4 h3eq
      have hlen4 := red_arrLens_set_unwatch wu4 h3eq hlen3 hwv4 hws4
      have hw4 := hmw4 F_cur h3.arena_len.toNat vs3.arena hw3
      refine wp_call_of_spec _ _ (hUnwatch _ _ _ X ?_)
      refine ⟨h4, vs4, R, hmv_bd, hwc_bd, hcv_le, hwl_3, hlen4, hlay4, hm4,
        fun wu5 wv5 ws5 m5 hwv5 hws5 hlay5 hmw5 hm5 => ?_⟩
      rw [red_arrset_redmem] at hm5
      let h5 := h4.set_wusable wu5
      let vs5 := { vs4 with watch_vec := wv5, watch_stk := ws5 }
      have h5eq := red_hdr_set_wusable wu5 h4eq
      have hlen5 := red_arrLens_set_unwatch wu5 h4eq hlen4 hwv5 hws5
      have hw5 := hmw5 F_cur h4.arena_len.toNat vs4.arena hw4
      have hcr1_ar : cr.toNat + 1 < vs5.arena.length := by dsimp only [vs5, vs4]; omega
      have ⟨ha6, hnd6, hpe_step⟩ := viv_set_search_pres hal_le ha3 hnd3 hcr_mem 2#32
      let ar6 := vs5.arena.set (cr.toNat + 1) 2#32
      let vs6 := { vs5 with arena := ar6 }
      have hrefs6 : arenaClauseRefs ar6 h5.arena_len.toNat =
          arenaClauseRefs vs5.arena h5.arena_len.toNat := hpe_step.1
      have h5a : h5.arena_len = h0.arena_len := (red_hdr_cfg h5eq).2.2.2.2.1
      have h4a : h4.arena_len = h0.arena_len := (red_hdr_cfg h4eq).2.2.2.2.1
      have hal54 : h5.arena_len = h4.arena_len := h5a.trans h4a.symm
      have hal53 : h5.arena_len = h3.arena_len := h5a.trans hal3.symm
      have hw6 : ModeWatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat h5.wlen.toNat
          h5.dense_mode ar6 vs5.watch_vec vs5.watch_stk := by
        refine modeWatchesInv_with_refs ?_ (fun r hr => by rw [hrefs6]; exact hr)
        rw [hal54]; exact hw5
      have hw6' : WatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat h5.wlen.toNat
          ar6 vs6.watch_vec vs6.watch_stk := by
        have hdm5 : h5.dense_mode = 0#64 := (red_hdr_cfg h5eq).2.2.2.2.2.2.2.2.1.trans hdm0
        simpa only [ModeWatchesInv, hdm5, ↓reduceIte] using hw6
      have hpe6 : ArenaPermEq h0.arena_len.toNat vs0.arena ar6 := by
        rw [hal3] at hpe_step; exact arenaPermEq_trans hpe3 hpe_step
      have hrr6 : ∀ i < bn.toNat, (vs6.red_refs[i]?.getD 0#32).toNat ∈
          arenaClauseRefs ar6 h5.arena_len.toNat := fun i hi => by
        rw [hrefs6, hal53]; exact hrr3 i hi
      have hlen6 := red_arrLens_set_ar hlen5 (ar' := ar6)
        (by dsimp only [ar6]; rw [List.length_set])
      have hoth6 := red_oth_mono vs6 vs3 (tags := [.arena, .watch_vec, .watch_stk])
        (by decide) (by decide) (by decide)
        (fun a ha => by
          dsimp only [vs6, vs5, vs4]
          cases a <;> first | exact absurd (by decide) ha | rfl)
        hoth3
      have hcr_mem6 : cr.toNat ∈ arenaClauseRefs ar6 h5.arena_len.toNat := by
        rw [hrefs6, hal53]; exact hcr_mem
      have hcr1_ar' : (BitVec.setWidth 64 cr + 1#64).toNat < vs5.arena.length := by
        rw [hcr1_64]; exact hcr1_ar
      dsimp only [RedMem, h5, h4, FullHdr.set_wusable] at hm5
      sym =>
        fsteps_nogrp
        ftactic =>
          let OomInv : Mem 64 → Prop := fun mo =>
            ∃ ho vso, RedLoop1Inv F_cur h0 hp bn vs0 R ho vso mo
          refine wp_join_state0 (α := Unit) (fun _ mo => OomInv mo) ?_ ?_
          · rintro _ _ mo ⟨ho, vso, ho_eq, hwo, hlo, hao, hndo, hwo_w, hpeo, hrro, hotho, hmo⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic =>
                have ho_oom := red_hdr_set_oom 1#64 ho_eq
                have hlo' := red_arrLens_set_oom (oom' := 1#64) hlo
                exact hQ (ho.set_oom 1#64) vso _
                  ⟨ho_oom, hwo, hlo', hao, hndo, hwo_w, hpeo, hrro, hotho,
                   by dsimp only [RedMem, FullHdr.set_oom]; framecalc⟩
          · intro _ hJoom
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_of_spec _ _ (hWatchPush _ _ _ X ?_)
                have hal5 : h5.arena_len.toNat ≤ h5.arena_cap.toNat := by
                  rw [(red_hdr_cfg h5eq).2.2.2.2.1, (red_hdr_cfg h5eq).2.2.2.1]
                  exact hdb.arena_len_le
                refine ⟨h5, vs6, R, hmv_bd, hac_bd, hwc_bd, hcv_le, hal5, hwl_3,
                  hlen6, hlay5, fun h => absurd h (by decide),
                  fun _ => ⟨viv_bv32_pw_mask_ne_ff l1, hcr_bd.2.2.2.2.2⟩, ?_,
                  fun ok1 wl7 wu7 wv7 ws7 wso7 m7 hpost1 hm7 => ?_⟩
                · simp only [denseEmpFrame, sep_emp]
                  rw [red_arrset_redmem]
                  dsimp only [RedMem, FullHdr.At, h5, h4, vs6, vs5, vs4] at *
                  simp only [FullHdr.set_wusable, har_p3]
                  framecalc
                simp only [denseEmpFrame, sep_emp] at hm7
                let h7 := (h5.set_wlen wl7).set_wusable wu7
                let vs7 := { vs6 with watch_vec := wv7, watch_stk := ws7, wsort := wso7 }
                have h7eq := red_hdr_set_wlen_wu wl7 wu7 h5eq
                have hw7_w := viv_watchesInv_of_push hw6' hpost1
                  (viv_bv32_pw_mask_bit31 l1) hcr_bd.2.2.2.2.1 hcr_mem6
                have hw7 : ModeWatchesInv F_cur h7.cur_vars.toNat h7.arena_len.toNat h7.wlen.toNat
                    h7.dense_mode vs7.arena vs7.watch_vec vs7.watch_stk := by
                  have hdm7 : h7.dense_mode = 0#64 :=
                    (red_hdr_cfg h7eq).2.2.2.2.2.2.2.2.1.trans hdm0
                  have h7cv : h7.cur_vars = h5.cur_vars :=
                    (red_hdr_cfg h7eq).2.2.1.trans (red_hdr_cfg h5eq).2.2.1.symm
                  have h7al : h7.arena_len = h5.arena_len :=
                    (red_hdr_cfg h7eq).2.2.2.2.1.trans (red_hdr_cfg h5eq).2.2.2.2.1.symm
                  have h7wl : h7.wlen = wl7 := by dsimp only [h7]; cases h5; rfl
                  simp only [ModeWatchesInv, hdm7, ↓reduceIte, h7cv, h7al, h7wl]
                  exact hw7_w
                have hwl7 : h7.wlen.toNat ≤ h0.wcap.toNat := by
                  rw [← hwc3]; exact hpost1.1
                have hlen7 := red_arrLens_set_push (wl' := wl7) (wu' := wu7)
                  hlen6 hpost1.2.1 hpost1.2.2.1 hpost1.2.2.2.1
                have hoth7 := red_oth_mono vs7 vs6 (tags := [.watch_vec, .watch_stk, .wsort])
                  (by decide) (by decide) (by decide)
                  (fun a ha => by
                    dsimp only [vs7]
                    cases a <;> first | exact absurd (by decide) ha | rfl)
                  hoth6
                rw [red_arrset_redmem] at hm7
                have hinv7 : RedLoop1Inv F_cur h0 hp bn vs0 R h7 vs7 m7 :=
                  ⟨h7eq, hwl7, hlen7, ha6, hnd6, hw7, hpe6, hrr6, hoth7, hm7⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_call_of_spec _ _ (hWatchPush _ _ _ X ?_)
                      have hlay7 := hpost1.2.2.2.2.1
                      have hwl_7 : h7.wlen.toNat ≤ h7.wcap.toNat := hwc3 ▸ hwl7
                      have hal7 : h7.arena_len.toNat ≤ h7.arena_cap.toNat := by
                        rw [(red_hdr_cfg h7eq).2.2.2.2.1, (red_hdr_cfg h7eq).2.2.2.1]
                        exact hdb.arena_len_le
                      refine ⟨h7, vs7, R, hmv_bd, hac_bd, hwc_bd, hcv_le, hal7, hwl_7,
                        hlen7, hlay7, fun h => absurd h (by decide),
                        fun _ => ⟨viv_bv32_pw_mask_ne_ff l0, hcr_bd.2.2.2.2.2⟩,
                        by
                          simp only [denseEmpFrame, sep_emp, red_arrset_eq]
                          dsimp only [RedMem, FullHdr.At, h7, vs7] at hm7 ⊢
                          framecalc,
                        fun ok2 wl8 wu8 wv8 ws8 wso8 m8 hpost2 hm8 => ?_⟩
                      simp only [denseEmpFrame, sep_emp] at hm8
                      let h8 := (h7.set_wlen wl8).set_wusable wu8
                      let vs8 := { vs7 with watch_vec := wv8, watch_stk := ws8, wsort := wso8 }
                      have h8eq := red_hdr_set_wlen_wu wl8 wu8 h7eq
                      have hw8_w := viv_watchesInv_of_push hw7_w hpost2
                        (viv_bv32_pw_mask_bit31 l0) hcr_bd.2.2.2.2.1 hcr_mem6
                      have hw8 : ModeWatchesInv F_cur h8.cur_vars.toNat h8.arena_len.toNat
                          h8.wlen.toNat h8.dense_mode vs8.arena vs8.watch_vec vs8.watch_stk := by
                        have hdm8 : h8.dense_mode = 0#64 :=
                          (red_hdr_cfg h8eq).2.2.2.2.2.2.2.2.1.trans hdm0
                        have h8cv : h8.cur_vars = h7.cur_vars :=
                          (red_hdr_cfg h8eq).2.2.1.trans (red_hdr_cfg h7eq).2.2.1.symm
                        have h8al : h8.arena_len = h7.arena_len :=
                          (red_hdr_cfg h8eq).2.2.2.2.1.trans (red_hdr_cfg h7eq).2.2.2.2.1.symm
                        have h8wl : h8.wlen = wl8 := by dsimp only [h8]; cases h7; rfl
                        simp only [ModeWatchesInv, hdm8, ↓reduceIte, h8cv, h8al, h8wl]
                        exact hw8_w
                      have hwl8 : h8.wlen.toNat ≤ h0.wcap.toNat := by
                        rw [← hwc3]; exact hpost2.1
                      have hlen8 := red_arrLens_set_push (wl' := wl8) (wu' := wu8) hlen7
                        hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1
                      have hoth8 := red_oth_mono vs8 vs7 (tags := [.watch_vec, .watch_stk, .wsort])
                        (by decide) (by decide) (by decide)
                        (fun a ha => by
                          dsimp only [vs8]
                          cases a <;> first | exact absurd (by decide) ha | rfl)
                        hoth7
                      rw [red_arrset_redmem] at hm8
                      have hinv8 : RedLoop1Inv F_cur h0 hp bn vs0 R h8 vs8 m8 :=
                        ⟨h8eq, hwl8, hlen8, ha6, hnd6, hw8, hpe6, hrr6, hoth8, hm8⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hJdone () m8 ⟨h8, vs8, hinv8⟩
                        · ftactic => exact hJoom () m8 ⟨h8, vs8, hinv8⟩
                  · ftactic => exact hJoom () m7 ⟨h7, vs7, hinv7⟩
    · intro _ hJs2
      sym =>
        fsteps_nogrp <;> ftactic => first
          | exact hJdone () m3 ⟨h3, vs3, hinv3⟩
          | exact hJs2 () m3 rfl
          | rfl
  · intro _ hJs1
    sym =>
      fsteps_nogrp <;> ftactic => first
        | exact hJdone () m3 ⟨h3, vs3, hinv3⟩
        | exact hJs1 () m3 rfl
        | rfl

public abbrev redLoop1Ast (h : FullHdr) (hp bn : BitVec 64)
    (after : Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
    qC64 .ult (.var p.1) (.var bn) fun p1 => Expr.jnz (.var p1.1)
      (qM64 (.var p.1) (.imm 4) fun p2 =>
      qA64 (.var h.red_refs) (.var p2.1) fun p3 => Expr.load i32 (.var p3.1) fun cr =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        qA64 (.var p.1) (.imm 1) fun pn => Expr.jump Js.1 (.var pn.1, ())) Blocks.nil)
        fun Js1 =>
        qZ32 (.var cr) fun p4 => qA64 (.var p4.1) (.imm 3) fun p5 =>
        qA64 (.var hp) (.imm 48) fun p6 => Expr.load i64 (.var p6.1) fun al =>
        qC64 .ule (.var p5.1) (.var al) fun p7 => Expr.jnz (.var p7.1)
          (qZ32 (.var cr) fun p8 => qM64 (.var p8.1) (.imm 4) fun p9 =>
          qA64 (.var h.arena) (.var p9.1) fun pa => Expr.load i32 (.var pa.1) fun hdr =>
          qZ32 (.var cr) fun pb => qA64 (.var pb.1) (.imm 2) fun pc =>
          qM64 (.var pc.1) (.imm 4) fun pd => qA64 (.var h.arena) (.var pd.1) fun pe =>
          Expr.load i32 (.var pe.1) fun sz =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.jump Js1.1 ()) Blocks.nil) fun Js2 =>
          Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                      args := (.var hdr, .imm 524288, ()) } fun pf =>
          qC32 .eq (.var pf.1) (.imm 0) fun pg => Expr.jnz (.var pg.1)
            (qC32 .uge (.var sz) (.imm 3) fun ph => Expr.jnz (.var ph.1)
              (qZ32 (.var sz) fun pi =>
              qC64 .ule (.var pi.1) (.var h.cur_vars) fun pk => Expr.jnz (.var pk.1)
                (qZ32 (.var cr) fun pl => qA64 (.var pl.1) (.imm 3) fun pm =>
                qZ32 (.var sz) fun pn => qA64 (.var pm.1) (.var pn.1) fun po =>
                qA64 (.var hp) (.imm 48) fun pq => Expr.load i64 (.var pq.1) fun al2 =>
                qC64 .ule (.var po.1) (.var al2) fun pr => Expr.jnz (.var pr.1)
                  (qZ32 (.var cr) fun ps => qA64 (.var ps.1) (.imm 3) fun pt =>
                  qM64 (.var pt.1) (.imm 4) fun pu => qA64 (.var h.arena) (.var pu.1) fun pv =>
                  Expr.load i32 (.var pv.1) fun old0 =>
                  qZ32 (.var cr) fun pw => qA64 (.var pw.1) (.imm 4) fun px =>
                  qM64 (.var px.1) (.imm 4) fun py => qA64 (.var h.arena) (.var py.1) fun pz =>
                  Expr.load i32 (.var pz.1) fun old1 =>
                  redCopySortAst h hp cr sz
                    (qZ32 (.var cr) fun r0 => qA64 (.var r0.1) (.imm 3) fun r1 =>
                    qM64 (.var r1.1) (.imm 4) fun r2 => qA64 (.var h.arena) (.var r2.1) fun r3 =>
                    Expr.load i32 (.var r3.1) fun l0 =>
                    qZ32 (.var cr) fun r4 => qA64 (.var r4.1) (.imm 4) fun r5 =>
                    qM64 (.var r5.1) (.imm 4) fun r6 => qA64 (.var h.arena) (.var r6.1) fun r7 =>
                    Expr.load i32 (.var r7.1) fun l1 =>
                    Expr.group (sig := [[i32, i32]]) (fun _Jbw => Blocks.cons (fun plits =>
                      redRewatchAst h hp cr old0 old1 plits.1 plits.2.1 Js2.1) Blocks.nil)
                      fun Jbw => redBestWatchAst h hp cr sz l0 l1 Jbw.1))
                  (Expr.jump Js2.1 ()))
                (Expr.jump Js2.1 ()))
              (Expr.jump Js2.1 ()))
            (Expr.jump Js2.1 ()))
          (Expr.jump Js1.1 ()))
      after) Blocks.nil)
    fun Js => Expr.jump Js.1 (.imm 0, ())

/-- WP soundness for `mode = 10#64` Loop 1 (`copy_sort`, `best_watch`, `rewatch`). -/
public theorem sift_red_loop1_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hSortCounts : Γ.Has "kissat_vivify_sort_by_counts" (vivSortCountsArrSetSpec vivSortSiftArrs))
    (hWatchRank : Γ.Has "kissat_vivify_watch_rank" (vivWatchRankArrSetSpec vivSortSiftArrs))
    (hUnwatch : Γ.Has "kissat_unwatch_large" (unwatchLargeArrSetSpec vivSortSiftArrs))
    (hWatchPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith vivSortSiftArrs denseEmpFrame))
    {F_cur : List (List Nat)} {h0 : FullHdr} {hp bn : BitVec 64}
    {vs0 : ArrVals} {R : Mem 64 → Prop} {m0 : Mem 64} {after : Expr Val Cont []}
    (hdb : DenseHdrBounds h0) (hcb : VivCapBounds h0) (hdm : h0.dense_mode = 0#64)
    (hlen : ArrLensOk h0 vivSortSiftArrs vs0)
    (ha : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena)
    (hnd : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hw : ModeWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat h0.dense_mode
      vs0.arena vs0.watch_vec vs0.watch_stk)
    (hbn_le : bn.toNat ≤ h0.red_cap.toNat)
    (hmem0 : ∀ k < bn.toNat, (vs0.red_refs[k]?.getD 0#32).toNat ∈
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hm0 : (Eq (h0.At hp) ⋆ RedMem h0 vs0 ⋆ R) m0)
    (hQ : ∀ h' vs' m',
      h' = ((h0.set_wlen h'.wlen).set_wusable h'.wusable).set_oom h'.oom →
      h'.wlen.toNat ≤ h0.wcap.toNat →
      ArrLensOk h' vivSortSiftArrs vs' →
      ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
        vs'.arena vs'.watch_vec vs'.watch_stk →
      ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena →
      (∀ k < bn.toNat, (vs'.red_refs[k]?.getD 0#32).toNat ∈
        arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (∀ a, (a ∉ vivSortSiftArrs ∨ a = .values ∨ a = .level) → vs' a = vs0 a) →
      (Eq (h'.At hp) ⋆ ArrSet h' vivSortSiftArrs vs' ⋆ R) m' →
      Q () m')
    (hafter : ∀ h1 vs1 m1,
      h1 = ((h0.set_wlen h1.wlen).set_wusable h1.wusable).set_oom h1.oom →
      h1.wlen.toNat ≤ h0.wcap.toNat →
      ArrLensOk h1 vivSortSiftArrs vs1 →
      ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat vs1.arena →
      ArenaVarsNodup h1.arena_len.toNat vs1.arena →
      ModeWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat h1.dense_mode
        vs1.arena vs1.watch_vec vs1.watch_stk →
      ArenaPermEq h0.arena_len.toNat vs0.arena vs1.arena →
      (∀ k < bn.toNat, (vs1.red_refs[k]?.getD 0#32).toNat ∈
        arenaClauseRefs vs1.arena h1.arena_len.toNat) →
      (∀ a, (a ∉ vivSortSiftArrs ∨ a = .values ∨ a = .level) → vs1 a = vs0 a) →
      (Eq (h1.At hp) ⋆ RedMem h1 vs1 ⋆ R) m1 →
      wp Γ Q X after m1) :
    wp Γ Q X (redLoop1Ast h0 hp bn after) m0 := by
  have hQ' : ∀ h' vs' m', RedLoop1Inv F_cur h0 hp bn vs0 R h' vs' m' → Q () m' := by
    rintro h' vs' m' ⟨heq, hwl, hl, ha', hnd', hw', hpe', hrr', hoth', hm'⟩
    rw [← red_arrset_redmem] at hm'
    exact hQ h' vs' m' heq hwl hl ha' hnd' hw' hpe' hrr' hoth' hm'
  have h0eq : h0 = ((h0.set_wlen h0.wlen).set_wusable h0.wusable).set_oom h0.oom := by
    cases h0; rfl
  let Loop1St := BitVec 64 × FullHdr × ArrVals
  let Inv1 : Loop1St → Mem 64 → Prop := fun (bi, hi, vsi) mi =>
    bi.toNat ≤ bn.toNat ∧ RedLoop1Inv F_cur h0 hp bn vs0 R hi vsi mi
  refine wp_while_state1 (α := Loop1St) (fun s => (s.1 : Val i64)) (fun s => bn.toNat - s.1.toNat)
    Inv1 ?_ ?_
  · intro _ hL
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hL (0#64, h0, vs0) m0
          ⟨Nat.zero_le _, h0eq, hdb.wlen_le, hlen, ha, hnd, hw,
           ⟨rfl, fun _ _ => ⟨rfl, rfl, .refl _⟩⟩, hmem0, fun _ _ => rfl, hm0⟩
  · rintro _ ⟨bi, hi, vsi⟩ mi ⟨hbi_le, hinv_i⟩ hL
    rw [Blocks.get_here]; dsimp only
    obtain ⟨hieq, hwli, hleni, hai, hndi, hwi, hpei, hrri, hothi, hmi⟩ := hinv_i
    obtain ⟨_, hmvi, hcvi, haci, hali, hwci, hrci, _, _, har_i, _, htm_i, hrr_i⟩ := red_hdr_cfg hieq
    have hrc_bd : hi.red_cap.toNat < 2 * dimacsBound := hrci ▸ hcb.red_cap_lt
    have hac_bd : hi.arena_cap.toNat < 2 * dimacsBound := haci ▸ hdb.arena_cap_lt
    have hari_len : vsi.arena.length = hi.arena_cap.toNat := hleni .arena (by decide)
    have hrri_len : vsi.red_refs.length = hi.red_cap.toNat := hleni .red_refs (by decide)
    have hal_le : hi.arena_len.toNat ≤ vsi.arena.length := by
      rw [hari_len, hali, haci]; exact hdb.arena_len_le
    simp only [← har_i, ← hrr_i]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hbi_lt : bi.toNat < bn.toNat := by grind (instances := 0)
          have hbi_rr : bi.toNat < vsi.red_refs.length := by rw [hrci] at hrri_len; omega
          have hcr_mem : (vsi.red_refs[bi.toNat]'hbi_rr).toNat ∈
              arenaClauseRefs vsi.arena hi.arena_len.toNat := by
            have hk := hrri bi.toNat hbi_lt
            rwa [List.getElem?_eq_getElem hbi_rr, Option.getD_some] at hk
          have hcr_bd := viv_sort_cref_bounds hai hal_le
            (by rw [hali, haci] at *; have := hdb.arena_len_le; have := hdb.arena_cap_lt; omega)
            hcr_mem
          have hbi1 : (bi + 1#64).toNat = bi.toNat + 1 := by
            unfold dimacsBound at hrc_bd; grind (instances := 0)
          let cr := vsi.red_refs[bi.toNat]'hbi_rr
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state0 (α := Unit) (fun _ mj =>
                ∃ hj vsj, RedLoop1Inv F_cur h0 hp bn vs0 R hj vsj mj) ?_ ?_
              · rintro _ _ mj ⟨hj, vsj, hinv_j⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hL (bi + 1#64, hj, vsj) mj (by dsimp only; rw [hbi1]; omega)
                      ⟨by rw [hbi1]; omega, hinv_j⟩
              · intro _ hJskip1
                have hskip1 : _ := hJskip1 () mi ⟨hi, vsi,
                  ⟨hieq, hwli, hleni, hai, hndi, hwi, hpei, hrri, hothi, hmi⟩⟩
                have hcr3_64 : (BitVec.setWidth 64 cr + 3#64).toNat = cr.toNat + 3 := by
                  unfold dimacsBound at hac_bd; grind (instances := 0)
                have hcr3_le : cr.toNat + 3 ≤ hi.arena_len.toNat := hcr_bd.1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join_state0 (α := Unit) (fun _ mj =>
                        ∃ hj vsj, RedLoop1Inv F_cur h0 hp bn vs0 R hj vsj mj) ?_ ?_
                      · rintro _ _ mj hmj
                        rw [Blocks.get_here, wp_jump]; exact hJskip1 () mj hmj
                      · intro _ hJskip2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hhdr_ng : ((vsi.arena[cr.toNat]'(by omega)) &&&
                                  0x00080000#32) = 0#32 := by assumption
                              have hng : arenaClauseGarb vsi.arena cr.toNat = false := by
                                unfold arenaClauseGarb arenaHdr
                                rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hhdr_ng]
                                decide
                              let sz := vsi.arena[cr.toNat + 2]'(by omega)
                              have hsz_eq : arenaClauseSize vsi.arena cr.toNat = sz.toNat := by
                                unfold arenaClauseSize
                                rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                              have hsz_ge3 : 3 ≤ sz.toNat := by grind (instances := 0)
                              have hsz_le_cv : sz.toNat ≤ hi.cur_vars.toNat := by
                                have hcv_m : vsi.arena[vsi.red_refs[bi.toNat].toNat + 2].toNat %
                                    2 ^ 64 ≤ h0.cur_vars.toNat := by assumption
                                have hsz_lt64 : sz.toNat < 2 ^ 64 := by omega
                                dsimp only [sz, cr] at hsz_lt64 ⊢
                                rw [Nat.mod_eq_of_lt hsz_lt64] at hcv_m
                                rw [hcvi]; exact hcv_m
                              have hsz_le_mx : sz.toNat ≤ h0.max_vars.toNat := by
                                rw [hcvi] at hsz_le_cv; have := hdb.cur_vars_le; omega
                              have hcr_end : cr.toNat + 3 + sz.toNat ≤ vsi.arena.length := by
                                have h1 := hcr_bd.2.1; dsimp only [sz, cr]; omega
                              have hcr3_ar : cr.toNat + 3 < vsi.arena.length := by omega
                              have hcr4_ar : cr.toNat + 4 < vsi.arena.length := by omega
                              have hcr4_64 :
                                  (BitVec.setWidth 64 cr + 4#64).toNat = cr.toNat + 4 := by
                                unfold dimacsBound at hac_bd; grind (instances := 0)
                              let old0 := vsi.arena[cr.toNat + 3]'hcr3_ar
                              let old1 := vsi.arena[cr.toNat + 4]'hcr4_ar
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  simp only [har_i]
                                  refine red_copy_sort_wp hSortCounts hdb
                                    ⟨hieq, hwli, hleni, hai, hndi, hwi, hpei, hrri, hothi, hmi⟩
                                    hcr_mem hng hsz_eq hsz_ge3 hsz_le_mx hcr_end
                                    fun vs2 m2 hinv2 hng2 hsz2 har2 hcr2 => ?_
                                  have hm2 := hinv2.2.2.2.2.2.2.2.2.2
                                  have hcr3_2 : cr.toNat + 3 < vs2.arena.length := by omega
                                  have hcr4_2 : cr.toNat + 4 < vs2.arena.length := by omega
                                  have hl0_lt := red_lit_lt hinv2.2.2.2.1 hcr2 hng2 (j := 0)
                                    (by rw [hsz2]; dsimp only [sz, cr] at hsz_ge3; omega) hcr3_2
                                  have hl1_lt := red_lit_lt hinv2.2.2.2.1 hcr2 hng2 (j := 1)
                                    (by rw [hsz2]; dsimp only [sz, cr] at hsz_ge3; omega) hcr4_2
                                  simp only [← har_i]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      simp only [har_i]
                                      refine wp_join_state (ts := [i32, i32])
                                        (α := BitVec 32 × BitVec 32 × ArrVals)
                                        (fun s => (s.1, s.2.1, ()))
                                        (fun (l0', l1', vs3) m3 =>
                                          RedLoop1Inv F_cur h0 hp bn vs0 R hi vs3 m3 ∧
                                          cr.toNat ∈ arenaClauseRefs vs3.arena hi.arena_len.toNat)
                                        ?_ ?_
                                      · rintro _ ⟨l0', l1', vs3⟩ m3 ⟨hinv3, hcr3⟩
                                        rw [Blocks.get_here]; dsimp only
                                        exact red_rewatch_wp hUnwatch hWatchPush hdb hdm hinv3 hcr3
                                          (fun h4 vs4 m4 hinv4 =>
                                            hJskip2 () m4 ⟨h4, vs4, hinv4⟩) hQ'
                                      · intro _ hJbw
                                        refine red_best_watch_wp hWatchRank hdb hinv2 hcr2 hng2
                                          hsz2 hsz_ge3 (by omega)
                                          (by simpa [hcr3_64] using hl0_lt)
                                          (by simpa [hcr4_64] using hl1_lt)
                                          fun l0' l1' vs3 m3 hinv3 _ _ _ hcr3 _ _ =>
                                            hJbw (l0', l1', vs3) m3 ⟨hinv3, hcr3⟩
                          all_goals ftactic => exact hJskip2 () mi ⟨hi, vsi,
                              ⟨hieq, hwli, hleni, hai, hndi, hwi, hpei, hrri, hothi, hmi⟩⟩
                  all_goals ftactic => exact hskip1
      · ftactic =>
          exact hafter hi vsi mi hieq hwli hleni hai hndi hwi hpei hrri hothi hmi
