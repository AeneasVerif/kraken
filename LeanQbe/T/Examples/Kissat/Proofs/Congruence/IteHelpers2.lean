module

public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_copy_condbin
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_condeq
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_merge_condeq
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_ites
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Congruence

public theorem ite_hdr_set_noop (h : FullHdr) :
    ((h.set_wlen h.wlen).set_wusable h.wusable).set_oom h.oom = h := by
  cases h
  rfl

public theorem ite_hdr_cfgEq_set (h : FullHdr) (wl wu om : BitVec 64) :
    h.CfgEq (((h.set_wlen wl).set_wusable wu).set_oom om) :=
  rfl

public theorem ite_hdr_set_push (h : FullHdr) (wl1 wu1 om1 wl2 wu2 : BitVec 64) :
    pushWatchHdr (((h.set_wlen wl1).set_wusable wu1).set_oom om1) wl2 wu2 =
      ((h.set_wlen wl2).set_wusable wu2).set_oom om1 :=
  rfl

private theorem ite_hdr_set_oom (h : FullHdr) (wl wu om1 om2 : BitVec 64) :
    (((h.set_wlen wl).set_wusable wu).set_oom om1).set_oom om2 =
      ((h.set_wlen wl).set_wusable wu).set_oom om2 :=
  rfl

public theorem ite_hdr_set_wusable (h : FullHdr) (wl wu1 om wu2 : BitVec 64) :
    (((h.set_wlen wl).set_wusable wu1).set_oom om).set_wusable wu2 =
      ((h.set_wlen wl).set_wusable wu2).set_oom om :=
  rfl

public theorem ite_watchHdrBounds_of_dense {h : FullHdr} (hd : DenseHdrBounds h) :
    WatchHdrBounds h :=
  ⟨hd.max_vars_lt, hd.wcap_lt, hd.cur_vars_le, hd.wlen_le⟩

public theorem ite_denseHdrBounds_of_push {h : FullHdr} {wl wu : BitVec 64}
    (hd : DenseHdrBounds h) (hw : WatchHdrBounds (pushWatchHdr h wl wu)) :
    DenseHdrBounds (pushWatchHdr h wl wu) :=
  ⟨hw.max_vars_lt, hd.arena_cap_lt, hw.wcap_lt, hw.cur_vars_le, hd.arena_len_le, hw.wlen_le,
    hd.trail_end_le, hd.propagated_le⟩

public theorem ite_denseHdrBounds_set_oom {h : FullHdr} (om : BitVec 64)
    (hd : DenseHdrBounds h) : DenseHdrBounds (h.set_oom om) :=
  ⟨hd.max_vars_lt, hd.arena_cap_lt, hd.wcap_lt, hd.cur_vars_le, hd.arena_len_le, hd.wlen_le,
    hd.trail_end_le, hd.propagated_le⟩

private theorem ite_denseHdrBounds_set_wusable {h : FullHdr} (wu : BitVec 64)
    (hd : DenseHdrBounds h) : DenseHdrBounds (h.set_wusable wu) :=
  ⟨hd.max_vars_lt, hd.arena_cap_lt, hd.wcap_lt, hd.cur_vars_le, hd.arena_len_le, hd.wlen_le,
    hd.trail_end_le, hd.propagated_le⟩

public theorem ite_congCapBounds_set {h : FullHdr} (wl wu om : BitVec 64)
    (hc : CongCapBounds h) : CongCapBounds (((h.set_wlen wl).set_wusable wu).set_oom om) :=
  ⟨hc.scratch_cap_lt, hc.red_cap_lt⟩

public theorem ite_dimacs_bounds {h : FullHdr}
    (hd : DenseHdrBounds h) (hc : CongCapBounds h) :
    h.max_vars.toNat < 2 ^ 29 ∧
      h.cur_vars.toNat < 2 ^ 29 ∧
      2 * h.cur_vars.toNat < 2 ^ 30 ∧
      2 * h.max_vars.toNat < 2 ^ 30 ∧
      4 * h.max_vars.toNat < 2 ^ 31 ∧
      h.arena_cap.toNat < 2 ^ 29 ∧
      h.wcap.toNat < 2 ^ 29 ∧
      h.scratch_cap.toNat < 2 ^ 28 := by
  have hdb : Ref.dimacsBound = 268435456 := rfl
  have hm := hd.max_vars_lt
  have hcv := hd.cur_vars_le
  have ha := hd.arena_cap_lt
  have hw := hd.wcap_lt
  have hs := hc.scratch_cap_lt
  rw [hdb] at hm ha hw hs
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

public theorem ite_arrLensOk_gets {h : FullHdr} {vs : ArrVals}
    (hl : ArrLensOk h congExtractItesArrs vs) :
    vs.flags.length = h.max_vars.toNat ∧
      vs.values.length = 2 * h.max_vars.toNat ∧
      vs.arena.length = h.arena_cap.toNat ∧
      vs.scratch_buf.length = h.scratch_cap.toNat ∧
      vs.tarjan_reach.length = 2 * h.max_vars.toNat ∧
      vs.watch_vec.length = 4 * h.max_vars.toNat ∧
      vs.watch_stk.length = h.wcap.toNat ∧
      vs.wsort.length = 2 * h.max_vars.toNat ∧
      vs.work_stk1.length = 2 * h.max_vars.toNat ∧
      vs.work_stk2.length = 2 * h.max_vars.toNat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hl .flags (by simp [congExtractItesArrs])
  · exact hl .values (by simp [congExtractItesArrs])
  · exact hl .arena (by simp [congExtractItesArrs])
  · exact hl .scratch_buf (by simp [congExtractItesArrs])
  · exact hl .tarjan_reach (by simp [congExtractItesArrs])
  · exact hl .watch_vec (by simp [congExtractItesArrs])
  · exact hl .watch_stk (by simp [congExtractItesArrs])
  · exact hl .wsort (by simp [congExtractItesArrs])
  · exact hl .work_stk1 (by simp [congExtractItesArrs])
  · exact hl .work_stk2 (by simp [congExtractItesArrs])

public theorem ite_arrLensOk_set_push {h : FullHdr} {vs : ArrVals}
    {wl wu : BitVec 64} {wv ws wr : List (BitVec 32)}
    (hl : ArrLensOk h congExtractItesArrs vs)
    (hp : ArrLensOk (pushWatchHdr h wl wu) watchPushArrs
      (((vs.set .watch_vec wv).set .watch_stk ws).set .wsort wr)) :
    ArrLensOk (pushWatchHdr h wl wu) congExtractItesArrs
      (((vs.set .watch_vec wv).set .watch_stk ws).set .wsort wr) := by
  refine cg_arrLensOk_merge (wt_pushWatchHdr_cfgEq h wl wu) hl hp ?_
  intro a ha
  have h1 : a ≠ .watch_vec := fun he => ha (by subst he; simp [watchPushArrs])
  have h2 : a ≠ .watch_stk := fun he => ha (by subst he; simp [watchPushArrs])
  have h3 : a ≠ .wsort := fun he => ha (by subst he; simp [watchPushArrs])
  cases a <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl h3
    | rfl

private theorem ite_arrLensOk_rebuild {h : FullHdr}
    {fl : List (BitVec 32)} {va : List (BitVec 8)}
    {ar sc tr wv ws wr wk1 wk2 : List (BitVec 32)}
    (hfl : fl.length = h.max_vars.toNat)
    (hva : va.length = 2 * h.max_vars.toNat)
    (har : ar.length = h.arena_cap.toNat)
    (hsc : sc.length = h.scratch_cap.toNat)
    (htr : tr.length = 2 * h.max_vars.toNat)
    (hwv : wv.length = 4 * h.max_vars.toNat)
    (hws : ws.length = h.wcap.toNat)
    (hwr : wr.length = 2 * h.max_vars.toNat)
    (hk1 : wk1.length = 2 * h.max_vars.toNat)
    (hk2 : wk2.length = 2 * h.max_vars.toNat)
    (vs0 : ArrVals) :
    let vs :=
      ((((((((((vs0.set .flags fl).set .values va).set .arena ar).set
        .scratch_buf sc).set .tarjan_reach tr).set .watch_vec wv).set
          .watch_stk ws).set .wsort wr).set .work_stk1 wk1).set
            .work_stk2 wk2)
    ArrLensOk h congExtractItesArrs vs := by
  intro vs a ha
  cases a <;> simp [congExtractItesArrs] at ha <;>
    first
      | exact hfl
      | exact hva
      | exact har
      | exact hsc
      | exact htr
      | exact hwv
      | exact hws
      | exact hwr
      | exact hk1
      | exact hk2

public theorem ite_arrSet_unfold (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractItesArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        array (t := i32) h.work_stk2 vs.work_stk2) := by
  simp only [ArrSet, congExtractItesArrs, List.map, ArrSet.sepL, arrset_simp,
    Std.ExtHashMap.sep_emp]
  sep_perm

private theorem ite_arrSet_watchPush_unfold (h : FullHdr) (vs : ArrVals) :
    ArrSet h watchPushArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.wsort vs.wsort) := by
  simp only [ArrSet, watchPushArrs, List.map, ArrSet.sepL, arrset_simp,
    Std.ExtHashMap.sep_emp]
  sep_perm

private theorem ite_arrSet_copyCondbin_unfold (h : FullHdr) (vs : ArrVals) :
    ArrSet h congCopyCondbinArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values) := by
  simp only [ArrSet, congCopyCondbinArrs, List.map, ArrSet.sepL, arrset_simp,
    Std.ExtHashMap.sep_emp]
  sep_perm

public theorem ite_arrSet_push_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractItesArrs vs =
      (ArrSet h watchPushArrs vs ⋆
        (array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
          array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
          array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
          array (t := i32) h.work_stk1 vs.work_stk1 ⋆
          array (t := i32) h.work_stk2 vs.work_stk2)) := by
  rw [ite_arrSet_unfold, ite_arrSet_watchPush_unfold]
  sep_perm

private theorem ite_arrSet_copyCondbin_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractItesArrs vs =
      (ArrSet h congCopyCondbinArrs vs ⋆
        (array (t := i32) h.wsort vs.wsort ⋆
          array (t := i32) h.work_stk1 vs.work_stk1 ⋆
          array (t := i32) h.work_stk2 vs.work_stk2 ⋆
          array (t := i32) h.scratch_buf vs.scratch_buf ⋆
          array (t := i32) h.flags vs.flags ⋆
          array (t := i32) h.tarjan_reach vs.tarjan_reach)) := by
  rw [ite_arrSet_unfold, ite_arrSet_copyCondbin_unfold]
  sep_perm

@[expose] public def CandListOk (ar : List (BitVec 32)) (alen : Nat)
    (scr : List (BitVec 32)) (g_cap n : Nat) : Prop :=
  ∀ i, i < n → ∃ cr, scr[g_cap + i]? = some cr ∧
    cr.toNat ∈ arenaClauseRefs ar alen ∧ arenaClauseGarb ar cr.toNat = false

public theorem candListOk_zero (ar : List (BitVec 32)) (alen : Nat)
    (scr : List (BitVec 32)) (g_cap : Nat) :
    CandListOk ar alen scr g_cap 0 := by
  intro i hi
  omega

public theorem candListOk_push {ar : List (BitVec 32)} {alen : Nat}
    {scr : List (BitVec 32)} {g_cap n : Nat} {cr : BitVec 32}
    (hc : CandListOk ar alen scr g_cap n)
    (hbd : g_cap + n < scr.length)
    (href : cr.toNat ∈ arenaClauseRefs ar alen)
    (hng : arenaClauseGarb ar cr.toNat = false) :
    CandListOk ar alen (scr.set (g_cap + n) cr) g_cap (n + 1) := by
  intro i hi
  by_cases hlt : i < n
  · rcases hc i hlt with ⟨c, hget, hrm, hgb⟩
    refine ⟨c, ?_, hrm, hgb⟩
    have hne : g_cap + n ≠ g_cap + i := by omega
    rw [List.getElem?_set_ne hne]
    exact hget
  · have heq : i = n := by omega
    subst heq
    refine ⟨cr, ?_, href, hng⟩
    rw [List.getElem?_set_self hbd]

public theorem congGateSeqOk_set_ge {maxA : Nat} {F_cur : List (List Nat)}
    {cv g_len idx : Nat} {scr : List (BitVec 32)} {val : BitVec 32}
    (hseq : CongGateSeqOk maxA F_cur cv scr g_len 0)
    (hge : g_len ≤ idx) :
    CongGateSeqOk maxA F_cur cv (scr.set idx val) g_len 0 := by
  refine congGateSeqOk_frame_slice ?_ hseq
  intro j _ hjlt
  have hne : idx ≠ j := by omega
  exact List.getElem?_set_ne hne

public theorem ite_arena_ref_facts {F_cur : List (List Nat)} {cv alen : Nat}
    {ar : List (BitVec 32)} {cr : BitVec 32}
    (har : ArenaClausesInv F_cur cv alen ar)
    (hal : alen ≤ ar.length)
    (hlt29 : ar.length < 2 ^ 29)
    (hmem : cr.toNat ∈ arenaClauseRefs ar alen)
    (hng : arenaClauseGarb ar cr.toNat = false) :
    cr.toNat + 3 ≤ alen ∧
      3 ≤ arenaClauseSize ar cr.toNat ∧
      cr.toNat + 3 + arenaClauseSize ar cr.toNat ≤ alen ∧
      cr.toNat + 3 + arenaClauseSize ar cr.toNat ≤ ar.length ∧
      cr.toNat < 2 ^ 31 ∧
      cr ≠ 4294967295#32 ∧
      (ar[cr.toNat + 2]?.getD 0#32).toNat = arenaClauseSize ar cr.toNat ∧
      arenaClauseSize ar cr.toNat < 2 ^ 31 ∧
      (ar[cr.toNat + 2]?.getD 0#32) &&& 2147483647#32 = ar[cr.toNat + 2]?.getD 0#32 ∧
      (ar[cr.toNat + 2]?.getD 0#32) &&& 2147483648#32 = 0#32 ∧
      ar[cr.toNat + 2]?.getD 0#32 ≠ 4294967295#32 ∧
      ∀ k, k < arenaClauseSize ar cr.toNat → (ar[cr.toNat + 3 + k]?.getD 0#32).toNat < 2 * cv := by
  rcases har.refs_wf cr.toNat hmem with ⟨h3, hge3, hnext, hle, _⟩
  have hend : cr.toNat + 3 + arenaClauseSize ar cr.toNat ≤ alen := Nat.le_trans hnext hle
  have hend_ar : cr.toNat + 3 + arenaClauseSize ar cr.toNat ≤ ar.length := Nat.le_trans hend hal
  have hcr31 : cr.toNat < 2 ^ 31 := by omega
  have hcr_ne : cr ≠ 4294967295#32 := wt_bv32_ne_sent_of_lt hcr31
  have hsz_lt : arenaClauseSize ar cr.toNat < 2 ^ 31 := by
    have : arenaClauseSize ar cr.toNat ≤ ar.length := by omega
    omega
  have hsz_bv_lt : (ar[cr.toNat + 2]?.getD 0#32).toNat < 2 ^ 31 := by
    simpa [arenaClauseSize] using hsz_lt
  have hmask : (ar[cr.toNat + 2]?.getD 0#32) &&& 2147483647#32 = ar[cr.toNat + 2]?.getD 0#32 :=
    wt_bv32_mask_7fffffff hsz_bv_lt
  have htop : (ar[cr.toNat + 2]?.getD 0#32) &&& 2147483648#32 = 0#32 := by
    rw [← hmask]
    exact (wt_bv32_mask_7fffffff_basic (ar[cr.toNat + 2]?.getD 0#32)).1
  have hsz_ne : ar[cr.toNat + 2]?.getD 0#32 ≠ 4294967295#32 :=
    wt_bv32_ne_sent_of_lt hsz_bv_lt
  refine ⟨h3, hge3, hend, hend_ar, hcr31, hcr_ne, rfl, hsz_lt, hmask, htop, hsz_ne, ?_⟩
  intro k hk
  have hmemL : (ar[cr.toNat + 3 + k]?.getD 0#32).toNat ∈ arenaClauseLits ar cr.toNat :=
    (arenaClauseLits_mem_iff hend_ar).2 ⟨k, hk, rfl⟩
  exact har.lits_lt cr.toNat hmem hng _ hmemL

public theorem ite_denseWatchesInv_push_true {F_cur : List (List Nat)}
    {cv alen wl wl' : Nat} {ar wvec wvec' wstk wstk' : List (BitVec 32)}
    {lit w0 cr32 : BitVec 32}
    (hd : DenseWatchesInv F_cur cv alen wl ar wvec wstk)
    (hlay : WatchStackLayout cv wl' wvec' wstk')
    (hoth : ∀ l, l < 2 * cv → l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
        ∀ k, k < watchSize wvec l →
          wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hlt : lit.toNat < 2 * cv)
    (hsz : watchSize wvec' lit.toNat = watchSize wvec lit.toNat + 2)
    (hpref : ∀ k, k < watchSize wvec lit.toNat →
      wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?)
    (hw0 : wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0)
    (hw1 : wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat + 1]? = some cr32)
    (hfl : w0 &&& 2147483648#32 = 0#32)
    (hge3 : 3 ≤ w0.toNat)
    (hcr31 : cr32.toNat < 2 ^ 31)
    (hmem : cr32.toNat ∈ arenaClauseRefs ar alen) :
    DenseWatchesInv F_cur cv alen wl' ar wvec' wstk' := by
  refine ⟨hlay, ?_⟩
  intro l hl
  by_cases heq : l = lit.toNat
  · subst heq
    rw [hsz]
    exact denseWatchSliceOk_append_occ hpref (hd.slices lit.toNat hlt) hw0 hw1 hfl hge3 hcr31 hmem
  · rcases hoth l hl heq with ⟨hsz_eq, hslice⟩
    rw [hsz_eq]
    exact Dense.denseWatchSliceOk_relocate hslice (hd.slices l hl)

public theorem ite_denseWatchesInv_push_false {F_cur : List (List Nat)}
    {cv alen wl wl' : Nat} {ar wvec wvec' wstk wstk' : List (BitVec 32)}
    {lit : BitVec 32}
    (hd : DenseWatchesInv F_cur cv alen wl ar wvec wstk)
    (hlay : WatchStackLayout cv wl' wvec' wstk')
    (hoth : ∀ l, l < 2 * cv → l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
        ∀ k, k < watchSize wvec l →
          wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsame : lit.toNat < 2 * cv →
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
        ∀ k, k < watchSize wvec lit.toNat →
          wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) :
    DenseWatchesInv F_cur cv alen wl' ar wvec' wstk' := by
  refine ⟨hlay, ?_⟩
  intro l hl
  by_cases heq : l = lit.toNat
  · subst heq
    rcases hsame hl with ⟨hsz_eq, hslice⟩
    rw [hsz_eq]
    exact Dense.denseWatchSliceOk_relocate hslice (hd.slices lit.toNat hl)
  · rcases hoth l hl heq with ⟨hsz_eq, hslice⟩
    rw [hsz_eq]
    exact Dense.denseWatchSliceOk_relocate hslice (hd.slices l hl)

public theorem ite_bv32_even_or1_lt {v cv : Nat} (hv : v < cv) (hcv : 2 * cv < 2 ^ 30) :
    let l0 : BitVec 32 := ((BitVec.ofNat 64 v) <<< 1).truncate 32
    let l1 : BitVec 32 := l0 ||| 1#32
    l0.toNat = 2 * v ∧
      l1.toNat = 2 * v + 1 ∧
      l0.toNat < 2 * cv ∧
      l1.toNat < 2 * cv ∧
      Ref.litNeg l0.toNat = l1.toNat ∧
      Ref.litNeg l1.toNat = l0.toNat := by
  intro l0 l1
  have hl0 : l0 = BitVec.ofNat 32 (2 * v) := by
    apply BitVec.eq_of_toNat_eq
    simp [l0, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hl0n : l0.toNat = 2 * v := by
    rw [hl0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl1 : l1 = BitVec.ofNat 32 (2 * v + 1) := by
    dsimp only [l1]
    rw [hl0]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ofNat]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      simp only [Nat.testBit_succ, Nat.add_comm]
      have hdiv : (1 + 2 * v) / 2 = v := by omega
      have hdiv2 : (2 * v) / 2 = v := by omega
      simp [hdiv, hdiv2]
  have hl1n : l1.toNat = 2 * v + 1 := by
    rw [hl1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hneg0 : Ref.litNeg l0.toNat = l1.toNat := by
    have hx := cg_bv32_xor1_eq_litNeg l0
    have hl0x : l0 ^^^ 1#32 = BitVec.ofNat 32 (2 * v + 1) := by
      rw [hl0]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
        simp only [Nat.testBit_succ]
        have hdiv : (2 * v + 1) / 2 = v := by omega
        have hdiv2 : (2 * v) / 2 = v := by omega
        have hone : 1 / 2 = 0 := by omega
        simp [hdiv, hdiv2, hone]
    rw [← hx, hl0x, hl1n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hneg1 : Ref.litNeg l1.toNat = l0.toNat := by
    rw [← hneg0]
    exact litNeg_invol l0.toNat
  refine ⟨hl0n, hl1n, by omega, by omega, hneg0, hneg1⟩

public theorem denseWatchSliceOk_append_bin {F : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 : BitVec 32}
    (hw : ∀ j, j < rem → wstk'[p' + j]? = wstk[p + j]?)
    (h : DenseWatchSliceOk F cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0)
    (hbin : w0 &&& 2147483648#32 ≠ 0#32)
    (hne : w0 ≠ 4294967295#32)
    (hlt : (w0 &&& 2147483647#32).toNat < 2 * cv)
    (hent : (Ref.cnfOfClauses F).EntailsClause
      (Ref.cnfClause [lit, (w0 &&& 2147483647#32).toNat])) :
    DenseWatchSliceOk F cv al ar wstk' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty =>
    exact DenseWatchSliceOk.bin hw0 hbin hne hlt hent DenseWatchSliceOk.empty
  | @bin p rem w hp hf hn hlt_w hent_w _ ih =>
    refine DenseWatchSliceOk.bin (Eq.trans (hw 0 (by omega)) hp) hf hn hlt_w hent_w ?_
    refine ih (fun j hj => ?_) ?_
    · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hw (j + 1) (by omega)
    · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hw0
  | @occ p rem w cr hp1 hp2 hf2 hge2 hlt2 hcr2 _ ih =>
    refine DenseWatchSliceOk.occ
      (Eq.trans (hw 0 (by omega)) hp1)
      (Eq.trans (hw 1 (by omega)) hp2)
      hf2 hge2 hlt2 hcr2 ?_
    refine ih (fun j hj => ?_) ?_
    · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hw (j + 2) (by omega)
    · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hw0

public theorem ite_denseWatchesInv_shrink_slice {F_cur : List (List Nat)} {cv alen wlen l nsz : Nat}
    {ar wvec wstk wstk_mid wstk_end : List (BitVec 32)}
    (hd : DenseWatchesInv F_cur cv alen wlen ar wvec wstk)
    (hl : l < 2 * cv)
    (h2l1 : 2 * l + 1 < wvec.length)
    (hnsz : nsz ≤ watchSize wvec l)
    (hnsz32 : nsz < 2 ^ 32)
    (hmid : DenseWatchSliceOk F_cur cv alen ar wstk_mid l (watchOff wvec l) nsz)
    (hpref : ∀ idx, idx < nsz →
      wstk_end[watchOff wvec l + idx]? = wstk_mid[watchOff wvec l + idx]?)
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk_end[idx]? = wstk[idx]?) :
    DenseWatchesInv F_cur cv alen wlen ar
      (wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)) wstk_end := by
  have hend_slice : DenseWatchSliceOk F_cur cv alen ar wstk_end l (watchOff wvec l) nsz :=
    Dense.denseWatchSliceOk_relocate hpref hmid
  have hlay : WatchStackLayout cv wlen (wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)) wstk_end := by
    refine watchStackLayout_shrink_slice hd.layout hl h2l1 hnsz hnsz32 hout ?_
    intro idx hidx
    exact denseWatchSliceOk_ne_sentinel hend_slice idx hidx
  refine ⟨hlay, ?_⟩
  intro j hj
  by_cases heq : j = l
  · subst heq
    rw [watchOff_set_size_self, watchSize_set_size_self h2l1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hnsz32]
    exact hend_slice
  · rw [watchOff_set_size_other heq, watchSize_set_size_other heq]
    by_cases hszj : watchSize wvec j = 0
    · rw [hszj]
      exact DenseWatchSliceOk.empty
    · have hposj : 0 < watchSize wvec j := Nat.pos_of_ne_zero hszj
      by_cases hszl : watchSize wvec l = 0
      · refine Dense.denseWatchSliceOk_relocate ?_ (hd.slices j hj)
        intro k _
        apply hout
        omega
      · have hposl : 0 < watchSize wvec l := Nat.pos_of_ne_zero hszl
        have hdisj := hd.layout.disjoint l j hl hj (Ne.symm heq) hposl hposj
        refine Dense.denseWatchSliceOk_relocate ?_ (hd.slices j hj)
        intro k hk
        apply hout
        rcases hdisj with hlj | hjl
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)

public theorem ite_arena_not_garb_of_mask {ar : List (BitVec 32)} {cr : Nat}
    (hm : (ar[cr]?.getD 0#32) &&& (524288#32 ||| 4194304#32) = 0#32) :
    arenaClauseGarb ar cr = false := by
  have h524 : (ar[cr]?.getD 0#32) &&& 524288#32 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hmi := congrArg (fun x : BitVec 32 => x.getLsbD i) hm
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hmi ⊢
    by_cases h19 : (524288#32).getLsbD i = true
    · simp [h19] at hmi ⊢
      exact hmi
    · simp [h19]
  simp [arenaClauseGarb, arenaHdr, h524]

public theorem ite_modeWatchesInv_of_dense {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hdm : dm ≠ 0#64) (hm : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) :
    DenseWatchesInv F_cur cv al wl ar wvec wstk := by
  simpa [ModeWatchesInv, hdm] using hm

public theorem ite_denseWatchesInv_to_mode {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hdm : dm ≠ 0#64) (hd : DenseWatchesInv F_cur cv al wl ar wvec wstk) :
    ModeWatchesInv F_cur cv al wl dm ar wvec wstk := by
  simpa [ModeWatchesInv, hdm] using hd

public theorem ite_push_rest_congr {h h' : FullHdr} (hc : h.CfgEq h') (vs : ArrVals) :
    (array (t := i32) h'.flags vs.flags ⋆ array (t := i8) h'.values vs.values ⋆
      array (t := i32) h'.arena vs.arena ⋆ array (t := i32) h'.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h'.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h'.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h'.work_stk2 vs.work_stk2) =
    (array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.work_stk2 vs.work_stk2) := by
  have h1 : h'.flags = h.flags := congrArg FullHdrCfg.flags hc
  have h2 : h'.values = h.values := congrArg FullHdrCfg.values hc
  have h3 : h'.arena = h.arena := congrArg FullHdrCfg.arena hc
  have h4 : h'.scratch_buf = h.scratch_buf := congrArg FullHdrCfg.scratch_buf hc
  have h5 : h'.tarjan_reach = h.tarjan_reach := congrArg FullHdrCfg.tarjan_reach hc
  have h6 : h'.work_stk1 = h.work_stk1 := congrArg FullHdrCfg.work_stk1 hc
  have h7 : h'.work_stk2 = h.work_stk2 := congrArg FullHdrCfg.work_stk2 hc
  rw [h1, h2, h3, h4, h5, h6, h7]

public theorem ite_scr_prefix_trans {scr0 scr1 scr2 : List (BitVec 32)} {g0 g1 : Nat}
    (hle : g0 ≤ g1)
    (h10 : ∀ idx, idx < g0 → scr1[idx]? = scr0[idx]?)
    (h21 : ∀ idx, idx < g1 → scr2[idx]? = scr1[idx]?) :
    ∀ idx, idx < g0 → scr2[idx]? = scr0[idx]? := by
  intro idx hidx
  exact Eq.trans (h21 idx (Nat.lt_of_lt_of_le hidx hle)) (h10 idx hidx)

public theorem ite_watchOff_add_watchSize_lt {F_cur : List (List Nat)} {cv alen wlen : Nat}
    {ar wvec wstk : List (BitVec 32)} {l : Nat}
    (hd : DenseWatchesInv F_cur cv alen wlen ar wvec wstk)
    (hwl : wlen < 2 ^ 29) (hl : l < 2 * cv) :
    watchOff wvec l + watchSize wvec l < 2 ^ 29 ∧
      watchOff wvec l < 2 ^ 32 ∧
      watchSize wvec l < 2 ^ 32 := by
  have hbd := hd.layout.bounds l hl
  omega

end LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2
