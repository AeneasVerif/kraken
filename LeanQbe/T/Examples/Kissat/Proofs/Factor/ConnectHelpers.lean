/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_connect_clauses
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Helpers and Sub-Loop WP Lemmas for `kissat_factor_connect_clauses`
(`Proofs.Factor.ConnectHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.ExtHashMap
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
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Factor

private theorem bv32_msb_zero_of_lt {w : BitVec 32} (h : w.toNat < 2147483648) :
    w &&& 2147483648#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_iff]
  by_cases h31 : i = 31
  · subst h31
    left
    simpa [BitVec.getLsbD] using Nat.testBit_lt_two_pow h
  · right
    change Nat.testBit (2147483648#32 : BitVec 32).toNat i = false
    rw [show (2147483648#32 : BitVec 32).toNat = 2 ^ 31 from rfl, Nat.testBit_two_pow]
    exact decide_eq_false (by omega)

public theorem denseWatchesInv_to_binFlush {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)}
    (hd : DenseWatchesInv F_cur cv al wl ar wvec wstk) :
    BinFlushWatchesInv F_cur cv wl wvec wstk := by
  rcases hd with ⟨hlay, hsl⟩
  refine ⟨hlay, fun l hl => ?_⟩
  have hds := hsl l hl
  generalize watchOff wvec l = off at hds ⊢
  generalize watchSize wvec l = cnt at hds ⊢
  induction hds with
  | empty => exact .empty
  | bin h_w0 h_msb h_ne h_lt h_ent _ ih =>
    exact .bin h_w0 h_msb h_ne h_lt h_ent ih
  | occ h_w0 h_cr h_msb _ h_clt _ _ ih =>
    have h_cm : _ &&& 2147483648#32 = 0#32 := bv32_msb_zero_of_lt h_clt
    exact .nonbin h_w0 h_msb (.nonbin h_cr h_cm ih)

private theorem conn_cfgEq_set_oom (h : FullHdr) (oom' : BitVec 64) :
    h.CfgEq (h.set_oom oom') := by
  repeat' constructor <;> rfl

private theorem conn_factorHdrBounds_set_oom {h : FullHdr} (hb : FactorHdrBounds h)
    (oom' : BitVec 64) : FactorHdrBounds (h.set_oom oom') := by
  cases hb
  constructor
  · cases ‹DenseHdrBounds h›
    constructor <;> assumption
  all_goals assumption

private theorem conn_arrLensOk_set_oom {h : FullHdr} {arrs : List ArrayFieldTag} {vs : ArrVals}
    (hlen : ArrLensOk h arrs vs) (oom' : BitVec 64) :
    ArrLensOk (h.set_oom oom') arrs vs :=
  wt_arrLensOk_congr_hdr (conn_cfgEq_set_oom h oom') hlen

public theorem conn_arrLensOk_set_same_len {h : FullHdr} {arrs : List ArrayFieldTag}
    {vs : ArrVals} (hlen : ArrLensOk h arrs vs) {a : ArrayFieldTag}
    {xs : List (Val a.elemTy)} (ha : a ∈ arrs) (hxs : xs.length = (vs.get a).length) :
    ArrLensOk h arrs (vs.set a xs) := by
  have hex : xs.length = expectedArrLen h a := by rw [hxs, hlen a ha]
  exact wt_arrLensOk_set hlen hex

private theorem conn_factorFlushHdr_set_oom_self (h : FullHdr) (w u : BitVec 64) :
    (factorFlushHdr h w u).set_oom h.oom = factorFlushHdr h w u := by
  cases h
  simp [factorFlushHdr, FullHdr.set_wlen, FullHdr.set_wusable, FullHdr.set_oom]

public theorem conn_arena_step {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} (har : ArenaClausesInv F_cur cv al ar)
    {p : BitVec 64} (hp_ref : p.toNat ∈ arenaClauseRefs ar al) :
    arenaNextOff ar al p.toNat = al ∨ arenaNextOff ar al p.toNat ∈ arenaClauseRefs ar al :=
  arenaClauseRefs_next_mem har hp_ref

public theorem conn_arena_zero {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} (har : ArenaClausesInv F_cur cv al ar) :
    0 = al ∨ 0 ∈ arenaClauseRefs ar al := by
  by_cases h0 : al = 0
  · exact Or.inl h0.symm
  · exact Or.inr (arenaClauseRefs_zero_mem har (Nat.pos_of_ne_zero h0))

private theorem conn_factorWatchesInv_with_wlen {F_cur : List (List Nat)} {cv al wl wl' : Nat}
    {ar wvec wstk : List (BitVec 32)} (hw : FactorWatchesInv F_cur cv al wl ar wvec wstk)
    (hle : wl ≤ wl') : FactorWatchesInv F_cur cv al wl' ar wvec wstk :=
  ⟨⟨fun l hl => Nat.le_trans (hw.layout.bounds l hl) hle, hw.layout.pos_off,
    hw.layout.disjoint, hw.layout.no_sentinel⟩, hw.slices⟩

public theorem conn_factorWatchesInv_of_push {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs : ArrVals} {wlen' wu' : BitVec 64} {wvec' wstk' : List (BitVec 32)}
    {lit cr : BitVec 32}
    (hh' : h' = factorFlushHdr h wlen' wu')
    (hwstk : vs.watch_stk.length = h.wcap.toNat)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk')
    (hoth : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hsz : watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + 1)
    (hk : ∀ k < watchSize vs.watch_vec lit.toNat,
      wstk'[watchOff wvec' lit.toNat + k]? = vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?)
    (hcr_at : wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some cr)
    (hcr_lt : cr.toNat < 2 ^ 31)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    FactorWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs.arena wvec' wstk' := by
  subst hh'
  have hcv_eq : (factorFlushHdr h wlen' wu').cur_vars = h.cur_vars := by
    simp [factorFlushHdr, FullHdr.set_wlen, FullHdr.set_wusable]
  have hal_eq : (factorFlushHdr h wlen' wu').arena_len = h.arena_len := by
    simp [factorFlushHdr, FullHdr.set_wlen, FullHdr.set_wusable]
  rw [hcv_eq] at hlay' ⊢
  rw [hal_eq]
  have hw0 := conn_factorWatchesInv_with_wlen hw (wl' := vs.watch_stk.length)
    (by rw [hwstk]; exact hwl_le)
  exact factorWatchesInv_of_push_occ hw0 hlay' hlit hoth hsz hk hcr_at
    (bv32_msb_zero_of_lt hcr_lt) hcr_lt hcr_ref

public theorem conn_factorWatchSliceOk_bin_lt {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {l off cnt j : Nat} {w0 : BitVec 32}
    (hf : FactorWatchSliceOk F_cur cv al ar wstk l off cnt)
    (hj : j < cnt) (hw0 : wstk[off + j]? = some w0)
    (hbin : w0 &&& 2147483648#32 ≠ 0#32) :
    (w0 &&& 2147483647#32).toNat < 2 * cv := by
  induction j generalizing off cnt with
  | zero =>
    simp only [Nat.add_zero] at hw0
    cases hf with
    | empty => omega
    | bin hw_at _ _ hlt _ _ =>
      rw [hw_at] at hw0
      injection hw0 with heq
      subst heq
      exact hlt
    | occ hcr_at hmsb _ _ _ =>
      rw [hcr_at] at hw0
      injection hw0 with heq
      subst heq
      exact absurd hmsb hbin
  | succ j' ih =>
    cases hf with
    | empty => omega
    | bin _ _ _ _ _ hrest =>
      rw [show off + (j' + 1) = (off + 1) + j' by omega] at hw0
      exact ih hrest (by omega) hw0
    | occ _ _ _ _ hrest =>
      rw [show off + (j' + 1) = (off + 1) + j' by omega] at hw0
      exact ih hrest (by omega) hw0

private theorem conn_garb_false_of_and {w : BitVec 32}
    (h0 : (w &&& (0x00080000#32 ||| 0x00400000#32)) = 0#32) :
    (w &&& 0x00080000#32) = 0#32 := by
  have hm : (0x00080000#32 : BitVec 32) =
      (0x00080000#32 ||| 0x00400000#32) &&& 0x00080000#32 := by decide
  rw [hm, ← BitVec.and_assoc, h0, BitVec.zero_and]

private theorem conn_arenaClause_lit_lt {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} (har : ArenaClausesInv F_cur cv al ar) (hal : al ≤ ar.length)
    {p k : Nat} (hp : p ∈ arenaClauseRefs ar al)
    (h0 : (ar[p]?.getD 0#32 &&& (0x00080000#32 ||| 0x00400000#32)) = 0#32)
    (hk : k < arenaClauseSize ar p) :
    (ar[p + 3 + k]'(by have := har.refs_wf p hp; omega)).toNat < 2 * cv := by
  have hwf := har.refs_wf p hp
  have hng : arenaClauseGarb ar p = false := by
    unfold arenaClauseGarb arenaHdr
    simp [conn_garb_false_of_and h0]
  have hbd : p + 3 + arenaClauseSize ar p ≤ ar.length := by omega
  have hmem : (ar[p + 3 + k]'(by omega)).toNat ∈ arenaClauseLits ar p := by
    rw [← arenaClauseLits_getElem hk hbd]
    exact List.getElem_mem _
  exact har.lits_lt p hp hng _ hmem

private theorem conn_arrSet_congr {h : FullHdr} {arrs : List ArrayFieldTag}
    {vs1 vs2 : ArrVals} (heq : ∀ a ∈ arrs, vs1.get a = vs2.get a) :
    ArrSet h arrs vs1 = ArrSet h arrs vs2 :=
  ArrSet.congr_vals (h := h) heq

private theorem conn_arrLensOk_congr {h : FullHdr} {arrs : List ArrayFieldTag}
    {vs1 vs2 : ArrVals} (heq : ∀ a ∈ arrs, vs1.get a = vs2.get a)
    (hlen : ArrLensOk h arrs vs1) : ArrLensOk h arrs vs2 := by
  intro a ha
  rw [← heq a ha]
  exact hlen a ha

private theorem conn_vs_repack (vs : ArrVals)
    (wvec' rp' wstk' ws' ws1' ws2' tm' : List (BitVec 32))
    (vs_cur : ArrVals)
    (hvals : vs_cur.values = vs.values) (hfl : vs_cur.flags = vs.flags)
    (hwvec : vs_cur.watch_vec = wvec') (hrp : vs_cur.repr = rp')
    (har : vs_cur.arena = vs.arena) (hwstk : vs_cur.watch_stk = wstk')
    (hws : vs_cur.wsort = ws') (hws1 : vs_cur.work_stk1 = ws1')
    (hws2 : vs_cur.work_stk2 = ws2') (htm : vs_cur.tarjan_mark = tm') :
    let vs' := (((((((vs.set .flags vs.flags).set .watch_vec wvec').set .repr rp').set
      .watch_stk wstk').set .wsort ws').set .work_stk1 ws1').set
      .work_stk2 ws2').set .tarjan_mark tm'
    ∀ a ∈ factorConnectArrs, vs_cur.get a = vs'.get a := by
  intro vs' a ha
  simp only [factorConnectArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [vs', arrset_simp] <;>
    first | exact hvals | exact hfl | exact hwvec | exact hrp | exact har |
      exact hwstk | exact hws | exact hws1 | exact hws2 | exact htm

@[expose] public def connZeroArrs : List ArrayFieldTag := [.tarjan_mark, .work_stk1]
@[expose] public def connBinArrs : List ArrayFieldTag :=
  [.flags, .values, .watch_vec, .watch_stk, .tarjan_mark]
@[expose] public def connCandsArrs : List ArrayFieldTag := [.arena, .values, .work_stk1]
@[expose] public def connPruneArrs : List ArrayFieldTag :=
  [.arena, .values, .tarjan_mark, .work_stk1, .work_stk2]
@[expose] public def connPushArrs : List ArrayFieldTag :=
  [.arena, .values, .tarjan_mark, .work_stk1, .watch_vec, .watch_stk, .wsort]
@[expose] public def connDegArrs : List ArrayFieldTag := [.watch_vec, .repr]

public theorem connZeroArrs_sub : connZeroArrs ⊆ factorConnectArrs := by decide
public theorem connZeroArrs_nodup : connZeroArrs.Nodup := by decide
public theorem connBinArrs_sub : connBinArrs ⊆ factorConnectArrs := by decide
public theorem connBinArrs_nodup : connBinArrs.Nodup := by decide
public theorem connCandsArrs_sub : connCandsArrs ⊆ factorConnectArrs := by decide
public theorem connCandsArrs_nodup : connCandsArrs.Nodup := by decide
public theorem connPruneArrs_sub : connPruneArrs ⊆ factorConnectArrs := by decide
public theorem connPruneArrs_nodup : connPruneArrs.Nodup := by decide
private theorem connPushArrs_sub : connPushArrs ⊆ factorConnectArrs := by decide
private theorem connPushArrs_nodup : connPushArrs.Nodup := by decide

public theorem connZeroArrs_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h connZeroArrs vs =
      (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
       array (t := i32) h.work_stk1 vs.work_stk1) := by
  simp only [connZeroArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]

public theorem connBinArrs_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h connBinArrs vs =
      (array (t := i32) h.flags vs.flags ⋆
       array (t := i8) h.values vs.values ⋆
       array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆
       array (t := i32) h.tarjan_mark vs.tarjan_mark) := by
  simp only [connBinArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem connCandsArrs_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h connCandsArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
       array (t := i8) h.values vs.values ⋆
       array (t := i32) h.work_stk1 vs.work_stk1) := by
  simp only [connCandsArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem connPruneArrs_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h connPruneArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
       array (t := i8) h.values vs.values ⋆
       array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
       array (t := i32) h.work_stk1 vs.work_stk1 ⋆
       array (t := i32) h.work_stk2 vs.work_stk2) := by
  simp only [connPruneArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem connPushArrs_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h connPushArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
       array (t := i8) h.values vs.values ⋆
       array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
       array (t := i32) h.work_stk1 vs.work_stk1 ⋆
       array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆
       array (t := i32) h.wsort vs.wsort) := by
  simp only [connPushArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem conn_cur_vars_shl1 {h : FullHdr} (hb : FactorHdrBounds h) :
    (h.cur_vars <<< (1#64 : BitVec 64)).toNat = 2 * h.cur_vars.toNat ∧
    2 * h.cur_vars.toNat < 2 ^ 31 := by
  have hmx := hb.max_vars_lt
  have hcv := hb.cur_vars_le
  have hsh : h.cur_vars <<< (1#64 : BitVec 64) = h.cur_vars <<< (1 : Nat) := rfl
  rw [hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  unfold dimacsBound at hmx
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

public theorem conn_i_div2_lt {h : FullHdr} (hb : FactorHdrBounds h)
    {i : BitVec 64} (hi : i.toNat < 2 * h.cur_vars.toNat) :
    (i >>> (1#64 : BitVec 64)).toNat < h.cur_vars.toNat ∧
    (i >>> (1#64 : BitVec 64)).toNat < h.max_vars.toNat := by
  have hcv := hb.cur_vars_le
  have hsh : i >>> (1#64 : BitVec 64) = i >>> (1 : Nat) := rfl
  rw [hsh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

public theorem conn_i_add1 {h : FullHdr} (hb : FactorHdrBounds h)
    {i : BitVec 64} (hi : i.toNat < 2 * h.cur_vars.toNat) :
    (i + 1#64).toNat = i.toNat + 1 := by
  have hmx := hb.max_vars_lt
  have hcv := hb.cur_vars_le
  unfold dimacsBound at hmx
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

public theorem conn_i_shl1 {h : FullHdr} (hb : FactorHdrBounds h)
    {i : BitVec 64} (hi : i.toNat < 2 * h.cur_vars.toNat) :
    (i <<< (1#64 : BitVec 64)).toNat = 2 * i.toNat ∧
    ((i <<< (1#64 : BitVec 64)) + 1#64).toNat = 2 * i.toNat + 1 ∧
    2 * i.toNat + 1 < 4 * h.max_vars.toNat := by
  have hmx := hb.max_vars_lt
  have hcv := hb.cur_vars_le
  unfold dimacsBound at hmx
  have hi2 : (i <<< (1#64 : BitVec 64)).toNat = 2 * i.toNat := by
    have hsh : i <<< (1#64 : BitVec 64) = i <<< (1 : Nat) := rfl
    rw [hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨hi2, ?_, by omega⟩
  rw [BitVec.toNat_add, hi2, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]

public theorem conn_arena_lt32 {h : FullHdr} (hb : FactorHdrBounds h)
    {p : BitVec 64} (hp : p.toNat < h.arena_len.toNat) :
    (p.setWidth 32).toNat = p.toNat ∧
    p.setWidth 32 ≠ 4294967295#32 ∧ p.toNat < 2 ^ 31 := by
  have hac := hb.toDenseHdrBounds.arena_cap_lt
  have hal := hb.toDenseHdrBounds.arena_len_le
  unfold dimacsBound at hac
  have h32 : (p.setWidth 32).toNat = p.toNat := wt_bv64_setWidth32 (by omega)
  refine ⟨h32, ?_, by omega⟩
  intro heq
  have hnat := congrArg BitVec.toNat heq
  rw [h32, show (4294967295#32 : BitVec 32).toNat = 4294967295 from rfl] at hnat
  omega

private theorem conn_lit_add3_idx {p : BitVec 64} {k : BitVec 32}
    {ar : List (BitVec 32)} {al : Nat}
    (hk : k.toNat < arenaClauseSize ar p.toNat)
    (hwf : p.toNat + 3 + arenaClauseSize ar p.toNat ≤ al)
    (hal : al ≤ ar.length) (hal_lt : al < 2 ^ 31) :
    ((p + 3#64) + k.setWidth 64).toNat = p.toNat + 3 + k.toNat ∧
    p.toNat + 3 + k.toNat < ar.length := by
  have hk64 : (k.setWidth 64).toNat = k.toNat := wt_bv32_setWidth64 k
  have hp3 : (p + 3#64).toNat = p.toNat + 3 := by
    rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hp3, hk64, Nat.mod_eq_of_lt (by omega)]
  omega

public structure ConnInv (F_cur : List (List Nat)) (h0 : FullHdr) (vs0 : ArrVals)
    (hp : BitVec 64) (R : Mem 64 → Prop) (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  h_eq : ∃ wlen_c wu_c oom_c, h = (factorFlushHdr h0 wlen_c wu_c).set_oom oom_c
  hbd : FactorHdrBounds h
  hlen : ArrLensOk h factorConnectArrs vs
  har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
  hfw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
    vs.arena vs.watch_vec vs.watch_stk
  hv0 : WatchLevel0ValsSound F_cur h.cur_vars.toNat vs.values
  vals_eq : vs.values = vs0.values
  flags_eq : vs.flags = vs0.flags
  arena_eq : vs.arena = vs0.arena
  hm : (Eq (h.At hp) ⋆ ArrSet h factorConnectArrs vs ⋆ R) m

public theorem ConnInv.of_flush {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop}
    (hbd0 : FactorHdrBounds h0)
    (har0 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena)
    (hv0 : WatchLevel0ValsSound F_cur h0.cur_vars.toNat vs0.values)
    {wvec1 wstk1 ws1 : List (BitVec 32)} {wlen1 wu1 : BitVec 64} {m1 : Mem 64}
    (hwbd1 : WatchHdrBounds (factorFlushHdr h0 wlen1 wu1))
    (hlen1 : ArrLensOk (factorFlushHdr h0 wlen1 wu1) factorConnectArrs
      (((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort ws1))
    (hinv1 : ∀ alen ar, DenseWatchesInv F_cur (factorFlushHdr h0 wlen1 wu1).cur_vars.toNat alen
        (factorFlushHdr h0 wlen1 wu1).wlen.toNat ar wvec1 wstk1 ∧
      FactorWatchesInv F_cur (factorFlushHdr h0 wlen1 wu1).cur_vars.toNat alen
        (factorFlushHdr h0 wlen1 wu1).wlen.toNat ar wvec1 wstk1)
    (hm1 : (Eq ((factorFlushHdr h0 wlen1 wu1).At hp) ⋆
      ArrSet (factorFlushHdr h0 wlen1 wu1) factorConnectArrs
        (((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort ws1) ⋆ R) m1) :
    ConnInv F_cur h0 vs0 hp R (factorFlushHdr h0 wlen1 wu1)
      (((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort ws1) m1 := by
  let h1 := factorFlushHdr h0 wlen1 wu1
  let vs1 := ((vs0.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort ws1
  have hbd1 : FactorHdrBounds h1 := factorHdrBounds_ofWatch hbd0 hwbd1
  have hcv : h1.cur_vars = h0.cur_vars := by
    simp [h1, factorFlushHdr, FullHdr.set_wlen, FullHdr.set_wusable]
  have hal : h1.arena_len = h0.arena_len := by
    simp [h1, factorFlushHdr, FullHdr.set_wlen, FullHdr.set_wusable]
  refine ⟨⟨wlen1, wu1, h0.oom, (conn_factorFlushHdr_set_oom_self h0 wlen1 wu1).symm⟩,
    hbd1, hlen1, ?_, ?_, ?_, rfl, rfl, rfl, hm1⟩
  · rw [hcv, hal]; exact har0
  · exact (hinv1 h1.arena_len.toNat vs1.arena).2
  · rw [hcv]; exact hv0

public theorem ConnInv.carve {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (inv : ConnInv F_cur h0 vs0 hp R h vs m)
    (sub : List ArrayFieldTag) (hsub : sub ⊆ factorConnectArrs) (hnd : sub.Nodup) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (ArrSet h (factorConnectArrs.filter fun x => decide (x ∉ sub)) vs ⋆ R)) m :=
  arrSet_carve_sep hsub factorConnectArrs_nodup hnd inv.hm

public theorem ConnInv.after_tm_ws1 {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (inv : ConnInv F_cur h0 vs0 hp R h vs m)
    {tm' ws1' : List (BitVec 32)} {m' : Mem 64}
    (htm : tm'.length = vs.tarjan_mark.length) (hws1 : ws1'.length = vs.work_stk1.length)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h connZeroArrs ((vs.set .tarjan_mark tm').set .work_stk1 ws1') ⋆
      (ArrSet h (factorConnectArrs.filter fun x => decide (x ∉ connZeroArrs)) vs ⋆ R)) m') :
    ConnInv F_cur h0 vs0 hp R h ((vs.set .tarjan_mark tm').set .work_stk1 ws1') m' := by
  let vs' := (vs.set .tarjan_mark tm').set .work_stk1 ws1'
  have hlen1 := conn_arrLensOk_set_same_len inv.hlen (a := .tarjan_mark) (by decide) htm
  have hlen' : ArrLensOk h factorConnectArrs vs' :=
    conn_arrLensOk_set_same_len hlen1 (a := .work_stk1) (by decide)
      (by dsimp only [ArrVals.get, ArrVals.set]; exact hws1)
  have hm_full : (Eq (h.At hp) ⋆ ArrSet h factorConnectArrs vs' ⋆ R) m' := by
    refine arrSet_uncarve_sep connZeroArrs_sub factorConnectArrs_nodup connZeroArrs_nodup
      (FullHdr.CfgEq.refl h) (fun a _ hna => ?_) hm'
    dsimp only [vs']
    rw [ArrVals.get_set_ne_get _ (fun heq : a = .work_stk1 => hna (by subst heq; decide)) ws1',
      ArrVals.get_set_ne_get _ (fun heq : a = .tarjan_mark => hna (by subst heq; decide)) tm']
  exact ⟨inv.h_eq, inv.hbd, hlen', inv.har, inv.hfw, inv.hv0,
    inv.vals_eq, inv.flags_eq, inv.arena_eq, hm_full⟩

private theorem ConnInv.after_arr32_core {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (inv : ConnInv F_cur h0 vs0 hp R h vs m)
    {sub : List ArrayFieldTag} (hsub : sub ⊆ factorConnectArrs) (hnd : sub.Nodup)
    (a : ArrayFieldTag) (ha : a ∈ sub)
    {xs : List (Val a.elemTy)} {m' : Mem 64}
    (hxs : xs.length = (vs.get a).length)
    (hoth : ∀ b, b ≠ a → (vs.set a xs).get b = vs.get b)
    (hvals : (vs.set a xs).values = vs.values)
    (hfl : (vs.set a xs).flags = vs.flags)
    (har_eq : (vs.set a xs).arena = vs.arena)
    (hwv_eq : (vs.set a xs).watch_vec = vs.watch_vec)
    (hws_eq : (vs.set a xs).watch_stk = vs.watch_stk)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h sub (vs.set a xs) ⋆
      (ArrSet h (factorConnectArrs.filter fun x => decide (x ∉ sub)) vs ⋆ R)) m') :
    ConnInv F_cur h0 vs0 hp R h (vs.set a xs) m' := by
  have hlen' : ArrLensOk h factorConnectArrs (vs.set a xs) :=
    conn_arrLensOk_set_same_len inv.hlen (a := a) (hsub ha) hxs
  have hm_full : (Eq (h.At hp) ⋆ ArrSet h factorConnectArrs (vs.set a xs) ⋆ R) m' :=
    arrSet_uncarve_sep hsub factorConnectArrs_nodup hnd
      (FullHdr.CfgEq.refl h) (fun b _ hnb => hoth b fun hba => hnb (hba ▸ ha)) hm'
  refine ⟨inv.h_eq, inv.hbd, hlen', ?_, ?_, ?_,
    hvals.trans inv.vals_eq, hfl.trans inv.flags_eq, har_eq.trans inv.arena_eq, hm_full⟩
  · rw [har_eq]; exact inv.har
  · rw [har_eq, hwv_eq, hws_eq]; exact inv.hfw
  · rw [hvals]; exact inv.hv0

public theorem ConnInv.after_tm {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (inv : ConnInv F_cur h0 vs0 hp R h vs m)
    {sub : List ArrayFieldTag} (hsub : sub ⊆ factorConnectArrs) (hnd : sub.Nodup)
    (ha : .tarjan_mark ∈ sub) {tm' : List (BitVec 32)} {m' : Mem 64}
    (htm : tm'.length = vs.tarjan_mark.length)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h sub (vs.set .tarjan_mark tm') ⋆
      (ArrSet h (factorConnectArrs.filter fun x => decide (x ∉ sub)) vs ⋆ R)) m') :
    ConnInv F_cur h0 vs0 hp R h (vs.set .tarjan_mark tm') m' :=
  inv.after_arr32_core hsub hnd .tarjan_mark ha htm
    (fun _ hb => ArrVals.get_set_ne_get vs hb tm') rfl rfl rfl rfl rfl hm'

public theorem ConnInv.after_ws1 {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (inv : ConnInv F_cur h0 vs0 hp R h vs m)
    {sub : List ArrayFieldTag} (hsub : sub ⊆ factorConnectArrs) (hnd : sub.Nodup)
    (ha : .work_stk1 ∈ sub) {ws1' : List (BitVec 32)} {m' : Mem 64}
    (hws1 : ws1'.length = vs.work_stk1.length)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h sub (vs.set .work_stk1 ws1') ⋆
      (ArrSet h (factorConnectArrs.filter fun x => decide (x ∉ sub)) vs ⋆ R)) m') :
    ConnInv F_cur h0 vs0 hp R h (vs.set .work_stk1 ws1') m' :=
  inv.after_arr32_core hsub hnd .work_stk1 ha hws1
    (fun _ hb => ArrVals.get_set_ne_get vs hb ws1') rfl rfl rfl rfl rfl hm'

public theorem ConnInv.after_ws2 {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (inv : ConnInv F_cur h0 vs0 hp R h vs m)
    {sub : List ArrayFieldTag} (hsub : sub ⊆ factorConnectArrs) (hnd : sub.Nodup)
    (ha : .work_stk2 ∈ sub) {ws2' : List (BitVec 32)} {m' : Mem 64}
    (hws2 : ws2'.length = vs.work_stk2.length)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h sub (vs.set .work_stk2 ws2') ⋆
      (ArrSet h (factorConnectArrs.filter fun x => decide (x ∉ sub)) vs ⋆ R)) m') :
    ConnInv F_cur h0 vs0 hp R h (vs.set .work_stk2 ws2') m' :=
  inv.after_arr32_core hsub hnd .work_stk2 ha hws2
    (fun _ hb => ArrVals.get_set_ne_get vs hb ws2') rfl rfl rfl rfl rfl hm'

public theorem ConnInv.after_rp {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (inv : ConnInv F_cur h0 vs0 hp R h vs m)
    {sub : List ArrayFieldTag} (hsub : sub ⊆ factorConnectArrs) (hnd : sub.Nodup)
    (ha : .repr ∈ sub) {rp' : List (BitVec 32)} {m' : Mem 64}
    (hrp : rp'.length = vs.repr.length)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h sub (vs.set .repr rp') ⋆
      (ArrSet h (factorConnectArrs.filter fun x => decide (x ∉ sub)) vs ⋆ R)) m') :
    ConnInv F_cur h0 vs0 hp R h (vs.set .repr rp') m' :=
  inv.after_arr32_core hsub hnd .repr ha hrp
    (fun _ hb => ArrVals.get_set_ne_get vs hb rp') rfl rfl rfl rfl rfl hm'

public theorem ConnInv.after_push {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (inv : ConnInv F_cur h0 vs0 hp R h vs m)
    {wlen' wu' : BitVec 64} {wvec' wstk' ws' : List (BitVec 32)} {m' : Mem 64}
    (hwbd' : WatchHdrBounds (factorFlushHdr h wlen' wu'))
    (hlen_sub : ArrLensOk (factorFlushHdr h wlen' wu') connPushArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort ws'))
    (hfw' : FactorWatchesInv F_cur (factorFlushHdr h wlen' wu').cur_vars.toNat
      (factorFlushHdr h wlen' wu').arena_len.toNat (factorFlushHdr h wlen' wu').wlen.toNat
      vs.arena wvec' wstk')
    (hm' : (Eq ((factorFlushHdr h wlen' wu').At hp) ⋆
      ArrSet (factorFlushHdr h wlen' wu') connPushArrs
        (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort ws') ⋆
      (ArrSet h (factorConnectArrs.filter fun x => decide (x ∉ connPushArrs)) vs ⋆ R)) m') :
    ConnInv F_cur h0 vs0 hp R (factorFlushHdr h wlen' wu')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort ws') m' := by
  let h' := factorFlushHdr h wlen' wu'
  let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort ws'
  have hcfg : h.CfgEq h' := wt_factorFlushHdr_cfgEq h wlen' wu'
  have hbd' : FactorHdrBounds h' := factorHdrBounds_ofWatch inv.hbd hwbd'
  have hout_push : ∀ a, a ∉ connPushArrs → vs'.get a = vs.get a := fun a hna => by
    dsimp only [vs']
    rw [ArrVals.get_set_ne_get _ (fun heq : a = .wsort => hna (by subst heq; decide)) ws',
      ArrVals.get_set_ne_get _ (fun heq : a = .watch_stk => hna (by subst heq; decide)) wstk',
      ArrVals.get_set_ne_get _ (fun heq : a = .watch_vec => hna (by subst heq; decide)) wvec']
  have hlen' : ArrLensOk h' factorConnectArrs vs' := by
    intro a ha
    by_cases has : a ∈ connPushArrs
    · exact hlen_sub a has
    · change (vs'.get a).length = expectedArrLen h' a
      rw [hout_push a has, expectedArrLen_congr_hdr hcfg a]
      exact inv.hlen a ha
  have hm_full : (Eq (h'.At hp) ⋆ ArrSet h' factorConnectArrs vs' ⋆ R) m' :=
    arrSet_uncarve_sep connPushArrs_sub factorConnectArrs_nodup connPushArrs_nodup
      hcfg (fun a _ hna => hout_push a hna) hm'
  have heq_f : ∃ wlen_c wu_c oom_c, h' = (factorFlushHdr h0 wlen_c wu_c).set_oom oom_c := by
    obtain ⟨w_c, u_c, o_c, h_c⟩ := inv.h_eq
    refine ⟨wlen', wu', o_c, ?_⟩
    dsimp only [h']
    rw [h_c]
    cases h0
    simp [factorFlushHdr, FullHdr.set_wlen, FullHdr.set_wusable, FullHdr.set_oom]
  have hcv : h'.cur_vars = h.cur_vars := by
    simp [h', factorFlushHdr, FullHdr.set_wlen, FullHdr.set_wusable]
  have hal : h'.arena_len = h.arena_len := by
    simp [h', factorFlushHdr, FullHdr.set_wlen, FullHdr.set_wusable]
  refine ⟨heq_f, hbd', hlen', ?_, ?_, ?_,
    inv.vals_eq, inv.flags_eq, inv.arena_eq, hm_full⟩
  · rw [hcv, hal]; exact inv.har
  · exact hfw'
  · rw [hcv]; exact inv.hv0

public theorem ConnInv.after_oom1 {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (inv : ConnInv F_cur h0 vs0 hp R h vs m)
    {m' : Mem 64}
    (hm' : (Eq ((h.set_oom 1#64).At hp) ⋆ ArrSet h connPushArrs vs ⋆
      (ArrSet h (factorConnectArrs.filter fun x => decide (x ∉ connPushArrs)) vs ⋆ R)) m') :
    ConnInv F_cur h0 vs0 hp R (h.set_oom 1#64) vs m' := by
  have hcfg := conn_cfgEq_set_oom h 1#64
  have har_eq : ArrSet (h.set_oom 1#64) connPushArrs vs = ArrSet h connPushArrs vs := by
    cases h; rfl
  have hm_full :
      (Eq ((h.set_oom 1#64).At hp) ⋆ ArrSet (h.set_oom 1#64) factorConnectArrs vs ⋆ R) m' := by
    refine arrSet_uncarve_sep connPushArrs_sub factorConnectArrs_nodup connPushArrs_nodup
      hcfg (fun _ _ _ => rfl) ?_
    rwa [har_eq]
  have heq_f : ∃ wlen_c wu_c oom_c,
      h.set_oom 1#64 = (factorFlushHdr h0 wlen_c wu_c).set_oom oom_c := by
    obtain ⟨w_c, u_c, o_c, h_c⟩ := inv.h_eq
    refine ⟨w_c, u_c, 1#64, ?_⟩
    rw [h_c]
    cases h0
    simp [factorFlushHdr, FullHdr.set_wlen, FullHdr.set_wusable, FullHdr.set_oom]
  have hcv : (h.set_oom 1#64).cur_vars = h.cur_vars := by cases h; rfl
  have hal : (h.set_oom 1#64).arena_len = h.arena_len := by cases h; rfl
  have hwl : (h.set_oom 1#64).wlen = h.wlen := by cases h; rfl
  refine ⟨heq_f, conn_factorHdrBounds_set_oom inv.hbd 1#64,
    conn_arrLensOk_set_oom inv.hlen 1#64, ?_, ?_, ?_,
    inv.vals_eq, inv.flags_eq, inv.arena_eq, hm_full⟩
  · rw [hcv, hal]; exact inv.har
  · rw [hcv, hal, hwl]; exact inv.hfw
  · rw [hcv]; exact inv.hv0

public theorem ConnInv.to_Q {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {Q : Post []} {h : FullHdr} {vs : ArrVals} {m : Mem 64}
    (inv : ConnInv F_cur h0 vs0 hp R h vs m)
    (hQ : ∀ (wlen' wu' oom' : BitVec 64) (fl' wvec' rp' wstk' ws' ws1' ws2' tm' : List (BitVec 32))
        (m' : Mem 64),
      let h' := (factorFlushHdr h0 wlen' wu').set_oom oom'
      let vs' := (((((((vs0.set .flags fl').set .watch_vec wvec').set .repr rp').set
        .watch_stk wstk').set .wsort ws').set .work_stk1 ws1').set
        .work_stk2 ws2').set .tarjan_mark tm'
      FactorHdrBounds h' →
      ArrLensOk h' factorConnectArrs vs' →
      FactorWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        vs'.arena vs'.watch_vec vs'.watch_stk →
      (Eq (h'.At hp) ⋆ ArrSet h' factorConnectArrs vs' ⋆ R) m' →
      Q () m') :
    Q () m := by
  obtain ⟨wlen_c, wu_c, oom_c, h_eq⟩ := inv.h_eq
  rcases h_eq with rfl
  have heq := conn_vs_repack vs0 vs.watch_vec vs.repr vs.watch_stk vs.wsort
    vs.work_stk1 vs.work_stk2 vs.tarjan_mark vs
    inv.vals_eq inv.flags_eq rfl rfl inv.arena_eq rfl rfl rfl rfl rfl
  let vs' := (((((((vs0.set .flags vs0.flags).set .watch_vec vs.watch_vec).set .repr vs.repr).set
    .watch_stk vs.watch_stk).set .wsort vs.wsort).set .work_stk1 vs.work_stk1).set
    .work_stk2 vs.work_stk2).set .tarjan_mark vs.tarjan_mark
  have hlen' : ArrLensOk ((factorFlushHdr h0 wlen_c wu_c).set_oom oom_c) factorConnectArrs vs' :=
    conn_arrLensOk_congr heq inv.hlen
  have har_vs : vs'.arena = vs.arena := (heq .arena (by decide)).symm
  have hwv_vs : vs'.watch_vec = vs.watch_vec := (heq .watch_vec (by decide)).symm
  have hws_vs : vs'.watch_stk = vs.watch_stk := (heq .watch_stk (by decide)).symm
  have hfw' : FactorWatchesInv F_cur
      ((factorFlushHdr h0 wlen_c wu_c).set_oom oom_c).cur_vars.toNat
      ((factorFlushHdr h0 wlen_c wu_c).set_oom oom_c).arena_len.toNat
      ((factorFlushHdr h0 wlen_c wu_c).set_oom oom_c).wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk := by
    rw [har_vs, hwv_vs, hws_vs]
    exact inv.hfw
  have hm' : (Eq (((factorFlushHdr h0 wlen_c wu_c).set_oom oom_c).At hp) ⋆
      ArrSet ((factorFlushHdr h0 wlen_c wu_c).set_oom oom_c) factorConnectArrs vs' ⋆ R) m := by
    rw [← conn_arrSet_congr heq]
    exact inv.hm
  exact hQ wlen_c wu_c oom_c vs0.flags vs.watch_vec vs.repr vs.watch_stk
    vs.wsort vs.work_stk1 vs.work_stk2 vs.tarjan_mark m inv.hbd hlen' hfw' hm'

private theorem conn_arenaSkipShrk_ge (ar : List (BitVec 32)) (al : Nat) :
    ∀ k s, s ≤ al → s ≤ arenaSkipShrk ar al s k ∧ arenaSkipShrk ar al s k ≤ al := by
  intro k
  induction k with
  | zero => intro s hs; simp [arenaSkipShrk, hs]
  | succ k ih =>
      intro s hs
      unfold arenaSkipShrk
      split
      · split
        · have h1 := ih (s + 1) (by omega); omega
        · omega
      · exact ⟨hs, Nat.le_refl _⟩

public theorem conn_arenaNext_gt {F_cur : List (List Nat)} {cv al : Nat} {ar : List (BitVec 32)}
    (har : ArenaClausesInv F_cur cv al ar) {r : Nat} (hr : r ∈ arenaClauseRefs ar al) :
    r < arenaNextOff ar al r ∧ arenaNextOff ar al r ≤ al := by
  have hwf := har.refs_wf r hr
  unfold arenaClauseSize at hwf
  have h1 := conn_arenaSkipShrk_ge ar al (al - (r + 3 + (ar[r + 2]?.getD 0#32).toNat))
    (r + 3 + (ar[r + 2]?.getD 0#32).toNat) (by omega)
  dsimp only [arenaNextOff]
  by_cases hlt1 : al < r + 3
  · simp [hlt1]; omega
  · simp only [hlt1, ↓reduceIte]
    by_cases hlt2 : al < r + 3 + (ar[r + 2]?.getD 0#32).toNat
    · simp [hlt2]; omega
    · simp only [hlt2, ↓reduceIte]
      by_cases hsh : ar[r]?.getD 0#32 &&& 8388608#32 = 0#32 <;> simp [hsh] <;> omega

public theorem conn_loop3_lit_bounds {F_cur : List (List Nat)} {h h1 : FullHdr}
    {ar : List (BitVec 32)} {p3 : BitVec 64} {k : BitVec 32}
    (hbd : FactorHdrBounds h) (hcv_eq : h1.cur_vars = h.cur_vars)
    (hal_eq : h1.arena_len = h.arena_len) (har_len : ar.length = h.arena_cap.toNat)
    (har : ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat ar)
    (hp3_mem : p3.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hng : ar[p3.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32) = 0#32)
    (hk_lt : k.toNat < (ar[p3.toNat + 2]?.getD 0#32).toNat) :
    let idx := p3.toNat + 3 + k.toNat
    (p3 + 3#64 + BitVec.setWidth 64 k).toNat = idx ∧ idx < ar.length ∧
      ∀ hlt : idx < ar.length,
        (BitVec.setWidth 64 (ar[idx]'hlt)).toNat < 2 * h.max_vars.toNat := by
  have hal_le := hbd.arena_len_le
  have hcap_lt := hbd.arena_cap_lt
  have hcv_le := hbd.cur_vars_le
  have hmx_lt := hbd.max_vars_lt
  rw [← hal_eq] at hal_le hp3_mem
  have hwf := har.refs_wf p3.toNat hp3_mem
  obtain ⟨hidx_eq, hidx_lt⟩ := conn_lit_add3_idx (al := h1.arena_len.toNat) (p := p3) (k := k)
    (by exact hk_lt) (by have := hwf.2.2.1; have := hwf.2.2.2.1; omega) (by omega)
    (by unfold dimacsBound at hcap_lt; omega)
  refine ⟨hidx_eq, hidx_lt, fun hlt => ?_⟩
  have hl := conn_arenaClause_lit_lt har (by omega) hp3_mem hng hk_lt
  have hcv_n : h1.cur_vars.toNat = h.cur_vars.toNat := congrArg BitVec.toNat hcv_eq
  have hl2 : (ar[p3.toNat + 3 + k.toNat]'hlt).toNat < 2 * h.max_vars.toNat := by
    have := hcv_le; omega
  change (BitVec.setWidth 64 (ar[p3.toNat + 3 + k.toNat]'hlt)).toNat < 2 * h.max_vars.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by unfold dimacsBound at hmx_lt; omega)]
  exact hl2

public theorem conn_bv64_add1 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

public theorem conn_bv64_add2 {x : BitVec 64} {n : Nat} (hx : x.toNat + 2 < n)
    (hn : n ≤ 2 ^ 64) : (x + 2#64).toNat = x.toNat + 2 := by
  rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]

public theorem conn_bv32_add1 {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

public theorem conn_bv64_next_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega)]

public theorem conn_elig_mem_of_prune {h h1 : FullHdr} {hp : BitVec 64}
    {ar tm ws1 ws2 : List (BitVec 32)} {vl : List (BitVec 8)} {Rk : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h1.At hp) ⋆ array (t := Ty.bits 32) h.arena ar ⋆
        array (t := Ty.bits 8) h.values vl ⋆ array (t := Ty.bits 32) h.tarjan_mark tm ⋆
        array (t := Ty.bits 32) h.work_stk1 ws1 ⋆
        array (t := Ty.bits 32) h.work_stk2 ws2 ⋆ Rk) m) :
    (@array (Ty.bits 32) h.arena ar ⋆ @array (Ty.bits 8) h.values vl ⋆
      @array (Ty.bits 32) h.tarjan_mark tm ⋆ @array (Ty.bits 32) h.work_stk1 ws1 ⋆
      (Eq (h1.At hp) ⋆ array (t := Ty.bits 32) h.work_stk2 ws2 ⋆ Rk)) m := by
  rw [show (@array (Ty.bits 32) h.arena ar ⋆ @array (Ty.bits 8) h.values vl ⋆
      @array (Ty.bits 32) h.tarjan_mark tm ⋆ @array (Ty.bits 32) h.work_stk1 ws1 ⋆
      (Eq (h1.At hp) ⋆ array (t := Ty.bits 32) h.work_stk2 ws2 ⋆ Rk)) =
      (Eq (h1.At hp) ⋆ array (t := Ty.bits 32) h.arena ar ⋆
        array (t := Ty.bits 8) h.values vl ⋆ array (t := Ty.bits 32) h.tarjan_mark tm ⋆
        array (t := Ty.bits 32) h.work_stk1 ws1 ⋆
        array (t := Ty.bits 32) h.work_stk2 ws2 ⋆ Rk)
    by ac_rfl]
  exact hm

public theorem conn_bump_mem_of_prune {h h1 : FullHdr} {hp : BitVec 64}
    {ar tm ws1 ws2 : List (BitVec 32)} {vl : List (BitVec 8)} {Rk : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h1.At hp) ⋆ array (t := Ty.bits 32) h.arena ar ⋆
        array (t := Ty.bits 8) h.values vl ⋆ array (t := Ty.bits 32) h.tarjan_mark tm ⋆
        array (t := Ty.bits 32) h.work_stk1 ws1 ⋆
        array (t := Ty.bits 32) h.work_stk2 ws2 ⋆ Rk) m) :
    (array (t := Ty.bits 32) h.arena ar ⋆ array (t := Ty.bits 32) h.work_stk2 ws2 ⋆
      (Eq (h1.At hp) ⋆ array (t := Ty.bits 8) h.values vl ⋆
        array (t := Ty.bits 32) h.tarjan_mark tm ⋆
        array (t := Ty.bits 32) h.work_stk1 ws1 ⋆ Rk)) m := by
  rw [show (array (t := Ty.bits 32) h.arena ar ⋆ array (t := Ty.bits 32) h.work_stk2 ws2 ⋆
      (Eq (h1.At hp) ⋆ array (t := Ty.bits 8) h.values vl ⋆
        array (t := Ty.bits 32) h.tarjan_mark tm ⋆
        array (t := Ty.bits 32) h.work_stk1 ws1 ⋆ Rk)) =
      (Eq (h1.At hp) ⋆ array (t := Ty.bits 32) h.arena ar ⋆
        array (t := Ty.bits 8) h.values vl ⋆ array (t := Ty.bits 32) h.tarjan_mark tm ⋆
        array (t := Ty.bits 32) h.work_stk1 ws1 ⋆
        array (t := Ty.bits 32) h.work_stk2 ws2 ⋆ Rk)
    by ac_rfl]
  exact hm

public theorem conn_prune_of_bump_mem {h h1 : FullHdr} {hp : BitVec 64}
    {ar tm ws1 ws2 : List (BitVec 32)} {vl : List (BitVec 8)} {Rk : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := Ty.bits 32) h.arena ar ⋆ array (t := Ty.bits 32) h.work_stk2 ws2 ⋆
        (Eq (h1.At hp) ⋆ array (t := Ty.bits 8) h.values vl ⋆
          array (t := Ty.bits 32) h.tarjan_mark tm ⋆
          array (t := Ty.bits 32) h.work_stk1 ws1 ⋆ Rk)) m) :
    (Eq (h1.At hp) ⋆ array (t := Ty.bits 32) h.arena ar ⋆
      array (t := Ty.bits 8) h.values vl ⋆ array (t := Ty.bits 32) h.tarjan_mark tm ⋆
      array (t := Ty.bits 32) h.work_stk1 ws1 ⋆
      array (t := Ty.bits 32) h.work_stk2 ws2 ⋆ Rk) m := by
  rw [show (Eq (h1.At hp) ⋆ array (t := Ty.bits 32) h.arena ar ⋆
      array (t := Ty.bits 8) h.values vl ⋆ array (t := Ty.bits 32) h.tarjan_mark tm ⋆
      array (t := Ty.bits 32) h.work_stk1 ws1 ⋆
      array (t := Ty.bits 32) h.work_stk2 ws2 ⋆ Rk) =
      (array (t := Ty.bits 32) h.arena ar ⋆ array (t := Ty.bits 32) h.work_stk2 ws2 ⋆
        (Eq (h1.At hp) ⋆ array (t := Ty.bits 8) h.values vl ⋆
          array (t := Ty.bits 32) h.tarjan_mark tm ⋆
          array (t := Ty.bits 32) h.work_stk1 ws1 ⋆ Rk))
    by ac_rfl]
  exact hm

end LeanQbe.T.Examples.Kissat.Proofs.Factor
