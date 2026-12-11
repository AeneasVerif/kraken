/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_check_clause
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Helpers & Sub-Proofs for `kissat_forward_check_clause`
(`Proofs.Forward.CheckClauseHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. State Package & `ArrSet` Footprint Carving -/

/-- Bundled invariant preserved throughout `kissat_forward_check_clause`. -/
@[expose] public def CcStateOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (refs0 : List Nat) (gu23 : Option (BitVec 32))
    (h : FullHdr) (vs : ArrVals) : Prop :=
  ForwardDenseFrame h0 h ∧ DenseHdrBounds h ∧ ArrLensOk h checkClauseArrs vs ∧
  CoreWitnessInv F0 F_cur h vs ∧ LitMarksClear h.max_vars.toNat vs.lit_mark ∧
  ArenaVarsNodup h.arena_len.toNat vs.arena ∧
  arenaClauseRefs vs.arena h.arena_len.toNat = refs0 ∧ vs.glue_used[23]? = gu23

/-- Spatial assertion for `kissat_forward_check_clause`. -/
public abbrev CcMem (F : FwdExtraFrame) (hp : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ ArrSet h checkClauseArrs vs ⋆ F hp h ⋆ R) m

/-- `6` directly accessed arrays in the body of `kissat_forward_check_clause`. -/
@[expose] public def ccBodyArrs : List ArrayFieldTag :=
  [.arena, .values, .lit_mark, .flags, .watch_vec, .tmp_lits]

/-- Remainder of `checkClauseArrs` outside `ccBodyArrs`. -/
public abbrev ccBodyRest : List ArrayFieldTag :=
  checkClauseArrs.filter (· ∉ ccBodyArrs)

/-- `7` arrays required by `kissat_forward_scan_literal`. -/
@[expose] public def ccScanArrs : List ArrayFieldTag :=
  [.values, .lit_mark, .flags, .arena, .watch_vec, .watch_stk, .work_stk2]

/-- Remainder of `checkClauseArrs` outside `ccScanArrs`. -/
public abbrev ccScanRest : List ArrayFieldTag :=
  checkClauseArrs.filter (· ∉ ccScanArrs)

public theorem ccBodyArrs_sub : ccBodyArrs ⊆ checkClauseArrs := by decide
public theorem ccBodyArrs_nodup : ccBodyArrs.Nodup := by decide
public theorem ccScanArrs_sub : ccScanArrs ⊆ checkClauseArrs := by decide
public theorem ccScanArrs_nodup : ccScanArrs.Nodup := by decide
public theorem denseUnitArrs_nodup_cc : denseUnitArrs.Nodup := by decide
public theorem ccMarkRemArrs_sub :
    ([.arena, .values, .flags] : List ArrayFieldTag) ⊆ checkClauseArrs := by decide
public theorem ccMarkRemArrs_nodup : ([.arena, .values, .flags] : List ArrayFieldTag).Nodup :=
  by decide
public theorem ccMarkAddArrs_sub : ([.flags, .glue_used] : List ArrayFieldTag) ⊆ checkClauseArrs :=
  by decide
public theorem ccMarkAddArrs_nodup : ([.flags, .glue_used] : List ArrayFieldTag).Nodup :=
  by decide

/-- Carved `6`-array body spatial assertion. -/
public abbrev CcBodyMem (F : FwdExtraFrame) (hp : BitVec 64) (h0 h : FullHdr)
    (ar fl wv tmp : List (BitVec 32)) (vals lm : List (BitVec 8))
    (vsR : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i32) h0.arena ar ⋆ array (t := i8) h0.values vals ⋆
    array (t := i8) h0.lit_mark lm ⋆ array (t := i32) h0.flags fl ⋆
    array (t := i32) h0.watch_vec wv ⋆ array (t := i32) h0.tmp_lits tmp ⋆
    ArrSet h0 ccBodyRest vsR ⋆ F hp h ⋆ R) m

public theorem cc_add1_bv32 {i : BitVec 32} (h : i.toNat + 1 < 2 ^ 32) :
    (i + 1#32).toNat = i.toNat + 1 := by grind

public theorem cc_carve_body {F : FwdExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h) (hm : CcMem F hp h vs R m) :
    CcBodyMem F hp h0 h vs.arena vs.flags vs.watch_vec
      vs.tmp_lits vs.values vs.lit_mark vs R m := by
  unfold CcMem at hm; unfold CcBodyMem
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve ccBodyArrs ccBodyArrs_sub checkClauseArrs_nodup
    ccBodyArrs_nodup] at hm
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.arena, .values, .lit_mark, .flags, .watch_vec, .tmp_lits] vs ⋆
    ArrSet h0 ccBodyRest vs) ⋆ F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm
  framecalc

public theorem cc_uncarve_body {F : FwdExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : CcBodyMem F hp h0 h vs.arena vs.flags vs.watch_vec vs.tmp_lits vs.values vs.lit_mark
      vs R m) : CcMem F hp h vs R m := by
  unfold CcMem; unfold CcBodyMem at hm
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve ccBodyArrs ccBodyArrs_sub checkClauseArrs_nodup
    ccBodyArrs_nodup]
  change (Eq (h.At hp) ⋆ (ArrSet h0 [.arena, .values, .lit_mark, .flags, .watch_vec, .tmp_lits] vs ⋆
    ArrSet h0 ccBodyRest vs) ⋆ F hp h ⋆ R) m
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  framecalc

public theorem cc_bodyRest_congr {h0 : FullHdr} {vs vs' : ArrVals}
    (h : ∀ a, a ∉ ccBodyArrs → vs' a = vs a) :
    ArrSet h0 ccBodyRest vs' = ArrSet h0 ccBodyRest vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [ccBodyRest, List.mem_filter, decide_eq_true_eq] at ha; exact h a ha.2

public theorem cc_uncarve_body_mod {F : FwdExtraFrame} {hp : BitVec 64} {h0 h : FullHdr}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hout : ∀ a, a ∉ ccBodyArrs → vs' a = vs a)
    (hm : CcBodyMem F hp h0 h vs'.arena vs'.flags vs'.watch_vec vs'.tmp_lits vs'.values
      vs'.lit_mark vs R m) : CcMem F hp h vs' R m := by
  refine cc_uncarve_body hcfg ?_; unfold CcBodyMem at hm ⊢; rw [cc_bodyRest_congr hout]; exact hm

public theorem cc_carve_scan {F : FwdExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hm : CcMem F hp h vs R m) :
    (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i8) h.lit_mark vs.lit_mark ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      F hp h ⋆ (ArrSet h ccScanRest vs ⋆ R)) m := by
  unfold CcMem at hm
  rw [ArrSet.carve ccScanArrs ccScanArrs_sub checkClauseArrs_nodup ccScanArrs_nodup] at hm
  change (Eq (h.At hp) ⋆
    (ArrSet h [.values, .lit_mark, .flags, .arena, .watch_vec, .watch_stk, .work_stk2] vs ⋆
      ArrSet h ccScanRest vs) ⋆ F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm
  framecalc

public theorem cc_uncarve_scan {F : FwdExtraFrame} {hp : BitVec 64} {h h' : FullHdr}
    {vs : ArrVals} {fl' ar' wvec' wstk' occ' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hcfg : h.CfgEq h')
    (hm' : (Eq (h'.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) h.flags fl' ⋆
      array (t := i32) h.arena ar' ⋆ array (t := i32) h.watch_vec wvec' ⋆
      array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.work_stk2 occ' ⋆
      F hp h' ⋆ (ArrSet h ccScanRest vs ⋆ R)) m') :
    CcMem F hp h'
      { vs with flags := fl', arena := ar', watch_vec := wvec', watch_stk := wstk',
                work_stk2 := occ' } R m' := by
  let vs' :=
    { vs with flags := fl', arena := ar', watch_vec := wvec', watch_stk := wstk',
              work_stk2 := occ' }
  unfold CcMem
  rw [← ArrSet.congr_hdr hcfg, ArrSet.carve ccScanArrs ccScanArrs_sub checkClauseArrs_nodup
    ccScanArrs_nodup]
  have hrest : ArrSet h ccScanRest vs' = ArrSet h ccScanRest vs :=
    ArrSet.congr_vals fun a ha => by
      simp only [ccScanRest, List.mem_filter, decide_eq_true_eq] at ha
      have hne := ha.2
      cases a <;> first | rfl | exact absurd (by decide) hne
  change (Eq (h'.At hp) ⋆
    (ArrSet h [.values, .lit_mark, .flags, .arena, .watch_vec, .watch_stk, .work_stk2] vs'
      ⋆ ArrSet h ccScanRest vs') ⋆ F hp h' ⋆ R) m'
  rw [hrest]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, vs']
  framecalc

@[expose] public def ccWvOccArrs : List ArrayFieldTag := [.watch_vec, .work_stk2]

public theorem ccWvOccArrs_sub : ccWvOccArrs ⊆ checkClauseArrs := by decide
public theorem ccWvOccArrs_nodup : ccWvOccArrs.Nodup := by decide

public theorem cc_carve_wv_occ {F : FwdExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hm : CcMem F hp h vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      (ArrSet h (checkClauseArrs.filter (· ∉ ccWvOccArrs)) vs ⋆ F hp h ⋆ R)) m := by
  unfold CcMem at hm
  rw [ArrSet.carve ccWvOccArrs ccWvOccArrs_sub checkClauseArrs_nodup ccWvOccArrs_nodup] at hm
  change (Eq (h.At hp) ⋆ (ArrSet h [.watch_vec, .work_stk2] vs ⋆
    ArrSet h (checkClauseArrs.filter (· ∉ ccWvOccArrs)) vs) ⋆ F hp h ⋆ R) m at hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm
  framecalc

public theorem cc_uncarve_wv_occ {F : FwdExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {occ' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.work_stk2 occ' ⋆
      (ArrSet h (checkClauseArrs.filter (· ∉ ccWvOccArrs)) vs ⋆ F hp h ⋆ R)) m') :
    CcMem F hp h { vs with work_stk2 := occ' } R m' := by
  let vs' := { vs with work_stk2 := occ' }
  unfold CcMem
  rw [ArrSet.carve ccWvOccArrs ccWvOccArrs_sub checkClauseArrs_nodup ccWvOccArrs_nodup]
  have hrest : ArrSet h (checkClauseArrs.filter (· ∉ ccWvOccArrs)) vs' =
      ArrSet h (checkClauseArrs.filter (· ∉ ccWvOccArrs)) vs :=
    ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      have hne := ha.2
      cases a <;> first | rfl | exact absurd (by decide) hne
  change (Eq (h.At hp) ⋆ (ArrSet h [.watch_vec, .work_stk2] vs' ⋆
    ArrSet h (checkClauseArrs.filter (· ∉ ccWvOccArrs)) vs') ⋆ F hp h ⋆ R) m'
  rw [hrest]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, vs']
  framecalc

public theorem cc_set_occ_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
    {occ' : List (BitVec 32)}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (hocc : occ'.length = 2 * h.max_vars.toNat) :
    CcStateOk F0 F_cur h0 refs0 gu23 h { vs with work_stk2 := occ' } := by
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  let vs' := { vs with work_stk2 := occ' }
  have hlen' : ArrLensOk h checkClauseArrs vs' := fun a ha => by
    cases a with
    | work_stk2 => exact hocc
    | _ => exact hlen _ ha
  have hw' := coreWitnessInv_congr (h' := h) (vs' := vs') hw rfl rfl rfl rfl rfl rfl
    hw.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hfr, hb, hlen', hw', hlm, hnd, hrefs, hgu23⟩

public theorem cc_carve_sub {F : FwdExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {sub : List ArrayFieldTag} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ checkClauseArrs) (hnd : sub.Nodup) (hm : CcMem F hp h vs R m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ F hp h ⋆
      (ArrSet h (checkClauseArrs.filter (· ∉ sub)) vs ⋆ R)) m := by
  unfold CcMem at hm
  rw [ArrSet.carve sub hsub checkClauseArrs_nodup hnd] at hm
  framecalc

public theorem cc_uncarve_sub {F : FwdExtraFrame} {hp : BitVec 64} {h h' : FullHdr}
    {sub : List ArrayFieldTag} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hsub : sub ⊆ checkClauseArrs) (hnd : sub.Nodup) (hcfg : h.CfgEq h')
    (hout : ∀ a, a ∉ sub → vs' a = vs a)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆ F hp h' ⋆
      (ArrSet h (checkClauseArrs.filter (· ∉ sub)) vs ⋆ R)) m') :
    CcMem F hp h' vs' R m' := by
  unfold CcMem
  rw [ArrSet.carve sub hsub checkClauseArrs_nodup hnd]
  have hrest : ArrSet h' (checkClauseArrs.filter (· ∉ sub)) vs' =
      ArrSet h (checkClauseArrs.filter (· ∉ sub)) vs := by
    rw [← ArrSet.congr_hdr hcfg]
    refine ArrSet.congr_vals fun a ha => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact hout a ha.2
  rw [hrest]
  framecalc

/-! ## 2. Pure Clause, Bounds, and Arithmetic Helpers -/

private theorem nodup_lt_len_le : ∀ {xs : List Nat} {n : Nat},
    xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  intro xs n hnd hlt
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact absurd (hlt x (List.mem_cons_self)) (Nat.not_lt_zero _)
  | succ n ih =>
    by_cases hmem : n ∈ xs
    · have hnd' : (xs.erase n).Nodup := hnd.erase n
      have hlt' : ∀ x ∈ xs.erase n, x < n := fun x hx => by
        have hx0 := List.mem_of_mem_erase hx
        have hne : x ≠ n := fun heq => by
          subst heq
          exact (List.Nodup.not_mem_erase hnd) hx
        have := hlt x hx0; omega
      have hlen' := ih hnd' hlt'
      have hlen_e : (xs.erase n).length = xs.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < xs.length := List.length_pos_of_mem hmem
      omega
    · have hlt' : ∀ x ∈ xs, x < n := fun x hx => by
        have hne : x ≠ n := fun heq => hmem (heq ▸ hx)
        have := hlt x hx; omega
      exact Nat.le_succ_of_le (ih hnd hlt')

public theorem cc_clause_len_le_cv {F_cur : List (List Nat)} {cv al cref : Nat}
    {ar : List (BitVec 32)} (hal : al ≤ ar.length)
    (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    (href : cref ∈ arenaClauseRefs ar al) (hng : arenaClauseGarb ar cref = false) :
    arenaClauseSize ar cref ≤ cv := by
  have hwf := ha.refs_wf cref href
  have hbd : cref + 3 + arenaClauseSize ar cref ≤ ar.length := by omega
  have hlen := arenaClauseLits_length hbd
  have hvars_nd := hnd cref href hng
  have hvars_lt : ∀ v ∈ (arenaClauseLits ar cref).map (· / 2), v < cv := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    have := ha.lits_lt cref href hng l hl; omega
  have hle := nodup_lt_len_le hvars_nd hvars_lt
  rw [List.length_map, hlen] at hle; exact hle

public theorem cc_lit_at {F_cur : List (List Nat)} {cv al cref i sz : Nat}
    {ar : List (BitVec 32)} (hal : al ≤ ar.length)
    (ha : ArenaClausesInv F_cur cv al ar)
    (href : cref ∈ arenaClauseRefs ar al) (hng : arenaClauseGarb ar cref = false)
    (hsz : arenaClauseSize ar cref = sz) (hi : i < sz) :
    ∃ (hbd : cref + 3 + sz ≤ ar.length) (hli : cref + i + 3 < ar.length),
      (arenaClauseLits ar cref)[i]'(by rw [arenaClauseLits_length (by omega)]; omega) =
        (ar[cref + i + 3]'hli).toNat ∧
      (ar[cref + i + 3]'hli).toNat ∈ arenaClauseLits ar cref ∧
      (ar[cref + i + 3]'hli).toNat < 2 * cv := by
  have hwf := ha.refs_wf cref href
  have hbd : cref + 3 + sz ≤ ar.length := by omega
  have hli : cref + i + 3 < ar.length := by omega
  have hlen : i < (arenaClauseLits ar cref).length := by
    rw [arenaClauseLits_length (by omega)]; omega
  have hget : (arenaClauseLits ar cref)[i]'hlen = (ar[cref + i + 3]'hli).toNat := by
    rw [arenaClauseLits_getElem (by omega) (by omega)]
    exact congrArg BitVec.toNat (by congr 1; omega)
  have hmem : (ar[cref + i + 3]'hli).toNat ∈ arenaClauseLits ar cref :=
    hget ▸ List.getElem_mem hlen
  exact ⟨hbd, hli, hget, hmem, ha.lits_lt cref href hng _ hmem⟩

public theorem cc_drop_false_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cl : List Nat} {drop : Nat}
    (hw : CoreWitnessInv F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    (hcl : (cnfOfClauses F_cur).EntailsClause (cnfClause cl))
    (hlt : drop < 2 * h.cur_vars.toNat) (hff : vs.values[drop]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (cl.filter (· != drop))) := by
  have hvs := level0ValsSound_of_core hw hl0
  exact fwd_filter_drop_entails hcl (hvs.false_sound drop hlt hff)

public theorem cc_denseWatches_of_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) (hdm : h.dense_mode ≠ 0#64) :
    DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
  have hm := hw.watches
  unfold ModeWatchesInv at hm
  simp only [hdm, ↓reduceIte] at hm
  exact hm

public theorem cc_modeWatches_of_dense {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)} (hdm : dm ≠ 0#64)
    (hd : DenseWatchesInv F_cur cv al wl ar wvec wstk) :
    ModeWatchesInv F_cur cv al wl dm ar wvec wstk := by
  unfold ModeWatchesInv; simp only [hdm, ↓reduceIte]; exact hd

/-! ## 3. State-Transition Helpers (`CcStateOk`) -/

public theorem cc_mark_garb_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals} {cref : Nat}
      {hdr : BitVec 32}
    {ag' fsc' : BitVec 64}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref) :
    let h' := (h.set_arena_garbage ag').set_fwd_sub_cnt fsc'
    let vs' := { vs with arena := vs.arena.set cref (hdr ||| 0x00080000#32) }
    CcStateOk F0 F_cur h0 refs0 gu23 h' vs' := by
  intro h' vs'
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  have hal' : h.arena_len.toNat ≤ vs.arena.length := by
    have h1 := hb.arena_len_le
    have h2 : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
    omega
  subst hhdr
  have hmg := arenaClausesInv_markGarb hal' hw.arena href
  have hfr' : ForwardDenseFrame h0 h' := hfr.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, hfr.cur_level_zero⟩
  have hb' : DenseHdrBounds h' := { hb with max_vars_lt := hb.max_vars_lt }
  have hlen' : ArrLensOk h' checkClauseArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := h) (h' := h') rfl]
    cases a with
    | arena =>
      change (vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32)).length =
        expectedArrLen h .arena
      rw [List.length_set]; exact hlen .arena ha
    | _ => exact hlen _ ha
  have hwat' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk :=
    modeWatchesInv_congr_refs hmg.1 hw.watches
  have hw' := coreWitnessInv_update_arena_watches_lvl0 (h' := h') (vs' := vs') hw
    hfr.cur_level_zero rfl hfr.cur_level_zero rfl hw.inconsistent_sound
    rfl rfl rfl rfl rfl rfl hmg.2.1 hwat'
    (arenaLargeSrchOk_markGarb hal' hw.arena href hw.srch_ok)
  exact ⟨hfr', hb', hlen', hw', hlm, hmg.2.2.1 hnd, hmg.1.trans hrefs, hgu23⟩

public theorem cc_set_flags_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
      {fl' : List (BitVec 32)}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) (hfl : fl'.length = h.max_vars.toNat) :
    CcStateOk F0 F_cur h0 refs0 gu23 h { vs with flags := fl' } := by
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  let vs' := { vs with flags := fl' }
  have hlen' : ArrLensOk h checkClauseArrs vs' := fun a ha => by
    cases a with
    | flags => exact hfl
    | _ => exact hlen _ ha
  have hw' := coreWitnessInv_congr (h' := h) (vs' := vs') hw rfl rfl rfl rfl rfl rfl
    hw.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hfr, hb, hlen', hw', hlm, hnd, hrefs, hgu23⟩

public theorem cc_set_tmp_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
      {tmp' : List (BitVec 32)}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) (htmp : tmp'.length = h.max_vars.toNat) :
    CcStateOk F0 F_cur h0 refs0 gu23 h { vs with tmp_lits := tmp' } := by
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  let vs' := { vs with tmp_lits := tmp' }
  have hlen' : ArrLensOk h checkClauseArrs vs' := fun a ha => by
    cases a with
    | tmp_lits => exact htmp
    | _ => exact hlen _ ha
  have hw' := coreWitnessInv_congr (h' := h) (vs' := vs') hw rfl rfl rfl rfl rfl rfl
    hw.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hfr, hb, hlen', hw', hlm, hnd, hrefs, hgu23⟩

public theorem cc_set_fwd_str_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
      (fsc' : BitVec 64)
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) :
    CcStateOk F0 F_cur h0 refs0 gu23 (h.set_fwd_str_cnt fsc') vs := by
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  let h' := h.set_fwd_str_cnt fsc'
  exact ⟨hfr.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      hfr.cur_level_zero⟩,
    { hb with max_vars_lt := hb.max_vars_lt },
    fun a ha => by rw [expectedArrLen_congr_hdr (h := h) (h' := h') rfl]; exact hlen a ha,
    coreWitnessInv_congr (h' := h') (vs' := vs) hw rfl rfl rfl rfl rfl rfl hw.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hlm, hnd, hrefs, hgu23⟩

public theorem cc_set_fwd_sub_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
      (fsc' : BitVec 64)
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) :
    CcStateOk F0 F_cur h0 refs0 gu23 (h.set_fwd_sub_cnt fsc') vs := by
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  let h' := h.set_fwd_sub_cnt fsc'
  exact ⟨hfr.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      hfr.cur_level_zero⟩,
    { hb with max_vars_lt := hb.max_vars_lt },
    fun a ha => by rw [expectedArrLen_congr_hdr (h := h) (h' := h') rfl]; exact hlen a ha,
    coreWitnessInv_congr (h' := h') (vs' := vs) hw rfl rfl rfl rfl rfl rfl hw.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hlm, hnd, hrefs, hgu23⟩

public theorem cc_set_inc_unsat_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) (huns : (cnfOfClauses F_cur).Unsat) :
    CcStateOk F0 F_cur h0 refs0 gu23 (h.set_inconsistent 1#64) vs ∧ F0.Unsat := by
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  let h' := h.set_inconsistent 1#64
  refine ⟨⟨hfr.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      hfr.cur_level_zero⟩,
    denseHdrBounds_set_inconsistent hb 1#64,
    fun a ha => by rw [expectedArrLen_congr_hdr (h := h) (h' := h') rfl]; exact hlen a ha,
    coreWitnessInv_congr (h' := h') (vs' := vs) hw rfl rfl rfl rfl rfl rfl (fun _ => huns)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hlm, hnd, hrefs, hgu23⟩, hw.ext_sound.2 huns⟩

public theorem cc_dec_count_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
      (chdr : BitVec 32)
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) :
    CcStateOk F0 F_cur h0 refs0 gu23 (decClauseCountHdr h chdr) vs := by
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  unfold decClauseCountHdr; cases h
  split
  · exact ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩
  · split
    · split
      · refine ⟨hfr.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
            hfr.cur_level_zero⟩,
          { hb with max_vars_lt := hb.max_vars_lt },
          fun a ha => by
            rw [expectedArrLen_congr_hdr (h' := FullHdr.set_num_redundant _ _) rfl]
            exact hlen a ha,
          coreWitnessInv_congr (h' := FullHdr.set_num_redundant _ _) (vs' := vs) hw rfl rfl rfl
            rfl rfl rfl hw.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl,
          hlm, hnd, hrefs, hgu23⟩
      · exact ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩
    · split
      · refine ⟨hfr.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
            hfr.cur_level_zero⟩,
          { hb with max_vars_lt := hb.max_vars_lt },
          fun a ha => by
            rw [expectedArrLen_congr_hdr (h' := FullHdr.set_num_irred _ _) rfl]
            exact hlen a ha,
          coreWitnessInv_congr (h' := FullHdr.set_num_irred _ _) (vs' := vs) hw rfl rfl rfl
            rfl rfl rfl hw.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl,
          hlm, hnd, hrefs, hgu23⟩
      · exact ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩

public theorem cc_assign_unit_pre {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) :
    AssignUnitOk F0 F_cur h vs := by
  obtain ⟨_, hb, hlen, hw, _, _, _⟩ := hok
  exact ⟨hb.max_vars_lt, hb.cur_vars_le, hb.trail_end_le, hb.propagated_le,
    h.cur_level.isLt, arrLensOk_mono assignUnitArrs_sub_checkClause hlen,
    coreWitnessInv_to_clauseTrailOk hw⟩

public theorem cc_assign_unit_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs vs' : ArrVals}
    {te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64}
    {lit : BitVec 32} {ok : Bool}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (hpost : AssignUnitPost F0 F_cur h
      (assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql')
      vs vs' lit ok) :
    CcStateOk F0 F_cur h0 refs0 gu23
      (assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql') vs' := by
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  let h' := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  have har_eq : vs'.arena = vs.arena := hpost.unowned_eq .arena (by decide)
  have hwv_eq : vs'.watch_vec = vs.watch_vec := hpost.unowned_eq .watch_vec (by decide)
  have hws_eq : vs'.watch_stk = vs.watch_stk := hpost.unowned_eq .watch_stk (by decide)
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hpost.unowned_eq .lit_mark (by decide)
  have hgu_eq : vs'.glue_used = vs.glue_used := hpost.unowned_eq .glue_used (by decide)
  have hfr' := hfr.trans (forwardDenseFrame_of_assignUnitHdr te' prop' cl' unass' unfl' inc' ta'
    ba' hl' qsi' qss' qf' ql' hpost.cur_level_zero)
  have hb' : DenseHdrBounds h' :=
    { hb with
      trail_end_le := hpost.ok_post.trail_end_le
      propagated_le := hpost.ok_post.propagated_le }
  have hlen' : ArrLensOk h' checkClauseArrs vs' := fun a ha => by
    by_cases hmem : a ∈ assignUnitArrs
    · exact hpost.ok_post.arr_lens a hmem
    · rw [hpost.unowned_eq a hmem, expectedArrLen_congr_hdr (h := h) (h' := h') rfl]
      exact hlen a ha
  have hw' := coreWitnessInv_of_clauseTrailOk_lvl0 hpost.ok_post.trail_ok hpost.cur_level_zero
    (har_eq.symm ▸ hw.arena) (har_eq.symm ▸ hwv_eq.symm ▸ hws_eq.symm ▸ hw.watches)
    (har_eq.symm ▸ hw.srch_ok)
  exact ⟨hfr', hb', hlen', hw', hlm_eq.symm ▸ hlm, har_eq.symm ▸ hnd, har_eq.symm ▸ hrefs,
    by rw [hgu_eq]; exact hgu23⟩

public theorem cc_add_bin_pre {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) :
    AddBinOk F0 F_cur h vs := by
  obtain ⟨hfr, hb, hlen, hw, _, _, _⟩ := hok
  exact ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le, hb.trail_end_le, hb.propagated_le,
    hfr.cur_level_zero, arrLensOk_mono addBinArrs_sub_checkClause hlen,
    coreWitnessInv_to_clauseTrailOk hw, modeWatchesInv_layout hw.watches⟩

public theorem cc_add_bin_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs vs' : ArrVals}
    {r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (hpost : AddBinPost F0 F_cur h
      (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') vs vs' r) :
    CcStateOk F0 F_cur h0 refs0 gu23
      (addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') vs' := by
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
  have har_eq : vs'.arena = vs.arena := hpost.unowned_eq .arena (by decide)
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hpost.unowned_eq .lit_mark (by decide)
  have hgu_eq : vs'.glue_used[23]? = vs.glue_used[23]? := hpost.glue_used_23_eq
  have hfr' := hfr.trans (forwardDenseFrame_of_addBinHdr te' unass' unfl' wlen' wu' nb' oom' inc'
    qsi' qss' qf' ql' hl' hfr.cur_level_zero)
  have hb' : DenseHdrBounds h' :=
    { hb with
      wlen_le := hpost.ok.wlen_le
      trail_end_le := hpost.ok.trail_end_le
      propagated_le := hpost.ok.propagated_le }
  have hlen' : ArrLensOk h' checkClauseArrs vs' := fun a ha => by
    by_cases hmem : a ∈ addBinArrs
    · exact hpost.ok.arr_lens a hmem
    · rw [hpost.unowned_eq a hmem, expectedArrLen_congr_hdr (h := h) (h' := h') rfl]
      exact hlen a ha
  have hwat' := modeWatchesInv_of_bin_extend hw.watches hpost.ok.layout hpost.watch_ext
  have hw' := coreWitnessInv_of_clauseTrailOk_lvl0 hpost.ok.trail_ok hfr.cur_level_zero
    (har_eq.symm ▸ hw.arena) (har_eq.symm ▸ hwat') (har_eq.symm ▸ hw.srch_ok)
  exact ⟨hfr', hb', hlen', hw', hlm_eq.symm ▸ hlm, har_eq.symm ▸ hnd, har_eq.symm ▸ hrefs,
    by rw [hgu_eq]; exact hgu23⟩

public theorem cc_call_mark_rem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {cref : BitVec 32}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hm : CcMem F hp h vs R m)
    (hK : ∀ fl' m', fl'.length = h.max_vars.toNat →
      CcStateOk F0 F_cur h0 refs0 gu23 h { vs with flags := fl' } →
      CcMem F hp h { vs with flags := fl' } R m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kissat_forward_mark_removed_clause"
      (Arg.var hp, Arg.var cref, ()) k) m := by
  have hb := hok.2.1; have hlen := hok.2.2.1; have hw := hok.2.2.2.1
  have hwf := hw.arena.refs_wf cref.toNat href
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hcarv := cc_carve_sub ccMarkRemArrs_sub ccMarkRemArrs_nodup hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hcarv
  refine wp_call_of_spec _ _ (hMarkRem (hp, cref, ()) m _ X ?_)
  refine ⟨h, vs.arena, vs.values, vs.flags,
    ArrSet h (checkClauseArrs.filter (· ∉ [.arena, .values, .flags])) vs ⋆ R,
    hb.max_vars_lt, hb.arena_cap_lt, hb.cur_vars_le, hb.arena_len_le, har_len,
    hvals_len, hfl_len, by have := hb.arena_len_le; omega, fun _ => by
      unfold arenaClauseSize at hwf
      exact Nat.le_trans hwf.2.2.1 hwf.2.2.2.1,
    by framecalc, fun fl' m1 hfl'_len _ hm1 => ?_⟩
  have hfl' : fl'.length = h.max_vars.toNat := hfl'_len.trans hfl_len
  let vs' := { vs with flags := fl' }
  have hm1' : (Eq (h.At hp) ⋆ ArrSet h [.arena, .values, .flags] vs' ⋆ F hp h ⋆
      (ArrSet h (checkClauseArrs.filter (· ∉ [.arena, .values, .flags])) vs ⋆ R)) m1 := by
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, vs']
    framecalc
  exact hK fl' m1 hfl' (cc_set_flags_ok hok hfl')
    (cc_uncarve_sub ccMarkRemArrs_sub ccMarkRemArrs_nodup rfl
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm1')

public theorem cc_call_dec_count {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} (hF : FwdFrameOk F) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {hdr : BitVec 32}
    {k : Tup Val [] → Expr Val Cont rs}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) (hm : CcMem F hp h vs R m)
    (hK : ∀ m', let h' := decClauseCountHdr h hdr
      CcStateOk F0 F_cur h0 refs0 gu23 h' vs → CcMem F hp h' vs R m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
      (Arg.var hp, Arg.var hdr, ()) k) m := by
  refine wp_call_of_spec _ _ (hDec (hp, hdr, ()) m _ X ⟨h, ArrSet h checkClauseArrs vs ⋆ R,
    by unfold CcMem at hm; framecalc, fun m' hm' => ?_⟩)
  let h' := decClauseCountHdr h hdr
  have hcfg : h.CfgEq h' := by
    unfold h' decClauseCountHdr; cases h
    split <;> (try split) <;> (try split) <;> rfl
  have hm'' : CcMem F hp h' vs R m' := by
    unfold CcMem
    rw [← ArrSet.congr_hdr hcfg]
    framecalc
  exact hK m' (cc_dec_count_ok hdr hok) hm''

public theorem cc_call_mark_added {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {lit : BitVec 32}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith F))
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs) (hm : CcMem F hp h vs R m)
    (hK : ∀ vs' m', CcStateOk F0 F_cur h0 refs0 gu23 h vs' →
      (∀ a, a ≠ .flags → a ≠ .glue_used → vs' a = vs a) →
      CcMem F hp h vs' R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
      (Arg.var hp, Arg.var lit, ()) k) m := by
  have hb := hok.2.1; have hlen := hok.2.2.1
  have hmv_lt := hb.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_lt : h.cur_vars.toNat < 2 ^ 32 := by have := hb.cur_vars_le; omega
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hcv_fl : h.cur_vars.toNat ≤ vs.flags.length := by have := hb.cur_vars_le; omega
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hcarv := cc_carve_sub ccMarkAddArrs_sub ccMarkAddArrs_nodup hm
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hcarv
  refine wp_call_of_spec _ _ (hMarkAdd (hp, lit, ()) m _ X
    ⟨h, vs.flags, vs.glue_used,
     ArrSet h (checkClauseArrs.filter (· ∉ [.flags, .glue_used])) vs ⋆ R,
     hcv_lt, hcv_fl, hgu_len, by framecalc, ?_⟩)
  by_cases hle : h.cur_vars.toNat ≤ lit.toNat / 2
  · simp only [hle, ↓reduceIte]
    exact hK vs m hok (fun _ _ _ => rfl) hm
  · simp only [hle, ↓reduceIte]
    intro m' hm'
    let v := lit.toNat / 2
    let fv := vs.flags[v]?.getD 0#32
    let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    let fl' := vs.flags.set v (fv ||| 8#32 ||| fbit)
    let gu' := if (fv &&& fbit) = 0#32 then
      extSet64List vs.glue_used 24 (extGet64Val vs.glue_used 24 + 1#64) else vs.glue_used
    let vs' : ArrVals := { vs with flags := fl', glue_used := gu' }
    have hfl'_len : fl'.length = h.max_vars.toNat := by simp [fl', hfl_len]
    have hgu'_len : gu'.length = 64 := by
      dsimp only [gu']; split <;> simp [extSet64List, hgu_len]
    have hlen' : ArrLensOk h checkClauseArrs vs' := fun a ha => by
      cases a with
      | flags => exact hfl'_len
      | glue_used => exact hgu'_len
      | _ => exact hlen _ ha
    have hw' := coreWitnessInv_congr (h' := h) (vs' := vs') hok.2.2.2.1 rfl rfl rfl rfl rfl rfl
      hok.2.2.2.1.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hgu'_23 : vs'.glue_used[23]? = gu23 := by
      change gu'[23]? = gu23
      dsimp only [gu']
      split
      · simp only [extSet64List]
        rw [List.getElem?_set_ne (by decide : 24 + 1 ≠ 23),
          List.getElem?_set_ne (by decide : 24 ≠ 23)]
        exact hok.2.2.2.2.2.2.2
      · exact hok.2.2.2.2.2.2.2
    have hok' : CcStateOk F0 F_cur h0 refs0 gu23 h vs' :=
      ⟨hok.1, hb, hlen', hw', hok.2.2.2.2.1, hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1, hgu'_23⟩
    have hm_u' : (Eq (h.At hp) ⋆ ArrSet h [.flags, .glue_used] vs' ⋆ F hp h ⋆
        (ArrSet h (checkClauseArrs.filter (· ∉ [.flags, .glue_used])) vs ⋆ R)) m' := by
      simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, vs']
      framecalc
    exact hK vs' m' hok'
      (fun a h1 h2 => by cases a <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
      (cc_uncarve_sub ccMarkAddArrs_sub ccMarkAddArrs_nodup rfl
        (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) hm_u')

public theorem cc_flush_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h h' : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs vs' : ArrVals}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (hpfr : DenseFlushFrame h h' vs vs') (hb' : DenseHdrBounds h')
    (hlen_u : ArrLensOk h' denseUnitArrs vs') (hw' : CoreWitnessInv F0 F_cur h' vs')
    (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena) (hl0' : h'.cur_level = 0#64)
    (hout : ∀ a, a ∉ denseUnitArrs → vs' a = vs a) :
    CcStateOk F0 F_cur h0 refs0 gu23 h' vs' := by
  obtain ⟨hfr, _, hlen, _, hlm, _, hrefs, hgu23⟩ := hok
  have hfr' := hfr.trans (ForwardDenseFrame.of_denseFlushFrame hpfr hl0')
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hout .lit_mark (by decide)
  have hgu_eq : vs'.glue_used = vs.glue_used := hout .glue_used (by decide)
  have hmv_eq : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hpfr.hdr.cfg
  have hlen' : ArrLensOk h' checkClauseArrs vs' := fun a ha => by
    by_cases hmem : a ∈ denseUnitArrs
    · exact hlen_u a hmem
    · rw [hout a hmem, expectedArrLen_congr_hdr (h := h) (h' := h') hpfr.hdr.cfg]
      exact hlen a ha
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat = refs0 :=
    hpfr.arena_refs.trans hrefs
  exact
    ⟨hfr', hb', hlen', hw', hmv_eq ▸ hlm_eq.symm ▸ hlm, hnd', hrefs', by rw [hgu_eq]; exact hgu23⟩

public theorem cc_nsz2_garb_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals} {cref : Nat}
    {hdr b0 b1 : BitVec 32} {ag' : BitVec 64}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr : hdr = arenaHdr vs.arena cref) :
    let h' := h.set_arena_garbage ag'
    let ar' := ((vs.arena.set cref ((hdr ||| 0x00080000#32) ||| 0x01000000#32)).set
      (cref + 3) b0).set (cref + 4) b1
    CcStateOk F0 F_cur h0 refs0 gu23 h' { vs with arena := ar' } := by
  intro h' ar'
  let vs' := { vs with arena := ar' }
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  have hal : h.arena_len.toNat ≤ vs.arena.length := by
    have := hb.arena_len_le; have : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
    omega
  subst hhdr
  obtain ⟨ha', hnd', hrefs'⟩ := arenaClausesInv_markGarb_sub_b01 (b0 := b0) (b1 := b1) hal hw.arena
    hnd href
  have hfr' : ForwardDenseFrame h0 h' := hfr.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, hfr.cur_level_zero⟩
  have hlen' : ArrLensOk h' checkClauseArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := h) (h' := h') rfl]
    cases a with
    | arena =>
      change ar'.length = expectedArrLen h .arena
      dsimp only [ar']; simp only [List.length_set]; exact hlen .arena ha
    | _ => exact hlen _ ha
  have hwf := hw.arena.refs_wf cref href
  have hgarb_set : ((ar'[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) = true := by
    dsimp only [ar']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by have := hwf.1; omega), Option.getD_some, bne_iff_ne]
    intro heq
    have := congrArg (BitVec.getLsbD · 19) heq
    simp at this
  have hsrch' := arenaLargeSrchOk_disj_upd hw.arena href hw.srch_ok hrefs'
    (fun idx hidx => by
      have hsz3 := hwf.2.1
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)])
    (fun hf => absurd hgarb_set (by rw [hf]; decide))
  have hwat' := modeWatchesInv_congr_refs hrefs' hw.watches
  have hw' := coreWitnessInv_update_arena_watches_lvl0 (h' := h') (vs' := vs') hw
    hfr.cur_level_zero rfl hfr.cur_level_zero rfl hw.inconsistent_sound
    rfl rfl rfl rfl rfl rfl ha' hwat' hsrch'
  exact ⟨hfr', denseHdrBounds_set_arena_garbage hb ag', hlen', hw', hlm, hnd',
    hrefs'.trans hrefs, hgu23⟩

/-! ## 4. Filter, Copy, and In-Place Shrink Helpers -/

public theorem cc_filter_take_set {tmp : List (BitVec 32)} {cl : List Nat} {nsz i : Nat}
    {li : BitVec 32} {drop : Nat} (hnsz_lt : nsz < tmp.length) (hi_lt : i < cl.length)
    (hget : cl[i]'hi_lt = li.toNat) (hne : li.toNat ≠ drop)
    (hfilt : (tmp.take nsz).map BitVec.toNat = (cl.take i).filter (· != drop)) :
    ((tmp.set nsz li).take (nsz + 1)).map BitVec.toNat = (cl.take (i + 1)).filter (· != drop) := by
  have hlen_set : nsz + 1 ≤ (tmp.set nsz li).length := by simp; omega
  rw [List.take_succ_eq_append_getElem hlen_set, List.map_append, List.map_singleton,
    List.take_set_of_le (Nat.le_refl _), List.getElem_set_self (by simp; omega), hfilt,
    List.take_succ_eq_append_getElem hi_lt, hget, List.filter_append]
  have hbn : (li.toNat != drop) = true := bne_iff_ne.mpr hne
  simp [hbn]

public theorem cc_filter_take_skip {cl : List Nat} {i : Nat} {li : BitVec 32} {drop : Nat}
    (hi_lt : i < cl.length) (hget : cl[i]'hi_lt = li.toNat) (heq : li.toNat = drop) :
    (cl.take (i + 1)).filter (· != drop) = (cl.take i).filter (· != drop) := by
  rw [List.take_succ_eq_append_getElem hi_lt, hget, List.filter_append]
  have hbn : (li.toNat != drop) = false := bne_eq_false_iff_eq.mpr heq
  simp [hbn]

public theorem cc_copy_iter {ar0 ar_c tmp : List (BitVec 32)} {cref ic : Nat}
    (harc : ar_c.length = ar0.length) (hic_ar : cref + ic + 3 < ar_c.length)
    (hic_tmp : ic < tmp.length)
    (hout : ∀ idx, idx < cref + 3 ∨ cref + 3 + ic ≤ idx → ar_c[idx]? = ar0[idx]?)
    (hcopy : ∀ idx < ic, ar_c[cref + 3 + idx]? = tmp[idx]?) :
    let ar' := ar_c.set (cref + ic + 3) (tmp[ic]'hic_tmp)
    ar'.length = ar0.length ∧
    (∀ idx, idx < cref + 3 ∨ cref + 3 + (ic + 1) ≤ idx → ar'[idx]? = ar0[idx]?) ∧
    (∀ idx < ic + 1, ar'[cref + 3 + idx]? = tmp[idx]?) := by
  intro ar'
  refine ⟨by simp [ar', harc], fun idx hidx => by
    dsimp only [ar']; rw [List.getElem?_set_ne (by omega)]; exact hout idx (by omega),
    fun idx hidx => by
    dsimp only [ar']
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with h | h
    · rw [List.getElem?_set_ne (by omega)]; exact hcopy idx h
    · subst h
      have heq : cref + 3 + idx = cref + idx + 3 := by omega
      rw [heq, List.getElem?_set_self hic_ar, List.getElem?_eq_getElem hic_tmp]⟩

public theorem cc_pad_orig {F_cur : List (List Nat)} {cv al cref sz nsz : Nat}
    {ar : List (BitVec 32)} (hal : al ≤ ar.length) (hcv : cv < 2 * dimacsBound)
    (ha : ArenaClausesInv F_cur cv al ar) (href : cref ∈ arenaClauseRefs ar al)
    (hng : arenaClauseGarb ar cref = false) (hsz : arenaClauseSize ar cref = sz) :
    ∀ idx, cref + 3 + nsz ≤ idx → idx < cref + 3 + sz →
      ar[idx]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
  intro idx h1 h2
  have hwf := ha.refs_wf cref href
  have hmem : (ar[idx]?.getD 0#32).toNat ∈ arenaClauseLits ar cref := by
    rw [arenaClauseLits_mem_iff (by omega)]
    exact ⟨idx - (cref + 3), by omega, by rw [show cref + 3 + (idx - (cref + 3)) = idx by omega]⟩
  have hlt := ha.lits_lt cref href hng _ hmem
  have hidx_lt : idx < ar.length := by omega
  rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some] at hlt ⊢
  unfold dimacsBound at hcv
  exact fwd_bv32_ne_sent_of_lt (by omega)

public theorem cc_shrink_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals}
    {ar_c ar' : List (BitVec 32)} {cref sz nsz : Nat} {hdr hdr' : BitVec 32}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref = false)
    (hsz : arenaClauseSize vs.arena cref = sz) (hhdr : hdr = arenaHdr vs.arena cref)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt : nsz < sz) (hlen' : ar'.length = vs.arena.length)
    (harc_len : ar_c.length = vs.arena.length)
    (hout_c : ∀ idx, idx < cref + 3 ∨ cref + 3 + nsz ≤ idx → ar_c[idx]? = vs.arena[idx]?)
    (hcopy_c : ∀ idx < nsz, ar_c[cref + 3 + idx]? = vs.tmp_lits[idx]?)
    (htmp_lt : ∀ l ∈ (vs.tmp_lits.take nsz).map BitVec.toNat, l < 2 * h.cur_vars.toNat)
    (htmp_nd : (((vs.tmp_lits.take nsz).map BitVec.toNat).map (· / 2)).Nodup)
    (htmp_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.tmp_lits.take nsz).map BitVec.toNat)))
    (hhdr_s : hdr' = (if (hdr &&& 0x00800000#32) = 0#32 then hdr ||| 0x00800000#32 else hdr))
    (har_hdr : ar'[cref]? = some hdr')
    (har_srch : ar'[cref + 1]? = some 2#32)
    (har_sz : ar'[cref + 2]? = some (BitVec.ofNat 32 nsz))
    (har_lits : ∀ idx < nsz, ar'[cref + 3 + idx]? = ar_c[cref + 3 + idx]?)
    (har_pad_new : (hdr &&& 0x00800000#32) = 0#32 →
      ar'[cref + 3 + sz - 1]? = some 0xFFFFFFFF#32 ∧
      ∀ idx, cref + 3 + nsz ≤ idx → idx < cref + 3 + sz - 1 → ar'[idx]? = ar_c[idx]?)
    (har_pad_old : (hdr &&& 0x00800000#32) ≠ 0#32 →
      ∀ idx, cref + 3 + nsz ≤ idx → idx < cref + 3 + sz → ar'[idx]? = ar_c[idx]?)
    (har_out : ∀ idx, idx < cref ∨ cref + 3 + sz ≤ idx → ar'[idx]? = ar_c[idx]?) :
    let vs' := { vs with arena := ar' }
    CcStateOk F0 F_cur h0 refs0 gu23 h vs' ∧
    hdr' = arenaHdr ar' cref ∧ arenaClauseSize ar' cref = nsz ∧
    arenaClauseGarb ar' cref = false := by
  intro vs'
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  have hwf := hw.arena.refs_wf cref href
  have hal : h.arena_len.toNat ≤ vs.arena.length := by
    have := hb.arena_len_le; have : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
    omega
  have htmp_len : nsz ≤ vs.tmp_lits.length := by
    have hsz_cv := cc_clause_len_le_cv hal hw.arena hnd href hng
    have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
    have := hb.cur_vars_le; omega
  have hnsz32 : nsz < 2 ^ 32 := by
    have := (vs.arena[cref + 2]?.getD 0#32).isLt; unfold arenaClauseSize at hsz; omega
  have hsz' : arenaClauseSize ar' cref = nsz := by
    unfold arenaClauseSize; rw [har_sz, Option.getD_some, bv32_ofNat_toNat hnsz32]
  have hlits_eq : arenaClauseLits ar' cref = (vs.tmp_lits.take nsz).map BitVec.toNat := by
    refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
    · rw [arenaClauseLits_length (by omega), hsz', List.length_map, List.length_take,
        Nat.min_eq_left htmp_len]
    · have hk : k < nsz := by rw [arenaClauseLits_length (by omega), hsz'] at hk1; exact hk1
      rw [arenaClauseLits_getElem (by omega) (by omega), List.getElem_map, List.getElem_take]
      have heq : ar'[cref + 3 + k]'(by omega) = vs.tmp_lits[k]'(by omega) := by
        have hopt := (har_lits k hk).trans (hcopy_c k hk)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hopt
        exact Option.some.inj hopt
      exact congrArg BitVec.toNat heq
  have hpad := cc_pad_orig (nsz := nsz) hal
    (by have := hb.max_vars_lt; have := hb.cur_vars_le; omega) hw.arena href hng hsz
  have hsh := arenaClausesInv_shrink (nsz := nsz) hal hlen' hw.arena hnd href hnsz3 (by omega)
    (by rw [har_hdr, hhdr_s, hhdr]) har_sz
    (fun h0' => by
      obtain ⟨hs, hr⟩ := har_pad_new (by rw [hhdr]; exact h0')
      exact ⟨by rw [hsz]; exact hs, fun i h1 h2 => by
        rw [hr i h1 (by omega), hout_c i (Or.inr h1)]; exact hpad i h1 (by omega)⟩)
    (fun h1' => fun i h1 h2 => by
      rw [har_pad_old (by rw [hhdr]; exact h1') i h1 (by omega), hout_c i (Or.inr h1)]
      exact hpad i h1 (by omega))
    (fun i hi => by rw [har_out i (by omega), hout_c i (by omega)])
    (by rw [hlits_eq]; exact htmp_lt) (by rw [hlits_eq]; exact htmp_nd)
    (by rw [hlits_eq]; exact htmp_ent)
  have hlen_vs' : ArrLensOk h checkClauseArrs vs' := fun a ha => by
    cases a with
    | arena => exact hlen'.trans (hlen .arena ha)
    | _ => exact hlen _ ha
  have hwat' := modeWatchesInv_congr_refs hsh.2.2 hw.watches
  have hsrch' := arenaLargeSrchOk_disj_upd hw.arena href hw.srch_ok hsh.2.2
    (fun idx hidx => by
      rcases hidx with h1 | h2
      · exact (har_out idx (Or.inl (by omega))).trans (hout_c idx (Or.inl (by omega)))
      · exact (har_out idx (Or.inr (by omega))).trans (hout_c idx (Or.inr (by omega))))
    (fun _ => by
      rw [har_srch, har_sz, Option.getD_some, Option.getD_some, bv32_ofNat_toNat hnsz32]
      change 2 ≤ 2 ∧ 2 < nsz
      omega)
  have hw' := coreWitnessInv_update_arena_watches_lvl0 (h' := h) (vs' := vs') hw
    hfr.cur_level_zero rfl hfr.cur_level_zero rfl hw.inconsistent_sound
    rfl rfl rfl rfl rfl rfl hsh.1 hwat' hsrch'
  have hhdr_eq' : hdr' = arenaHdr ar' cref := by
    unfold arenaHdr; rw [har_hdr, Option.getD_some]
  have hng' : arenaClauseGarb ar' cref = false := by
    unfold arenaClauseGarb; rw [← hhdr_eq', hhdr_s]
    split
    · rw [(fwd_bv32_or_shrk_bits hdr).2, hhdr]; exact hng
    · rw [hhdr]; exact hng
  exact ⟨⟨hfr, hb, hlen_vs', hw', hlm, hsh.2.1, hsh.2.2.trans hrefs, hgu23⟩, hhdr_eq', hsz', hng'⟩

public theorem cc_nsz3_sub_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs : ArrVals} {cref sz : Nat}
      {hdr : BitVec 32}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h vs)
    (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref = false)
    (hsz : arenaClauseSize vs.arena cref = sz) (hhdr : hdr = arenaHdr vs.arena cref) :
    let v' := hdr ||| 0x01000000#32
    let ar' := vs.arena.set cref v'
    CcStateOk F0 F_cur h0 refs0 gu23 h { vs with arena := ar' } ∧
    v' = arenaHdr ar' cref ∧ arenaClauseSize ar' cref = sz ∧
    arenaClauseGarb ar' cref = false := by
  intro v' ar'
  let vs' := { vs with arena := ar' }
  obtain ⟨hfr, hb, hlen, hw, hlm, hnd, hrefs, hgu23⟩ := hok
  have hwf := hw.arena.refs_wf cref href
  have hal : h.arena_len.toNat ≤ vs.arena.length := by
    have := hb.arena_len_le; have : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
    omega
  have hbp := fwd_bit24_or_pres hdr
  have hgb : (v' &&& 0x00080000#32) = (arenaHdr vs.arena cref &&& 0x00080000#32) := by
    rw [← hhdr]; exact hbp.1
  have hsh : (v' &&& 0x00800000#32) = (arenaHdr vs.arena cref &&& 0x00800000#32) := by
    rw [← hhdr]; exact hbp.2
  have hu := arenaClausesInv_update_hdr_pres hal hw.arena href hgb hsh
  have hnd' := arenaVarsNodup_update_hdr_pres hal hw.arena hnd href hgb hsh
  have hper := hu.2.2 cref href
  have hlen' : ArrLensOk h checkClauseArrs vs' := fun a ha => by
    cases a with
    | arena =>
      change ar'.length = expectedArrLen h .arena
      dsimp only [ar']; rw [List.length_set]; exact hlen .arena ha
    | _ => exact hlen _ ha
  have hgb_eq : ((ar'[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) =
      ((vs.arena[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) := by
    dsimp only [ar']
    rw [List.getElem?_set_self (by omega : cref < vs.arena.length), Option.getD_some, hgb]
    unfold arenaHdr; rfl
  have hsrch' := arenaLargeSrchOk_set_hdr_pres hw.arena href hw.srch_ok hu.2.1
    (fun _ hne => List.getElem?_set_ne hne.symm) hgb_eq
  have hwat' := modeWatchesInv_congr_refs hu.2.1 hw.watches
  have hw' := coreWitnessInv_update_arena_watches_lvl0 (h' := h) (vs' := vs') hw
    hfr.cur_level_zero rfl hfr.cur_level_zero rfl hw.inconsistent_sound
    rfl rfl rfl rfl rfl rfl hu.1 hwat' hsrch'
  have hhdr' : v' = arenaHdr ar' cref := by
    unfold arenaHdr; dsimp only [ar']
    rw [List.getElem?_set_self (by omega), Option.getD_some]
  exact ⟨⟨hfr, hb, hlen', hw', hlm, hnd', hu.2.1.trans hrefs, hgu23⟩, hhdr',
    hper.2.1.trans hsz, hper.1.trans hng⟩

/-! ## 5. Mark-Scan Invariant & Step Helper -/

/-- State invariant during the `kissat_forward_scan_literal` loop (`lit_mark` holds `C`'s marks). -/
@[expose] public def CcScanLoopOk (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (refs0 : List Nat) (vs_st : ArrVals) (cref : Nat)
    (lm_cur : List (BitVec 8)) (h : FullHdr) (vs : ArrVals) : Prop :=
  ForwardDenseFrame h0 h ∧ DenseHdrBounds h ∧ ArrLensOk h checkClauseArrs vs ∧
  CoreWitnessInv F0 F_cur h vs ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧
  arenaClauseRefs vs.arena h.arena_len.toNat = refs0 ∧
  vs.values = vs_st.values ∧ vs.lit_mark = lm_cur ∧
  arenaHdr vs.arena cref = arenaHdr vs_st.arena cref ∧
  arenaClauseGarb vs.arena cref = false ∧
  arenaClauseSize vs.arena cref = arenaClauseSize vs_st.arena cref ∧
  arenaClauseLits vs.arena cref = arenaClauseLits vs_st.arena cref ∧
  vs.glue_used[23]? = vs_st.glue_used[23]?

public theorem cc_scan_loop_init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_st : FullHdr} {refs0 : List Nat} {gu23 : Option (BitVec 32)} {vs_st : ArrVals}
      {cref : Nat}
    {lm' : List (BitVec 8)} {ant' : BitVec 64}
    (hok : CcStateOk F0 F_cur h0 refs0 gu23 h_st vs_st)
    (hng : arenaClauseGarb vs_st.arena cref = false)
    (hlm_len : lm'.length = 2 * h_st.max_vars.toNat) :
    CcScanLoopOk F0 F_cur h0 refs0 vs_st cref lm'
      (h_st.set_ant_sz ant') { vs_st with lit_mark := lm' } := by
  obtain ⟨hfr, hb, hlen, hw, _, hnd, hrefs, _⟩ := hok
  let h' := h_st.set_ant_sz ant'
  let vs' := { vs_st with lit_mark := lm' }
  have hfr' : ForwardDenseFrame h0 h' := hfr.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, hfr.cur_level_zero⟩
  have hlen' : ArrLensOk h' checkClauseArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := h_st) (h' := h') rfl]
    cases a with
    | lit_mark => exact hlm_len
    | _ => exact hlen _ ha
  have hw' := coreWitnessInv_congr (h' := h') (vs' := vs') hw rfl rfl rfl rfl rfl rfl
    hw.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hfr', denseHdrBounds_set_ant_sz hb ant', hlen', hw', hnd, hrefs, rfl, rfl, rfl, hng,
    rfl, rfl, rfl⟩

public theorem cc_scan_loop_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {vs_st vs : ArrVals} {cref : Nat}
    {lm_cur : List (BitVec 8)} (ag' wu' ant' ni' nr' : BitVec 64)
    {fl' ar' wvec' wstk' occ' : List (BitVec 32)}
    (hs : CcScanLoopOk F0 F_cur h0 refs0 vs_st cref lm_cur h vs)
    (hdm : h.dense_mode ≠ 0#64)
    (hfl' : fl'.length = h.max_vars.toNat) (har' : ar'.length = h.arena_cap.toNat)
    (hwv' : wvec'.length = 4 * h.max_vars.toNat) (hws' : wstk'.length = h.wcap.toNat)
    (hocc' : occ'.length = 2 * h.max_vars.toNat)
    (ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar')
    (hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar' wvec' wstk')
    (hnd' : ArenaVarsNodup h.arena_len.toNat ar')
    (hrefs' : arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsrch' : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar')
    (hhdr' : arenaHdr ar' cref = arenaHdr vs.arena cref)
    (hng' : arenaClauseGarb ar' cref = false)
    (hsz' : arenaClauseSize ar' cref = arenaClauseSize vs.arena cref)
    (hlits' : arenaClauseLits ar' cref = arenaClauseLits vs.arena cref) :
    let h' := ((((h.set_arena_garbage ag').set_wusable wu').set_ant_sz ant').set_num_irred
      ni').set_num_redundant nr'
    let vs' :=
      { vs with flags := fl', arena := ar', watch_vec := wvec', watch_stk := wstk',
                work_stk2 := occ' }
    CcScanLoopOk F0 F_cur h0 refs0 vs_st cref lm_cur h' vs' := by
  intro h' vs'
  obtain ⟨hfr, hb, hlen, hw, _, hrefs, hval, hlm, hhdr, _, hsz, hlits, hgu23⟩ := hs
  have hfr' : ForwardDenseFrame h0 h' := hfr.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, hfr.cur_level_zero⟩
  have hb' : DenseHdrBounds h' :=
    { denseHdrBounds_set_ant_sz (denseHdrBounds_set_wusable
        (denseHdrBounds_set_arena_garbage hb ag') wu') ant' with max_vars_lt := hb.max_vars_lt }
  have hlen' : ArrLensOk h' checkClauseArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := h) (h' := h') rfl]
    cases a with
    | flags => exact hfl'
    | arena => exact har'
    | watch_vec => exact hwv'
    | watch_stk => exact hws'
    | work_stk2 => exact hocc'
    | _ => exact hlen _ ha
  have hwat' := cc_modeWatches_of_dense hdm hdw'
  have hw' := coreWitnessInv_update_arena_watches_lvl0 (h' := h') (vs' := vs') hw
    hfr.cur_level_zero rfl hfr.cur_level_zero rfl hw.inconsistent_sound
    rfl rfl rfl rfl rfl rfl ha' hwat' hsrch'
  exact ⟨hfr', hb', hlen', hw', hnd', hrefs'.trans hrefs, hval, hlm, hhdr'.trans hhdr, hng',
    hsz'.trans hsz, hlits'.trans hlits, hgu23⟩

public theorem cc_scan_loop_finish {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {refs0 : List Nat} {vs_st vs : ArrVals} {cref : Nat}
    {lm_cur lm_clr : List (BitVec 8)}
    (hs : CcScanLoopOk F0 F_cur h0 refs0 vs_st cref lm_cur h vs)
    (hlm_len : lm_clr.length = 2 * h.max_vars.toNat)
    (hlm_clr : LitMarksClear h.max_vars.toNat lm_clr) :
    CcStateOk F0 F_cur h0 refs0 vs_st.glue_used[23]? h { vs with lit_mark := lm_clr } := by
  obtain ⟨hfr, hb, hlen, hw, hnd, hrefs, _, _, _, _, _, _, hgu23⟩ := hs
  let vs' := { vs with lit_mark := lm_clr }
  have hlen' : ArrLensOk h checkClauseArrs vs' := fun a ha => by
    cases a with
    | lit_mark => exact hlm_len
    | _ => exact hlen _ ha
  have hw' := coreWitnessInv_congr (h' := h) (vs' := vs') hw rfl rfl rfl rfl rfl rfl
    hw.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hfr, hb, hlen', hw', hlm_clr, hnd, hrefs, hgu23⟩

/-! ## 6. Shared AST Shorthands & Literal-Mark Clear Helper (`cc_lm_clear_wp`) -/

public abbrev ccQL {ts rs : List Ty} (op : OpCode ts rs) (args : Tup (Arg Val) ts)
    (k : Tup Val rs → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ { sig := ts, code := op, args := args } k

public abbrev ccQA64 (a b : Arg Val i64) := ccQL (OpCode.add i64) (a, b, ())
public abbrev ccQS64 (a b : Arg Val i64) := ccQL (OpCode.sub i64) (a, b, ())
public abbrev ccQM64 (a b : Arg Val i64) := ccQL (OpCode.mul i64) (a, b, ())
public abbrev ccQShl (a b : Arg Val i64) := ccQL (OpCode.shl i64) (a, b, ())
public abbrev ccQA32 (a b : Arg Val i32) := ccQL (OpCode.add i32) (a, b, ())
public abbrev ccQO32 (a b : Arg Val i32) := ccQL (OpCode.or i32) (a, b, ())
public abbrev ccQN32 (a b : Arg Val i32) := ccQL (OpCode.and i32) (a, b, ())
public abbrev ccQX32 (a b : Arg Val i32) := ccQL (OpCode.xor i32) (a, b, ())
public abbrev ccQZ32 (a : Arg Val i32) := ccQL (OpCode.zext 32 64) (a, ())
public abbrev ccQSx (a : Arg Val i32) := ccQL (OpCode.sext 32 64) (a, ())
public abbrev ccQTr (a : Arg Val i32) := ccQL (OpCode.trunc 32 8) (a, ())
public abbrev ccQC32 (c : CmpOp) (a b : Arg Val i32) :=
  ccQL (OpCode.cmp c i32 Ty.bool rfl) (a, b, ())
public abbrev ccQC64 (c : CmpOp) (a b : Arg Val i64) :=
  ccQL (OpCode.cmp c i64 Ty.bool rfl) (a, b, ())

public abbrev ccLmClearAst (arPtr lmPtr : BitVec 64) (cref sz : Val i32)
    (cont : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32]]) (fun Ju => Blocks.cons (fun p =>
    ccQC32 .ult (Arg.var p.1) (Arg.var sz) fun p1 => Expr.jnz (Arg.var p1.1)
      (ccQZ32 (Arg.var cref) fun p2 => ccQA64 (Arg.var p2.1) (Arg.imm 3) fun p3 =>
      ccQZ32 (Arg.var p.1) fun p4 => ccQA64 (Arg.var p3.1) (Arg.var p4.1) fun p5 =>
      ccQM64 (Arg.var p5.1) (Arg.imm 4) fun p6 => ccQA64 (Arg.var arPtr) (Arg.var p6.1) fun p7 =>
      Expr.load i32 (Arg.var p7.1) fun ld =>
      ccQZ32 (Arg.var ld) fun p8 => ccQA64 (Arg.var lmPtr) (Arg.var p8.1) fun p9 =>
      ccQTr (Arg.imm 0) fun p10 => Expr.store (Arg.var p10.1) (Arg.var p9.1)
        (ccQA32 (Arg.var p.1) (Arg.imm 1) fun p11 => Expr.jump Ju.1 (Arg.var p11.1, ())))
      cont) Blocks.nil)
    fun Ju => Expr.jump Ju.1 (Arg.imm 0, ())

public theorem cc_lm_clear_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F : FwdExtraFrame} {_F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {_refs0 : List Nat} {vs : ArrVals}
    {R : Mem 64 → Prop} {cref sz : BitVec 32} {m : Mem 64} {cont : Expr Val Cont [Ty.bool]}
    (hfr : h0.CfgEq h) (hb : DenseHdrBounds h) (hlen : ArrLensOk h checkClauseArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hsz : arenaClauseSize vs.arena cref.toNat = sz.toNat)
    (hlm_sub : ∀ x < 2 * h.max_vars.toNat,
      vs.lit_mark[x]?.getD 0#8 ≠ 0#8 → x ∈ arenaClauseLits vs.arena cref.toNat)
    (hm : CcMem F hp h vs R m)
    (hK : ∀ lm' m', lm'.length = 2 * h.max_vars.toNat →
      LitMarksClear h.max_vars.toNat lm' →
      CcMem F hp h { vs with lit_mark := lm' } R m' → wp Γ Q X cont m') :
    wp Γ Q X (ccLmClearAst h0.arena h0.lit_mark cref sz cont) m := by
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hal : h.arena_len.toNat ≤ vs.arena.length := by have := hb.arena_len_le; omega
  have hwf := ha.refs_wf cref.toNat href
  have hcl_len : (arenaClauseLits vs.arena cref.toNat).length = sz.toNat := by
    rw [arenaClauseLits_length (by omega), hsz]
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hm_c := cc_carve_body hfr hm
  unfold ccLmClearAst
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 8)) (fun s => s.1)
    (fun s => sz.toNat - s.1.toNat)
    (fun (iu, lmu) mu => lmu.length = 2 * h.max_vars.toNat ∧ iu.toNat ≤ sz.toNat ∧
      (∀ x < 2 * h.max_vars.toNat, lmu[x]?.getD 0#8 ≠ 0#8 →
        x ∈ (arenaClauseLits vs.arena cref.toNat).drop iu.toNat) ∧
      CcBodyMem F hp h0 h vs.arena vs.flags vs.watch_vec vs.tmp_lits vs.values lmu vs R mu)
    ?_ ?_
  · intro _ hLu
    sym => fsteps_nogrp; ftactic =>
      exact hLu (0#32, vs.lit_mark) m ⟨hlm_len, Nat.zero_le _, fun x hx hnz => by
        rw [show (0#32).toNat = 0 from rfl, List.drop_zero]; exact hlm_sub x hx hnz, hm_c⟩
  · rintro _ ⟨iu, lmu⟩ mu ⟨hlmu, hiu_le, hrem_lm, hmu⟩ hLu
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hiu_lt : iu.toNat < sz.toNat := by assumption
          obtain ⟨_, hcri, hli_get, _, hli_lt⟩ := cc_lit_at hal ha href hng hsz hiu_lt
          have hli_lm : (vs.arena[cref.toNat + iu.toNat + 3]'hcri).toNat < lmu.length := by
            have := hb.cur_vars_le; omega
          have hiu1 := cc_add1_bv32 (i := iu) (by omega)
          have hlm_next := litMark_clear_step hlmu (by omega) hli_get hrem_lm
          sym => fsteps_nogrp; ftactic =>
            exact hLu (iu + 1#32, lmu.set (vs.arena[cref.toNat + iu.toNat + 3]'hcri).toNat 0#8) _
              (by dsimp only; omega)
              ⟨by simp [hlmu], by omega, by rw [hiu1]; exact hlm_next, by framecalc⟩
      · ftactic =>
          have hiu_eq : iu.toNat = sz.toNat := by omega
          have hlm_clr : LitMarksClear h.max_vars.toNat lmu :=
            fun x hx => Classical.byContradiction fun hnz => by
              have hmem := hrem_lm x hx hnz
              rw [hiu_eq, ← hcl_len, List.drop_length] at hmem
              cases hmem
          exact hK lmu mu hlmu hlm_clr (cc_uncarve_body_mod hfr
            (fun a ha' => by cases a <;> first | rfl | exact absurd (by decide) ha') hmu)

/-! ## 7. Scan-Literal Loop Sub-Proof (`cc_scan_loop_wp`) -/

public abbrev ccScanLoopAst (hp arPtr flPtr valsPtr : BitVec 64)
    (cref sz : Val i32) (Js : Cont [i32, .bool, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32, i32]]) (fun Js1 => Blocks.cons (fun p24 =>
    ccQC32 .ult (Arg.var p24.1) (Arg.var sz) fun p25 =>
    Expr.jnz (Arg.var p25.1)
      (Expr.jnz (Arg.imm false)
        (Expr.jump Js (Arg.var p24.1, Arg.imm false, Arg.var p24.2.1, ()))
        (ccQZ32 (Arg.var cref) fun p26 => ccQA64 (Arg.var p26.1) (Arg.imm 3) fun p27 =>
        ccQZ32 (Arg.var p24.1) fun p28 => ccQA64 (Arg.var p27.1) (Arg.var p28.1) fun p29 =>
        ccQM64 (Arg.var p29.1) (Arg.imm 4) fun p30 =>
        ccQA64 (Arg.var arPtr) (Arg.var p30.1) fun p31 =>
        Expr.load i32 (Arg.var p31.1) fun ld =>
        Expr.group (sig := [[.bool, i32]]) (fun _ => Blocks.cons (fun p =>
          ccQA32 (Arg.var p24.1) (Arg.imm 1) fun p32 =>
          Expr.jump Js1.1 (Arg.var p32.1, Arg.var p.2.1, ())) Blocks.nil) fun Js2 =>
        ccQL (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p33 =>
        ccQZ32 (Arg.var p33.1) fun p34 => ccQM64 (Arg.var p34.1) (Arg.imm 4) fun p35 =>
        ccQA64 (Arg.var flPtr) (Arg.var p35.1) fun p36 =>
        Expr.load i32 (Arg.var p36.1) fun ldf =>
        ccQN32 (Arg.var ldf) (Arg.imm 1) fun p37 =>
        ccQC32 .ne (Arg.var p37.1) (Arg.imm 0) fun p38 =>
        Expr.jnz (Arg.var p38.1)
          (ccQZ32 (Arg.var ld) fun p39 => ccQA64 (Arg.var valsPtr) (Arg.var p39.1) fun p40 =>
          Expr.load i8 (Arg.var p40.1) fun ldv =>
          ccQTr (Arg.imm 0) fun p41 =>
          ccQL (OpCode.sext 8 32) (Arg.var ldv, ()) fun p42 =>
          ccQL (OpCode.sext 8 32) (Arg.var p41.1, ()) fun p43 =>
          ccQC32 .eq (Arg.var p42.1) (Arg.var p43.1) fun p44 =>
          Expr.jnz (Arg.var p44.1)
            (Expr.call (as := [i64, i32, i32, i32, .bool]) (bs := [i32])
              "kissat_forward_scan_literal"
              (Arg.var hp, Arg.var cref, Arg.var sz, Arg.var ld, Arg.imm true, ()) fun r1 =>
            ccQC32 .eq (Arg.var r1.1) (Arg.imm 4294967294) fun p45 =>
            Expr.jnz (Arg.var p45.1)
              (Expr.jump Js (Arg.var p24.1, Arg.imm true, Arg.var p24.2.1, ()))
              (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pd1 =>
                ccQX32 (Arg.var ld) (Arg.imm 1) fun ln =>
                Expr.call (as := [i64, i32, i32, i32, .bool]) (bs := [i32])
                  "kissat_forward_scan_literal"
                  (Arg.var hp, Arg.var cref, Arg.var sz, Arg.var ln.1, Arg.imm false, ()) fun r2 =>
                ccQC32 .eq (Arg.var r2.1) (Arg.imm 4294967294) fun p46 =>
                Expr.jnz (Arg.var p46.1)
                  (Expr.jump Js (Arg.var p24.1, Arg.imm true, Arg.var pd1.1, ()))
                  (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pd2 =>
                    Expr.jump Js2.1 (Arg.imm false, Arg.var pd2.1, ())) Blocks.nil) fun Jd2 =>
                  ccQC32 .ne (Arg.var r2.1) (Arg.imm 4294967295) fun p47 =>
                  Expr.jnz (Arg.var p47.1) (Expr.jump Jd2.1 (Arg.var r2.1, ()))
                    (Expr.jump Jd2.1 (Arg.var pd1.1, ())))) Blocks.nil) fun Jd1 =>
              ccQC32 .ne (Arg.var r1.1) (Arg.imm 4294967295) fun p48 =>
              Expr.jnz (Arg.var p48.1) (Expr.jump Jd1.1 (Arg.var r1.1, ()))
                (Expr.jump Jd1.1 (Arg.var p24.2.1, ()))))
            (Expr.jump Js2.1 (Arg.imm false, Arg.var p24.2.1, ())))
          (Expr.jump Js2.1 (Arg.imm false, Arg.var p24.2.1, ()))))
      (Expr.jump Js (Arg.var p24.1, Arg.imm false, Arg.var p24.2.1, ()))) Blocks.nil)
    fun Js1 => Expr.jump Js1.1 (Arg.imm 0, Arg.imm 4294967295, ())

public theorem cc_scan_loop_wp (Γ : Env) (F : FwdExtraFrame)
    (hScan : Γ.Has "kissat_forward_scan_literal" (forwardScanLiteralSpecWith F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h_st : FullHdr}
    {refs0 : List Nat} {vs_st : ArrVals} {R : Mem 64 → Prop} {cref sz : BitVec 32}
    {m1 : Mem 64} {Q : Post [Ty.bool]} {X : XPost} {Js : Cont [i32, .bool, i32]}
    (hfr_st : ForwardDenseFrame h0 h_st) (hb_st : DenseHdrBounds h_st)
    (hlen_st : ArrLensOk h_st checkClauseArrs vs_st)
    (hw_st : CoreWitnessInv F0 F_cur h_st vs_st)
    (hnd_st : ArenaVarsNodup h_st.arena_len.toNat vs_st.arena)
    (hrefs_st : arenaClauseRefs vs_st.arena h_st.arena_len.toNat = refs0)
    (hdm0 : h0.dense_mode ≠ 0#64) (hsz3 : 3 ≤ sz.toNat)
    (href : cref.toNat ∈ arenaClauseRefs vs_st.arena h_st.arena_len.toNat)
    (hng : arenaClauseGarb vs_st.arena cref.toNat = false)
    (hsz : arenaClauseSize vs_st.arena cref.toNat = sz.toNat)
    (hlm_iff : ∀ x < 2 * h_st.max_vars.toNat,
      vs_st.lit_mark[x]?.getD 0#8 ≠ 0#8 → x ∈ arenaClauseLits vs_st.arena cref.toNat)
    (hm1 : CcMem F hp h_st vs_st R m1)
    (hJs : ∀ (i_f : BitVec 32) (sub_b : Bool) (drop_f : BitVec 32)
      (hf : FullHdr) (vsf : ArrVals) (mf : Mem 64),
      CcScanLoopOk F0 F_cur h0 refs0 vs_st cref.toNat vs_st.lit_mark hf vsf →
      (sub_b = false → drop_f ≠ 0xFFFFFFFF#32 →
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((arenaClauseLits vs_st.arena cref.toNat).filter (· != drop_f.toNat))) ∧
        drop_f.toNat < 2 * h_st.cur_vars.toNat ∧
        vs_st.lit_mark[drop_f.toNat]?.getD 0#8 ≠ 0#8) →
      CcMem F hp hf vsf R mf → Js (i_f, sub_b, drop_f, ()) mf) :
    wp Γ Q X (ccScanLoopAst hp h0.arena h0.flags h0.values cref sz Js) m1 := by
  have hcfg_st : h0.CfgEq h_st := hfr_st.hdr.cfg
  have hac_lt := hb_st.arena_cap_lt; have hmv_lt := hb_st.max_vars_lt
  unfold dimacsBound at hac_lt hmv_lt
  have hlm_len0 : vs_st.lit_mark.length = 2 * h_st.max_vars.toNat := hlen_st .lit_mark (by decide)
  have hms0 : CcScanLoopOk F0 F_cur h0 refs0 vs_st cref.toNat vs_st.lit_mark h_st vs_st :=
    ⟨hfr_st, hb_st, hlen_st, hw_st, hnd_st, hrefs_st,
     rfl, rfl, rfl, hng, rfl, rfl, rfl⟩
  let DropOk : BitVec 32 → Prop := fun d => d ≠ 0xFFFFFFFF#32 →
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits vs_st.arena cref.toNat).filter (· != d.toNat))) ∧
    d.toNat < 2 * h_st.cur_vars.toNat ∧
    vs_st.lit_mark[d.toNat]?.getD 0#8 ≠ 0#8
  let LpSt := BitVec 32 × BitVec 32 × FullHdr × ArrVals
  unfold ccScanLoopAst
  refine wp_while_state (ts := [i32, i32]) (α := LpSt)
    (fun s => (s.1, s.2.1, ())) (fun s => sz.toNat - s.1.toNat)
    (fun (is, drop_s, hs, vss) m_s =>
      is.toNat ≤ sz.toNat ∧ DropOk drop_s ∧
      CcScanLoopOk F0 F_cur h0 refs0 vs_st cref.toNat vs_st.lit_mark hs vss ∧
      CcMem F hp hs vss R m_s) ?_ ?_
  · intro _ hLs
    sym => fsteps_nogrp; ftactic =>
      exact hLs (0#32, 0xFFFFFFFF#32, h_st, vs_st) m1
        ⟨Nat.zero_le _, fun h => absurd rfl h, hms0, hm1⟩
  · rintro _ ⟨is, drop_s, hs, vss⟩ m_s ⟨his_le, hdrop_s, hms_s, hm_s⟩ hLs
    rw [Blocks.get_here]; dsimp only
    have hcfg_s : h0.CfgEq hs := hms_s.1.hdr.cfg
    have hcv_s : hs.cur_vars = h_st.cur_vars := hms_s.1.hdr.cur_vars.trans hfr_st.hdr.cur_vars.symm
    have hdm_s : hs.dense_mode ≠ 0#64 := by rw [hms_s.1.dense_mode]; exact hdm0
    have hal_s : hs.arena_len.toNat ≤ vss.arena.length := by
      have := hms_s.2.1.arena_len_le
      have : vss.arena.length = hs.arena_cap.toNat := hms_s.2.2.1 .arena (by decide); omega
    have href_s : cref.toNat ∈ arenaClauseRefs vss.arena hs.arena_len.toNat := by
      rw [hms_s.2.2.2.2.2.1, ← hrefs_st]; exact href
    have hsz_s : arenaClauseSize vss.arena cref.toNat = sz.toNat :=
      hms_s.2.2.2.2.2.2.2.2.2.2.1.trans hsz
    have hlits_s : arenaClauseLits vss.arena cref.toNat =
        arenaClauseLits vs_st.arena cref.toNat := hms_s.2.2.2.2.2.2.2.2.2.2.2.1
    have hng_s := hms_s.2.2.2.2.2.2.2.2.2.1
    have hm_sc := cc_carve_body hcfg_s hm_s
    sym =>
      fsteps_nogrp
      · ftactic =>
          have his_lt : is.toNat < sz.toNat := by assumption
          obtain ⟨_, hcri, _, hli_mem, hli_lt⟩ :=
            cc_lit_at hal_s hms_s.2.2.2.1.arena href_s hng_s hsz_s his_lt
          let l_use := vss.arena[cref.toNat + is.toNat + 3]'hcri
          have hfl_len_s : vss.flags.length = hs.max_vars.toNat := hms_s.2.2.1 .flags (by decide)
          have hvals_len_s : vss.values.length = 2 * hs.max_vars.toNat :=
            hms_s.2.2.1 .values (by decide)
          have hl_fl : (l_use >>> (1 : Nat)).toNat < vss.flags.length := by
            dsimp only [l_use]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            have := hms_s.2.1.cur_vars_le; omega
          have hl_vals : l_use.toNat < vss.values.length := by
            dsimp only [l_use]; have := hms_s.2.1.cur_vars_le; omega
          have his1 := cc_add1_bv32 (i := is) (by omega)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state (ts := [.bool, i32]) (α := BitVec 32 × FullHdr × ArrVals)
                (fun x => (false, x.1, ()))
                (fun (drop_f, hf, vsf) mf =>
                  DropOk drop_f ∧
                  CcScanLoopOk F0 F_cur h0 refs0 vs_st cref.toNat vs_st.lit_mark hf vsf ∧
                  CcMem F hp hf vsf R mf) ?_ ?_
              · rintro _ ⟨drop_f, hf, vsf⟩ mf ⟨hdrop_f, hms_f, hm_f⟩
                rw [Blocks.get_here]; dsimp only
                sym => fsteps_nogrp; ftactic =>
                  exact hLs (is + 1#32, drop_f, hf, vsf) mf (by dsimp only; omega)
                    ⟨by omega, hdrop_f, hms_f, hm_f⟩
              · intro _ hJs2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hlm_ss : ∀ x < 2 * hs.cur_vars.toNat,
                          vss.lit_mark[x]?.getD 0#8 ≠ 0#8 →
                            x ∈ arenaClauseLits vss.arena cref.toNat := fun x hx => by
                        rw [hms_s.2.2.2.2.2.2.2.1, hlits_s]
                        exact hlm_iff x (by have := hb_st.cur_vars_le; rw [hcv_s] at hx; omega)
                      have hscan_ok1 : ScanLitOk hs vss.values vss.lit_mark vss.flags
                          vss.arena vss.watch_vec vss.watch_stk vss.work_stk2 :=
                        ⟨hms_s.2.1.max_vars_lt, hms_s.2.1.arena_cap_lt, hms_s.2.1.wcap_lt,
                         hms_s.2.1.cur_vars_le, hms_s.2.1.arena_len_le, hms_s.2.1.wlen_le,
                         hms_s.2.2.1 .values (by decide), hms_s.2.2.1 .lit_mark (by decide),
                         hms_s.2.2.1 .flags (by decide), hms_s.2.2.1 .arena (by decide),
                         hms_s.2.2.1 .watch_vec (by decide), hms_s.2.2.1 .watch_stk (by decide),
                         hms_s.2.2.1 .work_stk2 (by decide), hdm_s⟩
                      refine wp_call_of_spec _ _ (hScan _ m_s _ X ?_)
                      dsimp only [forwardScanLiteralSpecWith, T.vals, Arg.val]
                      refine ⟨hs, F_cur, vss.values, vss.lit_mark, vss.flags, vss.arena,
                        vss.watch_vec, vss.watch_stk, vss.work_stk2, ArrSet hs ccScanRest vss ⋆ R,
                        hscan_ok1, level0ValsSound_of_core hms_s.2.2.2.1 hms_s.1.cur_level_zero,
                        hms_s.2.2.2.1.arena, cc_denseWatches_of_core hms_s.2.2.2.1 hdm_s,
                        hms_s.2.2.2.2.1, hms_s.2.2.2.1.srch_ok, href_s, hng_s, hsz_s.symm,
                        hli_lt, fun _ => hli_mem, hlm_ss, cc_carve_scan hm_s, ?_⟩
                      intro r1 ag1 wu1 ant1 ni1 nr1 fl1 ar1 wv1 ws1 occ1 m1' hok1 ha1 hdw1 hnd1
                        hrefs1 hsrch1 hhdr1 hng1 hsz1 hlits1 hr1 hm1'
                      let h1 := ((((hs.set_arena_garbage ag1).set_wusable wu1).set_ant_sz
                        ant1).set_num_irred ni1).set_num_redundant nr1
                      let vs1 : ArrVals :=
                        { vss with flags := fl1, arena := ar1, watch_vec := wv1, watch_stk := ws1,
                                   work_stk2 := occ1 }
                      have hms1 := cc_scan_loop_step ag1 wu1 ant1 ni1 nr1 hms_s hdm_s hok1.fl_len
                        hok1.ar_len hok1.wvec_len hok1.wstk_len hok1.occ_len ha1 hdw1 hnd1 hrefs1
                        hsrch1 hhdr1 hng1 hsz1 hlits1
                      have hm1_u : CcMem F hp h1 vs1 R m1' :=
                        cc_uncarve_scan (h := hs) (h' := h1) rfl hm1'
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hJs is true drop_s h1 vs1 m1' hms1 (fun _ => hdrop_s) hm1_u
                        · ftactic =>
                            refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                              (fun d => (d, ())) DropOk ?_ ?_
                            · intro _ drop_1 hdrop_1
                              rw [Blocks.get_here]; dsimp only
                              have hln_lt1 : (l_use ^^^ 1#32).toNat < 2 * h1.cur_vars.toNat := by
                                have hli_lt' : l_use.toNat < 2 * hs.cur_vars.toNat := hli_lt
                                rw [bv32_xor1_toNat]
                                have := nat_xor1_div2 l_use.toNat
                                change (l_use.toNat ^^^ 1) < 2 * hs.cur_vars.toNat
                                omega
                              have hlm_s1 : ∀ x < 2 * h1.cur_vars.toNat,
                                  vs1.lit_mark[x]?.getD 0#8 ≠ 0#8 →
                                    x ∈ arenaClauseLits vs1.arena cref.toNat := fun x hx => by
                                dsimp only [vs1]; rw [hms_s.2.2.2.2.2.2.2.1, hlits1, hlits_s]
                                exact hlm_iff x (by
                                  have := hb_st.cur_vars_le
                                  change x < 2 * hs.cur_vars.toNat at hx
                                  rw [hcv_s] at hx; omega)
                              sym => fsteps_nogrp; ftactic =>
                                refine wp_call_of_spec _ _ (hScan _ m1' _ X ?_)
                                dsimp only [forwardScanLiteralSpecWith, T.vals, Arg.val]
                                refine ⟨h1, F_cur, vs1.values, vs1.lit_mark, vs1.flags, vs1.arena,
                                  vs1.watch_vec, vs1.watch_stk, vs1.work_stk2,
                                  ArrSet h1 ccScanRest vs1 ⋆ R, hok1,
                                  level0ValsSound_of_core hms1.2.2.2.1 hms1.1.cur_level_zero,
                                  ha1, hdw1, hnd1, hsrch1, hrefs1.symm ▸ href_s, hng1,
                                  (hsz1.trans hsz_s).symm, hln_lt1,
                                  fun h => False.elim (Bool.noConfusion h), hlm_s1,
                                  cc_carve_scan hm1_u, ?_⟩
                                intro r2 ag2 wu2 ant2 ni2 nr2 fl2 ar2 wv2 ws2 occ2 m2' hok2 ha2 hdw2
                                  hnd2 hrefs2 hsrch2 hhdr2 hng2 hsz2 hlits2 hr2 hm2'
                                let h2 := ((((h1.set_arena_garbage ag2).set_wusable wu2).set_ant_sz
                                  ant2).set_num_irred ni2).set_num_redundant nr2
                                let vs2 : ArrVals :=
                                  { vs1 with flags := fl2, arena := ar2,
                                             watch_vec := wv2, watch_stk := ws2, work_stk2 := occ2 }
                                have hms2 := cc_scan_loop_step ag2 wu2 ant2 ni2 nr2 hms1 hdm_s
                                  hok2.fl_len hok2.ar_len hok2.wvec_len hok2.wstk_len hok2.occ_len
                                  ha2 hdw2 hnd2 hrefs2 hsrch2 hhdr2 hng2 hsz2 hlits2
                                have hm2_u : CcMem F hp h2 vs2 R m2' :=
                                  cc_uncarve_scan (h := h1) (h' := h2) rfl hm2'
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hJs is true drop_1 h2 vs2 m2' hms2 (fun _ => hdrop_1)
                                        hm2_u
                                  · ftactic =>
                                      refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                                        (fun d => (d, ())) DropOk ?_ ?_
                                      · intro _ drop_2 hdrop_2
                                        rw [Blocks.get_here]; dsimp only
                                        exact hJs2 (drop_2, h2, vs2) m2' ⟨hdrop_2, hms2, hm2_u⟩
                                      · intro _ hJd2
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hr2_ne1 : r2 ≠ 0xFFFFFFFF#32 := by assumption
                                              have hr2_ne2 : r2 ≠ 0xFFFFFFFE#32 := by assumption
                                              rcases hr2 with h1' | h2' | ⟨hmem2, hlm2, hent2⟩
                                              · exact absurd h1' hr2_ne1
                                              · exact absurd h2' hr2_ne2
                                              · rw [hlits1, hlits_s] at hmem2 hent2
                                                rw [hms1.2.2.2.2.2.2.2.1] at hlm2
                                                exact fun _ => ⟨hent2,
                                                  hw_st.arena.lits_lt cref.toNat href hng _ hmem2,
                                                  hlm2⟩
                                          · ftactic => exact hdrop_1
                            · intro _ hJd1
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hr1_ne1 : r1 ≠ 0xFFFFFFFF#32 := by assumption
                                    have hr1_ne2 : r1 ≠ 0xFFFFFFFE#32 := by assumption
                                    rcases hr1 with h1' | h2' | ⟨hmem1, hlm1, hent1⟩
                                    · exact absurd h1' hr1_ne1
                                    · exact absurd h2' hr1_ne2
                                    · rw [hlits_s] at hmem1 hent1
                                      rw [hms_s.2.2.2.2.2.2.2.1] at hlm1
                                      exact fun _ => ⟨hent1,
                                        hw_st.arena.lits_lt cref.toNat href hng _ hmem1,
                                        hlm1⟩
                                · ftactic => exact hdrop_s
                  · ftactic => exact hJs2 (drop_s, hs, vss) m_s ⟨hdrop_s, hms_s, hm_s⟩
                  · ftactic => exact hJs2 (drop_s, hs, vss) m_s ⟨hdrop_s, hms_s, hm_s⟩
      · ftactic => exact hJs is false drop_s hs vss m_s hms_s (fun _ => hdrop_s) hm_s

end LeanQbe.T.Examples.Kissat.Proofs.Forward
