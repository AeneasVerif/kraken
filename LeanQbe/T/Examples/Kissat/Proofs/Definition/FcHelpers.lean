/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Pure & Frame Helpers for Definition DFc (`Proofs.Definition.FcHelpers`)

Shared pure `BitVec` / `List`, `ArrSet` carving, `DefArrLensOk` / `DefUnitStep`, and extraction
invariant helpers (`FcTmkReg`, `FcTmkClearInv`, `FcClsOk`) used across the DFc FrameCalc proofs
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Pure `BitVec` & Arithmetic Helpers -/

public theorem fc_zext32_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  grind

public theorem fc_trunc_ofNat64_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 n)).toNat = n := by
  grind

public theorem fc_add1_toNat {x : BitVec 32} {lim : Nat}
    (hx : x.toNat < lim) (hl : lim < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  grind

public theorem fc_mul4_div4 (p : BitVec 64) (hp : p.toNat < 2 ^ 61) :
    (p * 4#64).toNat / 4 = p.toNat := by
  grind

public theorem fc_shl_bv32 {k : Nat} {x : BitVec 32} (hk : k ≤ 4)
    (hx : x.toNat < 2 ^ 28) : (x <<< k).toNat = x.toNat * 2 ^ k := by
  have : 2 ^ k ≤ 16 := Nat.pow_le_pow_right (by omega) hk
  have : x.toNat * 2 ^ k ≤ (2 ^ 28 - 1) * 16 := Nat.mul_le_mul (by omega) this
  grind

public theorem fc_shl1_add1_lt {x : BitVec 32} {n : Nat}
    (hx : x.toNat < n) (hn : 2 * n + 1 < 2 ^ 30) :
    (x <<< 1#32).toNat = 2 * x.toNat ∧
    ((x <<< 1#32) ||| 1#32).toNat = 2 * x.toNat + 1 := by
  have : 2 * x.toNat ||| 1 = 2 * x.toNat + 1 :=
    (Nat.two_pow_add_eq_or_of_lt (i := 1) (by omega) x.toNat).symm
  grind

public theorem fc_shl1_and_1 (v : BitVec 32) :
    ((v <<< 1#32) &&& 1#32) = 0#32 ∧ (((v <<< 1#32) ||| 1#32) &&& 1#32) = 1#32 := by
  grind

public theorem fc_off_mul {k : Nat} {mv : BitVec 32} (hmv : mv.toNat ≤ 8192)
    (hk : k ≤ 64) : (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
  have := Nat.mul_le_mul hk hmv; grind

public theorem fc_mask_widx {mbase eid : BitVec 32}
    (hm : mbase = 4002#32 ∨ mbase = 4066#32) (heid : eid.toNat < 2001) :
    let widx := mbase + (eid >>> 5#32)
    4002 ≤ widx.toNat ∧ widx.toNat < 4130 := by
  grind

public theorem fc_eid_bits {side eid : BitVec 32}
    (hs : side = 0#32 ∨ side = 1#32) (he : eid.toNat < 2001) :
    let raw := (side <<< 11#32) ||| eid
    raw.toNat < 4096 ∧
    (raw &&& 2047#32).toNat = eid.toNat ∧
    (raw >>> 11#32 = 0#32 ↔ side = 0#32) ∧
    (raw &&& 2047#32) = eid := by
  rcases hs with rfl | rfl
  · grind [Nat.div_eq_of_lt]
  · have hor : 2048 ||| eid.toNat = 2048 + eid.toNat := by
      simpa using (Nat.two_pow_add_eq_or_of_lt (i := 11) (by omega : eid.toNat < 2 ^ 11) 1).symm
    grind [Nat.div_eq_of_lt]

/-! ## 2. `ArrSet` Carving & `DefArrLensOk` / `DefHdrBounds` Helpers -/

public abbrev gatesM8NonScrArrs : List ArrayFieldTag :=
  defGatesM8Arrs.filter (· ≠ .scratch_buf)

public abbrev gatesM8NonCallArrs : List ArrayFieldTag :=
  defGatesM8Arrs.filter (· ∉ defGateCallArrs)

public abbrev gatesM8NonBveAndArrs : List ArrayFieldTag :=
  defGatesM8Arrs.filter (· ∉ bveGateM8Arrs)

public abbrev gatesM8NonBveIteArrs : List ArrayFieldTag :=
  defGatesM8Arrs.filter (· ∉ bveElimClauseArrs)

public abbrev gatesM8NonUnitArrs : List ArrayFieldTag :=
  defGatesM8Arrs.filter (· ∉ defUnitArrs)

public abbrev unitNonExtractArrs : List ArrayFieldTag :=
  defUnitArrs.filter (· ∉ defExtractArrs)

public abbrev unitNonScrArrs : List ArrayFieldTag :=
  defUnitArrs.filter (· ≠ .scratch_buf)

public abbrev extractNonScrArrs : List ArrayFieldTag :=
  defExtractArrs.filter (· ≠ .scratch_buf)

public theorem arrSet_defExtract_unfold (h : FullHdr) (vs : ArrVals) :
    ArrSet h defExtractArrs vs =
      (array (t := i8) h.values vs.values ⋆
       array (t := i32) h.tmp_lits vs.tmp_lits ⋆
       array (t := i32) h.arena vs.arena ⋆
       array (t := i32) h.wsort vs.wsort ⋆
       array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [defExtractArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem arrSet_carve_extract_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h defExtractArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h extractNonScrArrs vs) :=
  ArrSet.extract_filter (a := .scratch_buf) (by decide) defExtractArrs_nodup

public theorem arrSet_carve_unit_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h defUnitArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h unitNonScrArrs vs) :=
  ArrSet.extract_filter (a := .scratch_buf) (by decide) defUnitArrs_nodup

public theorem arrSet_carve_unit_extract (h : FullHdr) (vs : ArrVals) :
    ArrSet h defUnitArrs vs =
      (ArrSet h defExtractArrs vs ⋆ ArrSet h unitNonExtractArrs vs) :=
  ArrSet.carve defExtractArrs defExtractArrs_sub_unit defUnitArrs_nodup defExtractArrs_nodup

public theorem arrSet_carve_gatesM8_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h defGatesM8Arrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h gatesM8NonScrArrs vs) :=
  ArrSet.extract_filter (a := .scratch_buf) (by decide) defGatesM8Arrs_nodup

public theorem arrSet_carve_gatesM8_call (h : FullHdr) (vs : ArrVals) :
    ArrSet h defGatesM8Arrs vs =
      (ArrSet h defGateCallArrs vs ⋆ ArrSet h gatesM8NonCallArrs vs) :=
  ArrSet.carve defGateCallArrs defGateCallArrs_sub_gatesM8
    defGatesM8Arrs_nodup defGateCallArrs_nodup

public theorem arrSet_carve_gatesM8_bveAnd (h : FullHdr) (vs : ArrVals) :
    ArrSet h defGatesM8Arrs vs =
      (ArrSet h bveGateM8Arrs vs ⋆ ArrSet h gatesM8NonBveAndArrs vs) :=
  ArrSet.carve bveGateM8Arrs bveGateM8Arrs_sub_gatesM8
    defGatesM8Arrs_nodup bveGateM8Arrs_nodup

public theorem arrSet_carve_gatesM8_bveIte (h : FullHdr) (vs : ArrVals) :
    ArrSet h defGatesM8Arrs vs =
      (ArrSet h bveElimClauseArrs vs ⋆ ArrSet h gatesM8NonBveIteArrs vs) :=
  ArrSet.carve bveElimClauseArrs bveElimClauseArrs_sub_gatesM8
    defGatesM8Arrs_nodup bveElimClauseArrs_nodup

public theorem arrSet_carve_gatesM8_unit (h : FullHdr) (vs : ArrVals) :
    ArrSet h defGatesM8Arrs vs =
      (ArrSet h defUnitArrs vs ⋆ ArrSet h gatesM8NonUnitArrs vs) :=
  ArrSet.carve defUnitArrs defUnitArrs_sub_gatesM8 defGatesM8Arrs_nodup defUnitArrs_nodup

public theorem defHdrBounds_set_fuel {h : FullHdr} (hb : DefHdrBounds h) (fuel' : BitVec 64) :
    DefHdrBounds (h.set_fuel fuel') :=
  { hb with }

public theorem defArrLensOk_set_scr {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {scr' : List (BitVec 32)} (hl : DefArrLensOk h as vs)
    (hscr : scr'.length = h.scratch_cap.toNat) :
    DefArrLensOk h as { vs with scratch_buf := scr' } := by
  intro a ha
  cases a with
  | scratch_buf => exact hscr
  | _ => exact hl _ ha

public theorem defArrLensOk_set_lm_scr {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {lm' : List (BitVec 8)} {scr' : List (BitVec 32)} (hl : DefArrLensOk h as vs)
    (hlm : lm'.length = 2 * h.max_vars.toNat) (hscr : scr'.length = h.scratch_cap.toNat) :
    DefArrLensOk h as { vs with lit_mark := lm', scratch_buf := scr' } := by
  intro a ha
  cases a with
  | lit_mark => exact hlm
  | scratch_buf => exact hscr
  | _ => exact hl _ ha

public theorem defArrLensOk_set_extract_work {h : FullHdr} {as : List ArrayFieldTag}
    {vs : ArrVals} {fuel' : BitVec 64} {tmp' wsort' tmk' scr' : List (BitVec 32)}
    (hl : DefArrLensOk h as vs)
    (htmp : tmp'.length = h.max_vars.toNat)
    (hwsort : wsort'.length = 2 * h.max_vars.toNat)
    (htmk : tmk'.length = 2 * h.max_vars.toNat)
    (hscr : scr'.length = h.scratch_cap.toNat) :
    DefArrLensOk (h.set_fuel fuel') as
      { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' } := by
  intro a ha
  rw [defArrLen_congr_hdr (h := h) (h' := h.set_fuel fuel') rfl]
  cases a with
  | tmp_lits => exact htmp
  | wsort => exact hwsort
  | tarjan_mark => exact htmk
  | scratch_buf => exact hscr
  | _ => exact hl _ ha

public theorem defUnitStep_scr_only {F : List (List Nat)} {allowLm : Bool}
    {h : FullHdr} {vs : ArrVals} {scr' : List (BitVec 32)}
    (hl : DefArrLensOk h defUnitArrs vs) (hscr : scr'.length = h.scratch_cap.toNat) :
    DefUnitStep F allowLm (h, vs) (h, { vs with scratch_buf := scr' }) := by
  have h1 : h.set_fuel h.fuel = h := by cases h; rfl
  have hst := DefUnitStep.workScr (F := F) (allowLm := allowLm) (h := h) (vs := vs)
    h.fuel vs.tmp_lits vs.wsort vs.tarjan_mark vs.glue_used scr'
    (Nat.le_refl _) (hl .tmp_lits (by decide)) (hl .wsort (by decide))
    (hl .tarjan_mark (by decide)) (hl .glue_used (by decide)) hscr rfl
  simpa only [h1] using hst

public theorem defUnitStep_extract_work {F : List (List Nat)} {allowLm : Bool}
    {h : FullHdr} {vs : ArrVals} {fuel' : BitVec 64}
    {tmp' wsort' tmk' scr' : List (BitVec 32)}
    (hl : DefArrLensOk h defUnitArrs vs) (hfuel : fuel'.toNat ≤ h.fuel.toNat)
    (htmp : tmp'.length = h.max_vars.toNat) (hwsort : wsort'.length = 2 * h.max_vars.toNat)
    (htmk : tmk'.length = 2 * h.max_vars.toNat) (hscr : scr'.length = h.scratch_cap.toNat) :
    DefUnitStep F allowLm (h, vs)
      (h.set_fuel fuel',
        { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' }) :=
  DefUnitStep.workScr fuel' tmp' wsort' tmk' vs.glue_used scr'
    hfuel htmp hwsort htmk (hl .glue_used (by decide)) hscr rfl

public theorem defEntryOk_gateBinEntryOk {F : List (List Nat)} {ar : List (BitVec 32)}
    {nv lit : Nat} {w : BitVec 32} (he : DefEntryOk F ar nv lit w) :
    GateBinEntryOk nv w := by
  intro hbin
  have hg := he.1
  unfold GateEntryOk at hg
  rw [ite_eq_left hbin] at hg
  exact hg

/-! ## 3. Pure Extraction Invariants (`FcTmkReg`, `FcTmkClearInv`, `FcClsOk`) -/

/-- Bijection between `wsort[0..nv)` and non-zero entries of `tarjan_mark[0..cur_vars)`. -/
@[expose] public def FcTmkReg (nv cur_vars : Nat) (exp tmk : List (BitVec 32)) : Prop :=
  nv ≤ 2 * cur_vars ∧
  (∀ i, i < nv → (exp[i]?.getD 0#32).toNat < cur_vars ∧
    (tmk[(exp[i]?.getD 0#32).toNat]?.getD 0#32).toNat = i + 1) ∧
  (∀ v, v < cur_vars → tmk[v]?.getD 0#32 ≠ 0#32 →
    ∃ i, i < nv ∧ (exp[i]?.getD 0#32).toNat = v ∧
      (tmk[v]?.getD 0#32).toNat = i + 1)

public theorem fc_tmkReg_init (cur_vars : Nat) (exp tmk : List (BitVec 32))
    (h0 : TmkZeroArr tmk cur_vars) :
    FcTmkReg 0 cur_vars exp tmk :=
  ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _), fun v hv hne => absurd (h0 v hv) hne⟩

public theorem fc_tmkReg_step {nv cur_vars v : Nat} {exp tmk : List (BitVec 32)}
    (hreg : FcTmkReg nv cur_vars exp tmk) (hnv : nv < 2 * cur_vars)
    (hv : v < cur_vars) (hz : tmk[v]?.getD 0#32 = 0#32)
    (hexp : nv < exp.length) (htmk : v < tmk.length)
    (hcv : 2 * cur_vars < 2 ^ 30) :
    FcTmkReg (nv + 1) cur_vars (exp.set nv (BitVec.ofNat 32 v))
      (tmk.set v (BitVec.ofNat 32 (nv + 1))) := by
  rcases hreg with ⟨_, hf, hb⟩
  have hv_bv : (BitVec.ofNat 32 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnv1_bv : (BitVec.ofNat 32 (nv + 1)).toNat = nv + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, fun i hi => ?_, fun x hx hnz => ?_⟩
  · by_cases hin : i = nv
    · subst hin
      rw [List.getElem?_set_self hexp, Option.getD_some, hv_bv,
        List.getElem?_set_self htmk, Option.getD_some, hnv1_bv]
      exact ⟨hv, rfl⟩
    · have hi' : i < nv := by omega
      obtain ⟨h1, h2⟩ := hf i hi'
      rw [List.getElem?_set_ne (Ne.symm hin)]
      have hne_v : (exp[i]?.getD 0#32).toNat ≠ v := fun heq => by
        rw [heq, hz] at h2; simp at h2
      rw [List.getElem?_set_ne hne_v.symm]
      exact ⟨h1, h2⟩
  · by_cases hxv : x = v
    · subst hxv
      refine ⟨nv, Nat.lt_succ_self nv, ?_, ?_⟩
      · rw [List.getElem?_set_self hexp, Option.getD_some, hv_bv]
      · rw [List.getElem?_set_self htmk, Option.getD_some, hnv1_bv]
    · rw [List.getElem?_set_ne (Ne.symm hxv)] at hnz ⊢
      obtain ⟨i, hi, hx_eq, ht_eq⟩ := hb x hx hnz
      refine ⟨i, Nat.lt_succ_of_lt hi, ?_, ht_eq⟩
      rw [List.getElem?_set_ne (by omega)]; exact hx_eq

public theorem fc_tmkReg_congr {nv1 nv2 cv : Nat} {e1 e2 t1 t2 : List (BitVec 32)}
    (h : FcTmkReg nv1 cv e1 t1) (hn : nv1 = nv2) (he : e1 = e2) (ht : t1 = t2) :
    FcTmkReg nv2 cv e2 t2 := by
  subst hn he ht; exact h

/-- Partial-clearing invariant for `for (i = k; i < nv; i++) tmk[exp[i]] = 0;`. -/
@[expose] public def FcTmkClearInv (k nv cur_vars : Nat) (exp tmk : List (BitVec 32)) : Prop :=
  k ≤ nv ∧
  (∀ i, k ≤ i → i < nv → (exp[i]?.getD 0#32).toNat < cur_vars ∧
    (tmk[(exp[i]?.getD 0#32).toNat]?.getD 0#32).toNat = i + 1) ∧
  (∀ v, v < cur_vars → tmk[v]?.getD 0#32 ≠ 0#32 →
    ∃ i, k ≤ i ∧ i < nv ∧ (exp[i]?.getD 0#32).toNat = v ∧
      (tmk[v]?.getD 0#32).toNat = i + 1)

public theorem fc_tmkClear_init {nv cur_vars : Nat} {exp tmk : List (BitVec 32)}
    (hreg : FcTmkReg nv cur_vars exp tmk) :
    FcTmkClearInv 0 nv cur_vars exp tmk :=
  ⟨Nat.zero_le _, fun i _ hi => hreg.2.1 i hi,
   fun v hv hnz => by
     rcases hreg.2.2 v hv hnz with ⟨i, hi, hx, ht⟩
     exact ⟨i, Nat.zero_le _, hi, hx, ht⟩⟩

public theorem fc_tmkClear_step {k nv cur_vars : Nat} {exp tmk : List (BitVec 32)}
    (hinv : FcTmkClearInv k nv cur_vars exp tmk) (hk : k < nv)
    (hexp : k < exp.length) (htmk : cur_vars ≤ tmk.length) :
    FcTmkClearInv (k + 1) nv cur_vars exp (tmk.set (exp[k]'hexp).toNat 0#32) := by
  rcases hinv with ⟨_, hf, hb⟩
  have hkinfo := hf k (Nat.le_refl k) hk
  have hexp_k : exp[k]?.getD 0#32 = exp[k]'hexp := by
    rw [List.getElem?_eq_getElem hexp, Option.getD_some]
  rw [hexp_k] at hkinfo
  refine ⟨by omega, fun i hki hi => ?_, fun v hv hnz => ?_⟩
  · obtain ⟨hi1, hi2⟩ := hf i (by omega) hi
    have hne : (exp[k]'hexp).toNat ≠ (exp[i]?.getD 0#32).toNat := fun heq => by
      rw [← heq, hkinfo.2] at hi2; omega
    rw [List.getElem?_set_ne hne]
    exact ⟨hi1, hi2⟩
  · have hnev : (exp[k]'hexp).toNat ≠ v := fun heq => by
      subst heq
      rw [List.getElem?_set_self (Nat.lt_of_lt_of_le hkinfo.1 htmk), Option.getD_some] at hnz
      exact hnz rfl
    rw [List.getElem?_set_ne hnev] at hnz ⊢
    obtain ⟨i, hki, hi, hxi, hti⟩ := hb v hv hnz
    have hik : i ≠ k := fun heq => by subst heq; rw [hexp_k] at hxi; exact hnev hxi
    exact ⟨i, by omega, hi, hxi, hti⟩

public theorem fc_tmkClear_done {nv cur_vars : Nat} {exp tmk : List (BitVec 32)}
    (hinv : FcTmkClearInv nv nv cur_vars exp tmk) :
    TmkZeroArr tmk cur_vars :=
  fun v hv => Classical.byContradiction fun hnz => by
    obtain ⟨i, hge, hlt, _⟩ := hinv.2.2 v hv hnz
    omega

/-- Clause invariants held in `scratch_buf` during extraction before `init_solve`. -/
@[expose] public def FcClsOk (mv_nat nc_n alen_n n_units_n : Nat)
    (scr : List (BitVec 32)) : Prop :=
  nc_n ≤ 4 * mv_nat ∧
  (∀ cid, cid < nc_n →
    let off := (scr[4224 + 29 * mv_nat + cid]?.getD 0#32).toNat
    let cm := scr[4224 + 33 * mv_nat + cid]?.getD 0#32
    let aux := scr[4224 + 37 * mv_nat + cid]?.getD 0#32
    let sz := (cm &&& 65535#32).toNat
    off + sz ≤ alen_n ∧ (cm &&& 1073741824#32) = 0#32 ∧
      aux.toNat < 4096 ∧ (aux &&& 2047#32).toNat < 2001) ∧
  n_units_n ≤ nc_n

public theorem fc_clsOk_empty (mv_nat : Nat) (scr : List (BitVec 32)) :
    FcClsOk mv_nat 0 0 0 scr :=
  ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), Nat.le_refl _⟩

public theorem fc_clsOk_frame {mv_nat nc_n alen_n n_units_n : Nat}
    {scr scr' : List (BitVec 32)}
    (h : FcClsOk mv_nat nc_n alen_n n_units_n scr)
    (hpre : ∀ idx, 4224 + 29 * mv_nat ≤ idx → idx < 4224 + 41 * mv_nat →
      scr'[idx]? = scr[idx]?) :
    FcClsOk mv_nat nc_n alen_n n_units_n scr' :=
  ⟨h.1, fun cid hcid => by
    have hc := h.2.1 cid hcid
    have h1 := h.1
    dsimp only at hc ⊢
    rw [hpre _ (by omega) (by omega), hpre _ (by omega) (by omega), hpre _ (by omega) (by omega)]
    exact hc, h.2.2⟩

public theorem fc_bufOk_of_init {scr : List (BitVec 32)} {mv_s nc alen acap_s : BitVec 32}
    {nu : Nat}
    (hmv_lo : 256 ≤ mv_s.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hcap : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ scr.length)
    (hlen_lt : scr.length < 2 ^ 30)
    (hscr4193 : scr[fkhNc]? = some nc) (hscr4206 : scr[fkhAlen]? = some alen)
    (hscr4207 : scr[fkhAcap]? = some acap_s) (hscr4214 : scr[fkhMaxV]? = some mv_s)
    (hnc : nc.toNat ≤ 4 * mv_s.toNat) (halen : alen.toNat ≤ acap_s.toNat)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat nu scr) :
    FidK6BufOk scr := by
  unfold FidK6BufOk
  simp only [hscr4193, hscr4206, hscr4207, hscr4214, Option.getD_some]
  refine ⟨hmv_lo, hmv_hi, hcap, hlen_lt, hnc, halen, fun cid hcid => ?_⟩
  obtain ⟨h1, h2, _⟩ := hcls.2.1 cid hcid
  exact ⟨Nat.le_trans h1 halen, fun hlrn => absurd h2 hlrn⟩

public theorem fc_bufOk_watch_frame {scr scr' : List (BitVec 32)} {mv : Nat}
    (hok : FidK6BufOk scr) (hscr' : scr'.length = scr.length)
    (hmv : mv = (scr[fkhMaxV]?.getD 0#32).toNat)
    (hagree : ∀ idx, idx < scr.length →
      idx < 4224 + 11 * mv ∨ (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨
        4224 + 47 * mv ≤ idx →
      scr'[idx]? = scr[idx]?) :
    FidK6BufOk scr' := by
  have hlo := hok.1; have hfit := hok.2.2.1; have hnc_le := hok.2.2.2.2.1
  have hhdr : ∀ idx < 4224, scr'[idx]? = scr[idx]? :=
    fun idx hlt => hagree idx (by omega) (Or.inl (by omega))
  refine fidK6BufOk_of_pres hok hscr' (hhdr fkhMaxV (by decide)) (hhdr fkhNc (by decide))
    (hhdr fkhAlen (by decide)) (hhdr fkhAcap (by decide)) (fun cid hcid => ?_)
  have h29 := hagree (4224 + 29 * mv + cid) (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have h33 := hagree (4224 + 33 * mv + cid) (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have h37 := hagree (4224 + 37 * mv + cid) (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))
  subst hmv
  exact ⟨h29, by rw [h33], by rw [h33], h37⟩

/-! ## 4. Semantic Extraction Invariants (`FcTrivOk`, `FcSemClsOk`) & `DefK6Inv` Init -/

/-- Semantic invariant on `triv_unit` during extraction. -/
@[expose] public def FcTrivOk (ar scr0 : List (BitVec 32)) (v np nn : Nat)
    (triv_unit : BitVec 32) : Prop :=
  triv_unit ≠ 4294967295#32 →
    let side := triv_unit.toNat / 2048
    let idx := triv_unit.toNat % 2048
    (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
    (triv_unit &&& 2047#32).toNat < 2001 ∧
    let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
    let except := if side = 0 then 2 * v else 2 * v + 1
    (w &&& 0x80000000#32) = 0#32 ∧ ∀ l ∈ defArenaClauseLits ar w.toNat, l = except

public theorem fc_trivOk_init (ar scr0 : List (BitVec 32)) (v np nn : Nat) :
    FcTrivOk ar scr0 v np nn 4294967295#32 :=
  fun h => absurd rfl h

/-- Semantic clause-mapping, literal-bound, ordering, and unit-stack invariant during extraction. -/
@[expose] public def FcSemClsOk (ar scr0 : List (BitVec 32))
    (v np nn mv_nat nv nc n_units : Nat) (exp scr : List (BitVec 32)) : Prop :=
  (∀ cid < nc,
    let off := (scr[4224 + 29 * mv_nat + cid]?.getD 0#32).toNat
    let sz := (scr[4224 + 33 * mv_nat + cid]?.getD 0#32 &&& 65535#32).toNat
    let eid := (scr[4224 + 37 * mv_nat + cid]?.getD 0#32).toNat
    let side := eid / 2048
    let idx := eid % 2048
    let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
    let except := if side = 0 then 2 * v else 2 * v + 1
    (∀ k < sz, (scr[4224 + 47 * mv_nat + off + k]?.getD 0#32).toNat < 2 * nv) ∧
    (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
    (if (w &&& 0x80000000#32) ≠ 0#32 then
      sz = 1 ∧
      let l := (scr[4224 + 47 * mv_nat + off]?.getD 0#32).toNat
      2 * (exp[l / 2]?.getD 0#32).toNat + l % 2 = (w &&& 0x7FFFFFFF#32).toNat
    else
      ∀ l ∈ defArenaClauseLits ar w.toNat,
        l = except ∨ ∃ k < sz,
          let kl := (scr[4224 + 47 * mv_nat + off + k]?.getD 0#32).toNat
          2 * (exp[kl / 2]?.getD 0#32).toNat + kl % 2 = l)) ∧
  (∀ c1 c2, c1 < c2 → c2 < nc →
    (scr[4224 + 29 * mv_nat + c1]?.getD 0#32).toNat +
      (scr[4224 + 33 * mv_nat + c1]?.getD 0#32 &&& 65535#32).toNat ≤
    (scr[4224 + 29 * mv_nat + c2]?.getD 0#32).toNat) ∧
  (∀ ui < n_units,
    let ucid := (scr[4224 + 41 * mv_nat + ui]?.getD 0#32).toNat
    ucid < nc ∧ (scr[4224 + 33 * mv_nat + ucid]?.getD 0#32 &&& 65535#32).toNat = 1)

public theorem fc_semClsOk_empty (ar scr0 : List (BitVec 32))
    (v np nn mv_nat nv : Nat) (exp scr : List (BitVec 32)) :
    FcSemClsOk ar scr0 v np nn mv_nat nv 0 0 exp scr :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _),
   fun _ _ _ h => absurd h (Nat.not_lt_zero _),
   fun _ h => absurd h (Nat.not_lt_zero _)⟩

public theorem fc_semClsOk_mono_nv {ar scr0 : List (BitVec 32)}
    {v np nn mv_nat nv nv' nc nu : Nat} {exp exp' scr : List (BitVec 32)}
    (h : FcSemClsOk ar scr0 v np nn mv_nat nv nc nu exp scr)
    (hnv : nv ≤ nv') (hexp : ∀ k < nv, exp'[k]? = exp[k]?) :
    FcSemClsOk ar scr0 v np nn mv_nat nv' nc nu exp' scr := by
  refine ⟨fun cid hcid => ?_, h.2.1, h.2.2⟩
  obtain ⟨hlits, hs, h0, h1, hmap⟩ := h.1 cid hcid
  refine ⟨fun k hk => Nat.lt_of_lt_of_le (hlits k hk) (by omega), hs, h0, h1, ?_⟩
  by_cases hbin : (scr0[if (scr[4224 + 37 * mv_nat + cid]?.getD 0#32).toNat / 2048 = 0
      then (scr[4224 + 37 * mv_nat + cid]?.getD 0#32).toNat % 2048
      else m8NegOff + (scr[4224 + 37 * mv_nat + cid]?.getD 0#32).toNat % 2048]?.getD 0#32
      &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hbin] at hmap; rw [ite_eq_left hbin]
    obtain ⟨hsz, hval⟩ := hmap
    refine ⟨hsz, ?_⟩
    have hl0 := hlits 0 (by omega)
    rw [Nat.add_zero] at hl0
    dsimp only at hval ⊢; rw [hexp _ (by omega)]; exact hval
  · rw [ite_eq_right hbin] at hmap; rw [ite_eq_right hbin]
    intro l hl
    rcases hmap l hl with rfl | ⟨k, hk, hval⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨k, hk, ?_⟩
      have hlk := hlits k hk
      dsimp only at hval ⊢; rw [hexp _ (by omega)]; exact hval

public theorem fc_semClsOk_frame {ar scr0 : List (BitVec 32)}
    {v np nn mv_nat nv nc nu : Nat} {exp scr scr' : List (BitVec 32)}
    (h : FcSemClsOk ar scr0 v np nn mv_nat nv nc nu exp scr)
    (hpre : ∀ idx,
      ((4224 + 29 * mv_nat ≤ idx ∧ idx < 4224 + 45 * mv_nat) ∨ 4224 + 47 * mv_nat ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hnc : nc ≤ 4 * mv_nat) (hnu : nu ≤ 4 * mv_nat) :
    FcSemClsOk ar scr0 v np nn mv_nat nv nc nu exp scr' := by
  refine ⟨fun cid hcid => ?_, fun c1 c2 h12 h2 => ?_, fun ui hui => ?_⟩
  · have h1 := hpre (4224 + 29 * mv_nat + cid) (Or.inl ⟨by omega, by omega⟩)
    have h2 := hpre (4224 + 33 * mv_nat + cid) (Or.inl ⟨by omega, by omega⟩)
    have h3 := hpre (4224 + 37 * mv_nat + cid) (Or.inl ⟨by omega, by omega⟩)
    have hc := h.1 cid hcid
    dsimp only at hc ⊢
    rw [h1, h2, h3]
    refine ⟨fun k hk => ?_, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_⟩
    · rw [hpre _ (Or.inr (by omega))]; exact hc.1 k hk
    · by_cases hbin : (scr0[if (scr[4224 + 37 * mv_nat + cid]?.getD 0#32).toNat / 2048 = 0
          then (scr[4224 + 37 * mv_nat + cid]?.getD 0#32).toNat % 2048
          else m8NegOff + (scr[4224 + 37 * mv_nat + cid]?.getD 0#32).toNat % 2048]?.getD 0#32
          &&& 0x80000000#32) ≠ 0#32
      · have hmb := hc.2.2.2.2; rw [ite_eq_left hbin] at hmb; rw [ite_eq_left hbin]
        refine ⟨hmb.1, ?_⟩
        rw [hpre _ (Or.inr (by omega))]; exact hmb.2
      · have hmb := hc.2.2.2.2; rw [ite_eq_right hbin] at hmb; rw [ite_eq_right hbin]
        intro l hl
        rcases hmb l hl with rfl | ⟨k, hk, hval⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨k, hk, ?_⟩
          rw [hpre _ (Or.inr (by omega))]; exact hval
  · have ha1 := hpre (4224 + 29 * mv_nat + c1) (Or.inl ⟨by omega, by omega⟩)
    have ha2 := hpre (4224 + 33 * mv_nat + c1) (Or.inl ⟨by omega, by omega⟩)
    have ha3 := hpre (4224 + 29 * mv_nat + c2) (Or.inl ⟨by omega, by omega⟩)
    rw [ha1, ha2, ha3]; exact h.2.1 c1 c2 h12 h2
  · have h1 := hpre (4224 + 41 * mv_nat + ui) (Or.inl ⟨by omega, by omega⟩)
    obtain ⟨hu_lt, hu_sz⟩ := h.2.2 ui hui
    dsimp only at hu_lt hu_sz ⊢
    rw [h1]
    refine ⟨hu_lt, ?_⟩
    rw [hpre (4224 + 33 * mv_nat + (scr[4224 + 41 * mv_nat + ui]?.getD 0#32).toNat)
      (Or.inl ⟨by omega, by omega⟩)]
    exact hu_sz

public theorem fc_defArenaClauseLits_mem {ar : List (BitVec 32)} {cr l : Nat}
    (hl : l ∈ defArenaClauseLits ar cr) :
    ∃ i < (ar[cr + 2]?.getD 0#32).toNat,
      cr + 3 + i < ar.length ∧ (ar[cr + 3 + i]?.getD 0#32).toNat = l := by
  unfold defArenaClauseLits at hl
  rw [List.mem_map] at hl
  obtain ⟨bv, hbv, rfl⟩ := hl
  rw [List.mem_iff_getElem] at hbv
  obtain ⟨i, hi, hget⟩ := hbv
  simp only [List.length_take, List.length_drop] at hi
  have hi_sz : i < (ar[cr + 2]?.getD 0#32).toNat := by omega
  have hi_ar : cr + 3 + i < ar.length := by omega
  refine ⟨i, hi_sz, hi_ar, ?_⟩
  rw [List.getElem?_eq_getElem hi_ar, Option.getD_some]
  simp only [List.getElem_take, List.getElem_drop] at hget
  rw [hget]

public theorem dk6_origMapped_of_origPres {ar scr0 scr scr' : List (BitVec 32)}
    {v np nn : Nat} {exp : Nat → Nat}
    (hm : DefK6OrigMapped ar scr0 v np nn exp scr)
    (hp : DefK6OrigPres scr scr') :
    DefK6OrigMapped ar scr0 v np nn exp scr' := by
  obtain ⟨honc, _, hcl⟩ := hp
  intro cid hcid
  dsimp only at hcid ⊢
  rw [honc] at hcid
  have h1 := hm cid hcid
  obtain ⟨haux_eq, hsz_eq, hperm⟩ := hcl cid hcid
  dsimp only at h1 ⊢
  rw [haux_eq]
  refine ⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩
  have hmap := h1.2.2.2
  by_cases hbin : (scr0[if dk6Aux scr cid / 2048 = 0 then dk6Aux scr cid % 2048
      else m8NegOff + dk6Aux scr cid % 2048]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hbin] at hmap; rw [ite_eq_left hbin, hsz_eq]
    obtain ⟨hsz1, hval⟩ := hmap
    refine ⟨hsz1, ?_⟩
    obtain ⟨k', hk', hkl⟩ := hperm 0 (by omega)
    have hk0 : k' = 0 := by omega
    subst hk0; rw [hkl]; exact hval
  · rw [ite_eq_right hbin] at hmap; rw [ite_eq_right hbin]
    intro l hl
    rcases hmap l hl with rfl | ⟨k, hk, hval⟩
    · exact Or.inl rfl
    · obtain ⟨k', hk', hkl⟩ := hperm k hk
      exact Or.inr ⟨k', hk', by rw [hkl]; exact hval⟩

public theorem dk6_origMapped_of_origSubset {ar scr0 scr scr' : List (BitVec 32)}
    {v np nn : Nat} {exp : Nat → Nat}
    (hm : DefK6OrigMapped ar scr0 v np nn exp scr)
    (hs : DefK6OrigSubset scr scr') :
    DefK6OrigMapped ar scr0 v np nn exp scr' := by
  intro cid' hcid'
  obtain ⟨cid, hcid, haux_eq, hsz_eq, hperm⟩ := hs cid' hcid'
  have h1 := hm cid hcid
  dsimp only at h1 ⊢
  rw [haux_eq]
  refine ⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩
  have hmap := h1.2.2.2
  by_cases hbin : (scr0[if dk6Aux scr cid / 2048 = 0 then dk6Aux scr cid % 2048
      else m8NegOff + dk6Aux scr cid % 2048]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hbin] at hmap; rw [ite_eq_left hbin, hsz_eq]
    obtain ⟨hsz1, hval⟩ := hmap
    refine ⟨hsz1, ?_⟩
    obtain ⟨k', hk', hkl⟩ := hperm 0 (by omega)
    have hk0 : k' = 0 := by omega
    subst hk0; rw [hkl]; exact hval
  · rw [ite_eq_right hbin] at hmap; rw [ite_eq_right hbin]
    intro l hl
    rcases hmap l hl with rfl | ⟨k, hk, hval⟩
    · exact Or.inl rfl
    · obtain ⟨k', hk', hkl⟩ := hperm k hk
      exact Or.inr ⟨k', hk', by rw [hkl]; exact hval⟩

private theorem fc_nat_xor1_lt {x n : Nat} (hx : x < 2 * n) : x ^^^ 1 < 2 * n := by
  have hx1 : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
    apply Nat.eq_of_testBit_eq; intro b
    cases b with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero]
      by_cases hp : x % 2 = 0
      · rw [ite_eq_left hp, Nat.testBit_zero, Nat.testBit_zero]
        have h1 : (x + 1) % 2 = 1 := by omega
        simp [hp, h1]
      · rw [ite_eq_right hp, Nat.testBit_zero, Nat.testBit_zero]
        have h1 : x % 2 = 1 := by omega
        have h2 : (x - 1) % 2 = 0 := by omega
        simp [h1, h2]
    | succ b' =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ,
        show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit, Bool.xor_false]
      split <;> (rw [Nat.testBit_succ]; congr 1; omega)
  rw [hx1]; split <;> omega

/-- Assemble `DefK6Inv`, initial empty watch chains, and `DefK6OrigMapped` right after
`fcScalarsExpr`, `fcInitVarsExpr`, and `fcInitLitsExpr`. -/
public theorem fc_defK6_of_init {ar scr0 exp scr : List (BitVec 32)}
    {v np nn : Nat} {mv_s nv nc alen n_units : BitVec 32}
    (hmv : scr[fkhMaxV]? = some mv_s) (hnv : scr[fkhNv]? = some nv)
    (hnc : scr[fkhNc]? = some nc) (honc : scr[fkhOrigNc]? = some nc)
    (hlvl : scr[fkhLvl]? = some 0#32) (hte : scr[fkhTrlEnd]? = some 0#32)
    (hinc : scr[fkhIncons]? = some 0xFFFFFFFF#32)
    (hal : scr[fkhAlen]? = some alen) (hnu : scr[fkhNunits]? = some n_units)
    (hnv_le : nv.toNat ≤ mv_s.toNat) (hnc_le : nc.toNat ≤ 2 * mv_s.toNat)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat n_units.toNat scr)
    (hsem : FcSemClsOk ar scr0 v np nn mv_s.toNat nv.toNat nc.toNat n_units.toNat exp scr)
    (hvars : ∀ u < nv.toNat,
      scr[4224 + u]?.getD 0#32 = 0#32 ∧
      scr[4224 + mv_s.toNat + u]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      scr[4224 + 6 * mv_s.toNat + u]?.getD 0#32 = 0#32)
    (hlits : ∀ l < 2 * nv.toNat,
      scr[4224 + 9 * mv_s.toNat + l]?.getD 0#32 = 0#32 ∧
      scr[4224 + 11 * mv_s.toNat + l]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      scr[4224 + 45 * mv_s.toNat + l]?.getD 0#32 = 0xFFFFFFFF#32) :
    DefK6ClausesOk scr ∧ DefK6UnitsOk scr ∧
    DefK6WatchesOkWith scr (List.replicate (2 * nv.toNat) []) ∧
    DefK6TrailOk scr ∧ DefK6FlagsClean scr ∧
    DefK6OrigMapped ar scr0 v np nn (fun k => (exp[k]?.getD 0#32).toNat) scr := by
  have hcl : DefK6ClausesOk scr := by
    refine ⟨by rw [hnv, hmv]; exact hnv_le, by rw [honc, hnc]; exact Nat.le_refl _,
      fun cid hcid => ?_, fun c1 c2 h12 h2 => ?_⟩
    · rw [hnc, Option.getD_some] at hcid
      have hcf := hcls.2.1 cid hcid
      have hsf := hsem.1 cid hcid
      have hnlrn : ¬ dk6IsLrn scr cid := by
        unfold dk6IsLrn dk6Meta; rw [hmv, Option.getD_some]; exact Classical.not_not.mpr hcf.2.1
      refine ⟨?_, ?_, ?_, fun hl => absurd hl hnlrn⟩
      · simp only [dk6End, dk6Off, dk6Sz, dk6Meta, hmv, hal, Option.getD_some,
          hcf.2.1, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
        exact hcf.1
      · intro k hk
        unfold dk6Lit dk6Off; unfold dk6Sz dk6Meta at hk
        rw [hmv, Option.getD_some] at hk ⊢
        rw [hnv, Option.getD_some]; exact hsf.1 k hk
      · rw [honc, Option.getD_some]; exact ⟨fun _ => hnlrn, fun _ => hcid⟩
    · rw [hnc, Option.getD_some] at h2
      have hcf1 := hcls.2.1 c1 (by omega)
      simp only [dk6End, dk6Off, dk6Sz, dk6Meta, hmv, Option.getD_some,
        hcf1.2.1, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
      exact hsem.2.1 c1 c2 h12 h2
  have hun : DefK6UnitsOk scr := by
    refine ⟨by rw [hnu, hmv, Option.getD_some, Option.getD_some]; have := hcls.2.2; omega,
      fun ui hui => ?_⟩
    rw [hnu, Option.getD_some] at hui
    obtain ⟨hlt, hsz⟩ := hsem.2.2 ui hui
    dsimp only at hlt hsz ⊢
    rw [hmv, hnc, Option.getD_some, Option.getD_some]
    exact ⟨hlt, by unfold dk6Sz dk6Meta; rw [hmv, Option.getD_some]; exact hsz⟩
  have hwat : DefK6WatchesOkWith scr (List.replicate (2 * nv.toNat) []) := by
    have hfl : (List.replicate (2 * nv.toNat) ([] : List Nat)).flatten = [] := by
      induction (2 * nv.toNat) with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    refine ⟨by rw [hnv, Option.getD_some, List.length_replicate],
      by rw [hfl]; exact List.nodup_nil,
      fun l hl => ?_, fun l hl w hw => ?_, fun l1 hl1 _ _ w1 hw1 => ?_⟩
    · rw [hnv, Option.getD_some] at hl
      rw [hmv, Option.getD_some, List.getElem?_replicate, ite_eq_left hl, Option.getD_some]
      have hll := hlits l hl
      have h11 : scr[4224 + 11 * mv_s.toNat + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
        cases hq : scr[4224 + 11 * mv_s.toNat + l]? with
        | none => rfl
        | some x => rw [hq, Option.getD_some] at hll; exact hll.2.1
      have h45 : scr[4224 + 45 * mv_s.toNat + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
        cases hq : scr[4224 + 45 * mv_s.toNat + l]? with
        | none => rfl
        | some x => rw [hq, Option.getD_some] at hll; exact hll.2.2
      rw [h11, h45]; exact ⟨DefK6WChain.nil, rfl⟩
    · rw [hnv, Option.getD_some] at hl
      rw [List.getElem?_replicate, ite_eq_left hl, Option.getD_some] at hw; cases hw
    · rw [hnv, Option.getD_some] at hl1
      rw [List.getElem?_replicate, ite_eq_left hl1, Option.getD_some] at hw1; cases hw1
  have htrl : DefK6TrailOk scr := by
    unfold DefK6TrailOk DefK6TrailOkAt
    rw [hmv, hnv, hnc, hlvl, hte, hinc]
    dsimp only [Option.getD_some]
    have hte0 : (0#32 : BitVec 32).toNat = 0 := rfl
    refine ⟨by omega, by omega,
      fun l hl => Or.inl (hlits l hl).1,
      fun l hl => ⟨fun h1 => absurd (hlits l hl).1 (by rw [h1]; decide),
        fun h2 => absurd (hlits (l ^^^ 1) (fc_nat_xor1_lt hl)).1 (by rw [h2]; decide)⟩,
      fun l hl => ⟨fun hne => absurd (hlits l hl).1 hne, fun ⟨i, hi, _⟩ => by omega⟩,
      fun _ hi => by omega, fun _ _ _ hi => by omega,
      fun u hu _ => ⟨(hvars u hu).1, (hvars u hu).2.1⟩,
      fun _ _ _ hi => by omega, fun _ hi => by omega,
      fun hne => absurd rfl hne⟩
  have hfl : DefK6FlagsClean scr := by
    intro u hu
    rw [hnv, Option.getD_some] at hu
    rw [hmv, Option.getD_some, (hvars u hu).2.2]; decide
  have hmap : DefK6OrigMapped ar scr0 v np nn (fun k => (exp[k]?.getD 0#32).toNat) scr := by
    intro cid hcid
    rw [honc, Option.getD_some] at hcid
    have hsf := hsem.1 cid hcid
    simp only [dk6Aux, dk6Sz, dk6Meta, dk6Lit, dk6Off, hmv, Option.getD_some, Nat.add_zero]
    exact ⟨hsf.2.1, hsf.2.2.1, hsf.2.2.2.1, hsf.2.2.2.2⟩
  exact ⟨hcl, hun, hwat, htrl, hfl, hmap⟩

/-- `kissat_def_kitten_watch` preserves all non-watch parts of `DefK6Inv` and `DefK6OrigMapped`. -/
public theorem dk6_watch_pres_nonwatch {ar scr0 scr scr' : List (BitVec 32)}
    {v np nn mv : Nat} {exp : Nat → Nat}
    (hok : FidK6BufOk scr) (hlen : scr'.length = scr.length)
    (hmv : mv = (scr[fkhMaxV]?.getD 0#32).toNat)
    (hpres : ∀ idx < scr.length,
      (idx < 4224 + 11 * mv ∨ (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨
        4224 + 47 * mv ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hcl : DefK6ClausesOk scr) (hun : DefK6UnitsOk scr)
    (htrl : DefK6TrailOk scr) (hfl : DefK6FlagsClean scr)
    (hmap : DefK6OrigMapped ar scr0 v np nn exp scr) :
    DefK6ClausesOk scr' ∧ DefK6UnitsOk scr' ∧ DefK6TrailOk scr' ∧
    DefK6FlagsClean scr' ∧ DefK6OrigMapped ar scr0 v np nn exp scr' := by
  have hmv_lo := hok.1; have hfit := hok.2.2.1; have hnc_le := hok.2.2.2.2.1
  have h4224 : ∀ idx < 4224 + 11 * mv, scr'[idx]? = scr[idx]? := fun idx h =>
    hpres idx (by omega) (Or.inl h)
  have hmid : ∀ idx, 4224 + 29 * mv ≤ idx → idx < 4224 + 45 * mv → scr'[idx]? = scr[idx]? :=
    fun idx h1 h2 => hpres idx (by omega) (Or.inr (Or.inl ⟨h1, h2⟩))
  have har : ∀ idx, 4224 + 47 * mv ≤ idx → scr'[idx]? = scr[idx]? := fun idx h => by
    by_cases hlt : idx < scr.length
    · exact hpres idx hlt (Or.inr (Or.inr h))
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hmv' : scr'[fkhMaxV]? = scr[fkhMaxV]? := h4224 fkhMaxV (by unfold fkhMaxV; omega)
  have hnv' : scr'[fkhNv]? = scr[fkhNv]? := h4224 fkhNv (by unfold fkhNv; omega)
  have hnc' : scr'[fkhNc]? = scr[fkhNc]? := h4224 fkhNc (by unfold fkhNc; omega)
  have honc' : scr'[fkhOrigNc]? = scr[fkhOrigNc]? := h4224 fkhOrigNc (by unfold fkhOrigNc; omega)
  have hal' : scr'[fkhAlen]? = scr[fkhAlen]? := h4224 fkhAlen (by unfold fkhAlen; omega)
  have hnu' : scr'[fkhNunits]? = scr[fkhNunits]? := h4224 fkhNunits (by unfold fkhNunits; omega)
  have hcl_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * mv + c]? = scr[4224 + 29 * mv + c]? ∧
      scr'[4224 + 33 * mv + c]? = scr[4224 + 33 * mv + c]? ∧
      scr'[4224 + 37 * mv + c]? = scr[4224 + 37 * mv + c]? := fun c hc =>
    ⟨hmid _ (by omega) (by omega), hmid _ (by omega) (by omega), hmid _ (by omega) (by omega)⟩
  have hdk_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat,
      dk6Off scr' c = dk6Off scr c ∧ dk6Sz scr' c = dk6Sz scr c ∧
      dk6End scr' c = dk6End scr c ∧ dk6IsLrn scr' c = dk6IsLrn scr c ∧
      dk6Aux scr' c = dk6Aux scr c ∧
      (∀ k, dk6Lit scr' c k = dk6Lit scr c k) ∧
      (∀ j, dk6Ant scr' c j = dk6Ant scr c j) := fun c hc => by
    have ⟨ho, hm, ha⟩ := hcl_eq c hc
    refine ⟨by unfold dk6Off; dsimp only; rw [hmv', ← hmv, ho],
      by unfold dk6Sz dk6Meta; dsimp only; rw [hmv', ← hmv, hm],
      by simp only [dk6End, dk6Off, dk6Sz, dk6Aux, dk6Meta, hmv', ← hmv, ho, hm, ha],
      by unfold dk6IsLrn dk6Meta; dsimp only; rw [hmv', ← hmv, hm],
      by unfold dk6Aux; dsimp only; rw [hmv', ← hmv, ha],
      fun k => by unfold dk6Lit dk6Off; dsimp only; rw [hmv', ← hmv, ho, har _ (by omega)],
      fun j => by
        unfold dk6Ant dk6Off dk6Sz dk6Meta; dsimp only
        rw [hmv', ← hmv, ho, hm, har _ (by omega)]⟩
  have hcl' : DefK6ClausesOk scr' := by
    refine ⟨by rw [hnv', hmv']; exact hcl.1, by rw [honc', hnc']; exact hcl.2.1,
      fun c hc => ?_, fun c1 c2 h12 h2 => ?_⟩
    · rw [hnc'] at hc
      obtain ⟨he, hl, ho, hlrn⟩ := hcl.2.2.1 c hc
      obtain ⟨_, hsz, hend, his, haux, hlit, hant⟩ := hdk_eq c hc
      refine ⟨by rw [hend, hal']; exact he,
        fun k hk => by rw [hlit, hnv']; exact hl k (by rw [← hsz]; exact hk),
        by rw [honc', his]; exact ho,
        fun hl' => ?_⟩
      rw [his] at hl'
      obtain ⟨ha1, ha2⟩ := hlrn hl'
      refine ⟨fun j hj => by rw [hant]; exact ha1 j (by rw [← haux]; exact hj),
        fun β hsat => ?_⟩
      have hsat0 : ∀ j < dk6Aux scr c, dk6Sat β scr (dk6Ant scr c j) := fun j hj => by
        have ha_lt := ha1 j hj
        have h1 := hsat j (by rw [haux]; exact hj)
        rw [hant] at h1
        obtain ⟨k, hk, hvk⟩ := h1
        have hdk_a := hdk_eq (dk6Ant scr c j) (by omega)
        exact ⟨k, by rw [← hdk_a.2.1]; exact hk, by rw [← hdk_a.2.2.2.2.2.1]; exact hvk⟩
      obtain ⟨k, hk, hvk⟩ := ha2 β hsat0
      exact ⟨k, by rw [hsz]; exact hk, by rw [hlit]; exact hvk⟩
    · rw [hnc'] at h2
      rw [(hdk_eq c1 (by omega)).2.2.1, (hdk_eq c2 h2).1]
      exact hcl.2.2.2 c1 c2 h12 h2
  have hun' : DefK6UnitsOk scr' := by
    refine ⟨by rw [hnu', hmv']; exact hun.1, fun ui hui => ?_⟩
    rw [hnu'] at hui
    have hu := hun.2 ui hui
    have hule := hun.1
    dsimp only at hu ⊢
    rw [hmv', ← hmv, hmid _ (by omega) (by omega), hnc']
    refine ⟨by rw [hmv]; exact hu.1, ?_⟩
    have hlt : (scr[4224 + 41 * mv + ui]?.getD 0#32).toNat < (scr[fkhNc]?.getD 0#32).toNat := by
      rw [hmv]; exact hu.1
    rw [(hdk_eq _ hlt).2.1, hmv]; exact hu.2
  have htrl' : DefK6TrailOk scr' := by
    unfold DefK6TrailOk DefK6TrailOkAt at htrl ⊢
    have hlv' : scr'[fkhLvl]? = scr[fkhLvl]? := h4224 fkhLvl (by unfold fkhLvl; omega)
    have hte' : scr'[fkhTrlEnd]? = scr[fkhTrlEnd]? := h4224 fkhTrlEnd (by unfold fkhTrlEnd; omega)
    have hinc' : scr'[fkhIncons]? = scr[fkhIncons]? := h4224 fkhIncons (by unfold fkhIncons; omega)
    have hnv_le := hcl.1; have hte_le := htrl.1
    rw [hmv', hnv', hnc', hlv', hte', hinc']
    have hsz_e : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scr c :=
      fun c hc => (hdk_eq c hc).2.1
    have hlit_e : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, ∀ k, dk6Lit scr' c k = dk6Lit scr c k :=
      fun c hc => (hdk_eq c hc).2.2.2.2.2.1
    have hmv_eq : (scr[fkhMaxV]?.getD 0#32).toNat = mv := hmv.symm
    refine ⟨htrl.1, htrl.2.1,
      fun l hl => by rw [hmv_eq, h4224 _ (by omega), ← hmv_eq]; exact htrl.2.2.1 l hl,
      fun l hl => by
        have hxl := fc_nat_xor1_lt hl
        rw [hmv_eq, h4224 _ (by omega), h4224 _ (by omega), ← hmv_eq]; exact htrl.2.2.2.1 l hl,
      fun l hl => by
        rw [hmv_eq, h4224 _ (by omega), ← hmv_eq]
        constructor
        · intro hne
          obtain ⟨i, hi, heq⟩ := (htrl.2.2.2.2.1 l hl).mp hne
          exact ⟨i, hi, by rw [hmv_eq, h4224 _ (by omega), ← hmv_eq]; exact heq⟩
        · rintro ⟨i, hi, heq⟩
          rw [hmv_eq, h4224 _ (by omega), ← hmv_eq] at heq
          exact (htrl.2.2.2.2.1 l hl).mpr ⟨i, hi, heq⟩,
      fun i hi => by
        rw [hmv_eq, h4224 (4224 + 5 * mv + i) (by omega), ← hmv_eq]
        obtain ⟨h1, h2, h3, h4, h5⟩ := htrl.2.2.2.2.2.1 i hi
        have h1x := fc_nat_xor1_lt h1
        refine ⟨h1, by rw [hmv_eq, h4224 _ (by rw [← hmv_eq]; omega), ← hmv_eq]; exact h2,
          by rw [hmv_eq, h4224 _ (by rw [← hmv_eq]; omega), ← hmv_eq]; exact h3,
          by rw [h4224 _ (by omega)]; exact h4,
          by rw [h4224 _ (by omega)]; exact h5⟩,
      fun i j hij hj => by
        rw [hmv_eq, h4224 (4224 + 5 * mv + i) (by omega),
          h4224 (4224 + 5 * mv + j) (by omega), ← hmv_eq]
        have hlti := (htrl.2.2.2.2.2.1 i (by omega)).1
        have hltj := (htrl.2.2.2.2.2.1 j hj).1
        obtain ⟨h1, h2⟩ := htrl.2.2.2.2.2.2.1 i j hij hj
        exact ⟨h1, by rw [h4224 _ (by omega), h4224 _ (by omega)]; exact h2⟩,
      fun u hu hv0 => by
        rw [hmv_eq, h4224 _ (by omega), ← hmv_eq] at hv0
        rw [hmv_eq, h4224 _ (by omega), h4224 _ (by omega), ← hmv_eq]
        exact htrl.2.2.2.2.2.2.2.1 u hu hv0,
      fun i j hji hi => by
        dsimp only
        rw [hmv_eq, h4224 (4224 + 5 * mv + i) (by omega),
          h4224 (4224 + 5 * mv + j) (by omega)]
        have hlti := (htrl.2.2.2.2.2.1 i hi).1
        have hltj := (htrl.2.2.2.2.2.1 j (by omega)).1
        rw [hmv_eq] at hlti hltj
        rw [h4224 (4224 + _) (by omega), h4224 (4224 + _) (by omega),
          h4224 (4224 + mv + _) (by omega)]
        have hres := htrl.2.2.2.2.2.2.2.2.1 i j hji hi
        dsimp only at hres; rw [hmv_eq] at hres; exact hres,
      fun i hi => by
        dsimp only
        rw [hmv_eq, h4224 (4224 + 5 * mv + i) (by omega)]
        have hlt := (htrl.2.2.2.2.2.1 i hi).1
        rw [hmv_eq] at hlt
        rw [h4224 (4224 + mv + _) (by omega), h4224 (4224 + _) (by omega)]
        have hr0 := htrl.2.2.2.2.2.2.2.2.2.1 i hi
        dsimp only at hr0; rw [hmv_eq] at hr0
        rcases hr0 with hr0 | ⟨hrc, hex, hall⟩
        · exact Or.inl hr0
        · refine Or.inr ⟨hrc, ?_, ?_⟩
          · obtain ⟨k, hk, hkl⟩ := hex
            exact ⟨k, by rw [hsz_e _ hrc]; exact hk, by rw [hlit_e _ hrc]; exact hkl⟩
          · intro k hk hne
            rw [hsz_e _ hrc] at hk; rw [hlit_e _ hrc] at hne
            obtain ⟨j, hj, hjl⟩ := hall k hk hne
            exact ⟨j, hj, by rw [h4224 _ (by omega), hlit_e _ hrc]; exact hjl⟩,
      fun hne => by
        obtain ⟨hinc_lt, hall⟩ := htrl.2.2.2.2.2.2.2.2.2.2 hne
        refine ⟨hinc_lt, fun k hk => ?_⟩
        rw [hsz_e _ hinc_lt] at hk; rw [hlit_e _ hinc_lt]
        obtain ⟨j, hj, hjl, hlv0⟩ := hall k hk
        have hlk := (hcl.2.2.1 _ hinc_lt).2.1 k hk
        refine ⟨j, hj, by rw [hmv_eq, h4224 _ (by omega), ← hmv_eq]; exact hjl,
          by rw [h4224 _ (by omega)]; exact hlv0⟩⟩
  have hfl' : DefK6FlagsClean scr' := by
    intro u hu; rw [hnv'] at hu; have hnv_le := hcl.1
    have hmv_eq : (scr[fkhMaxV]?.getD 0#32).toNat = mv := hmv.symm
    rw [hmv', hmv_eq, h4224 _ (by omega), ← hmv_eq]; exact hfl u hu
  have hpres_orig : DefK6OrigPres scr scr' :=
    ⟨honc', hmv', fun c hc => by
      have honc_le := hcl.2.1
      have hdk := hdk_eq c (by omega)
      exact ⟨hdk.2.2.2.2.1, hdk.2.1, fun k hk => ⟨k, by rw [hdk.2.1]; exact hk, hdk.2.2.2.2.2.1 k⟩⟩⟩
  exact ⟨hcl', hun', htrl', hfl', dk6_origMapped_of_origPres hmap hpres_orig⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
