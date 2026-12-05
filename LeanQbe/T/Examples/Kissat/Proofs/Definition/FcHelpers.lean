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

/-!
# Pure & Frame Helpers for Definition DFc (`Proofs.Definition.FcHelpers`)

Shared pure `BitVec` / `List`, `ArrSet` carving, `DefArrLensOk` / `DefUnitStep`, and extraction
invariant helpers (`FcTmkReg`, `FcTmkClearInv`, `FcClsOk`) used across the DFc FrameCalc proofs
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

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

public theorem fc_shl1_xor1 {v : BitVec 32} {cv : Nat}
    (hv : v.toNat < cv) (hcv : 2 * cv + 1 < 2 ^ 30) :
    ((v <<< 1#32) ^^^ 1#32).toNat = 2 * v.toNat + 1 ∧
      (((v <<< 1#32) ||| 1#32) ^^^ 1#32).toNat = 2 * v.toNat := by
  have h := fc_shl1_add1_lt hv hcv
  rw [BitVec.toNat_xor, BitVec.toNat_xor, h.1, h.2]
  refine ⟨?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind)

public theorem fc_off_mul {k : Nat} {mv : BitVec 32} (hmv : mv.toNat ≤ 8192)
    (hk : k ≤ 64) : (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
  have := Nat.mul_le_mul hk hmv; grind

public theorem fc_off_add {k : Nat} {mv idx : BitVec 32}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 64) (hi : idx.toNat < 2 ^ 28) :
    (BitVec.setWidth 64 (4224#32 + BitVec.ofNat 32 k * mv + idx)).toNat =
      4224 + k * mv.toNat + idx.toNat := by
  have := Nat.mul_le_mul hk hmv; grind

public theorem fc_off_add1 {mv idx : BitVec 32}
    (hmv : mv.toNat ≤ 8192) (hi : idx.toNat < 2 ^ 28) :
    (BitVec.setWidth 64 (4224#32 + mv + idx)).toNat =
      4224 + mv.toNat + idx.toNat := by
  grind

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

public abbrev gatesNonCallArrs : List ArrayFieldTag :=
  defGatesArrs.filter (· ∉ defGateCallArrs)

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

public abbrev gatesNonScrArrs : List ArrayFieldTag :=
  defGatesArrs.filter (· ≠ .scratch_buf)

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
  simp only [defExtractArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

public theorem arrSet_carve_extract_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h defExtractArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h extractNonScrArrs vs) :=
  ArrSet.extract_filter (a := .scratch_buf) (by decide) defExtractArrs_nodup

public theorem arrSet_carve_unit_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h defUnitArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h unitNonScrArrs vs) :=
  ArrSet.extract_filter (a := .scratch_buf) (by decide) defUnitArrs_nodup

public theorem arrSet_carve_gates_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h defGatesArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h gatesNonScrArrs vs) :=
  ArrSet.extract_filter (a := .scratch_buf) (by decide) defGatesArrs_nodup

public theorem arrSet_carve_gates_call (h : FullHdr) (vs : ArrVals) :
    ArrSet h defGatesArrs vs =
      (ArrSet h defGateCallArrs vs ⋆ ArrSet h gatesNonCallArrs vs) :=
  ArrSet.carve defGateCallArrs defGateCallArrs_sub_gates defGatesArrs_nodup defGateCallArrs_nodup

public theorem arrSet_carve_gates_unit (h : FullHdr) (vs : ArrVals) :
    ArrSet h defGatesArrs vs =
      (array (t := i8) h.lit_mark vs.lit_mark ⋆ ArrSet h defUnitArrs vs) := rfl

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
  refine ⟨by omega, fun i hi => ?_, fun x hx hnz => ?_⟩
  · grind [List.getElem?_set_ne, List.getElem?_set_self]
  · by_cases hxv : x = v
    · exact ⟨nv, by omega, by grind [List.getElem?_set_self]⟩
    · obtain ⟨i, hi, _, _⟩ := hb x hx (by grind [List.getElem?_set_ne])
      exact ⟨i, by omega, by grind [List.getElem?_set_ne]⟩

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
  refine ⟨by omega, fun i hki hi => ?_, fun v hv hnz => ?_⟩
  · have := hf i (by omega) hi
    grind [List.getElem?_set_ne, List.getElem?_eq_getElem]
  · have hnev : (exp[k]'hexp).toNat ≠ v := by
      grind [List.getElem?_set_self, List.getElem?_eq_getElem]
    obtain ⟨i, hki, hi, _, _⟩ := hb v hv (by grind [List.getElem?_set_ne])
    exact ⟨i, by grind [List.getElem?_eq_getElem], hi, by grind [List.getElem?_set_ne]⟩

public theorem fc_tmkClear_done {nv cur_vars : Nat} {exp tmk : List (BitVec 32)}
    (hinv : FcTmkClearInv nv nv cur_vars exp tmk) :
    TmkZeroArr tmk cur_vars := by
  grind [FcTmkClearInv, TmkZeroArr]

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
    FcClsOk mv_nat nc_n alen_n n_units_n scr' := by
  grind [FcClsOk]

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
  grind [FidK6BufOk, FcClsOk, fkhMaxV, fkhNc, fkhAlen, fkhAcap]

public theorem fc_bufOk_watch_frame {scr scr' : List (BitVec 32)} {mv : Nat}
    (hok : FidK6BufOk scr) (hscr' : scr'.length = scr.length)
    (hmv : mv = (scr[fkhMaxV]?.getD 0#32).toNat)
    (hagree : ∀ idx, idx < scr.length →
      idx < 4224 + 11 * mv ∨ (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨
        4224 + 47 * mv ≤ idx →
      scr'[idx]? = scr[idx]?) :
    FidK6BufOk scr' := by
  have := hok.1; have := hok.2.2.1; have := hok.2.2.2.2.1
  exact fidK6BufOk_of_pres hok hscr' (by grind [fkhMaxV]) (by grind [fkhNc])
    (by grind [fkhAlen]) (by grind [fkhAcap]) (fun cid hcid => by grind [fkhMaxV, fkhNc])

end LeanQbe.T.Examples.Kissat.Proofs.Definition
