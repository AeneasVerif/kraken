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
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem fc_trunc_ofNat64_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 n)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

public theorem fc_add1_toNat {x : BitVec 32} {lim : Nat}
    (hx : x.toNat < lim) (hl : lim < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  bv_omega

public theorem fc_mul4_div4 (p : BitVec 64) (hp : p.toNat < 2 ^ 61) :
    (p * 4#64).toNat / 4 = p.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

public theorem fc_shl_bv32 {k : Nat} {x : BitVec 32} (hk : k ≤ 4)
    (hx : x.toNat < 2 ^ 28) : (x <<< k).toNat = x.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hpow : 2 ^ k ≤ 16 := Nat.pow_le_pow_right (by omega) hk
  have hx' : x.toNat ≤ 2 ^ 28 - 1 := by omega
  have hmul : x.toNat * 2 ^ k ≤ (2 ^ 28 - 1) * 16 := Nat.mul_le_mul hx' hpow
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmul (by decide))]

public theorem fc_shl1_add1_lt {x : BitVec 32} {n : Nat}
    (hx : x.toNat < n) (hn : 2 * n + 1 < 2 ^ 30) :
    (x <<< 1#32).toNat = 2 * x.toNat ∧
    ((x <<< 1#32) ||| 1#32).toNat = 2 * x.toNat + 1 := by
  have h1 : (x <<< 1#32).toNat = 2 * x.toNat := by
    change (x <<< 1).toNat = 2 * x.toNat
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : ((x <<< 1#32) ||| 1#32).toNat = 2 * x.toNat + 1 := by
    rw [BitVec.toNat_or, h1, show (1#32 : BitVec 32).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      simp [show (2 * x.toNat + 1) % 2 = 1 by omega]
    | succ j =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit, Bool.or_false,
        show (2 * x.toNat) / 2 = x.toNat by omega,
        show (2 * x.toNat + 1) / 2 = x.toNat by omega]
  exact ⟨h1, h2⟩

public theorem fc_shl1_and_1 (v : BitVec 32) :
    ((v <<< 1#32) &&& 1#32) = 0#32 ∧ (((v <<< 1#32) ||| 1#32) &&& 1#32) = 1#32 := by
  have hz : (v <<< 1#32).toNat % 2 = 0 := by
    change (v <<< 1).toNat % 2 = 0
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      ← Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)]
    simp [Nat.mul_mod_right]
  have h1bit : ∀ j : Nat, Nat.testBit 1 (j + 1) = false := fun j => by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
      (by have : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (by omega) 2; omega : 1 < 2 ^ (j + 1))]
    decide
  have h0 : ((v <<< 1#32) &&& 1#32).toNat = 0 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod, hz]
  have h1 : (((v <<< 1#32) ||| 1#32) &&& 1#32).toNat = 1 := by
    rw [BitVec.toNat_and, BitVec.toNat_or, show (1#32 : BitVec 32).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero]
      simp [show (1 : Nat) % 2 = 1 by decide]
    | succ j => rw [Nat.testBit_and, h1bit j, Bool.and_false]
  exact ⟨BitVec.eq_of_toNat_eq h0, BitVec.eq_of_toNat_eq h1⟩

public theorem fc_shl1_xor1 {v : BitVec 32} {cv : Nat}
    (hv : v.toNat < cv) (hcv : 2 * cv + 1 < 2 ^ 30) :
    ((v <<< 1#32) ^^^ 1#32).toNat = 2 * v.toNat + 1 ∧
      (((v <<< 1#32) ||| 1#32) ^^^ 1#32).toNat = 2 * v.toNat := by
  have hsh := fc_shl1_add1_lt hv hcv
  have h20 : (2 * v.toNat) / 2 = v.toNat := by omega
  have h21 : (2 * v.toNat + 1) / 2 = v.toNat := by omega
  have h0 : ((v <<< 1#32) ^^^ 1#32).toNat = 2 * v.toNat + 1 := by
    rw [BitVec.toNat_xor, hsh.1, show (1#32 : BitVec 32).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_zero, show (2 * v.toNat + 1) % 2 = 1 by omega]
    | succ j =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit, Bool.xor_false, h21, h20]
  have h1 : (((v <<< 1#32) ||| 1#32) ^^^ 1#32).toNat = 2 * v.toNat := by
    rw [BitVec.toNat_xor, hsh.2, show (1#32 : BitVec 32).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_zero, show (2 * v.toNat + 1) % 2 = 1 by omega]
    | succ j =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit, Bool.xor_false, h21, h20]
  exact ⟨h0, h1⟩

public theorem fc_off_mul {k : Nat} {mv : BitVec 32} (hmv : mv.toNat ≤ 8192)
    (hk : k ≤ 64) : (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
  have hmul : k * mv.toNat ≤ 64 * 8192 := Nat.mul_le_mul hk hmv
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (4224#32 : BitVec 32).toNat = 4224 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : k * mv.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]

public theorem fc_off_add {k : Nat} {mv idx : BitVec 32}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 64) (hi : idx.toNat < 2 ^ 28) :
    (BitVec.setWidth 64 (4224#32 + BitVec.ofNat 32 k * mv + idx)).toNat =
      4224 + k * mv.toNat + idx.toNat := by
  have h1 := fc_off_mul hmv hk
  have hmul : k * mv.toNat ≤ 64 * 8192 := Nat.mul_le_mul hk hmv
  rw [fc_zext32_toNat, BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]

public theorem fc_off_add1 {mv idx : BitVec 32}
    (hmv : mv.toNat ≤ 8192) (hi : idx.toNat < 2 ^ 28) :
    (BitVec.setWidth 64 (4224#32 + mv + idx)).toNat =
      4224 + mv.toNat + idx.toNat := by
  rw [fc_zext32_toNat, BitVec.toNat_add, BitVec.toNat_add,
    show (4224#32 : BitVec 32).toNat = 4224 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

public theorem fc_mask_widx {mbase eid : BitVec 32}
    (hm : mbase = 4002#32 ∨ mbase = 4066#32) (heid : eid.toNat < 2001) :
    let widx := mbase + (eid >>> 5#32)
    4002 ≤ widx.toNat ∧ widx.toNat < 4130 := by
  have hsh : (eid >>> 5#32).toNat = eid.toNat / 32 := by
    change (eid >>> 5).toNat = eid.toNat / 32
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hbv : (mbase + (eid >>> 5#32)).toNat = mbase.toNat + eid.toNat / 32 := by
    rcases hm with rfl | rfl <;> bv_omega
  rcases hm with rfl | rfl
  · change 4002 ≤ _ ∧ _ < 4130; rw [hbv]; simp only [BitVec.toNat_ofNat]; omega
  · change 4002 ≤ _ ∧ _ < 4130; rw [hbv]; simp only [BitVec.toNat_ofNat]; omega

public theorem fc_eid_bits {side eid : BitVec 32}
    (hs : side = 0#32 ∨ side = 1#32) (he : eid.toNat < 2001) :
    let raw := (side <<< 11#32) ||| eid
    raw.toNat < 4096 ∧
    (raw &&& 2047#32).toNat = eid.toNat ∧
    (raw >>> 11#32 = 0#32 ↔ side = 0#32) ∧
    (raw &&& 2047#32) = eid := by
  have hlt11 : eid.toNat < 2 ^ 11 := by omega
  have hmask : ∀ r : BitVec 32, (r &&& 2047#32).toNat = r.toNat % 2048 := fun r => by
    rw [BitVec.toNat_and, show (2047#32 : BitVec 32).toNat = 2 ^ 11 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod r.toNat 11
  have heid_m : eid &&& 2047#32 = eid :=
    BitVec.eq_of_toNat_eq (by rw [hmask, Nat.mod_eq_of_lt hlt11])
  have heid_s : eid >>> 11#32 = 0#32 := BitVec.eq_of_toNat_eq (by
    change (eid >>> 11).toNat = 0
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt11])
  rcases hs with rfl | rfl
  · have hz : (0#32 <<< 11#32 ||| eid) = eid := by
      change (0#32 <<< 11 ||| eid) = eid; simp [BitVec.zero_shiftLeft]
    dsimp only; rw [hz]
    exact ⟨by omega, by rw [heid_m], ⟨fun _ => rfl, fun _ => heid_s⟩, heid_m⟩
  · have h2048 : (1#32 <<< 11#32 : BitVec 32) = 2048#32 := by decide
    dsimp only; rw [h2048]
    have hlt4k : (2048#32 ||| eid).toNat < 4096 := by
      rw [BitVec.toNat_or, show (2048#32 : BitVec 32).toNat = 2048 by decide]
      exact Nat.or_lt_two_pow (by decide : 2048 < 2 ^ 12) (by omega : eid.toNat < 2 ^ 12)
    have hm : (2048#32 ||| eid) &&& 2047#32 = eid := by
      rw [BitVec.and_or_distrib_right, show (2048#32 &&& 2047#32) = 0#32 by decide, heid_m,
        BitVec.zero_or]
    have hshr : (2048#32 ||| eid) >>> 11#32 ≠ 0#32 := by
      have : ((2048#32 ||| eid) >>> 11#32) = (2048#32 >>> 11#32) ||| (eid >>> 11#32) := by
        apply BitVec.eq_of_toNat_eq
        change ((2048#32 ||| eid) >>> 11).toNat = ((2048#32 >>> 11) ||| (eid >>> 11)).toNat
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_or,
          BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight]
        exact Nat.shiftRight_or_distrib
      rw [this, heid_s, show (2048#32 >>> 11#32) = 1#32 by decide]
      decide
    exact ⟨hlt4k, by rw [hm], ⟨fun h => absurd h hshr, fun h => by cases h⟩, hm⟩

/-! ## 2. `ArrSet` Carving & `DefArrLensOk` / `DefHdrBounds` Helpers -/

public abbrev gatesNonCallArrs : List ArrayFieldTag :=
  defGatesArrs.filter (· ∉ defGateCallArrs)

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
    (hl .tarjan_mark (by decide)) (hl .glue_used (by decide)) hscr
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
    hfuel htmp hwsort htmk (hl .glue_used (by decide)) hscr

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
  have hnv1 : nv + 1 < 2 ^ 32 := by omega
  have hv32 : v < 2 ^ 32 := by omega
  refine ⟨by omega, fun i hi => ?_, fun x hx hnz => ?_⟩
  · by_cases hin : i < nv
    · have hexpi := hreg.2.1 i hin
      have hne : (exp[i]?.getD 0#32).toNat ≠ v := by
        intro heq; have hnz := hexpi.2; rw [heq, hz] at hnz; simp at hnz
      have he1 : ((exp.set nv (BitVec.ofNat 32 v))[i]?.getD 0#32).toNat =
          (exp[i]?.getD 0#32).toNat := by simp [List.getElem?_set_ne (by omega : nv ≠ i)]
      rw [he1]
      have ht1 :
          ((tmk.set v (BitVec.ofNat 32 (nv + 1)))[(exp[i]?.getD 0#32).toNat]?.getD 0#32).toNat =
          (tmk[(exp[i]?.getD 0#32).toNat]?.getD 0#32).toNat := by
        simp [List.getElem?_set_ne (Ne.symm hne)]
      rw [ht1]; exact hexpi
    · have hieq : i = nv := by omega
      subst hieq; simp [hexp, htmk, Nat.mod_eq_of_lt hv32, Nat.mod_eq_of_lt hnv1, hv]
  · by_cases hxv : x = v
    · subst hxv; exact ⟨nv, by omega, by simp [hexp, Nat.mod_eq_of_lt hv32],
        by simp [htmk, Nat.mod_eq_of_lt hnv1]⟩
    · have ht1 : (tmk.set v (BitVec.ofNat 32 (nv + 1)))[x]? = tmk[x]? :=
        List.getElem?_set_ne (Ne.symm hxv)
      rw [ht1] at hnz; rcases hreg.2.2 x hx hnz with ⟨i, hi, hexi, hti⟩
      exact ⟨i, by omega, by simpa [List.getElem?_set_ne (by omega : nv ≠ i)] using hexi,
        by simpa [ht1] using hti⟩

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
  have hkinfo := hinv.2.1 k (Nat.le_refl k) hk
  have hkget : exp[k]?.getD 0#32 = exp[k]'hexp := by simp [List.getElem?_eq_getElem hexp]
  rw [hkget] at hkinfo
  have hklt : (exp[k]'hexp).toNat < tmk.length := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro i hki hi
    have hiinfo := hinv.2.1 i (by omega) hi
    refine ⟨hiinfo.1, ?_⟩
    have hne : (exp[k]'hexp).toNat ≠ (exp[i]?.getD 0#32).toNat := by
      intro heq; have h2 := hiinfo.2; rw [← heq, hkinfo.2] at h2; omega
    simpa [List.getElem?_set_ne hne] using hiinfo.2
  · intro v hv hnz
    have hnev : (exp[k]'hexp).toNat ≠ v := by
      intro heq; subst heq
      have hset : (tmk.set (exp[k]'hexp).toNat 0#32)[(exp[k]'hexp).toNat]? = some 0#32 :=
        List.getElem?_set_self hklt
      simp [hset] at hnz
    rw [List.getElem?_set_ne hnev] at hnz
    rcases hinv.2.2 v hv hnz with ⟨i, hki, hi, hexi, hti⟩
    have hki' : k + 1 ≤ i := by
      by_cases hkeq : i = k
      · subst hkeq; rw [hkget] at hexi; exact absurd hexi hnev
      · omega
    exact ⟨i, hki', hi, hexi, by simpa [List.getElem?_set_ne hnev] using hti⟩

public theorem fc_tmkClear_done {nv cur_vars : Nat} {exp tmk : List (BitVec 32)}
    (hinv : FcTmkClearInv nv nv cur_vars exp tmk) :
    TmkZeroArr tmk cur_vars := by
  intro v hv
  by_cases hz : tmk[v]?.getD 0#32 = 0#32
  · exact hz
  · rcases hinv.2.2 v hv hz with ⟨i, h1, h2, _, _⟩; omega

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
  refine ⟨h.1, fun cid hcid => ?_, h.2.2⟩
  have hnc_le := h.1
  have hc := h.2.1 cid hcid
  have h1 := hpre (4224 + 29 * mv_nat + cid) (by omega) (by omega)
  have h2 := hpre (4224 + 33 * mv_nat + cid) (by omega) (by omega)
  have h3 := hpre (4224 + 37 * mv_nat + cid) (by omega) (by omega)
  simpa [h1, h2, h3] using hc

public theorem fc_bufOk_of_init {scr : List (BitVec 32)} {mv_s nc alen acap_s : BitVec 32}
    {nu : Nat}
    (hmv_lo : 256 ≤ mv_s.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hcap : 4224 + 45 * mv_s.toNat + acap_s.toNat ≤ scr.length)
    (hlen_lt : scr.length < 2 ^ 30)
    (hscr4193 : scr[fkhNc]? = some nc) (hscr4206 : scr[fkhAlen]? = some alen)
    (hscr4207 : scr[fkhAcap]? = some acap_s) (hscr4214 : scr[fkhMaxV]? = some mv_s)
    (hnc : nc.toNat ≤ 4 * mv_s.toNat) (halen : alen.toNat ≤ acap_s.toNat)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat nu scr) :
    FidK6BufOk scr := by
  dsimp only [FidK6BufOk]
  rw [hscr4214, hscr4193, hscr4206, hscr4207]
  simp only [Option.getD_some]
  refine ⟨hmv_lo, hmv_hi, hcap, hlen_lt, hnc, halen, ?_⟩
  intro cid hcid
  have hc := hcls.2.1 cid hcid
  refine ⟨by omega, fun hlrn => absurd hc.2.1 hlrn⟩

public theorem fc_bufOk_watch_frame {scr scr' : List (BitVec 32)} {mv : Nat}
    (hok : FidK6BufOk scr) (hscr' : scr'.length = scr.length)
    (hmv : mv = (scr[fkhMaxV]?.getD 0#32).toNat)
    (hagree : ∀ idx, idx < scr.length → idx < 4224 + 11 * mv ∨ 4224 + 29 * mv ≤ idx →
      scr'[idx]? = scr[idx]?) :
    FidK6BufOk scr' := by
  subst hmv
  have hlo := hok.1
  have hfit := hok.2.2.1
  have hnc_le := hok.2.2.2.2.1
  refine fidK6BufOk_of_pres hok hscr'
    (hagree fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)))
    (hagree fkhNc (by unfold fkhNc; omega) (Or.inl (by unfold fkhNc; omega)))
    (hagree fkhAlen (by unfold fkhAlen; omega) (Or.inl (by unfold fkhAlen; omega)))
    (hagree fkhAcap (by unfold fkhAcap; omega) (Or.inl (by unfold fkhAcap; omega))) ?_
  intro cid hcid
  dsimp only
  have h1 := hagree (4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid) (by omega)
    (Or.inr (by omega))
  have h2 := hagree (4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid) (by omega)
    (Or.inr (by omega))
  have h3 := hagree (4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid) (by omega)
    (Or.inr (by omega))
  exact ⟨h1, by rw [h2], by rw [h2], h3⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
