/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Proofs.AcbMath
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# Shared Scratch-Frame & Aliasing-Mode Combinators for `acb` WP Proofs (`Flint/Proofs/AcbKit.lean`)

Reusable zero-duplication FrameCalc kit shared by `AcbArith.lean` and `AcbTrans.lean`:
* Scratch carving & restoration lemmas for every `arb_t`/`acb_t`/`mag_t` frame in `Src/Acb.lean`
  (`1/3/4/5/6/7` `arb_t`s, `3 arb + 1 mag`, `5 arb + 1 mag`, `2/5/6` `acb_t`s).
* `AcbUnMode` (`disj`/`inplace`) and `AcbBinMode` (`disj`/`inplaceL`/`inplaceR`/`eqArgs`/`sq`)
  predicates, monotonicity/slot-drop lemmas, and `Spec.or` lift combinators.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.AcbArbDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. `AcbCtxPtrs`, `AcbFull` Predicate Bridges, & Scratch Frame Helpers -/

theorem acbCtxPtrs_to_at {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    (hcap : cap < 2 ^ 58) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    (ArbCtxAt ctx st scr cap ⋆ R) m := by
  unfold AcbCtxPtrs at hm
  exact arbCtx_pack hcap (by framecalc using hm)

theorem arbCtxAt_to_acbCtxPtrs {ctx scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbCtxAt ctx st scr cap ⋆ R) m) :
    ∃ pool : BitVec 64, cap < 2 ^ 58 ∧ (AcbCtxPtrs ctx pool st scr cap ⋆ R) m := by
  obtain ⟨pool, hcap, hu⟩ := arbCtx_unpack hm
  exact ⟨pool, hcap, by unfold AcbCtxPtrs; framecalc using hu⟩

theorem acbCtxPtrs_load_pool {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    loadVal m i64 ctx = some pool := by
  unfold AcbCtxPtrs at hm
  exact loadVal_cell64 (by framecalc using hm)

theorem acbCtxPtrs_load_scr {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    loadVal m i64 (ctx + 8#64) = some scr := by
  unfold AcbCtxPtrs at hm
  exact loadVal_cell64 (by framecalc using hm)

theorem acbCtxPtrs_load_cap {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    loadVal m i64 (ctx + 16#64) = some (BitVec.ofNat 64 cap) := by
  unfold AcbCtxPtrs at hm
  exact loadVal_cell64 (by framecalc using hm)

theorem acbCtxPtrs_restore_hdr {ctx pool s0 sCur cCur : BitVec 64} {st : PoolState}
    {c0 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region s0 c0 ⋆ R) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) s0) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st s0 c0 ⋆ R)
      (storeMem (storeMem m i64 (ctx + 8#64) s0) i64 (ctx + 16#64) (BitVec.ofNat 64 c0)) := by
  obtain ⟨hok1, hm1⟩ := store_cell64 s0 (by framecalc using hm :
    (cell64 (ctx + 8#64) sCur ⋆ (cell64 ctx pool ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region s0 c0 ⋆ R)) m)
  obtain ⟨hok2, hm2⟩ := store_cell64 (BitVec.ofNat 64 c0) (by framecalc using hm1 :
    (cell64 (ctx + 16#64) cCur ⋆ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) s0 ⋆
      BiPool.At pool st ⋆ region s0 c0 ⋆ R)) (storeMem m i64 (ctx + 8#64) s0))
  exact ⟨hok1, hok2, by unfold AcbCtxPtrs; framecalc using hm2⟩

theorem arbVal_pos_of_isStrictlyPos {v : ArbVal} {r : CReal}
    (hp : v.isStrictlyPos = true) (hr : v.contains r) : (0 : CReal) < r := by
  cases v with
  | indet => simp [ArbVal.isStrictlyPos] at hp
  | ball b =>
    simp only [ArbVal.isStrictlyPos, decide_eq_true_eq] at hp
    simp only [ArbVal.contains, CReal.inBall] at hr
    have hlt : (0 : CReal) < CReal.ofRat (b.mid - b.rad) := (CReal.ofRat_lt_iff 0 _).mpr hp
    exact ⟨CReal.le_trans hlt.1 hr.1, fun h0 => hlt.2 (CReal.le_antisymm hlt.1 (h0 ▸ hr.1))⟩

theorem arbVal_neg_of_isStrictlyNeg {v : ArbVal} {r : CReal}
    (hn : v.isStrictlyNeg = true) (hr : v.contains r) : r < (0 : CReal) := by
  cases v with
  | indet => simp [ArbVal.isStrictlyNeg] at hn
  | ball b =>
    simp only [ArbVal.isStrictlyNeg, decide_eq_true_eq] at hn
    simp only [ArbVal.contains, CReal.inBall] at hr
    have hlt : CReal.ofRat (b.mid + b.rad) < (0 : CReal) := (CReal.ofRat_lt_iff _ 0).mpr hn
    exact ⟨CReal.le_trans hr.2 hlt.1, fun h0 => hlt.2 (CReal.le_antisymm hlt.1 (h0 ▸ hr.2))⟩

theorem arbVal_not_pos_and_neg {v : ArbVal}
    (hp : v.isStrictlyPos = true) (hn : v.isStrictlyNeg = true) : False := by
  cases v with
  | indet => simp [ArbVal.isStrictlyPos] at hp
  | ball b =>
    simp only [ArbVal.isStrictlyPos, decide_eq_true_eq] at hp
    simp only [ArbVal.isStrictlyNeg, decide_eq_true_eq] at hn
    have hnn := b.rad_nonneg; grind

theorem arbVal_isExactZero_iff {v : ArbVal} :
    v.isExactZero = true ↔ v = .ball (RatBall.point 0) := by
  cases v with
  | indet => simp [ArbVal.isExactZero]
  | ball b =>
    simp only [ArbVal.isExactZero, decide_eq_true_eq]
    constructor
    · rintro ⟨hm, hr⟩
      cases b with | mk mid rad hnn =>
      dsimp only at hm hr; subst hm; subst hr; rfl
    · intro h
      have := congrArg (fun x => match x with | .ball b' => (b'.mid, b'.rad) | .indet => (0, 0)) h
      simp only [RatBall.point, Prod.mk.injEq] at this
      exact this

theorem arbVal_eq_zero_of_isExactZero {v : ArbVal} {r : CReal}
    (hz : v.isExactZero = true) (hr : v.contains r) : r = 0 := by
  rw [arbVal_isExactZero_iff.mp hz] at hr
  exact (arbVal_contains_point_iff 0 r).mp hr

theorem acbVal_eq_zero_of_isExactZero {v : AcbVal} {w : CComplex}
    (hz : v.isExactZero = true) (hw : v.contains w) : w = (0, 0) := by
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hz
  exact Prod.ext (arbVal_eq_zero_of_isExactZero h1 hw.1) (arbVal_eq_zero_of_isExactZero h2 hw.2)

theorem acbVal_im_eq_zero_of_isReal {v : AcbVal} {w : CComplex}
    (hr : v.isReal = true) (hw : v.contains w) : w.2 = 0 :=
  arbVal_eq_zero_of_isExactZero hr hw.2

theorem acb_restore1_arb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h40 : 40 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 40#64) (scrCap - 40) ⋆ ArbSlot scrPtr ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  unfold AcbCtxPtrs at hm
  have h1 := region_collapse_arb (p := scrPtr) (n := scrCap - 40) (by omega)
    (by framecalc using hm : (ArbSlot scrPtr ⋆ region (scrPtr + 40#64) (scrCap - 40) ⋆ _) m)
  rw [show 40 + (scrCap - 40) = scrCap by omega] at h1
  exact acbCtxPtrs_restore_hdr (by framecalc using h1)

theorem acb_carve3_arb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 120 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆ P) m := by
  have h1 := region_carve_arb (p := scrPtr) (n := 80) (by decide) hm
  have h2 := region_carve_arb (p := scrPtr + 40#64) (n := 40) (by decide)
    (by framecalc using h1 : (region (scrPtr + 40#64) 80 ⋆ _) m)
  have h3 := sep_mono (P' := ArbSlot (scrPtr + 80#64)) (fun _ h => region40_to_arbSlot h)
    (by rw [BitVec.add_assoc] at h2; framecalc using h2 : (region (scrPtr + 80#64) 40 ⋆ _) m)
  framecalc using h3

theorem acb_restore3_arb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h120 : 120 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 120#64) (scrCap - 120) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  unfold AcbCtxPtrs at hm
  have h1 := region_collapse_arb (p := scrPtr + 80#64) (n := scrCap - 120) (m := m) (by omega)
    (by have heq : scrPtr + 80#64 + 40#64 = scrPtr + 120#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using hm)
  have h2 := region_collapse_arb (p := scrPtr + 40#64) (n := 40 + (scrCap - 120)) (m := m)
    (by omega)
    (by have heq : scrPtr + 40#64 + 40#64 = scrPtr + 80#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h1)
  have h3 := region_collapse_arb (p := scrPtr) (n := 40 + (40 + (scrCap - 120))) (m := m)
    (by omega) (by framecalc using h2)
  rw [show 40 + (40 + (40 + (scrCap - 120))) = scrCap by omega] at h3
  exact acbCtxPtrs_restore_hdr (by framecalc using h3)

theorem acb_carve3_arb_mag {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 136 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      MagSlot (scrPtr + 120#64) ⋆ P) m := by
  have h0 : (region scrPtr 120 ⋆ (region (scrPtr + 120#64) 16 ⋆ P)) m := by
    rw [show (136 : Nat) = 120 + 16 by decide, region_split (by decide)] at hm
    framecalc using hm
  have h3 := acb_carve3_arb h0
  have h4 := sep_mono (P' := MagSlot (scrPtr + 120#64)) (fun _ h => region16_to_magSlot h)
    (by framecalc using h3 : (region (scrPtr + 120#64) 16 ⋆ _) m)
  framecalc using h4

theorem acb_restore3_arb_mag {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h136 : 136 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 136#64) (scrCap - 136) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      MagSlot (scrPtr + 120#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  unfold AcbCtxPtrs at hm
  have h0 := region_collapse_mag (p := scrPtr + 120#64) (n := scrCap - 136) (m := m) (by omega)
    (by have heq : scrPtr + 120#64 + 16#64 = scrPtr + 136#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using hm)
  rw [show 16 + (scrCap - 136) = scrCap - 120 by omega] at h0
  have h1 := region_collapse_arb (p := scrPtr + 80#64) (n := scrCap - 120) (m := m) (by omega)
    (by have heq : scrPtr + 80#64 + 40#64 = scrPtr + 120#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h0)
  have h2 := region_collapse_arb (p := scrPtr + 40#64) (n := 40 + (scrCap - 120)) (m := m)
    (by omega)
    (by have heq : scrPtr + 40#64 + 40#64 = scrPtr + 80#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h1)
  have h3 := region_collapse_arb (p := scrPtr) (n := 40 + (40 + (scrCap - 120))) (m := m)
    (by omega) (by framecalc using h2)
  rw [show 40 + (40 + (40 + (scrCap - 120))) = scrCap by omega] at h3
  exact acbCtxPtrs_restore_hdr (by framecalc using h3)

theorem acb_carve4_arb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 160 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ P) m := by
  have h0 : (region scrPtr 120 ⋆ (region (scrPtr + 120#64) 40 ⋆ P)) m := by
    rw [show (160 : Nat) = 120 + 40 by decide, region_split (by decide)] at hm
    framecalc using hm
  have h3 := acb_carve3_arb h0
  have h4 := sep_mono (P' := ArbSlot (scrPtr + 120#64)) (fun _ h => region40_to_arbSlot h)
    (by framecalc using h3 : (region (scrPtr + 120#64) 40 ⋆ _) m)
  framecalc using h4

theorem acb_restore4_arb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h160 : 160 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 160#64) (scrCap - 160) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  unfold AcbCtxPtrs at hm
  have h1 := region_collapse_arb (p := scrPtr + 120#64) (n := scrCap - 160) (m := m) (by omega)
    (by have heq : scrPtr + 120#64 + 40#64 = scrPtr + 160#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using hm)
  have h2 := region_collapse_arb (p := scrPtr + 80#64) (n := 40 + (scrCap - 160)) (m := m)
    (by omega)
    (by have heq : scrPtr + 80#64 + 40#64 = scrPtr + 120#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h1)
  have h3 := region_collapse_arb (p := scrPtr + 40#64)
    (n := 40 + (40 + (scrCap - 160))) (m := m) (by omega)
    (by have heq : scrPtr + 40#64 + 40#64 = scrPtr + 80#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h2)
  have h4 := region_collapse_arb (p := scrPtr)
    (n := 40 + (40 + (40 + (scrCap - 160)))) (m := m) (by omega) (by framecalc using h3)
  rw [show 40 + (40 + (40 + (40 + (scrCap - 160)))) = scrCap by omega] at h4
  exact acbCtxPtrs_restore_hdr (by framecalc using h4)

theorem acb_carve5_arb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 200 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ P) m := by
  have h0 : (region scrPtr 160 ⋆ (region (scrPtr + 160#64) 40 ⋆ P)) m := by
    rw [show (200 : Nat) = 160 + 40 by decide, region_split (by decide)] at hm
    framecalc using hm
  have h4 := acb_carve4_arb h0
  have h5 := sep_mono (P' := ArbSlot (scrPtr + 160#64)) (fun _ h => region40_to_arbSlot h)
    (by framecalc using h4 : (region (scrPtr + 160#64) 40 ⋆ _) m)
  framecalc using h5

theorem acb_restore5_arb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h200 : 200 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 200#64) (scrCap - 200) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  unfold AcbCtxPtrs at hm
  have h1 := region_collapse_arb (p := scrPtr + 160#64) (n := scrCap - 200) (m := m) (by omega)
    (by have heq : scrPtr + 160#64 + 40#64 = scrPtr + 200#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using hm)
  have h2 := region_collapse_arb (p := scrPtr + 120#64) (n := 40 + (scrCap - 200)) (m := m)
    (by omega)
    (by have heq : scrPtr + 120#64 + 40#64 = scrPtr + 160#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h1)
  have h3 := region_collapse_arb (p := scrPtr + 80#64)
    (n := 40 + (40 + (scrCap - 200))) (m := m) (by omega)
    (by have heq : scrPtr + 80#64 + 40#64 = scrPtr + 120#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h2)
  have h4 := region_collapse_arb (p := scrPtr + 40#64)
    (n := 40 + (40 + (40 + (scrCap - 200)))) (m := m) (by omega)
    (by have heq : scrPtr + 40#64 + 40#64 = scrPtr + 80#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h3)
  have h5 := region_collapse_arb (p := scrPtr)
    (n := 40 + (40 + (40 + (40 + (scrCap - 200))))) (m := m) (by omega) (by framecalc using h4)
  rw [show 40 + (40 + (40 + (40 + (40 + (scrCap - 200))))) = scrCap by omega] at h5
  exact acbCtxPtrs_restore_hdr (by framecalc using h5)

theorem acb_carve5_arb_mag {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 216 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆
      MagSlot (scrPtr + 200#64) ⋆ P) m := by
  have h0 : (region scrPtr 200 ⋆ (region (scrPtr + 200#64) 16 ⋆ P)) m := by
    rw [show (216 : Nat) = 200 + 16 by decide, region_split (by decide)] at hm
    framecalc using hm
  have h5 := acb_carve5_arb h0
  have h6 := sep_mono (P' := MagSlot (scrPtr + 200#64)) (fun _ h => region16_to_magSlot h)
    (by framecalc using h5 : (region (scrPtr + 200#64) 16 ⋆ _) m)
  framecalc using h6

theorem acb_restore5_arb_mag {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h216 : 216 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 216#64) (scrCap - 216) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆
      MagSlot (scrPtr + 200#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  unfold AcbCtxPtrs at hm
  have h0 := region_collapse_mag (p := scrPtr + 200#64) (n := scrCap - 216) (m := m) (by omega)
    (by have heq : scrPtr + 200#64 + 16#64 = scrPtr + 216#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using hm)
  rw [show 16 + (scrCap - 216) = scrCap - 200 by omega] at h0
  have h1 := region_collapse_arb (p := scrPtr + 160#64) (n := scrCap - 200) (m := m) (by omega)
    (by have heq : scrPtr + 160#64 + 40#64 = scrPtr + 200#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h0)
  have h2 := region_collapse_arb (p := scrPtr + 120#64) (n := 40 + (scrCap - 200)) (m := m)
    (by omega)
    (by have heq : scrPtr + 120#64 + 40#64 = scrPtr + 160#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h1)
  have h3 := region_collapse_arb (p := scrPtr + 80#64)
    (n := 40 + (40 + (scrCap - 200))) (m := m) (by omega)
    (by have heq : scrPtr + 80#64 + 40#64 = scrPtr + 120#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h2)
  have h4 := region_collapse_arb (p := scrPtr + 40#64)
    (n := 40 + (40 + (40 + (scrCap - 200)))) (m := m) (by omega)
    (by have heq : scrPtr + 40#64 + 40#64 = scrPtr + 80#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h3)
  have h5 := region_collapse_arb (p := scrPtr)
    (n := 40 + (40 + (40 + (40 + (scrCap - 200))))) (m := m) (by omega) (by framecalc using h4)
  rw [show 40 + (40 + (40 + (40 + (40 + (scrCap - 200))))) = scrCap by omega] at h5
  exact acbCtxPtrs_restore_hdr (by framecalc using h5)

theorem acb_carve6_arb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 240 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆
      ArbSlot (scrPtr + 200#64) ⋆ P) m := by
  have h0 : (region scrPtr 200 ⋆ (region (scrPtr + 200#64) 40 ⋆ P)) m := by
    rw [show (240 : Nat) = 200 + 40 by decide, region_split (by decide)] at hm
    framecalc using hm
  have h5 := acb_carve5_arb h0
  have h6 := sep_mono (P' := ArbSlot (scrPtr + 200#64)) (fun _ h => region40_to_arbSlot h)
    (by framecalc using h5 : (region (scrPtr + 200#64) 40 ⋆ _) m)
  framecalc using h6

theorem acb_restore6_arb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h240 : 240 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 240#64) (scrCap - 240) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆
      ArbSlot (scrPtr + 200#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  unfold AcbCtxPtrs at hm
  have h0 := region_collapse_arb (p := scrPtr + 200#64) (n := scrCap - 240) (m := m) (by omega)
    (by have heq : scrPtr + 200#64 + 40#64 = scrPtr + 240#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using hm)
  rw [show 40 + (scrCap - 240) = scrCap - 200 by omega] at h0
  have h1 := region_collapse_arb (p := scrPtr + 160#64) (n := scrCap - 200) (m := m) (by omega)
    (by have heq : scrPtr + 160#64 + 40#64 = scrPtr + 200#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h0)
  have h2 := region_collapse_arb (p := scrPtr + 120#64) (n := 40 + (scrCap - 200)) (m := m)
    (by omega)
    (by have heq : scrPtr + 120#64 + 40#64 = scrPtr + 160#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h1)
  have h3 := region_collapse_arb (p := scrPtr + 80#64)
    (n := 40 + (40 + (scrCap - 200))) (m := m) (by omega)
    (by have heq : scrPtr + 80#64 + 40#64 = scrPtr + 120#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h2)
  have h4 := region_collapse_arb (p := scrPtr + 40#64)
    (n := 40 + (40 + (40 + (scrCap - 200)))) (m := m) (by omega)
    (by have heq : scrPtr + 40#64 + 40#64 = scrPtr + 80#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h3)
  have h5 := region_collapse_arb (p := scrPtr)
    (n := 40 + (40 + (40 + (40 + (scrCap - 200))))) (m := m) (by omega) (by framecalc using h4)
  rw [show 40 + (40 + (40 + (40 + (40 + (scrCap - 200))))) = scrCap by omega] at h5
  exact acbCtxPtrs_restore_hdr (by framecalc using h5)

theorem acb_carve7_arb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 280 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆
      ArbSlot (scrPtr + 200#64) ⋆ ArbSlot (scrPtr + 240#64) ⋆ P) m := by
  have h0 : (region scrPtr 240 ⋆ (region (scrPtr + 240#64) 40 ⋆ P)) m := by
    rw [show (280 : Nat) = 240 + 40 by decide, region_split (by decide)] at hm
    framecalc using hm
  have h6 := acb_carve6_arb h0
  have h7 := sep_mono (P' := ArbSlot (scrPtr + 240#64)) (fun _ h => region40_to_arbSlot h)
    (by framecalc using h6 : (region (scrPtr + 240#64) 40 ⋆ _) m)
  framecalc using h7

theorem acb_restore7_arb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h280 : 280 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 280#64) (scrCap - 280) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆
      ArbSlot (scrPtr + 200#64) ⋆ ArbSlot (scrPtr + 240#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  unfold AcbCtxPtrs at hm
  have h0a := region_collapse_arb (p := scrPtr + 240#64) (n := scrCap - 280) (m := m) (by omega)
    (by have heq : scrPtr + 240#64 + 40#64 = scrPtr + 280#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using hm)
  rw [show 40 + (scrCap - 280) = scrCap - 240 by omega] at h0a
  have h0 := region_collapse_arb (p := scrPtr + 200#64) (n := scrCap - 240) (m := m) (by omega)
    (by have heq : scrPtr + 200#64 + 40#64 = scrPtr + 240#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h0a)
  rw [show 40 + (scrCap - 240) = scrCap - 200 by omega] at h0
  have h1 := region_collapse_arb (p := scrPtr + 160#64) (n := scrCap - 200) (m := m) (by omega)
    (by have heq : scrPtr + 160#64 + 40#64 = scrPtr + 200#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h0)
  have h2 := region_collapse_arb (p := scrPtr + 120#64) (n := 40 + (scrCap - 200)) (m := m)
    (by omega)
    (by have heq : scrPtr + 120#64 + 40#64 = scrPtr + 160#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h1)
  have h3 := region_collapse_arb (p := scrPtr + 80#64)
    (n := 40 + (40 + (scrCap - 200))) (m := m) (by omega)
    (by have heq : scrPtr + 80#64 + 40#64 = scrPtr + 120#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h2)
  have h4 := region_collapse_arb (p := scrPtr + 40#64)
    (n := 40 + (40 + (40 + (scrCap - 200)))) (m := m) (by omega)
    (by have heq : scrPtr + 40#64 + 40#64 = scrPtr + 80#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h3)
  have h5 := region_collapse_arb (p := scrPtr)
    (n := 40 + (40 + (40 + (40 + (scrCap - 200))))) (m := m) (by omega) (by framecalc using h4)
  rw [show 40 + (40 + (40 + (40 + (40 + (scrCap - 200))))) = scrCap by omega] at h5
  exact acbCtxPtrs_restore_hdr (by framecalc using h5)

theorem acb_carve2_acb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 160 ⋆ P) m) :
    (AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ P) m := by
  have h1 := region_carve_acb (p := scrPtr) (n := 80) (by decide) hm
  have h2 := sep_mono (P' := AcbSlot (scrPtr + 80#64)) (fun _ h => region80_to_acbSlot h)
    (by framecalc using h1 : (region (scrPtr + 80#64) 80 ⋆ _) m)
  framecalc using h2

theorem acb_restore2_acb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h160 : 160 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 160#64) (scrCap - 160) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  unfold AcbCtxPtrs at hm
  have h1 := region_collapse_acb (p := scrPtr + 80#64) (n := scrCap - 160) (m := m) (by omega)
    (by have heq : scrPtr + 80#64 + 80#64 = scrPtr + 160#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using hm)
  have h2 := region_collapse_acb (p := scrPtr) (n := 80 + (scrCap - 160)) (m := m) (by omega)
    (by framecalc using h1)
  rw [show 80 + (80 + (scrCap - 160)) = scrCap by omega] at h2
  exact acbCtxPtrs_restore_hdr (by framecalc using h2)

theorem acb_carve5_acb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 400 ⋆ P) m) :
    (AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ P) m := by
  have h0 : (region scrPtr 160 ⋆ (region (scrPtr + 160#64) 240 ⋆ P)) m := by
    rw [show (400 : Nat) = 160 + 240 by decide, region_split (by decide)] at hm
    framecalc using hm
  have h2 := acb_carve2_acb h0
  have h3 := region_carve_acb (p := scrPtr + 160#64) (n := 160) (by decide)
    (by framecalc using h2 : (region (scrPtr + 160#64) 240 ⋆ _) m)
  have h4 := acb_carve2_acb (scrPtr := scrPtr + 240#64)
    (by rw [BitVec.add_assoc] at h3; framecalc using h3 : (region (scrPtr + 240#64) 160 ⋆ _) m)
  rw [BitVec.add_assoc] at h4
  framecalc using h4

theorem acb_restore5_acb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h400 : 400 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  unfold AcbCtxPtrs at hm
  have h1 := region_collapse_acb (p := scrPtr + 320#64) (n := scrCap - 400) (m := m) (by omega)
    (by have heq : scrPtr + 320#64 + 80#64 = scrPtr + 400#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using hm)
  have h2 := region_collapse_acb (p := scrPtr + 240#64) (n := 80 + (scrCap - 400)) (m := m)
    (by omega)
    (by have heq : scrPtr + 240#64 + 80#64 = scrPtr + 320#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h1)
  have h3 := region_collapse_acb (p := scrPtr + 160#64)
    (n := 80 + (80 + (scrCap - 400))) (m := m) (by omega)
    (by have heq : scrPtr + 160#64 + 80#64 = scrPtr + 240#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h2)
  rw [show 80 + (80 + (80 + (scrCap - 400))) = scrCap - 160 by omega] at h3
  have h4 := region_collapse_acb (p := scrPtr + 80#64) (n := scrCap - 160) (m := m) (by omega)
    (by have heq : scrPtr + 80#64 + 80#64 = scrPtr + 160#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h3)
  have h5 := region_collapse_acb (p := scrPtr) (n := 80 + (scrCap - 160)) (m := m) (by omega)
    (by framecalc using h4)
  rw [show 80 + (80 + (scrCap - 160)) = scrCap by omega] at h5
  exact acbCtxPtrs_restore_hdr (by framecalc using h5)

theorem acb_carve6_acb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 480 ⋆ P) m) :
    (AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
      AcbSlot (scrPtr + 400#64) ⋆ P) m := by
  have h0 : (region scrPtr 400 ⋆ (region (scrPtr + 400#64) 80 ⋆ P)) m := by
    rw [show (480 : Nat) = 400 + 80 by decide, region_split (by decide)] at hm
    framecalc using hm
  have h5 := acb_carve5_acb h0
  have h6 := sep_mono (P' := AcbSlot (scrPtr + 400#64)) (fun _ h => region80_to_acbSlot h)
    (by framecalc using h5 : (region (scrPtr + 400#64) 80 ⋆ _) m)
  framecalc using h6

theorem acb_restore6_acb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h480 : 480 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 480#64) (scrCap - 480) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
      AcbSlot (scrPtr + 400#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  unfold AcbCtxPtrs at hm
  have h0 := region_collapse_acb (p := scrPtr + 400#64) (n := scrCap - 480) (m := m) (by omega)
    (by have heq : scrPtr + 400#64 + 80#64 = scrPtr + 480#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using hm)
  rw [show 80 + (scrCap - 480) = scrCap - 400 by omega] at h0
  have h1 := region_collapse_acb (p := scrPtr + 320#64) (n := scrCap - 400) (m := m) (by omega)
    (by have heq : scrPtr + 320#64 + 80#64 = scrPtr + 400#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h0)
  have h2 := region_collapse_acb (p := scrPtr + 240#64) (n := 80 + (scrCap - 400)) (m := m)
    (by omega)
    (by have heq : scrPtr + 240#64 + 80#64 = scrPtr + 320#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h1)
  have h3 := region_collapse_acb (p := scrPtr + 160#64)
    (n := 80 + (80 + (scrCap - 400))) (m := m) (by omega)
    (by have heq : scrPtr + 160#64 + 80#64 = scrPtr + 240#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h2)
  rw [show 80 + (80 + (80 + (scrCap - 400))) = scrCap - 160 by omega] at h3
  have h4 := region_collapse_acb (p := scrPtr + 80#64) (n := scrCap - 160) (m := m) (by omega)
    (by have heq : scrPtr + 80#64 + 80#64 = scrPtr + 160#64 := by rw [BitVec.add_assoc]; rfl
        rw [heq]; framecalc using h3)
  have h5 := region_collapse_acb (p := scrPtr) (n := 80 + (scrCap - 160)) (m := m) (by omega)
    (by framecalc using h4)
  rw [show 80 + (80 + (scrCap - 160)) = scrCap by omega] at h5
  exact acbCtxPtrs_restore_hdr (by framecalc using h5)

theorem bv64_toNat_add_le {prec : BitVec 64} {k B : Nat}
    (hp : prec.toNat + k ≤ B) (hB : B < 2 ^ 64) :
    (prec + BitVec.ofNat 64 k).toNat ≤ B := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 2. Unary & Binary Aliasing-Mode Predicates & Call Combinators -/

/-- Aliasing mode tag for unary `acb` operations (`disj` vs `in-place`). -/
inductive AcbUnMode where
  | disj
  | inplace

/-- Aliasing mode tag for binary `acb` operations (all 5 pointer configurations). -/
inductive AcbBinMode where
  | disj
  | inplaceL
  | inplaceR
  | eqArgs
  | sq

@[expose] def AcbUnMode.wf (mode : AcbUnMode) (r z : BitVec 64) : Prop :=
  match mode with
  | .disj => True
  | .inplace => r = z

@[expose] def AcbUnRest (mode : AcbUnMode) (st : PoolState) (z : BitVec 64) (vz : AcbVal) :
    Mem 64 → Prop :=
  match mode with
  | .disj => AcbAt st z vz
  | .inplace => emp

@[expose] def AcbUnPre (mode : AcbUnMode) (st : PoolState) (r z : BitVec 64) (vz : AcbVal) :
    Mem 64 → Prop :=
  match mode with
  | .disj => AcbSlot r ⋆ AcbAt st z vz
  | .inplace => AcbAt st r vz

@[expose] def AcbUnPost (mode : AcbUnMode) (st : PoolState) (r z : BitVec 64) (vz vr : AcbVal) :
    Mem 64 → Prop :=
  AcbAt st r vr ⋆ AcbUnRest mode st z vz

@[expose] def AcbUnFail (mode : AcbUnMode) (st : PoolState) (r z : BitVec 64) (vz : AcbVal) :
    Mem 64 → Prop :=
  AcbSlot r ⋆ AcbUnRest mode st z vz

theorem acbUnPre_mono {mode : AcbUnMode} {s1 s2 : PoolState} {r z : BitVec 64} {vz : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : s1.Extends s2)
    (hm : (AcbUnPre mode s1 r z vz ⋆ R) m) : (AcbUnPre mode s2 r z vz ⋆ R) m := by
  cases mode with
  | disj =>
    dsimp only [AcbUnPre] at hm ⊢
    have h1 := sep_mono (P' := AcbAt s2 z vz) (fun _ h => AcbAt.mono hExt h)
      (by framecalc using hm : (AcbAt s1 z vz ⋆ _) m)
    framecalc using h1
  | inplace =>
    dsimp only [AcbUnPre] at hm ⊢
    exact sep_mono (fun _ h => AcbAt.mono hExt h) hm

theorem acbUnRest_mono {mode : AcbUnMode} {s1 s2 : PoolState} {z : BitVec 64} {vz : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : s1.Extends s2)
    (hm : (AcbUnRest mode s1 z vz ⋆ R) m) : (AcbUnRest mode s2 z vz ⋆ R) m := by
  cases mode with
  | disj => dsimp only [AcbUnRest] at hm ⊢; exact sep_mono (fun _ h => AcbAt.mono hExt h) hm
  | inplace => exact hm

theorem acbUnPre_to_fail {mode : AcbUnMode} {st : PoolState} {r z : BitVec 64} {vz : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbUnPre mode st r z vz ⋆ R) m) :
    (AcbUnFail mode st r z vz ⋆ R) m := by
  cases mode with
  | disj => dsimp only [AcbUnPre, AcbUnFail, AcbUnRest] at hm ⊢; framecalc using hm
  | inplace =>
    dsimp only [AcbUnPre, AcbUnFail, AcbUnRest] at hm ⊢
    have h1 := acbAt_to_slot_sep hm
    framecalc using h1

theorem acbUnPre_has_z {mode : AcbUnMode} {st : PoolState} {r z : BitVec 64} {vz : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hwfM : mode.wf r z)
    (hm : (AcbUnPre mode st r z vz ⋆ R) m) :
    ∃ Rest : Mem 64 → Prop,
      (AcbAt st z vz ⋆ Rest ⋆ R) m ∧
      ∀ {st' : PoolState} {F : Mem 64 → Prop} {m' : Mem 64},
        (AcbAt st' z vz ⋆ Rest ⋆ F) m' → (AcbUnPre mode st' r z vz ⋆ F) m' := by
  cases mode with
  | disj =>
    dsimp only [AcbUnPre] at hm ⊢
    exact ⟨AcbSlot r, by framecalc using hm, fun h => by framecalc using h⟩
  | inplace =>
    cases hwfM; dsimp only [AcbUnPre] at hm ⊢
    exact ⟨emp, by framecalc using hm, fun h => by framecalc using h⟩

@[expose] def AcbBinMode.wf (mode : AcbBinMode) (r x y : BitVec 64) (vx vy : AcbVal) : Prop :=
  match mode with
  | .disj => True
  | .inplaceL => r = x
  | .inplaceR => r = y
  | .eqArgs => x = y ∧ vx = vy
  | .sq => r = x ∧ r = y ∧ vx = vy

@[expose] def AcbBinRest (mode : AcbBinMode) (st : PoolState) (x y : BitVec 64) (vx vy : AcbVal) :
    Mem 64 → Prop :=
  match mode with
  | .disj => AcbAt st x vx ⋆ AcbAt st y vy
  | .inplaceL => AcbAt st y vy
  | .inplaceR => AcbAt st x vx
  | .eqArgs => AcbAt st x vx
  | .sq => emp

@[expose] def AcbBinPre (mode : AcbBinMode) (st : PoolState) (r x y : BitVec 64) (vx vy : AcbVal) :
    Mem 64 → Prop :=
  match mode with
  | .disj => AcbSlot r ⋆ AcbAt st x vx ⋆ AcbAt st y vy
  | .inplaceL => AcbAt st r vx ⋆ AcbAt st y vy
  | .inplaceR => AcbAt st x vx ⋆ AcbAt st r vy
  | .eqArgs => AcbSlot r ⋆ AcbAt st x vx
  | .sq => AcbAt st r vx

@[expose] def AcbBinPost (mode : AcbBinMode) (st : PoolState) (r x y : BitVec 64)
    (vx vy vr : AcbVal) : Mem 64 → Prop :=
  AcbAt st r vr ⋆ AcbBinRest mode st x y vx vy

@[expose] def AcbBinFail (mode : AcbBinMode) (st : PoolState) (r x y : BitVec 64)
    (vx vy : AcbVal) : Mem 64 → Prop :=
  AcbSlot r ⋆ AcbBinRest mode st x y vx vy

@[expose] def ArbBinPre (mode : AcbBinMode) (st : PoolState) (r x y : BitVec 64)
    (vx vy : ArbVal) : Mem 64 → Prop :=
  match mode with
  | .disj => ArbSlot r ⋆ ArbAt st x vx ⋆ ArbAt st y vy
  | .inplaceL => ArbAt st r vx ⋆ ArbAt st y vy
  | .inplaceR => ArbAt st x vx ⋆ ArbAt st r vy
  | .eqArgs => ArbSlot r ⋆ ArbAt st x vx
  | .sq => ArbAt st r vx

@[expose] def ArbBinPost (mode : AcbBinMode) (st : PoolState) (r x y : BitVec 64)
    (vx vy vr : ArbVal) : Mem 64 → Prop :=
  match mode with
  | .disj => ArbAt st r vr ⋆ ArbAt st x vx ⋆ ArbAt st y vy
  | .inplaceL => ArbAt st r vr ⋆ ArbAt st y vy
  | .inplaceR => ArbAt st x vx ⋆ ArbAt st r vr
  | .eqArgs => ArbAt st r vr ⋆ ArbAt st x vx
  | .sq => ArbAt st r vr

@[expose] def ArbBinFail (mode : AcbBinMode) (st : PoolState) (r x y : BitVec 64)
    (vx vy : ArbVal) : Mem 64 → Prop :=
  match mode with
  | .disj => ArbSlot r ⋆ ArbAt st x vx ⋆ ArbAt st y vy
  | .inplaceL => ArbSlot r ⋆ ArbAt st y vy
  | .inplaceR => ArbAt st x vx ⋆ ArbSlot r
  | .eqArgs => ArbSlot r ⋆ ArbAt st x vx
  | .sq => ArbSlot r

theorem acbBinPre_mono {mode : AcbBinMode} {s1 s2 : PoolState} {r x y : BitVec 64}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} (hExt : s1.Extends s2)
    (hm : (AcbBinPre mode s1 r x y vx vy ⋆ R) m) :
    (AcbBinPre mode s2 r x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [AcbBinPre] at hm ⊢
  · have h1 := sep_mono (P' := AcbAt s2 x vx) (fun _ h => AcbAt.mono hExt h)
      (by framecalc using hm : (AcbAt s1 x vx ⋆ _) m)
    have h2 := sep_mono (P' := AcbAt s2 y vy) (fun _ h => AcbAt.mono hExt h)
      (by framecalc using h1 : (AcbAt s1 y vy ⋆ _) m)
    framecalc using h2
  · have h1 := sep_mono (P' := AcbAt s2 r vx) (fun _ h => AcbAt.mono hExt h)
      (by framecalc using hm : (AcbAt s1 r vx ⋆ _) m)
    have h2 := sep_mono (P' := AcbAt s2 y vy) (fun _ h => AcbAt.mono hExt h)
      (by framecalc using h1 : (AcbAt s1 y vy ⋆ _) m)
    framecalc using h2
  · have h1 := sep_mono (P' := AcbAt s2 x vx) (fun _ h => AcbAt.mono hExt h)
      (by framecalc using hm : (AcbAt s1 x vx ⋆ _) m)
    have h2 := sep_mono (P' := AcbAt s2 r vy) (fun _ h => AcbAt.mono hExt h)
      (by framecalc using h1 : (AcbAt s1 r vy ⋆ _) m)
    framecalc using h2
  · have h1 := sep_mono (P' := AcbAt s2 x vx) (fun _ h => AcbAt.mono hExt h)
      (by framecalc using hm : (AcbAt s1 x vx ⋆ _) m)
    framecalc using h1
  · exact sep_mono (fun _ h => AcbAt.mono hExt h) hm

theorem acbBinRest_mono {mode : AcbBinMode} {s1 s2 : PoolState} {x y : BitVec 64}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} (hExt : s1.Extends s2)
    (hm : (AcbBinRest mode s1 x y vx vy ⋆ R) m) :
    (AcbBinRest mode s2 x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [AcbBinRest] at hm ⊢
  · have h1 := sep_mono (P' := AcbAt s2 x vx) (fun _ h => AcbAt.mono hExt h)
      (by framecalc using hm : (AcbAt s1 x vx ⋆ _) m)
    have h2 := sep_mono (P' := AcbAt s2 y vy) (fun _ h => AcbAt.mono hExt h)
      (by framecalc using h1 : (AcbAt s1 y vy ⋆ _) m)
    framecalc using h2
  · exact sep_mono (fun _ h => AcbAt.mono hExt h) hm
  · exact sep_mono (fun _ h => AcbAt.mono hExt h) hm
  · exact sep_mono (fun _ h => AcbAt.mono hExt h) hm
  · exact hm

theorem acbBinPre_to_fail {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbBinPre mode st r x y vx vy ⋆ R) m) :
    (AcbBinFail mode st r x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [AcbBinPre, AcbBinFail, AcbBinRest] at hm ⊢
  · framecalc using hm
  · have h1 := acbAt_to_slot_sep (by framecalc using hm : (AcbAt st r vx ⋆ _) m)
    framecalc using h1
  · have h1 := acbAt_to_slot_sep (by framecalc using hm : (AcbAt st r vy ⋆ _) m)
    framecalc using h1
  · framecalc using hm
  · have h1 := acbAt_to_slot_sep hm
    framecalc using h1

theorem acbBinPre_extract_x {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} (hwfM : mode.wf r x y vx vy)
    (hm : (AcbBinPre mode st r x y vx vy ⋆ R) m) :
    ∃ Rest : PoolState → Mem 64 → Prop,
      (AcbAt st x vx ⋆ Rest st ⋆ R) m ∧
      (∀ {s1 s2 : PoolState} {F : Mem 64 → Prop} {m1 : Mem 64}, s1.Extends s2 →
        (Rest s1 ⋆ F) m1 → (Rest s2 ⋆ F) m1) ∧
      (∀ {st' : PoolState} {F : Mem 64 → Prop} {m' : Mem 64},
        (AcbAt st' x vx ⋆ Rest st' ⋆ F) m' → (AcbBinPre mode st' r x y vx vy ⋆ F) m') := by
  cases mode with
  | disj =>
    refine ⟨fun s => AcbSlot r ⋆ AcbAt s y vy,
      by dsimp only [AcbBinPre] at hm ⊢; framecalc using hm,
      fun {s1 s2 F m1} hExt h => ?_,
      fun h => by dsimp only [AcbBinPre] at h ⊢; framecalc using h⟩
    dsimp only at h ⊢
    have h1 := sep_mono (P' := AcbAt s2 y vy) (fun _ hx => AcbAt.mono hExt hx)
      (by framecalc using h : (AcbAt s1 y vy ⋆ _) m1)
    framecalc using h1
  | inplaceL =>
    cases hwfM
    refine ⟨fun s => AcbAt s y vy,
      by dsimp only [AcbBinPre] at hm ⊢; framecalc using hm,
      fun hExt h => sep_mono (fun _ hx => AcbAt.mono hExt hx) h,
      fun h => by dsimp only [AcbBinPre] at h ⊢; framecalc using h⟩
  | inplaceR =>
    cases hwfM
    refine ⟨fun s => AcbAt s r vy,
      by dsimp only [AcbBinPre] at hm ⊢; framecalc using hm,
      fun hExt h => sep_mono (fun _ hx => AcbAt.mono hExt hx) h,
      fun h => by dsimp only [AcbBinPre] at h ⊢; framecalc using h⟩
  | eqArgs =>
    refine ⟨fun _ => AcbSlot r,
      by dsimp only [AcbBinPre] at hm ⊢; framecalc using hm,
      fun _ h => h, fun h => by dsimp only [AcbBinPre] at h ⊢; framecalc using h⟩
  | sq =>
    obtain ⟨rfl, _, _⟩ := hwfM
    refine ⟨fun _ => emp,
      by dsimp only [AcbBinPre] at hm ⊢; framecalc using hm,
      fun _ h => h, fun h => by dsimp only [AcbBinPre] at h ⊢; framecalc using h⟩

theorem acbBinPre_extract_y {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} (hwfM : mode.wf r x y vx vy)
    (hm : (AcbBinPre mode st r x y vx vy ⋆ R) m) :
    ∃ Rest : PoolState → Mem 64 → Prop,
      (AcbAt st y vy ⋆ Rest st ⋆ R) m ∧
      (∀ {s1 s2 : PoolState} {F : Mem 64 → Prop} {m1 : Mem 64}, s1.Extends s2 →
        (Rest s1 ⋆ F) m1 → (Rest s2 ⋆ F) m1) ∧
      (∀ {st' : PoolState} {F : Mem 64 → Prop} {m' : Mem 64},
        (AcbAt st' y vy ⋆ Rest st' ⋆ F) m' → (AcbBinPre mode st' r x y vx vy ⋆ F) m') := by
  cases mode with
  | disj =>
    refine ⟨fun s => AcbSlot r ⋆ AcbAt s x vx,
      by dsimp only [AcbBinPre] at hm ⊢; framecalc using hm,
      fun {s1 s2 F m1} hExt h => ?_,
      fun h => by dsimp only [AcbBinPre] at h ⊢; framecalc using h⟩
    dsimp only at h ⊢
    have h1 := sep_mono (P' := AcbAt s2 x vx) (fun _ hx => AcbAt.mono hExt hx)
      (by framecalc using h : (AcbAt s1 x vx ⋆ _) m1)
    framecalc using h1
  | inplaceL =>
    cases hwfM
    refine ⟨fun s => AcbAt s r vx,
      by dsimp only [AcbBinPre] at hm ⊢; framecalc using hm,
      fun hExt h => sep_mono (fun _ hx => AcbAt.mono hExt hx) h,
      fun h => by dsimp only [AcbBinPre] at h ⊢; framecalc using h⟩
  | inplaceR =>
    cases hwfM
    refine ⟨fun s => AcbAt s x vx,
      by dsimp only [AcbBinPre] at hm ⊢; framecalc using hm,
      fun hExt h => sep_mono (fun _ hx => AcbAt.mono hExt hx) h,
      fun h => by dsimp only [AcbBinPre] at h ⊢; framecalc using h⟩
  | eqArgs =>
    obtain ⟨rfl, rfl⟩ := hwfM
    refine ⟨fun _ => AcbSlot r,
      by dsimp only [AcbBinPre] at hm ⊢; framecalc using hm,
      fun _ h => h, fun h => by dsimp only [AcbBinPre] at h ⊢; framecalc using h⟩
  | sq =>
    obtain ⟨rfl, rfl, rfl⟩ := hwfM
    refine ⟨fun _ => emp,
      by dsimp only [AcbBinPre] at hm ⊢; framecalc using hm,
      fun _ h => h, fun h => by dsimp only [AcbBinPre] at h ⊢; framecalc using h⟩

theorem acbBinPre_unpack_arb {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbBinPre mode st r x y vx vy ⋆ R) m) :
    (ArbBinPre mode st r x y vx.1 vy.1 ⋆
      ArbBinPre mode st (r + 40#64) (x + 40#64) (y + 40#64) vx.2 vy.2 ⋆ R) m := by
  cases mode <;> dsimp only [AcbBinPre, ArbBinPre] at hm ⊢
  · have h1 := acbSlot_unpack (by framecalc using hm : (AcbSlot r ⋆ _) m)
    have h2 := acbAt_unpack (by framecalc using h1 : (AcbAt st x vx ⋆ _) m)
    have h3 := acbAt_unpack (by framecalc using h2 : (AcbAt st y vy ⋆ _) m)
    framecalc using h3
  · have h1 := acbAt_unpack (by framecalc using hm : (AcbAt st r vx ⋆ _) m)
    have h2 := acbAt_unpack (by framecalc using h1 : (AcbAt st y vy ⋆ _) m)
    framecalc using h2
  · have h1 := acbAt_unpack (by framecalc using hm : (AcbAt st x vx ⋆ _) m)
    have h2 := acbAt_unpack (by framecalc using h1 : (AcbAt st r vy ⋆ _) m)
    framecalc using h2
  · have h1 := acbSlot_unpack (by framecalc using hm : (AcbSlot r ⋆ _) m)
    have h2 := acbAt_unpack (by framecalc using h1 : (AcbAt st x vx ⋆ _) m)
    framecalc using h2
  · have h1 := acbAt_unpack hm; framecalc using h1

theorem acbBinPost_pack_arb {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : AcbVal} {vr1 vr2 : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbBinPost mode st r x y vx.1 vy.1 vr1 ⋆
      ArbBinPost mode st (r + 40#64) (x + 40#64) (y + 40#64) vx.2 vy.2 vr2 ⋆ R) m) :
    (AcbBinPost mode st r x y vx vy (vr1, vr2) ⋆ R) m := by
  cases mode <;> dsimp only [AcbBinPost, AcbBinRest, ArbBinPost] at hm ⊢
  · have h1 := acbAt_pack (by framecalc using hm : (ArbAt st r vr1 ⋆ ArbAt st (r + 40#64) vr2 ⋆
      _) m)
    have h2 := acbAt_pack (by framecalc using h1 : (ArbAt st x vx.1 ⋆ ArbAt st (x + 40#64) vx.2 ⋆
      _) m)
    have h3 := acbAt_pack (by framecalc using h2 : (ArbAt st y vy.1 ⋆ ArbAt st (y + 40#64) vy.2 ⋆
      _) m)
    framecalc using h3
  · have h1 := acbAt_pack (by framecalc using hm : (ArbAt st r vr1 ⋆ ArbAt st (r + 40#64) vr2 ⋆
      _) m)
    have h2 := acbAt_pack (by framecalc using h1 : (ArbAt st y vy.1 ⋆ ArbAt st (y + 40#64) vy.2 ⋆
      _) m)
    framecalc using h2
  · have h1 := acbAt_pack (by framecalc using hm : (ArbAt st r vr1 ⋆ ArbAt st (r + 40#64) vr2 ⋆
      _) m)
    have h2 := acbAt_pack (by framecalc using h1 : (ArbAt st x vx.1 ⋆ ArbAt st (x + 40#64) vx.2 ⋆
      _) m)
    framecalc using h2
  · have h1 := acbAt_pack (by framecalc using hm : (ArbAt st r vr1 ⋆ ArbAt st (r + 40#64) vr2 ⋆
      _) m)
    have h2 := acbAt_pack (by framecalc using h1 : (ArbAt st x vx.1 ⋆ ArbAt st (x + 40#64) vx.2 ⋆
      _) m)
    framecalc using h2
  · have h1 := acbAt_pack (by framecalc using hm : (ArbAt st r vr1 ⋆ ArbAt st (r + 40#64) vr2 ⋆
      _) m)
    framecalc using h1

theorem acbBinFail_pack_arb {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbBinFail mode st r x y vx.1 vy.1 ⋆
      ArbBinFail mode st (r + 40#64) (x + 40#64) (y + 40#64) vx.2 vy.2 ⋆ R) m) :
    (AcbBinFail mode st r x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [AcbBinFail, AcbBinRest, ArbBinFail] at hm ⊢
  · have h1 := acbSlot_pack (by framecalc using hm : (ArbSlot r ⋆ ArbSlot (r + 40#64) ⋆ _) m)
    have h2 := acbAt_pack (by framecalc using h1 : (ArbAt st x vx.1 ⋆ ArbAt st (x + 40#64) vx.2 ⋆
      _) m)
    have h3 := acbAt_pack (by framecalc using h2 : (ArbAt st y vy.1 ⋆ ArbAt st (y + 40#64) vy.2 ⋆
      _) m)
    framecalc using h3
  · have h1 := acbSlot_pack (by framecalc using hm : (ArbSlot r ⋆ ArbSlot (r + 40#64) ⋆ _) m)
    have h2 := acbAt_pack (by framecalc using h1 : (ArbAt st y vy.1 ⋆ ArbAt st (y + 40#64) vy.2 ⋆
      _) m)
    framecalc using h2
  · have h1 := acbSlot_pack (by framecalc using hm : (ArbSlot r ⋆ ArbSlot (r + 40#64) ⋆ _) m)
    have h2 := acbAt_pack (by framecalc using h1 : (ArbAt st x vx.1 ⋆ ArbAt st (x + 40#64) vx.2 ⋆
      _) m)
    framecalc using h2
  · have h1 := acbSlot_pack (by framecalc using hm : (ArbSlot r ⋆ ArbSlot (r + 40#64) ⋆ _) m)
    have h2 := acbAt_pack (by framecalc using h1 : (ArbAt st x vx.1 ⋆ ArbAt st (x + 40#64) vx.2 ⋆
      _) m)
    framecalc using h2
  · have h1 := acbSlot_pack (by framecalc using hm : (ArbSlot r ⋆ ArbSlot (r + 40#64) ⋆ _) m)
    framecalc using h1

theorem arbBinPre_mono {mode : AcbBinMode} {s1 s2 : PoolState} {r x y : BitVec 64}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64} (hExt : s1.Extends s2)
    (hm : (ArbBinPre mode s1 r x y vx vy ⋆ R) m) : (ArbBinPre mode s2 r x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [ArbBinPre] at hm ⊢
  · have h1 := sep_mono (P' := ArbAt s2 x vx) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hm : (ArbAt s1 x vx ⋆ _) m)
    have h2 := sep_mono (P' := ArbAt s2 y vy) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using h1 : (ArbAt s1 y vy ⋆ _) m)
    framecalc using h2
  · have h1 := sep_mono (P' := ArbAt s2 r vx) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hm : (ArbAt s1 r vx ⋆ _) m)
    have h2 := sep_mono (P' := ArbAt s2 y vy) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using h1 : (ArbAt s1 y vy ⋆ _) m)
    framecalc using h2
  · have h1 := sep_mono (P' := ArbAt s2 x vx) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hm : (ArbAt s1 x vx ⋆ _) m)
    have h2 := sep_mono (P' := ArbAt s2 r vy) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using h1 : (ArbAt s1 r vy ⋆ _) m)
    framecalc using h2
  · have h1 := sep_mono (P' := ArbAt s2 x vx) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hm : (ArbAt s1 x vx ⋆ _) m)
    framecalc using h1
  · exact sep_mono (fun _ h => ArbAt.mono hExt h) hm

theorem arbBinPost_mono {mode : AcbBinMode} {s1 s2 : PoolState} {r x y : BitVec 64}
    {vx vy vr : ArbVal} {R : Mem 64 → Prop} {m : Mem 64} (hExt : s1.Extends s2)
    (hm : (ArbBinPost mode s1 r x y vx vy vr ⋆ R) m) :
    (ArbBinPost mode s2 r x y vx vy vr ⋆ R) m := by
  cases mode <;> dsimp only [ArbBinPost] at hm ⊢
  · have h1 := sep_mono (P' := ArbAt s2 r vr) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hm : (ArbAt s1 r vr ⋆ _) m)
    have h2 := sep_mono (P' := ArbAt s2 x vx) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using h1 : (ArbAt s1 x vx ⋆ _) m)
    have h3 := sep_mono (P' := ArbAt s2 y vy) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using h2 : (ArbAt s1 y vy ⋆ _) m)
    framecalc using h3
  · have h1 := sep_mono (P' := ArbAt s2 r vr) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hm : (ArbAt s1 r vr ⋆ _) m)
    have h2 := sep_mono (P' := ArbAt s2 y vy) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using h1 : (ArbAt s1 y vy ⋆ _) m)
    framecalc using h2
  · have h1 := sep_mono (P' := ArbAt s2 x vx) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hm : (ArbAt s1 x vx ⋆ _) m)
    have h2 := sep_mono (P' := ArbAt s2 r vr) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using h1 : (ArbAt s1 r vr ⋆ _) m)
    framecalc using h2
  · have h1 := sep_mono (P' := ArbAt s2 r vr) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hm : (ArbAt s1 r vr ⋆ _) m)
    have h2 := sep_mono (P' := ArbAt s2 x vx) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using h1 : (ArbAt s1 x vx ⋆ _) m)
    framecalc using h2
  · exact sep_mono (fun _ h => ArbAt.mono hExt h) hm

theorem arbBinPre_to_fail {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbBinPre mode st r x y vx vy ⋆ R) m) : (ArbBinFail mode st r x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [ArbBinPre, ArbBinFail] at hm ⊢
  · exact hm
  · have h1 := arbAt_to_slot_sep (by framecalc using hm : (ArbAt st r vx ⋆ _) m); framecalc using h1
  · have h1 := arbAt_to_slot_sep (by framecalc using hm : (ArbAt st r vy ⋆ _) m); framecalc using h1
  · exact hm
  · exact arbAt_to_slot_sep hm

theorem arbBinPost_to_fail {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy vr : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbBinPost mode st r x y vx vy vr ⋆ R) m) :
    (ArbBinFail mode st r x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [ArbBinPost, ArbBinFail] at hm ⊢
  · have h1 := arbAt_to_slot_sep (by framecalc using hm : (ArbAt st r vr ⋆ _) m); framecalc using h1
  · have h1 := arbAt_to_slot_sep (by framecalc using hm : (ArbAt st r vr ⋆ _) m); framecalc using h1
  · have h1 := arbAt_to_slot_sep (by framecalc using hm : (ArbAt st r vr ⋆ _) m); framecalc using h1
  · have h1 := arbAt_to_slot_sep (by framecalc using hm : (ArbAt st r vr ⋆ _) m); framecalc using h1
  · exact arbAt_to_slot_sep hm

theorem wp_call_arbBin_mode {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {opName : Sym} {P : CReal → CReal → Prop} {f : CReal → CReal → CReal}
    {mode : AcbBinMode} {ctx pool scr r x y prec : BitVec 64} {cap : Nat} {st : PoolState}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hOp : Γ.Has opName (AcbArbDeps.arbBinaryFullSpec P f))
    (hwf : st.Wf) (hcap : cap < 2 ^ 58) (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hwfM : match mode with
            | .disj => True | .inplaceL => r = x | .inplaceR => r = y
            | .eqArgs => x = y ∧ vx = vy | .sq => r = x ∧ r = y ∧ vx = vy)
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ ArbBinPre mode st r x y vx vy ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ (rc : BitVec 64) (st1 : PoolState) (vr : ArbVal) (m1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st1.Wf → st.Extends st1 →
      (rc = 1#64 → (∀ a b : CReal, vx.contains a → vy.contains b → P a b → vr.contains (f a b)) →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbBinPost mode st1 r x y vx vy vr ⋆ R) m1 →
          wp Γ Q X (k (1#64, ())) m1) ∧
      (rc = 0#64 → (AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbBinFail mode st1 r x y vx vy ⋆ R) m1 →
          wp Γ Q X (k (0#64, ())) m1)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) opName
      (Arg.var ctx, Arg.var r, Arg.var x, Arg.var y, Arg.var prec, ()) k) m := by
  cases mode with
  | disj =>
    refine wp_call_spec (hOp.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
    exact ⟨pool, scr, cap, st, vx, vy, R, hwf, hcap, hpos, hfit,
      by dsimp only [ArbBinPre] at hm; framecalc using hm, fun rc st1 vr m1 hrc hwf1 hExt1 =>
      ⟨fun h1 hvr hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).1 h1 hvr
        (by dsimp only [ArbBinPost]; framecalc using hm1),
       fun h0 hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [ArbBinFail]; framecalc using hm1)⟩⟩
  | inplaceL =>
    refine wp_call_spec ((hOp.of_le Spec.le_or_right).of_le Spec.le_or_left) ?_
    dsimp only [vals, Arg.val]
    exact ⟨pool, scr, cap, st, vx, vy, R, hwfM, hwf, hcap, hpos, hfit,
      by dsimp only [ArbBinPre] at hm; framecalc using hm, fun rc st1 vr m1 hrc hwf1 hExt1 =>
      ⟨fun h1 hvr hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).1 h1 hvr
        (by dsimp only [ArbBinPost]; framecalc using hm1),
       fun h0 hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [ArbBinFail]; framecalc using hm1)⟩⟩
  | inplaceR =>
    refine wp_call_spec
      (((hOp.of_le Spec.le_or_right).of_le Spec.le_or_right).of_le Spec.le_or_left) ?_
    dsimp only [vals, Arg.val]
    exact ⟨pool, scr, cap, st, vx, vy, R, hwfM, hwf, hcap, hpos, hfit,
      by dsimp only [ArbBinPre] at hm; framecalc using hm, fun rc st1 vr m1 hrc hwf1 hExt1 =>
      ⟨fun h1 hvr hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).1 h1 hvr
        (by dsimp only [ArbBinPost]; framecalc using hm1),
       fun h0 hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [ArbBinFail]; framecalc using hm1)⟩⟩
  | eqArgs =>
    obtain ⟨hxy, rfl⟩ := hwfM
    refine wp_call_spec
      ((((hOp.of_le Spec.le_or_right).of_le Spec.le_or_right).of_le Spec.le_or_right).of_le
        Spec.le_or_left) ?_
    dsimp only [vals, Arg.val]
    exact ⟨pool, scr, cap, st, vx, R, hxy, hwf, hcap, hpos, hfit,
      by dsimp only [ArbBinPre] at hm; framecalc using hm, fun rc st1 vr m1 hrc hwf1 hExt1 =>
      ⟨fun h1 hvr hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).1 h1 hvr
        (by dsimp only [ArbBinPost]; framecalc using hm1),
       fun h0 hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [ArbBinFail]; framecalc using hm1)⟩⟩
  | sq =>
    obtain ⟨hrx, hry, rfl⟩ := hwfM
    refine wp_call_spec
      ((((hOp.of_le Spec.le_or_right).of_le Spec.le_or_right).of_le Spec.le_or_right).of_le
        Spec.le_or_right) ?_
    dsimp only [vals, Arg.val]
    exact ⟨pool, scr, cap, st, vx, R, hrx, hry, hwf, hcap, hpos, hfit,
      by dsimp only [ArbBinPre] at hm; framecalc using hm, fun rc st1 vr m1 hrc hwf1 hExt1 =>
      ⟨fun h1 hvr hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).1 h1 hvr
        (by dsimp only [ArbBinPost]; framecalc using hm1),
       fun h0 hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [ArbBinFail]; framecalc using hm1)⟩⟩

theorem acbAt_split_part (im : Bool) {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) :
    (ArbAt st (if im then p + 40#64 else p) (if im then v.2 else v.1) ⋆
      ArbAt st (if im then p else p + 40#64) (if im then v.1 else v.2) ⋆ R) m := by
  have hu := acbAt_unpack hm
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> framecalc using hu

theorem acbAt_unsplit_part (im : Bool) {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt st (if im then p + 40#64 else p) (if im then v.2 else v.1) ⋆
      ArbAt st (if im then p else p + 40#64) (if im then v.1 else v.2) ⋆ R) m) :
    (AcbAt st p v ⋆ R) m := by
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
    exact acbAt_pack (by framecalc using hm)

/-- Call `arb_mul(ctx, dst, xPart, yPart, prec)` from `AcbBinPre` into fresh scratch `ArbSlot dst`,
preserving `AcbBinPre` across all 5 aliasing modes. -/
theorem wp_call_arbMul_from_acbBin {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mode : AcbBinMode} {ctx pool scr r x y dst prec : BitVec 64} {cap : Nat} {st : PoolState}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (xIm yIm : Bool)
    (hArbMul : Γ.Has "arb_mul" AcbArbDeps.arbMulFullSpec)
    (hwf : st.Wf) (hcap : cap < 2 ^ 58) (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hwfM : mode.wf r x y vx vy)
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ ArbSlot dst ⋆ AcbBinPre mode st r x y vx vy ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ (rc : BitVec 64) (st1 : PoolState) (vd : ArbVal) (m1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st1.Wf → st.Extends st1 →
      (rc = 1#64 →
        (∀ a b : CReal, (if xIm then vx.2 else vx.1).contains a →
          (if yIm then vy.2 else vy.1).contains b → vd.contains (a * b)) →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbAt st1 dst vd ⋆
          AcbBinPre mode st1 r x y vx vy ⋆ R) m1 → wp Γ Q X (k (1#64, ())) m1) ∧
      (rc = 0#64 →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbSlot dst ⋆
          AcbBinPre mode st1 r x y vx vy ⋆ R) m1 → wp Γ Q X (k (0#64, ())) m1)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
      (Arg.var ctx, Arg.var dst,
       Arg.var (if xIm then x + 40#64 else x),
       Arg.var (if yIm then y + 40#64 else y), Arg.var prec, ()) k) m := by
  have hTwoDisj : ∀ {Rest : Mem 64 → Prop},
      (AcbCtxPtrs ctx pool st scr cap ⋆ ArbSlot dst ⋆
        AcbAt st x vx ⋆ AcbAt st y vy ⋆ Rest ⋆ R) m →
      (∀ {st1 : PoolState} {F : Mem 64 → Prop} {m1 : Mem 64},
        (AcbAt st1 x vx ⋆ AcbAt st1 y vy ⋆ Rest ⋆ F) m1 →
          (AcbBinPre mode st1 r x y vx vy ⋆ F) m1) →
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
        (Arg.var ctx, Arg.var dst,
         Arg.var (if xIm then x + 40#64 else x),
         Arg.var (if yIm then y + 40#64 else y), Arg.var prec, ()) k) m := by
    intro Rest hsp hrep
    have hx := acbAt_split_part xIm (by framecalc using hsp : (AcbAt st x vx ⋆ _) m)
    have hy := acbAt_split_part yIm (by framecalc using hx : (AcbAt st y vy ⋆ _) m)
    refine wp_call_spec (hArbMul.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr, cap, st, _, _,
      ArbAt st (if xIm then x else x + 40#64) (if xIm then vx.1 else vx.2) ⋆
      ArbAt st (if yIm then y else y + 40#64) (if yIm then vy.1 else vy.2) ⋆ Rest ⋆ R,
      hwf, hcap, hpos, hfit, by framecalc using hy,
      fun rc st1 vd m1 hrc hwf1 hExt1 => ⟨fun h1 hvd hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · have a := sep_mono (P' :=
        ArbAt st1 (if xIm then x else x + 40#64) (if xIm then vx.1 else vx.2))
        (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hm1 : (ArbAt st (if xIm then x else x + 40#64) _ ⋆ _) m1)
      have b := sep_mono (P' :=
        ArbAt st1 (if yIm then y else y + 40#64) (if yIm then vy.1 else vy.2))
        (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using a : (ArbAt st (if yIm then y else y + 40#64) _ ⋆ _) m1)
      have px := acbAt_unsplit_part xIm (m := m1) (by framecalc using b)
      have py := acbAt_unsplit_part yIm (m := m1) (by framecalc using px)
      have p := hrep (m1 := m1) (by framecalc using py)
      exact (hk rc st1 vd m1 hrc hwf1 hExt1).1 h1 (fun u v hu hv => hvd u v hu hv trivial)
        (by framecalc using p)
    · have a := sep_mono (P' :=
        ArbAt st1 (if xIm then x else x + 40#64) (if xIm then vx.1 else vx.2))
        (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hm1 : (ArbAt st (if xIm then x else x + 40#64) _ ⋆ _) m1)
      have b := sep_mono (P' :=
        ArbAt st1 (if yIm then y else y + 40#64) (if yIm then vy.1 else vy.2))
        (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using a : (ArbAt st (if yIm then y else y + 40#64) _ ⋆ _) m1)
      have px := acbAt_unsplit_part xIm (m := m1) (by framecalc using b)
      have py := acbAt_unsplit_part yIm (m := m1) (by framecalc using px)
      have p := hrep (m1 := m1) (by framecalc using py)
      exact (hk rc st1 vd m1 hrc hwf1 hExt1).2 h0 (by framecalc using p)
  have hOneShared : ∀ {Rest : Mem 64 → Prop}, x = y → vx = vy →
      (AcbCtxPtrs ctx pool st scr cap ⋆ ArbSlot dst ⋆ AcbAt st x vx ⋆ Rest ⋆ R) m →
      (∀ {st1 : PoolState} {F : Mem 64 → Prop} {m1 : Mem 64},
        (AcbAt st1 x vx ⋆ Rest ⋆ F) m1 → (AcbBinPre mode st1 r x y vx vy ⋆ F) m1) →
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
        (Arg.var ctx, Arg.var dst,
         Arg.var (if xIm then x + 40#64 else x),
         Arg.var (if yIm then y + 40#64 else y), Arg.var prec, ()) k) m := by
    intro Rest hxy hvxy hsp hrep; subst hxy; subst hvxy
    have hu := acbAt_unpack (by framecalc using hsp : (AcbAt st x vx ⋆ _) m)
    by_cases heq : xIm = yIm
    · subst heq
      have hsp' := acbAt_split_part xIm (by framecalc using hsp : (AcbAt st x vx ⋆ _) m)
      refine wp_call_spec
        ((((hArbMul.of_le Spec.le_or_right).of_le Spec.le_or_right).of_le Spec.le_or_right).of_le
          Spec.le_or_left) ?_
      dsimp only [vals, Arg.val]
      refine ⟨pool, scr, cap, st, _,
        ArbAt st (if xIm then x else x + 40#64) (if xIm then vx.1 else vx.2) ⋆ Rest ⋆ R,
        rfl, hwf, hcap, hpos, hfit, by framecalc using hsp',
        fun rc st1 vd m1 hrc hwf1 hExt1 => ⟨fun h1 hvd hm1 => ?_, fun h0 hm1 => ?_⟩⟩
      · have a := sep_mono (P' :=
          ArbAt st1 (if xIm then x else x + 40#64) (if xIm then vx.1 else vx.2))
          (fun _ h => ArbAt.mono hExt1 h)
          (by framecalc using hm1 : (ArbAt st (if xIm then x else x + 40#64) _ ⋆ _) m1)
        have px := acbAt_unsplit_part xIm (m := m1) (by framecalc using a)
        have p := hrep (m1 := m1) (by framecalc using px)
        exact (hk rc st1 vd m1 hrc hwf1 hExt1).1 h1 (fun u v hu hv => hvd u v hu hv trivial)
          (by framecalc using p)
      · have a := sep_mono (P' :=
          ArbAt st1 (if xIm then x else x + 40#64) (if xIm then vx.1 else vx.2))
          (fun _ h => ArbAt.mono hExt1 h)
          (by framecalc using hm1 : (ArbAt st (if xIm then x else x + 40#64) _ ⋆ _) m1)
        have px := acbAt_unsplit_part xIm (m := m1) (by framecalc using a)
        have p := hrep (m1 := m1) (by framecalc using px)
        exact (hk rc st1 vd m1 hrc hwf1 hExt1).2 h0 (by framecalc using p)
    · cases xIm <;> cases yIm
      · exact absurd rfl heq
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine wp_call_spec (hArbMul.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr, cap, st, vx.1, vx.2, Rest ⋆ R, hwf, hcap, hpos, hfit,
          by framecalc using hu, fun rc st1 vd m1 hrc hwf1 hExt1 =>
          ⟨fun h1 hvd hm1 => ?_, fun h0 hm1 => ?_⟩⟩
        · have px := acbAt_pack (by framecalc using hm1 : (ArbAt st1 x vx.1 ⋆
            ArbAt st1 (x + 40#64) vx.2 ⋆ _) m1)
          have p := hrep (m1 := m1) (by framecalc using px)
          exact (hk rc st1 vd m1 hrc hwf1 hExt1).1 h1 (fun u v hu hv => hvd u v hu hv trivial)
            (by framecalc using p)
        · have px := acbAt_pack (by framecalc using hm1 : (ArbAt st1 x vx.1 ⋆
            ArbAt st1 (x + 40#64) vx.2 ⋆ _) m1)
          have p := hrep (m1 := m1) (by framecalc using px)
          exact (hk rc st1 vd m1 hrc hwf1 hExt1).2 h0 (by framecalc using p)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine wp_call_spec (hArbMul.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr, cap, st, vx.2, vx.1, Rest ⋆ R, hwf, hcap, hpos, hfit,
          by framecalc using hu, fun rc st1 vd m1 hrc hwf1 hExt1 =>
          ⟨fun h1 hvd hm1 => ?_, fun h0 hm1 => ?_⟩⟩
        · have px := acbAt_pack (by framecalc using hm1 : (ArbAt st1 x vx.1 ⋆
            ArbAt st1 (x + 40#64) vx.2 ⋆ _) m1)
          have p := hrep (m1 := m1) (by framecalc using px)
          exact (hk rc st1 vd m1 hrc hwf1 hExt1).1 h1 (fun u v hu hv => hvd u v hu hv trivial)
            (by framecalc using p)
        · have px := acbAt_pack (by framecalc using hm1 : (ArbAt st1 x vx.1 ⋆
            ArbAt st1 (x + 40#64) vx.2 ⋆ _) m1)
          have p := hrep (m1 := m1) (by framecalc using px)
          exact (hk rc st1 vd m1 hrc hwf1 hExt1).2 h0 (by framecalc using p)
      · exact absurd rfl heq
  cases mode with
  | disj =>
    exact hTwoDisj (Rest := AcbSlot r) (by dsimp only [AcbBinPre] at hm; framecalc using hm)
      (fun h => by dsimp only [AcbBinPre]; framecalc using h)
  | inplaceL =>
    cases hwfM
    exact hTwoDisj (Rest := emp) (by dsimp only [AcbBinPre] at hm; framecalc using hm)
      (fun h => by dsimp only [AcbBinPre]; framecalc using h)
  | inplaceR =>
    cases hwfM
    exact hTwoDisj (Rest := emp) (by dsimp only [AcbBinPre] at hm; framecalc using hm)
      (fun h => by dsimp only [AcbBinPre]; framecalc using h)
  | eqArgs =>
    obtain ⟨hxy, hvxy⟩ := hwfM
    exact hOneShared (Rest := AcbSlot r) hxy hvxy
      (by dsimp only [AcbBinPre] at hm; framecalc using hm)
      (fun h => by dsimp only [AcbBinPre]; framecalc using h)
  | sq =>
    obtain ⟨hrx, hry, hvxy⟩ := hwfM
    exact hOneShared (Rest := emp) (hrx.symm.trans hry) hvxy
      (by subst hrx; dsimp only [AcbBinPre] at hm; framecalc using hm)
      (fun h => by subst hrx; dsimp only [AcbBinPre]; framecalc using h)

theorem wp_call_arbUn_real_mode {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {opName : Sym} {P : CReal → Prop} {f : CReal → CReal} {mode : AcbUnMode}
    {ctx pool scr res z prec : BitVec 64} {cap : Nat} {st : PoolState} {vz : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOp : Γ.Has opName (AcbArbDeps.arbUnaryFullSpec P f))
    (hwfM : mode.wf res z) (hwf : st.Wf) (hcap : cap < 2 ^ 58)
    (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnPre mode st res z vz ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ (rc : BitVec 64) (st1 : PoolState) (vr1 : ArbVal) (m1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st1.Wf → st.Extends st1 →
      (rc = 1#64 → (∀ a : CReal, vz.1.contains a → P a → vr1.contains (f a)) →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbAt st1 res vr1 ⋆ ArbSlot (res + 40#64) ⋆
          AcbUnRest mode st1 z vz ⋆ R) m1 → wp Γ Q X (k (1#64, ())) m1) ∧
      (rc = 0#64 →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ AcbUnFail mode st1 res z vz ⋆ R) m1 →
          wp Γ Q X (k (0#64, ())) m1)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) opName
      (Arg.var ctx, Arg.var res, Arg.var z, Arg.var prec, ()) k) m := by
  cases mode with
  | disj =>
    dsimp only [AcbUnPre] at hm
    have h1 := acbSlot_unpack (by framecalc using hm : (AcbSlot res ⋆ _) m)
    have h2 := acbAt_unpack (by framecalc using h1 : (AcbAt st z vz ⋆ _) m)
    refine wp_call_spec (hOp.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr, cap, st, vz.1, ArbSlot (res + 40#64) ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R,
      hwf, hcap, hpos, hfit, by framecalc using h2, fun rc st1 vr1 m1 hrc hwf1 hExt1 =>
      ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · have hz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hm1 : (ArbAt st (z + 40#64) vz.2 ⋆ _) m1)
      have hzp := acbAt_pack (by framecalc using hz2 :
        (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (by dsimp only [AcbUnRest]; framecalc using hzp)
    · have hz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hm1 : (ArbAt st (z + 40#64) vz.2 ⋆ _) m1)
      have hzp := acbAt_pack (by framecalc using hz2 :
        (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) m1)
      have hrp := acbSlot_pack (by framecalc using hzp :
        (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [AcbUnFail, AcbUnRest]; framecalc using hrp)
  | inplace =>
    cases hwfM; dsimp only [AcbUnPre] at hm
    have h1 := acbAt_unpack (by framecalc using hm : (AcbAt st res vz ⋆ _) m)
    refine wp_call_spec (hOp.of_le Spec.le_or_right) ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr, cap, st, vz.1, ArbAt st (res + 40#64) vz.2 ⋆ R, rfl,
      hwf, hcap, hpos, hfit, by framecalc using h1, fun rc st1 vr1 m1 hrc hwf1 hExt1 =>
      ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · have hs2 := arbAt_to_slot_sep (by framecalc using hm1 : (ArbAt st (res + 40#64) vz.2 ⋆ _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1
        (by dsimp only [AcbUnRest]; framecalc using hs2)
    · have hs2 := arbAt_to_slot_sep (by framecalc using hm1 : (ArbAt st (res + 40#64) vz.2 ⋆ _) m1)
      have hrp := acbSlot_pack (by framecalc using hs2 :
        (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ _) m1)
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0
        (by dsimp only [AcbUnFail, AcbUnRest]; framecalc using hrp)

theorem acb_bin_spec_of_core {Γ : Env} {fn : Func [i64, i64, i64, i64, i64] [i64]}
    {P : CComplex → CComplex → Prop} {f : CComplex → CComplex → CComplex}
    (hcore : ∀ (mode : AcbBinMode) (ctx pool scr res x y prec : BitVec 64) (cap : Nat)
      (st : PoolState) (vx vy : AcbVal) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      mode.wf res x y vx vy → st.Wf → cap < 2 ^ 58 → 0 < scr.toNat → scr.toNat + cap < 2 ^ 64 →
      (AcbCtxPtrs ctx pool st scr cap ⋆ AcbBinPre mode st res x y vx vy ⋆ R) m →
      (∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → (∀ u v : CComplex,
          vx.contains u → vy.contains v → P u v → vr.contains (f u v)) →
          (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbBinPost mode st' res x y vx vy vr ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbBinFail mode st' res x y vx vy ⋆ R) m' →
            Q (0#64, ()) m')) →
      Func.wp Γ fn (ctx, res, x, y, prec, ()) m Q X) :
    ∀ xs m Q X, acbBinaryFullSpec P f xs m Q X → Func.wp Γ fn xs m Q X := by
  refine Spec.impl_or (fun ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X
      ⟨pool, scr, cap, st, vx, vy, R, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
      hcore .disj ctx pool scr res x y prec cap st vx vy R m Q X trivial hwf hcap hpos hfit
        (by dsimp only [AcbBinPre]; framecalc using hm) fun rc st' vr m' hrc hwf' hExt' =>
        ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
          (by dsimp only [AcbBinPost, AcbBinRest] at hm'; framecalc using hm'),
         fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
          (by dsimp only [AcbBinFail, AcbBinRest] at hm'; framecalc using hm')⟩)
    (Spec.impl_or (fun ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X
        ⟨pool, scr, cap, st, vx, vy, R, hrx, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
        hcore .inplaceL ctx pool scr res x y prec cap st vx vy R m Q X hrx hwf hcap hpos hfit
          (by dsimp only [AcbBinPre]; framecalc using hm) fun rc st' vr m' hrc hwf' hExt' =>
          ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
            (by dsimp only [AcbBinPost, AcbBinRest] at hm'; framecalc using hm'),
           fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
            (by dsimp only [AcbBinFail, AcbBinRest] at hm'; framecalc using hm')⟩)
      (Spec.impl_or (fun ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X
          ⟨pool, scr, cap, st, vx, vy, R, hry, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
          hcore .inplaceR ctx pool scr res x y prec cap st vx vy R m Q X hry hwf hcap hpos hfit
            (by dsimp only [AcbBinPre]; framecalc using hm) fun rc st' vr m' hrc hwf' hExt' =>
            ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
              (by dsimp only [AcbBinPost, AcbBinRest] at hm'; framecalc using hm'),
             fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
              (by dsimp only [AcbBinFail, AcbBinRest] at hm'; framecalc using hm')⟩)
        (Spec.impl_or (fun ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X
            ⟨pool, scr, cap, st, vx, R, hxy, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
            hcore .eqArgs ctx pool scr res x y prec cap st vx vx R m Q X ⟨hxy, rfl⟩ hwf hcap hpos
              hfit (by dsimp only [AcbBinPre]; framecalc using hm)
              fun rc st' vr m' hrc hwf' hExt' =>
              ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
                (by dsimp only [AcbBinPost, AcbBinRest] at hm'; framecalc using hm'),
               fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
                (by dsimp only [AcbBinFail, AcbBinRest] at hm'; framecalc using hm')⟩)
          (fun ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X
            ⟨pool, scr, cap, st, vx, R, hrx, hry, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
            hcore .sq ctx pool scr res x y prec cap st vx vx R m Q X ⟨hrx, hry, rfl⟩ hwf hcap hpos
              hfit (by dsimp only [AcbBinPre]; framecalc using hm)
              fun rc st' vr m' hrc hwf' hExt' =>
              ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
                (by dsimp only [AcbBinPost, AcbBinRest] at hm'; framecalc using hm'),
               fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
                (by dsimp only [AcbBinFail, AcbBinRest] at hm'; framecalc using hm')⟩))))

theorem acb_un_spec_of_core {Γ : Env} {fn : Func [i64, i64, i64, i64] [i64]}
    {P : CComplex → Prop} {f : CComplex → CComplex}
    (hcore : ∀ (mode : AcbUnMode) (ctx pool scr res z prec : BitVec 64) (cap : Nat)
      (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      mode.wf res z → st.Wf → cap < 2 ^ 58 → 0 < scr.toNat → scr.toNat + cap < 2 ^ 64 →
      (AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnPre mode st res z vz ⋆ R) m →
      (∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → (∀ w : CComplex, vz.contains w → P w → vr.contains (f w)) →
          (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnPost mode st' res z vz vr ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnFail mode st' res z vz ⋆ R) m' →
            Q (0#64, ()) m')) →
      Func.wp Γ fn (ctx, res, z, prec, ()) m Q X) :
    ∀ xs m Q X, acbUnaryFullSpec P f xs m Q X → Func.wp Γ fn xs m Q X :=
  Spec.impl_or (fun ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X
      ⟨pool, scr, cap, st, vz, R, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
      hcore .disj ctx pool scr res z prec cap st vz R m Q X trivial hwf hcap hpos hfit
        (by dsimp only [AcbUnPre]; framecalc using hm) fun rc st' vr m' hrc hwf' hExt' =>
        ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
          (by dsimp only [AcbUnPost, AcbUnRest] at hm'; framecalc using hm'),
         fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
          (by dsimp only [AcbUnFail, AcbUnRest] at hm'; framecalc using hm')⟩)
    (fun ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X
      ⟨pool, scr, cap, st, vz, R, hrz, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
      hcore .inplace ctx pool scr res z prec cap st vz R m Q X hrz hwf hcap hpos hfit
        (by dsimp only [AcbUnPre]; framecalc using hm) fun rc st' vr m' hrc hwf' hExt' =>
        ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
          (by dsimp only [AcbUnPost, AcbUnRest] at hm'; framecalc using hm'),
         fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
          (by dsimp only [AcbUnFail, AcbUnRest] at hm'; framecalc using hm')⟩)

end

end LeanQbe.T.Examples.Flint.Proofs
