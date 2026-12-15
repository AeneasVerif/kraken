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
    (ArbCtxAt ctx st scr cap ⋆ R) m :=
  arbCtx_pack hcap (fperm% [AcbCtxPtrs] hm)

theorem arbCtxAt_to_acbCtxPtrs {ctx scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbCtxAt ctx st scr cap ⋆ R) m) :
    ∃ pool : BitVec 64, cap < 2 ^ 58 ∧ (AcbCtxPtrs ctx pool st scr cap ⋆ R) m := by
  obtain ⟨pool, hcap, hu⟩ := arbCtx_unpack hm
  exact ⟨pool, hcap, fperm% [AcbCtxPtrs] hu⟩

theorem acbCtxPtrs_load_pool {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    loadVal m i64 ctx = some pool :=
  loadVal_cell64 (fperm% [AcbCtxPtrs] hm)

theorem acbCtxPtrs_load_scr {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    loadVal m i64 (ctx + 8#64) = some scr :=
  loadVal_cell64 (fperm% [AcbCtxPtrs] hm)

theorem acbCtxPtrs_load_cap {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    loadVal m i64 (ctx + 16#64) = some (BitVec.ofNat 64 cap) :=
  loadVal_cell64 (fperm% [AcbCtxPtrs] hm)

theorem acbCtxPtrs_restore_hdr {ctx pool s0 sCur cCur : BitVec 64} {st : PoolState}
    {c0 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region s0 c0 ⋆ R) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) s0) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st s0 c0 ⋆ R)
      (storeMem (storeMem m i64 (ctx + 8#64) s0) i64 (ctx + 16#64) (BitVec.ofNat 64 c0)) := by
  obtain ⟨hok1, hm1⟩ := store_cell64 s0 (fperm% hm : (cell64 (ctx + 8#64) sCur ⋆ _) m)
  obtain ⟨hok2, hm2⟩ := store_cell64 (BitVec.ofNat 64 c0)
    (fperm% hm1 : (cell64 (ctx + 16#64) cCur ⋆ _) (storeMem m i64 (ctx + 8#64) s0))
  exact ⟨hok1, hok2, fperm% [AcbCtxPtrs] hm2⟩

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
    have hmid : (ArbVal.ball b).contains (CReal.ofRat b.mid) := by
      have hnn := b.rad_nonneg
      have hle1 : b.mid - b.rad ≤ b.mid := by
        have h := (Rat.add_le_add_left (c := b.mid)).mpr (Rat.neg_le_neg hnn)
        rwa [Rat.neg_zero, Rat.add_zero, ← Rat.sub_eq_add_neg] at h
      have hle2 : b.mid ≤ b.mid + b.rad := by
        have h := (Rat.add_le_add_left (c := b.mid)).mpr hnn; rwa [Rat.add_zero] at h
      exact ⟨(CReal.ofRat_le_iff _ _).mpr hle1, (CReal.ofRat_le_iff _ _).mpr hle2⟩
    have h1 := arbVal_pos_of_isStrictlyPos (v := .ball b) hp hmid
    have h2 := arbVal_neg_of_isStrictlyNeg (v := .ball b) hn hmid
    exact h1.2 (CReal.le_antisymm h1.1 h2.1)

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

/-! ### Private Scratch-Collapse Step Helpers (Zero `omega`) -/

private theorem acb_add_sub_cancel {a b c : Nat} (h : a + b ≤ c) : a + (c - (a + b)) = c - b := by
  have h1 : c - (a + b) = c - b - a := by rw [Nat.sub_sub, Nat.add_comm]
  rw [h1, Nat.add_sub_cancel' (Nat.le_sub_of_add_le h)]

private theorem acb_hdr_step_arb {ctx pool sCur cCur scrPtr : BitVec 64} {st : PoolState}
    {k scrCap : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hk : k + 40 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + BitVec.ofNat 64 (k + 40)) (scrCap - (k + 40)) ⋆
      ArbSlot (scrPtr + BitVec.ofNat 64 k) ⋆ P) m) :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + BitVec.ofNat 64 k) (scrCap - k) ⋆ P) m := by
  have h40 : 40 + (scrCap - (k + 40)) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) 40)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hcap) 40) (by decide))
  have hadd : scrPtr + BitVec.ofNat 64 k + 40#64 = scrPtr + BitVec.ofNat 64 (k + 40) := by
    rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
      ← BitVec.ofNat_add]
  have h1 := region_collapse_arb (p := scrPtr + BitVec.ofNat 64 k) (n := scrCap - (k + 40)) h40
    (by rw [hadd]; exact fperm% hm)
  rw [Nat.add_comm k 40, acb_add_sub_cancel (Nat.add_comm 40 k ▸ hk)] at h1
  exact fperm% h1

private theorem acb_hdr_step_mag {ctx pool sCur cCur scrPtr : BitVec 64} {st : PoolState}
    {k scrCap : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hk : k + 16 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + BitVec.ofNat 64 (k + 16)) (scrCap - (k + 16)) ⋆
      MagSlot (scrPtr + BitVec.ofNat 64 k) ⋆ P) m) :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + BitVec.ofNat 64 k) (scrCap - k) ⋆ P) m := by
  have h16 : 16 + (scrCap - (k + 16)) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) 16)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hcap) 16) (by decide))
  have hadd : scrPtr + BitVec.ofNat 64 k + 16#64 = scrPtr + BitVec.ofNat 64 (k + 16) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add]
  have h1 := region_collapse_mag (p := scrPtr + BitVec.ofNat 64 k) (n := scrCap - (k + 16)) h16
    (by rw [hadd]; exact fperm% hm)
  rw [Nat.add_comm k 16, acb_add_sub_cancel (Nat.add_comm 16 k ▸ hk)] at h1
  exact fperm% h1

private theorem acb_hdr_step_acb {ctx pool sCur cCur scrPtr : BitVec 64} {st : PoolState}
    {k scrCap : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hk : k + 80 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + BitVec.ofNat 64 (k + 80)) (scrCap - (k + 80)) ⋆
      AcbSlot (scrPtr + BitVec.ofNat 64 k) ⋆ P) m) :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + BitVec.ofNat 64 k) (scrCap - k) ⋆ P) m := by
  have h80 : 80 + (scrCap - (k + 80)) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) 80)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hcap) 80) (by decide))
  have hadd : scrPtr + BitVec.ofNat 64 k + 80#64 = scrPtr + BitVec.ofNat 64 (k + 80) := by
    rw [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
      ← BitVec.ofNat_add]
  have h1 := region_collapse_acb (p := scrPtr + BitVec.ofNat 64 k) (n := scrCap - (k + 80)) h80
    (by rw [hadd]; exact fperm% hm)
  rw [Nat.add_comm k 80, acb_add_sub_cancel (Nat.add_comm 80 k ▸ hk)] at h1
  exact fperm% h1

private theorem acb_hdr_step_arb0 {ctx pool sCur cCur scrPtr : BitVec 64} {st : PoolState}
    {scrCap : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (h40 : 40 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + 40#64) (scrCap - 40) ⋆ ArbSlot scrPtr ⋆ P) m) :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region scrPtr scrCap ⋆ P) m := by
  have h := acb_hdr_step_arb (k := 0) h40 hcap
    (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hm)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero] using h

private theorem acb_hdr_step_acb0 {ctx pool sCur cCur scrPtr : BitVec 64} {st : PoolState}
    {scrCap : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (h80 : 80 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + 80#64) (scrCap - 80) ⋆ AcbSlot scrPtr ⋆ P) m) :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region scrPtr scrCap ⋆ P) m := by
  have h := acb_hdr_step_acb (k := 0) h80 hcap
    (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hm)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero] using h

theorem acb_restore1_arb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h40 : 40 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 40#64) (scrCap - 40) ⋆ ArbSlot scrPtr ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) :=
  acbCtxPtrs_restore_hdr (acb_hdr_step_arb0 h40 hcap (fperm% [AcbCtxPtrs] hm))

theorem acb_carve3_arb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 120 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆ P) m := by
  have h1 := region_carve_arb (p := scrPtr) (n := 80) (by decide) hm
  have h2 := region_carve_arb (p := scrPtr + 40#64) (n := 40) (by decide)
    (fperm% h1 : (region (scrPtr + 40#64) 80 ⋆ _) m)
  rw [BitVec.add_assoc] at h2
  fsep_apply [region40_to_arbSlot (p := scrPtr + 80#64)] at h2
  exact fperm% h2

private theorem acb_hdr_restore3_arb {ctx pool sCur cCur scrPtr : BitVec 64} {st : PoolState}
    {scrCap : Nat} {P : Mem 64 → Prop} {m : Mem 64} (h120 : 120 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + 120#64) (scrCap - 120) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  have h1 := acb_hdr_step_arb (k := 80) h120 hcap (fperm% hm)
  have h2 := acb_hdr_step_arb (k := 40) (Nat.le_trans (by decide) h120) hcap (fperm% h1)
  exact acbCtxPtrs_restore_hdr
    (acb_hdr_step_arb0 (Nat.le_trans (by decide) h120) hcap (fperm% h2))

theorem acb_restore3_arb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h120 : 120 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 120#64) (scrCap - 120) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore3_arb h120 hcap (fperm% [AcbCtxPtrs] hm)

theorem acb_carve3_arb_mag {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 136 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      MagSlot (scrPtr + 120#64) ⋆ P) m := by
  rw [show (136 : Nat) = 120 + 16 by decide, region_split (by decide)] at hm
  have h3 := acb_carve3_arb (fperm% hm : (region scrPtr 120 ⋆ _) m)
  fsep_apply [region16_to_magSlot (p := scrPtr + 120#64)] at h3
  exact fperm% h3

theorem acb_restore3_arb_mag {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h136 : 136 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 136#64) (scrCap - 136) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      MagSlot (scrPtr + 120#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore3_arb (Nat.le_trans (by decide) h136) hcap
    (fperm% (acb_hdr_step_mag (k := 120) h136 hcap (fperm% [AcbCtxPtrs] hm)))

theorem acb_carve4_arb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 160 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ P) m := by
  rw [show (160 : Nat) = 120 + 40 by decide, region_split (by decide)] at hm
  have h3 := acb_carve3_arb (fperm% hm : (region scrPtr 120 ⋆ _) m)
  fsep_apply [region40_to_arbSlot (p := scrPtr + 120#64)] at h3
  exact fperm% h3

private theorem acb_hdr_restore4_arb {ctx pool sCur cCur scrPtr : BitVec 64} {st : PoolState}
    {scrCap : Nat} {P : Mem 64 → Prop} {m : Mem 64} (h160 : 160 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + 160#64) (scrCap - 160) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore3_arb (Nat.le_trans (by decide) h160) hcap
    (fperm% (acb_hdr_step_arb (k := 120) h160 hcap (fperm% hm)))

theorem acb_restore4_arb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h160 : 160 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 160#64) (scrCap - 160) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore4_arb h160 hcap (fperm% [AcbCtxPtrs] hm)

theorem acb_carve5_arb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 200 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ P) m := by
  rw [show (200 : Nat) = 160 + 40 by decide, region_split (by decide)] at hm
  have h4 := acb_carve4_arb (fperm% hm : (region scrPtr 160 ⋆ _) m)
  fsep_apply [region40_to_arbSlot (p := scrPtr + 160#64)] at h4
  exact fperm% h4

private theorem acb_hdr_restore5_arb {ctx pool sCur cCur scrPtr : BitVec 64} {st : PoolState}
    {scrCap : Nat} {P : Mem 64 → Prop} {m : Mem 64} (h200 : 200 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + 200#64) (scrCap - 200) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore4_arb (Nat.le_trans (by decide) h200) hcap
    (fperm% (acb_hdr_step_arb (k := 160) h200 hcap (fperm% hm)))

theorem acb_restore5_arb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h200 : 200 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 200#64) (scrCap - 200) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore5_arb h200 hcap (fperm% [AcbCtxPtrs] hm)

theorem acb_carve5_arb_mag {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 216 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆
      MagSlot (scrPtr + 200#64) ⋆ P) m := by
  rw [show (216 : Nat) = 200 + 16 by decide, region_split (by decide)] at hm
  have h5 := acb_carve5_arb (fperm% hm : (region scrPtr 200 ⋆ _) m)
  fsep_apply [region16_to_magSlot (p := scrPtr + 200#64)] at h5
  exact fperm% h5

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
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore5_arb (Nat.le_trans (by decide) h216) hcap
    (fperm% (acb_hdr_step_mag (k := 200) h216 hcap (fperm% [AcbCtxPtrs] hm)))

theorem acb_carve6_arb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 240 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆
      ArbSlot (scrPtr + 200#64) ⋆ P) m := by
  rw [show (240 : Nat) = 200 + 40 by decide, region_split (by decide)] at hm
  have h5 := acb_carve5_arb (fperm% hm : (region scrPtr 200 ⋆ _) m)
  fsep_apply [region40_to_arbSlot (p := scrPtr + 200#64)] at h5
  exact fperm% h5

private theorem acb_hdr_restore6_arb {ctx pool sCur cCur scrPtr : BitVec 64} {st : PoolState}
    {scrCap : Nat} {P : Mem 64 → Prop} {m : Mem 64} (h240 : 240 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + 240#64) (scrCap - 240) ⋆
      ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆
      ArbSlot (scrPtr + 200#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore5_arb (Nat.le_trans (by decide) h240) hcap
    (fperm% (acb_hdr_step_arb (k := 200) h240 hcap (fperm% hm)))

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
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore6_arb h240 hcap (fperm% [AcbCtxPtrs] hm)

theorem acb_carve7_arb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 280 ⋆ P) m) :
    (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆
      ArbSlot (scrPtr + 120#64) ⋆ ArbSlot (scrPtr + 160#64) ⋆
      ArbSlot (scrPtr + 200#64) ⋆ ArbSlot (scrPtr + 240#64) ⋆ P) m := by
  rw [show (280 : Nat) = 240 + 40 by decide, region_split (by decide)] at hm
  have h6 := acb_carve6_arb (fperm% hm : (region scrPtr 240 ⋆ _) m)
  fsep_apply [region40_to_arbSlot (p := scrPtr + 240#64)] at h6
  exact fperm% h6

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
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore6_arb (Nat.le_trans (by decide) h280) hcap
    (fperm% (acb_hdr_step_arb (k := 240) h280 hcap (fperm% [AcbCtxPtrs] hm)))

theorem acb_carve2_acb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 160 ⋆ P) m) :
    (AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ P) m := by
  have h1 := region_carve_acb (p := scrPtr) (n := 80) (by decide) hm
  fsep_apply [region80_to_acbSlot (p := scrPtr + 80#64)] at h1
  exact fperm% h1

private theorem acb_hdr_restore2_acb {ctx pool sCur cCur scrPtr : BitVec 64} {st : PoolState}
    {scrCap : Nat} {P : Mem 64 → Prop} {m : Mem 64} (h160 : 160 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + 160#64) (scrCap - 160) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) :=
  acbCtxPtrs_restore_hdr
    (acb_hdr_step_acb0 (Nat.le_trans (by decide) h160) hcap
      (fperm% (acb_hdr_step_acb (k := 80) h160 hcap (fperm% hm))))

theorem acb_restore2_acb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h160 : 160 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 160#64) (scrCap - 160) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore2_acb h160 hcap (fperm% [AcbCtxPtrs] hm)

theorem acb_carve5_acb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 400 ⋆ P) m) :
    (AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ P) m := by
  rw [show (400 : Nat) = 160 + 240 by decide, region_split (by decide)] at hm
  have h2 := acb_carve2_acb (fperm% hm : (region scrPtr 160 ⋆ _) m)
  have h3 := region_carve_acb (p := scrPtr + 160#64) (n := 160) (by decide)
    (fperm% h2 : (region (scrPtr + 160#64) 240 ⋆ _) m)
  rw [BitVec.add_assoc] at h3
  have h4 := acb_carve2_acb (scrPtr := scrPtr + 240#64)
    (fperm% h3 : (region (scrPtr + 240#64) 160 ⋆ _) m)
  rw [BitVec.add_assoc] at h4
  exact fperm% h4

private theorem acb_hdr_restore5_acb {ctx pool sCur cCur scrPtr : BitVec 64} {st : PoolState}
    {scrCap : Nat} {P : Mem 64 → Prop} {m : Mem 64} (h400 : 400 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At pool st ⋆ region (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  have h1 := acb_hdr_step_acb (k := 320) h400 hcap (fperm% hm)
  have h2 := acb_hdr_step_acb (k := 240) (Nat.le_trans (by decide) h400) hcap (fperm% h1)
  have h3 := acb_hdr_step_acb (k := 160) (Nat.le_trans (by decide) h400) hcap (fperm% h2)
  exact acb_hdr_restore2_acb (Nat.le_trans (by decide) h400) hcap (fperm% h3)

theorem acb_restore5_acb {ctx pool scrPtr : BitVec 64} {st : PoolState} {scrCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (h400 : 400 ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (AcbCtxPtrs ctx pool st (scrPtr + 400#64) (scrCap - 400) ⋆
      AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scrPtr scrCap ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore5_acb h400 hcap (fperm% [AcbCtxPtrs] hm)

theorem acb_carve6_acb {scrPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scrPtr 480 ⋆ P) m) :
    (AcbSlot scrPtr ⋆ AcbSlot (scrPtr + 80#64) ⋆ AcbSlot (scrPtr + 160#64) ⋆
      AcbSlot (scrPtr + 240#64) ⋆ AcbSlot (scrPtr + 320#64) ⋆
      AcbSlot (scrPtr + 400#64) ⋆ P) m := by
  rw [show (480 : Nat) = 400 + 80 by decide, region_split (by decide)] at hm
  have h5 := acb_carve5_acb (fperm% hm : (region scrPtr 400 ⋆ _) m)
  fsep_apply [region80_to_acbSlot (p := scrPtr + 400#64)] at h5
  exact fperm% h5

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
        (BitVec.ofNat 64 scrCap)) :=
  acb_hdr_restore5_acb (Nat.le_trans (by decide) h480) hcap
    (fperm% (acb_hdr_step_acb (k := 400) h480 hcap (fperm% [AcbCtxPtrs] hm)))

theorem bv64_toNat_add_le {prec : BitVec 64} {k B : Nat}
    (hp : prec.toNat + k ≤ B) (hB : B < 2 ^ 64) :
    (prec + BitVec.ofNat 64 k).toNat ≤ B := by
  have hk : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left k _) hp) hB
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp hB)]
  exact hp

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
  cases mode <;> dsimp only [AcbUnPre] at hm ⊢
  · fsep_apply [AcbAt.mono hExt] at hm; exact fperm% hm
  · exact sep_mono (fun _ h => AcbAt.mono hExt h) hm

theorem acbUnRest_mono {mode : AcbUnMode} {s1 s2 : PoolState} {z : BitVec 64} {vz : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : s1.Extends s2)
    (hm : (AcbUnRest mode s1 z vz ⋆ R) m) : (AcbUnRest mode s2 z vz ⋆ R) m := by
  cases mode with
  | disj => dsimp only [AcbUnRest] at hm ⊢; exact sep_mono (fun _ h => AcbAt.mono hExt h) hm
  | inplace => exact hm

theorem acbUnPre_to_fail {mode : AcbUnMode} {st : PoolState} {r z : BitVec 64} {vz : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbUnPre mode st r z vz ⋆ R) m) :
    (AcbUnFail mode st r z vz ⋆ R) m := by
  cases mode <;> dsimp only [AcbUnPre, AcbUnFail, AcbUnRest] at hm ⊢
  · exact fperm% hm
  · exact fperm% (acbAt_to_slot_sep hm)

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
    exact ⟨AcbSlot r, fperm% hm, fun h => fperm% h⟩
  | inplace =>
    cases hwfM; dsimp only [AcbUnPre] at hm ⊢
    exact ⟨emp, fperm% hm, fun h => fperm% h⟩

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
  cases mode <;> dsimp only [AcbBinPre] at hm ⊢ <;>
    (fsep_apply! [AcbAt.mono hExt] at hm; exact fperm% hm)

theorem acbBinRest_mono {mode : AcbBinMode} {s1 s2 : PoolState} {x y : BitVec 64}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} (hExt : s1.Extends s2)
    (hm : (AcbBinRest mode s1 x y vx vy ⋆ R) m) :
    (AcbBinRest mode s2 x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [AcbBinRest] at hm ⊢
  · fsep_apply! [AcbAt.mono hExt] at hm; exact fperm% hm
  · exact sep_mono (fun _ h => AcbAt.mono hExt h) hm
  · exact sep_mono (fun _ h => AcbAt.mono hExt h) hm
  · exact sep_mono (fun _ h => AcbAt.mono hExt h) hm
  · exact hm

theorem acbBinPre_to_fail {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbBinPre mode st r x y vx vy ⋆ R) m) :
    (AcbBinFail mode st r x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [AcbBinPre, AcbBinFail, AcbBinRest] at hm ⊢
  · exact fperm% hm
  · fsep_apply [acbAt_to_slot_sep (p := r)] at hm; exact fperm% hm
  · fsep_apply [acbAt_to_slot_sep (p := r)] at hm; exact fperm% hm
  · exact fperm% hm
  · exact fperm% (acbAt_to_slot_sep hm)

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
    refine ⟨fun s => AcbSlot r ⋆ AcbAt s y vy, fperm% [AcbBinPre] hm,
      fun hExt h => by dsimp only at h ⊢; fsep_apply [AcbAt.mono hExt] at h; exact fperm% h,
      fun h => fperm% [AcbBinPre] h⟩
  | inplaceL =>
    cases hwfM
    refine ⟨fun s => AcbAt s y vy, fperm% [AcbBinPre] hm,
      fun hExt h => sep_mono (fun _ hx => AcbAt.mono hExt hx) h, fun h => fperm% [AcbBinPre] h⟩
  | inplaceR =>
    cases hwfM
    refine ⟨fun s => AcbAt s r vy, fperm% [AcbBinPre] hm,
      fun hExt h => sep_mono (fun _ hx => AcbAt.mono hExt hx) h, fun h => fperm% [AcbBinPre] h⟩
  | eqArgs =>
    refine ⟨fun _ => AcbSlot r, fperm% [AcbBinPre] hm, fun _ h => h,
      fun h => fperm% [AcbBinPre] h⟩
  | sq =>
    obtain ⟨rfl, _, _⟩ := hwfM
    refine ⟨fun _ => emp, fperm% [AcbBinPre] hm, fun _ h => h, fun h => fperm% [AcbBinPre] h⟩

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
    refine ⟨fun s => AcbSlot r ⋆ AcbAt s x vx, fperm% [AcbBinPre] hm,
      fun hExt h => by dsimp only at h ⊢; fsep_apply [AcbAt.mono hExt] at h; exact fperm% h,
      fun h => fperm% [AcbBinPre] h⟩
  | inplaceL =>
    cases hwfM
    refine ⟨fun s => AcbAt s r vx, fperm% [AcbBinPre] hm,
      fun hExt h => sep_mono (fun _ hx => AcbAt.mono hExt hx) h, fun h => fperm% [AcbBinPre] h⟩
  | inplaceR =>
    cases hwfM
    refine ⟨fun s => AcbAt s x vx, fperm% [AcbBinPre] hm,
      fun hExt h => sep_mono (fun _ hx => AcbAt.mono hExt hx) h, fun h => fperm% [AcbBinPre] h⟩
  | eqArgs =>
    obtain ⟨rfl, rfl⟩ := hwfM
    refine ⟨fun _ => AcbSlot r, fperm% [AcbBinPre] hm, fun _ h => h,
      fun h => fperm% [AcbBinPre] h⟩
  | sq =>
    obtain ⟨rfl, rfl, rfl⟩ := hwfM
    refine ⟨fun _ => emp, fperm% [AcbBinPre] hm, fun _ h => h, fun h => fperm% [AcbBinPre] h⟩

theorem acbBinPre_unpack_arb {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbBinPre mode st r x y vx vy ⋆ R) m) :
    (ArbBinPre mode st r x y vx.1 vy.1 ⋆
      ArbBinPre mode st (r + 40#64) (x + 40#64) (y + 40#64) vx.2 vy.2 ⋆ R) m := by
  cases mode <;> dsimp only [AcbBinPre, ArbBinPre] at hm ⊢
  · fsep_apply! [acbSlot_unpack, acbAt_unpack] at hm; exact fperm% hm
  · fsep_apply! [acbAt_unpack] at hm; exact fperm% hm
  · fsep_apply! [acbAt_unpack] at hm; exact fperm% hm
  · fsep_apply! [acbSlot_unpack, acbAt_unpack] at hm; exact fperm% hm
  · exact fperm% (acbAt_unpack hm)

theorem acbBinPost_pack_arb {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : AcbVal} {vr1 vr2 : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbBinPost mode st r x y vx.1 vy.1 vr1 ⋆
      ArbBinPost mode st (r + 40#64) (x + 40#64) (y + 40#64) vx.2 vy.2 vr2 ⋆ R) m) :
    (AcbBinPost mode st r x y vx vy (vr1, vr2) ⋆ R) m := by
  cases mode <;> dsimp only [AcbBinPost, AcbBinRest, ArbBinPost] at hm ⊢
  · fsep_apply [acbAt_pack (p := r), acbAt_pack (p := x), acbAt_pack (p := y)] at hm
    exact fperm% hm
  · fsep_apply [acbAt_pack (p := r), acbAt_pack (p := y)] at hm; exact fperm% hm
  · fsep_apply [acbAt_pack (p := r), acbAt_pack (p := x)] at hm; exact fperm% hm
  · fsep_apply [acbAt_pack (p := r), acbAt_pack (p := x)] at hm; exact fperm% hm
  · fsep_apply [acbAt_pack (p := r)] at hm; exact fperm% hm

theorem acbBinFail_pack_arb {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbBinFail mode st r x y vx.1 vy.1 ⋆
      ArbBinFail mode st (r + 40#64) (x + 40#64) (y + 40#64) vx.2 vy.2 ⋆ R) m) :
    (AcbBinFail mode st r x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [AcbBinFail, AcbBinRest, ArbBinFail] at hm ⊢
  · fsep_apply [acbSlot_pack (p := r), acbAt_pack (p := x), acbAt_pack (p := y)] at hm
    exact fperm% hm
  · fsep_apply [acbSlot_pack (p := r), acbAt_pack (p := y)] at hm; exact fperm% hm
  · fsep_apply [acbSlot_pack (p := r), acbAt_pack (p := x)] at hm; exact fperm% hm
  · fsep_apply [acbSlot_pack (p := r), acbAt_pack (p := x)] at hm; exact fperm% hm
  · fsep_apply [acbSlot_pack (p := r)] at hm; exact fperm% hm

theorem arbBinPre_mono {mode : AcbBinMode} {s1 s2 : PoolState} {r x y : BitVec 64}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64} (hExt : s1.Extends s2)
    (hm : (ArbBinPre mode s1 r x y vx vy ⋆ R) m) : (ArbBinPre mode s2 r x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [ArbBinPre] at hm ⊢ <;>
    (fsep_apply! [ArbAt.mono hExt] at hm; exact fperm% hm)

theorem arbBinPost_mono {mode : AcbBinMode} {s1 s2 : PoolState} {r x y : BitVec 64}
    {vx vy vr : ArbVal} {R : Mem 64 → Prop} {m : Mem 64} (hExt : s1.Extends s2)
    (hm : (ArbBinPost mode s1 r x y vx vy vr ⋆ R) m) :
    (ArbBinPost mode s2 r x y vx vy vr ⋆ R) m := by
  cases mode <;> dsimp only [ArbBinPost] at hm ⊢ <;>
    (fsep_apply! [ArbAt.mono hExt] at hm; exact fperm% hm)

theorem arbBinPre_to_fail {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbBinPre mode st r x y vx vy ⋆ R) m) : (ArbBinFail mode st r x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [ArbBinPre, ArbBinFail] at hm ⊢
  · exact hm
  · fsep_apply [arbAt_to_slot_sep (p := r)] at hm; exact fperm% hm
  · fsep_apply [arbAt_to_slot_sep (p := r)] at hm; exact fperm% hm
  · exact hm
  · exact arbAt_to_slot_sep hm

theorem arbBinPost_to_fail {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy vr : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbBinPost mode st r x y vx vy vr ⋆ R) m) :
    (ArbBinFail mode st r x y vx vy ⋆ R) m := by
  cases mode <;> dsimp only [ArbBinPost, ArbBinFail] at hm ⊢ <;>
    (fsep_apply [arbAt_to_slot_sep (p := r)] at hm; exact fperm% hm)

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
    exact ⟨pool, scr, cap, st, vx, vy, R, hwf, hcap, hpos, hfit, fperm% [ArbBinPre] hm,
      fun rc st1 vr m1 hrc hwf1 hExt1 =>
        ⟨fun h1 hvr hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).1 h1 hvr (fperm% [ArbBinPost] hm1),
         fun h0 hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).2 h0 (fperm% [ArbBinFail] hm1)⟩⟩
  | inplaceL =>
    refine wp_call_spec ((hOp.of_le Spec.le_or_right).of_le Spec.le_or_left) ?_
    dsimp only [vals, Arg.val]
    exact ⟨pool, scr, cap, st, vx, vy, R, hwfM, hwf, hcap, hpos, hfit, fperm% [ArbBinPre] hm,
      fun rc st1 vr m1 hrc hwf1 hExt1 =>
        ⟨fun h1 hvr hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).1 h1 hvr (fperm% [ArbBinPost] hm1),
         fun h0 hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).2 h0 (fperm% [ArbBinFail] hm1)⟩⟩
  | inplaceR =>
    refine wp_call_spec
      (((hOp.of_le Spec.le_or_right).of_le Spec.le_or_right).of_le Spec.le_or_left) ?_
    dsimp only [vals, Arg.val]
    exact ⟨pool, scr, cap, st, vx, vy, R, hwfM, hwf, hcap, hpos, hfit, fperm% [ArbBinPre] hm,
      fun rc st1 vr m1 hrc hwf1 hExt1 =>
        ⟨fun h1 hvr hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).1 h1 hvr (fperm% [ArbBinPost] hm1),
         fun h0 hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).2 h0 (fperm% [ArbBinFail] hm1)⟩⟩
  | eqArgs =>
    obtain ⟨hxy, rfl⟩ := hwfM
    refine wp_call_spec
      ((((hOp.of_le Spec.le_or_right).of_le Spec.le_or_right).of_le Spec.le_or_right).of_le
        Spec.le_or_left) ?_
    dsimp only [vals, Arg.val]
    exact ⟨pool, scr, cap, st, vx, R, hxy, hwf, hcap, hpos, hfit, fperm% [ArbBinPre] hm,
      fun rc st1 vr m1 hrc hwf1 hExt1 =>
        ⟨fun h1 hvr hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).1 h1 hvr (fperm% [ArbBinPost] hm1),
         fun h0 hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).2 h0 (fperm% [ArbBinFail] hm1)⟩⟩
  | sq =>
    obtain ⟨hrx, hry, rfl⟩ := hwfM
    refine wp_call_spec
      ((((hOp.of_le Spec.le_or_right).of_le Spec.le_or_right).of_le Spec.le_or_right).of_le
        Spec.le_or_right) ?_
    dsimp only [vals, Arg.val]
    exact ⟨pool, scr, cap, st, vx, R, hrx, hry, hwf, hcap, hpos, hfit, fperm% [ArbBinPre] hm,
      fun rc st1 vr m1 hrc hwf1 hExt1 =>
        ⟨fun h1 hvr hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).1 h1 hvr (fperm% [ArbBinPost] hm1),
         fun h0 hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).2 h0 (fperm% [ArbBinFail] hm1)⟩⟩

theorem acbAt_split_part (im : Bool) {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) :
    (ArbAt st (if im then p + 40#64 else p) (if im then v.2 else v.1) ⋆
      ArbAt st (if im then p else p + 40#64) (if im then v.1 else v.2) ⋆ R) m := by
  have hu := acbAt_unpack hm
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fperm% hu

theorem acbAt_unsplit_part (im : Bool) {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt st (if im then p + 40#64 else p) (if im then v.2 else v.1) ⋆
      ArbAt st (if im then p else p + 40#64) (if im then v.1 else v.2) ⋆ R) m) :
    (AcbAt st p v ⋆ R) m := by
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
    exact acbAt_pack (fperm% hm)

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
    fsep_apply [acbAt_split_part xIm (p := x), acbAt_split_part yIm (p := y)] at hsp
    refine wp_call_spec (hArbMul.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr, cap, st, _, _,
      ArbAt st (if xIm then x else x + 40#64) (if xIm then vx.1 else vx.2) ⋆
      ArbAt st (if yIm then y else y + 40#64) (if yIm then vy.1 else vy.2) ⋆ Rest ⋆ R,
      hwf, hcap, hpos, hfit, fperm% hsp,
      fun rc st1 vd m1 hrc hwf1 hExt1 => ⟨fun h1 hvd hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · fsep_apply! [ArbAt.mono hExt1] at hm1
      fsep_apply [acbAt_unsplit_part xIm (p := x), acbAt_unsplit_part yIm (p := y)] at hm1
      exact (hk rc st1 vd m1 hrc hwf1 hExt1).1 h1 (fun u v hu hv => hvd u v hu hv trivial)
        (fperm% (hrep (m1 := m1) (fperm% hm1)))
    · fsep_apply! [ArbAt.mono hExt1] at hm1
      fsep_apply [acbAt_unsplit_part xIm (p := x), acbAt_unsplit_part yIm (p := y)] at hm1
      exact (hk rc st1 vd m1 hrc hwf1 hExt1).2 h0 (fperm% (hrep (m1 := m1) (fperm% hm1)))
  have hOneShared : ∀ {Rest : Mem 64 → Prop}, x = y → vx = vy →
      (AcbCtxPtrs ctx pool st scr cap ⋆ ArbSlot dst ⋆ AcbAt st x vx ⋆ Rest ⋆ R) m →
      (∀ {st1 : PoolState} {F : Mem 64 → Prop} {m1 : Mem 64},
        (AcbAt st1 x vx ⋆ Rest ⋆ F) m1 → (AcbBinPre mode st1 r x y vx vy ⋆ F) m1) →
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
        (Arg.var ctx, Arg.var dst,
         Arg.var (if xIm then x + 40#64 else x),
         Arg.var (if yIm then y + 40#64 else y), Arg.var prec, ()) k) m := by
    intro Rest hxy hvxy hsp hrep; subst hxy; subst hvxy
    by_cases heq : xIm = yIm
    · subst heq
      fsep_apply [acbAt_split_part xIm (p := x)] at hsp
      refine wp_call_spec
        ((((hArbMul.of_le Spec.le_or_right).of_le Spec.le_or_right).of_le Spec.le_or_right).of_le
          Spec.le_or_left) ?_
      dsimp only [vals, Arg.val]
      refine ⟨pool, scr, cap, st, _,
        ArbAt st (if xIm then x else x + 40#64) (if xIm then vx.1 else vx.2) ⋆ Rest ⋆ R,
        rfl, hwf, hcap, hpos, hfit, fperm% hsp,
        fun rc st1 vd m1 hrc hwf1 hExt1 => ⟨fun h1 hvd hm1 => ?_, fun h0 hm1 => ?_⟩⟩
      · fsep_apply [ArbAt.mono hExt1, acbAt_unsplit_part xIm (p := x)] at hm1
        exact (hk rc st1 vd m1 hrc hwf1 hExt1).1 h1 (fun u v hu hv => hvd u v hu hv trivial)
          (fperm% (hrep (m1 := m1) (fperm% hm1)))
      · fsep_apply [ArbAt.mono hExt1, acbAt_unsplit_part xIm (p := x)] at hm1
        exact (hk rc st1 vd m1 hrc hwf1 hExt1).2 h0 (fperm% (hrep (m1 := m1) (fperm% hm1)))
    · fsep_apply [acbAt_unpack (p := x)] at hsp
      cases xIm <;> cases yIm
      · exact absurd rfl heq
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine wp_call_spec (hArbMul.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr, cap, st, vx.1, vx.2, Rest ⋆ R, hwf, hcap, hpos, hfit, fperm% hsp,
          fun rc st1 vd m1 hrc hwf1 hExt1 => ⟨fun h1 hvd hm1 => ?_, fun h0 hm1 => ?_⟩⟩
        · fsep_apply [acbAt_pack (p := x)] at hm1
          exact (hk rc st1 vd m1 hrc hwf1 hExt1).1 h1 (fun u v hu hv => hvd u v hu hv trivial)
            (fperm% (hrep (m1 := m1) (fperm% hm1)))
        · fsep_apply [acbAt_pack (p := x)] at hm1
          exact (hk rc st1 vd m1 hrc hwf1 hExt1).2 h0 (fperm% (hrep (m1 := m1) (fperm% hm1)))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine wp_call_spec (hArbMul.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr, cap, st, vx.2, vx.1, Rest ⋆ R, hwf, hcap, hpos, hfit, fperm% hsp,
          fun rc st1 vd m1 hrc hwf1 hExt1 => ⟨fun h1 hvd hm1 => ?_, fun h0 hm1 => ?_⟩⟩
        · fsep_apply [acbAt_pack (p := x)] at hm1
          exact (hk rc st1 vd m1 hrc hwf1 hExt1).1 h1 (fun u v hu hv => hvd u v hu hv trivial)
            (fperm% (hrep (m1 := m1) (fperm% hm1)))
        · fsep_apply [acbAt_pack (p := x)] at hm1
          exact (hk rc st1 vd m1 hrc hwf1 hExt1).2 h0 (fperm% (hrep (m1 := m1) (fperm% hm1)))
      · exact absurd rfl heq
  cases mode with
  | disj =>
    exact hTwoDisj (Rest := AcbSlot r) (fperm% [AcbBinPre] hm) (fun h => fperm% [AcbBinPre] h)
  | inplaceL =>
    cases hwfM
    exact hTwoDisj (Rest := emp) (fperm% [AcbBinPre] hm) (fun h => fperm% [AcbBinPre] h)
  | inplaceR =>
    cases hwfM
    exact hTwoDisj (Rest := emp) (fperm% [AcbBinPre] hm) (fun h => fperm% [AcbBinPre] h)
  | eqArgs =>
    obtain ⟨hxy, hvxy⟩ := hwfM
    exact hOneShared (Rest := AcbSlot r) hxy hvxy (fperm% [AcbBinPre] hm)
      (fun h => fperm% [AcbBinPre] h)
  | sq =>
    obtain ⟨hrx, hry, hvxy⟩ := hwfM
    exact hOneShared (Rest := emp) (hrx.symm.trans hry) hvxy
      (by subst hrx; exact fperm% [AcbBinPre] hm)
      (fun h => by subst hrx; exact fperm% [AcbBinPre] h)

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
    fsep_apply [acbSlot_unpack (p := res), acbAt_unpack (p := z)] at hm
    refine wp_call_spec (hOp.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr, cap, st, vz.1, ArbSlot (res + 40#64) ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R,
      hwf, hcap, hpos, hfit, fperm% hm, fun rc st1 vr1 m1 hrc hwf1 hExt1 =>
      ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · fsep_apply [ArbAt.mono (p := z + 40#64) hExt1, acbAt_pack (p := z)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1 (fperm% [AcbUnRest] hm1)
    · fsep_apply [ArbAt.mono (p := z + 40#64) hExt1, acbAt_pack (p := z),
        acbSlot_pack (p := res)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0 (fperm% [AcbUnFail, AcbUnRest] hm1)
  | inplace =>
    cases hwfM; dsimp only [AcbUnPre] at hm
    fsep_apply [acbAt_unpack (p := res)] at hm
    refine wp_call_spec (hOp.of_le Spec.le_or_right) ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr, cap, st, vz.1, ArbAt st (res + 40#64) vz.2 ⋆ R, rfl,
      hwf, hcap, hpos, hfit, fperm% hm, fun rc st1 vr1 m1 hrc hwf1 hExt1 =>
      ⟨fun h1v hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · fsep_apply [arbAt_to_slot_sep (p := res + 40#64)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).1 h1v hvr1 (fperm% [AcbUnRest] hm1)
    · fsep_apply [arbAt_to_slot_sep (p := res + 40#64), acbSlot_pack (p := res)] at hm1
      exact (hk rc st1 vr1 m1 hrc hwf1 hExt1).2 h0 (fperm% [AcbUnFail, AcbUnRest] hm1)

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
        (fperm% [AcbBinPre] hm) fun rc st' vr m' hrc hwf' hExt' =>
        ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
          (fperm% [AcbBinPost, AcbBinRest] hm'),
         fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
          (fperm% [AcbBinFail, AcbBinRest] hm')⟩)
    (Spec.impl_or (fun ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X
        ⟨pool, scr, cap, st, vx, vy, R, hrx, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
        hcore .inplaceL ctx pool scr res x y prec cap st vx vy R m Q X hrx hwf hcap hpos hfit
          (fperm% [AcbBinPre] hm) fun rc st' vr m' hrc hwf' hExt' =>
          ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
            (fperm% [AcbBinPost, AcbBinRest] hm'),
           fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
            (fperm% [AcbBinFail, AcbBinRest] hm')⟩)
      (Spec.impl_or (fun ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X
          ⟨pool, scr, cap, st, vx, vy, R, hry, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
          hcore .inplaceR ctx pool scr res x y prec cap st vx vy R m Q X hry hwf hcap hpos hfit
            (fperm% [AcbBinPre] hm) fun rc st' vr m' hrc hwf' hExt' =>
            ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
              (fperm% [AcbBinPost, AcbBinRest] hm'),
             fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
              (fperm% [AcbBinFail, AcbBinRest] hm')⟩)
        (Spec.impl_or (fun ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X
            ⟨pool, scr, cap, st, vx, R, hxy, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
            hcore .eqArgs ctx pool scr res x y prec cap st vx vx R m Q X ⟨hxy, rfl⟩ hwf hcap hpos
              hfit (fperm% [AcbBinPre] hm)
              fun rc st' vr m' hrc hwf' hExt' =>
              ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
                (fperm% [AcbBinPost, AcbBinRest] hm'),
               fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
                (fperm% [AcbBinFail, AcbBinRest] hm')⟩)
          (fun ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X
            ⟨pool, scr, cap, st, vx, R, hrx, hry, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
            hcore .sq ctx pool scr res x y prec cap st vx vx R m Q X ⟨hrx, hry, rfl⟩ hwf hcap hpos
              hfit (fperm% [AcbBinPre] hm)
              fun rc st' vr m' hrc hwf' hExt' =>
              ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
                (fperm% [AcbBinPost, AcbBinRest] hm'),
               fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
                (fperm% [AcbBinFail, AcbBinRest] hm')⟩))))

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
        (fperm% [AcbUnPre] hm) fun rc st' vr m' hrc hwf' hExt' =>
        ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
          (fperm% [AcbUnPost, AcbUnRest] hm'),
         fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
          (fperm% [AcbUnFail, AcbUnRest] hm')⟩)
    (fun ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X
      ⟨pool, scr, cap, st, vz, R, hrz, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
      hcore .inplace ctx pool scr res z prec cap st vz R m Q X hrz hwf hcap hpos hfit
        (fperm% [AcbUnPre] hm) fun rc st' vr m' hrc hwf' hExt' =>
        ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
          (fperm% [AcbUnPost, AcbUnRest] hm'),
         fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
          (fperm% [AcbUnFail, AcbUnRest] hm')⟩)

end

end LeanQbe.T.Examples.Flint.Proofs
