/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalDivWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfAttr
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Total Multi-Limb GCD & Homogeneous Reduction WP Proofs
  (`BRep/Proofs/PolyBoolTotalReduceWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) **TOTAL CORRECTNESS** WP proofs for:
1. `brep_pbt_bi_gcd_u64_wp` (`8a`): exact 64-bit Euclidean GCD.
2. `brep_pbt_bi_gcd_wp` (`8g`): zero-iteration-cap total multi-limb Euclidean GCD with `u64` fast
   path (`hasRoom → rc = 1#64`, `st'.len ≤ st.len + pbtGcdArenaBound a.len b.len`).
3. `brep_pbt_reduce_hom_pt_wp` (`8h`): total in-place homogeneous GCD reduction
   (`rc = 6#64 ↔ ¬ valid`, `valid → hasRoom → rc = 1#64`,
    `res.toHomPt3 st'.limbs = pbtReduceHomPt (pt.toHomPt3 st.limbs)`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Helper Lemmas for GCD & Homogeneous Point Reduction -/

private structure PbtRedHide (P : Prop) : Prop where
  val : P

private theorem pbt_red_hide {P : Prop} (h : P) : PbtRedHide P := ⟨h⟩
private theorem pbt_red_unhide {P : Prop} (h : PbtRedHide P) : P := h.val

private theorem pbt_numSlot_store_steps {p : BitVec 64} (n : PbtNumModel)
    (hoff : n.off < 2 ^ 64) (hlen : n.len < 2 ^ 64)
    (hneg : n.neg < 2 ^ 64) (hpad : n.pad < 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (PbtNumSlot p ⋆ F) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 n.off)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 n.len)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 n.neg)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 n.pad)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (∃ Q1 : Mem 64 → Prop, (Q1 ⋆ F) m1) ∧
    (∃ Q2 : Mem 64 → Prop, (Q2 ⋆ F) m2) ∧
    (∃ Q3 : Mem 64 → Prop, (Q3 ⋆ F) m3) ∧
    (PbtNumAt p n ⋆ F) m4 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hws, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [array64_four_eq_pbt] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) ⋆ F) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofNat 64 n.off) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofNat 64 n.len)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofNat 64 n.neg)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofNat 64 n.pad)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    have hmA : (array64 p [BitVec.ofNat 64 n.off, BitVec.ofNat 64 n.len,
        BitVec.ofNat 64 n.neg, BitVec.ofNat 64 n.pad] ⋆ F)
        (storeMem (storeMem (storeMem (storeMem m i64 p (BitVec.ofNat 64 n.off))
          i64 (p + 8#64) (BitVec.ofNat 64 n.len))
          i64 (p + 16#64) (BitVec.ofNat 64 n.neg))
          i64 (p + 24#64) (BitVec.ofNat 64 n.pad)) := by
      rw [array64_four_eq_pbt]; exact fperm% m4
    obtain ⟨mA, mB, hu4, hdj4, hA4, hB4⟩ := sep_iff.mp hmA
    exact ⟨ok0, ok1, ok2, ok3, ⟨_, fperm% m1⟩, ⟨_, fperm% m2⟩, ⟨_, fperm% m3⟩,
      sep_iff.mpr ⟨mA, mB, hu4, hdj4, ⟨hoff, hlen, hneg, hpad, hA4⟩, hB4⟩⟩

private theorem pbt_numVal_nonneg_eq {limbs : List Nat} {n : PbtNumModel}
    (hNeg : n.neg = 0) : pbtNumVal limbs n = (pbtLimbsVal (pbtNumSlice limbs n) : Int) := by
  unfold pbtNumVal; simp [hNeg]

private theorem pbt_gcd_num_nonneg {st : PbtArenaState} {n : PbtNumModel}
    (h : PbtNumInArena st n) : PbtNumInArena st ⟨n.off, n.len, 0, 0⟩ :=
  ⟨h.1, pbtNumWf_mk h.2.1 h.2.2.1 (by omega) (fun _ => rfl) h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩

private theorem pbt_gcd_two_limbs_val {limbs : List Nat} {n : PbtNumModel}
    (hWf : PbtNumWf limbs n) (hPos : 0 < n.len) (hLe2 : n.len ≤ 2) :
    (n.len = 1 → pbtLimbsVal (pbtNumSlice limbs n) =
      limbs[n.off]'(by have := hWf.1; have := hWf.2.1; omega)) ∧
    ((h2 : n.len = 2) →
      let lo := limbs[n.off]'(by have := hWf.1; have := hWf.2.1; omega)
      let hi := limbs[n.off + 1]'(by have := hWf.1; have := hWf.2.1; omega)
      (BitVec.ofNat 64 lo ||| (BitVec.ofNat 64 hi <<< 32#64)).toNat =
        pbtLimbsVal (pbtNumSlice limbs n)) := by
  have hL1 := hWf.1; have hL2 := hWf.2.1
  constructor
  · intro h1
    have hSl : pbtNumSlice limbs n = [limbs[n.off]'(by omega)] := by
      apply List.ext_getElem (by rw [pbtNumSlice_length hL1 hL2, h1]; rfl)
      intro k hk1 _
      have hk0 : k = 0 := by rw [pbtNumSlice_length hL1 hL2, h1] at hk1; omega
      subst hk0; simp [pbtNumSlice]
    rw [hSl]; simp [pbtLimbsVal]
  · intro h2
    have hSl : pbtNumSlice limbs n =
        [limbs[n.off]'(by omega), limbs[n.off + 1]'(by omega)] := by
      apply List.ext_getElem (by rw [pbtNumSlice_length hL1 hL2, h2]; rfl)
      intro k hk1 _
      have hk01 : k = 0 ∨ k = 1 := by rw [pbtNumSlice_length hL1 hL2, h2] at hk1; omega
      rcases hk01 with rfl | rfl <;> simp [pbtNumSlice]
    have hLoLt : limbs[n.off]'(by omega) < 2 ^ 32 := by
      have := hWf.2.2.2.2.1 0 (by omega)
      rw [Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some] at this; unfold pbtLimbBase at this; exact this
    have hHiLt : limbs[n.off + 1]'(by omega) < 2 ^ 32 := by
      have := hWf.2.2.2.2.1 1 (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some] at this; unfold pbtLimbBase at this; exact this
    have hSh : (BitVec.ofNat 64 (limbs[n.off + 1]'(by omega)) <<< 32#64).toNat =
        limbs[n.off + 1]'(by omega) * 2 ^ 32 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, bv64_ofNat_toNat_pbt (by omega),
        show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega)]
    dsimp only
    rw [BitVec.toNat_or, bv64_ofNat_toNat_pbt (by omega), hSh,
      LeanQbe.T.FC.Wnf.nat_or_eq_add_of_lt_mod (k := 32) hLoLt (Nat.mul_mod_left _ _), hSl]
    simp [pbtLimbsVal, pbtLimbBase]; omega

private theorem pbt_gcd_u64_bits {gBv : BitVec 64} :
    (gBv >>> (32 : Nat)).toNat = gBv.toNat / 2 ^ 32 ∧
    (gBv &&& (0xFFFFFFFF : BitVec 64)) = BitVec.ofNat 64 (gBv.toNat % 2 ^ 32) ∧
    (gBv >>> (32 : Nat)) = BitVec.ofNat 64 (gBv.toNat / 2 ^ 32) := by
  have h1 : (gBv >>> (32 : Nat)).toNat = gBv.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨h1, BitVec.eq_of_toNat_eq (by
    change (gBv &&& 0xFFFFFFFF#64).toNat = _
    rw [bv64_mask32_toNat,
      bv64_ofNat_toNat_pbt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    rfl), BitVec.eq_of_toNat_eq (by
    rw [h1, bv64_ofNat_toNat_pbt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) gBv.isLt)])⟩

private theorem pbt_gcd_close_err {arenaPtr limbsPtr tmpPtr outGPtr : BitVec 64}
    {st' : PbtArenaState} {u v : PbtNumModel} {R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR)
    (hm : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           PbtNumAt tmpPtr u ⋆ PbtNumAt (tmpPtr + 32#64) v ⋆
           PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆
           PbtNumSlot outGPtr ⋆ Eq mR) m) :
    (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ PbtNumSlot outGPtr ⋆ R) m := by
  have h1 := pbtNumAt_to_slot_sep (fperm% hm : (PbtNumAt tmpPtr u ⋆ _) m)
  have h2 := pbtNumAt_to_slot_sep (fperm% h1 : (PbtNumAt (tmpPtr + 32#64) v ⋆ _) m)
  have h3 := pbt_arenaPrefix4_close (R := PbtNumSlot outGPtr ⋆ Eq mR) (fperm% h2)
  exact fperm% (sep_eq_to_pred_pbt hRm (fperm% h3 : (_ ⋆ Eq mR) m))

private theorem pbt_gcd_close_ok {arenaPtr limbsPtr tmpPtr outGPtr : BitVec 64}
    {st' : PbtArenaState} {u v g : PbtNumModel} {R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR)
    (hm : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           PbtNumAt tmpPtr u ⋆ PbtNumAt (tmpPtr + 32#64) v ⋆
           PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆
           PbtNumAt outGPtr g ⋆ Eq mR) m) :
    (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ PbtNumAt outGPtr g ⋆ R) m := by
  have h1 := pbtNumAt_to_slot_sep (fperm% hm : (PbtNumAt tmpPtr u ⋆ _) m)
  have h2 := pbtNumAt_to_slot_sep (fperm% h1 : (PbtNumAt (tmpPtr + 32#64) v ⋆ _) m)
  have h3 := pbt_arenaPrefix4_close (R := PbtNumAt outGPtr g ⋆ Eq mR) (fperm% h2)
  exact fperm% (sep_eq_to_pred_pbt hRm (fperm% h3 : (_ ⋆ Eq mR) m))

private theorem pbt_gcd_store_u64_1_mem {arenaPtr limbsPtr tmpPtr outGPtr : BitVec 64}
    {st' : PbtArenaState} {u v : PbtNumModel} {gVal : Nat} {R : Mem 64 → Prop} {mR ml : Mem 64}
    (hRm : R mR) (hWf' : st'.Wf) (hFit : 1 ≤ st'.cap - st'.len)
    (hGPos : 0 < gVal) (hGLt32 : gVal < 2 ^ 32)
    (hm : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st'.len, BitVec.ofNat 64 st'.cap, tmpPtr] ⋆
           PbtU64ArrayAt limbsPtr st'.limbs ⋆ PbtNumAt tmpPtr u ⋆ PbtNumAt (tmpPtr + 32#64) v ⋆
           PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆
           PbtNumSlot outGPtr ⋆ Eq mR) ml) :
    let st1 : PbtArenaState := ⟨st'.limbs.set st'.len gVal, st'.len + 1, st'.cap⟩
    let rg : PbtNumModel := ⟨st'.len, 1, 0, 0⟩
    let m1 := storeMem ml i64 (limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64))
      (BitVec.ofNat 64 gVal)
    let m2 := storeMem m1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st'.len + 1))
    let m3 := storeMem m2 i64 outGPtr (BitVec.ofNat 64 st'.len)
    let m4 := storeMem m3 i64 (outGPtr + 8#64) 1#64
    let m5 := storeMem m4 i64 (outGPtr + 16#64) 0#64
    let m6 := storeMem m5 i64 (outGPtr + 24#64) 0#64
    st1.Wf ∧ st'.Extends st1 ∧ PbtNumInArena st1 rg ∧
    pbtLimbsVal (pbtNumSlice st1.limbs rg) = gVal ∧
    storeOk ml i64 (limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (arenaPtr + 8#64) ∧ storeOk m2 i64 outGPtr ∧
    storeOk m3 i64 (outGPtr + 8#64) ∧ storeOk m4 i64 (outGPtr + 16#64) ∧
    storeOk m5 i64 (outGPtr + 24#64) ∧
    (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 4 ⋆ PbtNumAt outGPtr rg ⋆ R) m6 := by
  have hLen := hWf'.1; have hCap := hWf'.2.1; have hLLen := hWf'.2.2.1; have hBd := hWf'.2.2.2
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl; have hBaseV : pbtLimbBase = 0x100000000 := rfl
  have hStLen64 := bv64_ofNat_toNat_pbt (n := st'.len) (by omega)
  let st1 : PbtArenaState := ⟨st'.limbs.set st'.len gVal, st'.len + 1, st'.cap⟩
  let rg : PbtNumModel := ⟨st'.len, 1, 0, 0⟩
  have hWf1 : st1.Wf := ⟨by dsimp [st1]; omega, hCap, by simp [st1, hLLen], fun i hi => by
    dsimp [st1] at hi ⊢; by_cases hlt : i < st'.len
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
        Option.getD_some, List.getElem_set_ne (by omega)]
      have := hBd i hlt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some] at this
    · have hiE : i = st'.len := by omega
      subst hiE; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
        Option.getD_some, List.getElem_set_self]; omega⟩
  have hExt1 : st'.Extends st1 := ⟨rfl, by dsimp [st1]; omega, fun i hi => by
    dsimp [st1]; rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hLLen]; omega), Option.getD_some,
      List.getElem_set_ne (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]⟩
  have hInG1 : PbtNumInArena st1 rg := ⟨by dsimp [st1, rg]; omega, pbtNumWf_mk
    (by simp [st1, hLLen]; omega) (by simp [st1, hLLen]; omega) (by omega) (fun h => by omega)
    (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; dsimp [st1, rg]; rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hLLen]; omega), Option.getD_some, List.getElem_set_self]
      omega)
    (fun _ => by
      dsimp [st1, rg]; rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hLLen]; omega), Option.getD_some, List.getElem_set_self]
      exact hGPos)⟩
  have hVal1 : pbtLimbsVal (pbtNumSlice st1.limbs rg) = gVal := by
    have h1 : pbtNumSlice st1.limbs rg = [gVal] := by
      apply List.ext_getElem (by simp [pbtNumSlice, rg, st1, hLLen]; omega)
      intro k hk1 _; have hk0 : k = 0 := by simp [pbtNumSlice, rg, st1, hLLen] at hk1; omega
      subst hk0; simp [pbtNumSlice, rg, st1]
    rw [h1]; simp [pbtLimbsVal]
  obtain ⟨okL0, hm1⟩ := pbtU64ArrayAt_store gVal (by omega) (i := st'.len) (by omega)
    (fperm% hm : (PbtU64ArrayAt limbsPtr st'.limbs ⋆ _) ml)
  rw [show limbsPtr + BitVec.ofNat 64 (8 * st'.len) =
    limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64)
      by rw [bv64_mul8_pbt, hStLen64]] at okL0 hm1
  obtain ⟨okLen, hm2⟩ := pbt_arenaLimbsAt_store_len
    (st := ⟨st'.limbs.set st'.len gVal, st'.len, st'.cap⟩)
    (st'.len + 1) hWf1 (fperm% hm1)
  obtain ⟨og0, og1, og2, og3, hm6⟩ := pbtNumSlot_store rg
    (by dsimp [rg]; omega) (by dsimp [rg]; omega)
    (by dsimp [rg]; omega) (by dsimp [rg]; omega) (fperm% hm2 : (PbtNumSlot outGPtr ⋆ _) _)
  exact ⟨hWf1, hExt1, hInG1, hVal1, okL0, okLen, og0, og1, og2, og3,
    pbt_gcd_close_ok hRm (fperm% hm6)⟩

private theorem pbt_gcd_store_u64_2_mem {arenaPtr limbsPtr tmpPtr outGPtr : BitVec 64}
    {st' : PbtArenaState} {u v : PbtNumModel} {gVal : Nat} {R : Mem 64 → Prop} {mR ml : Mem 64}
    (hRm : R mR) (hWf' : st'.Wf) (hFit : 2 ≤ st'.cap - st'.len)
    (hHiPos : 0 < gVal / 2 ^ 32) (hGLt64 : gVal < 2 ^ 64)
    (hm : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st'.len, BitVec.ofNat 64 st'.cap, tmpPtr] ⋆
           PbtU64ArrayAt limbsPtr st'.limbs ⋆ PbtNumAt tmpPtr u ⋆ PbtNumAt (tmpPtr + 32#64) v ⋆
           PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆
           PbtNumSlot outGPtr ⋆ Eq mR) ml) :
    let lo := gVal % 2 ^ 32
    let hi := gVal / 2 ^ 32
    let st2 : PbtArenaState :=
      ⟨(st'.limbs.set st'.len lo).set (st'.len + 1) hi, st'.len + 2, st'.cap⟩
    let rg : PbtNumModel := ⟨st'.len, 2, 0, 0⟩
    let m1 := storeMem ml i64
      (limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64)) (BitVec.ofNat 64 lo)
    let m1' := storeMem m1 i64 (limbsPtr + (BitVec.ofNat 64 st'.len + 1#64) * (8 : BitVec 64))
      (BitVec.ofNat 64 hi)
    let m2 := storeMem m1' i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st'.len + 2))
    let m3 := storeMem m2 i64 outGPtr (BitVec.ofNat 64 st'.len)
    let m4 := storeMem m3 i64 (outGPtr + 8#64) 2#64
    let m5 := storeMem m4 i64 (outGPtr + 16#64) 0#64
    let m6 := storeMem m5 i64 (outGPtr + 24#64) 0#64
    st2.Wf ∧ st'.Extends st2 ∧ PbtNumInArena st2 rg ∧
    pbtLimbsVal (pbtNumSlice st2.limbs rg) = gVal ∧
    storeOk ml i64 (limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (limbsPtr + (BitVec.ofNat 64 st'.len + 1#64) * (8 : BitVec 64)) ∧
    storeOk m1' i64 (arenaPtr + 8#64) ∧ storeOk m2 i64 outGPtr ∧
    storeOk m3 i64 (outGPtr + 8#64) ∧ storeOk m4 i64 (outGPtr + 16#64) ∧
    storeOk m5 i64 (outGPtr + 24#64) ∧
    (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st2 4 ⋆ PbtNumAt outGPtr rg ⋆ R) m6 := by
  have hLen := hWf'.1; have hCap := hWf'.2.1; have hLLen := hWf'.2.2.1; have hBd := hWf'.2.2.2
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl; have hBaseV : pbtLimbBase = 0x100000000 := rfl
  have hStLen64 := bv64_ofNat_toNat_pbt (n := st'.len) (by omega)
  let lo := gVal % 2 ^ 32; let hi := gVal / 2 ^ 32
  have hLoLt : lo < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hHiLt : hi < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
  let l2 := (st'.limbs.set st'.len lo).set (st'.len + 1) hi
  let st2 : PbtArenaState := ⟨l2, st'.len + 2, st'.cap⟩
  let rg : PbtNumModel := ⟨st'.len, 2, 0, 0⟩
  have hWf2 : st2.Wf := ⟨by dsimp [st2]; omega, hCap, by simp [st2, l2, hLLen], fun i hi' => by
    dsimp [st2, l2] at hi' ⊢
    by_cases h1 : i = st'.len + 1
    · subst h1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
        Option.getD_some, List.getElem_set_self]; omega
    · by_cases h0 : i = st'.len
      · subst h0; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
          Option.getD_some, List.getElem_set_ne (by omega), List.getElem_set_self]; omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
          Option.getD_some, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        have := hBd i (by omega)
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some] at this⟩
  have hExt2 : st'.Extends st2 := ⟨rfl, by dsimp [st2]; omega, fun i hi' => by
    dsimp [st2, l2]; rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hLLen]; omega), Option.getD_some,
      List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]⟩
  have hInG2 : PbtNumInArena st2 rg := ⟨by dsimp [st2, rg]; omega, pbtNumWf_mk
    (by simp [st2, l2, hLLen]; omega) (by simp [st2, l2, hLLen]; omega) (by omega)
    (fun h => by omega)
    (fun k hk => by
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · dsimp [st2, l2, rg]; rw [Nat.add_zero, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hLLen]; omega), Option.getD_some,
          List.getElem_set_ne (by omega), List.getElem_set_self]; omega
      · dsimp [st2, l2, rg]; rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hLLen]; omega), Option.getD_some,
          List.getElem_set_self]; omega)
    (fun _ => by
      dsimp [st2, l2, rg]; rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hLLen]; omega),
        Option.getD_some, List.getElem_set_self]; exact hHiPos)⟩
  have hVal2 : pbtLimbsVal (pbtNumSlice st2.limbs rg) = gVal := by
    have h1 : pbtNumSlice st2.limbs rg = [lo, hi] := by
      apply List.ext_getElem (by simp [pbtNumSlice, rg, st2, l2, hLLen]; omega)
      intro k hk1 _
      have hk01 : k = 0 ∨ k = 1 := by simp [pbtNumSlice, rg, st2, l2, hLLen] at hk1; omega
      rcases hk01 with rfl | rfl
      · simp [pbtNumSlice, rg, st2, l2, List.getElem_set_ne (by omega : st'.len + 1 ≠ st'.len)]
      · simp [pbtNumSlice, rg, st2, l2]
    rw [h1]; simp [pbtLimbsVal, pbtLimbBase, lo, hi]; omega
  obtain ⟨okL0, hm1⟩ := pbtU64ArrayAt_store lo (by omega) (i := st'.len) (by omega)
    (fperm% hm : (PbtU64ArrayAt limbsPtr st'.limbs ⋆ _) ml)
  rw [show limbsPtr + BitVec.ofNat 64 (8 * st'.len) =
    limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64)
      by rw [bv64_mul8_pbt, hStLen64]] at okL0 hm1
  obtain ⟨okL1, hm1'⟩ := pbtU64ArrayAt_store hi (by omega) (i := st'.len + 1) (by simp; omega)
    (fperm% hm1 : (PbtU64ArrayAt limbsPtr _ ⋆ _) _)
  have hAddr1 : limbsPtr + BitVec.ofNat 64 (8 * (st'.len + 1)) =
      limbsPtr + (BitVec.ofNat 64 st'.len + 1#64) * (8 : BitVec 64) := by
    rw [bv64_mul8_pbt, bv64_add1_toNat_pbt (by omega), hStLen64]
  rw [hAddr1] at okL1 hm1'
  obtain ⟨okLen, hm2⟩ := pbt_arenaLimbsAt_store_len (st := ⟨l2, st'.len, st'.cap⟩)
    (st'.len + 2) hWf2 (fperm% hm1')
  obtain ⟨og0, og1, og2, og3, hm6⟩ := pbtNumSlot_store rg
    (by dsimp [rg]; omega) (by dsimp [rg]; omega)
    (by dsimp [rg]; omega) (by dsimp [rg]; omega) (fperm% hm2 : (PbtNumSlot outGPtr ⋆ _) _)
  exact ⟨hWf2, hExt2, hInG2, hVal2, okL0, okL1, okLen, og0, og1, og2, og3,
    pbt_gcd_close_ok hRm (fperm% hm6)⟩

private theorem pbt_gcd_swap_prep {arenaPtr limbsPtr tmpPtr outGPtr : BitVec 64}
    {st2 : PbtArenaState} {u v q2 r2 : PbtNumModel} {mR m2 : Mem 64}
    (hm1 : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st2 ⋆
            PbtNumAt tmpPtr u ⋆ PbtNumAt (tmpPtr + 32#64) v ⋆
            PbtNumAt (tmpPtr + 64#64) q2 ⋆ PbtNumAt (tmpPtr + 96#64) r2 ⋆
            PbtNumSlot outGPtr ⋆ Eq mR) m2) :
    let vn : PbtNumModel := ⟨v.off, v.len, 0, 0⟩
    let rn : PbtNumModel := ⟨r2.off, r2.len, 0, 0⟩
    let m1 := storeMem m2 i64 tmpPtr (BitVec.ofNat 64 v.off)
    let m2' := storeMem m1 i64 (tmpPtr + 8#64) (BitVec.ofNat 64 v.len)
    let m3 := storeMem m2' i64 (tmpPtr + 16#64) 0#64
    let m4 := storeMem m3 i64 (tmpPtr + 24#64) 0#64
    let m5 := storeMem m4 i64 (tmpPtr + 32#64) (BitVec.ofNat 64 r2.off)
    let m6 := storeMem m5 i64 (tmpPtr + 32#64 + 8#64) (BitVec.ofNat 64 r2.len)
    let m7 := storeMem m6 i64 (tmpPtr + 32#64 + 16#64) 0#64
    let m8 := storeMem m7 i64 (tmpPtr + 32#64 + 24#64) 0#64
    loadVal m2 i64 (tmpPtr + 32#64) = some (BitVec.ofNat 64 v.off) ∧
    storeOk m2 i64 tmpPtr ∧
    loadVal m1 i64 (tmpPtr + 32#64 + 8#64) = some (BitVec.ofNat 64 v.len) ∧
    storeOk m1 i64 (tmpPtr + 8#64) ∧ storeOk m2' i64 (tmpPtr + 16#64) ∧
    storeOk m3 i64 (tmpPtr + 24#64) ∧
    loadVal m4 i64 (tmpPtr + 96#64) = some (BitVec.ofNat 64 r2.off) ∧
    storeOk m4 i64 (tmpPtr + 32#64) ∧
    loadVal m5 i64 (tmpPtr + 96#64 + 8#64) = some (BitVec.ofNat 64 r2.len) ∧
    storeOk m5 i64 (tmpPtr + 32#64 + 8#64) ∧ storeOk m6 i64 (tmpPtr + 32#64 + 16#64) ∧
    storeOk m7 i64 (tmpPtr + 32#64 + 24#64) ∧
    (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st2 ⋆
     PbtNumAt tmpPtr vn ⋆ PbtNumAt (tmpPtr + 32#64) rn ⋆
     PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆
     PbtNumSlot outGPtr ⋆ Eq mR) m8 := by
  have hVRo := pbtNumAt_to_ro (fperm% hm1 : (PbtNumAt (tmpPtr + 32#64) v ⋆ _) m2)
  have hRRo := pbtNumAt_to_ro (fperm% hm1 : (PbtNumAt (tmpPtr + 96#64) r2 ⋆ _) m2)
  have hS0 := pbtNumAt_to_slot_sep (fperm% hm1 : (PbtNumAt tmpPtr u ⋆ _) m2)
  let vn : PbtNumModel := ⟨v.off, v.len, 0, 0⟩
  let rn : PbtNumModel := ⟨r2.off, r2.len, 0, 0⟩
  obtain ⟨ou0, ou1, ou2, ou3, ⟨_, hMu1⟩, _, _, hmU⟩ := pbt_numSlot_store_steps vn
    hVRo.1 hVRo.2.1 (by dsimp [vn]; omega) (by dsimp [vn]; omega)
    (fperm% hS0 : (PbtNumSlot tmpPtr ⋆ _) m2)
  have hLV1 := (pbtNumAt_to_ro (fperm% hMu1 : (PbtNumAt (tmpPtr + 32#64) v ⋆ _) _)).2.2.2.2.2.1
  have hLR0 := (pbtNumAt_to_ro (fperm% hmU : (PbtNumAt (tmpPtr + 96#64) r2 ⋆ _) _)).2.2.2.2.1
  have hS1 := pbtNumAt_to_slot_sep (fperm% hmU : (PbtNumAt (tmpPtr + 32#64) v ⋆ _) _)
  obtain ⟨ov0, ov1, ov2, ov3, ⟨_, hMv1⟩, _, _, hmV⟩ := pbt_numSlot_store_steps rn
    hRRo.1 hRRo.2.1 (by dsimp [rn]; omega) (by dsimp [rn]; omega)
    (fperm% hS1 : (PbtNumSlot (tmpPtr + 32#64) ⋆ _) _)
  have hLR1 := (pbtNumAt_to_ro (fperm% hMv1 : (PbtNumAt (tmpPtr + 96#64) r2 ⋆ _) _)).2.2.2.2.2.1
  have hS2 := pbtNumAt_to_slot_sep (fperm% hmV : (PbtNumAt (tmpPtr + 64#64) q2 ⋆ _) _)
  have hS3 := pbtNumAt_to_slot_sep (fperm% hS2 : (PbtNumAt (tmpPtr + 96#64) r2 ⋆ _) _)
  exact ⟨hVRo.2.2.2.2.1, ou0, hLV1, ou1, ou2, ou3, hLR0, ov0, hLR1, ov1, ov2, ov3, fperm% hS3⟩

/-! ## 2. `brep_pbt_bi_gcd_u64_wp` (`8a`) -/

public theorem brep_pbt_bi_gcd_u64_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtBiGcdU64Spec xs m Q X →
      Func.wp Γ brep_pbt_bi_gcd_u64.body xs m Q X := by
  dsimp [brep_pbt_bi_gcd_u64]
  rintro ⟨aBv, bBv, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_pbt_bi_gcd_u64_body
  floop_inv
    (inv := fun (a, b, ()) ml =>
      ml = m ∧ Nat.gcd a.toNat b.toNat = Nat.gcd aBv.toNat bBv.toNat)
    (μ := fun (_, b, ()) => b.toNat)
  · fjump; exact ⟨rfl, rfl⟩
  · rename_i ih hEqG
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hbNe : b ≠ 0#64 := by assumption
        have hbPos : 0 < b.toNat := Nat.pos_of_ne_zero fun h0 => hbNe (BitVec.eq_of_toNat_eq h0)
        rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hbPos
      · ftactic =>
        have hbNe : b ≠ 0#64 := by assumption
        have hbPos : 0 < b.toNat := Nat.pos_of_ne_zero fun h0 => hbNe (BitVec.eq_of_toNat_eq h0)
        refine ⟨rfl, ?_⟩
        rw [BitVec.toNat_umod, Nat.gcd_comm b.toNat (a.toNat % b.toNat),
          ← Nat.gcd_rec b.toNat a.toNat, Nat.gcd_comm, hEqG]
      · ftactic =>
        have hb0 : b = 0#64 := by assumption
        have hb0Nat : b.toNat = 0 := by rw [hb0]; rfl
        rw [hb0Nat, Nat.gcd_zero_right] at hEqG
        have hEqA : a = BitVec.ofNat 64 (Nat.gcd aBv.toNat bBv.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [← hEqG, bv64_ofNat_toNat_pbt a.isLt]
        rw [hEqA]; exact hQ

/-! ## 3. `brep_pbt_bi_gcd_wp` (`8g`, ZERO Artificial Cap — 100% TOTAL!) -/

private theorem pbt_gcd_step_drop_room {u v r2 : PbtNumModel} {st st' st2 : PbtArenaState}
    {aLen bLen maxL n va0 vb0 : Nat}
    (huPos : 0 < pbtLimbsVal (pbtNumSlice st'.limbs u))
    (hvPos : 0 < pbtLimbsVal (pbtNumSlice st'.limbs v))
    (hStepsLe : pbtGcdStepsBound (pbtLimbsVal (pbtNumSlice st'.limbs u))
      (pbtLimbsVal (pbtNumSlice st'.limbs v)) ≤ n)
    (hnPos : 0 < n) (huMax : u.len ≤ maxL) (hvMax : v.len ≤ maxL)
    (hRoomInv : st'.len + n * (2 * maxL + 1) + 2 ≤ st.len + pbtGcdArenaBound aLen bLen)
    (hSt2Le : st2.len ≤ st'.len + pbtDivArenaBound u.len v.len)
    (hV2Sl : pbtLimbsVal (pbtNumSlice st2.limbs ⟨v.off, v.len, 0, 0⟩) =
      pbtLimbsVal (pbtNumSlice st'.limbs v))
    (hR2Mod : pbtLimbsVal (pbtNumSlice st2.limbs r2) =
      pbtLimbsVal (pbtNumSlice st'.limbs u) % pbtLimbsVal (pbtNumSlice st'.limbs v))
    (hGcdEq : Nat.gcd (pbtLimbsVal (pbtNumSlice st'.limbs u))
      (pbtLimbsVal (pbtNumSlice st'.limbs v)) = Nat.gcd va0 vb0) :
    pbtGcdStepsBound (pbtLimbsVal (pbtNumSlice st2.limbs ⟨v.off, v.len, 0, 0⟩))
      (pbtLimbsVal (pbtNumSlice st2.limbs ⟨r2.off, r2.len, 0, 0⟩)) ≤ n - 1 ∧
    st2.len + (n - 1) * (2 * maxL + 1) + 2 ≤ st.len + pbtGcdArenaBound aLen bLen ∧
    Nat.gcd (pbtLimbsVal (pbtNumSlice st2.limbs ⟨v.off, v.len, 0, 0⟩))
      (pbtLimbsVal (pbtNumSlice st2.limbs ⟨r2.off, r2.len, 0, 0⟩)) = Nat.gcd va0 vb0 := by
  have hDrop : pbtGcdStepsBound (pbtLimbsVal (pbtNumSlice st2.limbs ⟨v.off, v.len, 0, 0⟩))
      (pbtLimbsVal (pbtNumSlice st2.limbs ⟨r2.off, r2.len, 0, 0⟩)) ≤ n - 1 := by
    change pbtGcdStepsBound (pbtLimbsVal (pbtNumSlice st2.limbs ⟨v.off, v.len, 0, 0⟩))
      (pbtLimbsVal (pbtNumSlice st2.limbs r2)) ≤ n - 1
    rw [hV2Sl, hR2Mod]
    by_cases hmod0 : pbtLimbsVal (pbtNumSlice st'.limbs u) %
        pbtLimbsVal (pbtNumSlice st'.limbs v) = 0
    · rw [hmod0]; unfold pbtGcdStepsBound; simp
    · by_cases hlt : pbtLimbsVal (pbtNumSlice st'.limbs u) <
          pbtLimbsVal (pbtNumSlice st'.limbs v)
      · rw [Nat.mod_eq_of_lt hlt]
        have := pbtGcdStepsBound_swap huPos hlt; omega
      · have := pbtGcdStepsBound_mod_lt hvPos (by omega)
          (Nat.pos_of_ne_zero hmod0); omega
  have hRoom : st2.len + (n - 1) * (2 * maxL + 1) + 2 ≤ st.len + pbtGcdArenaBound aLen bLen := by
    unfold pbtDivArenaBound at hSt2Le
    have hMulSplit : n * (2 * maxL + 1) = (n - 1) * (2 * maxL + 1) + (2 * maxL + 1) := by
      have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hnPos
      conv => lhs; rw [← h1]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨hDrop, hRoom, ?_⟩
  change Nat.gcd (pbtLimbsVal (pbtNumSlice st2.limbs ⟨v.off, v.len, 0, 0⟩))
    (pbtLimbsVal (pbtNumSlice st2.limbs r2)) = _
  rw [hV2Sl, hR2Mod, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm, hGcdEq]

private theorem pbt_gcd_u64_loads_prep {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st' : PbtArenaState} {u v : PbtNumModel} {R : Mem 64 → Prop} {ml : Mem 64}
    (hInU : PbtNumInArena st' u) (hInV : PbtNumInArena st' v)
    (huPos : 0 < u.len) (hvPos : 0 < v.len) (huOff : u.off < 2 ^ 64) (hvOff : v.off < 2 ^ 64)
    (hmAr' : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st'.len, BitVec.ofNat 64 st'.cap, tmpPtr]
      ⋆ PbtU64ArrayAt limbsPtr st'.limbs ⋆ R) ml) :
    loadVal ml i64 arenaPtr = some limbsPtr ∧
    loadVal ml i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 st'.len) ∧
    loadVal ml i64 (arenaPtr + 16#64) = some (BitVec.ofNat 64 st'.cap) ∧
    loadVal ml i64 (limbsPtr + BitVec.ofNat 64 u.off * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (st'.limbs[u.off]'(by have := hInU.2.1; have := hInU.2.2.1; omega))) ∧
    loadVal ml i64 (limbsPtr + BitVec.ofNat 64 v.off * (8 : BitVec 64)) =
      some (BitVec.ofNat 64
        (st'.limbs[v.off]'(by have := hInV.2.1; have := hInV.2.2.1; omega))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmAr' : (array64 arenaPtr _ ⋆ _) ml)
  · simpa using loadVal_array64 (i := 1) (by simp) (fperm% hmAr' : (array64 arenaPtr _ ⋆ _) ml)
  · simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmAr' : (array64 arenaPtr _ ⋆ _) ml)
  · rw [bv64_mul8_pbt, bv64_ofNat_toNat_pbt huOff]
    exact pbtU64ArrayAt_load (by have := hInU.2.1; have := hInU.2.2.1; omega)
      (fperm% hmAr' : (PbtU64ArrayAt limbsPtr st'.limbs ⋆ _) ml)
  · rw [bv64_mul8_pbt, bv64_ofNat_toNat_pbt hvOff]
    exact pbtU64ArrayAt_load (by have := hInV.2.1; have := hInV.2.2.1; omega)
      (fperm% hmAr' : (PbtU64ArrayAt limbsPtr st'.limbs ⋆ _) ml)

private theorem pbt_gcd_u64_load_limb1 {limbsPtr : BitVec 64} {st' : PbtArenaState}
    {x : PbtNumModel} {R : Mem 64 → Prop} {ml : Mem 64}
    (hWf' : st'.Wf) (hInX : PbtNumInArena st' x) (hx2 : x.len = 2) (hxOff : x.off < 2 ^ 64)
    (hmAr' : (PbtU64ArrayAt limbsPtr st'.limbs ⋆ R) ml) :
    loadVal ml i64 (limbsPtr + (BitVec.ofNat 64 x.off + 1#64) * (8 : BitVec 64)) =
      some (BitVec.ofNat 64
        (st'.limbs[x.off + 1]'(by have := hInX.2.1; have := hInX.2.2.1; omega))) := by
  have hCap' := hWf'.2.1; have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  rw [bv64_mul8_pbt, bv64_add1_toNat_pbt (by
    rw [bv64_ofNat_toNat_pbt hxOff]; have := hInX.1; have := hWf'.1; omega),
    bv64_ofNat_toNat_pbt hxOff]
  exact pbtU64ArrayAt_load (by have := hInX.2.1; have := hInX.2.2.1; omega) hmAr'

private theorem pbt_gcd_u64_len1_val {limbs : List Nat} {x : PbtNumModel}
    (hWfX : PbtNumWf limbs x) (hxPos : 0 < x.len) (hxLe2 : x.len ≤ 2) (hx1 : x.len = 1) :
    (BitVec.ofNat 64 (limbs[x.off]'(by have := hWfX.1; have := hWfX.2.1; omega))).toNat =
      pbtLimbsVal (pbtNumSlice limbs x) := by
  rw [(pbt_gcd_two_limbs_val hWfX hxPos hxLe2).1 hx1]
  exact bv64_ofNat_toNat_pbt (by
    have := hWfX.2.2.2.2.1 0 (by omega)
    rw [Nat.add_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by have := hWfX.1; have := hWfX.2.1; omega),
      Option.getD_some] at this
    unfold pbtLimbBase at this; omega)

private theorem pbt_gcd_u64_hi_pos_max2 {st' : PbtArenaState} {u v : PbtNumModel}
    {vaBv gBv : BitVec 64} {maxL vbVal : Nat}
    (hInU : PbtNumInArena st' u) (huPos : 0 < u.len) (_hvPos : 0 < v.len)
    (huLe2 : u.len ≤ 2) (huMax : u.len ≤ maxL) (_hvMax : v.len ≤ maxL)
    (hvuPos : 0 < pbtLimbsVal (pbtNumSlice st'.limbs u))
    (hVaEq : vaBv.toNat = pbtLimbsVal (pbtNumSlice st'.limbs u))
    (hGBvNat : gBv.toNat = Nat.gcd vaBv.toNat vbVal)
    (hHiNat : (gBv >>> 32).toNat = gBv.toNat / 2 ^ 32) (hHiNz : gBv >>> 32 ≠ 0#64) :
    0 < gBv.toNat / 2 ^ 32 ∧ 2 ≤ maxL := by
  have hHiPos : 0 < gBv.toNat / 2 ^ 32 := by
    apply Nat.pos_of_ne_zero; intro h0
    exact hHiNz (BitVec.eq_of_toNat_eq (by rw [hHiNat, h0]; rfl))
  have hMaxGe2 : 2 ≤ maxL := by
    apply Classical.byContradiction; intro hlt
    have hu1 : u.len = 1 := by omega
    have hua := (pbt_gcd_two_limbs_val hInU.2 huPos huLe2).1 hu1
    have hULt32 : vaBv.toNat < 2 ^ 32 := by
      rw [hVaEq, hua]
      have := hInU.2.2.2.2.2.1 0 (by omega)
      rw [Nat.add_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by have := hInU.2.1; have := hInU.2.2.1; omega),
        Option.getD_some] at this
      unfold pbtLimbBase at this; exact this
    have hGLe : gBv.toNat ≤ vaBv.toNat := by
      rw [hGBvNat]; exact Nat.gcd_le_left _ (by rw [hVaEq]; exact hvuPos)
    omega
  exact ⟨hHiPos, hMaxGe2⟩

private theorem pbt_gcd_u64_add_k {len cap k : Nat}
    (hCap : cap ≤ pbtMaxCount) (hLen : len ≤ cap) (hk : k ≤ 2) :
    BitVec.ofNat 64 len + BitVec.ofNat 64 k = BitVec.ofNat 64 (len + k) := by
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  exact BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, bv64_ofNat_toNat_pbt (by omega), bv64_ofNat_toNat_pbt (by omega),
      Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat_pbt (by omega)])

private theorem pbt_gcd_zero_both_in {st : PbtArenaState} (hWf : st.Wf) :
    PbtNumInArena st ⟨st.len, 0, 0, 0⟩ := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hL := hWf.2.2.1
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  exact ⟨by dsimp; omega, pbtNumWf_mk (by omega) (by omega) (by omega)
    (fun _ => rfl) (fun _ hk => by omega) (fun hk => by omega)⟩

private theorem pbt_gcd_divrem_no_room {a b u v : PbtNumModel} {st st' : PbtArenaState}
    {n : Nat} (hWf : st.Wf) (hWf' : st'.Wf) (hExt' : st.Extends st') (hvPos : 0 < v.len)
    (hnPos : 0 < n) (huMax : u.len ≤ max a.len b.len) (hvMax : v.len ≤ max a.len b.len)
    (hRoomInv : st'.len + n * (2 * max a.len b.len + 1) + 2 ≤ st.len + pbtGcdArenaBound a.len b.len)
    (hTot2 : 0 < v.len → (u.len ≤ pbtMaxCount ∧ v.len ≤ pbtMaxCount ∧
      pbtDivArenaBound u.len v.len ≤ st'.cap - st'.len) → (5#64 : BitVec 64) = 1#64) :
    ¬ (a.len ≤ pbtMaxCount ∧ b.len ≤ pbtMaxCount ∧
        pbtGcdArenaBound a.len b.len ≤ st.cap - st.len) := by
  intro ⟨hAm, hBm, hCapRm⟩
  have hSubRoom : u.len ≤ pbtMaxCount ∧ v.len ≤ pbtMaxCount ∧
      pbtDivArenaBound u.len v.len ≤ st'.cap - st'.len := by
    refine ⟨by omega, by omega, ?_⟩
    unfold pbtDivArenaBound
    have hEqCap : st'.cap = st.cap := hExt'.1.symm
    have hStLe : st.len ≤ st.cap := hWf.1
    have hLenLe : st'.len ≤ st'.cap := hWf'.1
    have h1 : 1 * (2 * max a.len b.len + 1) ≤ n * (2 * max a.len b.len + 1) :=
      Nat.mul_le_mul_right _ hnPos
    omega
  exact absurd (hTot2 hvPos hSubRoom) (by decide)

private theorem pbt_gcd_u64_cap_sub {st' : PbtArenaState} (hWf' : st'.Wf) :
    (BitVec.ofNat 64 st'.cap - BitVec.ofNat 64 st'.len).toNat = st'.cap - st'.len := by
  have hLen' := hWf'.1; have hCap' := hWf'.2.1; have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  have hL := bv64_ofNat_toNat_pbt (n := st'.len) (by omega)
  have hC := bv64_ofNat_toNat_pbt (n := st'.cap) (by omega)
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hL, hC]; exact hLen'), hC, hL]

private theorem pbt_gcd_u64_no_room {a b : PbtNumModel} {st st' : PbtArenaState}
    {n : Nat} {gBv needBv : BitVec 64}
    (hWf : st.Wf) (hWf' : st'.Wf) (hExt' : st.Extends st')
    (hRoomInv : st'.len + n * (2 * max a.len b.len + 1) + 2 ≤ st.len + pbtGcdArenaBound a.len b.len)
    (hNeed : (gBv >>> 32 = 0#64 ∧ needBv = 1#64) ∨ (gBv >>> 32 ≠ 0#64 ∧ needBv = 2#64))
    (hLtBv : (BitVec.ofNat 64 st'.cap - BitVec.ofNat 64 st'.len).toNat < needBv.toNat) :
    ¬ (a.len ≤ pbtMaxCount ∧ b.len ≤ pbtMaxCount ∧
        pbtGcdArenaBound a.len b.len ≤ st.cap - st.len) := by
  intro ⟨_, _, hCapRm⟩
  have hSub := pbt_gcd_u64_cap_sub hWf'
  have hEqCap : st'.cap = st.cap := hExt'.1.symm
  have hStLe : st.len ≤ st.cap := hWf.1
  have hLenLe : st'.len ≤ st'.cap := hWf'.1
  have h0Le : 0 ≤ n * (2 * max a.len b.len + 1) := Nat.zero_le _
  rw [hSub] at hLtBv
  rcases hNeed with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  · have : (2#64 : BitVec 64).toNat = 2 := rfl; omega

private theorem pbt_gcd_entry_steps {st : PbtArenaState} {a b : PbtNumModel}
    (hInA : PbtNumInArena st a) (hInB : PbtNumInArena st b) :
    pbtGcdStepsBound (pbtLimbsVal (pbtNumSlice st.limbs a))
      (pbtLimbsVal (pbtNumSlice st.limbs b)) ≤ 32 * (a.len + b.len) + 2 := by
  have hVaLt : pbtLimbsVal (pbtNumSlice st.limbs a) < pbtLimbBase ^ a.len := by
    have h := pbtLimbsVal_lt_pow (pbtNumSlice st.limbs a) (pbt_slice_all_lt_base hInA.2)
    rwa [pbtNumSlice_length hInA.2.1 hInA.2.2.1] at h
  have hVbLt : pbtLimbsVal (pbtNumSlice st.limbs b) < pbtLimbBase ^ b.len := by
    have h := pbtLimbsVal_lt_pow (pbtNumSlice st.limbs b) (pbt_slice_all_lt_base hInB.2)
    rwa [pbtNumSlice_length hInB.2.1 hInB.2.2.1] at h
  exact pbtGcdStepsBound_le_limbs hVaLt hVbLt

private theorem pbt_gcd_init_uv_prep {arenaPtr limbsPtr tmpPtr aPtr bPtr outGPtr : BitVec 64}
    {st : PbtArenaState} {a b : PbtNumModel} {mR m : Mem 64}
    (hARoR : PbtNumRoAt aPtr a mR) (hBRoR : PbtNumRoAt bPtr b mR)
    (hSp0 : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlot tmpPtr ⋆
      PbtNumSlot (tmpPtr + 32#64) ⋆ PbtNumSlot (tmpPtr + 64#64) ⋆
      PbtNumSlot (tmpPtr + 96#64) ⋆ PbtNumSlot outGPtr ⋆ Eq mR) m) :
    let u0 : PbtNumModel := ⟨a.off, a.len, 0, 0⟩
    let v0 : PbtNumModel := ⟨b.off, b.len, 0, 0⟩
    let m1 := storeMem m i64 tmpPtr (BitVec.ofNat 64 a.off)
    let m2 := storeMem m1 i64 (tmpPtr + 8#64) (BitVec.ofNat 64 a.len)
    let m3 := storeMem m2 i64 (tmpPtr + 16#64) 0#64
    let m4 := storeMem m3 i64 (tmpPtr + 24#64) 0#64
    let m5 := storeMem m4 i64 (tmpPtr + 32#64) (BitVec.ofNat 64 b.off)
    let m6 := storeMem m5 i64 (tmpPtr + 32#64 + 8#64) (BitVec.ofNat 64 b.len)
    let m7 := storeMem m6 i64 (tmpPtr + 32#64 + 16#64) 0#64
    let m8 := storeMem m7 i64 (tmpPtr + 32#64 + 24#64) 0#64
    loadVal m i64 aPtr = some (BitVec.ofNat 64 a.off) ∧ storeOk m i64 tmpPtr ∧
    loadVal m1 i64 (aPtr + 8#64) = some (BitVec.ofNat 64 a.len) ∧ storeOk m1 i64 (tmpPtr + 8#64) ∧
    storeOk m2 i64 (tmpPtr + 16#64) ∧ storeOk m3 i64 (tmpPtr + 24#64) ∧
    loadVal m4 i64 bPtr = some (BitVec.ofNat 64 b.off) ∧ storeOk m4 i64 (tmpPtr + 32#64) ∧
    loadVal m5 i64 (bPtr + 8#64) = some (BitVec.ofNat 64 b.len) ∧
    storeOk m5 i64 (tmpPtr + 32#64 + 8#64) ∧ storeOk m6 i64 (tmpPtr + 32#64 + 16#64) ∧
    storeOk m7 i64 (tmpPtr + 32#64 + 24#64) ∧
    (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumAt tmpPtr u0 ⋆
     PbtNumAt (tmpPtr + 32#64) v0 ⋆ PbtNumSlot (tmpPtr + 64#64) ⋆
     PbtNumSlot (tmpPtr + 96#64) ⋆ PbtNumSlot outGPtr ⋆ Eq mR) m8 := by
  have hARo := pbtNumRoAt_lift (fperm% hSp0 : (_ ⋆ Eq mR) m) hARoR
  have hBRo := pbtNumRoAt_lift (fperm% hSp0 : (_ ⋆ Eq mR) m) hBRoR
  let u0 : PbtNumModel := ⟨a.off, a.len, 0, 0⟩
  let v0 : PbtNumModel := ⟨b.off, b.len, 0, 0⟩
  obtain ⟨ot00, ot01, ot02, ot03, ⟨_, hM1⟩, _, _, hmT0⟩ := pbt_numSlot_store_steps
    u0 hARo.1 hARo.2.1 (by dsimp [u0]; omega) (by dsimp [u0]; omega)
    (fperm% hSp0 : (PbtNumSlot tmpPtr ⋆ _) m)
  obtain ⟨ot10, ot11, ot12, ot13, ⟨_, hM5⟩, _, _, hmT1⟩ := pbt_numSlot_store_steps
    v0 hBRo.1 hBRo.2.1 (by dsimp [v0]; omega) (by dsimp [v0]; omega)
    (fperm% hmT0 : (PbtNumSlot (tmpPtr + 32#64) ⋆ _) _)
  exact ⟨hARo.2.2.2.2.1, ot00, (pbtNumRoAt_lift (fperm% hM1 : (_ ⋆ Eq mR) _) hARoR).2.2.2.2.2.1,
    ot01, ot02, ot03, (pbtNumRoAt_lift (fperm% hmT0 : (_ ⋆ Eq mR) _) hBRoR).2.2.2.2.1, ot10,
    (pbtNumRoAt_lift (fperm% hM5 : (_ ⋆ Eq mR) _) hBRoR).2.2.2.2.2.1, ot11, ot12, ot13,
    fperm% hmT1⟩

private theorem pbt_gcd_one_zero_post {arenaPtr limbsPtr tmpPtr outGPtr : BitVec 64}
    {st : PbtArenaState} {x : PbtNumModel} {mR m' : Mem 64} {R : Mem 64 → Prop} {aL bL ga : Nat}
    (hRm : R mR) (hInX : PbtNumInArena st x) (hxMax : x.len ≤ max aL bL)
    (hGa : pbtLimbsVal (pbtNumSlice st.limbs x) = ga)
    (hmG : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
      PbtNumAt outGPtr ⟨x.off, x.len, 0, 0⟩ ⋆ Eq mR) m') :
    st.len ≤ st.len + pbtGcdArenaBound aL bL ∧
    ∃ g : PbtNumModel, PbtNumInArena st g ∧ g.neg = 0 ∧ g.len ≤ max aL bL ∧
      pbtLimbsVal (pbtNumSlice st.limbs g) = ga ∧
      pbtNumVal st.limbs g = (ga : Int) ∧
      (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ PbtNumAt outGPtr g ⋆ R) m' := by
  refine ⟨by unfold pbtGcdArenaBound; omega, ⟨x.off, x.len, 0, 0⟩, pbt_gcd_num_nonneg hInX, rfl,
    hxMax, hGa, by rw [pbt_numVal_nonneg_eq rfl]; exact congrArg Int.ofNat hGa,
    fperm% (sep_eq_to_pred_pbt hRm (fperm% hmG : (_ ⋆ Eq mR) m'))⟩

public theorem brep_pbt_bi_gcd_wp (Γ : Env)
    (hGcd64 : Γ.Has "brep_pbt_bi_gcd_u64" brepPbtBiGcdU64Spec)
    (hDivRem : Γ.Has "brep_pbt_bi_divrem_mag" brepPbtBiDivremMagSpec) :
    ∀ xs m Q X, brepPbtBiGcdSpec xs m Q X →
      Func.wp Γ brep_pbt_bi_gcd.body xs m Q X := by
  dsimp [brep_pbt_bi_gcd]
  rintro ⟨arenaPtr, aPtr, bPtr, outGPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ PbtNumSlot outGPtr) ⋆ R) m)
  have hmEq0 : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
      PbtNumSlot outGPtr ⋆ Eq mR) m := fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  have hARo := pbtNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hARoR
  have hBRo := pbtNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hBRoR
  have hSp0 := pbt_arenaPrefix4_open (fperm% hmEq0 : (PbtArenaPrefixAt _ _ _ _ 4 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := pbtArenaLimbsAt_open
    (fperm% hSp0 : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1; have hLLen := hWf.2.2.1
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  have hLdLen0 : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 st.len) := by
    simpa using loadVal_array64 (i := 1) (by simp) (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hLdTmp0 : loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hmEqHide := pbt_red_hide hmEq0; have hSpHide := pbt_red_hide hSp0; clear hmAr0 hSp0 hmEq0 hm0
  let va0 := pbtLimbsVal (pbtNumSlice st.limbs a); let vb0 := pbtLimbsVal (pbtNumSlice st.limbs b)
  let maxL := max a.len b.len
  have hI0 := bv64_idx32_0; have hI1 := bv64_idx32_k (k := 1#64) (c := 32#64)
  have hI2 := bv64_idx32_k (k := 2#64) (c := 64#64)
  have hI3 := bv64_idx32_k (k := 3#64) (c := 96#64)
  unfold Func.wp brep_pbt_bi_gcd_body
  apply wp_join_group (ts := []) (P := fun () m0 => m = m0 ∧ (a.len ≠ 0 ∨ b.len ≠ 0))
  · rintro _J0 ⟨⟩ m0 ⟨rfl, _hNz⟩
    sym =>
      fsteps_nogrp; ftactic => apply wp_load64_pbt hARo.2.2.2.2.2.1
      fsteps_nogrp
      · ftactic =>
          have ha0 := bv64_eq0_nat hARo.2.1 (by assumption)
          let rb : PbtNumModel := ⟨b.off, b.len, 0, 0⟩
          obtain ⟨og0, og1, og2, og3, ⟨_, hM1⟩, _, _, hmG⟩ := pbt_numSlot_store_steps rb
            hBRo.1 hBRo.2.1 (by dsimp [rb]; omega) (by dsimp [rb]; omega)
            (fperm% (pbt_red_unhide hmEqHide) : (PbtNumSlot outGPtr ⋆ _) m)
          have hBRo1 := pbtNumRoAt_lift (fperm% hM1 : (_ ⋆ Eq mR) _) hBRoR
          have hmGHide := pbt_red_hide hmG; clear hmG hM1; apply wp_load64_pbt hBRo.2.2.2.2.1
        fsteps_nogrp; ftactic => apply wp_store64_pbt og0
        fsteps_nogrp; ftactic => apply wp_load64_pbt hBRo1.2.2.2.2.2.1
        fsteps_nogrp; ftactic => apply wp_store64_pbt og1
        fsteps_nogrp; ftactic => apply wp_store64_imm_pbt og2
        fsteps_nogrp; ftactic =>
          apply wp_store64_imm_pbt og3
          exact hQ 1#64 st _ (Or.inl rfl) hWf (pbtArenaExtends_refl st) (fun _ => rfl)
            (fun _ => pbt_gcd_one_zero_post hRm hInB (by omega)
              (by simp [pbtNumSlice, ha0, pbtLimbsVal, Nat.gcd_zero_left])
              (fperm% (pbt_red_unhide hmGHide))) (fun h => absurd h (by decide))
      · ftactic =>
          have haPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.len ≠ 0#64)
          apply wp_load64_pbt hBRo.2.2.2.2.2.1
        fsteps_nogrp
        · ftactic =>
            have hb0 := bv64_eq0_nat hBRo.2.1 (by assumption)
            let ra : PbtNumModel := ⟨a.off, a.len, 0, 0⟩
            obtain ⟨og0, og1, og2, og3, ⟨_, hM1⟩, _, _, hmG⟩ := pbt_numSlot_store_steps ra
              hARo.1 hARo.2.1 (by dsimp [ra]; omega) (by dsimp [ra]; omega)
              (fperm% (pbt_red_unhide hmEqHide) : (PbtNumSlot outGPtr ⋆ _) m)
            have hARo1 := pbtNumRoAt_lift (fperm% hM1 : (_ ⋆ Eq mR) _) hARoR
            have hmGHide := pbt_red_hide hmG; clear hmG hM1; apply wp_load64_pbt hARo.2.2.2.2.1
          fsteps_nogrp; ftactic => apply wp_store64_pbt og0
          fsteps_nogrp; ftactic => apply wp_load64_pbt hARo1.2.2.2.2.2.1
          fsteps_nogrp; ftactic => apply wp_store64_pbt og1
          fsteps_nogrp; ftactic => apply wp_store64_imm_pbt og2
          fsteps_nogrp; ftactic =>
            apply wp_store64_imm_pbt og3
            exact hQ 1#64 st _ (Or.inl rfl) hWf (pbtArenaExtends_refl st) (fun _ => rfl)
              (fun _ => pbt_gcd_one_zero_post hRm hInA (by omega)
                (by simp [pbtNumSlice, hb0, pbtLimbsVal, Nat.gcd_zero_right])
                (fperm% (pbt_red_unhide hmGHide))) (fun h => absurd h (by decide))
        · ftactic =>
            have hbPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
            let u0 : PbtNumModel := ⟨a.off, a.len, 0, 0⟩
            let v0 : PbtNumModel := ⟨b.off, b.len, 0, 0⟩
            obtain ⟨hLdAO, ot00, hLdAL, ot01, ot02, ot03, hLdBO, ot10, hLdBL, ot11, ot12, ot13,
              hmT1⟩ := pbt_gcd_init_uv_prep hARoR hBRoR (fperm% (pbt_red_unhide hSpHide))
            have hmT1Hide := pbt_red_hide hmT1
            clear hmT1 hARo hBRo hARoR hBRoR hmEqHide hSpHide
            apply wp_load64_pbt hLdTmp0
          fsteps_nogrp; ftactic => apply wp_load64_pbt hLdAO
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI0]; apply wp_store64_pbt ot00
          fsteps_nogrp; ftactic => apply wp_load64_pbt hLdAL
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI0]; apply wp_store64_pbt ot01
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI0]; apply wp_store64_imm_pbt ot02
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI0]; apply wp_store64_imm_pbt ot03
          fsteps_nogrp; ftactic => apply wp_load64_pbt hLdBO
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI1]; apply wp_store64_pbt ot10
          fsteps_nogrp; ftactic => apply wp_load64_pbt hLdBL
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI1]; apply wp_store64_pbt ot11
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI1]; apply wp_store64_imm_pbt ot12
          fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI1]; apply wp_store64_imm_pbt ot13
            apply wp_loop_group (ts := []) (Inv := fun n () ml =>
              ∃ (st' : PbtArenaState) (u v : PbtNumModel),
                st'.Wf ∧ st.Extends st' ∧ PbtNumInArena st' u ∧ PbtNumInArena st' v ∧
                0 < u.len ∧ u.neg = 0 ∧ v.neg = 0 ∧ u.len ≤ maxL ∧ v.len ≤ maxL ∧
                pbtGcdStepsBound (pbtLimbsVal (pbtNumSlice st'.limbs u))
                  (pbtLimbsVal (pbtNumSlice st'.limbs v)) ≤ n ∧
                st'.len + n * (2 * maxL + 1) + 2 ≤ st.len + pbtGcdArenaBound a.len b.len ∧
                Nat.gcd (pbtLimbsVal (pbtNumSlice st'.limbs u))
                  (pbtLimbsVal (pbtNumSlice st'.limbs v)) = Nat.gcd va0 vb0 ∧
                (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt tmpPtr u ⋆
                 PbtNumAt (tmpPtr + 32#64) v ⋆ PbtNumSlot (tmpPtr + 64#64) ⋆
                 PbtNumSlot (tmpPtr + 96#64) ⋆ PbtNumSlot outGPtr ⋆ Eq mR) ml)
            · intro _ n ⟨⟩ ml ih ⟨st', u, v, hWf', hExt', hInU, hInV, huPos, huNeg, hvNeg,
                huMax, hvMax, hStepsLe, hRoomInv, hGcdEq, hmL⟩
              have hURo := pbtNumAt_to_ro (fperm% hmL : (PbtNumAt tmpPtr u ⋆ _) ml)
              have hVRo := pbtNumAt_to_ro (fperm% hmL : (PbtNumAt (tmpPtr + 32#64) v ⋆ _) ml)
              have hUL64 := bv64_ofNat_toNat_pbt hURo.2.1
              have hVL64 := bv64_ofNat_toNat_pbt hVRo.2.1
              have hmLHide := pbt_red_hide hmL; clear hmL
              sym =>
                fsteps_nogrp
                ftactic => (try dsimp only); rw [hI1]; apply wp_load64_pbt hVRo.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic =>
                    have hvPos : 0 < v.len := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
                    have hvuPos : 0 < pbtLimbsVal (pbtNumSlice st'.limbs u) :=
                      pbtNumVal_mag_pos hInU.2 huPos
                    have hvvPos : 0 < pbtLimbsVal (pbtNumSlice st'.limbs v) :=
                      pbtNumVal_mag_pos hInV.2 hvPos
                    have hnPos : 0 < n := by
                      have h1 : 0 < pbtGcdStepsBound (pbtLimbsVal (pbtNumSlice st'.limbs u))
                          (pbtLimbsVal (pbtNumSlice st'.limbs v)) := by
                        unfold pbtGcdStepsBound; simp only [Nat.ne_of_gt hvvPos, ↓reduceIte]; omega
                      omega
                    apply wp_join_group (ts := []) (P := fun () mlD => ml = mlD)
                  · ftactic => rintro _Jd ⟨⟩ mlD rfl
                    fsteps_nogrp; ftactic =>
                      (try dsimp only); rw [hI0, hI1, hI2, hI3]
                      apply wp_call_of_spec; apply hDivRem
                      dsimp only [vals, Arg.val, brepPbtBiDivremMagSpec]
                      refine ⟨limbsPtr, tmpPtr, st', u, v, _, hInU, hInV,
                        fperm% (pbt_red_unhide hmLHide), fun mF hmF =>
                          ⟨pbtNumAt_to_ro (fperm% hmF : (PbtNumAt tmpPtr u ⋆ _) mF),
                           pbtNumAt_to_ro (fperm% hmF : (PbtNumAt (tmpPtr + 32#64) v ⋆ _) mF)⟩, ?_⟩
                      intro rc st2 m2 hRc hWf2 hExt2 hRc6 _hV0 hTot2 hOk2 hFail2
                    fsteps_nogrp
                    · ftactic =>
                        have hNe1 : rc ≠ 1#64 := by assumption
                        have hRc5 : rc = 5#64 := by
                          rcases hRc with rfl | rfl | rfl
                          · exact absurd rfl hNe1
                          · rfl
                          · exact absurd (hRc6.mp rfl) (by omega)
                        subst hRc5
                        have hNoRoom := pbt_gcd_divrem_no_room hWf hWf' hExt' hvPos hnPos huMax
                          hvMax hRoomInv hTot2
                        exact hQ 5#64 st2 m2 (Or.inr rfl) hWf2 (pbtArenaExtends_trans hExt' hExt2)
                          (fun hrm => absurd hrm hNoRoom) (fun h => absurd h (by decide))
                          (fun _ => pbt_gcd_close_err hRm (fperm% (hFail2 hNe1)))
                    · ftactic =>
                        obtain ⟨_, hSt2Le, q2, r2, _, hInR2, _, _, _, hR2LenLe, _, hR2Mod, hm1⟩ :=
                          hOk2 (by assumption)
                        obtain ⟨hInV2, hV2Eq⟩ := pbtNumInArena_extends hWf' hWf2 hExt2 hInV
                        have hV2Sl : pbtLimbsVal (pbtNumSlice st2.limbs ⟨v.off, v.len, 0, 0⟩) =
                            pbtLimbsVal (pbtNumSlice st'.limbs v) := by
                          unfold pbtNumVal at hV2Eq; simp only [hvNeg] at hV2Eq
                          change pbtLimbsVal (pbtNumSlice st2.limbs v) = _; omega
                        let vn : PbtNumModel := ⟨v.off, v.len, 0, 0⟩
                        let rn : PbtNumModel := ⟨r2.off, r2.len, 0, 0⟩
                        obtain ⟨hLV0, ou0, hLV1, ou1, ou2, ou3, hLR0, ov0, hLR1, ov1, ov2, ov3,
                          hmV2⟩ := pbt_gcd_swap_prep (fperm% hm1)
                        have hmV2Hide := pbt_red_hide hmV2; clear hm1 hmV2
                      fsteps_nogrp; ftactic => (try dsimp only); rw [hI1]; apply wp_load64_pbt hLV0
                      fsteps_nogrp; ftactic => (try dsimp only); rw [hI0]; apply wp_store64_pbt ou0
                      fsteps_nogrp; ftactic => (try dsimp only); rw [hI1]; apply wp_load64_pbt hLV1
                      fsteps_nogrp; ftactic => (try dsimp only); rw [hI0]; apply wp_store64_pbt ou1
                      fsteps_nogrp; ftactic => rw [hI0]; apply wp_store64_imm_pbt ou2
                      fsteps_nogrp; ftactic => rw [hI0]; apply wp_store64_imm_pbt ou3
                      fsteps_nogrp; ftactic => (try dsimp only); rw [hI3]; apply wp_load64_pbt hLR0
                      fsteps_nogrp; ftactic => (try dsimp only); rw [hI1]; apply wp_store64_pbt ov0
                      fsteps_nogrp; ftactic => (try dsimp only); rw [hI3]; apply wp_load64_pbt hLR1
                      fsteps_nogrp; ftactic => (try dsimp only); rw [hI1]; apply wp_store64_pbt ov1
                      fsteps_nogrp; ftactic => rw [hI1]; apply wp_store64_imm_pbt ov2
                      fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI1]; apply wp_store64_imm_pbt ov3
                        apply ih (n - 1) () _ (by omega)
                        obtain ⟨hStepsDrop, hRoomNext, hGcdNext⟩ := pbt_gcd_step_drop_room
                          hvuPos hvvPos hStepsLe hnPos huMax hvMax hRoomInv hSt2Le hV2Sl hR2Mod
                          hGcdEq
                        exact ⟨st2, vn, rn, hWf2, pbtArenaExtends_trans hExt' hExt2,
                          pbt_gcd_num_nonneg hInV2, pbt_gcd_num_nonneg hInR2, hvPos, rfl, rfl,
                          hvMax, by dsimp [rn]; omega, hStepsDrop, hRoomNext, hGcdNext,
                          fperm% (pbt_red_unhide hmV2Hide)⟩
                  · ftactic => intro Jd hJd
                    fsteps_nogrp; ftactic =>
                      (try dsimp only); rw [hI0]; apply wp_load64_pbt hURo.2.2.2.2.2.1
                    fsteps_nogrp
                    · ftactic => (try dsimp only); rw [hI1]; apply wp_load64_pbt hVRo.2.2.2.2.2.1
                      fsteps_nogrp
                      · ftactic =>
                          have h2N : (2 : BitVec 64).toNat = 2 := rfl
                          have huLe2 : u.len ≤ 2 := by omega
                          have hvLe2 : v.len ≤ 2 := by omega
                          obtain ⟨_, hmAr'⟩ := pbtArenaLimbsAt_open
                            (fperm% (pbt_red_unhide hmLHide) :
                              (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ _) ml)
                          have hLen' := hWf'.1; have hCap' := hWf'.2.1
                          obtain ⟨hLdLP, hLdLen', hLdCap', hLdU0, hLdV0⟩ := pbt_gcd_u64_loads_prep
                            hInU hInV huPos hvPos hURo.1 hVRo.1 (fperm% hmAr')
                          have hmArHide := pbt_red_hide hmAr'; clear hmAr'
                          apply wp_load64_pbt hLdLP
                        fsteps_nogrp; ftactic =>
                          (try dsimp only); rw [hI0]; apply wp_load64_pbt hURo.2.2.2.2.1
                        fsteps_nogrp; ftactic => apply wp_load64_pbt hLdU0
                        fsteps_nogrp; ftactic =>
                          apply wp_join_group (ts := [i64]) (P := fun (vaBv, ()) mA =>
                            ml = mA ∧ vaBv.toNat = pbtLimbsVal (pbtNumSlice st'.limbs u))
                        · ftactic => rintro _Ja ⟨vaBv, ⟨⟩⟩ mA ⟨rfl, hVaEq⟩
                          fsteps_nogrp; ftactic =>
                            (try dsimp only); rw [hI1]; apply wp_load64_pbt hVRo.2.2.2.2.1
                          fsteps_nogrp; ftactic => apply wp_load64_pbt hLdV0
                          fsteps_nogrp; ftactic =>
                            apply wp_join_group (ts := [i64]) (P := fun (vbBv, ()) mB =>
                              ml = mB ∧ vbBv.toNat = pbtLimbsVal (pbtNumSlice st'.limbs v))
                          · ftactic =>
                              rintro _Jb ⟨vbBv, ⟨⟩⟩ mB ⟨rfl, hVbEq⟩
                              apply wp_call_of_spec; apply hGcd64
                              dsimp only [vals, Arg.val, brepPbtBiGcdU64Spec]
                              have hGPos : 0 < Nat.gcd vaBv.toNat vbBv.toNat :=
                                Nat.gcd_pos_of_pos_right _ (by rw [hVbEq]; exact hvvPos)
                              let gBv : BitVec 64 := BitVec.ofNat 64 (Nat.gcd vaBv.toNat vbBv.toNat)
                              have hGBvNat : gBv.toNat = Nat.gcd vaBv.toNat vbBv.toNat :=
                                bv64_ofNat_toNat_pbt (Nat.lt_of_le_of_lt
                                  (Nat.gcd_le_right _ (by rw [hVbEq]; exact hvvPos)) vbBv.isLt)
                            fsteps_nogrp; ftactic => apply wp_load64_pbt hLdLen'
                            fsteps_nogrp; ftactic => apply wp_load64_pbt hLdCap'
                            fsteps_nogrp; ftactic =>
                              obtain ⟨hHiNat, hLoMask, hHiBvEq⟩ := pbt_gcd_u64_bits (gBv := gBv)
                              apply wp_join_group (ts := [i64]) (P := fun (needBv, ()) mN =>
                                ml = mN ∧ ((gBv >>> 32 = 0#64 ∧ needBv = 1#64) ∨
                                  (gBv >>> 32 ≠ 0#64 ∧ needBv = 2#64)))
                            · ftactic => rintro _Jn ⟨needBv, ⟨⟩⟩ mN ⟨rfl, hNeed⟩
                              fsteps_nogrp
                              · ftactic =>
                                    have hNoRoom := pbt_gcd_u64_no_room hWf hWf' hExt' hRoomInv
                                      hNeed (by c0_grind)
                                    exact hQ 5#64 st' ml (Or.inr rfl) hWf' hExt'
                                      (fun hrm => absurd hrm hNoRoom)
                                      (fun h => absurd h (by decide))
                                      (fun _ => pbt_gcd_close_err hRm (pbt_red_unhide hmLHide))
                              · ftactic =>
                                    have hSub := pbt_gcd_u64_cap_sub hWf'
                                    rcases hNeed with ⟨hHi0, rfl⟩ | ⟨hHiNz, rfl⟩
                                    · have hFit1 : 1 ≤ st'.cap - st'.len := by
                                        have h1Bv : (1 : BitVec 64).toNat = 1 := rfl; c0_grind
                                      have hLt32 : gBv.toNat < 2 ^ 32 := by
                                        have := congrArg BitVec.toNat hHi0
                                        rw [hHiNat] at this; dsimp at this; omega
                                      obtain ⟨hWf1, hExt1, hInG1, hVal1, okL0, okLen, og0, og1,
                                        og2, og3, hmFin⟩ := pbt_gcd_store_u64_1_mem hRm hWf'
                                          hFit1 (by omega) hLt32 (fperm% (pbt_red_unhide hmArHide))
                                      have hmFinHide := pbt_red_hide hmFin
                                      clear hmFin hmLHide hmArHide
                                      have hAdd1 : BitVec.ofNat 64 st'.len + 1#64 =
                                          BitVec.ofNat 64 (st'.len + 1) :=
                                        pbt_gcd_u64_add_k hCap' hLen' (by decide)
                                      rw [Nat.mod_eq_of_lt hLt32] at hLoMask
                                      dsimp only [gBv] at hLoMask ⊢; rw [hLoMask]
                                      sym =>
                                        ftactic => apply wp_store64_pbt okL0
                                        fsteps_nogrp; ftactic =>
                                          apply wp_join_group (ts := []) (P := fun () mJ =>
                                            mJ = storeMem ml i64
                                              (limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64))
                                              (BitVec.ofNat 64 gBv.toNat))
                                          · rintro _Jh ⟨⟩ mJ rfl
                                            sym =>
                                              fsteps_nogrp; ftactic =>
                                                rw [hAdd1]; apply wp_store64_pbt okLen
                                              fsteps_nogrp; ftactic => apply wp_store64_pbt og0
                                              fsteps_nogrp; ftactic => apply wp_store64_imm_pbt og1
                                              fsteps_nogrp; ftactic => apply wp_store64_imm_pbt og2
                                              fsteps_nogrp; ftactic =>
                                                apply wp_store64_imm_pbt og3
                                                exact hQ 1#64 _ _ (Or.inl rfl) hWf1
                                                  (pbtArenaExtends_trans hExt' hExt1) (fun _ => rfl)
                                                  (fun _ => ⟨by dsimp; omega, _, hInG1, rfl,
                                                    by dsimp [maxL]; omega,
                                                    by rw [hVal1, hGBvNat, hVaEq, hVbEq, hGcdEq],
                                                    by rw [pbt_numVal_nonneg_eq rfl, hVal1,
                                                      hGBvNat, hVaEq, hVbEq, hGcdEq],
                                                    pbt_red_unhide hmFinHide⟩)
                                                  (fun h => absurd h (by decide))
                                          · intro Jh hJh; sym => fsteps_nogrp; ftactic => rfl
                                    · have hFit2 : 2 ≤ st'.cap - st'.len := by
                                        have h2Bv : (2 : BitVec 64).toNat = 2 := rfl; c0_grind
                                      obtain ⟨hHiPos, hMaxGe2⟩ := pbt_gcd_u64_hi_pos_max2 hInU
                                        huPos hvPos huLe2 huMax hvMax hvuPos hVaEq hGBvNat hHiNat
                                        hHiNz
                                      obtain ⟨hWf2, hExt2, hInG2, hVal2, okL0, okL1, okLen, og0,
                                        og1, og2, og3, hmFin⟩ := pbt_gcd_store_u64_2_mem hRm hWf'
                                          hFit2 hHiPos gBv.isLt (fperm% (pbt_red_unhide hmArHide))
                                      have hmFinHide := pbt_red_hide hmFin
                                      clear hmFin hmLHide hmArHide
                                      have hAdd2 : BitVec.ofNat 64 st'.len + 2#64 =
                                          BitVec.ofNat 64 (st'.len + 2) :=
                                        pbt_gcd_u64_add_k hCap' hLen' (k := 2) (by decide)
                                      dsimp only [gBv] at hLoMask hHiBvEq ⊢; rw [hLoMask]
                                      sym =>
                                        ftactic => apply wp_store64_pbt okL0
                                        fsteps_nogrp; ftactic =>
                                          apply wp_join_group (ts := []) (P := fun () mJ =>
                                            mJ = storeMem (storeMem ml i64
                                              (limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64))
                                              (BitVec.ofNat 64 (gBv.toNat % 2 ^ 32))) i64
                                              (limbsPtr + (BitVec.ofNat 64 st'.len + 1#64) *
                                                (8 : BitVec 64))
                                              (BitVec.ofNat 64 (gBv.toNat / 2 ^ 32)))
                                          · rintro _Jh ⟨⟩ mJ rfl
                                            sym =>
                                              fsteps_nogrp; ftactic =>
                                                rw [hAdd2]; apply wp_store64_pbt okLen
                                              fsteps_nogrp; ftactic => apply wp_store64_pbt og0
                                              fsteps_nogrp; ftactic => apply wp_store64_imm_pbt og1
                                              fsteps_nogrp; ftactic => apply wp_store64_imm_pbt og2
                                              fsteps_nogrp; ftactic =>
                                                apply wp_store64_imm_pbt og3
                                                exact hQ 1#64 _ _ (Or.inl rfl) hWf2
                                                  (pbtArenaExtends_trans hExt' hExt2) (fun _ => rfl)
                                                  (fun _ => ⟨by dsimp; omega, _, hInG2, rfl,
                                                    hMaxGe2,
                                                    by rw [hVal2, hGBvNat, hVaEq, hVbEq, hGcdEq],
                                                    by rw [pbt_numVal_nonneg_eq rfl, hVal2,
                                                      hGBvNat, hVaEq, hVbEq, hGcdEq],
                                                    pbt_red_unhide hmFinHide⟩)
                                                  (fun h => absurd h (by decide))
                                          · intro Jh hJh; sym =>
                                              fsteps_nogrp; ftactic =>
                                                rw [hHiBvEq]; apply wp_store64_pbt okL1
                                              fsteps_nogrp; ftactic => rfl
                            · ftactic => intro Jn hJn
                              fsteps_nogrp
                              · ftactic => exact ⟨rfl, Or.inr ⟨by assumption, rfl⟩⟩
                              · ftactic => exact ⟨rfl, Or.inl ⟨by assumption, rfl⟩⟩
                          · ftactic => intro Jb hJb
                            fsteps_nogrp; ftactic =>
                              (try dsimp only); rw [hI1]; apply wp_load64_pbt hVRo.2.2.2.2.2.1
                            fsteps_nogrp
                            · ftactic =>
                                have hv2 : v.len = 2 := by
                                  have := congrArg BitVec.toNat
                                    (by assumption : BitVec.ofNat 64 v.len = 2#64)
                                  rwa [hVL64] at this
                                have hLdV1 := pbt_gcd_u64_load_limb1 hWf' hInV hv2 hVRo.1
                                  (fperm% (pbt_red_unhide hmArHide) :
                                    (PbtU64ArrayAt limbsPtr st'.limbs ⋆ _) ml)
                                (try dsimp only); rw [hI1]; apply wp_load64_pbt hVRo.2.2.2.2.1
                              fsteps_nogrp; ftactic => apply wp_load64_pbt hLdV1
                              fsteps_nogrp; ftactic =>
                                exact ⟨rfl, (pbt_gcd_two_limbs_val hInV.2 hvPos hvLe2).2 hv2⟩
                            · ftactic =>
                                have hv1 : v.len = 1 := by
                                  have hne2 : v.len ≠ 2 := fun h2 =>
                                    (by assumption : BitVec.ofNat 64 v.len ≠ 2#64) (by rw [h2])
                                  omega
                                exact ⟨rfl, pbt_gcd_u64_len1_val hInV.2 hvPos hvLe2 hv1⟩
                        · ftactic => intro Ja hJa
                          fsteps_nogrp; ftactic =>
                            (try dsimp only); rw [hI0]; apply wp_load64_pbt hURo.2.2.2.2.2.1
                          fsteps_nogrp
                          · ftactic =>
                              have hu2 : u.len = 2 := by
                                have := congrArg BitVec.toNat
                                  (by assumption : BitVec.ofNat 64 u.len = 2#64)
                                rwa [hUL64] at this
                              have hLdU1 := pbt_gcd_u64_load_limb1 hWf' hInU hu2 hURo.1
                                (fperm% (pbt_red_unhide hmArHide) :
                                  (PbtU64ArrayAt limbsPtr st'.limbs ⋆ _) ml)
                              (try dsimp only); rw [hI0]; apply wp_load64_pbt hURo.2.2.2.2.1
                            fsteps_nogrp; ftactic => apply wp_load64_pbt hLdU1
                            fsteps_nogrp; ftactic =>
                              exact ⟨rfl, (pbt_gcd_two_limbs_val hInU.2 huPos huLe2).2 hu2⟩
                          · ftactic =>
                              have hu1 : u.len = 1 := by
                                have hne2 : u.len ≠ 2 := fun h2 =>
                                  (by assumption : BitVec.ofNat 64 u.len ≠ 2#64) (by rw [h2])
                                omega
                              exact ⟨rfl, pbt_gcd_u64_len1_val hInU.2 huPos huLe2 hu1⟩
                      · ftactic => rfl
                    · ftactic => rfl
                · ftactic =>
                    have hv0 : v.len = 0 := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
                    let ru : PbtNumModel := ⟨u.off, u.len, 0, 0⟩
                    obtain ⟨og0, og1, og2, og3, ⟨_, hMg1⟩, _, _, hmG⟩ := pbt_numSlot_store_steps ru
                      hURo.1 hURo.2.1 (by dsimp [ru]; omega) (by dsimp [ru]; omega)
                      (fperm% (pbt_red_unhide hmLHide) : (PbtNumSlot outGPtr ⋆ _) ml)
                    have hURo1 := pbtNumAt_to_ro (fperm% hMg1 : (PbtNumAt tmpPtr u ⋆ _) _)
                    have hmGHide := pbt_red_hide hmG; clear hmG hMg1 hmLHide
                    (try dsimp only); rw [hI0]; apply wp_load64_pbt hURo.2.2.2.2.1
                  fsteps_nogrp; ftactic => apply wp_store64_pbt og0
                  fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI0]; apply wp_load64_pbt hURo1.2.2.2.2.2.1
                  fsteps_nogrp; ftactic => apply wp_store64_pbt og1
                  fsteps_nogrp; ftactic => apply wp_store64_imm_pbt og2
                  fsteps_nogrp; ftactic =>
                    apply wp_store64_imm_pbt og3
                    have hGcdU : pbtLimbsVal (pbtNumSlice st'.limbs ru) = Nat.gcd va0 vb0 := by
                      have hvv0 : pbtLimbsVal (pbtNumSlice st'.limbs v) = 0 := by
                        simp [pbtNumSlice, hv0, pbtLimbsVal]
                      rwa [hvv0, Nat.gcd_zero_right] at hGcdEq
                    exact hQ 1#64 st' _ (Or.inl rfl) hWf' hExt' (fun _ => rfl)
                      (fun _ => ⟨by omega, ru, pbt_gcd_num_nonneg hInU, rfl, huMax, hGcdU,
                        by rw [pbt_numVal_nonneg_eq rfl, hGcdU],
                        pbt_gcd_close_ok hRm (fperm% (pbt_red_unhide hmGHide))⟩)
                      (fun h => absurd h (by decide))
            · intro J0 hJ0; sym => fsteps_nogrp; ftactic =>
              apply hJ0 (32 * (a.len + b.len) + 2) () _
              exact ⟨st, u0, v0, hWf, pbtArenaExtends_refl st, pbt_gcd_num_nonneg hInA,
                pbt_gcd_num_nonneg hInB, haPos, rfl, rfl, by dsimp [u0, maxL]; omega,
                by dsimp [v0, maxL]; omega,
                pbt_gcd_entry_steps (pbt_gcd_num_nonneg hInA) (pbt_gcd_num_nonneg hInB),
                by unfold pbtGcdArenaBound; dsimp [maxL]; omega, rfl,
                fperm% (pbt_red_unhide hmT1Hide)⟩
  · intro J0 hJ0; sym =>
      fsteps_nogrp
      ftactic => apply wp_load64_pbt hARo.2.2.2.2.2.1
      fsteps_nogrp
      · ftactic =>
          have ha0 := bv64_eq0_nat hARo.2.1 (by assumption)
          apply wp_load64_pbt hBRo.2.2.2.2.2.1
        fsteps_nogrp
        · ftactic =>
            have hb0 := bv64_eq0_nat hBRo.2.1 (by assumption)
            let rz : PbtNumModel := ⟨st.len, 0, 0, 0⟩
            obtain ⟨og0, og1, og2, og3, hmG⟩ := pbtNumSlot_store rz (by dsimp [rz]; omega)
              (by dsimp [rz]; omega) (by dsimp [rz]; omega) (by dsimp [rz]; omega)
              (fperm% (pbt_red_unhide hmEqHide) : (PbtNumSlot outGPtr ⋆ _) m)
            apply wp_load64_pbt hLdLen0
          fsteps_nogrp; ftactic => apply wp_store64_pbt og0
          fsteps_nogrp; ftactic => apply wp_store64_imm_pbt og1
          fsteps_nogrp; ftactic => apply wp_store64_imm_pbt og2
          fsteps_nogrp; ftactic =>
            apply wp_store64_imm_pbt og3
            exact hQ 1#64 st _ (Or.inl rfl) hWf (pbtArenaExtends_refl st) (fun _ => rfl)
              (fun _ => pbt_gcd_one_zero_post hRm (pbt_gcd_zero_both_in hWf) (by dsimp [rz]; omega)
                (by simp [pbtNumSlice, ha0, hb0, pbtLimbsVal]) (fperm% hmG))
              (fun h => absurd h (by decide))
        · ftactic => exact ⟨rfl, Or.inr (Nat.ne_of_gt (bv64_ne0_pos (by assumption)))⟩
      · ftactic => exact ⟨rfl, Or.inl (Nat.ne_of_gt (bv64_ne0_pos (by assumption)))⟩

/-! ## 4. `brep_pbt_reduce_hom_pt_wp` (`8h` — 100% TOTAL!) -/

private theorem pbt_arenaAt_split4_4 {arenaPtr : BitVec 64} {st : PbtArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtArenaAt arenaPtr st ⋆ R) m) :
    ∃ limbsPtr tmpPtr : BitVec 64,
      (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
       PbtNumSlot (tmpPtr + 128#64) ⋆ PbtNumSlot (tmpPtr + 160#64) ⋆
       PbtNumSlot (tmpPtr + 192#64) ⋆ PbtNumSlot (tmpPtr + 224#64) ⋆ R) m := by
  obtain ⟨limbsPtr, tmpPtr, _, _, _, hm8⟩ := pbtArenaAt_open8 hm
  have h1 : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
      PbtNumSlot (tmpPtr + 128#64) ⋆ PbtNumSlot (tmpPtr + 160#64) ⋆
      PbtNumSlot (tmpPtr + 192#64) ⋆ PbtNumSlot (tmpPtr + 224#64) ⋆ R) m := by
    have h4 := pbt_arenaPrefix4_close (arenaPtr := arenaPtr) (limbsPtr := limbsPtr)
      (tmpPtr := tmpPtr) (st := st)
      (R := PbtNumSlot (tmpPtr + 128#64) ⋆ PbtNumSlot (tmpPtr + 160#64) ⋆
            PbtNumSlot (tmpPtr + 192#64) ⋆ PbtNumSlot (tmpPtr + 224#64) ⋆ R) (fperm% hm8)
    exact fperm% h4
  exact ⟨limbsPtr, tmpPtr, h1⟩

private theorem pbt_arenaAt_join4_4 {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : PbtArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
           PbtNumSlot (tmpPtr + 128#64) ⋆ PbtNumSlot (tmpPtr + 160#64) ⋆
           PbtNumSlot (tmpPtr + 192#64) ⋆ PbtNumSlot (tmpPtr + 224#64) ⋆ R) m) :
    (PbtArenaAt arenaPtr st ⋆ R) m := by
  have h4 := pbt_arenaPrefix4_open (fperm% hm : (PbtArenaPrefixAt _ _ _ _ 4 ⋆ _) m)
  exact pbtArenaAt_close8 (fperm% h4)

private theorem pbt_arenaPrefix4_to_2 {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : PbtArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ R) m) :
    (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 2 ⋆
     PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆ R) m := by
  have h4 := pbt_arenaPrefix4_open hm
  have h2 := pbt_arenaPrefix2_close
    (R := PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆ R) (fperm% h4)
  exact fperm% h2

private theorem pbt_arenaPrefix2_to_4 {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : PbtArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 2 ⋆
           PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆ R) m) :
    (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ R) m := by
  have h2 := pbt_arenaPrefix2_open
    (fperm% hm : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 2 ⋆ _) m)
  exact pbt_arenaPrefix4_close (fperm% h2)

private theorem pbt_num_eq_one_of_len1_limb1 {limbs : List Nat} {n : PbtNumModel}
    (hWf : PbtNumWf limbs n) (hLen1 : n.len = 1)
    (hLimb1 : limbs[n.off]'(by have := hWf.1; have := hWf.2.1; omega) = 1) :
    pbtLimbsVal (pbtNumSlice limbs n) = 1 := by
  have hSl : pbtNumSlice limbs n = [1] := by
    apply List.ext_getElem (by rw [pbtNumSlice_length hWf.1 hWf.2.1, hLen1]; rfl)
    intro k hk1 _
    have hk0 : k = 0 := by rw [pbtNumSlice_length hWf.1 hWf.2.1, hLen1] at hk1; omega
    subst hk0; simp [pbtNumSlice, hLimb1]
  rw [hSl]; simp [pbtLimbsVal]

private theorem pbt_num_ne_one_of_not_len1_limb1 {limbs : List Nat} {n : PbtNumModel}
    (hWf : PbtNumWf limbs n) (hPos : 0 < n.len)
    (hNot : ¬ (n.len = 1 ∧ limbs[n.off]'(by have := hWf.1; have := hWf.2.1; omega) = 1)) :
    1 < pbtLimbsVal (pbtNumSlice limbs n) := by
  have hValPos := pbtNumVal_mag_pos hWf hPos
  by_cases h1 : n.len = 1
  · have hSl : pbtNumSlice limbs n = [limbs[n.off]'(by have := hWf.1; have := hWf.2.1; omega)] := by
      have hLen := pbtNumSlice_length hWf.1 hWf.2.1
      apply List.ext_getElem (by rw [hLen]; simp [h1])
      intro k hk1 _
      have hk0 : k = 0 := by rw [hLen, h1] at hk1; omega
      subst hk0; simp [pbtNumSlice]
    rw [hSl] at hValPos ⊢; simp [pbtLimbsVal] at hValPos ⊢
    have hne : limbs[n.off]'(by have := hWf.1; have := hWf.2.1; omega) ≠ 1 :=
      fun heq => hNot ⟨h1, heq⟩
    omega
  · have hge := pbtLimbsVal_ge_pow_of_wf hWf hPos
    have hpow : pbtLimbBase ^ 1 ≤ pbtLimbBase ^ (n.len - 1) :=
      Nat.pow_le_pow_right (by unfold pbtLimbBase; omega) (by omega)
    unfold pbtLimbBase at hpow hge; omega

private theorem pbt_numVal_natAbs_eq {limbs : List Nat} {n : PbtNumModel} :
    (pbtNumVal limbs n).natAbs = pbtLimbsVal (pbtNumSlice limbs n) := by
  unfold pbtNumVal; split <;> simp

private theorem pbt_gcdArenaBound_mono {a b L : Nat} (ha : a ≤ L) (hb : b ≤ L) :
    pbtGcdArenaBound a b ≤ pbtGcdArenaBound L L := by
  unfold pbtGcdArenaBound
  have h1 : 32 * (a + b) + 2 ≤ 32 * (L + L) + 2 := by omega
  have h2 : 2 * max a b + 1 ≤ 2 * max L L + 1 := by omega
  have h3 := Nat.mul_le_mul h1 h2; omega

private theorem pbt_divArenaBound_mono {a b L : Nat} (ha : a ≤ L) (hb : b ≤ L) :
    pbtDivArenaBound a b ≤ pbtDivArenaBound L L := by
  unfold pbtDivArenaBound; omega

private theorem pbt_reduce_copy4_prep {arenaPtr limbsPtr tmpPtr ptPtr : BitVec 64}
    {st7 : PbtArenaState} {pt : PbtHomPtModel} {g3 qx qy qz qw : PbtNumModel}
    {R : Mem 64 → Prop} {mR m7 : Mem 64} (hRm : R mR)
    (hm7 : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st7 2 ⋆
            PbtNumAt (tmpPtr + 64#64) qw ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆
            PbtNumAt (tmpPtr + 128#64) g3 ⋆ PbtNumAt (tmpPtr + 160#64) qx ⋆
            PbtNumAt (tmpPtr + 192#64) qy ⋆ PbtNumAt (tmpPtr + 224#64) qz ⋆
            PbtHomPtAt ptPtr pt ⋆ Eq mR) m7) :
    let rx : PbtNumModel := ⟨qx.off, qx.len, qx.neg, 0⟩
    let ry : PbtNumModel := ⟨qy.off, qy.len, qy.neg, 0⟩
    let rz : PbtNumModel := ⟨qz.off, qz.len, qz.neg, 0⟩
    let rw' : PbtNumModel := ⟨qw.off, qw.len, qw.neg, 0⟩
    let m1 := storeMem m7 i64 ptPtr (BitVec.ofNat 64 qx.off)
    let m2 := storeMem m1 i64 (ptPtr + 8#64) (BitVec.ofNat 64 qx.len)
    let m3 := storeMem m2 i64 (ptPtr + 16#64) (BitVec.ofNat 64 qx.neg)
    let m4 := storeMem m3 i64 (ptPtr + 24#64) 0#64
    let m5 := storeMem m4 i64 (ptPtr + 32#64) (BitVec.ofNat 64 qy.off)
    let m6 := storeMem m5 i64 (ptPtr + 32#64 + 8#64) (BitVec.ofNat 64 qy.len)
    let m7' := storeMem m6 i64 (ptPtr + 32#64 + 16#64) (BitVec.ofNat 64 qy.neg)
    let m8 := storeMem m7' i64 (ptPtr + 32#64 + 24#64) 0#64
    let m9 := storeMem m8 i64 (ptPtr + 64#64) (BitVec.ofNat 64 qz.off)
    let m10 := storeMem m9 i64 (ptPtr + 64#64 + 8#64) (BitVec.ofNat 64 qz.len)
    let m11 := storeMem m10 i64 (ptPtr + 64#64 + 16#64) (BitVec.ofNat 64 qz.neg)
    let m12 := storeMem m11 i64 (ptPtr + 64#64 + 24#64) 0#64
    let m13 := storeMem m12 i64 (ptPtr + 96#64) (BitVec.ofNat 64 qw.off)
    let m14 := storeMem m13 i64 (ptPtr + 96#64 + 8#64) (BitVec.ofNat 64 qw.len)
    let m15 := storeMem m14 i64 (ptPtr + 96#64 + 16#64) (BitVec.ofNat 64 qw.neg)
    let m16 := storeMem m15 i64 (ptPtr + 96#64 + 24#64) 0#64
    loadVal m7 i64 (tmpPtr + 160#64) = some (BitVec.ofNat 64 qx.off) ∧ storeOk m7 i64 ptPtr ∧
    loadVal m1 i64 (tmpPtr + 160#64 + 8#64) = some (BitVec.ofNat 64 qx.len) ∧
    storeOk m1 i64 (ptPtr + 8#64) ∧
    loadVal m2 i64 (tmpPtr + 160#64 + 16#64) = some (BitVec.ofNat 64 qx.neg) ∧
    storeOk m2 i64 (ptPtr + 16#64) ∧ storeOk m3 i64 (ptPtr + 24#64) ∧
    loadVal m4 i64 (tmpPtr + 192#64) = some (BitVec.ofNat 64 qy.off) ∧
    storeOk m4 i64 (ptPtr + 32#64) ∧
    loadVal m5 i64 (tmpPtr + 192#64 + 8#64) = some (BitVec.ofNat 64 qy.len) ∧
    storeOk m5 i64 (ptPtr + 32#64 + 8#64) ∧
    loadVal m6 i64 (tmpPtr + 192#64 + 16#64) = some (BitVec.ofNat 64 qy.neg) ∧
    storeOk m6 i64 (ptPtr + 32#64 + 16#64) ∧ storeOk m7' i64 (ptPtr + 32#64 + 24#64) ∧
    loadVal m8 i64 (tmpPtr + 224#64) = some (BitVec.ofNat 64 qz.off) ∧
    storeOk m8 i64 (ptPtr + 64#64) ∧
    loadVal m9 i64 (tmpPtr + 224#64 + 8#64) = some (BitVec.ofNat 64 qz.len) ∧
    storeOk m9 i64 (ptPtr + 64#64 + 8#64) ∧
    loadVal m10 i64 (tmpPtr + 224#64 + 16#64) = some (BitVec.ofNat 64 qz.neg) ∧
    storeOk m10 i64 (ptPtr + 64#64 + 16#64) ∧ storeOk m11 i64 (ptPtr + 64#64 + 24#64) ∧
    loadVal m12 i64 (tmpPtr + 64#64) = some (BitVec.ofNat 64 qw.off) ∧
    storeOk m12 i64 (ptPtr + 96#64) ∧
    loadVal m13 i64 (tmpPtr + 64#64 + 8#64) = some (BitVec.ofNat 64 qw.len) ∧
    storeOk m13 i64 (ptPtr + 96#64 + 8#64) ∧
    loadVal m14 i64 (tmpPtr + 64#64 + 16#64) = some (BitVec.ofNat 64 qw.neg) ∧
    storeOk m14 i64 (ptPtr + 96#64 + 16#64) ∧ storeOk m15 i64 (ptPtr + 96#64 + 24#64) ∧
    (PbtArenaAt arenaPtr st7 ⋆ PbtHomPtAt ptPtr ⟨rx, ry, rz, rw'⟩ ⋆ R) m16 := by
  let rx : PbtNumModel := ⟨qx.off, qx.len, qx.neg, 0⟩
  let ry : PbtNumModel := ⟨qy.off, qy.len, qy.neg, 0⟩
  let rz : PbtNumModel := ⟨qz.off, qz.len, qz.neg, 0⟩
  let rw' : PbtNumModel := ⟨qw.off, qw.len, qw.neg, 0⟩
  have hRxRo := pbtNumAt_to_ro (fperm% hm7 : (PbtNumAt (tmpPtr + 160#64) qx ⋆ _) m7)
  have hRyRo := pbtNumAt_to_ro (fperm% hm7 : (PbtNumAt (tmpPtr + 192#64) qy ⋆ _) m7)
  have hRzRo := pbtNumAt_to_ro (fperm% hm7 : (PbtNumAt (tmpPtr + 224#64) qz ⋆ _) m7)
  have hRwRo := pbtNumAt_to_ro (fperm% hm7 : (PbtNumAt (tmpPtr + 64#64) qw ⋆ _) m7)
  have hS1 := pbtNumAt_to_slot_sep (fperm% [PbtHomPtAt] hm7 : (PbtNumAt ptPtr pt.x ⋆ _) m7)
  have hS2 := pbtNumAt_to_slot_sep (fperm% hS1 : (PbtNumAt (ptPtr + 32#64) pt.y ⋆ _) m7)
  have hS3 := pbtNumAt_to_slot_sep (fperm% hS2 : (PbtNumAt (ptPtr + 64#64) pt.z ⋆ _) m7)
  have hS4 := pbtNumAt_to_slot_sep (fperm% hS3 : (PbtNumAt (ptPtr + 96#64) pt.w ⋆ _) m7)
  obtain ⟨ox0, ox1, ox2, ox3, ⟨_, hMx1⟩, ⟨_, hMx2⟩, _, hmX⟩ :=
    pbt_numSlot_store_steps rx hRxRo.1 hRxRo.2.1 hRxRo.2.2.1 (by dsimp [rx]; omega)
      (fperm% hS4 : (PbtNumSlot ptPtr ⋆ _) m7)
  obtain ⟨oy0, oy1, oy2, oy3, ⟨_, hMy1⟩, ⟨_, hMy2⟩, _, hmY⟩ :=
    pbt_numSlot_store_steps ry hRyRo.1 hRyRo.2.1 hRyRo.2.2.1 (by dsimp [ry]; omega)
      (fperm% hmX : (PbtNumSlot (ptPtr + 32#64) ⋆ _) _)
  obtain ⟨oz0, oz1, oz2, oz3, ⟨_, hMz1⟩, ⟨_, hMz2⟩, _, hmZ⟩ :=
    pbt_numSlot_store_steps rz hRzRo.1 hRzRo.2.1 hRzRo.2.2.1 (by dsimp [rz]; omega)
      (fperm% hmY : (PbtNumSlot (ptPtr + 64#64) ⋆ _) _)
  obtain ⟨ow0, ow1, ow2, ow3, ⟨_, hMw1⟩, ⟨_, hMw2⟩, _, hmW⟩ :=
    pbt_numSlot_store_steps rw' hRwRo.1 hRwRo.2.1 hRwRo.2.2.1 (by dsimp [rw']; omega)
      (fperm% hmZ : (PbtNumSlot (ptPtr + 96#64) ⋆ _) _)
  have hD3 := pbtNumAt_to_slot_sep (fperm% hmW : (PbtNumAt (tmpPtr + 128#64) g3 ⋆ _) _)
  have hD4 := pbtNumAt_to_slot_sep (fperm% hD3 : (PbtNumAt (tmpPtr + 160#64) qx ⋆ _) _)
  have hD5 := pbtNumAt_to_slot_sep (fperm% hD4 : (PbtNumAt (tmpPtr + 192#64) qy ⋆ _) _)
  have hD6 := pbtNumAt_to_slot_sep (fperm% hD5 : (PbtNumAt (tmpPtr + 224#64) qz ⋆ _) _)
  have hD7 := pbtNumAt_to_slot_sep (fperm% hD6 : (PbtNumAt (tmpPtr + 64#64) qw ⋆ _) _)
  have hA := pbt_arenaAt_join4_4 (fperm% (pbt_arenaPrefix2_to_4 (fperm% hD7)))
  have hP : (PbtArenaAt arenaPtr st7 ⋆ PbtHomPtAt ptPtr ⟨rx, ry, rz, rw'⟩ ⋆ Eq mR)
      (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
        (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m7
        i64 ptPtr (BitVec.ofNat 64 qx.off)) i64 (ptPtr + 8#64) (BitVec.ofNat 64 qx.len))
        i64 (ptPtr + 16#64) (BitVec.ofNat 64 qx.neg)) i64 (ptPtr + 24#64) 0#64)
        i64 (ptPtr + 32#64) (BitVec.ofNat 64 qy.off))
        i64 (ptPtr + 32#64 + 8#64) (BitVec.ofNat 64 qy.len))
        i64 (ptPtr + 32#64 + 16#64) (BitVec.ofNat 64 qy.neg)) i64 (ptPtr + 32#64 + 24#64) 0#64)
        i64 (ptPtr + 64#64) (BitVec.ofNat 64 qz.off))
        i64 (ptPtr + 64#64 + 8#64) (BitVec.ofNat 64 qz.len))
        i64 (ptPtr + 64#64 + 16#64) (BitVec.ofNat 64 qz.neg)) i64 (ptPtr + 64#64 + 24#64) 0#64)
        i64 (ptPtr + 96#64) (BitVec.ofNat 64 qw.off))
        i64 (ptPtr + 96#64 + 8#64) (BitVec.ofNat 64 qw.len))
        i64 (ptPtr + 96#64 + 16#64) (BitVec.ofNat 64 qw.neg))
        i64 (ptPtr + 96#64 + 24#64) 0#64) := by
    unfold PbtHomPtAt; exact fperm% hA
  have hmFin := sep_eq_to_pred_pbt hRm (fperm% hP : (_ ⋆ Eq mR) _)
  exact ⟨hRxRo.2.2.2.2.1, ox0,
    (pbtNumAt_to_ro (fperm% hMx1 : (PbtNumAt (tmpPtr + 160#64) qx ⋆ _) _)).2.2.2.2.2.1, ox1,
    (pbtNumAt_to_ro (fperm% hMx2 : (PbtNumAt (tmpPtr + 160#64) qx ⋆ _) _)).2.2.2.2.2.2.1, ox2, ox3,
    (pbtNumAt_to_ro (fperm% hmX : (PbtNumAt (tmpPtr + 192#64) qy ⋆ _) _)).2.2.2.2.1, oy0,
    (pbtNumAt_to_ro (fperm% hMy1 : (PbtNumAt (tmpPtr + 192#64) qy ⋆ _) _)).2.2.2.2.2.1, oy1,
    (pbtNumAt_to_ro (fperm% hMy2 : (PbtNumAt (tmpPtr + 192#64) qy ⋆ _) _)).2.2.2.2.2.2.1, oy2, oy3,
    (pbtNumAt_to_ro (fperm% hmY : (PbtNumAt (tmpPtr + 224#64) qz ⋆ _) _)).2.2.2.2.1, oz0,
    (pbtNumAt_to_ro (fperm% hMz1 : (PbtNumAt (tmpPtr + 224#64) qz ⋆ _) _)).2.2.2.2.2.1, oz1,
    (pbtNumAt_to_ro (fperm% hMz2 : (PbtNumAt (tmpPtr + 224#64) qz ⋆ _) _)).2.2.2.2.2.2.1, oz2, oz3,
    (pbtNumAt_to_ro (fperm% hmZ : (PbtNumAt (tmpPtr + 64#64) qw ⋆ _) _)).2.2.2.2.1, ow0,
    (pbtNumAt_to_ro (fperm% hMw1 : (PbtNumAt (tmpPtr + 64#64) qw ⋆ _) _)).2.2.2.2.2.1, ow1,
    (pbtNumAt_to_ro (fperm% hMw2 : (PbtNumAt (tmpPtr + 64#64) qw ⋆ _) _)).2.2.2.2.2.2.1, ow2, ow3,
    hmFin⟩

private theorem pbt_reduce_div_call {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr limbsPtr tmpPtr coordPtr outSlot : BitVec 64}
    {stK : PbtArenaState} {coord g3 : PbtNumModel} {F : Mem 64 → Prop} {mK : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hDivEx : Γ.Has "brep_pbt_bi_divexact" brepPbtBiDivexactSpec)
    (hInC : PbtNumInArena stK coord) (hInG : PbtNumInArena stK g3)
    (hEx : 0 < g3.len ∧ pbtNumVal stK.limbs g3 ∣ pbtNumVal stK.limbs coord)
    (hm : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr stK 2 ⋆ PbtNumSlot outSlot ⋆ F) mK)
    (hRo : ∀ mF, F mF → PbtNumRoAt coordPtr coord mF ∧ PbtNumRoAt (tmpPtr + 128#64) g3 mF)
    (hCap : ∀ st' m', st'.Wf → stK.Extends st' →
      ¬ (coord.len ≤ pbtMaxCount ∧ g3.len ≤ pbtMaxCount ∧
         pbtDivArenaBound coord.len g3.len ≤ stK.cap - stK.len) →
      (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 2 ⋆ PbtNumSlot outSlot ⋆ F) m' →
      wp Γ Q X (k (5#64, ())) m')
    (hOk : ∀ st' q m', st'.Wf → stK.Extends st' →
      st'.len ≤ stK.len + pbtDivArenaBound coord.len g3.len →
      PbtNumInArena st' q →
      pbtNumVal st'.limbs q = pbtNumVal stK.limbs coord / pbtNumVal stK.limbs g3 →
      (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 2 ⋆ PbtNumAt outSlot q ⋆ F) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_pbt_bi_divexact"
      (Arg.var arenaPtr, Arg.var coordPtr,
        Arg.var (tmpPtr + 128#64), Arg.var outSlot, ()) k) mK := by
  apply wp_call_of_spec; apply hDivEx; dsimp only [vals, Arg.val, brepPbtBiDivexactSpec]
  refine ⟨limbsPtr, tmpPtr, stK, coord, g3, F, hInC, hInG, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' hRc6 hTot h1 hFail
  rcases hRc with rfl | rfl | rfl
  · obtain ⟨_, hStLe, q, hInQ, _, _, hQDiv, hm'⟩ := h1 rfl
    exact hOk st' q m' hWf' hExt' hStLe hInQ hQDiv hm'
  · exact hCap st' m' hWf' hExt' (fun hRm => absurd (hTot hEx hRm) (by decide)) (hFail (by decide))
  · exact absurd hEx (hRc6 rfl)

private theorem pbt_reduce_gcd_call {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr limbsPtr tmpPtr aPtr bPtr outSlot : BitVec 64}
    {stK : PbtArenaState} {a b : PbtNumModel} {F : Mem 64 → Prop} {mK : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hGcd : Γ.Has "brep_pbt_bi_gcd" brepPbtBiGcdSpec)
    (hInA : PbtNumInArena stK a) (hInB : PbtNumInArena stK b)
    (hm : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr stK 4 ⋆ PbtNumSlot outSlot ⋆ F) mK)
    (hRo : ∀ mF, F mF → PbtNumRoAt aPtr a mF ∧ PbtNumRoAt bPtr b mF)
    (hCap : ∀ st' m', st'.Wf → stK.Extends st' →
      ¬ (a.len ≤ pbtMaxCount ∧ b.len ≤ pbtMaxCount ∧
         pbtGcdArenaBound a.len b.len ≤ stK.cap - stK.len) →
      (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ PbtNumSlot outSlot ⋆ F) m' →
      wp Γ Q X (k (5#64, ())) m')
    (hOk : ∀ st' g m', st'.Wf → stK.Extends st' →
      st'.len ≤ stK.len + pbtGcdArenaBound a.len b.len →
      PbtNumInArena st' g → g.neg = 0 → g.len ≤ max a.len b.len →
      pbtLimbsVal (pbtNumSlice st'.limbs g) =
        Nat.gcd (pbtLimbsVal (pbtNumSlice stK.limbs a)) (pbtLimbsVal (pbtNumSlice stK.limbs b)) →
      pbtNumVal st'.limbs g =
        ((Nat.gcd (pbtLimbsVal (pbtNumSlice stK.limbs a))
                  (pbtLimbsVal (pbtNumSlice stK.limbs b)) : Nat) : Int) →
      (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ PbtNumAt outSlot g ⋆ F) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_pbt_bi_gcd"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outSlot, ()) k) mK := by
  apply wp_call_of_spec; apply hGcd; dsimp only [vals, Arg.val, brepPbtBiGcdSpec]
  refine ⟨limbsPtr, tmpPtr, stK, a, b, F, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' hTot h1 hFail
  rcases hRc with rfl | rfl
  · obtain ⟨hStLe, g, hInG, hgNeg, hgLen, hgVal, hgInt, hm'⟩ := h1 rfl
    exact hOk st' g m' hWf' hExt' hStLe hInG hgNeg hgLen hgVal hgInt hm'
  · exact hCap st' m' hWf' hExt' (fun hRm => absurd (hTot hRm) (by decide)) (hFail rfl)

private theorem pbt_reduce_load_lmb_at {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : PbtArenaState} {g : PbtNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hInG : PbtNumInArena st g) (hgPos : 0 < g.len) (hOff64 : g.off < 2 ^ 64)
    (hm : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ F) m) :
    have hIdx : g.off < st.limbs.length := by have := hInG.2.1; have := hInG.2.2.1; omega
    loadVal m i64 arenaPtr = some limbsPtr ∧
    loadVal m i64 (limbsPtr + BitVec.ofNat 64 g.off * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (st.limbs[g.off]'hIdx)) ∧
    st.limbs[g.off]'hIdx < 2 ^ 64 := by
  have h4 := pbt_arenaPrefix4_open hm
  obtain ⟨_, hA⟩ := pbtArenaLimbsAt_open (fperm% h4 : (PbtArenaLimbsAt _ _ _ _ ⋆ _) m)
  have hIdx : g.off < st.limbs.length := by have := hInG.2.1; have := hInG.2.2.1; omega
  refine ⟨?_, ?_, ?_⟩
  · simpa using loadVal_array64 (i := 0) (by simp) (fperm% hA : (array64 arenaPtr _ ⋆ _) m)
  · rw [bv64_mul8_pbt, bv64_ofNat_toNat_pbt hOff64]
    exact pbtU64ArrayAt_load hIdx (fperm% hA : (PbtU64ArrayAt limbsPtr st.limbs ⋆ _) m)
  · have := hInG.2.2.2.2.2.1 0 hgPos
    rw [Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx,
      Option.getD_some] at this; unfold pbtLimbBase at this; omega

private theorem pbt_reduce_res_eq_valid {st st3 st4 st5 st6 st7 : PbtArenaState}
    {pt : PbtHomPtModel} {g3 qx qy qz qw : PbtNumModel}
    (hWf4 : st4.Wf) (hWf5 : st5.Wf) (hWf6 : st6.Wf) (hWf7 : st7.Wf)
    (hExt5 : st4.Extends st5) (hExt6 : st5.Extends st6) (hExt7 : st6.Extends st7)
    (hInQx : PbtNumInArena st4 qx) (hInQy : PbtNumInArena st5 qy)
    (hInQz : PbtNumInArena st6 qz) (hInQw : PbtNumInArena st7 qw)
    (hPtValid3 : (pt.toHomPt3 st.limbs).Valid)
    (hGcdGt1 : 1 < pbtHomPtGcd (pt.toHomPt3 st.limbs))
    (hg3IntEq : pbtNumVal st3.limbs g3 = (pbtHomPtGcd (pt.toHomPt3 st.limbs) : Int))
    (hG3_4V : pbtNumVal st4.limbs g3 = pbtNumVal st3.limbs g3)
    (hG3_5V : pbtNumVal st5.limbs g3 = pbtNumVal st4.limbs g3)
    (hG3_6V : pbtNumVal st6.limbs g3 = pbtNumVal st5.limbs g3)
    (hX3V : pbtNumVal st3.limbs pt.x = pbtNumVal st.limbs pt.x)
    (hY4V : pbtNumVal st4.limbs pt.y = pbtNumVal st.limbs pt.y)
    (hZ5V : pbtNumVal st5.limbs pt.z = pbtNumVal st.limbs pt.z)
    (hW6V : pbtNumVal st6.limbs pt.w = pbtNumVal st.limbs pt.w)
    (hQxDiv : pbtNumVal st4.limbs qx = pbtNumVal st3.limbs pt.x / pbtNumVal st3.limbs g3)
    (hQyDiv : pbtNumVal st5.limbs qy = pbtNumVal st4.limbs pt.y / pbtNumVal st4.limbs g3)
    (hQzDiv : pbtNumVal st6.limbs qz = pbtNumVal st5.limbs pt.z / pbtNumVal st5.limbs g3)
    (hQwDiv : pbtNumVal st7.limbs qw = pbtNumVal st6.limbs pt.w / pbtNumVal st6.limbs g3) :
    let resPt : PbtHomPtModel :=
      ⟨⟨qx.off, qx.len, qx.neg, 0⟩, ⟨qy.off, qy.len, qy.neg, 0⟩,
       ⟨qz.off, qz.len, qz.neg, 0⟩, ⟨qw.off, qw.len, qw.neg, 0⟩⟩
    PbtHomPtValidInArena st7 resPt ∧
    resPt.toHomPt3 st7.limbs = pbtReduceHomPt (pt.toHomPt3 st.limbs) := by
  have ⟨hInQx7, hQx7V⟩ := pbtNumInArena_extends hWf4 hWf7
    (pbtArenaExtends_trans hExt5 (pbtArenaExtends_trans hExt6 hExt7)) hInQx
  have ⟨hInQy7, hQy7V⟩ := pbtNumInArena_extends hWf5 hWf7
    (pbtArenaExtends_trans hExt6 hExt7) hInQy
  have ⟨hInQz7, hQz7V⟩ := pbtNumInArena_extends hWf6 hWf7 hExt7 hInQz
  have hResValEq : (PbtHomPtModel.mk ⟨qx.off, qx.len, qx.neg, 0⟩ ⟨qy.off, qy.len, qy.neg, 0⟩
      ⟨qz.off, qz.len, qz.neg, 0⟩ ⟨qw.off, qw.len, qw.neg, 0⟩).toHomPt3 st7.limbs =
      pbtReduceHomPt (pt.toHomPt3 st.limbs) := by
    unfold pbtReduceHomPt
    have hNLe1 : ¬ pbtHomPtGcd (pt.toHomPt3 st.limbs) ≤ 1 := by omega
    simp only [hNLe1, ↓reduceIte]
    unfold PbtHomPtModel.toHomPt3; dsimp only
    have hpx : pbtNumVal st7.limbs ⟨qx.off, qx.len, qx.neg, 0⟩ =
        pbtNumVal st.limbs pt.x / (pbtHomPtGcd (pt.toHomPt3 st.limbs) : Int) := by
      change pbtNumVal st7.limbs qx = _; rw [hQx7V, hQxDiv, hX3V, hg3IntEq]
    have hpy : pbtNumVal st7.limbs ⟨qy.off, qy.len, qy.neg, 0⟩ =
        pbtNumVal st.limbs pt.y / (pbtHomPtGcd (pt.toHomPt3 st.limbs) : Int) := by
      change pbtNumVal st7.limbs qy = _; rw [hQy7V, hQyDiv, hY4V, hG3_4V, hg3IntEq]
    have hpz : pbtNumVal st7.limbs ⟨qz.off, qz.len, qz.neg, 0⟩ =
        pbtNumVal st.limbs pt.z / (pbtHomPtGcd (pt.toHomPt3 st.limbs) : Int) := by
      change pbtNumVal st7.limbs qz = _; rw [hQz7V, hQzDiv, hZ5V, hG3_5V, hG3_4V, hg3IntEq]
    have hpw : pbtNumVal st7.limbs ⟨qw.off, qw.len, qw.neg, 0⟩ =
        pbtNumVal st.limbs pt.w / (pbtHomPtGcd (pt.toHomPt3 st.limbs) : Int) := by
      change pbtNumVal st7.limbs qw = _; rw [hQwDiv, hW6V, hG3_6V, hG3_5V, hG3_4V, hg3IntEq]
    rw [hpx, hpy, hpz, hpw]; rfl
  have hQwGt0 : 0 < pbtNumVal st7.limbs qw := by
    have hRedV := (pbt_reduce_hom_pt_val_eq _ hPtValid3).2.2.1
    rw [← hResValEq] at hRedV; exact hRedV
  have hQwValid : 0 < qw.len ∧ qw.neg = 0 := (pbtNumVal_gt_zero_iff hInQw.2).mp hQwGt0
  exact ⟨⟨⟨hInQx7, hInQy7, hInQz7, hInQw⟩, hQwValid.1, hQwValid.2⟩, hResValEq⟩

private theorem pbt_reduce_w1_gcd_one {st : PbtArenaState} {pt : PbtHomPtModel}
    (hInW : PbtNumInArena st pt.w) (hwPos : 0 < pt.w.len) (hwLen1 : pt.w.len = 1)
    (hBv1 : BitVec.ofNat 64
      (st.limbs[pt.w.off]'(by have := hInW.2.1; have := hInW.2.2.1; omega)) = 1#64) :
    pbtHomPtGcd (pt.toHomPt3 st.limbs) = 1 := by
  have hLmb1 : st.limbs[pt.w.off]'(by have := hInW.2.1; have := hInW.2.2.1; omega) = 1 :=
    bv64_eq1_nat (by
      have := hInW.2.2.2.2.2.1 0 (by omega)
      rw [Nat.add_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by have := hInW.2.1; have := hInW.2.2.1; omega),
        Option.getD_some] at this; unfold pbtLimbBase at this; omega) hBv1
  have hWOne := pbt_num_eq_one_of_len1_limb1 hInW.2 hwLen1 hLmb1
  unfold pbtHomPtGcd PbtHomPtModel.toHomPt3; dsimp only
  rw [pbt_numVal_natAbs_eq, hWOne, Nat.gcd_one_left, Nat.gcd_one_left, Nat.gcd_one_left]

private theorem pbt_reduce_g2_g3_pos {st st1 st2 : PbtArenaState} {pt : PbtHomPtModel}
    {g1 g2 : PbtNumModel} (hInW : PbtNumInArena st pt.w) (hwPos : 0 < pt.w.len)
    (hY1V : pbtNumVal st1.limbs pt.y = pbtNumVal st.limbs pt.y)
    (hg1Val : pbtLimbsVal (pbtNumSlice st1.limbs g1) =
      Nat.gcd (pbtLimbsVal (pbtNumSlice st.limbs pt.w))
              (pbtLimbsVal (pbtNumSlice st.limbs pt.x)))
    (hg2Val : pbtLimbsVal (pbtNumSlice st2.limbs g2) =
      Nat.gcd (pbtLimbsVal (pbtNumSlice st1.limbs g1))
              (pbtLimbsVal (pbtNumSlice st1.limbs pt.y))) :
    pbtLimbsVal (pbtNumSlice st2.limbs g2) =
      Nat.gcd (Nat.gcd (pbtLimbsVal (pbtNumSlice st.limbs pt.w))
                       (pbtLimbsVal (pbtNumSlice st.limbs pt.x)))
              (pbtLimbsVal (pbtNumSlice st.limbs pt.y)) ∧ 0 < g2.len := by
  have hg2Eq : pbtLimbsVal (pbtNumSlice st2.limbs g2) =
      Nat.gcd (Nat.gcd (pbtLimbsVal (pbtNumSlice st.limbs pt.w))
                       (pbtLimbsVal (pbtNumSlice st.limbs pt.x)))
              (pbtLimbsVal (pbtNumSlice st.limbs pt.y)) := by
    rw [hg2Val, hg1Val]
    have hYSl : pbtLimbsVal (pbtNumSlice st1.limbs pt.y) =
        pbtLimbsVal (pbtNumSlice st.limbs pt.y) := by
      have := congrArg Int.natAbs hY1V; rwa [pbt_numVal_natAbs_eq, pbt_numVal_natAbs_eq] at this
    rw [hYSl]
  refine ⟨hg2Eq, Classical.byContradiction fun h0 => ?_⟩
  have h1 : 0 < pbtLimbsVal (pbtNumSlice st2.limbs g2) := by
    rw [hg2Eq]; exact Nat.gcd_pos_of_pos_left _
      (Nat.gcd_pos_of_pos_left _ (pbtNumVal_mag_pos hInW.2 hwPos))
  have hl0 : g2.len = 0 := by omega
  simp [pbtNumSlice, hl0, pbtLimbsVal] at h1

private theorem pbt_reduce_g3_eq_pos {st st2 st3 : PbtArenaState} {pt : PbtHomPtModel}
    {g2 g3 : PbtNumModel} (hInW : PbtNumInArena st pt.w)
    (hwPos : 0 < pt.w.len) (hwNeg0 : pt.w.neg = 0)
    (hZ2V : pbtNumVal st2.limbs pt.z = pbtNumVal st.limbs pt.z)
    (hg2Eq : pbtLimbsVal (pbtNumSlice st2.limbs g2) =
      Nat.gcd (Nat.gcd (pbtLimbsVal (pbtNumSlice st.limbs pt.w))
                       (pbtLimbsVal (pbtNumSlice st.limbs pt.x)))
              (pbtLimbsVal (pbtNumSlice st.limbs pt.y)))
    (hg3Val : pbtLimbsVal (pbtNumSlice st3.limbs g3) =
      Nat.gcd (pbtLimbsVal (pbtNumSlice st2.limbs g2))
              (pbtLimbsVal (pbtNumSlice st2.limbs pt.z)))
    (hg3IntVal : pbtNumVal st3.limbs g3 = (pbtLimbsVal (pbtNumSlice st3.limbs g3) : Int)) :
    pbtLimbsVal (pbtNumSlice st3.limbs g3) = pbtHomPtGcd (pt.toHomPt3 st.limbs) ∧
    pbtNumVal st3.limbs g3 = (pbtHomPtGcd (pt.toHomPt3 st.limbs) : Int) ∧ 0 < g3.len := by
  have hg3IsGcd : pbtLimbsVal (pbtNumSlice st3.limbs g3) =
      pbtHomPtGcd (pt.toHomPt3 st.limbs) := by
    rw [hg3Val, hg2Eq]
    have hZSl : pbtLimbsVal (pbtNumSlice st2.limbs pt.z) =
        pbtLimbsVal (pbtNumSlice st.limbs pt.z) := by
      have := congrArg Int.natAbs hZ2V; rwa [pbt_numVal_natAbs_eq, pbt_numVal_natAbs_eq] at this
    rw [hZSl]; unfold pbtHomPtGcd PbtHomPtModel.toHomPt3; dsimp only
    rw [pbt_numVal_natAbs_eq, pbt_numVal_natAbs_eq, pbt_numVal_natAbs_eq, pbt_numVal_natAbs_eq]
  refine ⟨hg3IsGcd, by rw [hg3IntVal, hg3IsGcd], Classical.byContradiction fun h0 => ?_⟩
  have h1 : 0 < pbtLimbsVal (pbtNumSlice st3.limbs g3) := by
    rw [hg3IsGcd]; exact pbtHomPtGcd_pos (by
      unfold HomPt3.Valid PbtHomPtModel.toHomPt3; dsimp only
      exact (pbtNumVal_gt_zero_iff hInW.2).mpr ⟨hwPos, hwNeg0⟩)
  have hl0 : g3.len = 0 := by omega
  simp [pbtNumSlice, hl0, pbtLimbsVal] at h1

private theorem pbt_add_bv_eq (p a b c : BitVec 64) (h : a + b = c) :
    p + c = p + a + b := by
  rw [← h, BitVec.add_assoc]

private theorem pbt_reduce_init_loads {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : PbtArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ R) m) :
    loadVal m i64 arenaPtr = some limbsPtr ∧
    loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
  obtain ⟨_, hA⟩ := pbtArenaLimbsAt_open
    (fperm% (pbt_arenaPrefix4_open hm) : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  exact ⟨by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hA : (array64 arenaPtr _ ⋆ _) m),
         by simpa using loadVal_array64 (i := 3) (by simp) (fperm% hA : (array64 arenaPtr _ ⋆ _) m)⟩

public theorem brep_pbt_reduce_hom_pt_wp (Γ : Env)
    (hGcd : Γ.Has "brep_pbt_bi_gcd" brepPbtBiGcdSpec)
    (hDivEx : Γ.Has "brep_pbt_bi_divexact" brepPbtBiDivexactSpec) :
    ∀ xs m Q X, brepPbtReduceHomPtSpec xs m Q X →
      Func.wp Γ brep_pbt_reduce_hom_pt.body xs m Q X := by
  dsimp [brep_pbt_reduce_hom_pt]
  rintro ⟨arenaPtr, ptPtr, ⟨⟩⟩ m Q X ⟨st, pt, R, hInPt, hm0, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtArenaAt arenaPtr st ⋆ PbtHomPtAt ptPtr pt) ⋆ R) m)
  have hmEq0 : (PbtArenaAt arenaPtr st ⋆ PbtHomPtAt ptPtr pt ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨limbsPtr, tmpPtr, hmS0⟩ :=
    pbt_arenaAt_split4_4 (fperm% hmEq0 : (PbtArenaAt arenaPtr st ⋆ _) m)
  have hWf0 : st.Wf := by
    have h4 := pbt_arenaPrefix4_open (fperm% hmS0 : (PbtArenaPrefixAt _ _ _ _ 4 ⋆ _) m)
    exact (pbtArenaLimbsAt_open (fperm% h4 : (PbtArenaLimbsAt _ _ _ _ ⋆ _) m)).1
  have hPtXRo := pbtNumAt_to_ro (fperm% [PbtHomPtAt] hmEq0 : (PbtNumAt ptPtr pt.x ⋆ _) m)
  have hPtYRo := pbtNumAt_to_ro (fperm% [PbtHomPtAt] hmEq0 : (PbtNumAt (ptPtr + 32#64) pt.y ⋆ _) m)
  have hPtZRo := pbtNumAt_to_ro (fperm% [PbtHomPtAt] hmEq0 : (PbtNumAt (ptPtr + 64#64) pt.z ⋆ _) m)
  have hPtWRo := pbtNumAt_to_ro (fperm% [PbtHomPtAt] hmEq0 : (PbtNumAt (ptPtr + 96#64) pt.w ⋆ _) m)
  let maxL : Nat := max (max pt.x.len pt.y.len) (max pt.z.len pt.w.len)
  have ⟨hxLeM, hyLeM, hzLeM, hwLeM⟩ :
      pt.x.len ≤ maxL ∧ pt.y.len ≤ maxL ∧ pt.z.len ≤ maxL ∧ pt.w.len ≤ maxL := by
    dsimp [maxL]; omega
  have hRet6 : ¬ (0 < pt.w.len ∧ pt.w.neg = 0) → Q (6#64, ()) m := fun hBad =>
    hQ 6#64 st m (Or.inr (Or.inr rfl)) hWf0 (pbtArenaExtends_refl st)
      ⟨fun _ => hBad, fun _ => rfl⟩ (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun hv _ => absurd hv hBad) (fun h => absurd h (by decide)) (fun _ => hm0)
  have hRetIdOk : (0 < pt.w.len ∧ pt.w.neg = 0) →
      ∀ (st' : PbtArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
        st'.len ≤ st.len + pbtReduceHomPtArenaBound maxL →
        pbtHomPtGcd (pt.toHomPt3 st.limbs) = 1 →
        (PbtArenaAt arenaPtr st' ⋆ PbtHomPtAt ptPtr pt ⋆ Eq mR) m' →
        Q (1#64, ()) m' := fun hVal st' m' hWf' hExt' hLen' hG1 hm' => by
    have hIn' := pbtHomPtInArena_extends hWf0 hWf' hExt' hInPt
    apply hQ 1#64 st' m' (Or.inl rfl) hWf' hExt'
      ⟨fun h => absurd h (by decide), fun h => absurd hVal h⟩
      (fun h => absurd hVal h) (fun _ _ => rfl) _ (fun h => absurd rfl h)
    intro _
    refine ⟨hVal, hLen', pt, ⟨hIn'.1, hVal.1, hVal.2⟩, ?_,
      sep_eq_to_pred_pbt hRm (fperm% hm' : (_ ⋆ Eq mR) m')⟩
    rw [hIn'.2]; unfold pbtReduceHomPt; simp [hG1]
  obtain ⟨hLdLmb0, hLdTmp0⟩ :=
    pbt_reduce_init_loads (fperm% hmS0 : (PbtArenaPrefixAt _ _ _ _ 4 ⋆ _) m)
  have hI2 := bv64_idx32_k (k := 2#64) (c := 64#64)
  have hI4 := bv64_idx32_k (k := 4#64) (c := 128#64)
  have hI5 := bv64_idx32_k (k := 5#64) (c := 160#64)
  have hI6 := bv64_idx32_k (k := 6#64) (c := 192#64)
  have hI7 := bv64_idx32_k (k := 7#64) (c := 224#64)
  unfold Func.wp brep_pbt_reduce_hom_pt_body
  apply wp_load64_add_pbt hPtWRo.2.2.2.2.2.1 (a := 96#64) (b := 8#64) (c := 104#64)
  sym =>
    fsteps_nogrp
    · ftactic => exact hRet6 fun h => by have := bv64_eq0_nat hPtWRo.2.1 (by assumption); omega
    ftactic =>
    have hwPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 pt.w.len ≠ 0#64)
    apply wp_load64_add_pbt hPtWRo.2.2.2.2.2.2.1 (a := 96#64) (b := 16#64) (c := 112#64)
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hRet6 fun h => (by assumption : BitVec.ofNat 64 pt.w.neg ≠ 0#64) (by rw [h.2])
      ftactic =>
      have hwNeg0 := bv64_eq0_nat hPtWRo.2.2.1 (by assumption)
      have hVal : 0 < pt.w.len ∧ pt.w.neg = 0 := ⟨hwPos, hwNeg0⟩
      have hRet5 : ∀ (st' : PbtArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
          ¬ (maxL ≤ pbtMaxCount ∧ pbtReduceHomPtArenaBound maxL ≤ st.cap - st.len) →
          (PbtArenaAt arenaPtr st' ⋆ PbtHomPtAt ptPtr pt ⋆ Eq mR) m' →
          Q (5#64, ()) m' := fun st' m' hWf' hExt' hNoRm hm' =>
        hQ 5#64 st' m' (Or.inr (Or.inl rfl)) hWf' hExt'
          ⟨fun h => absurd h (by decide), fun h => absurd hVal h⟩ (fun h => absurd hVal h)
          (fun _ hrm => absurd hrm hNoRm) (fun h => absurd h (by decide))
          (fun _ => sep_eq_to_pred_pbt hRm (fperm% hm' : (_ ⋆ Eq mR) m'))
      apply wp_join_group (ts := []) (P := fun () ml1 => m = ml1)
      · rintro _J1 ⟨⟩ _ rfl
        sym => fsteps_nogrp; ftactic => apply wp_load64_pbt hLdTmp0; sym => fsteps_nogrp; ftactic =>
        rw [hI4]
        refine pbt_reduce_gcd_call hGcd hInPt.2.2.2 hInPt.1 (fperm% hmS0) ?_ ?_ ?_
        · intro mF hmF
          exact ⟨pbtNumAt_to_ro (fperm% [PbtHomPtAt] hmF : (PbtNumAt (ptPtr + 96#64) pt.w ⋆ _) mF),
                 pbtNumAt_to_ro (fperm% [PbtHomPtAt] hmF : (PbtNumAt ptPtr pt.x ⋆ _) mF)⟩
        · intro st1 m1 hWf1 hExt1 hNoSub hm1
          sym => fsteps_nogrp; ftactic =>
          exact hRet5 st1 m1 hWf1 hExt1 (fun ⟨hML, hRm⟩ => hNoSub ⟨by omega, by omega, by
            have := pbt_gcdArenaBound_mono hwLeM hxLeM
            unfold pbtReduceHomPtArenaBound at hRm; omega⟩)
            (fperm% (pbt_arenaAt_join4_4 (fperm% hm1)))
        intro st1 g1 m1 hWf1 hExt1 hSt1Le hInG1 hg1Neg hg1LenLe hg1Val _ hm1
        sym => fsteps_nogrp; ftactic =>
        have hSt1LeM : st1.len ≤ st.len + pbtGcdArenaBound maxL maxL :=
          Nat.le_trans hSt1Le (Nat.add_le_add_left (pbt_gcdArenaBound_mono hwLeM hxLeM) _)
        have hg1Max : g1.len ≤ maxL := by dsimp [maxL] at *; omega
        have hg1Pos : 0 < g1.len := by
          have h1 : 0 < Nat.gcd (pbtLimbsVal (pbtNumSlice st.limbs pt.w))
              (pbtLimbsVal (pbtNumSlice st.limbs pt.x)) :=
            Nat.gcd_pos_of_pos_left _ (pbtNumVal_mag_pos hInPt.2.2.2.2 hwPos)
          apply Classical.byContradiction; intro h0; have hlen0 : g1.len = 0 := by omega
          rw [← hg1Val] at h1; simp [pbtNumSlice, hlen0, pbtLimbsVal] at h1
        have hG1Ro := pbtNumAt_to_ro (fperm% hm1 : (PbtNumAt (tmpPtr + 128#64) g1 ⋆ _) m1)
        obtain ⟨hLdLmb1, hLdG10, hG1Lmb64⟩ := pbt_reduce_load_lmb_at hInG1 hg1Pos hG1Ro.1
          (fperm% hm1 : (PbtArenaPrefixAt _ _ _ _ 4 ⋆ _) m1)
        apply wp_join_group (ts := []) (P := fun () ml2 => m1 = ml2)
        · rintro _J2 ⟨⟩ _ rfl
          sym => fsteps_nogrp; ftactic =>
          -- Step 2: g2 = gcd(g1, y) into t[5]
          have ⟨hInY1, hY1V⟩ := pbtNumInArena_extends hWf0 hWf1 hExt1 hInPt.2.1
          rw [hI4, hI5]
          refine pbt_reduce_gcd_call hGcd hInG1 hInY1 (fperm% hm1) ?_ ?_ ?_
          · intro mF hmF
            exact ⟨pbtNumAt_to_ro (fperm% hmF : (PbtNumAt (tmpPtr + 128#64) g1 ⋆ _) mF),
                   pbtNumAt_to_ro (fperm% [PbtHomPtAt] hmF :
                     (PbtNumAt (ptPtr + 32#64) pt.y ⋆ _) mF)⟩
          · intro st2 m2 hWf2 hExt2 hNoSub hm2
            sym => fsteps_nogrp; ftactic =>
            have hD1 := pbtNumAt_to_slot_sep (fperm% hm2 : (PbtNumAt (tmpPtr + 128#64) g1 ⋆ _) m2)
            exact hRet5 st2 m2 hWf2 (pbtArenaExtends_trans hExt1 hExt2)
              (fun ⟨hML, hRm⟩ => hNoSub ⟨by omega, by omega, by
                have := pbt_gcdArenaBound_mono hg1Max hyLeM
                have hEqC : st1.cap = st.cap := hExt1.1.symm
                unfold pbtReduceHomPtArenaBound at hRm; omega⟩)
              (fperm% (pbt_arenaAt_join4_4 (fperm% hD1)))
          intro st2 g2 m2 hWf2 hExt2 hSt2Le hInG2 hg2Neg hg2LenLe hg2Val _ hm2
          sym => fsteps_nogrp; ftactic =>
          have hExt02 := pbtArenaExtends_trans hExt1 hExt2
          have hSt2LeM : st2.len ≤ st.len + 2 * pbtGcdArenaBound maxL maxL := by
            have := pbt_gcdArenaBound_mono hg1Max hyLeM; omega
          have hg2Max : g2.len ≤ maxL := by dsimp [maxL] at *; omega
          obtain ⟨hg2Eq, hg2Pos⟩ := pbt_reduce_g2_g3_pos hInPt.2.2.2 hwPos hY1V hg1Val hg2Val
          have hDropG1 := pbtNumAt_to_slot_sep (fperm% hm2 : (PbtNumAt (tmpPtr + 128#64) g1 ⋆ _) m2)
          have hG2Ro := pbtNumAt_to_ro (fperm% hDropG1 : (PbtNumAt (tmpPtr + 160#64) g2 ⋆ _) m2)
          obtain ⟨hLdLmb2, hLdG20, hG2Lmb64⟩ := pbt_reduce_load_lmb_at hInG2 hg2Pos hG2Ro.1
            (fperm% hDropG1 : (PbtArenaPrefixAt _ _ _ _ 4 ⋆ _) m2)
          apply wp_join_group (ts := []) (P := fun () ml3 => m2 = ml3)
          · rintro _J3 ⟨⟩ _ rfl
            sym => fsteps_nogrp; ftactic =>
            -- Step 3: g3 = gcd(g2, z) into t[4]
            have ⟨hInZ2, hZ2V⟩ := pbtNumInArena_extends hWf0 hWf2 hExt02 hInPt.2.2.1
            rw [hI5, hI4]
            refine pbt_reduce_gcd_call hGcd hInG2 hInZ2 (fperm% hDropG1) ?_ ?_ ?_
            · intro mF hmF
              exact ⟨pbtNumAt_to_ro (fperm% hmF : (PbtNumAt (tmpPtr + 160#64) g2 ⋆ _) mF),
                     pbtNumAt_to_ro (fperm% [PbtHomPtAt] hmF :
                       (PbtNumAt (ptPtr + 64#64) pt.z ⋆ _) mF)⟩
            · intro st3 m3 hWf3 hExt3 hNoSub hm3
              sym => fsteps_nogrp; ftactic =>
              have hD2 := pbtNumAt_to_slot_sep (fperm% hm3 : (PbtNumAt (tmpPtr + 160#64) g2 ⋆ _) m3)
              exact hRet5 st3 m3 hWf3 (pbtArenaExtends_trans hExt02 hExt3)
                (fun ⟨hML, hRm⟩ => hNoSub ⟨by omega, by omega, by
                  have := pbt_gcdArenaBound_mono hg2Max hzLeM
                  have hEqC : st2.cap = st.cap := hExt02.1.symm
                  unfold pbtReduceHomPtArenaBound at hRm; omega⟩)
                (fperm% (pbt_arenaAt_join4_4 (fperm% hD2)))
            intro st3 g3 m3 hWf3 hExt3 hSt3Le hInG3 hg3Neg hg3LenLe hg3Val hg3IntVal hm3
            sym => fsteps_nogrp; ftactic =>
            have hExt03 := pbtArenaExtends_trans hExt02 hExt3
            have hSt3LeM : st3.len ≤ st.len + 3 * pbtGcdArenaBound maxL maxL := by
              have := pbt_gcdArenaBound_mono hg2Max hzLeM; omega
            have hg3Max : g3.len ≤ maxL := by dsimp [maxL] at *; omega
            obtain ⟨hg3IsGcd, hg3IntEq, hg3Pos⟩ := pbt_reduce_g3_eq_pos hInPt.2.2.2 hwPos hwNeg0
              hZ2V hg2Eq hg3Val (by rw [hg3IntVal, ← hg3Val])
            have hDropG2 :=
              pbtNumAt_to_slot_sep (fperm% hm3 : (PbtNumAt (tmpPtr + 160#64) g2 ⋆ _) m3)
            have hG3Ro := pbtNumAt_to_ro (fperm% hDropG2 : (PbtNumAt (tmpPtr + 128#64) g3 ⋆ _) m3)
            obtain ⟨hLdLmb3, hLdG30, hG3Lmb64⟩ := pbt_reduce_load_lmb_at hInG3 hg3Pos hG3Ro.1
              (fperm% hDropG2 : (PbtArenaPrefixAt _ _ _ _ 4 ⋆ _) m3)
            apply wp_join_group (ts := []) (P := fun () ml4 => m3 = ml4 ∧
              1 < pbtHomPtGcd (pt.toHomPt3 st.limbs))
            · rintro _J4 ⟨⟩ _ ⟨rfl, hGcdGt1⟩
              sym => fsteps_nogrp; ftactic =>
              have hPtValid3 : (pt.toHomPt3 st.limbs).Valid := by
                unfold HomPt3.Valid PbtHomPtModel.toHomPt3; dsimp only
                exact (pbtNumVal_gt_zero_iff hInPt.2.2.2.2).mpr ⟨hwPos, hwNeg0⟩
              have hDvdAll := pbtHomPtGcd_dvd (pt.toHomPt3 st.limbs)
              have hP2_3 :=
                pbt_arenaPrefix4_to_2 (fperm% hDropG2 : (PbtArenaPrefixAt _ _ _ _ 4 ⋆ _) m3)
              have ⟨hInX3, hX3V⟩ := pbtNumInArena_extends hWf0 hWf3 hExt03 hInPt.1
              -- 4a: qx = divexact(x, t[4], t[5])
              rw [hI4, hI5]
              refine pbt_reduce_div_call hDivEx hInX3 hInG3
                ⟨hg3Pos, by rw [hg3IntEq, hX3V]; exact hDvdAll.1⟩ (fperm% hP2_3) ?_ ?_ ?_
              · intro mF hmF
                exact ⟨pbtNumAt_to_ro (fperm% [PbtHomPtAt] hmF : (PbtNumAt ptPtr pt.x ⋆ _) mF),
                       pbtNumAt_to_ro (fperm% hmF : (PbtNumAt (tmpPtr + 128#64) g3 ⋆ _) mF)⟩
              · intro st4 m4 hWf4 hExt4 hNoSub hm4
                sym => fsteps_nogrp; ftactic =>
                have hD3 :=
                  pbtNumAt_to_slot_sep (fperm% hm4 : (PbtNumAt (tmpPtr + 128#64) g3 ⋆ _) m4)
                exact hRet5 st4 m4 hWf4 (pbtArenaExtends_trans hExt03 hExt4)
                  (fun ⟨hML, hRm⟩ => hNoSub ⟨by omega, by omega, by
                    have := pbt_divArenaBound_mono hxLeM hg3Max
                    have hEqC : st3.cap = st.cap := hExt03.1.symm
                    unfold pbtReduceHomPtArenaBound at hRm; omega⟩)
                  (fperm% (pbt_arenaAt_join4_4 (fperm% (pbt_arenaPrefix2_to_4 (fperm% hD3)))))
              intro st4 qx m4 hWf4 hExt4 hSt4Le hInQx hQxDiv hm4
              sym => fsteps_nogrp; ftactic =>
              have hExt04 := pbtArenaExtends_trans hExt03 hExt4
              have hSt4LeM : st4.len ≤ st.len + 3 * pbtGcdArenaBound maxL maxL +
                  pbtDivArenaBound maxL maxL := by
                have := pbt_divArenaBound_mono hxLeM hg3Max; omega
              have ⟨hInG3_4, hG3_4V⟩ := pbtNumInArena_extends hWf3 hWf4 hExt4 hInG3
              have ⟨hInY4, hY4V⟩ := pbtNumInArena_extends hWf0 hWf4 hExt04 hInPt.2.1
              -- 4b: qy = divexact(y, t[4], t[6])
              rw [hI4, hI6]
              refine pbt_reduce_div_call hDivEx hInY4 hInG3_4
                ⟨hg3Pos, by rw [hG3_4V, hg3IntEq, hY4V]; exact hDvdAll.2.1⟩ (fperm% hm4) ?_ ?_ ?_
              · intro mF hmF
                exact ⟨pbtNumAt_to_ro (fperm% [PbtHomPtAt] hmF :
                         (PbtNumAt (ptPtr + 32#64) pt.y ⋆ _) mF),
                       pbtNumAt_to_ro (fperm% hmF : (PbtNumAt (tmpPtr + 128#64) g3 ⋆ _) mF)⟩
              · intro st5 m5 hWf5 hExt5 hNoSub hm5
                sym => fsteps_nogrp; ftactic =>
                have hD3 :=
                  pbtNumAt_to_slot_sep (fperm% hm5 : (PbtNumAt (tmpPtr + 128#64) g3 ⋆ _) m5)
                have hD4 :=
                  pbtNumAt_to_slot_sep (fperm% hD3 : (PbtNumAt (tmpPtr + 160#64) qx ⋆ _) m5)
                exact hRet5 st5 m5 hWf5 (pbtArenaExtends_trans hExt04 hExt5)
                  (fun ⟨hML, hRm⟩ => hNoSub ⟨by omega, by omega, by
                    have := pbt_divArenaBound_mono hyLeM hg3Max
                    have hEqC : st4.cap = st.cap := hExt04.1.symm
                    unfold pbtReduceHomPtArenaBound at hRm; omega⟩)
                  (fperm% (pbt_arenaAt_join4_4 (fperm% (pbt_arenaPrefix2_to_4 (fperm% hD4)))))
              intro st5 qy m5 hWf5 hExt5 hSt5Le hInQy hQyDiv hm5
              sym => fsteps_nogrp; ftactic =>
              have hExt05 := pbtArenaExtends_trans hExt04 hExt5
              have hSt5LeM : st5.len ≤ st.len + 3 * pbtGcdArenaBound maxL maxL +
                  2 * pbtDivArenaBound maxL maxL := by
                have := pbt_divArenaBound_mono hyLeM hg3Max; omega
              have ⟨hInG3_5, hG3_5V⟩ := pbtNumInArena_extends hWf4 hWf5 hExt5 hInG3_4
              have ⟨hInZ5, hZ5V⟩ := pbtNumInArena_extends hWf0 hWf5 hExt05 hInPt.2.2.1
              -- 4c: qz = divexact(z, t[4], t[7])
              rw [hI4, hI7]
              refine pbt_reduce_div_call hDivEx hInZ5 hInG3_5
                ⟨hg3Pos, by rw [hG3_5V, hG3_4V, hg3IntEq, hZ5V]; exact hDvdAll.2.2.1⟩
                (fperm% hm5) ?_ ?_ ?_
              · intro mF hmF
                exact ⟨pbtNumAt_to_ro (fperm% [PbtHomPtAt] hmF :
                         (PbtNumAt (ptPtr + 64#64) pt.z ⋆ _) mF),
                       pbtNumAt_to_ro (fperm% hmF : (PbtNumAt (tmpPtr + 128#64) g3 ⋆ _) mF)⟩
              · intro st6 m6 hWf6 hExt6 hNoSub hm6
                sym => fsteps_nogrp; ftactic =>
                have hD3 :=
                  pbtNumAt_to_slot_sep (fperm% hm6 : (PbtNumAt (tmpPtr + 128#64) g3 ⋆ _) m6)
                have hD4 :=
                  pbtNumAt_to_slot_sep (fperm% hD3 : (PbtNumAt (tmpPtr + 160#64) qx ⋆ _) m6)
                have hD5 :=
                  pbtNumAt_to_slot_sep (fperm% hD4 : (PbtNumAt (tmpPtr + 192#64) qy ⋆ _) m6)
                exact hRet5 st6 m6 hWf6 (pbtArenaExtends_trans hExt05 hExt6)
                  (fun ⟨hML, hRm⟩ => hNoSub ⟨by omega, by omega, by
                    have := pbt_divArenaBound_mono hzLeM hg3Max
                    have hEqC : st5.cap = st.cap := hExt05.1.symm
                    unfold pbtReduceHomPtArenaBound at hRm; omega⟩)
                  (fperm% (pbt_arenaAt_join4_4 (fperm% (pbt_arenaPrefix2_to_4 (fperm% hD5)))))
              intro st6 qz m6 hWf6 hExt6 hSt6Le hInQz hQzDiv hm6
              sym => fsteps_nogrp; ftactic =>
              have hExt06 := pbtArenaExtends_trans hExt05 hExt6
              have hSt6LeM : st6.len ≤ st.len + 3 * pbtGcdArenaBound maxL maxL +
                  3 * pbtDivArenaBound maxL maxL := by
                have := pbt_divArenaBound_mono hzLeM hg3Max; omega
              have ⟨hInG3_6, hG3_6V⟩ := pbtNumInArena_extends hWf5 hWf6 hExt6 hInG3_5
              have ⟨hInW6, hW6V⟩ := pbtNumInArena_extends hWf0 hWf6 hExt06 hInPt.2.2.2
              -- 4d: qw = divexact(w, t[4], t[2])
              rw [hI4, hI2]
              refine pbt_reduce_div_call hDivEx hInW6 hInG3_6
                ⟨hg3Pos, by rw [hG3_6V, hG3_5V, hG3_4V, hg3IntEq, hW6V]; exact hDvdAll.2.2.2⟩
                (fperm% hm6) ?_ ?_ ?_
              · intro mF hmF
                exact ⟨pbtNumAt_to_ro (fperm% [PbtHomPtAt] hmF :
                         (PbtNumAt (ptPtr + 96#64) pt.w ⋆ _) mF),
                       pbtNumAt_to_ro (fperm% hmF : (PbtNumAt (tmpPtr + 128#64) g3 ⋆ _) mF)⟩
              · intro st7 m7 hWf7 hExt7 hNoSub hm7
                sym => fsteps_nogrp; ftactic =>
                have hD3 :=
                  pbtNumAt_to_slot_sep (fperm% hm7 : (PbtNumAt (tmpPtr + 128#64) g3 ⋆ _) m7)
                have hD4 :=
                  pbtNumAt_to_slot_sep (fperm% hD3 : (PbtNumAt (tmpPtr + 160#64) qx ⋆ _) m7)
                have hD5 :=
                  pbtNumAt_to_slot_sep (fperm% hD4 : (PbtNumAt (tmpPtr + 192#64) qy ⋆ _) m7)
                have hD6 :=
                  pbtNumAt_to_slot_sep (fperm% hD5 : (PbtNumAt (tmpPtr + 224#64) qz ⋆ _) m7)
                exact hRet5 st7 m7 hWf7 (pbtArenaExtends_trans hExt06 hExt7)
                  (fun ⟨hML, hRm⟩ => hNoSub ⟨by omega, by omega, by
                    have := pbt_divArenaBound_mono hwLeM hg3Max
                    have hEqC : st6.cap = st.cap := hExt06.1.symm
                    unfold pbtReduceHomPtArenaBound at hRm; omega⟩)
                  (fperm% (pbt_arenaAt_join4_4 (fperm% (pbt_arenaPrefix2_to_4 (fperm% hD6)))))
              intro st7 qw m7 hWf7 hExt7 hSt7Le hInQw hQwDiv hm7
              sym => fsteps_nogrp; ftactic =>
              have hExt07 := pbtArenaExtends_trans hExt06 hExt7
              have hSt7LeM : st7.len ≤ st.len + pbtReduceHomPtArenaBound maxL := by
                have := pbt_divArenaBound_mono hwLeM hg3Max
                unfold pbtReduceHomPtArenaBound; omega
              let resPt : PbtHomPtModel :=
                ⟨⟨qx.off, qx.len, qx.neg, 0⟩, ⟨qy.off, qy.len, qy.neg, 0⟩,
                 ⟨qz.off, qz.len, qz.neg, 0⟩, ⟨qw.off, qw.len, qw.neg, 0⟩⟩
              obtain ⟨hLx0, ox0, hLx1, ox1, hLx2, ox2, ox3, hLy0, oy0, hLy1, oy1, hLy2, oy2, oy3,
                hLz0, oz0, hLz1, oz1, hLz2, oz2, oz3, hLw0, ow0, hLw1, ow1, hLw2, ow2, ow3,
                hmFin⟩ := pbt_reduce_copy4_prep hRm (fperm% hm7)
              have hmFinHide := pbt_red_hide hmFin; clear hm7 hmFin
              rw [hI5]; apply wp_load64_pbt hLx0
              sym =>
                fsteps_nogrp; ftactic => apply wp_store64_pbt ox0
                fsteps_nogrp; ftactic => rw [hI5]; apply wp_load64_pbt hLx1
                fsteps_nogrp; ftactic => apply wp_store64_pbt ox1
                fsteps_nogrp; ftactic => rw [hI5]; apply wp_load64_pbt hLx2
                fsteps_nogrp; ftactic => apply wp_store64_pbt ox2
                fsteps_nogrp; ftactic => apply wp_store64_imm_pbt ox3
                fsteps_nogrp; ftactic => rw [hI6]; apply wp_load64_pbt hLy0
                fsteps_nogrp; ftactic => apply wp_store64_pbt oy0
                fsteps_nogrp; ftactic => rw [hI6]; apply wp_load64_pbt hLy1
                fsteps_nogrp; ftactic =>
                  apply wp_store64_add_pbt oy1 (a := 32#64) (b := 8#64) (c := 40#64)
                fsteps_nogrp; ftactic => rw [hI6]; apply wp_load64_pbt hLy2
                fsteps_nogrp; ftactic =>
                  apply wp_store64_add_pbt oy2 (a := 32#64) (b := 16#64) (c := 48#64)
                fsteps_nogrp; ftactic =>
                  dsimp only; rw [pbt_add_bv_eq ptPtr 32#64 24#64 (56 : BitVec 64) rfl]
                  apply wp_store64_imm_pbt oy3
                fsteps_nogrp; ftactic => rw [hI7]; apply wp_load64_pbt hLz0
                fsteps_nogrp; ftactic => apply wp_store64_pbt oz0
                fsteps_nogrp; ftactic => rw [hI7]; apply wp_load64_pbt hLz1
                fsteps_nogrp; ftactic =>
                  apply wp_store64_add_pbt oz1 (a := 64#64) (b := 8#64) (c := 72#64)
                fsteps_nogrp; ftactic => rw [hI7]; apply wp_load64_pbt hLz2
                fsteps_nogrp; ftactic =>
                  apply wp_store64_add_pbt oz2 (a := 64#64) (b := 16#64) (c := 80#64)
                fsteps_nogrp; ftactic =>
                  dsimp only; rw [pbt_add_bv_eq ptPtr 64#64 24#64 (88 : BitVec 64) rfl]
                  apply wp_store64_imm_pbt oz3
                fsteps_nogrp; ftactic => rw [hI2]; apply wp_load64_pbt hLw0
                fsteps_nogrp; ftactic => apply wp_store64_pbt ow0
                fsteps_nogrp; ftactic => rw [hI2]; apply wp_load64_pbt hLw1
                fsteps_nogrp; ftactic =>
                  apply wp_store64_add_pbt ow1 (a := 96#64) (b := 8#64) (c := 104#64)
                fsteps_nogrp; ftactic => rw [hI2]; apply wp_load64_pbt hLw2
                fsteps_nogrp; ftactic =>
                  apply wp_store64_add_pbt ow2 (a := 96#64) (b := 16#64) (c := 112#64)
                fsteps_nogrp; ftactic =>
                  dsimp only; rw [pbt_add_bv_eq ptPtr 96#64 24#64 (120 : BitVec 64) rfl]
                  apply wp_store64_imm_pbt ow3
                  obtain ⟨hResV, hResValEq⟩ := pbt_reduce_res_eq_valid hWf4 hWf5 hWf6 hWf7
                    hExt5 hExt6 hExt7 hInQx hInQy hInQz hInQw hPtValid3 hGcdGt1 hg3IntEq hG3_4V
                    hG3_5V hG3_6V hX3V hY4V hZ5V hW6V hQxDiv hQyDiv hQzDiv hQwDiv
                  apply hQ 1#64 st7 _ (Or.inl rfl) hWf7 hExt07
                    ⟨fun h => absurd h (by decide), fun h => absurd hVal h⟩
                    (fun h => absurd hVal h) (fun _ _ => rfl) _ (fun h => absurd rfl h)
                  intro _
                  exact ⟨hVal, hSt7LeM, resPt, hResV, hResValEq, pbt_red_unhide hmFinHide⟩
            · intro J4 hJ4; sym =>
                fsteps_nogrp; ftactic => rw [hI4]; apply wp_load64_pbt hG3Ro.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic =>
                    have hg3Len1 := bv64_eq1_nat hG3Ro.2.1 (by assumption)
                    apply wp_load64_pbt hLdLmb3
                    sym =>
                      fsteps_nogrp; ftactic => rw [hI4]; apply wp_load64_pbt hG3Ro.2.2.2.2.1
                      fsteps_nogrp; ftactic => apply wp_load64_pbt hLdG30
                      fsteps_nogrp
                      · ftactic =>
                          have hLmb1 := bv64_eq1_nat hG3Lmb64 (by assumption)
                          have hG1 : pbtHomPtGcd (pt.toHomPt3 st.limbs) = 1 :=
                            hg3IsGcd ▸ pbt_num_eq_one_of_len1_limb1 hInG3.2 hg3Len1 hLmb1
                          have hD3 := pbtNumAt_to_slot_sep
                            (fperm% hDropG2 : (PbtNumAt (tmpPtr + 128#64) g3 ⋆ _) m3)
                          exact hRetIdOk hVal st3 m3 hWf3 hExt03
                            (by unfold pbtReduceHomPtArenaBound; omega) hG1
                            (fperm% (pbt_arenaAt_join4_4 (fperm% hD3)))
                      · ftactic =>
                          have hGt1 : 1 < pbtHomPtGcd (pt.toHomPt3 st.limbs) := by
                            rw [← hg3IsGcd]
                            exact pbt_num_ne_one_of_not_len1_limb1 hInG3.2 hg3Pos fun ⟨_, h1⟩ =>
                              (by assumption : BitVec.ofNat 64 _ ≠ 1#64) (by rw [h1])
                          exact ⟨rfl, hGt1⟩
                · ftactic =>
                    have hGt1 : 1 < pbtHomPtGcd (pt.toHomPt3 st.limbs) := by
                      rw [← hg3IsGcd]
                      exact pbt_num_ne_one_of_not_len1_limb1 hInG3.2 hg3Pos fun ⟨h1, _⟩ =>
                        (by assumption : BitVec.ofNat 64 g3.len ≠ 1#64) (by rw [h1])
                    exact ⟨rfl, hGt1⟩
          · intro J3 hJ3; sym =>
              fsteps_nogrp; ftactic => rw [hI5]; apply wp_load64_pbt hG2Ro.2.2.2.2.2.1
              fsteps_nogrp
              · ftactic =>
                  have hg2Len1 := bv64_eq1_nat hG2Ro.2.1 (by assumption)
                  apply wp_load64_pbt hLdLmb2
                  sym =>
                    fsteps_nogrp; ftactic => rw [hI5]; apply wp_load64_pbt hG2Ro.2.2.2.2.1
                    fsteps_nogrp; ftactic => apply wp_load64_pbt hLdG20
                    fsteps_nogrp
                    · ftactic =>
                        have hLmb1 := bv64_eq1_nat hG2Lmb64 (by assumption)
                        have hG2One := pbt_num_eq_one_of_len1_limb1 hInG2.2 hg2Len1 hLmb1
                        have hG1 : pbtHomPtGcd (pt.toHomPt3 st.limbs) = 1 := by
                          unfold pbtHomPtGcd PbtHomPtModel.toHomPt3; dsimp only
                          rw [pbt_numVal_natAbs_eq, pbt_numVal_natAbs_eq, pbt_numVal_natAbs_eq,
                            ← hg2Eq, hG2One, Nat.gcd_one_left]
                        have hD2 := pbtNumAt_to_slot_sep
                          (fperm% hDropG1 : (PbtNumAt (tmpPtr + 160#64) g2 ⋆ _) m2)
                        exact hRetIdOk hVal st2 m2 hWf2 hExt02
                          (by unfold pbtReduceHomPtArenaBound; omega) hG1
                          (fperm% (pbt_arenaAt_join4_4 (fperm% hD2)))
                    · ftactic => rfl
              · ftactic => rfl
        · intro J2 hJ2; sym =>
            fsteps_nogrp; ftactic => rw [hI4]; apply wp_load64_pbt hG1Ro.2.2.2.2.2.1
            fsteps_nogrp
            · ftactic =>
                have hg1Len1 := bv64_eq1_nat hG1Ro.2.1 (by assumption)
                apply wp_load64_pbt hLdLmb1
                sym =>
                  fsteps_nogrp; ftactic => rw [hI4]; apply wp_load64_pbt hG1Ro.2.2.2.2.1
                  fsteps_nogrp; ftactic => apply wp_load64_pbt hLdG10
                  fsteps_nogrp
                  · ftactic =>
                      have hLmb1 := bv64_eq1_nat hG1Lmb64 (by assumption)
                      have hG1One := pbt_num_eq_one_of_len1_limb1 hInG1.2 hg1Len1 hLmb1
                      have hG1 : pbtHomPtGcd (pt.toHomPt3 st.limbs) = 1 := by
                        unfold pbtHomPtGcd PbtHomPtModel.toHomPt3; dsimp only
                        rw [pbt_numVal_natAbs_eq, pbt_numVal_natAbs_eq, ← hg1Val, hG1One,
                          Nat.gcd_one_left, Nat.gcd_one_left]
                      have hD1 := pbtNumAt_to_slot_sep
                        (fperm% hm1 : (PbtNumAt (tmpPtr + 128#64) g1 ⋆ _) m1)
                      exact hRetIdOk hVal st1 m1 hWf1 hExt1
                        (by unfold pbtReduceHomPtArenaBound; omega) hG1
                        (fperm% (pbt_arenaAt_join4_4 (fperm% hD1)))
                  · ftactic => rfl
            · ftactic => rfl
      · intro J1 hJ1; sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_load64_add_pbt hPtWRo.2.2.2.2.2.1 (a := 96#64) (b := 8#64) (c := 104#64)
          fsteps_nogrp
          · ftactic =>
              have hwLen1 := bv64_eq1_nat hPtWRo.2.1 (by assumption)
              apply wp_load64_pbt hLdLmb0; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_pbt hPtWRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
              obtain ⟨_, hLdW0, _⟩ := pbt_reduce_load_lmb_at hInPt.2.2.2 hwPos hPtWRo.1
                (fperm% hmS0 : (PbtArenaPrefixAt _ _ _ _ 4 ⋆ _) m)
              apply wp_load64_pbt hLdW0; sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hRetIdOk hVal st m hWf0 (pbtArenaExtends_refl st)
                      (by unfold pbtReduceHomPtArenaBound; omega)
                      (pbt_reduce_w1_gcd_one hInPt.2.2.2 hwPos hwLen1 (by assumption)) hmEq0
                · ftactic => rfl
          · ftactic => rfl

#assert_std3 brep_pbt_bi_gcd_u64_wp
#assert_std3 brep_pbt_bi_gcd_wp
#assert_std3 brep_pbt_reduce_hom_pt_wp

end LeanQbe.T.Examples.BRep.Proofs
