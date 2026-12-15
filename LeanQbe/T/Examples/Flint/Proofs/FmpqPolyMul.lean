/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyAlg
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT `fmpq_poly_mul` (`Flint/Proofs/FmpqPolyMul.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `fmpq_poly_mul` (`15` in `Flint/Src/FmpqPoly.lean`):
* `fmpq_poly_mul_cap_wp` (capacity-and-`ctx`-pointer-preserving mode, zero-realloc when
  `need ≤ alloc`, retiring old `res->coeffs` on steal).
* `fmpq_poly_mul_wp` (`Spec/Poly.lean` corollary) & `fmpq_poly_mul_full_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem qp_mul_sum_finalize {csA csB zI : FmpzPoly} {da db outLen : Nat}
    (hda : 0 < da) (hdb : 0 < db) (hcsANe : csA ≠ []) (hcsBNe : csB ≠ [])
    (hout : outLen = csA.length + csB.length - 1) (hzILen : zI.length = outLen)
    (hsumI : ∀ t, t < outLen → zI.getD t 0 =
      intSum (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0) csA.length) :
    0 < da * db ∧
    qPolyNormalise (zI.map fun c : Int => (c : Rat) / (((da * db : Nat) : Int) : Rat)) =
      qPolyMul (qPolyOfZPoly csA da) (qPolyOfZPoly csB db) := by
  refine fmpq_poly_mul_raw hda hdb hcsANe hcsBNe (hzILen.trans hout) fun t ht => ?_
  have ht' : t < outLen := by omega
  rw [hsumI t ht']
  by_cases hle : csA.length ≤ t + 1
  · rw [← intSum_of_zero_above hle (fun ii hii _ => by
      simp only [show csA.getD ii 0 = 0 from list_getD_eq_zero_of_le hii, Int.zero_mul, ite_self])]
    exact intSum_congr fun ii hii => by simp [show ii ≤ t by omega]
  · have hgt : t + 1 ≤ csA.length := by omega
    rw [intSum_of_zero_above hgt (fun ii hii _ => by
      simp only [show ¬ ii ≤ t by omega, ↓reduceIte])]
    exact intSum_congr fun ii hii => by simp [show ii ≤ t by omega]

private theorem qp_mul_inner_step_eq (csA csB zI zJ : FmpzPoly) (i j outLen t : Nat)
    (ht : t < outLen) (hzJL : zJ.length = outLen)
    (hsumJ : ∀ t, t < outLen → zJ.getD t 0 = zI.getD t 0 +
      if i ≤ t ∧ t < i + j then csA.getD i 0 * csB.getD (t - i) 0 else 0) :
    (zJ.set (i + j) (zJ.getD (i + j) 0 + csA.getD i 0 * csB.getD j 0)).getD t 0 =
      zI.getD t 0 +
        if i ≤ t ∧ t < i + (j + 1) then csA.getD i 0 * csB.getD (t - i) 0 else 0 := by
  rw [list_getD_lt (by simp [hzJL]; exact ht)]
  by_cases hteq : t = i + j
  · subst hteq
    rw [List.getElem_set_self, hsumJ _ ht]
    have hlt1 : ¬ (i + j < i + j) := Nat.lt_irrefl _
    have hlt2 : i + j < i + (j + 1) := by omega
    have hsub : i + j - i = j := by omega
    simp only [Nat.le_add_right, hlt1, hlt2, hsub, and_false, and_true, ↓reduceIte, Int.add_zero]
  · rw [List.getElem_set_ne (by omega : i + j ≠ t), ← list_getD_lt (by omega : t < zJ.length),
        hsumJ t ht]
    congr 1; split <;> split <;> omega

private theorem qp_mul_inner_zero_eq (csA csB zI zJ : FmpzPoly) (i j outLen t : Nat)
    (ht : t < outLen) (hbj0 : csB.getD j 0 = 0)
    (hsumJ : ∀ t, t < outLen → zJ.getD t 0 = zI.getD t 0 +
      if i ≤ t ∧ t < i + j then csA.getD i 0 * csB.getD (t - i) 0 else 0) :
    zJ.getD t 0 = zI.getD t 0 +
      if i ≤ t ∧ t < i + (j + 1) then csA.getD i 0 * csB.getD (t - i) 0 else 0 := by
  rw [hsumJ t ht]
  by_cases hteq : t = i + j
  · subst hteq
    have hlt1 : ¬ (i + j < i + j) := Nat.lt_irrefl _
    have hlt2 : i + j < i + (j + 1) := by omega
    have hsub : i + j - i = j := by omega
    simp only [Nat.le_add_right, hlt1, hlt2, hsub, hbj0, and_false, and_true, ↓reduceIte,
      Int.mul_zero]
  · congr 1; split <;> split <;> omega

private theorem qp_mul_inner_done_eq (csA csB zI zJ : FmpzPoly) (i outLen t : Nat)
    (ht : t < outLen)
    (hsumI : ∀ t, t < outLen → zI.getD t 0 =
      intSum (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0) i)
    (hsumJ : ∀ t, t < outLen → zJ.getD t 0 = zI.getD t 0 +
      if i ≤ t ∧ t < i + csB.length then csA.getD i 0 * csB.getD (t - i) 0 else 0) :
    zJ.getD t 0 =
      intSum (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0) (i + 1) := by
  rw [hsumJ t ht, hsumI t ht]
  simp only [intSum]; congr 1
  by_cases hle1 : i ≤ t
  · by_cases hlt2 : t < i + csB.length
    · simp only [hle1, hlt2, and_self, ↓reduceIte]
    · simp only [hle1, hlt2, and_false, ↓reduceIte]
      rw [list_getD_eq_zero_of_le (by omega : csB.length ≤ t - i), Int.mul_zero]
  · simp only [hle1, false_and, ↓reduceIte]

private theorem qp_mul_outer_zero_eq (csA csB zI : FmpzPoly) (i outLen t : Nat)
    (ht : t < outLen) (hai0 : csA.getD i 0 = 0)
    (hsumI : ∀ t, t < outLen → zI.getD t 0 =
      intSum (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0) i) :
    zI.getD t 0 =
      intSum (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0) (i + 1) := by
  rw [hsumI t ht]; simp only [intSum, hai0, Int.zero_mul, ite_self, Int.add_zero]

private theorem qp_mul_can_dispatch {ctx pool arena res a b : BitVec 64}
    {st stF : PoolState} {ar' : ArenaState} {A B : FmpqPoly}
    {alloc' allocA allocB : Nat} {dRes' dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mF : Mem 64}
    (hExt0F : st.Extends stF) (hmF : (BiPool.At pool stF ⋆
      WithDom (FmpqPolyAtCap stF res (qPolyMul A B) alloc') dRes' ⋆
      (FlintArenaAt arena ar' ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)) mF) :
    (FlintPolyCtxPtrs ctx pool arena stF ar' ⋆
     WithDom (FmpqPolyAtCap stF res (qPolyMul A B) alloc') dRes' ⋆
     WithDom (FmpqPolyAtCap stF a A allocA) dA ⋆
     WithDom (FmpqPolyAtCap stF b B allocB) dB ⋆ R) mF := by
  have hmFA := sep_mono (P' := WithDom (FmpqPolyAtCap stF a A allocA) dA)
    (fun _ h => ⟨FmpqPolyAtCap.mono hExt0F h.1, h.2⟩)
    (fperm% hmF : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) mF)
  have hmFB := sep_mono (P' := WithDom (FmpqPolyAtCap stF b B allocB) dB)
    (fun _ h => ⟨FmpqPolyAtCap.mono hExt0F h.1, h.2⟩)
    (fperm% hmFA : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) mF)
  have hctxF := qp_ctxPtrs_pack (fperm% hmFB :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
     FlintArenaAt arena ar' ⋆ _) mF)
  fperm hctxF

private theorem qp_mul_fail_dispatch {ctx pool arena res a b : BitVec 64}
    {st stF : PoolState} {ar' : ArenaState} {A B : FmpqPoly}
    {alloc' allocA allocB : Nat} {dRes' dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mF : Mem 64}
    (hExt0F : st.Extends stF) (hmF : (BiPool.At pool stF ⋆
      WithDom (FmpqPolySlotCap res alloc') dRes' ⋆
      (FlintArenaAt arena ar' ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)) mF) :
    (FlintPolyCtxPtrs ctx pool arena stF ar' ⋆
     WithDom (FmpqPolySlotCap res alloc') dRes' ⋆
     WithDom (FmpqPolyAtCap stF a A allocA) dA ⋆
     WithDom (FmpqPolyAtCap stF b B allocB) dB ⋆ R) mF := by
  have hmFA := sep_mono (P' := WithDom (FmpqPolyAtCap stF a A allocA) dA)
    (fun _ h => ⟨FmpqPolyAtCap.mono hExt0F h.1, h.2⟩)
    (fperm% hmF : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) mF)
  have hmFB := sep_mono (P' := WithDom (FmpqPolyAtCap stF b B allocB) dB)
    (fun _ h => ⟨FmpqPolyAtCap.mono hExt0F h.1, h.2⟩)
    (fperm% hmFA : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) mF)
  have hctxF := qp_ctxPtrs_pack (fperm% hmFB :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
     FlintArenaAt arena ar' ⋆ _) mF)
  fperm hctxF

private theorem qp_mul_release_tmp {arena tmp : BitVec 64} {ar : ArenaState} {outLen : Nat}
    {tmpWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfTmp : (ar.clearRetired.bump (8 * outLen)).Wf)
    (htmpEq : tmp = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hfit : 8 * outLen ≤ 2 ^ 64) (htmpL : tmpWs.length = outLen)
    (hm : (FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆ MemDom ar.retired ⋆
      array64 tmp tmpWs ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 : (array64 tmp tmpWs ⋆
      (FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆ MemDom ar.retired ⋆ R)) m :=
    fperm% hm
  have h2 : (region tmp (8 * outLen) ⋆
      (FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆ MemDom ar.retired ⋆ R)) m :=
    sep_mono (P' := region tmp (8 * outLen))
      (fun _ ha => by rw [← htmpL]; exact array64_to_region (by omega) ha) h1
  rw [region_eq_memDom hfit] at h2
  exact arena_release_frame (ar0 := ar) (arF := ar.clearRetired.bump (8 * outLen))
    (dDead := inRange tmp (8 * outLen)) hwfTmp rfl rfl (Nat.le_add_right _ _)
    (fun k => by rw [htmpEq]; simp [ArenaState.clearRetired, ArenaState.bump])
    (fperm% h2)

private theorem qp_mul_steal_pack {ctx pool arena res a b tmp cRes0 hdRes0 ndH : BitVec 64}
    {st sti : PoolState} {ar : ArenaState} {A B : FmpqPoly} {zI : FmpzPoly}
    {da db n0 outLen alloc allocA allocB : Nat} {tmpI ws0 : List (BitVec 64)}
    {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {mi : Mem 64}
    (harWf : ar.Wf) (htmpLe : 8 * outLen ≤ ar.cap - ar.top)
    (htmpEq : tmp = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hdnz : (((da * db : Nat) : Int)) ≠ 0) (htmpILen : tmpI.length = outLen)
    (hzILen : zI.length = outLen) (houtLt : outLen < 2 ^ 58)
    (hws0Len : ws0.length = alloc) (hltRes0 : alloc < 2 ^ 58)
    (hdomRes0 : ∀ k, dRes k ↔ inRange res 32 k ∨ inRange cRes0 (8 * alloc) k)
    (hdenI : BigIntListDenotes sti tmpI zI)
    (hndDen : BigInt.Denotes sti ndH ((da * db : Nat) : Int))
    (hmi : (BiPool.At pool sti ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
      MemDom ar.retired ⋆ array64 tmp tmpI ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 res cRes0 ⋆ cell64 (res + 8#64) hdRes0 ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cRes0 ws0 ⋆
      WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mi) :
    let m1 := storeMem mi i64 res tmp
    let m2 := storeMem m1 i64 (res + 24#64) (BitVec.ofNat 64 outLen)
    let m3 := storeMem m2 i64 (res + 16#64) (BitVec.ofNat 64 outLen)
    let m4 := storeMem m3 i64 (res + 8#64) ndH
    let ar' := (ar.bump (8 * outLen)).retire (inRange cRes0 (8 * ws0.length))
    let dNew : BitVec 64 → Prop := fun k => inRange res 32 k ∨ inRange tmp (8 * outLen) k
    storeOk mi i64 res ∧ storeOk m1 i64 (res + 24#64) ∧
    storeOk m2 i64 (res + 16#64) ∧ storeOk m3 i64 (res + 8#64) ∧
    ar'.Wf ∧ ar.Extends ar' ∧ ar.Conserves ar' dRes dNew ∧
    (WithDom (FmpqPolyRawAtCap sti res zI (((da * db : Nat) : Int)) outLen) dNew ⋆
     (BiPool.At pool sti ⋆ FlintArenaAt arena ar' ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)) m4 := by
  intro m1 m2 m3 m4 ar' dNew
  obtain ⟨hstC, hm1⟩ := store_cell64 tmp (fperm% hmi : (cell64 res cRes0 ⋆ _) mi)
  obtain ⟨hstA, hm2⟩ := store_cell64 (BitVec.ofNat 64 outLen)
    (fperm% hm1 : (cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆ _) (storeMem mi i64 res tmp))
  obtain ⟨hstL, hm3⟩ := store_cell64 (BitVec.ofNat 64 outLen)
    (fperm% hm2 : (cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ _)
        (storeMem (storeMem mi i64 res tmp) i64 (res + 24#64) (BitVec.ofNat 64 outLen)))
  obtain ⟨hstD, hm4⟩ := store_cell64 ndH (fperm% hm3 : (cell64 (res + 8#64) hdRes0 ⋆ _)
        (storeMem (storeMem (storeMem mi i64 res tmp) i64 (res + 24#64)
          (BitVec.ofNat 64 outLen)) i64 (res + 16#64) (BitVec.ofNat 64 outLen)))
  have hmAr : (FlintArenaAt arena (ar.bump (8 * outLen)) ⋆ array64 cRes0 ws0 ⋆
      (BiPool.At pool sti ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       cell64 res tmp ⋆ cell64 (res + 8#64) ndH ⋆ cell64 (res + 16#64) (BitVec.ofNat 64 outLen) ⋆
       cell64 (res + 24#64) (BitVec.ofNat 64 outLen) ⋆ array64 tmp tmpI ⋆
       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)) m4 := by
    have h1 : (FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆ MemDom ar.retired ⋆
        (BiPool.At pool sti ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         cell64 res tmp ⋆ cell64 (res + 8#64) ndH ⋆ cell64 (res + 16#64) (BitVec.ofNat 64 outLen) ⋆
         cell64 (res + 24#64) (BitVec.ofNat 64 outLen) ⋆ array64 tmp tmpI ⋆ array64 cRes0 ws0 ⋆
         WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R))
        (storeMem (storeMem (storeMem (storeMem mi i64 res tmp) i64 (res + 24#64)
          (BitVec.ofNat 64 outLen)) i64 (res + 16#64) (BitVec.ofNat 64 outLen))
          i64 (res + 8#64) ndH) := fperm% hm4
    unfold FlintArenaAt at h1 ⊢; dsimp [ArenaState.clearRetired, ArenaState.bump] at h1 ⊢
    rw [memDom_empty] at h1; dsimp only [m4, m3, m2, m1]; fperm h1
  have hAbs := arena_absorb_array64 (by omega : 8 * ws0.length ≤ 2 ^ 64) hmAr
  refine ⟨hstC, hstA, hstL, hstD, ArenaState.Wf.retire (ArenaState.Wf.bump harWf htmpLe (by omega)),
    ArenaState.Extends.trans (ArenaState.Extends.bump ar _) (ArenaState.Extends.retire _ _), ?_,
    fmpqPolyRawAtCap_withDom_pack (st := sti) (p := res) (cPtr := tmp) (hd := ndH)
      (cs := zI) (den := ((da * db : Nat) : Int)) (hs := tmpI) (tail := [])
      (alloc := outLen) (D := dNew) hdnz (by omega) (by simp [htmpILen]) houtLt
      hdenI hndDen (fun _ => Iff.rfl) (by rw [List.append_nil, hzILen]; fperm hAbs)⟩
  intro k
  have hd1 := hdomRes0 k
  have hdlt : ar.Delta ar' k ↔ inRange tmp (8 * outLen) k := by
    rw [htmpEq]; simp [ar', ArenaState.Delta, ArenaState.retire, ArenaState.bump]
  dsimp only [ar', dNew, ArenaState.retire, ArenaState.bump] at hdlt ⊢
  rw [hws0Len]; grind

private theorem qp_mul_copy_pack {ctx pool arena res a b tmp cRes0 hdRes0 ndH : BitVec 64}
    {st sti : PoolState} {ar : ArenaState} {A B : FmpqPoly} {zI : FmpzPoly}
    {da db n0 outLen alloc allocA allocB : Nat} {tmpI wsK : List (BitVec 64)}
    {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {mk : Mem 64}
    (hwfTmp : (ar.clearRetired.bump (8 * outLen)).Wf)
    (htmpEq : tmp = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hdnz : (((da * db : Nat) : Int)) ≠ 0) (htmpILen : tmpI.length = outLen)
    (hzILen : zI.length = outLen) (hwsKLen : wsK.length = alloc)
    (houtLe : outLen ≤ alloc) (hltRes0 : alloc < 2 ^ 58)
    (htkK : wsK.take outLen = tmpI)
    (hdomRes0 : ∀ k, dRes k ↔ inRange res 32 k ∨ inRange cRes0 (8 * alloc) k)
    (hdenI : BigIntListDenotes sti tmpI zI)
    (hndDen : BigInt.Denotes sti ndH ((da * db : Nat) : Int))
    (hmk : (BiPool.At pool sti ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
      MemDom ar.retired ⋆ array64 tmp tmpI ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 res cRes0 ⋆ cell64 (res + 8#64) hdRes0 ⋆
      cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cRes0 wsK ⋆
      WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mk) :
    let m1 := storeMem mk i64 (res + 16#64) (BitVec.ofNat 64 outLen)
    let m2 := storeMem m1 i64 (res + 8#64) ndH
    let m3 := storeMem m2 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)
    storeOk mk i64 (res + 16#64) ∧ storeOk m1 i64 (res + 8#64) ∧ storeOk m2 i64 (arena + 8#64) ∧
    (WithDom (FmpqPolyRawAtCap sti res zI (((da * db : Nat) : Int)) alloc) dRes ⋆
     (BiPool.At pool sti ⋆ FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)) m3 := by
  intro m1 m2 m3
  obtain ⟨hstL, hmk1⟩ := store_cell64 (BitVec.ofNat 64 outLen)
    (fperm% hmk : (cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆ _) mk)
  obtain ⟨hstD, hmk2⟩ := store_cell64 ndH (fperm% hmk1 : (cell64 (res + 8#64) hdRes0 ⋆ _)
        (storeMem mk i64 (res + 16#64) (BitVec.ofNat 64 outLen)))
  obtain ⟨hstTop, hmk3⟩ := qp_mul_release_tmp hwfTmp htmpEq (by omega) htmpILen
    (fperm% hmk2 : (FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
      MemDom ar.retired ⋆ array64 tmp tmpI ⋆
      (BiPool.At pool sti ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       cell64 res cRes0 ⋆ cell64 (res + 8#64) ndH ⋆
       cell64 (res + 16#64) (BitVec.ofNat 64 outLen) ⋆
       cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cRes0 wsK ⋆
       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R))
      (storeMem (storeMem mk i64 (res + 16#64) (BitVec.ofNat 64 outLen)) i64 (res + 8#64) ndH))
  have hsplit : wsK = wsK.take outLen ++ wsK.drop outLen := (List.take_append_drop outLen wsK).symm
  refine ⟨hstL, hstD, hstTop,
    fmpqPolyRawAtCap_withDom_pack (st := sti) (p := res) (cPtr := cRes0) (hd := ndH)
      (cs := zI) (den := ((da * db : Nat) : Int)) (hs := wsK.take outLen)
      (tail := wsK.drop outLen) (alloc := alloc) (D := dRes) hdnz
      (by rw [htkK, htmpILen, hzILen]) (by simp [hwsKLen]; omega) hltRes0
      (by rw [htkK]; exact hdenI) hndDen hdomRes0
      (by rw [← hsplit, hzILen]; dsimp only [m3, m2, m1]; fperm hmk3)⟩

private theorem qp_mul_zero_take_step {st : PoolState} {ws : List (BitVec 64)} {k : Nat}
    (hk : k < ws.length) (hden : BigIntListDenotes st (ws.take k) (List.replicate k 0)) :
    BigIntListDenotes st ((ws.set k 1#64).take (k + 1)) (List.replicate (k + 1) 0) := by
  rw [List.take_succ_eq_append_getElem (by simp; exact hk), List.getElem_set_self,
      List.replicate_succ']
  have h1 : (ws.set k 1#64).take k = ws.take k := by
    apply List.ext_getElem (by simp)
    intro t ht1 _; simp only [List.length_take, List.length_set] at ht1
    simp [List.getElem_set_ne (by omega : k ≠ t)]
  rw [h1]; exact BigIntListDenotes.append hden ⟨BigInt.Denotes.zero st, trivial⟩

private theorem qp_mul_set_denotes {st st' : PoolState} {hs : List (BitVec 64)} {zs : FmpzPoly}
    {idx : Nat} {vH : BitVec 64} {vZ : Int}
    (hExt : st.Extends st') (hden : BigIntListDenotes st hs zs)
    (hv : BigInt.Denotes st' vH vZ) (hlen : hs.length = zs.length) :
    BigIntListDenotes st' (hs.set idx vH) (zs.set idx vZ) := by
  apply BigIntListDenotes.of_getElem (by simp [hlen])
  intro t ht1 ht2
  by_cases hteq : t = idx
  · subst hteq; simp only [List.getElem_set_self]; exact hv
  · simp only [List.getElem_set_ne (by omega : idx ≠ t)]
    exact BigIntListDenotes.getElem (BigIntListDenotes.mono hExt hden) t
      (by simp at ht1; exact ht1) (by simp at ht2; exact ht2)

private theorem qp_mul_take_set_step {ws tmpI : List (BitVec 64)} {k : Nat}
    (hk1 : k < ws.length) (hk2 : k < tmpI.length) (htk : ws.take k = tmpI.take k) :
    (ws.set k (tmpI[k]'hk2)).take (k + 1) = tmpI.take (k + 1) := by
  rw [List.take_succ_eq_append_getElem (by simp; exact hk1),
      List.take_succ_eq_append_getElem hk2, List.getElem_set_self]
  have h1 : (ws.set k (tmpI[k]'hk2)).take k = ws.take k := by
    apply List.ext_getElem (by simp)
    intro t ht1 _; simp only [List.length_take, List.length_set] at ht1
    simp [List.getElem_set_ne (by omega : k ≠ t)]
  rw [h1, htk]

private theorem qp_mul_load_coeff {st st' : PoolState} {p idx : BitVec 64} {P : FmpqPoly}
    {cs : FmpzPoly} {d allocP : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hd : 0 < d) (hn : zPolyIsNormal cs)
    (hz : cs = [] → d = 1) (hg : cs ≠ [] → (zPolyContent cs).gcd d = 1)
    (hP : P = qPolyOfZPoly cs d) (hilt : idx.toNat < cs.length)
    (hm : (WithDom (FmpqPolyAtCap st p P allocP) dP ⋆ R) m) :
    ∃ cPtr vH : BitVec 64,
      loadVal m i64 p = some cPtr ∧
      loadVal m i64 (cPtr + idx * 8#64) = some vH ∧
      BigInt.Denotes st' vH (cs.getD idx.toNat 0) := by
  obtain ⟨cs', d', cP', _, hs', tail', hd', hn', hz', hg', hP', _, hlen', _, _, hden',
      _, _, hflat'⟩ :=
    fmpqPolyAtCap_withDom_unpack hm
  have hU := fmpq_poly_canon_unique hd hd' hn hn' hz hz' hg hg' (hP.symm.trans hP')
  have hlt' : idx.toNat < (hs' ++ tail').length := by simp [hlen', ← hU.1]; omega
  refine ⟨cP', (hs' ++ tail')[idx.toNat]'hlt', loadVal_cell64 (fperm% hflat'),
    qp_array64_load_idx hlt' (fperm% hflat'), ?_⟩
  rw [List.getElem_append_left (by rw [hlen', ← hU.1]; exact hilt), list_getD_lt hilt]
  have h1 := BigIntListDenotes.getElem (BigIntListDenotes.mono hExt hden') idx.toNat
    (by rw [hlen', ← hU.1]; exact hilt) (by rw [← hU.1]; exact hilt)
  simpa [hU.1] using h1

private theorem qp_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs} (h : loadVal m i64 p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩
private theorem wp_st {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs} (h : storeOk m t p)
    (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩
private theorem wp_st_imm {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs} (h : storeOk m t p)
    (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (t := t) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

public section

/-- `fmpq_poly_mul(ctx, res, a, b) -> {0, 1}` (capacity-and-`ctx`-pointer-preserving mode). -/
theorem fmpq_poly_mul_cap_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hAlloc : Γ.Has "fmpq_poly_arena_alloc" fmpqPolyArenaAllocSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hAdd : Γ.Has "bi_add" biAddOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolyMulCapSpec xs m Q X → Func.wp Γ fmpq_poly_mul.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf, hm, hQ⟩
  obtain ⟨csA, da, cA, hdA, hsA, tailA, hda, hnA, hzA, hgA, hPA, hPlA, hlenA, halA, hltA,
    hdenA, hddA, hdA', hflatA⟩ := fmpqPolyAtCap_withDom_unpack
      (fperm% hm : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  obtain ⟨csB, db, cB, hdB, hsB, tailB, hdb, hnB, hzB, hgB, hPB, hPlB, hlenB, halB, hltB,
    hdenB, hddB, hdB', hflatAB⟩ := fmpqPolyAtCap_withDom_unpack
      (fperm% hm : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m)
  have hctxFlat := qp_ctxPtrs_unpack (fperm% hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldLa : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    loadVal_cell64 (fperm% hflatA)
  have hldLb : loadVal m i64 (b + 16#64) = some (BitVec.ofNat 64 csB.length) :=
    loadVal_cell64 (fperm% hflatAB)
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpq_poly_mul, fmpq_poly_mul_body]
  fsteps_straight; refine wp_ld hldLa ?_; fsteps_straight; refine wp_ld hldLb ?_; fsteps_straight
  refine wp_join_state0 (α := Unit) (fun _ m0 => m0 = m ∧ (A = [] ∨ B = []))
    (fun _ _ m0 ⟨rfl, hzeroCase⟩ => ?_) (fun Jz hJz => ?_)
  · have hmul0 : qPolyMul A B = qPolyZero := by
      rcases hzeroCase with rfl | rfl
      · rfl
      · apply qPoly_eq_of_normal_evalC (qPolyIsNormal_mul _ _) qPolyIsNormal_nil
        intro z; rw [evalQPolyComplex_mul, evalQPolyComplex_nil]; simp only [cMul_eq]; grind
    fsteps_straight; refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, alloc, dRes, _, hwf, fperm% hm, ?_⟩
    dsimp only; intro m1 hm1
    fsteps_straight; rw [← hmul0] at hm1
    exact (hQ 1#64 st ar alloc dRes m1 (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
      (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl (fperm% hm1)
  · fbranch hla0 hlaNz
    · exact hJz () m ⟨rfl, Or.inl (List.eq_nil_of_length_eq_zero (by
        have := bv64_eq_zero_toNat hla0; rw [hlaNat] at this; omega))⟩
    fbranch hlb0 hlbNz
    · exact hJz () m ⟨rfl, Or.inr (List.eq_nil_of_length_eq_zero (by
        have := bv64_eq_zero_toNat hlb0; rw [hlbNat] at this; omega))⟩
    have hAne : A ≠ [] := by
      intro h; apply hlaNz; rw [h] at hPlA; simp at hPlA; rw [← hPlA]; rfl
    have hBne : B ≠ [] := by
      intro h; apply hlbNz; rw [h] at hPlB; simp at hPlB; rw [← hPlB]; rfl
    have hcsANe : csA ≠ [] := by intro h; apply hAne; rw [hPA, h]; rfl
    have hcsBNe : csB ≠ [] := by intro h; apply hBne; rw [hPB, h]; rfl
    have hlaPos : 1 ≤ csA.length := by
      cases csA with | nil => exact absurd rfl hcsANe | cons _ _ => simp
    have hlbPos : 1 ≤ csB.length := by
      cases csB with | nil => exact absurd rfl hcsBNe | cons _ _ => simp
    fbranch hbigA hsmallA
    · exact (hQ 0#64 st ar alloc dRes m (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
        (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hm
    fbranch hbigB hsmallB
    · exact (hQ 0#64 st ar alloc dRes m (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
        (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hm
    have hlaLe : csA.length ≤ 0x0FFFFFFF := by rw [hlaNat] at hsmallA; exact hsmallA
    have hlbLe : csB.length ≤ 0x0FFFFFFF := by rw [hlbNat] at hsmallB; exact hsmallB
    obtain ⟨outLen, houtDef⟩ : ∃ x : Nat, x = csA.length + csB.length - 1 := ⟨_, rfl⟩
    have houtBv : BitVec.ofNat 64 csA.length + BitVec.ofNat 64 csB.length - 1 =
        BitVec.ofNat 64 outLen := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_add, hlaNat, hlbNat, Nat.mod_eq_of_lt (by omega)]
        change 1 ≤ csA.length + csB.length; omega)]
      rw [BitVec.toNat_add, hlaNat, hlbNat, Nat.mod_eq_of_lt (by omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change csA.length + csB.length - 1 = outLen; omega
    have houtNat : (BitVec.ofNat 64 outLen).toNat = outLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (fperm% hctxFlat)
    have hldArena : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hctxFlat)
    have hldDa : loadVal m i64 (a + 8#64) = some hdA := loadVal_cell64 (fperm% hflatA)
    have hldDb : loadVal m i64 (b + 8#64) = some hdB := loadVal_cell64 (fperm% hflatAB)
    refine ⟨pool, hldPool, arena, hldArena, hdA, hldDa, hdB, hldDb, ?_⟩
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨st, (da : Int), (db : Int), _, hwf, hddA, hddB, fperm% hctxFlat, ?_⟩
    dsimp only; intro ndH st1 m1 hwf1 hExt01 hndRes hm1
    fbranch hndOom hndOk
    · exact (hQ 0#64 st1 ar alloc dRes m1 (Or.inl rfl) hwf1 hExt01 harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
        (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (qp_mul_fail_dispatch hExt01 (fperm% hm1))
    have hndDen : BigInt.Denotes st1 ndH (((da * db : Nat) : Int)) := by
      have h := hndRes.resolve_left hndOk
      have : (da : Int) * (db : Int) = ((da * db : Nat) : Int) := by omega
      rwa [this] at h
    have hldTop : loadVal m1 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
      loadVal_cell64 (by unfold FlintArenaAt at hm1; fperm hm1)
    have hbytesNat : (BitVec.ofNat 64 outLen * 8).toNat = 8 * outLen := by
      rw [BitVec.toNat_mul, houtNat, show (8 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    have halOut : (((if (BitVec.ofNat 64 outLen * 8).toNat = 0 then 8
        else (BitVec.ofNat 64 outLen * 8).toNat) + 7) / 8) * 8 = 8 * outLen := by
      rw [hbytesNat]; split <;> omega
    fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight
    dsimp only [lift2]; rw [houtBv]
    have hEnter := arena_enter_frame (fperm% hm1 : (FlintArenaAt arena ar ⋆ _) m1)
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired harWf, fperm% hEnter, ?_⟩
    dsimp only; intro tmp m2 htmpRes
    fbranch htmp0 htmpNz
    · rcases htmpRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
      · have hBackAr : (FlintArenaAt arena ar ⋆
            (BiPool.At pool st1 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
             WithDom (FmpqPolySlotCap res alloc) dRes ⋆
             WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
             WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)) m2 := by
          unfold FlintArenaAt at hm2 ⊢; dsimp [ArenaState.clearRetired] at hm2
          rw [memDom_empty] at hm2; fperm hm2
        exact (hQ 0#64 st1 ar alloc dRes m2 (Or.inl rfl) hwf1 hExt01 harWf
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
          (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
          (qp_mul_fail_dispatch hExt01 (fperm% hBackAr))
      · exact absurd htmp0 hne
    rcases htmpRes with ⟨h0, _⟩ | ⟨htmpEq, _, htmpLe, hwfTmp, hExtTmp, hm2⟩
    · exact absurd h0 htmpNz
    rw [halOut] at htmpLe hwfTmp hExtTmp hm2
    obtain ⟨tmpInit, htmpLen, hm2Arr⟩ := qp_region_to_array64_sep (n := outLen) (by omega)
      (fperm% hm2 : (region tmp (8 * outLen) ⋆ _) m2)
    have hReleaseFail : ∀ {stF : PoolState} {tmpWs : List (BitVec 64)} {mF : Mem 64},
        stF.Wf → st.Extends stF → tmpWs.length = outLen →
        (BiPool.At pool stF ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
         MemDom ar.retired ⋆ array64 tmp tmpWs ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         WithDom (FmpqPolySlotCap res alloc) dRes ⋆
         WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF →
        storeOk mF i64 (arena + 8#64) ∧
        Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
      intro stF tmpWs mF hwfF hExtF htmpL hmF
      obtain ⟨hstTop, hmRel⟩ := qp_mul_release_tmp hwfTmp htmpEq (by omega) htmpL
        (fperm% hmF : (FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
          MemDom ar.retired ⋆ array64 tmp tmpWs ⋆
          (BiPool.At pool stF ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
           WithDom (FmpqPolySlotCap res alloc) dRes ⋆
           WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)) mF)
      exact ⟨hstTop, (hQ 0#64 stF ar alloc dRes _ (Or.inl rfl) hwfF hExtF harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
        (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
        (qp_mul_fail_dispatch hExtF (fperm% hmRel))⟩
    -- Zero-initialize tmp[0..outLen-1]
    fwhile_vars (μ := fun k => outLen - k.toNat)
      (inv := fun k mk =>
        ∃ tmpWs : List (BitVec 64),
          k.toNat ≤ outLen ∧ tmpWs.length = outLen ∧
          BigIntListDenotes st1 (tmpWs.take k.toNat) (List.replicate k.toNat 0) ∧
          (BiPool.At pool st1 ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
           MemDom ar.retired ⋆ array64 tmp tmpWs ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
           WithDom (FmpqPolySlotCap res alloc) dRes ⋆
           WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mk)
    · rintro ⟨tmpWs, hkle, htmpWsLen, htmpZero, hmk⟩
      fbranch hklt hkge
      · rw [houtNat] at hklt
        obtain ⟨hstK, hmk1⟩ := qp_array64_store_idx (i := k) (v := 1#64) (by omega)
          (fperm% hmk : (array64 tmp tmpWs ⋆ _) mk)
        have hk1 : (k + 1#64).toNat = k.toNat + 1 := qp_add1_toNat (by omega)
        fsteps_straight; dsimp only; refine wp_st_imm hstK ?_; fsteps_straight
        refine hBack (k + 1#64) _ (by omega) ⟨tmpWs.set k.toNat 1#64, by omega,
          by simp [htmpWsLen], by rw [hk1]; exact qp_mul_zero_take_step (by omega) htmpZero,
          fperm% hmk1⟩
      · rw [houtNat] at hkge
        have hkEq : k.toNat = outLen := by omega
        rw [hkEq, List.take_of_length_le (by omega)] at htmpZero
        -- Outer schoolbook loop i = 0 .. la - 1
        fwhile_vars (μ := fun i => csA.length - i.toNat)
          (inv := fun i mi =>
            ∃ (sti : PoolState) (tmpI : List (BitVec 64)) (zI : FmpzPoly),
              sti.Wf ∧ st1.Extends sti ∧ i.toNat ≤ csA.length ∧
              tmpI.length = outLen ∧ zI.length = outLen ∧
              BigIntListDenotes sti tmpI zI ∧
              (∀ t, t < outLen → zI.getD t 0 = intSum
                (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0) i.toNat) ∧
              (BiPool.At pool sti ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
               MemDom ar.retired ⋆ array64 tmp tmpI ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               WithDom (FmpqPolySlotCap res alloc) dRes ⋆
               WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mi)
        · rintro ⟨sti, tmpI, zI, hwfI, hExt1I, hile, htmpILen, hzILen, hdenI, hsumI, hmi⟩
          have hExt0I := PoolState.Extends.trans hExt01 hExt1I
          fbranch hilt hige
          · rw [hlaNat] at hilt
            obtain ⟨cA', vA, hldPA, hldAi, hAiDen⟩ :=
              qp_mul_load_coeff hExt0I hda hnA hzA hgA hPA hilt
                (fperm% hmi : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) mi)
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := qp_add1_toNat (by omega)
            refine ⟨cA', hldPA, vA, hldAi, ?_⟩
            refine wp_join_state0 (α := Unit) (fun _ mN =>
              ∃ (stN : PoolState) (tmpN : List (BitVec 64)) (zN : FmpzPoly),
                stN.Wf ∧ st1.Extends stN ∧ tmpN.length = outLen ∧ zN.length = outLen ∧
                BigIntListDenotes stN tmpN zN ∧
                (∀ t, t < outLen → zN.getD t 0 =
                  intSum (fun ii => if ii ≤ t then csA.getD ii 0 * csB.getD (t - ii) 0 else 0)
                    (i.toNat + 1)) ∧
                (BiPool.At pool stN ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
                 MemDom ar.retired ⋆ array64 tmp tmpN ⋆ cell64 ctx pool ⋆
                 cell64 (ctx + 8#64) arena ⋆ WithDom (FmpqPolySlotCap res alloc) dRes ⋆
                 WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                 WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mN)
              (fun _ _ mN ⟨stN, tmpN, zN, hwfN, hExtN, htmpNL, hzNL, hdenN, hsumN, hmN⟩ => by
                fsteps_straight; exact hBack (i + 1#64) mN (by omega)
                  ⟨stN, tmpN, zN, hwfN, hExtN, by omega, htmpNL, hzNL, hdenN,
                   by rw [hi1]; exact hsumN, hmN⟩)
              (fun Jout hJout => ?_)
            fbranch haiNz haiZero
            · fwhile_vars (μ := fun j => csB.length - j.toNat)
                (inv := fun j mj =>
                  ∃ (stj : PoolState) (tmpJ : List (BitVec 64)) (zJ : FmpzPoly),
                    stj.Wf ∧ sti.Extends stj ∧ j.toNat ≤ csB.length ∧
                    tmpJ.length = outLen ∧ zJ.length = outLen ∧
                    BigIntListDenotes stj tmpJ zJ ∧
                    (∀ t, t < outLen → zJ.getD t 0 =
                      zI.getD t 0 +
                        if i.toNat ≤ t ∧ t < i.toNat + j.toNat then
                          csA.getD i.toNat 0 * csB.getD (t - i.toNat) 0
                        else 0) ∧
                    (BiPool.At pool stj ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
                     MemDom ar.retired ⋆ array64 tmp tmpJ ⋆ cell64 ctx pool ⋆
                     cell64 (ctx + 8#64) arena ⋆ WithDom (FmpqPolySlotCap res alloc) dRes ⋆
                     WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                     WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mj)
              · rintro ⟨stj, tmpJ, zJ, hwfJ, hExtIJ, hjle, htmpJL, hzJL, hdenJ, hsumJ, hmj⟩
                have hExt0J := PoolState.Extends.trans hExt0I hExtIJ
                have hExt1J := PoolState.Extends.trans hExt1I hExtIJ
                fbranch hjlt hjge
                · rw [hlbNat] at hjlt
                  obtain ⟨cB', vB, hldPB, hldBj, hBjDen⟩ :=
                    qp_mul_load_coeff hExt0J hdb hnB hzB hgB hPB hjlt
                      (fperm% hmj : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) mj)
                  have hj1 : (j + 1#64).toNat = j.toNat + 1 := qp_add1_toNat (by omega)
                  refine ⟨cB', hldPB, vB, hldBj, ?_⟩
                  refine wp_join_state0 (α := Unit) (fun _ mN =>
                    ∃ (stN : PoolState) (tmpN : List (BitVec 64)) (zN : FmpzPoly),
                      stN.Wf ∧ sti.Extends stN ∧ tmpN.length = outLen ∧ zN.length = outLen ∧
                      BigIntListDenotes stN tmpN zN ∧
                      (∀ t, t < outLen → zN.getD t 0 =
                        zI.getD t 0 +
                          if i.toNat ≤ t ∧ t < i.toNat + (j.toNat + 1) then
                            csA.getD i.toNat 0 * csB.getD (t - i.toNat) 0
                          else 0) ∧
                      (BiPool.At pool stN ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
                       MemDom ar.retired ⋆ array64 tmp tmpN ⋆ cell64 ctx pool ⋆
                       cell64 (ctx + 8#64) arena ⋆ WithDom (FmpqPolySlotCap res alloc) dRes ⋆
                       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mN)
                    (fun _ _ mN ⟨stN, tmpN, zN, hwfN, hExtIN, htmpNL, hzNL, hdenN, hsumN, hmN⟩ => by
                      fsteps_straight; exact hBack (j + 1#64) mN (by omega)
                        ⟨stN, tmpN, zN, hwfN, hExtIN, by omega, htmpNL, hzNL, hdenN,
                         by rw [hj1]; exact hsumN, hmN⟩)
                    (fun Jin hJin => ?_)
                  fbranch hbjNz hbjZero
                  · refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                    refine ⟨stj, csA.getD i.toNat 0, csB.getD j.toNat 0, _, hwfJ,
                      BigInt.Denotes.mono hExtIJ hAiDen, hBjDen, fperm% hmj, ?_⟩
                    dsimp only; intro prodH st2 m2 hwf2 hExtJ2 hprodRes hm2
                    have hExt02 := PoolState.Extends.trans hExt0J hExtJ2
                    have hExtI2 := PoolState.Extends.trans hExtIJ hExtJ2
                    fbranch hprodOom hprodOk
                    · obtain ⟨hstT, hret⟩ := hReleaseFail (mF := m2) hwf2 hExt02 htmpJL
                        (fperm% hm2)
                      fsteps_straight; exact wp_st hstT hret
                    have hprodDen := hprodRes.resolve_left hprodOk
                    have hijNat : (i + j).toNat = i.toNat + j.toNat := by
                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                    have hijLt : (i + j).toNat < tmpJ.length := by rw [hijNat, htmpJL]; omega
                    have hldTmp : loadVal m2 i64 (tmp + (i + j) * 8#64) =
                        some (tmpJ[(i + j).toNat]'hijLt) := qp_array64_load_idx hijLt (fperm% hm2)
                    have htmpDen : BigInt.Denotes st2 (tmpJ[(i + j).toNat]'hijLt)
                        (zJ.getD (i.toNat + j.toNat) 0) := by
                      rw [list_getD_lt (by omega : i.toNat + j.toNat < zJ.length)]
                      have hd := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtJ2 hdenJ)
                        (i.toNat + j.toNat) (by omega) (by omega)
                      simpa [hijNat] using hd
                    fsteps_straight; refine wp_ld hldTmp ?_; fsteps_straight
                    refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
                    refine ⟨st2, zJ.getD (i.toNat + j.toNat) 0,
                      csA.getD i.toNat 0 * csB.getD j.toNat 0, _, hwf2, htmpDen, hprodDen,
                      fperm% hm2, ?_⟩
                    dsimp only; intro sumH st3 m3 hwf3 hExt23 hsumRes hm3
                    have hExt03 := PoolState.Extends.trans hExt02 hExt23
                    have hExtI3 := PoolState.Extends.trans hExtI2 hExt23
                    fbranch hsumOom hsumOk
                    · obtain ⟨hstT, hret⟩ := hReleaseFail (mF := m3) hwf3 hExt03 htmpJL
                        (fperm% hm3)
                      fsteps_straight; exact wp_st hstT hret
                    have hsumDen := hsumRes.resolve_left hsumOk
                    obtain ⟨hstS, hm4⟩ := qp_array64_store_idx (i := i + j) (v := sumH) hijLt
                      (fperm% hm3 : (array64 tmp tmpJ ⋆ _) m3)
                    let zNext := zJ.set (i.toNat + j.toNat)
                      (zJ.getD (i.toNat + j.toNat) 0 + csA.getD i.toNat 0 * csB.getD j.toNat 0)
                    fsteps_straight; dsimp only; refine wp_st hstS ?_; fsteps_straight
                    refine hJin () _ ⟨st3, tmpJ.set (i + j).toNat sumH, zNext, hwf3, hExtI3,
                      by simp [htmpJL], by simp [zNext, hzJL], ?_, fun t ht =>
                        qp_mul_inner_step_eq csA csB zI zJ i.toNat j.toNat outLen t ht hzJL hsumJ,
                      fperm% hm4⟩
                    rw [hijNat]
                    exact qp_mul_set_denotes (PoolState.Extends.trans hExtJ2 hExt23) hdenJ hsumDen
                      (by omega)
                  · have hbj0 : csB.getD j.toNat 0 = 0 :=
                      (BigInt.Denotes.eq_one_iff hBjDen).mp hbjZero
                    exact hJin () mj ⟨stj, tmpJ, zJ, hwfJ, hExtIJ, htmpJL, hzJL, hdenJ, fun t ht =>
                        qp_mul_inner_zero_eq csA csB zI zJ i.toNat j.toNat outLen t ht hbj0 hsumJ,
                      hmj⟩
                · rw [hlbNat] at hjge
                  have hjEq : j.toNat = csB.length := by omega
                  rw [hjEq] at hsumJ
                  exact hJout () mj ⟨stj, tmpJ, zJ, hwfJ, hExt1J, htmpJL, hzJL, hdenJ,
                    fun t ht => qp_mul_inner_done_eq csA csB zI zJ i.toNat outLen t ht hsumI hsumJ,
                    hmj⟩
              · fsteps_straight
                exact hJ 0#64 mi ⟨sti, tmpI, zI, hwfI, PoolState.Extends.refl sti, Nat.zero_le _,
                  htmpILen, hzILen, hdenI, fun t ht => by
                    have h0 : ¬ (i.toNat ≤ t ∧ t < i.toNat + (0#64).toNat) := by simp
                    simp only [h0, ↓reduceIte, Int.add_zero], hmi⟩
            · have hai0 : csA.getD i.toNat 0 = 0 := (BigInt.Denotes.eq_one_iff hAiDen).mp haiZero
              exact hJout () mi ⟨sti, tmpI, zI, hwfI, hExt1I, htmpILen, hzILen, hdenI,
                fun t ht => qp_mul_outer_zero_eq csA csB zI i.toNat outLen t ht hai0 hsumI, hmi⟩
          · -- Outer loop exit: copy or steal tmp into res, then canonicalise
            rw [hlaNat] at hige
            have hiEq : i.toNat = csA.length := by omega
            rw [hiEq] at hsumI
            have hmulMath := qp_mul_sum_finalize hda hdb hcsANe hcsBNe houtDef hzILen hsumI
            rw [← hPA, ← hPB] at hmulMath
            obtain ⟨cRes0, hdRes0, n0, ws0, hn0le, hws0Len, hltRes0, hdomRes0, hflatRes⟩ :=
              fmpqPolySlotCap_withDom_unpack
                (fperm% hmi : (WithDom (FmpqPolySlotCap res alloc) dRes ⋆ _) mi)
            have hldAlloc : loadVal mi i64 (res + 24#64) = some (BitVec.ofNat 64 alloc) :=
              loadVal_cell64 (fperm% hflatRes)
            have halNat : (BitVec.ofNat 64 alloc).toNat = alloc := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            refine ⟨BitVec.ofNat 64 alloc, hldAlloc, ?_⟩
            fbranch hgeAlloc hltAlloc
            · rw [halNat, houtNat] at hgeAlloc
              fwhile_vars (μ := fun k => outLen - k.toNat)
                (inv := fun k mk =>
                  ∃ wsK : List (BitVec 64),
                    k.toNat ≤ outLen ∧ wsK.length = alloc ∧
                    wsK.take k.toNat = tmpI.take k.toNat ∧
                    (BiPool.At pool sti ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
                     MemDom ar.retired ⋆ array64 tmp tmpI ⋆ cell64 ctx pool ⋆
                     cell64 (ctx + 8#64) arena ⋆ cell64 res cRes0 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                     cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                     cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cRes0 wsK ⋆
                     WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                     WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mk)
              · rintro ⟨wsK, hkle, hwsKLen, htkK, hmk⟩
                fbranch hklt hkge
                · rw [houtNat] at hklt
                  have hldPRes : loadVal mk i64 res = some cRes0 := loadVal_cell64 (fperm% hmk)
                  have hldTmpK : loadVal mk i64 (tmp + k * 8#64) =
                      some (tmpI[k.toNat]'(by omega)) := qp_array64_load_idx (by omega) (fperm% hmk)
                  obtain ⟨hstK, hmk1⟩ := qp_array64_store_idx (i := k)
                    (v := tmpI[k.toNat]'(by omega)) (by omega)
                    (fperm% hmk : (array64 cRes0 wsK ⋆ _) mk)
                  have hk1 : (k + 1#64).toNat = k.toNat + 1 := qp_add1_toNat (by omega)
                  fsteps_straight; refine wp_ld hldPRes ?_; fsteps_straight
                  refine wp_ld hldTmpK ?_; fsteps_straight; dsimp only; refine wp_st hstK ?_
                  fsteps_straight
                  refine hBack (k + 1#64) _ (by omega) ⟨wsK.set k.toNat (tmpI[k.toNat]'(by omega)),
                    by omega, by simp [hwsKLen],
                    by rw [hk1]; exact qp_mul_take_set_step (by omega) (by omega) htkK,
                    fperm% hmk1⟩
                · rw [houtNat] at hkge
                  have hkEq : k.toNat = outLen := by omega
                  rw [hkEq, show tmpI.take outLen = tmpI from
                    List.take_of_length_le (by omega)] at htkK
                  obtain ⟨hstL, hstD, hstTop, hraw⟩ := qp_mul_copy_pack hwfTmp htmpEq
                    (by have := hmulMath.1; omega) htmpILen hzILen hwsKLen hgeAlloc hltRes0 htkK
                    hdomRes0 hdenI (BigInt.Denotes.mono hExt1I hndDen) hmk
                  fsteps_straight; refine wp_st hstL ?_; fsteps_straight
                  refine wp_st hstD ?_; fsteps_straight; refine wp_st hstTop ?_; fsteps_straight
                  refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
                  refine ⟨sti, zI, ((da * db : Nat) : Int), alloc, dRes, _, hwfI,
                    fperm% hraw, ?_⟩
                  dsimp only; intro rc2 stF mF hrc2 hwfF hExtIF
                  have hExt0F := PoolState.Extends.trans hExt0I hExtIF
                  constructor
                  · intro _ hmF
                    rw [hmulMath.2] at hmF
                    exact (hQ 1#64 stF ar alloc dRes mF (Or.inr rfl) hwfF hExt0F harWf
                      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
                      (fun _ => ⟨rfl, rfl, rfl⟩)).1 rfl
                      (qp_mul_can_dispatch hExt0F (fperm% hmF))
                  · intro _ hmF
                    exact (hQ 0#64 stF ar alloc dRes mF (Or.inl rfl) hwfF hExt0F harWf
                      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
                      (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
                      (qp_mul_fail_dispatch hExt0F (fperm% hmF))
              · fsteps_straight
                exact hJ 0#64 mi ⟨ws0, Nat.zero_le _, hws0Len, by simp, fperm% hflatRes⟩
            · rw [halNat, houtNat] at hltAlloc
              have hNoRFalse :
                  ¬ (if A = [] ∨ B = [] then 0 else A.length + B.length - 1) ≤ alloc := by
                simp only [hAne, hBne, or_self, ↓reduceIte]; omega
              obtain ⟨hstC, hstA, hstL, hstD, har'Wf, har'Ext, har'Cons, hraw⟩ :=
                qp_mul_steal_pack harWf htmpLe htmpEq (by have := hmulMath.1; omega)
                  htmpILen hzILen (by omega) hws0Len hltRes0 hdomRes0 hdenI
                  (BigInt.Denotes.mono hExt1I hndDen) (fperm% hflatRes :
                    (BiPool.At pool sti ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * outLen)) ⋆
                     MemDom ar.retired ⋆ array64 tmp tmpI ⋆ cell64 ctx pool ⋆
                     cell64 (ctx + 8#64) arena ⋆ cell64 res cRes0 ⋆ cell64 (res + 8#64) hdRes0 ⋆
                     cell64 (res + 16#64) (BitVec.ofNat 64 n0) ⋆
                     cell64 (res + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cRes0 ws0 ⋆
                     WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                     WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mi)
              fsteps_straight; refine wp_st hstC ?_; fsteps_straight
              refine wp_st hstA ?_; fsteps_straight; refine wp_st hstL ?_; fsteps_straight
              refine wp_st hstD ?_; fsteps_straight
              refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
              refine ⟨sti, zI, ((da * db : Nat) : Int), outLen, _, _, hwfI,
                fperm% hraw, ?_⟩
              dsimp only; intro rc2 stF mF hrc2 hwfF hExtIF
              have hExt0F := PoolState.Extends.trans hExt0I hExtIF
              constructor
              · intro _ hmF
                rw [hmulMath.2] at hmF
                exact (hQ 1#64 stF _ outLen _ mF (Or.inr rfl) hwfF hExt0F har'Wf har'Ext
                  har'Cons (fun h => absurd h hNoRFalse)).1 rfl
                  (qp_mul_can_dispatch hExt0F (fperm% hmF))
              · intro _ hmF
                exact (hQ 0#64 stF _ outLen _ mF (Or.inl rfl) hwfF hExt0F har'Wf har'Ext
                  har'Cons (fun h => absurd h hNoRFalse)).2 rfl
                  (qp_mul_fail_dispatch hExt0F (fperm% hmF))
        · fsteps_straight
          exact hJ 0#64 mk ⟨st1, tmpWs, List.replicate outLen 0, hwf1, PoolState.Extends.refl st1,
            Nat.zero_le _, htmpWsLen, List.length_replicate, htmpZero,
            fun t ht => by
              rw [list_getD_lt (by simp; exact ht), List.getElem_replicate]; rfl, hmk⟩
    · fsteps_straight
      exact hJ 0#64 m2 ⟨tmpInit, Nat.zero_le _, htmpLen, by simp [BigIntListDenotes],
        fperm% hm2Arr⟩

/-- `fmpq_poly_mul`: `Spec/Poly.lean` corollary. -/
theorem fmpq_poly_mul_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hAlloc : Γ.Has "fmpq_poly_arena_alloc" fmpqPolyArenaAllocSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hAdd : Γ.Has "bi_add" biAddOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolyMulSpec xs m Q X → Func.wp Γ fmpq_poly_mul.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, h1⟩ := qp_ctxAt_to_ptrs (fperm% hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨alloc, h2⟩ := qp_slot_withDom_to_cap (fperm% h1 : (WithDom (FmpqPolySlot res) dRes ⋆ _) m)
  obtain ⟨allocA, dA, h3⟩ := qp_at_to_withDom_atCap (fperm% h2 : (FmpqPolyAt st a A ⋆ _) m)
  obtain ⟨allocB, dB, h4⟩ := qp_at_to_withDom_atCap (fperm% h3 : (FmpqPolyAt st b B ⋆ _) m)
  exact fmpq_poly_mul_cap_wp Γ hZero hAlloc hMul hAdd hCan (ctx, res, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf,
     fperm% h4, fun rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hAExt hCons _ =>
      ⟨fun h1' hm' => (hQ rc st' ar' dRes' m' hrc hwf' hExt har' hAExt hCons).1 h1'
        (by
          have m1 := qp_ctxPtrs_to_at (fperm% hm' :
            (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
          have m2 := qp_withDom_atCap_to_withDom_at (fperm% m1 :
            (WithDom (FmpqPolyAtCap st' res _ alloc') dRes' ⋆ _) m')
          have m3 := qp_withDom_atCap_to_at (fperm% m2 :
            (WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆ _) m')
          have m4 := qp_withDom_atCap_to_at (fperm% m3 :
            (WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ _) m')
          fperm m4),
       fun h0' hm' => (hQ rc st' ar' dRes' m' hrc hwf' hExt har' hAExt hCons).2 h0'
        (by
          have m1 := qp_ctxPtrs_to_at (fperm% hm' :
            (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
          have m2 := qp_withDom_slotCap_to_withDom_slot (fperm% m1 :
            (WithDom (FmpqPolySlotCap res alloc') dRes' ⋆ _) m')
          have m3 := qp_withDom_atCap_to_at (fperm% m2 :
            (WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆ _) m')
          have m4 := qp_withDom_atCap_to_at (fperm% m3 :
            (WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ _) m')
          fperm m4)⟩⟩

theorem fmpq_poly_mul_full_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hAlloc : Γ.Has "fmpq_poly_arena_alloc" fmpqPolyArenaAllocSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hAdd : Γ.Has "bi_add" biAddOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolyMulFullSpec xs m Q X → Func.wp Γ fmpq_poly_mul.body xs m Q X :=
  Spec.impl_or (fmpq_poly_mul_wp Γ hZero hAlloc hMul hAdd hCan)
    (fmpq_poly_mul_cap_wp Γ hZero hAlloc hMul hAdd hCan)

end

end LeanQbe.T.Examples.Flint.Proofs
