/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.Dcel2DCert
public import LeanQbe.T.Examples.BRep.Spec.Dcel2DCert
public import LeanQbe.T.Examples.BRep.Proofs.Dcel2DMath
public import LeanQbe.T.Examples.BRep.Proofs.Dcel2DCoreWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.FrameCalc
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
# FrameCalc V2.10 WP Proofs & Closed `QbeUnit` for Phase 3b 2D Line+Conic DCEL
  (`BRep/Proofs/Dcel2DWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for functions `5`–`11`
of `BRep/Src/Dcel2DCert.lean` (importing functions `1`–`4` from `Dcel2DCoreWp.lean`), plus closed
`brepDcel2DEnv`, `brepDcel2DSegCert`, `brepDcel2DCertMod_ok`, and `brepDcel2DUnit : QbeUnit`
ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.Dcel2DCert
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Load, BitVec & List-Prefix Helpers -/

private theorem wp_load32_d2 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_d2 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem bv32_zext64_toNat_d2 (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ofNat_toNat_d2 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_add1_toNat_d2 {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem bv64_mul32_d2 (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_mul64_d2 (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem zext32_eq_iff_d2 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) ↔
      a = b := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_d2 a ha, bv32_zext64_toNat_d2 b hb] at hn; exact hn
  · intro h; subst h; rfl

private theorem zext32_eq_bv_iff_d2 {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_d2 a ha] at hn; exact hn
  · intro h
    apply BitVec.eq_of_toNat_eq; rw [bv32_zext64_toNat_d2 a ha]; exact h

private theorem bv32_ofNat_eq_iff_d2 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn
    exact hn
  · intro h; subst h; rfl

private theorem bv64_and1_eq_zero_iff_d2 (x : BitVec 64) :
    (x &&& 1#64) = 0#64 ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at hn
    exact hn
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod]
    exact h

private theorem bv64_ushr1_toNat_d2 (x : BitVec 64) :
    (x >>> (1 : BitVec 64)).toNat = x.toNat / 2 := by
  have h1 : (x >>> (1 : BitVec 64)).toNat = x.toNat >>> 1 := rfl
  rw [h1, Nat.shiftRight_eq_div_pow]

private theorem zext32_eq_zero_iff_d2 {a : Nat} (ha : a < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = 0#64 ↔ a = 0 :=
  zext32_eq_bv_iff_d2 ha

private theorem zext32_eq_one_iff_d2 {a : Nat} (ha : a < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = 1#64 ↔ a = 1 :=
  zext32_eq_bv_iff_d2 ha

private theorem fail6_iff_d2 {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem cycArr_at_bv {p : BitVec 64} {cs : List Dcel2DCycleModel} {m : Mem 64}
    (hArr : Dcel2DCycleArrayAt p cs m) (k : BitVec 64) (hk : k.toNat < cs.length) :
    Dcel2DCycleAt (p + k * (32 : BitVec 64)) (cs[k.toNat]'hk) m := by
  rw [bv64_mul32_d2]; exact hArr.2 k.toNat hk

private theorem mergeArr_at_bv {p : BitVec 64} {fs : List Dcel2DMergeEntryModel} {m : Mem 64}
    (hArr : Dcel2DMergeArrayAt p fs m) (k : BitVec 64) (hk : k.toNat < fs.length) :
    Dcel2DMergeEntryAt (p + k * (32 : BitVec 64)) (fs[k.toNat]'hk) m := by
  rw [bv64_mul32_d2]; exact hArr.2 k.toNat hk

private theorem mergeArr_at_zext {p : BitVec 64} {fs : List Dcel2DMergeEntryModel} {m : Mem 64}
    (hArr : Dcel2DMergeArrayAt p fs m) {n : Nat} (hn32 : n < 2 ^ 32) (hn : n < fs.length) :
    Dcel2DMergeEntryAt (p + BitVec.zeroExtend 64 (BitVec.ofNat 32 n) * (32 : BitVec 64))
      (fs[n]'hn) m := by
  rw [bv64_mul32_d2, bv32_zext64_toNat_d2 n hn32]; exact hArr.2 n hn

private theorem heArr_at_bv2 {p : BitVec 64} {hes : List Dcel2DHeModel} {m : Mem 64}
    (hArr : Dcel2DHeArrayAt p hes m) (k : BitVec 64) (hk : k.toNat < hes.length) :
    Dcel2DHeAt (p + k * (32 : BitVec 64)) (hes[k.toNat]'hk) m := by
  rw [bv64_mul32_d2]; exact hArr.2 k.toNat hk

private theorem heArr_at_zext2 {p : BitVec 64} {hes : List Dcel2DHeModel} {m : Mem 64}
    (hArr : Dcel2DHeArrayAt p hes m) {n : Nat} (hn32 : n < 2 ^ 32) (hn : n < hes.length) :
    Dcel2DHeAt (p + BitVec.zeroExtend 64 (BitVec.ofNat 32 n) * (32 : BitVec 64))
      (hes[n]'hn) m := by
  rw [bv64_mul32_d2, bv32_zext64_toNat_d2 n hn32]; exact hArr.2 n hn

private theorem starArr_at_bv2 {p : BitVec 64} {stars : List Dcel2DStarEntryModel} {m : Mem 64}
    (hArr : Dcel2DStarArrayAt p stars m) (k : BitVec 64) (hk : k.toNat < stars.length) :
    Dcel2DStarEntryAt (p + k * (64 : BitVec 64)) (stars[k.toNat]'hk) m := by
  rw [bv64_mul64_d2]; exact hArr.2 k.toNat hk

private theorem foldl_cycleLen_shift (init : Nat) (cs : List Dcel2DCycleModel) :
    cs.foldl (fun acc c => acc + c.cycleLen) init =
      init + dcel2dCycleLenSum cs := by
  induction cs generalizing init with
  | nil => simp [dcel2dCycleLenSum]
  | cons c rest ih =>
    unfold dcel2dCycleLenSum
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + c.cycleLen), ih c.cycleLen, Nat.add_assoc]

private theorem dcel2dCycleLenSum_take_succ (cs : List Dcel2DCycleModel) (i : Nat)
    (hi : i < cs.length) :
    dcel2dCycleLenSum (cs.take (i + 1)) =
      dcel2dCycleLenSum (cs.take i) + (cs[i]'hi).cycleLen := by
  rw [List.take_succ_eq_append_getElem hi]
  unfold dcel2dCycleLenSum
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

private theorem filter_take_succ_len_d2 {α : Type} (p : α → Bool) (xs : List α)
    (i : Nat) (hi : i < xs.length) :
    ((xs.take (i + 1)).filter p).length =
      ((xs.take i).filter p).length + (if p (xs[i]'hi) then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  cases hp : p (xs[i]'hi) <;> simp [hp]

/-! ## 2. `brep_dcel2d_check_cycles_wp` (`5`) -/

private def CycleOrientOk (hes : List Dcel2DHeModel) (cyc : Dcel2DCycleModel)
    (nFaces : Nat) : Prop :=
  (cyc.orient = 1 ∧ cyc.enclosedFace = cyc.faceId ∧
    (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32) ∨
  (cyc.orient = 0 ∧ cyc.enclosedFace < nFaces ∧
    ((cyc.flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 ∧ cyc.enclosedFace = cyc.faceId ∨
     (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 ∧ cyc.enclosedFace ≠ cyc.faceId ∧
       ∃ (hrep : cyc.repHe < hes.length) (htw : (hes[cyc.repHe]'hrep).twin < hes.length),
         (hes[(hes[cyc.repHe]'hrep).twin]'htw).faceId = cyc.enclosedFace))

private def CycleEntryOk (hes : List Dcel2DHeModel) (cycles : List Dcel2DCycleModel)
    (nFaces nComp c : Nat) (hc : c < cycles.length) : Prop :=
  let cyc := cycles[c]'hc
  cyc.faceId < nFaces ∧ cyc.compId < nComp ∧
  cyc.heOffset = dcel2dCycleLenSum (cycles.take c) ∧
  CycleOrientOk hes cyc nFaces ∧
  Dcel2DOneCycleOk hes cyc

public theorem brep_dcel2d_check_cycles_wp (Γ : Env)
    (hOne : Γ.Has "brep_dcel2d_check_one_cycle" brepDcel2DCheckOneCycleSpec) :
    ∀ xs m Q X, brepDcel2DCheckCyclesSpec xs m Q X →
      Func.wp Γ brep_dcel2d_check_cycles.body xs m Q X := by
  dsimp [brep_dcel2d_check_cycles]
  rintro ⟨hesPtr, nHeBv, cycPtr, nCycBv, nFacesBv, nCompBv, ⟨⟩⟩ m Q X
    ⟨hes, cycles, rfl, rfl, hArrH, hArrC, hQ⟩
  have hLenH := hArrH.1
  have hLenC := hArrC.1
  have hLenH64 := bv64_ofNat_toNat_d2 (n := hes.length) (by omega)
  have hLenC64 := bv64_ofNat_toNat_d2 (n := cycles.length) (by omega)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = dcel2dMaxCount := rfl
  have hMaxV : dcel2dMaxCount = 0x0FFFFFFF := rfl
  unfold Func.wp brep_dcel2d_check_cycles_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : hes.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 hes.length = 0#64)
          rwa [hLenH64] at hn
        exact fail6_iff_d2 fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : cycles.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 cycles.length = 0#64)
          rwa [hLenC64] at hn
        exact fail6_iff_d2 fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : nFacesBv.toNat = 0 := by rw [(by assumption : nFacesBv = 0#64)]; rfl
        exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : nCompBv.toNat = 0 := by rw [(by assumption : nCompBv = 0#64)]; rfl
        exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.2.2.2.2.1; omega
    ftactic =>
      have hHePos : 0 < hes.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 hes.length ≠ 0#64)
          (BitVec.eq_of_toNat_eq (by rw [hLenH64]; change hes.length = 0; omega))
      have hHeLe : hes.length ≤ dcel2dMaxCount := by omega
      have hCyPos : 0 < cycles.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 cycles.length ≠ 0#64)
          (BitVec.eq_of_toNat_eq (by rw [hLenC64]; change cycles.length = 0; omega))
      have hCyLe : cycles.length ≤ dcel2dMaxCount := by omega
      have hFPos : 0 < nFacesBv.toNat := Classical.byContradiction fun h0 =>
        (by assumption : nFacesBv ≠ 0#64)
          (BitVec.eq_of_toNat_eq (by change nFacesBv.toNat = (0 : BitVec 64).toNat; omega))
      have hFLe : nFacesBv.toNat ≤ dcel2dMaxCount := by omega
      have hCPos : 0 < nCompBv.toNat := Classical.byContradiction fun h0 =>
        (by assumption : nCompBv ≠ 0#64)
          (BitVec.eq_of_toNat_eq (by change nCompBv.toNat = (0 : BitVec 64).toNat; omega))
      have hCLe : nCompBv.toNat ≤ dcel2dMaxCount := by omega
      floop_inv
        (inv := fun (sumHe, prevRep, c, ()) ml =>
          ml = m ∧ c.toNat ≤ cycles.length ∧
          sumHe.toNat = dcel2dCycleLenSum (cycles.take c.toNat) ∧
          sumHe.toNat ≤ hes.length ∧
          (∀ hc : 0 < c.toNat, ∀ hcm : c.toNat - 1 < cycles.length,
            prevRep.toNat = (cycles[c.toNat - 1]'hcm).repHe) ∧
          (∀ (k : Nat) (hk : k < cycles.length), k < c.toNat →
            CycleEntryOk hes cycles nFacesBv.toNat nCompBv.toNat k hk) ∧
          (∀ (k : Nat) (hk : k + 1 < cycles.length), k + 1 < c.toNat →
            (cycles[k]'(Nat.lt_of_succ_lt hk)).repHe < (cycles[k + 1]'hk).repHe))
        (μ := fun (_, _, c, ()) => cycles.length - c.toNat)
      · fjump
        exact ⟨rfl, by omega, by simp [dcel2dCycleLenSum], by omega,
          fun hc => by omega, fun _ _ hk => by omega, fun _ _ hk => by omega⟩
      · rename_i ih hcLe hSumEq hSumLe hPrevRep hPrevE hPrevSort
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcLt : c.toNat < cycles.length := by omega
              have hc1Nat := bv64_add1_toNat_d2 (x := c) (by omega)
              have hC := cycArr_at_bv hArrC c hcLt
              let cyc := cycles[c.toNat]'hcLt
              have hFid32 := hC.1; have hRep32 := hC.2.1; have hClen32 := hC.2.2.1
              have hOri32 := hC.2.2.2.1; have hEnc32 := hC.2.2.2.2.1
              have hOff32 := hC.2.2.2.2.2.1; have hCid32 := hC.2.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_d2 fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_d2 fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : cyc.heOffset ≠ sumHe.toNat := fun hEq =>
                      (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.heOffset) ≠ sumHe)
                        ((zext32_eq_bv_iff_d2 hOff32).mpr hEq)
                    exact fail6_iff_d2 fun hOk => by
                      have h := (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2.1
                      rw [← hSumEq] at h; exact hne h
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hgt : hes.length - sumHe.toNat < cyc.cycleLen := by
                      have hsub : (BitVec.ofNat 64 hes.length - sumHe).toNat =
                          hes.length - sumHe.toNat := by
                        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                          (by rw [hLenH64]; exact hSumLe)), hLenH64]
                      dsimp only [cyc]; omega
                    exact fail6_iff_d2 fun hOk => by
                      have hTot := hOk.2.2.2.2.2.2.2.2.1
                      have hLe : dcel2dCycleLenSum (cycles.take (c.toNat + 1)) ≤
                          dcel2dCycleLenSum cycles := by
                        have hsplit : cycles = cycles.take (c.toNat + 1) ++
                            cycles.drop (c.toNat + 1) := (List.take_append_drop _ _).symm
                        conv => rhs; rw [hsplit]
                        have hApp : dcel2dCycleLenSum
                            (cycles.take (c.toNat + 1) ++ cycles.drop (c.toNat + 1)) =
                            dcel2dCycleLenSum (cycles.take (c.toNat + 1)) +
                            dcel2dCycleLenSum (cycles.drop (c.toNat + 1)) := by
                          change List.foldl (fun acc x => acc + x.cycleLen) 0
                              (cycles.take (c.toNat + 1) ++ cycles.drop (c.toNat + 1)) = _
                          rw [List.foldl_append, foldl_cycleLen_shift]; rfl
                        rw [hApp]; omega
                      rw [dcel2dCycleLenSum_take_succ cycles c.toNat hcLt, ← hSumEq, hTot] at hLe
                      dsimp only [cyc] at hgt; omega
                ftactic =>
                  have hFidLt : cyc.faceId < nFacesBv.toNat := by dsimp only [cyc]; omega
                  have hCidLt : cyc.compId < nCompBv.toNat := by dsimp only [cyc]; omega
                  have hOffOk : cyc.heOffset = dcel2dCycleLenSum (cycles.take c.toNat) := by
                    rw [← hSumEq]; exact (zext32_eq_bv_iff_d2 hOff32).mp (by assumption)
                  have hClenLeRem : cyc.cycleLen ≤ hes.length - sumHe.toNat := by
                    have hsub : (BitVec.ofNat 64 hes.length - sumHe).toNat =
                        hes.length - sumHe.toNat := by
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                        (by rw [hLenH64]; exact hSumLe)), hLenH64]
                    dsimp only [cyc]; omega
                  apply wp_join_group (ts := [])
                    (P := fun _ ml => m = ml ∧ CycleOrientOk hes cyc nFacesBv.toNat)
                  · rintro _Jo ⟨⟩ ml ⟨rfl, hOriOk⟩
                    apply wp_join_group (ts := [])
                      (P := fun _ ml => m = ml ∧
                        (0 < c.toNat → ∀ hcm : c.toNat - 1 < cycles.length,
                          (cycles[c.toNat - 1]'hcm).repHe < cyc.repHe))
                    · rintro _Jr ⟨⟩ ml ⟨rfl, hRepGt⟩
                      dsimp only [Blocks.get]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hOne
                          dsimp only [vals, Arg.val, brepDcel2DCheckOneCycleSpec]
                          refine ⟨hes, cyc, rfl, hArrH, hC, ?_⟩
                          intro rc hrc hiff
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have hNotOne : ¬ Dcel2DOneCycleOk hes cyc := fun h =>
                                  (by assumption : rc ≠ 1#64) (hiff.mpr h)
                                exact fail6_iff_d2 fun hOk =>
                                  hNotOne (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2.2.2
                            · ftactic =>
                                change cycles.length - (c + 1#64).toNat <
                                  cycles.length - c.toNat
                                omega
                            · ftactic =>
                                have hOneOk : Dcel2DOneCycleOk hes cyc := hiff.mp (by assumption)
                                have hSumAdd :
                                    (sumHe + BitVec.zeroExtend 64
                                      (BitVec.ofNat 32 cyc.cycleLen)).toNat =
                                    sumHe.toNat + cyc.cycleLen := by
                                  rw [BitVec.toNat_add, bv32_zext64_toNat_d2 _ hClen32,
                                    Nat.mod_eq_of_lt (by omega)]
                                refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                · change (c + 1#64).toNat ≤ cycles.length; omega
                                · change (sumHe + BitVec.zeroExtend 64
                                      (BitVec.ofNat 32 cyc.cycleLen)).toNat =
                                    dcel2dCycleLenSum (cycles.take (c + 1#64).toNat)
                                  rw [hSumAdd, hc1Nat, dcel2dCycleLenSum_take_succ cycles c.toNat
                                    hcLt, ← hSumEq]
                                · change (sumHe + BitVec.zeroExtend 64
                                      (BitVec.ofNat 32 cyc.cycleLen)).toNat ≤ hes.length
                                  omega
                                · intro _ hcm
                                  have hcmEq : (c + 1).toNat - 1 = c.toNat := by
                                    change (c + 1#64).toNat - 1 = c.toNat; omega
                                  have hget : cycles[(c + 1).toNat - 1]'hcm = cyc := by
                                    simp only [hcmEq]; rfl
                                  rw [hget]; exact bv32_zext64_toNat_d2 _ hRep32
                                · intro k hk hkl
                                  have hkl' : k < (c + 1#64).toNat := hkl
                                  by_cases hkeq : k = c.toNat
                                  · subst hkeq
                                    exact ⟨hFidLt, hCidLt, hOffOk, hOriOk, hOneOk⟩
                                  · exact hPrevE k hk (by omega)
                                · intro k hk hkl
                                  have hkl' : k + 1 < (c + 1#64).toNat := hkl
                                  by_cases hkeq : k + 1 = c.toNat
                                  · have hkEq : k = c.toNat - 1 := by omega
                                    have hgt := hRepGt (by omega) (by omega)
                                    have h1 : cycles[k]'(Nat.lt_of_succ_lt hk) =
                                        cycles[c.toNat - 1]'(by omega) := by simp [hkEq]
                                    have h2 : cycles[k + 1]'hk = cyc := by simp [cyc, hkeq]
                                    rw [h1, h2]; exact hgt
                                  · exact hPrevSort k hk (by omega)
                    · intro Jr hJr
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hcPos : 0 < c.toNat := by omega
                            have hge : cyc.repHe ≤ (cycles[c.toNat - 1]'(by omega)).repHe := by
                              have hp := hPrevRep hcPos (by omega)
                              dsimp only [cyc]; omega
                            exact fail6_iff_d2 fun hOk => by
                              have hlt := hOk.2.2.2.2.2.2.2.2.2.2 (c.toNat - 1) (by omega)
                              have h1 : cycles[c.toNat - 1 + 1]'(by omega) = cyc := by
                                simp [cyc, Nat.sub_add_cancel hcPos]
                              rw [h1] at hlt; omega
                        · ftactic =>
                            refine ⟨rfl, fun hcPos hcm => ?_⟩
                            have hp := hPrevRep hcPos hcm
                            dsimp only [cyc]; omega
                        · ftactic => exact ⟨rfl, fun h => by omega⟩
                  · intro Jo hJo
                    sym =>
                      fsteps
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hori1 := (zext32_eq_one_iff_d2 hOri32).mp (by assumption)
                          have hencNe : cyc.enclosedFace ≠ cyc.faceId := fun h =>
                            (by assumption :
                              BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.enclosedFace) ≠
                              BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.faceId))
                              ((zext32_eq_iff_d2 hEnc32 hFid32).mpr h)
                          exact fail6_iff_d2 fun hOk => by
                            rcases (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2.2.1 with
                              ⟨_, h2, _⟩ | ⟨h0, _⟩
                            · exact hencNe h2
                            · omega
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hori1 := (zext32_eq_one_iff_d2 hOri32).mp (by assumption)
                          have hflNz : (cyc.flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 := by
                            assumption
                          exact fail6_iff_d2 fun hOk => by
                            rcases (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2.2.1 with
                              ⟨_, _, h3⟩ | ⟨h0, _⟩
                            · exact hflNz h3
                            · omega
                      · ftactic =>
                          exact ⟨rfl, Or.inl ⟨(zext32_eq_bv_iff_d2 hOri32 (b := 1#64)).mp
                            (by assumption), (zext32_eq_iff_d2 hEnc32 hFid32).mp (by assumption),
                            by assumption⟩⟩
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have horiNe1 : cyc.orient ≠ 1 := fun h =>
                            (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.orient) ≠
                              1#64) ((zext32_eq_bv_iff_d2 hOri32 (b := 1#64)).mpr h)
                          have horiNe0 : cyc.orient ≠ 0 := fun h =>
                            (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.orient) ≠
                              0#64) ((zext32_eq_bv_iff_d2 hOri32 (b := 0#64)).mpr h)
                          exact fail6_iff_d2 fun hOk => by
                            rcases (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2.2.1 with
                              ⟨h1, _⟩ | ⟨h0, _⟩ <;> dsimp only [cyc] at horiNe1 horiNe0 <;> omega
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hori0 := (zext32_eq_zero_iff_d2 hOri32).mp (by assumption)
                          exact fail6_iff_d2 fun hOk => by
                            rcases (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2.2.1 with
                              ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hori0 := (zext32_eq_zero_iff_d2 hOri32).mp (by assumption)
                          have hflNz : (cyc.flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 := by
                            assumption
                          have hencNe : cyc.enclosedFace ≠ cyc.faceId := fun h =>
                            (by assumption :
                              BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.enclosedFace) ≠
                              BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.faceId))
                              ((zext32_eq_iff_d2 hEnc32 hFid32).mpr h)
                          exact fail6_iff_d2 fun hOk => by
                            rcases (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2.2.1 with
                              ⟨h1, _⟩ | ⟨_, _, ⟨_, hEq⟩ | ⟨hZ, _⟩⟩
                            · omega
                            · exact hencNe hEq
                            · exact hflNz hZ
                      · ftactic =>
                          exact ⟨rfl, Or.inr ⟨(zext32_eq_zero_iff_d2 hOri32).mp (by assumption),
                            by dsimp only [cyc]; omega, Or.inl ⟨by assumption,
                            (zext32_eq_iff_d2 hEnc32 hFid32).mp (by assumption)⟩⟩⟩
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hori0 := (zext32_eq_zero_iff_d2 hOri32).mp (by assumption)
                          have hflZ : (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 := by assumption
                          have hencEq := (zext32_eq_iff_d2 hEnc32 hFid32).mp (by assumption)
                          exact fail6_iff_d2 fun hOk => by
                            rcases (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2.2.1 with
                              ⟨h1, _⟩ | ⟨_, _, ⟨hNz, _⟩ | ⟨_, hNe, _⟩⟩
                            · omega
                            · exact hNz hflZ
                            · exact hNe hencEq
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hori0 := (zext32_eq_zero_iff_d2 hOri32).mp (by assumption)
                          have hflZ : (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 := by assumption
                          exact fail6_iff_d2 fun hOk => by
                            rcases (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2.2.1 with
                              ⟨h1, _⟩ | ⟨_, _, ⟨hNz, _⟩ | ⟨_, _, hrep, _⟩⟩
                            · omega
                            · exact hNz hflZ
                            · dsimp only [cyc] at *; omega
                      · ftactic =>
                          have hori0 := (zext32_eq_zero_iff_d2 hOri32).mp (by assumption)
                          have hencLt : cyc.enclosedFace < nFacesBv.toNat := by
                            dsimp only [cyc]; omega
                          have hflZ : (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 := by assumption
                          have hencNe : cyc.enclosedFace ≠ cyc.faceId := fun h =>
                            (by assumption :
                              BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.enclosedFace) ≠
                              BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.faceId))
                              ((zext32_eq_iff_d2 hEnc32 hFid32).mpr h)
                          have hRepLt : cyc.repHe < hes.length := by dsimp only [cyc]; omega
                          have hHRep := heArr_at_zext2 hArrH hRep32 hRepLt
                          have hTw32 := hHRep.2.2.1
                          apply wp_load32_d2 hHRep.2.2.2.2.2.2.2.2.2.1
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                exact fail6_iff_d2 fun hOk => by
                                  rcases (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2.2.1 with
                                    ⟨h1, _⟩ | ⟨_, _, ⟨hNz, _⟩ | ⟨_, _, _, htw, _⟩⟩
                                  · omega
                                  · exact hNz hflZ
                                  · dsimp only [cyc] at *; omega
                            ftactic =>
                              have hTwLt : (hes[cyc.repHe]'hRepLt).twin < hes.length := by
                                dsimp only [cyc] at *; omega
                              have hHTw := heArr_at_zext2 hArrH hTw32 hTwLt
                              have hTwFid32 := hHTw.2.2.2.2.2.1
                              apply wp_load32_d2 hHTw.2.2.2.2.2.2.2.2.2.2.2.2.1
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    have hFidNe : (hes[(hes[cyc.repHe]'hRepLt).twin]'hTwLt).faceId ≠
                                        cyc.enclosedFace := fun h =>
                                      (by assumption :
                                        BitVec.zeroExtend 64 (BitVec.ofNat 32
                                          (hes[(hes[cyc.repHe]'hRepLt).twin]'hTwLt).faceId) ≠
                                        BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.enclosedFace))
                                        ((zext32_eq_iff_d2 hTwFid32 hEnc32).mpr h)
                                    exact fail6_iff_d2 fun hOk => by
                                      rcases (hOk.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2.2.1 with
                                        ⟨h1, _⟩ | ⟨_, _, ⟨hNz, _⟩ | ⟨_, _, _, _, hEq⟩⟩
                                      · omega
                                      · exact hNz hflZ
                                      · exact hFidNe hEq
                                · ftactic =>
                                    exact ⟨rfl, Or.inr ⟨hori0, hencLt, Or.inr ⟨hflZ, hencNe,
                                      hRepLt, hTwLt,
                                      (zext32_eq_iff_d2 hTwFid32 hEnc32).mp (by assumption)⟩⟩⟩
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hcEnd : c.toNat = cycles.length := by omega
              rw [hcEnd, List.take_length] at hSumEq
              have hne : dcel2dCycleLenSum cycles ≠ hes.length := fun hEq =>
                (by assumption : sumHe ≠ BitVec.ofNat 64 hes.length)
                  (BitVec.eq_of_toNat_eq (by rw [hSumEq, hLenH64]; exact hEq))
              exact fail6_iff_d2 fun hOk => hne hOk.2.2.2.2.2.2.2.2.1
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hcEnd : c.toNat = cycles.length := by omega
              rw [hcEnd, List.take_length] at hSumEq
              have hTot : dcel2dCycleLenSum cycles = hes.length := by
                have hn := congrArg BitVec.toNat
                  (by assumption : sumHe = BitVec.ofNat 64 hes.length)
                rwa [hSumEq, hLenH64] at hn
              exact ⟨fun _ => ⟨hHePos, hHeLe, hCyPos, hCyLe, hFPos, hFLe, hCPos, hCLe, hTot,
                fun k hk => hPrevE k hk (by omega), fun k hk => hPrevSort k hk (by omega)⟩,
                fun _ => rfl⟩

#assert_std3 brep_dcel2d_check_cycles_wp

/-! ## 3. `brep_dcel2d_check_cyclic_order_wp` (`6`) -/

private theorem starPartitionFrom_fuel_irrel (hes : List Dcel2DHeModel)
    (stars : List Dcel2DStarEntryModel) (nv : Nat) :
    ∀ (f1 f2 pos v : Nat),
      stars.length - pos ≤ f1 → stars.length - pos ≤ f2 →
      (Dcel2DStarPartitionFrom hes stars nv f1 pos v ↔
       Dcel2DStarPartitionFrom hes stars nv f2 pos v) := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 pos v h1 h2
    have hge : stars.length ≤ pos := by omega
    cases f2 with
    | zero => exact Iff.rfl
    | succ f2' =>
      unfold Dcel2DStarPartitionFrom
      have hnot : ¬ pos < stars.length := by omega
      simp only [hnot, ↓reduceDIte]
  | succ f1' ih =>
    intro f2 pos v h1 h2
    cases f2 with
    | zero =>
      have hnot : ¬ pos < stars.length := by omega
      unfold Dcel2DStarPartitionFrom; simp only [hnot, ↓reduceDIte]
    | succ f2' =>
      unfold Dcel2DStarPartitionFrom
      by_cases hpos : pos < stars.length
      · simp only [hpos, ↓reduceDIte]
        constructor
        · rintro ⟨hv, hSt, hTail⟩
          have hDeg := hSt.1
          exact ⟨hv, hSt, (ih f2' (pos + (stars[pos]'hpos).starDeg) (v + 1)
            (by omega) (by omega)).mp hTail⟩
        · rintro ⟨hv, hSt, hTail⟩
          have hDeg := hSt.1
          exact ⟨hv, hSt, (ih f2' (pos + (stars[pos]'hpos).starDeg) (v + 1)
            (by omega) (by omega)).mpr hTail⟩
      · simp only [hpos, ↓reduceDIte]

public theorem brep_dcel2d_check_cyclic_order_wp (Γ : Env)
    (hStar : Γ.Has "brep_dcel2d_check_vertex_star" brepDcel2DCheckVertexStarSpec) :
    ∀ xs m Q X, brepDcel2DCheckCyclicOrderSpec xs m Q X →
      Func.wp Γ brep_dcel2d_check_cyclic_order.body xs m Q X := by
  dsimp [brep_dcel2d_check_cyclic_order]
  rintro ⟨hesPtr, nHeBv, starsPtr, nVertsBv, ⟨⟩⟩ m Q X
    ⟨hes, stars, rfl, hStLen, hArrH, hArrS, hQ⟩
  have hLenH := hArrH.1
  have hLenH64 := bv64_ofNat_toNat_d2 (n := hes.length) (by omega)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = dcel2dMaxCount := rfl
  have hMaxV : dcel2dMaxCount = 0x0FFFFFFF := rfl
  unfold Func.wp brep_dcel2d_check_cyclic_order_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : hes.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 hes.length = 0#64)
          rwa [hLenH64] at hn
        exact fail6_iff_d2 fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : nVertsBv.toNat = 0 := by rw [(by assumption : nVertsBv = 0#64)]; rfl
        exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.2.1; omega
    ftactic =>
      have hHePos : 0 < hes.length := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 hes.length ≠ 0#64 := by assumption
        have hz : hes.length = 0 := by omega
        exact hne (by simp [hz])
      have hHeLe : hes.length ≤ dcel2dMaxCount := by omega
      have hVPos : 0 < nVertsBv.toNat := Classical.byContradiction fun h0 =>
        (by assumption : nVertsBv ≠ 0#64)
          (BitVec.eq_of_toNat_eq (by change nVertsBv.toNat = (0 : BitVec 64).toNat; omega))
      have hVLe : nVertsBv.toNat ≤ dcel2dMaxCount := by omega
      floop_inv
        (inv := fun (pos, v, ()) ml =>
          ml = m ∧ pos.toNat ≤ hes.length ∧ v.toNat ≤ nVertsBv.toNat ∧
          (Dcel2DStarPartitionFrom hes stars nVertsBv.toNat (hes.length - pos.toNat)
            pos.toNat v.toNat ↔
           Dcel2DStarPartitionFrom hes stars nVertsBv.toNat hes.length 0 0))
        (μ := fun (pos, _, ()) => hes.length - pos.toNat)
      · fjump
        exact ⟨rfl, by omega, by omega, by simp⟩
      · rename_i ih hPosLe hVLeCur hPartIff
        sym =>
          fsteps_nogrp
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hPosLt : pos.toNat < stars.length := by omega
              have hStep : Dcel2DStarPartitionFrom hes stars nVertsBv.toNat
                  (hes.length - pos.toNat) pos.toNat v.toNat → v.toNat < nVertsBv.toNat := by
                have hFuel : hes.length - pos.toNat = (hes.length - pos.toNat - 1) + 1 := by omega
                rw [hFuel]; unfold Dcel2DStarPartitionFrom
                simp only [hPosLt, ↓reduceDIte]; exact fun h => h.1
              exact fail6_iff_d2 fun hOk => by
                have := hStep (hPartIff.mpr hOk.2.2.2.2.2); omega
          · ftactic =>
              have hPosLt : pos.toNat < stars.length := by omega
              have hVLt : v.toNat < nVertsBv.toNat := by omega
              have hS := starArr_at_bv2 hArrS pos hPosLt
              have hDeg64 := hS.2.2.2.1
              let deg := (stars[pos.toNat]'hPosLt).starDeg
              have hFuel : hes.length - pos.toNat = (hes.length - pos.toNat - 1) + 1 := by omega
              have hUnf : Dcel2DStarPartitionFrom hes stars nVertsBv.toNat
                  (hes.length - pos.toNat) pos.toNat v.toNat ↔
                  (v.toNat < nVertsBv.toNat ∧
                   Dcel2DVertexStarOk hes stars pos.toNat deg v.toNat ∧
                   Dcel2DStarPartitionFrom hes stars nVertsBv.toNat
                     (hes.length - pos.toNat - 1) (pos.toNat + deg) (v.toNat + 1)) := by
                conv =>
                  lhs; rw [hFuel]; unfold Dcel2DStarPartitionFrom; simp only [hPosLt, ↓reduceDIte]
              sym =>
                ftactic => apply wp_load64_d2 hS.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hdeg0 : deg = 0 := by
                      have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 deg = 0#64)
                      rwa [bv64_ofNat_toNat_d2 hDeg64] at hn
                    exact fail6_iff_d2 fun hOk => by
                      have h := (hUnf.mp (hPartIff.mpr hOk.2.2.2.2.2)).2.1.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hgt : hes.length - pos.toNat < deg := by
                      have := bv64_ofNat_toNat_d2 hDeg64; dsimp only [deg]; omega
                    exact fail6_iff_d2 fun hOk => by
                      have h := (hUnf.mp (hPartIff.mpr hOk.2.2.2.2.2)).2.1.2.1; omega
                ftactic =>
                  have hDegPos : 0 < deg := Classical.byContradiction fun h0 => by
                    have hne : BitVec.ofNat 64 deg ≠ 0#64 := by assumption
                    have hz : deg = 0 := by omega
                    exact hne (by simp [hz])
                  have hDegLe : deg ≤ hes.length - pos.toNat := by
                    have := bv64_ofNat_toNat_d2 hDeg64; dsimp only [deg]; omega
                  apply wp_call_of_spec; apply hStar
                  dsimp only [vals, Arg.val, brepDcel2DCheckVertexStarSpec]
                  refine ⟨hes, stars, rfl, hStLen, hArrH, hArrS, ?_⟩
                  intro rc hrc hiff
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hNotS : ¬ Dcel2DVertexStarOk hes stars pos.toNat deg v.toNat := by
                          intro hOkS
                          apply (by assumption : rc ≠ 1#64)
                          apply hiff.mpr; rwa [bv64_ofNat_toNat_d2 hDeg64]
                        exact fail6_iff_d2 fun hOk =>
                          hNotS (hUnf.mp (hPartIff.mpr hOk.2.2.2.2.2)).2.1
                    · ftactic =>
                        have hAdd : (pos + BitVec.ofNat 64 deg).toNat = pos.toNat + deg := by
                          rw [BitVec.toNat_add, bv64_ofNat_toNat_d2 hDeg64,
                            Nat.mod_eq_of_lt (by omega)]
                        change hes.length - (pos + BitVec.ofNat 64 deg).toNat <
                          hes.length - pos.toNat
                        omega
                    · ftactic =>
                        have hStarOk : Dcel2DVertexStarOk hes stars pos.toNat deg v.toNat := by
                          have h := hiff.mp (by assumption)
                          rwa [bv64_ofNat_toNat_d2 hDeg64] at h
                        have hAdd : (pos + BitVec.ofNat 64 deg).toNat = pos.toNat + deg := by
                          rw [BitVec.toNat_add, bv64_ofNat_toNat_d2 hDeg64,
                            Nat.mod_eq_of_lt (by omega)]
                        have hv1 : (v + 1#64).toNat = v.toNat + 1 :=
                          bv64_add1_toNat_d2 (x := v) (by omega)
                        refine ⟨rfl, ?_, ?_, ?_⟩
                        · change (pos + BitVec.ofNat 64 deg).toNat ≤ hes.length; omega
                        · change (v + 1#64).toNat ≤ nVertsBv.toNat; omega
                        · change Dcel2DStarPartitionFrom hes stars nVertsBv.toNat
                              (hes.length - (pos + BitVec.ofNat 64 deg).toNat)
                              (pos + BitVec.ofNat 64 deg).toNat (v + 1#64).toNat ↔ _
                          rw [hAdd, hv1, ← hPartIff, hUnf]
                          have hIrrel := starPartitionFrom_fuel_irrel hes stars nVertsBv.toNat
                            (hes.length - (pos.toNat + deg)) (hes.length - pos.toNat - 1)
                            (pos.toNat + deg) (v.toNat + 1) (by omega) (by omega)
                          rw [hIrrel]
                          exact ⟨fun h => ⟨hVLt, hStarOk, h⟩, fun h => h.2.2⟩
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hPosEnd : pos.toNat = hes.length := by omega
              rw [hPosEnd, Nat.sub_self] at hPartIff
              have h0 : Dcel2DStarPartitionFrom hes stars nVertsBv.toNat 0 hes.length v.toNat ↔
                  (hes.length = stars.length ∧ v.toNat = nVertsBv.toNat) := Iff.rfl
              rw [h0] at hPartIff
              have hne : v.toNat ≠ nVertsBv.toNat := fun hEq =>
                (by assumption : v ≠ nVertsBv) (BitVec.eq_of_toNat_eq hEq)
              exact fail6_iff_d2 fun hOk => hne (hPartIff.mpr hOk.2.2.2.2.2).2
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hPosEnd : pos.toNat = hes.length := by omega
              rw [hPosEnd, Nat.sub_self] at hPartIff
              have h0 : Dcel2DStarPartitionFrom hes stars nVertsBv.toNat 0 hes.length v.toNat ↔
                  (hes.length = stars.length ∧ v.toNat = nVertsBv.toNat) := Iff.rfl
              rw [h0] at hPartIff
              have hVEq : v.toNat = nVertsBv.toNat := congrArg BitVec.toNat (by assumption)
              exact ⟨fun _ => ⟨hHePos, hHeLe, hStLen, hVPos, hVLe,
                hPartIff.mp ⟨hStLen.symm, hVEq⟩⟩, fun _ => rfl⟩

#assert_std3 brep_dcel2d_check_cyclic_order_wp

/-! ## 4. `brep_dcel2d_check_euler_components_wp` (`7`) -/

public theorem brep_dcel2d_check_euler_components_wp (Γ : Env) :
    ∀ xs m Q X, brepDcel2DCheckEulerComponentsSpec xs m Q X →
      Func.wp Γ brep_dcel2d_check_euler_components.body xs m Q X := by
  dsimp [brep_dcel2d_check_euler_components]
  rintro ⟨euPtr, cycPtr, nCycBv, ⟨⟩⟩ m Q X ⟨eu, cycles, rfl, hEu, hArrC, hQ⟩
  have hLenC := hArrC.1
  have hLenC64 := bv64_ofNat_toNat_d2 (n := cycles.length) (by omega)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = dcel2dMaxCount := rfl
  have hMaxV : dcel2dMaxCount = 0x0FFFFFFF := rfl
  have hNv64 := hEu.1; have hNhe64 := hEu.2.1; have hNf64 := hEu.2.2.1
  have hNcyc64 := hEu.2.2.2.1; have hNc64 := hEu.2.2.2.2.1
  unfold Func.wp brep_dcel2d_check_euler_components_body
  sym =>
    ftactic => apply wp_load64_d2 hEu.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_d2 hEu.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_d2 hEu.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_d2 hEu.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_d2 hEu.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : eu.nVerts = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 eu.nVerts = 0#64)
          rwa [bv64_ofNat_toNat_d2 hNv64] at hn
        exact fail6_iff_d2 fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : eu.nHe = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 eu.nHe = 0#64)
          rwa [bv64_ofNat_toNat_d2 hNhe64] at hn
        exact fail6_iff_d2 fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hodd : eu.nHe % 2 ≠ 0 := fun h =>
          (by assumption : (BitVec.ofNat 64 eu.nHe &&& 1#64) ≠ 0#64)
            ((bv64_and1_eq_zero_iff_d2 _).mpr (by rw [bv64_ofNat_toNat_d2 hNhe64]; exact h))
        exact fail6_iff_d2 fun hOk => hodd hOk.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : eu.nFaces = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 eu.nFaces = 0#64)
          rwa [bv64_ofNat_toNat_d2 hNf64] at hn
        exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : eu.nComponents = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 eu.nComponents = 0#64)
          rwa [bv64_ofNat_toNat_d2 hNc64] at hn
        exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.2.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hne : cycles.length ≠ eu.nCycles := fun hEq =>
          (by assumption : BitVec.ofNat 64 cycles.length ≠ BitVec.ofNat 64 eu.nCycles)
            (by rw [hEq])
        exact fail6_iff_d2 fun hOk => hne hOk.2.2.2.2.2.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hne : eu.nVerts + eu.nFaces ≠ 1 + eu.nComponents + eu.nHe / 2 := fun hEq => by
          have hNeBv : BitVec.ofNat 64 eu.nVerts + BitVec.ofNat 64 eu.nFaces ≠
              1 + BitVec.ofNat 64 eu.nComponents + (BitVec.ofNat 64 eu.nHe >>> (1 : BitVec 64)) :=
            by assumption
          apply hNeBv; apply BitVec.eq_of_toNat_eq
          have hsh : (BitVec.ofNat 64 eu.nHe >>> (1 : BitVec 64)).toNat = eu.nHe / 2 := by
            rw [bv64_ushr1_toNat_d2, bv64_ofNat_toNat_d2 hNhe64]
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
            bv64_ofNat_toNat_d2 hNv64, bv64_ofNat_toNat_d2 hNf64, bv64_ofNat_toNat_d2 hNc64,
            h1N, hsh]
          omega
        exact fail6_iff_d2 fun hOk => hne hOk.2.2.2.2.2.2.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hne : eu.nCycles ≠ (eu.nFaces - 1) + eu.nComponents := fun hEq => by
          apply (by assumption : BitVec.ofNat 64 eu.nCycles ≠
            (BitVec.ofNat 64 eu.nFaces - (1 : BitVec 64)) + BitVec.ofNat 64 eu.nComponents)
          have hFpos : 0 < eu.nFaces := Classical.byContradiction fun h0 => by
            have hne' : BitVec.ofNat 64 eu.nFaces ≠ 0#64 := by assumption
            have hz : eu.nFaces = 0 := by omega
            exact hne' (by simp [hz])
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
              (by rw [bv64_ofNat_toNat_d2 hNf64, h1N]; omega)),
            bv64_ofNat_toNat_d2 hNcyc64, bv64_ofNat_toNat_d2 hNf64, bv64_ofNat_toNat_d2 hNc64,
            h1N, Nat.mod_eq_of_lt (by omega)]
          exact hEq
        exact fail6_iff_d2 fun hOk => hne hOk.2.2.2.2.2.2.2.2.2.2.2.1
    ftactic =>
      have hNvPos : 0 < eu.nVerts := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 eu.nVerts ≠ 0#64 := by assumption
        have hz : eu.nVerts = 0 := by omega
        exact hne (by simp [hz])
      have hNvLe : eu.nVerts ≤ dcel2dMaxCount := by omega
      have hNhePos : 0 < eu.nHe := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 eu.nHe ≠ 0#64 := by assumption
        have hz : eu.nHe = 0 := by omega
        exact hne (by simp [hz])
      have hNheLe : eu.nHe ≤ dcel2dMaxCount := by omega
      have hNheEven : eu.nHe % 2 = 0 := by
        have h := (bv64_and1_eq_zero_iff_d2 (BitVec.ofNat 64 eu.nHe)).mp (by assumption)
        rwa [bv64_ofNat_toNat_d2 hNhe64] at h
      have hNfPos : 0 < eu.nFaces := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 eu.nFaces ≠ 0#64 := by assumption
        have hz : eu.nFaces = 0 := by omega
        exact hne (by simp [hz])
      have hNfLe : eu.nFaces ≤ dcel2dMaxCount := by omega
      have hNcPos : 0 < eu.nComponents := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 eu.nComponents ≠ 0#64 := by assumption
        have hz : eu.nComponents = 0 := by omega
        exact hne (by simp [hz])
      have hNcLe : eu.nComponents ≤ eu.nVerts := by omega
      have hCLenEq : cycles.length = eu.nCycles := by
        have hn := congrArg BitVec.toNat
          (by assumption : BitVec.ofNat 64 cycles.length = BitVec.ofNat 64 eu.nCycles)
        rwa [hLenC64, bv64_ofNat_toNat_d2 hNcyc64] at hn
      have hEulerEq : eu.nVerts + eu.nFaces = 1 + eu.nComponents + eu.nHe / 2 := by
        have hn := congrArg BitVec.toNat
          (by assumption : BitVec.ofNat 64 eu.nVerts + BitVec.ofNat 64 eu.nFaces =
            1 + BitVec.ofNat 64 eu.nComponents + (BitVec.ofNat 64 eu.nHe >>> (1 : BitVec 64)))
        have hsh : (BitVec.ofNat 64 eu.nHe >>> (1 : BitVec 64)).toNat = eu.nHe / 2 := by
          rw [bv64_ushr1_toNat_d2, bv64_ofNat_toNat_d2 hNhe64]
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
          bv64_ofNat_toNat_d2 hNv64, bv64_ofNat_toNat_d2 hNf64, bv64_ofNat_toNat_d2 hNc64,
          h1N, hsh] at hn
        omega
      have hCycEq : eu.nCycles = (eu.nFaces - 1) + eu.nComponents := by
        have hn := congrArg BitVec.toNat
          (by assumption : BitVec.ofNat 64 eu.nCycles =
            (BitVec.ofNat 64 eu.nFaces - (1 : BitVec 64)) + BitVec.ofNat 64 eu.nComponents)
        rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
            (by rw [bv64_ofNat_toNat_d2 hNf64, h1N]; omega)),
          bv64_ofNat_toNat_d2 hNcyc64, bv64_ofNat_toNat_d2 hNf64, bv64_ofNat_toNat_d2 hNc64,
          h1N] at hn
        omega
      floop_inv
        (inv := fun (nCcw, nCw, c, ()) ml =>
          ml = m ∧ c.toNat ≤ cycles.length ∧
          nCcw.toNat = ((cycles.take c.toNat).filter fun x => x.orient == 1).length ∧
          nCw.toNat = ((cycles.take c.toNat).filter fun x => x.orient == 0).length ∧
          ∀ (k : Nat) (hk : k < cycles.length), k < c.toNat →
            (cycles[k]'hk).faceId < eu.nFaces ∧
            (cycles[k]'hk).compId < eu.nComponents ∧
            (cycles[k]'hk).orient ≤ 1)
        (μ := fun (_, _, c, ()) => cycles.length - c.toNat)
      · fjump
        exact ⟨rfl, by omega, by simp, by simp, fun _ _ hk => by omega⟩
      · rename_i ih hcLe hCcwEq hCwEq hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcLt : c.toNat < cycles.length := by omega
              have hc1Nat := bv64_add1_toNat_d2 (x := c) (by omega)
              have hCcwLe : nCcw.toNat ≤ c.toNat := by
                rw [hCcwEq]
                exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
              have hCwLe : nCw.toNat ≤ c.toNat := by
                rw [hCwEq]
                exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
              have hC := cycArr_at_bv hArrC c hcLt
              let cyc := cycles[c.toNat]'hcLt
              have hFid32 := hC.1; have hOri32 := hC.2.2.2.1; have hCid32 := hC.2.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                fsteps_nogrp
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_d2 fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_d2 fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_d2 fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2; omega
                ftactic =>
                  have hFidLt : cyc.faceId < eu.nFaces := by dsimp only [cyc]; omega
                  have hCidLt : cyc.compId < eu.nComponents := by dsimp only [cyc]; omega
                  have hOriLe1 : cyc.orient ≤ 1 := by dsimp only [cyc]; omega
                  apply wp_join_group (ts := [i64, i64])
                    (P := fun (nCcw', nCw', ()) ml =>
                      m = ml ∧
                      nCcw'.toNat = ((cycles.take (c.toNat + 1)).filter
                        fun x => x.orient == 1).length ∧
                      nCw'.toNat = ((cycles.take (c.toNat + 1)).filter
                        fun x => x.orient == 0).length)
                  · rintro _J0 ⟨nCcw', nCw', ⟨⟩⟩ ml ⟨rfl, hCcw', hCw'⟩
                    dsimp only [Blocks.get]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          change cycles.length - (c + 1#64).toNat < cycles.length - c.toNat
                          omega
                      · ftactic =>
                          refine ⟨rfl, ?_, ?_, ?_, fun k hk hkl => ?_⟩
                          · change (c + 1#64).toNat ≤ cycles.length; omega
                          · change nCcw'.toNat = ((cycles.take (c + 1#64).toNat).filter
                              fun x => x.orient == 1).length
                            rw [hc1Nat]; exact hCcw'
                          · change nCw'.toNat = ((cycles.take (c + 1#64).toNat).filter
                              fun x => x.orient == 0).length
                            rw [hc1Nat]; exact hCw'
                          · have hkl' : k < (c + 1#64).toNat := hkl
                            by_cases hkeq : k = c.toNat
                            · subst hkeq; exact ⟨hFidLt, hCidLt, hOriLe1⟩
                            · exact hPrev k hk (by omega)
                  · intro J0 hJ0
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hori1 := (zext32_eq_bv_iff_d2 hOri32 (b := 1#64)).mp (by assumption)
                          have hAdd1 := bv64_add1_toNat_d2 (x := nCcw) (by omega)
                          refine ⟨rfl, ?_, ?_⟩
                          · rw [filter_take_succ_len_d2 _ cycles c.toNat hcLt, ← hCcwEq]
                            have : (cycles[c.toNat]'hcLt).orient = 1 := hori1
                            simp [this, hAdd1]
                          · rw [filter_take_succ_len_d2 _ cycles c.toNat hcLt, ← hCwEq]
                            have : (cycles[c.toNat]'hcLt).orient = 1 := hori1
                            simp [this]
                      · ftactic =>
                          have horiNe1 : cyc.orient ≠ 1 := fun h =>
                            (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.orient) ≠
                              1#64) ((zext32_eq_bv_iff_d2 hOri32 (b := 1#64)).mpr h)
                          have hori0 : cyc.orient = 0 := by omega
                          have hAdd1 := bv64_add1_toNat_d2 (x := nCw) (by omega)
                          refine ⟨rfl, ?_, ?_⟩
                          · rw [filter_take_succ_len_d2 _ cycles c.toNat hcLt, ← hCcwEq]
                            have : (cycles[c.toNat]'hcLt).orient = 0 := hori0
                            simp [this]
                          · rw [filter_take_succ_len_d2 _ cycles c.toNat hcLt, ← hCwEq]
                            have : (cycles[c.toNat]'hcLt).orient = 0 := hori0
                            simp [this, hAdd1]
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hcEnd : c.toNat = cycles.length := by omega
              rw [hcEnd, List.take_length] at hCcwEq
              have hne : dcel2dCountOrient cycles 1 ≠ eu.nFaces - 1 := fun hEq => by
                apply (by assumption : nCcw ≠ BitVec.ofNat 64 eu.nFaces - (1 : BitVec 64))
                apply BitVec.eq_of_toNat_eq
                rw [hCcwEq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                  (by rw [bv64_ofNat_toNat_d2 hNf64, h1N]; omega)),
                  bv64_ofNat_toNat_d2 hNf64, h1N]
                exact hEq
              exact fail6_iff_d2 fun hOk => hne hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hcEnd : c.toNat = cycles.length := by omega
              rw [hcEnd, List.take_length] at hCwEq
              have hne : dcel2dCountOrient cycles 0 ≠ eu.nComponents := fun hEq => by
                apply (by assumption : nCw ≠ BitVec.ofNat 64 eu.nComponents)
                apply BitVec.eq_of_toNat_eq
                rw [hCwEq, bv64_ofNat_toNat_d2 hNc64]; exact hEq
              exact fail6_iff_d2 fun hOk => hne hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hcEnd : c.toNat = cycles.length := by omega
              rw [hcEnd, List.take_length] at hCcwEq hCwEq
              have hCcwOk : dcel2dCountOrient cycles 1 = eu.nFaces - 1 := by
                have hn := congrArg BitVec.toNat
                  (by assumption : nCcw = BitVec.ofNat 64 eu.nFaces - (1 : BitVec 64))
                rw [hCcwEq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                  (by rw [bv64_ofNat_toNat_d2 hNf64, h1N]; omega)),
                  bv64_ofNat_toNat_d2 hNf64, h1N] at hn
                exact hn
              have hCwOk : dcel2dCountOrient cycles 0 = eu.nComponents := by
                have hn := congrArg BitVec.toNat
                  (by assumption : nCw = BitVec.ofNat 64 eu.nComponents)
                rw [hCwEq, bv64_ofNat_toNat_d2 hNc64] at hn; exact hn
              exact ⟨fun _ => ⟨hNvPos, hNvLe, hNhePos, hNheLe, hNheEven, hNfPos, hNfLe,
                hNcPos, hNcLe, hCLenEq, hEulerEq, hCycEq,
                fun k hk => hPrev k hk (by omega), hCcwOk, hCwOk⟩, fun _ => rfl⟩

#assert_std3 brep_dcel2d_check_euler_components_wp

/-! ## 5. `brep_dcel2d_check_coplanar_merge_wp` (`8`) -/

private def MergeFaceOk (faces : List Dcel2DMergeEntryModel) (refSurf refOri op f : Nat)
    (hf : f < faces.length) : Prop :=
  let fe := faces[f]'hf
  fe.faceId = f ∧ fe.surfId = refSurf ∧ fe.orientBit = refOri ∧
  fe.inA ≤ 1 ∧ fe.inB ≤ 1 ∧ fe.kept ≤ 1 ∧ fe.isUnbounded ≤ 1 ∧
  fe.mergedFaceId < faces.length ∧
  (fe.isUnbounded = 1 → fe.inA = 0 ∧ fe.inB = 0 ∧ fe.kept = 0) ∧
  fe.kept = dcel2dExpectedKeep op fe.inA fe.inB ∧
  (fe.kept = 0 → fe.mergedFaceId = f) ∧
  (fe.kept = 1 →
    ∃ (hm : fe.mergedFaceId < faces.length),
      (faces[fe.mergedFaceId]'hm).kept = 1 ∧
      (faces[fe.mergedFaceId]'hm).mergedFaceId = fe.mergedFaceId)

private def MergeHeOk (faces : List Dcel2DMergeEntryModel) (hes : List Dcel2DHeModel)
    (e : Nat) (he : e < hes.length) : Prop :=
  let h := hes[e]'he
  ∃ (htw : h.twin < hes.length) (hfa : h.faceId < faces.length)
    (hfb : (hes[h.twin]'htw).faceId < faces.length),
    let tw := hes[h.twin]'htw
    let fa := faces[h.faceId]'hfa
    let fb := faces[tw.faceId]'hfb
    let seam := (h.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32
    let twSeam := (tw.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32
    (seam ↔ twSeam) ∧
    (seam ↔ h.faceId ≠ tw.faceId ∧ fa.kept = 1 ∧ fb.kept = 1 ∧
      fa.mergedFaceId = fb.mergedFaceId)

private theorem expectedKeep_op0 (inA inB : Nat) (ha : inA ≤ 1) (hb : inB ≤ 1) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 inA) |||
      BitVec.zeroExtend 64 (BitVec.ofNat 32 inB)) =
      BitVec.ofNat 64 (dcel2dExpectedKeep 0 inA inB) := by
  rcases (by omega : inA = 0 ∨ inA = 1) with rfl | rfl <;>
    rcases (by omega : inB = 0 ∨ inB = 1) with rfl | rfl <;> decide

private theorem expectedKeep_op1 (inA inB : Nat) (ha : inA ≤ 1) (hb : inB ≤ 1) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 inA) &&&
      BitVec.zeroExtend 64 (BitVec.ofNat 32 inB)) =
      BitVec.ofNat 64 (dcel2dExpectedKeep 1 inA inB) := by
  rcases (by omega : inA = 0 ∨ inA = 1) with rfl | rfl <;>
    rcases (by omega : inB = 0 ∨ inB = 1) with rfl | rfl <;> decide

private theorem expectedKeep_op2 (inA inB : Nat) (ha : inA ≤ 1) (hb : inB ≤ 1) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 inA) &&&
      (1#64 - BitVec.zeroExtend 64 (BitVec.ofNat 32 inB))) =
      BitVec.ofNat 64 (dcel2dExpectedKeep 2 inA inB) := by
  rcases (by omega : inA = 0 ∨ inA = 1) with rfl | rfl <;>
    rcases (by omega : inB = 0 ∨ inB = 1) with rfl | rfl <;> decide

private theorem expectedKeep_lt2 (op inA inB : Nat) : dcel2dExpectedKeep op inA inB < 2 := by
  unfold dcel2dExpectedKeep; cases dcelBoolKeep (boolOpOfNat op) (inA == 1) (inB == 1) <;> decide

public theorem brep_dcel2d_check_merge_seams_wp (Γ : Env) :
    ∀ xs m Q X, brepDcel2DCheckMergeSeamsSpec xs m Q X →
      Func.wp Γ brep_dcel2d_check_merge_seams.body xs m Q X := by
  dsimp [brep_dcel2d_check_merge_seams]
  rintro ⟨facesPtr, nFacesBv, hesPtr, nHeBv, ⟨⟩⟩ m Q X ⟨faces, hes, rfl, rfl, hArrF, hArrH, hQ⟩
  have hLenF := hArrF.1; have hLenH := hArrH.1
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  unfold Func.wp brep_dcel2d_check_merge_seams_body
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (e, ()) ml =>
          ml = m ∧ e.toNat ≤ hes.length ∧
          ∀ (k : Nat) (hk : k < hes.length), k < e.toNat → MergeHeOk faces hes k hk)
        (μ := fun (e, ()) => hes.length - e.toNat)
      · fjump
        exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
      · rename_i ihE heLe hPrevH
        sym =>
          fsteps_nogrp
          · ftactic =>
              have heLt : e.toNat < hes.length := by omega
              have he1Nat := bv64_add1_toNat_d2 (x := e) (by omega)
              have hH := heArr_at_bv2 hArrH e heLt
              let h := hes[e.toNat]'heLt
              have hTw32 := hH.2.2.1; have hFa32 := hH.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_d2 hH.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_d2 hH.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_d2 fun hOk => by
                      rcases hOk e.toNat heLt with ⟨htw, _⟩; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_d2 fun hOk => by
                      rcases hOk e.toNat heLt with ⟨_, hfa, _⟩; omega
                ftactic =>
                  have hTwLt : h.twin < hes.length := by dsimp only [h]; omega
                  have hFaLt : h.faceId < faces.length := by dsimp only [h]; omega
                  have hTwAt := heArr_at_zext2 hArrH hTw32 hTwLt
                  let tw := hes[h.twin]'hTwLt
                  have hFb32 := hTwAt.2.2.2.2.2.1
                  apply wp_load32_d2 hTwAt.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_d2 fun hOk => by
                      rcases hOk e.toNat heLt with ⟨_, _, hfb, _⟩; omega
                ftactic =>
                  have hFbLt : tw.faceId < faces.length := by dsimp only [tw, h]; omega
                  apply wp_join_group (ts := [i64])
                    (P := fun (seam, ()) ml =>
                      m = ml ∧ (seam = 0#64 ∨ seam = 1#64) ∧
                      (seam = 1#64 ↔ (h.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32))
                  · rintro _Js1 ⟨seam, ⟨⟩⟩ ml ⟨rfl, hS01, hSIff⟩
                    dsimp only [Blocks.get]
                    apply wp_join_group (ts := [i64])
                      (P := fun (twSeam, ()) ml =>
                        m = ml ∧ (twSeam = 0#64 ∨ twSeam = 1#64) ∧
                        (twSeam = 1#64 ↔ (tw.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32))
                    · rintro _Js2 ⟨twSeam, ⟨⟩⟩ ml ⟨rfl, hTS01, hTSIff⟩
                      dsimp only [Blocks.get]
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hNotSym :
                                ¬ ((h.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32 ↔
                                   (tw.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32) := by
                              intro hSym
                              apply (by assumption : seam ≠ twSeam)
                              rcases hS01 with rfl | rfl <;> rcases hTS01 with rfl | rfl
                              · rfl
                              · exact absurd (hSIff.mpr (hSym.mpr (hTSIff.mp rfl))) (by decide)
                              · exact absurd (hTSIff.mpr (hSym.mp (hSIff.mp rfl))) (by decide)
                              · rfl
                            exact fail6_iff_d2 fun hOk => by
                              rcases hOk e.toNat heLt with ⟨_, _, _, hSym, _⟩
                              exact hNotSym hSym
                        ftactic =>
                          have hSymOk : (h.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32 ↔
                              (tw.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32 := by
                            have hEq : seam = twSeam := by assumption
                            exact hSIff.symm.trans (by rw [hEq]; exact hTSIff)
                          have hFaAt := mergeArr_at_zext hArrF hFa32 hFaLt
                          have hFbAt := mergeArr_at_zext hArrF hFb32 hFbLt
                          let fa := faces[h.faceId]'hFaLt
                          let fb := faces[tw.faceId]'hFbLt
                          apply wp_join_group (ts := [i64])
                            (P := fun (shM, ()) ml =>
                              m = ml ∧ (shM = 0#64 ∨ shM = 1#64) ∧
                              (shM = 1#64 ↔
                                h.faceId ≠ tw.faceId ∧ fa.kept = 1 ∧ fb.kept = 1 ∧
                                fa.mergedFaceId = fb.mergedFaceId))
                          · rintro _Jm2 ⟨shM, ⟨⟩⟩ ml ⟨rfl, hSh01, hShIff⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact Or.inr rfl
                              · ftactic =>
                                  have hNotEq :
                                      ¬ ((h.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32 ↔
                                        h.faceId ≠ tw.faceId ∧ fa.kept = 1 ∧ fb.kept = 1 ∧
                                        fa.mergedFaceId = fb.mergedFaceId) := by
                                    intro hM
                                    apply (by assumption : seam ≠ shM)
                                    rcases hS01 with rfl | rfl <;> rcases hSh01 with rfl | rfl
                                    · rfl
                                    · exact absurd (hSIff.mpr (hM.mpr (hShIff.mp rfl))) (by decide)
                                    · exact absurd (hShIff.mpr (hM.mp (hSIff.mp rfl))) (by decide)
                                    · rfl
                                  exact fail6_iff_d2 fun hOk => by
                                    rcases hOk e.toNat heLt with ⟨_, _, _, _, hM⟩
                                    exact hNotEq hM
                              · ftactic =>
                                  change hes.length - (e + 1#64).toNat < hes.length - e.toNat
                                  omega
                              · ftactic =>
                                  have hSeamM :
                                      (h.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32 ↔
                                      h.faceId ≠ tw.faceId ∧ fa.kept = 1 ∧ fb.kept = 1 ∧
                                      fa.mergedFaceId = fb.mergedFaceId := by
                                    have hEq : seam = shM := by assumption
                                    exact hSIff.symm.trans (by rw [hEq]; exact hShIff)
                                  refine ⟨rfl, ?_, fun k hk hkl => ?_⟩
                                  · change (e + 1#64).toNat ≤ hes.length; omega
                                  · have hkl' : k < (e + 1#64).toNat := hkl
                                    by_cases hkeq : k = e.toNat
                                    · subst hkeq
                                      exact ⟨hTwLt, hFaLt, hFbLt, hSymOk, hSeamM⟩
                                    · exact hPrevH k hk (by omega)
                          · intro Jm2 hJm2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hFne : h.faceId ≠ tw.faceId := fun hEq =>
                                    (by assumption :
                                      BitVec.zeroExtend 64 (BitVec.ofNat 32 h.faceId) ≠
                                      BitVec.zeroExtend 64 (BitVec.ofNat 32 tw.faceId))
                                      ((zext32_eq_iff_d2 hFa32 hFb32).mpr hEq)
                                  sym =>
                                    ftactic =>
                                      apply wp_load32_d2 hFaAt.2.2.2.2.2.2.2.2.2.2.2.1
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hKa1 := (bv32_ofNat_eq_iff_d2 hFaAt.2.2.2.1
                                          (show 1 < 2 ^ 32 by decide)).mp (by assumption)
                                        sym =>
                                          ftactic =>
                                            apply wp_load32_d2 hFbAt.2.2.2.2.2.2.2.2.2.2.2.1
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hKb1 := (bv32_ofNat_eq_iff_d2 hFbAt.2.2.2.1
                                                (show 1 < 2 ^ 32 by decide)).mp (by assumption)
                                              sym =>
                                                ftactic =>
                                                  apply wp_load32_d2
                                                    hFaAt.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                fsteps_nogrp
                                                ftactic =>
                                                  apply wp_load32_d2
                                                    hFbAt.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hMfEq := (bv32_ofNat_eq_iff_d2
                                                      hFaAt.2.2.2.2.1 hFbAt.2.2.2.2.1).mp
                                                      (by assumption)
                                                    exact ⟨rfl, Or.inr rfl,
                                                      ⟨fun _ => ⟨hFne, hKa1, hKb1, hMfEq⟩,
                                                       fun _ => rfl⟩⟩
                                                · ftactic =>
                                                    have hMfNe :
                                                        fa.mergedFaceId ≠ fb.mergedFaceId :=
                                                      fun hEq => (by assumption :
                                                        BitVec.ofNat 32 fa.mergedFaceId ≠
                                                        BitVec.ofNat 32 fb.mergedFaceId)
                                                        ((bv32_ofNat_eq_iff_d2
                                                          hFaAt.2.2.2.2.1
                                                          hFbAt.2.2.2.2.1).mpr hEq)
                                                    exact ⟨rfl, Or.inl rfl,
                                                      ⟨fun h => absurd h (by decide),
                                                       fun hc => absurd hc.2.2.2 hMfNe⟩⟩
                                          · ftactic =>
                                              have hKbNe : fb.kept ≠ 1 := fun h =>
                                                (by assumption :
                                                  BitVec.ofNat 32 fb.kept ≠ 1#32)
                                                  ((bv32_ofNat_eq_iff_d2 hFbAt.2.2.2.1
                                                    (show 1 < 2 ^ 32 by decide)).mpr h)
                                              exact ⟨rfl, Or.inl rfl,
                                                ⟨fun h => absurd h (by decide),
                                                 fun hc => absurd hc.2.2.1 hKbNe⟩⟩
                                    · ftactic =>
                                        have hKaNe : fa.kept ≠ 1 := fun h =>
                                          (by assumption : BitVec.ofNat 32 fa.kept ≠ 1#32)
                                            ((bv32_ofNat_eq_iff_d2 hFaAt.2.2.2.1
                                              (show 1 < 2 ^ 32 by decide)).mpr h)
                                        exact ⟨rfl, Or.inl rfl,
                                          ⟨fun h => absurd h (by decide),
                                           fun hc => absurd hc.2.1 hKaNe⟩⟩
                              · ftactic =>
                                  have hFeq := (zext32_eq_iff_d2 hFa32 hFb32).mp (by assumption)
                                  exact ⟨rfl, Or.inl rfl,
                                    ⟨fun h => absurd h (by decide),
                                     fun hc => absurd hFeq hc.1⟩⟩
                    · intro Js2 hJs2
                      sym =>
                        fsteps_nogrp
                        ftactic => apply wp_load32_d2 hTwAt.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                        fsteps_nogrp
                        · ftactic =>
                            have hNz : (tw.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32 := by
                              assumption
                            exact ⟨rfl, Or.inr rfl, ⟨fun _ => hNz, fun _ => rfl⟩⟩
                        · ftactic =>
                            have hZ : (tw.flags &&& dcel2dHeMergedSeamFlag) = 0#32 := by
                              assumption
                            exact ⟨rfl, Or.inl rfl,
                              ⟨fun hc => absurd hc (by decide), fun hnz => absurd hZ hnz⟩⟩
                  · intro Js1 hJs1
                    sym =>
                      fsteps_nogrp
                      ftactic => apply wp_load32_d2 hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                      fsteps_nogrp
                      · ftactic =>
                          have hNz : (h.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32 := by assumption
                          exact ⟨rfl, Or.inr rfl, ⟨fun _ => hNz, fun _ => rfl⟩⟩
                      · ftactic =>
                          have hZ : (h.flags &&& dcel2dHeMergedSeamFlag) = 0#32 := by assumption
                          exact ⟨rfl, Or.inl rfl,
                            ⟨fun hc => absurd hc (by decide), fun hnz => absurd hZ hnz⟩⟩
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have heEnd : e.toNat = hes.length := by omega
              exact ⟨fun _ k hk => hPrevH k hk (by omega), fun _ => rfl⟩

#assert_std3 brep_dcel2d_check_merge_seams_wp

public theorem brep_dcel2d_check_coplanar_merge_wp (Γ : Env)
    (hSeams : Γ.Has "brep_dcel2d_check_merge_seams" brepDcel2DCheckMergeSeamsSpec) :
    ∀ xs m Q X, brepDcel2DCheckCoplanarMergeSpec xs m Q X →
      Func.wp Γ brep_dcel2d_check_coplanar_merge.body xs m Q X := by
  dsimp [brep_dcel2d_check_coplanar_merge]
  rintro ⟨facesPtr, nFacesBv, hesPtr, nHeBv, opBv, ⟨⟩⟩ m Q X
    ⟨faces, hes, rfl, rfl, hArrF, hArrH, hQ⟩
  have hLenF := hArrF.1; have hLenH := hArrH.1
  have hLenF64 := bv64_ofNat_toNat_d2 (n := faces.length) (by omega)
  have hLenH64 := bv64_ofNat_toNat_d2 (n := hes.length) (by omega)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = dcel2dMaxCount := rfl
  have hMaxV : dcel2dMaxCount = 0x0FFFFFFF := rfl
  unfold Func.wp brep_dcel2d_check_coplanar_merge_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : faces.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 faces.length = 0#64)
          rwa [hLenF64] at hn
        exact fail6_iff_d2 fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : hes.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 hes.length = 0#64)
          rwa [hLenH64] at hn
        exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.2.1; omega
    ftactic =>
      have hOpLe2 : opBv.toNat ≤ 2 := by omega
      have hFPos : 0 < faces.length := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 faces.length ≠ 0#64 := by assumption
        have hz : faces.length = 0 := by omega
        exact hne (by simp [hz])
      have hFLe : faces.length ≤ dcel2dMaxCount := by omega
      have hHePos : 0 < hes.length := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 hes.length ≠ 0#64 := by assumption
        have hz : hes.length = 0 := by omega
        exact hne (by simp [hz])
      have hHeLe : hes.length ≤ dcel2dMaxCount := by omega
      have hF0 : Dcel2DMergeEntryAt (facesPtr + (0#64 : BitVec 64) * (32 : BitVec 64))
          (faces[0]'hFPos) m := by
        have h := hArrF.2 0 hFPos
        have hPtr : facesPtr + (0#64 : BitVec 64) * (32 : BitVec 64) =
            facesPtr + BitVec.ofNat 64 (32 * 0) := by
          congr 1
        rwa [hPtr]
      let f0 := faces[0]'hFPos
      have hRefSid32 := hF0.2.2.2.2.2.2.1; have hRefOri32 := hF0.2.2.2.2.2.2.2.1
      sym =>
        ftactic => apply wp_load32_d2 hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load32_d2 hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic =>
            exact fail6_iff_d2 fun hOk => by
              rcases hOk.2.2.2.2.2.1 with ⟨_, hRef, _⟩; omega
        ftactic =>
          have hRefOriLe1 : f0.orientBit ≤ 1 := by dsimp only [f0]; omega
          floop_inv
            (inv := fun (unbCnt, f, ()) ml =>
              ml = m ∧ f.toNat ≤ faces.length ∧
              unbCnt.toNat = ((faces.take f.toNat).filter fun x => x.isUnbounded == 1).length ∧
              ∀ (k : Nat) (hk : k < faces.length), k < f.toNat →
                MergeFaceOk faces f0.surfId f0.orientBit opBv.toNat k hk)
            (μ := fun (_, f, ()) => faces.length - f.toNat)
          · fjump
            exact ⟨rfl, by omega, by simp, fun _ _ hk => by omega⟩
          · rename_i ih hfLe hUnbEq hPrevF
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hfLt : f.toNat < faces.length := by omega
                  have hf1Nat := bv64_add1_toNat_d2 (x := f) (by omega)
                  have hUnbLe : unbCnt.toNat ≤ f.toNat := by
                    rw [hUnbEq]
                    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
                  have hF := mergeArr_at_bv hArrF f hfLt
                  let fe := faces[f.toNat]'hfLt
                  have hFid32 := hF.1; have hInA32 := hF.2.1; have hInB32 := hF.2.2.1
                  have hKept32 := hF.2.2.2.1; have hMf32 := hF.2.2.2.2.1
                  have hUnb32 := hF.2.2.2.2.2.1; have hSid32 := hF.2.2.2.2.2.2.1
                  have hOri32 := hF.2.2.2.2.2.2.2.1
                  sym =>
                    ftactic => apply wp_load32_d2 hF.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_d2 hF.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_d2 hF.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_d2 hF.2.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_d2 hF.2.2.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_d2 hF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_d2 hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load32_d2 hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hne : fe.faceId ≠ f.toNat := fun h =>
                          (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 fe.faceId) ≠ f)
                            ((zext32_eq_bv_iff_d2 hFid32).mpr h)
                        exact fail6_iff_d2 fun hOk => by
                          rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                          exact hne (hAll f.toNat hfLt).1
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hne : fe.surfId ≠ f0.surfId := fun h =>
                          (by assumption :
                            BitVec.zeroExtend 64 (BitVec.ofNat 32 fe.surfId) ≠
                            BitVec.zeroExtend 64 (BitVec.ofNat 32 f0.surfId))
                            ((zext32_eq_iff_d2 hSid32 hRefSid32).mpr h)
                        exact fail6_iff_d2 fun hOk => by
                          rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                          exact hne (hAll f.toNat hfLt).2.1
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hne : fe.orientBit ≠ f0.orientBit := fun h =>
                          (by assumption :
                            BitVec.zeroExtend 64 (BitVec.ofNat 32 fe.orientBit) ≠
                            BitVec.zeroExtend 64 (BitVec.ofNat 32 f0.orientBit))
                            ((zext32_eq_iff_d2 hOri32 hRefOri32).mpr h)
                        exact fail6_iff_d2 fun hOk => by
                          rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                          exact hne (hAll f.toNat hfLt).2.2.1
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_d2 fun hOk => by
                          rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                          have := (hAll f.toNat hfLt).2.2.2.1; omega
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_d2 fun hOk => by
                          rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                          have := (hAll f.toNat hfLt).2.2.2.2.1; omega
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_d2 fun hOk => by
                          rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                          have := (hAll f.toNat hfLt).2.2.2.2.2.1; omega
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_d2 fun hOk => by
                          rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                          have := (hAll f.toNat hfLt).2.2.2.2.2.2.1; omega
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_d2 fun hOk => by
                          rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                          have := (hAll f.toNat hfLt).2.2.2.2.2.2.2.1; omega
                    ftactic =>
                      have hFidOk := (zext32_eq_bv_iff_d2 hFid32).mp (by assumption)
                      have hSidOk := (zext32_eq_iff_d2 hSid32 hRefSid32).mp (by assumption)
                      have hOriOk := (zext32_eq_iff_d2 hOri32 hRefOri32).mp (by assumption)
                      have hInALe : fe.inA ≤ 1 := by dsimp only [fe]; omega
                      have hInBLe : fe.inB ≤ 1 := by dsimp only [fe]; omega
                      have hKeptLe : fe.kept ≤ 1 := by dsimp only [fe]; omega
                      have hUnbLe1 : fe.isUnbounded ≤ 1 := by dsimp only [fe]; omega
                      have hMfLt : fe.mergedFaceId < faces.length := by dsimp only [fe]; omega
                      apply wp_join_group (ts := [i64])
                        (P := fun (unbCnt', ()) ml =>
                          m = ml ∧
                          (fe.isUnbounded = 1 → fe.inA = 0 ∧ fe.inB = 0 ∧ fe.kept = 0) ∧
                          unbCnt'.toNat = ((faces.take (f.toNat + 1)).filter
                            fun x => x.isUnbounded == 1).length)
                      · rintro _Ju ⟨unbCnt', ⟨⟩⟩ ml ⟨rfl, hUnbOk, hUnbCnt'⟩
                        apply wp_join_group (ts := [i64])
                          (P := fun (expK, ()) ml =>
                            m = ml ∧ expK = BitVec.ofNat 64
                              (dcel2dExpectedKeep opBv.toNat fe.inA fe.inB))
                        · rintro _Jk ⟨expK, ⟨⟩⟩ ml ⟨rfl, rfl⟩
                          have hExpLt := expectedKeep_lt2 opBv.toNat fe.inA fe.inB
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have hne : fe.kept ≠ dcel2dExpectedKeep opBv.toNat fe.inA fe.inB :=
                                  fun h => by
                                    apply (by assumption :
                                      BitVec.zeroExtend 64 (BitVec.ofNat 32 fe.kept) ≠
                                      BitVec.ofNat 64 (dcel2dExpectedKeep opBv.toNat fe.inA fe.inB))
                                    apply BitVec.eq_of_toNat_eq
                                    rw [bv32_zext64_toNat_d2 _ hKept32,
                                      bv64_ofNat_toNat_d2 (by omega)]
                                    exact h
                                exact fail6_iff_d2 fun hOk => by
                                  rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                                  exact hne (hAll f.toNat hfLt).2.2.2.2.2.2.2.2.2.1
                            ftactic =>
                              have hKeptExp :
                                  fe.kept = dcel2dExpectedKeep opBv.toNat fe.inA fe.inB := by
                                have hn := congrArg BitVec.toNat (by assumption :
                                  BitVec.zeroExtend 64 (BitVec.ofNat 32 fe.kept) =
                                  BitVec.ofNat 64 (dcel2dExpectedKeep opBv.toNat fe.inA fe.inB))
                                rw [bv32_zext64_toNat_d2 _ hKept32,
                                  bv64_ofNat_toNat_d2 (by omega)] at hn
                                exact hn
                              apply wp_join_group (ts := [])
                                (P := fun _ ml =>
                                  m = ml ∧
                                  (fe.kept = 0 → fe.mergedFaceId = f.toNat) ∧
                                  (fe.kept = 1 →
                                    ∃ (hm : fe.mergedFaceId < faces.length),
                                      (faces[fe.mergedFaceId]'hm).kept = 1 ∧
                                      (faces[fe.mergedFaceId]'hm).mergedFaceId = fe.mergedFaceId))
                              · rintro _Jm ⟨⟩ ml ⟨rfl, hDropOk, hSurvOk⟩
                                dsimp only [Blocks.get]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      change faces.length - (f + 1#64).toNat <
                                        faces.length - f.toNat
                                      omega
                                  · ftactic =>
                                      refine ⟨rfl, ?_, ?_, fun k hk hkl => ?_⟩
                                      · change (f + 1#64).toNat ≤ faces.length; omega
                                      · change unbCnt'.toNat = ((faces.take (f + 1#64).toNat).filter
                                          fun x => x.isUnbounded == 1).length
                                        rw [hf1Nat]; exact hUnbCnt'
                                      · have hkl' : k < (f + 1#64).toNat := hkl
                                        by_cases hkeq : k = f.toNat
                                        · subst hkeq
                                          exact ⟨hFidOk, hSidOk, hOriOk, hInALe, hInBLe, hKeptLe,
                                            hUnbLe1, hMfLt, hUnbOk, hKeptExp, hDropOk, hSurvOk⟩
                                        · exact hPrevF k hk (by omega)
                              · intro Jm hJm
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact Or.inr rfl
                                  · ftactic =>
                                      have hk0 := (zext32_eq_zero_iff_d2 hKept32).mp (by assumption)
                                      have hne : fe.mergedFaceId ≠ f.toNat := fun h =>
                                        (by assumption :
                                          BitVec.zeroExtend 64 (BitVec.ofNat 32 fe.mergedFaceId) ≠
                                            f)
                                          ((zext32_eq_bv_iff_d2 hMf32).mpr h)
                                      exact fail6_iff_d2 fun hOk => by
                                        rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                                        exact hne ((hAll f.toNat hfLt).2.2.2.2.2.2.2.2.2.2.1 hk0)
                                  · ftactic =>
                                      have hk0 := (zext32_eq_zero_iff_d2 hKept32).mp (by assumption)
                                      have hmfEq := (zext32_eq_bv_iff_d2 hMf32).mp (by assumption)
                                      exact ⟨rfl, fun _ => hmfEq,
                                        fun hk1 => by dsimp only [fe] at hk1; omega⟩
                                  · ftactic =>
                                      have hkNe0 : fe.kept ≠ 0 := fun h =>
                                        (by assumption :
                                          BitVec.zeroExtend 64 (BitVec.ofNat 32 fe.kept) ≠ 0#64)
                                          ((zext32_eq_zero_iff_d2 hKept32).mpr h)
                                      have hk1 : fe.kept = 1 := by
                                        dsimp only [fe] at hkNe0 hKeptLe ⊢; omega
                                      have hFm := mergeArr_at_zext hArrF hMf32 hMfLt
                                      let fm := faces[fe.mergedFaceId]'hMfLt
                                      sym =>
                                        ftactic =>
                                          apply wp_load32_d2 hFm.2.2.2.2.2.2.2.2.2.2.2.1
                                        fsteps_nogrp
                                        · ftactic => exact Or.inr rfl
                                        · ftactic =>
                                            have hne : fm.kept ≠ 1 := fun h =>
                                              (by assumption : BitVec.ofNat 32 fm.kept ≠ 1#32)
                                                ((bv32_ofNat_eq_iff_d2 hFm.2.2.2.1
                                                  (show 1 < 2 ^ 32 by decide)).mpr h)
                                            exact fail6_iff_d2 fun hOk => by
                                              rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                                              rcases (hAll f.toNat hfLt).2.2.2.2.2.2.2.2.2.2.2 hk1
                                                with ⟨_, hmk, _⟩
                                              exact hne hmk
                                        ftactic =>
                                          have hFmK := (bv32_ofNat_eq_iff_d2 hFm.2.2.2.1
                                            (show 1 < 2 ^ 32 by decide)).mp (by assumption)
                                          apply wp_load32_d2 hFm.2.2.2.2.2.2.2.2.2.2.2.2.1
                                        fsteps_nogrp
                                        · ftactic => exact Or.inr rfl
                                        · ftactic =>
                                            have hne : fm.mergedFaceId ≠ fe.mergedFaceId := fun h =>
                                              (by assumption :
                                                BitVec.zeroExtend 64
                                                  (BitVec.ofNat 32 fm.mergedFaceId) ≠
                                                BitVec.zeroExtend 64
                                                  (BitVec.ofNat 32 fe.mergedFaceId))
                                                ((zext32_eq_iff_d2 hFm.2.2.2.2.1 hMf32).mpr h)
                                            exact fail6_iff_d2 fun hOk => by
                                              rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                                              rcases (hAll f.toNat hfLt).2.2.2.2.2.2.2.2.2.2.2 hk1
                                                with ⟨_, _, hmid⟩
                                              exact hne hmid
                                        · ftactic =>
                                            have hFmId := (zext32_eq_iff_d2 hFm.2.2.2.2.1 hMf32).mp
                                              (by assumption)
                                            exact ⟨rfl, fun h => by omega,
                                              fun _ => ⟨hMfLt, hFmK, hFmId⟩⟩
                        · intro Jk hJk
                          sym =>
                            fsteps
                            · ftactic =>
                                have hop0 : opBv.toNat = 0 := by
                                  rw [(by assumption : opBv = 0#64)]; rfl
                                rw [hop0]; exact ⟨rfl, expectedKeep_op0 fe.inA fe.inB hInALe hInBLe⟩
                            · ftactic =>
                                have hop1 : opBv.toNat = 1 := by
                                  rw [(by assumption : opBv = 1#64)]; rfl
                                rw [hop1]; exact ⟨rfl, expectedKeep_op1 fe.inA fe.inB hInALe hInBLe⟩
                            · ftactic =>
                                have hne0 : opBv.toNat ≠ 0 := fun h =>
                                  (by assumption : opBv ≠ 0#64)
                                    (BitVec.eq_of_toNat_eq
                                      (by change opBv.toNat = (0 : BitVec 64).toNat; omega))
                                have hne1 : opBv.toNat ≠ 1 := fun h =>
                                  (by assumption : opBv ≠ 1#64)
                                    (BitVec.eq_of_toNat_eq
                                      (by change opBv.toNat = (1 : BitVec 64).toNat; omega))
                                have hop2 : opBv.toNat = 2 := by omega
                                rw [hop2]; exact ⟨rfl, expectedKeep_op2 fe.inA fe.inB hInALe hInBLe⟩
                      · intro Ju hJu
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hu1 := (zext32_eq_one_iff_d2 hUnb32).mp (by assumption)
                              have haNe : fe.inA ≠ 0 := fun h =>
                                (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 fe.inA) ≠
                                  0#64) ((zext32_eq_zero_iff_d2 hInA32).mpr h)
                              exact fail6_iff_d2 fun hOk => by
                                rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                                exact haNe ((hAll f.toNat hfLt).2.2.2.2.2.2.2.2.1 hu1).1
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hu1 := (zext32_eq_one_iff_d2 hUnb32).mp (by assumption)
                              have hbNe : fe.inB ≠ 0 := fun h =>
                                (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 fe.inB) ≠
                                  0#64) ((zext32_eq_zero_iff_d2 hInB32).mpr h)
                              exact fail6_iff_d2 fun hOk => by
                                rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                                exact hbNe ((hAll f.toNat hfLt).2.2.2.2.2.2.2.2.1 hu1).2.1
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hu1 := (zext32_eq_one_iff_d2 hUnb32).mp (by assumption)
                              have hkNe : fe.kept ≠ 0 := fun h =>
                                (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 fe.kept) ≠
                                  0#64) ((zext32_eq_zero_iff_d2 hKept32).mpr h)
                              exact fail6_iff_d2 fun hOk => by
                                rcases hOk.2.2.2.2.2.1 with ⟨_, _, hAll⟩
                                exact hkNe ((hAll f.toNat hfLt).2.2.2.2.2.2.2.2.1 hu1).2.2
                          · ftactic =>
                              have hu1 := (zext32_eq_one_iff_d2 hUnb32).mp (by assumption)
                              have ha0 := (zext32_eq_zero_iff_d2 hInA32).mp (by assumption)
                              have hb0 := (zext32_eq_zero_iff_d2 hInB32).mp (by assumption)
                              have hk0 := (zext32_eq_zero_iff_d2 hKept32).mp (by assumption)
                              have hAdd1 := bv64_add1_toNat_d2 (x := unbCnt) (by omega)
                              refine ⟨rfl, fun _ => ⟨ha0, hb0, hk0⟩, ?_⟩
                              rw [filter_take_succ_len_d2 _ faces f.toNat hfLt, ← hUnbEq]
                              have : (faces[f.toNat]'hfLt).isUnbounded = 1 := hu1
                              simp [this, hAdd1]
                          · ftactic =>
                              have huNe1 : fe.isUnbounded ≠ 1 := fun h =>
                                (by assumption : BitVec.zeroExtend 64
                                  (BitVec.ofNat 32 fe.isUnbounded) ≠ 1#64)
                                  ((zext32_eq_one_iff_d2 hUnb32).mpr h)
                              refine ⟨rfl, fun h => absurd h huNe1, ?_⟩
                              rw [filter_take_succ_len_d2 _ faces f.toNat hfLt, ← hUnbEq]
                              have : (faces[f.toNat]'hfLt).isUnbounded = 0 := by
                                dsimp only [fe] at hUnbLe1 huNe1; omega
                              simp [this]
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hfEnd : f.toNat = faces.length := by omega
                  rw [hfEnd, List.take_length] at hUnbEq
                  have hne : dcel2dCountUnbounded faces ≠ 1 := fun h =>
                    (by assumption : unbCnt ≠ (1 : BitVec 64))
                      (BitVec.eq_of_toNat_eq (by rw [hUnbEq, h1N]; exact h))
                  exact fail6_iff_d2 fun hOk => hne hOk.2.2.2.2.2.2.1
              · ftactic =>
                  have hfEnd : f.toNat = faces.length := by omega
                  rw [hfEnd, List.take_length] at hUnbEq
                  have hUnb1 : dcel2dCountUnbounded faces = 1 := by
                    have hn := congrArg BitVec.toNat (by assumption : unbCnt = (1 : BitVec 64))
                    rwa [hUnbEq, h1N] at hn
                  have hAllFaces : ∀ (k : Nat) (hk : k < faces.length),
                      MergeFaceOk faces f0.surfId f0.orientBit opBv.toNat k hk :=
                    fun k hk => hPrevF k hk (by omega)
                  apply wp_call_of_spec; apply hSeams
                  dsimp only [vals, Arg.val, brepDcel2DCheckMergeSeamsSpec]
                  refine ⟨faces, hes, rfl, rfl, hArrF, hArrH, ?_⟩
                  intro rc hrc hiff
                  apply hQ rc hrc
                  rw [hiff]
                  exact ⟨fun hS => ⟨hOpLe2, hFPos, hFLe, hHePos, hHeLe,
                    ⟨hFPos, hRefOriLe1, hAllFaces⟩, hUnb1, hS⟩,
                    fun hOk => hOk.2.2.2.2.2.2.2⟩

#assert_std3 brep_dcel2d_check_coplanar_merge_wp

/-! ## 6. `brep_dcel2d_check_face_cycles_wp` (`10`) -/

private def FaceCycleEntryOk (cycles : List Dcel2DCycleModel)
    (faces : List Dcel2DMergeEntryModel) (c : Nat) (hc : c < cycles.length) : Prop :=
  let cyc := cycles[c]'hc
  ∃ (hf : cyc.faceId < faces.length),
    let fUnb := (faces[cyc.faceId]'hf).isUnbounded
    cyc.orient ≤ 1 ∧ fUnb ≤ 1 ∧
    (cyc.orient = 1 → fUnb = 0 ∧ (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32) ∧
    (cyc.orient = 0 →
      ((cyc.flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 → fUnb = 1) ∧
      ((cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 → fUnb = 0))

private theorem countOrient_take_zero_none (cycles : List Dcel2DCycleModel) (n : Nat)
    (h0 : dcel2dCountOrient (cycles.take n) 1 = 0)
    (k : Nat) (hk : k < cycles.length) (hkn : k < n) :
    (cycles[k]'hk).orient ≠ 1 := by
  intro ho1
  have hmem : cycles[k]'hk ∈ (cycles.take n).filter (fun c => c.orient == 1) := by
    apply List.mem_filter.mpr
    refine ⟨?_, by simp [ho1]⟩
    have hlt : k < (cycles.take n).length := by simp; omega
    have heq : (cycles.take n)[k]'hlt = cycles[k]'hk := List.getElem_take
    rw [← heq]; exact List.getElem_mem hlt
  cases hf : (cycles.take n).filter (fun c => c.orient == 1) with
  | nil => rw [hf] at hmem; exact nomatch hmem
  | cons _ _ =>
    change ((cycles.take n).filter (fun c => c.orient == 1)).length = 0 at h0
    simp [hf] at h0

private theorem countOrient1_take_succ_eq (cycles : List Dcel2DCycleModel)
    {c : Nat} (hc : c < cycles.length) (h1 : (cycles[c]'hc).orient = 1) :
    dcel2dCountOrient (cycles.take (c + 1)) 1 = dcel2dCountOrient (cycles.take c) 1 + 1 := by
  unfold dcel2dCountOrient
  rw [filter_take_succ_len_d2 (fun x : Dcel2DCycleModel => x.orient == 1) cycles c hc]
  simp [h1]

private theorem countOrient1_take_succ_ne (cycles : List Dcel2DCycleModel)
    {c : Nat} (hc : c < cycles.length) (h0 : (cycles[c]'hc).orient = 0) :
    dcel2dCountOrient (cycles.take (c + 1)) 1 = dcel2dCountOrient (cycles.take c) 1 := by
  unfold dcel2dCountOrient
  rw [filter_take_succ_len_d2 (fun x : Dcel2DCycleModel => x.orient == 1) cycles c hc]
  simp [h0]

private theorem countUnb_take_succ_nz (cycles : List Dcel2DCycleModel)
    {c : Nat} (hc : c < cycles.length)
    (hNz : ((cycles[c]'hc).flags &&& dcel2dCycUnboundedFlag) ≠ 0#32) :
    dcel2dCountUnbCycles (cycles.take (c + 1)) = dcel2dCountUnbCycles (cycles.take c) + 1 := by
  unfold dcel2dCountUnbCycles
  rw [filter_take_succ_len_d2
    (fun x : Dcel2DCycleModel => (x.flags &&& dcel2dCycUnboundedFlag) != 0#32) cycles c hc]
  simp [bne_iff_ne.mpr hNz]

private theorem countUnb_take_succ_z (cycles : List Dcel2DCycleModel)
    {c : Nat} (hc : c < cycles.length)
    (hZ : ((cycles[c]'hc).flags &&& dcel2dCycUnboundedFlag) = 0#32) :
    dcel2dCountUnbCycles (cycles.take (c + 1)) = dcel2dCountUnbCycles (cycles.take c) := by
  unfold dcel2dCountUnbCycles
  rw [filter_take_succ_len_d2
    (fun x : Dcel2DCycleModel => (x.flags &&& dcel2dCycUnboundedFlag) != 0#32) cycles c hc]
  simp [hZ]

public theorem brep_dcel2d_check_face_cycles_wp (Γ : Env) :
    ∀ xs m Q X, brepDcel2DCheckFaceCyclesSpec xs m Q X →
      Func.wp Γ brep_dcel2d_check_face_cycles.body xs m Q X := by
  dsimp [brep_dcel2d_check_face_cycles]
  rintro ⟨cycPtr, nCycBv, facesPtr, nFacesBv, ⟨⟩⟩ m Q X
    ⟨cycles, faces, rfl, rfl, hArrC, hArrF, hQ⟩
  have hLenC := hArrC.1; have hLenF := hArrF.1
  have hLenC64 := bv64_ofNat_toNat_d2 (n := cycles.length) (by omega)
  have hLenF64 := bv64_ofNat_toNat_d2 (n := faces.length) (by omega)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have hMaxN : (0x0FFFFFFF : BitVec 64).toNat = dcel2dMaxCount := rfl
  have hMaxV : dcel2dMaxCount = 0x0FFFFFFF := rfl
  unfold Func.wp brep_dcel2d_check_face_cycles_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : cycles.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 cycles.length = 0#64)
          rwa [hLenC64] at hn
        exact fail6_iff_d2 fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : faces.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 faces.length = 0#64)
          rwa [hLenF64] at hn
        exact fail6_iff_d2 fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.1; omega
    ftactic =>
      have hCyPos : 0 < cycles.length := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 cycles.length ≠ 0#64 := by assumption
        have hz : cycles.length = 0 := by omega
        exact hne (by simp [hz])
      have hCyLe : cycles.length ≤ dcel2dMaxCount := by omega
      have hFPos : 0 < faces.length := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 faces.length ≠ 0#64 := by assumption
        have hz : faces.length = 0 := by omega
        exact hne (by simp [hz])
      have hFLe : faces.length ≤ dcel2dMaxCount := by omega
      floop_inv
        (inv := fun (nCcw, prevFid, nUnb, c, ()) ml =>
          ml = m ∧ c.toNat ≤ cycles.length ∧
          nCcw.toNat = dcel2dCountOrient (cycles.take c.toNat) 1 ∧
          nCcw.toNat ≤ c.toNat ∧
          nUnb.toNat = dcel2dCountUnbCycles (cycles.take c.toNat) ∧
          nUnb.toNat ≤ c.toNat ∧
          (∀ (k : Nat) (hk : k < cycles.length), k < c.toNat →
            FaceCycleEntryOk cycles faces k hk) ∧
          (∀ (k1 k2 : Nat) (h1 : k1 < cycles.length) (h2 : k2 < cycles.length),
            k1 < k2 → k2 < c.toNat →
            (cycles[k1]'h1).orient = 1 → (cycles[k2]'h2).orient = 1 →
            (cycles[k1]'h1).faceId < (cycles[k2]'h2).faceId) ∧
          (0 < nCcw.toNat →
            ∃ (last : Nat) (hl : last < cycles.length),
              last < c.toNat ∧ (cycles[last]'hl).orient = 1 ∧
              prevFid.toNat = (cycles[last]'hl).faceId ∧
              ∀ (k : Nat) (hk : k < cycles.length), k < c.toNat →
                (cycles[k]'hk).orient = 1 → (cycles[k]'hk).faceId ≤ prevFid.toNat))
        (μ := fun (_, _, _, c, ()) => cycles.length - c.toNat)
      · fjump
        exact ⟨rfl, by omega, by simp [dcel2dCountOrient], by omega,
          by simp [dcel2dCountUnbCycles], by omega,
          fun _ _ hk => by omega, fun _ _ _ _ _ hk => by omega, fun h => by omega⟩
      · rename_i ih hcLe hCcwEq hCcwLe hUnbEq hUnbLe hPrevE hPrevMono hPrevMax
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcLt : c.toNat < cycles.length := by omega
              have hc1Nat := bv64_add1_toNat_d2 (x := c) (by omega)
              have hC := cycArr_at_bv hArrC c hcLt
              let cyc := cycles[c.toNat]'hcLt
              have hFid32 := hC.1; have hOri32 := hC.2.2.2.1
              sym =>
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_d2 hC.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_d2 fun hOk => by
                      rcases hOk.2.2.2.2.1 c.toNat hcLt with ⟨hf, _⟩
                      dsimp only [cyc] at *; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_d2 fun hOk => by
                      rcases hOk.2.2.2.2.1 c.toNat hcLt with ⟨_, hori, _⟩
                      omega
                ftactic =>
                  have hFidLt : cyc.faceId < faces.length := by dsimp only [cyc]; omega
                  have hOriLe1 : cyc.orient ≤ 1 := by dsimp only [cyc]; omega
                  have hF := mergeArr_at_zext hArrF hFid32 hFidLt
                  have hFUnb32 := hF.2.2.2.2.2.1
                  apply wp_load32_d2 hF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_d2 fun hOk => by
                          rcases hOk.2.2.2.2.1 c.toNat hcLt with ⟨_, _, hunb, _⟩
                          dsimp only [cyc] at *; omega
                    ftactic =>
                      have hFUnbLe1 : (faces[cyc.faceId]'hFidLt).isUnbounded ≤ 1 := by
                        dsimp only [cyc]; omega
                      apply wp_join_group (ts := [i64, i64, i64])
                        (P := fun (nCcw', prev', nUnb', ()) ml =>
                          ml = m ∧
                          nCcw'.toNat = dcel2dCountOrient (cycles.take (c.toNat + 1)) 1 ∧
                          nCcw'.toNat ≤ c.toNat + 1 ∧
                          nUnb'.toNat = dcel2dCountUnbCycles (cycles.take (c.toNat + 1)) ∧
                          nUnb'.toNat ≤ c.toNat + 1 ∧
                          FaceCycleEntryOk cycles faces c.toNat hcLt ∧
                          (∀ (k1 : Nat) (h1 : k1 < cycles.length), k1 < c.toNat →
                            (cycles[k1]'h1).orient = 1 → cyc.orient = 1 →
                            (cycles[k1]'h1).faceId < cyc.faceId) ∧
                          (0 < nCcw'.toNat →
                            ∃ (last : Nat) (hl : last < cycles.length),
                              last < c.toNat + 1 ∧ (cycles[last]'hl).orient = 1 ∧
                              prev'.toNat = (cycles[last]'hl).faceId ∧
                              ∀ (k : Nat) (hk : k < cycles.length), k < c.toNat + 1 →
                                (cycles[k]'hk).orient = 1 →
                                (cycles[k]'hk).faceId ≤ prev'.toNat))
                      · rintro _J ⟨nCcw', prev', nUnb', ⟨⟩⟩ ml
                          ⟨rfl, hCcw'Eq, hCcw'Le, hUnb'Eq, hUnb'Le, hCurE, hCurMono, hCurMax⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              change cycles.length - (c + 1#64).toNat < cycles.length - c.toNat
                              omega
                          · ftactic =>
                              refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                              · change (c + 1#64).toNat ≤ cycles.length; omega
                              · change nCcw'.toNat =
                                  dcel2dCountOrient (cycles.take (c + 1#64).toNat) 1
                                rwa [hc1Nat]
                              · change nCcw'.toNat ≤ (c + 1#64).toNat; omega
                              · change nUnb'.toNat =
                                  dcel2dCountUnbCycles (cycles.take (c + 1#64).toNat)
                                rwa [hc1Nat]
                              · change nUnb'.toNat ≤ (c + 1#64).toNat; omega
                              · intro k hk hkl
                                have hkl' : k < (c + 1#64).toNat := hkl
                                by_cases hkeq : k = c.toNat
                                · subst hkeq; exact hCurE
                                · exact hPrevE k hk (by omega)
                              · intro k1 k2 h1 h2 hlt hkl ho1 ho2
                                have hkl' : k2 < (c + 1#64).toNat := hkl
                                by_cases h2eq : k2 = c.toNat
                                · subst h2eq; exact hCurMono k1 h1 (by omega) ho1 ho2
                                · exact hPrevMono k1 k2 h1 h2 hlt (by omega) ho1 ho2
                              · intro hpos
                                rcases hCurMax hpos with ⟨last, hl, hlt, ho, hp, hmx⟩
                                refine ⟨last, hl, ?_, ho, hp, fun k hk hkl => ?_⟩
                                · change last < (c + 1#64).toNat; omega
                                · have hkl' : k < (c + 1#64).toNat := hkl
                                  exact hmx k hk (by omega)
                      · intro J hJ
                        sym =>
                          fsteps
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hori1 := (zext32_eq_one_iff_d2 hOri32).mp (by assumption)
                              have hunbNe0 : (faces[cyc.faceId]'hFidLt).isUnbounded ≠ 0 :=
                                fun h => (by assumption :
                                  BitVec.zeroExtend 64 (BitVec.ofNat 32
                                    (faces[cyc.faceId]'hFidLt).isUnbounded) ≠ 0#64)
                                  ((zext32_eq_zero_iff_d2 hFUnb32).mpr h)
                              exact fail6_iff_d2 fun hOk => by
                                rcases hOk.2.2.2.2.1 c.toNat hcLt with ⟨_, _, _, h1, _⟩
                                exact hunbNe0 (h1 hori1).1
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hori1 := (zext32_eq_one_iff_d2 hOri32).mp (by assumption)
                              have hflNz : (cyc.flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 := by
                                assumption
                              exact fail6_iff_d2 fun hOk => by
                                rcases hOk.2.2.2.2.1 c.toNat hcLt with ⟨_, _, _, h1, _⟩
                                exact hflNz (h1 hori1).2
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hori1 := (zext32_eq_one_iff_d2 hOri32).mp (by assumption)
                              have hCcwPos : 0 < nCcw.toNat := by omega
                              rcases hPrevMax hCcwPos with ⟨last, hl, hlt, hol, hpf, _⟩
                              exact fail6_iff_d2 fun hOk => by
                                have hm := hOk.2.2.2.2.2.1 last c.toNat hl hcLt hlt hol hori1
                                dsimp only [cyc] at *; omega
                          · ftactic =>
                              have hori1 := (zext32_eq_one_iff_d2 hOri32).mp (by assumption)
                              have hunb0 := (zext32_eq_zero_iff_d2 hFUnb32).mp (by assumption)
                              have hflZ : (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 := by
                                assumption
                              rcases hPrevMax (by omega) with ⟨_, _, _, _, _, hmx⟩
                              have hCcw1 := bv64_add1_toNat_d2 (x := nCcw) (by omega)
                              have hFidGt : prevFid.toNat < cyc.faceId := by dsimp only [cyc]; omega
                              refine ⟨rfl, ?_, ?_,
                                by rw [countUnb_take_succ_z cycles hcLt hflZ, hUnbEq], by omega,
                                ⟨hFidLt, hOriLe1, hFUnbLe1, fun _ => ⟨hunb0, hflZ⟩,
                                  fun h0 => by omega⟩,
                                fun k1 h1 hk1 ho1 _ =>
                                  Nat.lt_of_le_of_lt (hmx k1 h1 hk1 ho1) hFidGt,
                                fun _ => ⟨c.toNat, hcLt, by omega, hori1,
                                  bv32_zext64_toNat_d2 _ hFid32, fun k hk hkl ho => ?_⟩⟩
                              · change (nCcw + 1#64).toNat = _
                                rw [hCcw1, countOrient1_take_succ_eq cycles hcLt hori1, hCcwEq]
                              · change (nCcw + 1#64).toNat ≤ _; omega
                              · rw [bv32_zext64_toNat_d2 _ hFid32]
                                by_cases hkeq : k = c.toNat
                                · subst hkeq; exact Nat.le_refl _
                                · exact Nat.le_of_lt (Nat.lt_of_le_of_lt
                                    (hmx k hk (by omega) ho) hFidGt)
                          · ftactic =>
                              have hori1 := (zext32_eq_one_iff_d2 hOri32).mp (by assumption)
                              have hunb0 := (zext32_eq_zero_iff_d2 hFUnb32).mp (by assumption)
                              have hflZ : (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 := by
                                assumption
                              have hNoPrev := countOrient_take_zero_none cycles c.toNat (by omega)
                              have hCcw1 := bv64_add1_toNat_d2 (x := nCcw) (by omega)
                              refine ⟨rfl, ?_, ?_,
                                by rw [countUnb_take_succ_z cycles hcLt hflZ, hUnbEq], by omega,
                                ⟨hFidLt, hOriLe1, hFUnbLe1, fun _ => ⟨hunb0, hflZ⟩,
                                  fun h0 => by omega⟩,
                                fun k1 h1 hk1 ho1 _ => absurd ho1 (hNoPrev k1 h1 hk1),
                                fun _ => ⟨c.toNat, hcLt, by omega, hori1,
                                  bv32_zext64_toNat_d2 _ hFid32, fun k hk hkl ho => ?_⟩⟩
                              · change (nCcw + 1#64).toNat = _
                                rw [hCcw1, countOrient1_take_succ_eq cycles hcLt hori1, hCcwEq]
                              · change (nCcw + 1#64).toNat ≤ _; omega
                              · rw [bv32_zext64_toNat_d2 _ hFid32]
                                by_cases hkeq : k = c.toNat
                                · subst hkeq; exact Nat.le_refl _
                                · exact absurd ho (hNoPrev k hk (by omega))
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hori0 : cyc.orient = 0 := by
                                have hne : cyc.orient ≠ 1 := fun h => (by assumption :
                                  BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.orient) ≠ 1#64)
                                  ((zext32_eq_one_iff_d2 hOri32).mpr h)
                                omega
                              have hflNz : (cyc.flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 := by
                                assumption
                              have hunbNe1 : (faces[cyc.faceId]'hFidLt).isUnbounded ≠ 1 :=
                                fun h => (by assumption :
                                  BitVec.zeroExtend 64 (BitVec.ofNat 32
                                    (faces[cyc.faceId]'hFidLt).isUnbounded) ≠ 1#64)
                                  ((zext32_eq_one_iff_d2 hFUnb32).mpr h)
                              exact fail6_iff_d2 fun hOk => by
                                rcases hOk.2.2.2.2.1 c.toNat hcLt with ⟨_, _, _, _, h0⟩
                                exact hunbNe1 ((h0 hori0).1 hflNz)
                          · ftactic =>
                              have hori0 : cyc.orient = 0 := by
                                have hne : cyc.orient ≠ 1 := fun h => (by assumption :
                                  BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.orient) ≠ 1#64)
                                  ((zext32_eq_one_iff_d2 hOri32).mpr h)
                                omega
                              have hflNz : (cyc.flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 := by
                                assumption
                              have hunb1 := (zext32_eq_one_iff_d2 hFUnb32).mp (by assumption)
                              have hUnb1 := bv64_add1_toNat_d2 (x := nUnb) (by omega)
                              refine ⟨rfl,
                                by rw [countOrient1_take_succ_ne cycles hcLt hori0, hCcwEq],
                                by omega, ?_, ?_,
                                ⟨hFidLt, hOriLe1, hFUnbLe1,
                                  fun h1 => by dsimp only [cyc] at hori0; omega,
                                  fun _ => ⟨fun _ => hunb1, fun hz => absurd hz hflNz⟩⟩,
                                fun _ _ _ _ ho => by dsimp only [cyc] at hori0 ho; omega,
                                fun hpos => ?_⟩
                              · change (nUnb + 1#64).toNat = _
                                rw [hUnb1, countUnb_take_succ_nz cycles hcLt hflNz, hUnbEq]
                              · change (nUnb + 1#64).toNat ≤ _; omega
                              · rcases hPrevMax hpos with ⟨last, hl, hlt, hol, hpf, hmx⟩
                                refine ⟨last, hl, by omega, hol, hpf, fun k hk hkl ho => ?_⟩
                                by_cases hkeq : k = c.toNat
                                · subst hkeq; dsimp only [cyc] at hori0; omega
                                · exact hmx k hk (by omega) ho
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hori0 : cyc.orient = 0 := by
                                have hne : cyc.orient ≠ 1 := fun h => (by assumption :
                                  BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.orient) ≠ 1#64)
                                  ((zext32_eq_one_iff_d2 hOri32).mpr h)
                                omega
                              have hflZ : (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 := by
                                assumption
                              have hunbNe0 : (faces[cyc.faceId]'hFidLt).isUnbounded ≠ 0 :=
                                fun h => (by assumption :
                                  BitVec.zeroExtend 64 (BitVec.ofNat 32
                                    (faces[cyc.faceId]'hFidLt).isUnbounded) ≠ 0#64)
                                  ((zext32_eq_zero_iff_d2 hFUnb32).mpr h)
                              exact fail6_iff_d2 fun hOk => by
                                rcases hOk.2.2.2.2.1 c.toNat hcLt with ⟨_, _, _, _, h0⟩
                                exact hunbNe0 ((h0 hori0).2 hflZ)
                          · ftactic =>
                              have hori0 : cyc.orient = 0 := by
                                have hne : cyc.orient ≠ 1 := fun h => (by assumption :
                                  BitVec.zeroExtend 64 (BitVec.ofNat 32 cyc.orient) ≠ 1#64)
                                  ((zext32_eq_one_iff_d2 hOri32).mpr h)
                                omega
                              have hflZ : (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 := by
                                assumption
                              have hunb0 := (zext32_eq_zero_iff_d2 hFUnb32).mp (by assumption)
                              refine ⟨rfl,
                                by rw [countOrient1_take_succ_ne cycles hcLt hori0, hCcwEq],
                                by omega,
                                by rw [countUnb_take_succ_z cycles hcLt hflZ, hUnbEq], by omega,
                                ⟨hFidLt, hOriLe1, hFUnbLe1,
                                  fun h1 => by dsimp only [cyc] at hori0; omega,
                                  fun _ => ⟨fun hnz => absurd hflZ hnz, fun _ => hunb0⟩⟩,
                                fun _ _ _ _ ho => by dsimp only [cyc] at hori0 ho; omega,
                                fun hpos => ?_⟩
                              rcases hPrevMax hpos with ⟨last, hl, hlt, hol, hpf, hmx⟩
                              refine ⟨last, hl, by omega, hol, hpf, fun k hk hkl ho => ?_⟩
                              by_cases hkeq : k = c.toNat
                              · subst hkeq; dsimp only [cyc] at hori0; omega
                              · exact hmx k hk (by omega) ho
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hcEnd : c.toNat = cycles.length := by omega
              rw [hcEnd, List.take_length] at hCcwEq
              have hCcw1 := bv64_add1_toNat_d2 (x := nCcw) (by omega)
              have hne : dcel2dCountOrient cycles 1 + 1 ≠ faces.length := fun h =>
                (by assumption : nCcw + 1#64 ≠ BitVec.ofNat 64 faces.length)
                  (BitVec.eq_of_toNat_eq (by rw [hCcw1, hCcwEq, hLenF64]; exact h))
              exact fail6_iff_d2 fun hOk => hne hOk.2.2.2.2.2.2.1
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hcEnd : c.toNat = cycles.length := by omega
              rw [hcEnd, List.take_length] at hUnbEq
              have h0 : dcel2dCountUnbCycles cycles = 0 := by
                have hn := congrArg BitVec.toNat (by assumption : nUnb = (0 : BitVec 64))
                rwa [hUnbEq, h0N] at hn
              exact fail6_iff_d2 fun hOk => by have := hOk.2.2.2.2.2.2.2; omega
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hcEnd : c.toNat = cycles.length := by omega
              rw [hcEnd, List.take_length] at hCcwEq hUnbEq
              have hCcw1 := bv64_add1_toNat_d2 (x := nCcw) (by omega)
              have hCcwTot : dcel2dCountOrient cycles 1 + 1 = faces.length := by
                have hn := congrArg BitVec.toNat
                  (by assumption : nCcw + 1#64 = BitVec.ofNat 64 faces.length)
                rwa [hCcw1, hCcwEq, hLenF64] at hn
              have hUnbPos : 0 < dcel2dCountUnbCycles cycles := Classical.byContradiction fun h0 =>
                (by assumption : nUnb ≠ (0 : BitVec 64))
                  (BitVec.eq_of_toNat_eq (by rw [hUnbEq, h0N]; omega))
              exact ⟨fun _ => ⟨hCyPos, hCyLe, hFPos, hFLe,
                fun k hk => hPrevE k hk (by omega),
                fun k1 k2 h1 h2 hlt => hPrevMono k1 k2 h1 h2 hlt (by omega),
                hCcwTot, hUnbPos⟩, fun _ => rfl⟩

#assert_std3 brep_dcel2d_check_face_cycles_wp

/-! ## 7. `brep_dcel2d_check_all_wp` (`11`) -/

public theorem brep_dcel2d_check_all_wp (Γ : Env)
    (hEuC : Γ.Has "brep_dcel2d_check_euler_components" brepDcel2DCheckEulerComponentsSpec)
    (hTwC : Γ.Has "brep_dcel2d_check_twins" brepDcel2DCheckTwinsSpec)
    (hCyC : Γ.Has "brep_dcel2d_check_cycles" brepDcel2DCheckCyclesSpec)
    (hOrC : Γ.Has "brep_dcel2d_check_cyclic_order" brepDcel2DCheckCyclicOrderSpec)
    (hMrC : Γ.Has "brep_dcel2d_check_coplanar_merge" brepDcel2DCheckCoplanarMergeSpec)
    (hFcC : Γ.Has "brep_dcel2d_check_face_cycles" brepDcel2DCheckFaceCyclesSpec) :
    ∀ xs m Q X, brepDcel2DCheckAllSpec xs m Q X →
      Func.wp Γ brep_dcel2d_check_all.body xs m Q X := by
  dsimp [brep_dcel2d_check_all]
  rintro ⟨euPtr, hesPtr, cycPtr, starsPtr, facesPtr, opBv, ⟨⟩⟩ m Q X
    ⟨eu, hes, cycles, stars, faces, hHeLen, hCyLen, hStLen, hFaLen,
     hEuAt, hArrH, hArrC, hArrS, hArrF, hQ⟩
  have hNv64 := hEuAt.1; have hNf64 := hEuAt.2.2.1; have hNc64 := hEuAt.2.2.2.2.1
  unfold Func.wp brep_dcel2d_check_all_body
  sym =>
    ftactic => apply wp_load64_d2 hEuAt.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_d2 hEuAt.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_d2 hEuAt.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_d2 hEuAt.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_d2 hEuAt.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hEuC
      dsimp only [vals, Arg.val, brepDcel2DCheckEulerComponentsSpec]
      refine ⟨eu, cycles, by rw [hCyLen], hEuAt, hArrC, ?_⟩
      intro r1 hr1 hiff1
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have hNot1 : ¬ Dcel2DEulerOk eu cycles := fun h =>
              (by assumption : r1 ≠ 1#64) (hiff1.mpr h)
            exact fail6_iff_d2 fun hOk => hNot1 hOk.1
        ftactic =>
          have hOk1 : Dcel2DEulerOk eu cycles := hiff1.mp (by assumption)
          apply wp_call_of_spec; apply hTwC
          dsimp only [vals, Arg.val, brepDcel2DCheckTwinsSpec]
          refine ⟨hes, by rw [hHeLen], hArrH, ?_⟩
          intro r2 hr2 hiff2
          sym =>
            fsteps_nogrp
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have hNot2 : ¬ Dcel2DTwinsOk hes eu.nVerts eu.nFaces := by
                  intro h; apply (by assumption : r2 ≠ 1#64); apply hiff2.mpr
                  rwa [bv64_ofNat_toNat_d2 hNv64, bv64_ofNat_toNat_d2 hNf64]
                exact fail6_iff_d2 fun hOk => hNot2 hOk.2.2.2.2.1
            ftactic =>
              have hOk2 : Dcel2DTwinsOk hes eu.nVerts eu.nFaces := by
                have h := hiff2.mp (by assumption)
                rwa [bv64_ofNat_toNat_d2 hNv64, bv64_ofNat_toNat_d2 hNf64] at h
              apply wp_call_of_spec; apply hCyC
              dsimp only [vals, Arg.val, brepDcel2DCheckCyclesSpec]
              refine ⟨hes, cycles, by rw [hHeLen], by rw [hCyLen], hArrH, hArrC, ?_⟩
              intro r3 hr3 hiff3
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hNot3 : ¬ Dcel2DCyclesOk hes cycles eu.nFaces eu.nComponents := by
                      intro h; apply (by assumption : r3 ≠ 1#64); apply hiff3.mpr
                      rwa [bv64_ofNat_toNat_d2 hNf64, bv64_ofNat_toNat_d2 hNc64]
                    exact fail6_iff_d2 fun hOk => hNot3 hOk.2.2.2.2.2.1
                ftactic =>
                  have hOk3 : Dcel2DCyclesOk hes cycles eu.nFaces eu.nComponents := by
                    have h := hiff3.mp (by assumption)
                    rwa [bv64_ofNat_toNat_d2 hNf64, bv64_ofNat_toNat_d2 hNc64] at h
                  apply wp_call_of_spec; apply hOrC
                  dsimp only [vals, Arg.val, brepDcel2DCheckCyclicOrderSpec]
                  refine ⟨hes, stars, by rw [hHeLen], by omega, hArrH, hArrS, ?_⟩
                  intro r4 hr4 hiff4
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hNot4 : ¬ Dcel2DCyclicOrderOk hes stars eu.nVerts := by
                          intro h; apply (by assumption : r4 ≠ 1#64); apply hiff4.mpr
                          rwa [bv64_ofNat_toNat_d2 hNv64]
                        exact fail6_iff_d2 fun hOk => hNot4 hOk.2.2.2.2.2.2.1
                    ftactic =>
                      have hOk4 : Dcel2DCyclicOrderOk hes stars eu.nVerts := by
                        have h := hiff4.mp (by assumption)
                        rwa [bv64_ofNat_toNat_d2 hNv64] at h
                      apply wp_call_of_spec; apply hMrC
                      dsimp only [vals, Arg.val, brepDcel2DCheckCoplanarMergeSpec]
                      refine ⟨faces, hes, by rw [hFaLen], by rw [hHeLen], hArrF, hArrH, ?_⟩
                      intro r5 hr5 hiff5
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hNot5 : ¬ Dcel2DCoplanarMergeOk faces hes opBv.toNat := fun h =>
                              (by assumption : r5 ≠ 1#64) (hiff5.mpr h)
                            exact fail6_iff_d2 fun hOk => hNot5 hOk.2.2.2.2.2.2.2.1
                        ftactic =>
                          have hOk5 : Dcel2DCoplanarMergeOk faces hes opBv.toNat :=
                            hiff5.mp (by assumption)
                          apply wp_call_of_spec; apply hFcC
                          dsimp only [vals, Arg.val, brepDcel2DCheckFaceCyclesSpec]
                          refine ⟨cycles, faces, by rw [hCyLen], by rw [hFaLen], hArrC, hArrF, ?_⟩
                          intro r6 hr6 hiff6
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have hNot6 : ¬ Dcel2DFaceCyclesOk cycles faces := fun h =>
                                  (by assumption : r6 ≠ 1#64) (hiff6.mpr h)
                                exact fail6_iff_d2 fun hOk => hNot6 hOk.2.2.2.2.2.2.2.2
                            · ftactic => exact Or.inl rfl
                            · ftactic =>
                                have hOk6 : Dcel2DFaceCyclesOk cycles faces :=
                                  hiff6.mp (by assumption)
                                exact ⟨fun _ => ⟨hOk1, hHeLen, hStLen, hFaLen,
                                  hOk2, hOk3, hOk4, hOk5, hOk6⟩, fun _ => rfl⟩

#assert_std3 brep_dcel2d_check_all_wp

/-! ## 8. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`brepDcel2DUnit`) -/

@[expose] public def brepDcel2DEnv : Env :=
  Env.ofTable brepDcel2DCertSpecs

public theorem brepDcel2DSegCert :
    SegCert [] brepDcel2DCert_fns brepDcel2DCertSpecs := by
  intro Γ _ hOwn
  have hAng : Γ.Has "brep_dcel2d_angle_lt" brepDcel2DAngleLtSpec :=
    hOwn.has (e := ⟨"brep_dcel2d_angle_lt", [i64, i64], [i64], brepDcel2DAngleLtSpec, false⟩)
      (by simp [brepDcel2DCertSpecs]) (by xfree)
  have hOne : Γ.Has "brep_dcel2d_check_one_cycle" brepDcel2DCheckOneCycleSpec :=
    hOwn.has (e := ⟨"brep_dcel2d_check_one_cycle", [i64, i64, i64], [i64],
      brepDcel2DCheckOneCycleSpec, false⟩)
      (by simp [brepDcel2DCertSpecs]) (by xfree)
  have hStar : Γ.Has "brep_dcel2d_check_vertex_star" brepDcel2DCheckVertexStarSpec :=
    hOwn.has (e := ⟨"brep_dcel2d_check_vertex_star", [i64, i64, i64, i64, i64, i64], [i64],
      brepDcel2DCheckVertexStarSpec, false⟩)
      (by simp [brepDcel2DCertSpecs]) (by xfree)
  have hTw : Γ.Has "brep_dcel2d_check_twins" brepDcel2DCheckTwinsSpec :=
    hOwn.has (e := ⟨"brep_dcel2d_check_twins", [i64, i64, i64, i64], [i64],
      brepDcel2DCheckTwinsSpec, false⟩)
      (by simp [brepDcel2DCertSpecs]) (by xfree)
  have hCy : Γ.Has "brep_dcel2d_check_cycles" brepDcel2DCheckCyclesSpec :=
    hOwn.has (e := ⟨"brep_dcel2d_check_cycles", [i64, i64, i64, i64, i64, i64], [i64],
      brepDcel2DCheckCyclesSpec, false⟩)
      (by simp [brepDcel2DCertSpecs]) (by xfree)
  have hOr : Γ.Has "brep_dcel2d_check_cyclic_order" brepDcel2DCheckCyclicOrderSpec :=
    hOwn.has (e := ⟨"brep_dcel2d_check_cyclic_order", [i64, i64, i64, i64], [i64],
      brepDcel2DCheckCyclicOrderSpec, false⟩)
      (by simp [brepDcel2DCertSpecs]) (by xfree)
  have hEu : Γ.Has "brep_dcel2d_check_euler_components" brepDcel2DCheckEulerComponentsSpec :=
    hOwn.has (e := ⟨"brep_dcel2d_check_euler_components", [i64, i64, i64], [i64],
      brepDcel2DCheckEulerComponentsSpec, false⟩)
      (by simp [brepDcel2DCertSpecs]) (by xfree)
  have hSm : Γ.Has "brep_dcel2d_check_merge_seams" brepDcel2DCheckMergeSeamsSpec :=
    hOwn.has (e := ⟨"brep_dcel2d_check_merge_seams", [i64, i64, i64, i64], [i64],
      brepDcel2DCheckMergeSeamsSpec, false⟩)
      (by simp [brepDcel2DCertSpecs]) (by xfree)
  have hMr : Γ.Has "brep_dcel2d_check_coplanar_merge" brepDcel2DCheckCoplanarMergeSpec :=
    hOwn.has (e := ⟨"brep_dcel2d_check_coplanar_merge", [i64, i64, i64, i64, i64], [i64],
      brepDcel2DCheckCoplanarMergeSpec, false⟩)
      (by simp [brepDcel2DCertSpecs]) (by xfree)
  have hFc : Γ.Has "brep_dcel2d_check_face_cycles" brepDcel2DCheckFaceCyclesSpec :=
    hOwn.has (e := ⟨"brep_dcel2d_check_face_cycles", [i64, i64, i64, i64], [i64],
      brepDcel2DCheckFaceCyclesSpec, false⟩)
      (by simp [brepDcel2DCertSpecs]) (by xfree)
  simp only [TableImpl, brepDcel2DCert_fns, brepDcel2DCertSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_dcel2d_angle_lt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_dcel2d_check_one_cycle_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_dcel2d_check_vertex_star_wp Γ hAng⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_dcel2d_check_twins_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_dcel2d_check_cycles_wp Γ hOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_dcel2d_check_cyclic_order_wp Γ hStar⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_dcel2d_check_euler_components_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_dcel2d_check_merge_seams_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_dcel2d_check_coplanar_merge_wp Γ hSm⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_dcel2d_check_face_cycles_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_dcel2d_check_all_wp Γ hEu hTw hCy hOr hMr hFc⟩,
    trivial⟩

public theorem brepDcel2DCertMod_checkAcyclic : brepDcel2DCertMod.checkAcyclic = true := by
  decide +kernel

public theorem brepDcel2DCert_allFns_wf : AllFns Fn.Wf brepDcel2DCertMod.fns := by
  simp only [AllFns, brepDcel2DCertMod, brepDcel2DCert_fns]
  exact ⟨brep_dcel2d_angle_lt_wf, brep_dcel2d_check_one_cycle_wf,
    brep_dcel2d_check_vertex_star_wf, brep_dcel2d_check_twins_wf,
    brep_dcel2d_check_cycles_wf, brep_dcel2d_check_cyclic_order_wf,
    brep_dcel2d_check_euler_components_wf, brep_dcel2d_check_merge_seams_wf,
    brep_dcel2d_check_coplanar_merge_wf, brep_dcel2d_check_face_cycles_wf,
    brep_dcel2d_check_all_wf, trivial⟩

public theorem brepDcel2DCertSpecs_sigs :
    brepDcel2DCertSpecs.map SpecEntry.sig = brepDcel2DCertMod.fns.map Fn.sig := by
  rfl

public theorem brepDcel2DCertMod_ok :
    ModuleOk brepDcel2DEnv brepDcel2DCertMod :=
  ModuleOk.ofCanonicalSigs brepDcel2DCertMod_checkAcyclic brepDcel2DCert_allFns_wf
    brepDcel2DCertSpecs_sigs fun Γ hSat => brepDcel2DSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepDcel2DUnit : QbeUnit :=
  ⟨brepDcel2DCertMod, brepDcel2DEnv, brepDcel2DCertMod_ok⟩

#assert_std3 brepDcel2DEnv
#assert_std3 brepDcel2DSegCert
#assert_std3 brepDcel2DCertMod_checkAcyclic
#assert_std3 brepDcel2DCert_allFns_wf
#assert_std3 brepDcel2DCertSpecs_sigs
#assert_std3 brepDcel2DCertMod_ok
#assert_std3 brepDcel2DUnit

end LeanQbe.T.Examples.BRep.Proofs
