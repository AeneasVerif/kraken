/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.UvArrange
public import LeanQbe.T.Examples.BRep.Spec.UvArrange
import LeanQbe.T.Examples.BRep.Proofs.UvArrangeMath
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2 WP Proofs — Stage 2a Core UV Arrangement Primitives (`1`–`4`)
  (`BRep/Proofs/UvArrangeCoreWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`framecalc.check`, `framecalc.foldPk`, `<= std3`, `0 sorry`,
`0 bv_decide`, `0 native_decide`, `#assert_std3` on every public theorem) WP proofs for the first
`4` pure-GPR dual-arch Stage-2a UV arrangement functions in `BRep/Src/UvArrange.lean`:
1. `brep_key_widen_sat_wp`: finite-key clamping (`[KEY_NEG_DBL_MAX, KEY_POS_DBL_MAX]`) &
   `0x7FFFFFFFFFFFFFFF`-skip outward ULP widening.
2. `brep_ivbox3_widen_ulp_wp`: aliasing-safe `BrepIvBox3` outward ULP expansion preserving
   `IvBox3Keys.Wf` (`keyIsFinite` + order).
3. `brep_i64_mul_eq_i128_wp`: exact 128-bit signed product equality over ALL `i64` (incl.
   `INT64_MIN`).
4. `brep_uv_dcel_check_twins_wp`: exact `↔` DCEL twin-involution, non-empty, non-self-loop,
   matching `POLE` & `LINE` flags, cycle-consistency validator.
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
open LeanQbe.T.Examples.BRep.Src.UvArrange
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private BitVec & Separation-Logic Load/Store Helpers -/

private theorem bv32_zext64_toNat_uv (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_zext64_eq_iff {a : Nat} (ha : a < 2 ^ 32) (b : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_uv _ ha] at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [bv32_zext64_toNat_uv _ ha]; exact h

private theorem bv32_zext64_eq_zext64_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) ↔
      a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_uv _ ha, bv32_zext64_toNat_uv _ hb] at this
    exact this
  · intro h; subst h; rfl

private theorem wp_load32_uv {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_uv {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem bv64_or_eq_zero_iff (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun v => v.getLsbD i) h
      simp [BitVec.getLsbD_or] at this ⊢; exact this.1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun v => v.getLsbD i) h
      simp [BitVec.getLsbD_or] at this ⊢; exact this.2
  · rintro ⟨rfl, rfl⟩; decide

private theorem umul128_hi_lo_uv (x y : BitVec 64) :
    (BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64)).toNat * 2 ^ 64 + (x * y).toNat =
      x.toNat * y.toNat := by
  have hlt : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := by
    have hx := x.isLt; have hy := y.isLt
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt hx hy)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_mul, Nat.mul_comm _ (2 ^ 64)]
  exact Nat.div_add_mod (x.toNat * y.toNat) (2 ^ 64)

private theorem array64_six_eq_uv (p w0 w1 w2 w3 w4 w5 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5) := by
  simp only [array64, sep_emp]; sep_perm!

private theorem ivBox3OrderSlot_store {p : BitVec 64} (b : IvBox3OrderKeys)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (IvBox3OrderSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p b.xmin_k
    let m2 := storeMem m1 i64 (p + 8#64) b.xmax_k
    let m3 := storeMem m2 i64 (p + 16#64) b.ymin_k
    let m4 := storeMem m3 i64 (p + 24#64) b.ymax_k
    let m5 := storeMem m4 i64 (p + 32#64) b.zmin_k
    let m6 := storeMem m5 i64 (p + 40#64) b.zmax_k
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    (IvBox3OrderAt p b ⋆ R) m6 := by
  obtain ⟨ma, mb, hu, hd, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5], _, harr =>
    rw [array64_six_eq_uv] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hu, hd, harr, hmb⟩
    obtain ⟨hok0, hm1⟩ := store_cell64 b.xmin_k (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨hok1, hm2⟩ := store_cell64 b.xmax_k (fperm% hm1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨hok2, hm3⟩ := store_cell64 b.ymin_k (fperm% hm2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨hok3, hm4⟩ := store_cell64 b.ymax_k (fperm% hm3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    obtain ⟨hok4, hm5⟩ := store_cell64 b.zmin_k (fperm% hm4 : (cell64 (p + 32#64) w4 ⋆ _) _)
    obtain ⟨hok5, hm6⟩ := store_cell64 b.zmax_k (fperm% hm5 : (cell64 (p + 40#64) w5 ⋆ _) _)
    refine ⟨hok0, hok1, hok2, hok3, hok4, hok5, ?_⟩
    fsep_apply [← array64_six_eq_uv p b.xmin_k b.xmax_k b.ymin_k b.ymax_k b.zmin_k b.zmax_k] at hm6
    exact fperm% [IvBox3OrderAt] hm6

private theorem uvHalfEdgeArrayAt_split {p : BitVec 64} :
    ∀ (hes : List UvHalfEdgeModel) (i : Nat) (hi : i < hes.length),
      UvHalfEdgeArrayAt p hes =
        (UvHalfEdgeAt (p + BitVec.ofNat 64 (32 * i)) (hes[i]'hi) ⋆
         (UvHalfEdgeArrayAt p (hes.take i) ⋆
          UvHalfEdgeArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (hes.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | h :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, UvHalfEdgeArrayAt]
      change (UvHalfEdgeAt p h ⋆ UvHalfEdgeArrayAt (p + 32#64) rest) m =
        (UvHalfEdgeAt p h ⋆ (emp ⋆ UvHalfEdgeArrayAt (p + 32#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | h :: rest, i + 1, hi => by
      have ih := uvHalfEdgeArrayAt_split (p := p + 32#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 32#64 + BitVec.ofNat 64 (32 * i) = p + BitVec.ofNat 64 (32 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; wnf_omega
      have h2 : p + 32#64 + BitVec.ofNat 64 (32 * (i + 1)) =
          p + BitVec.ofNat 64 (32 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; wnf_omega
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (UvHalfEdgeAt p h ⋆ UvHalfEdgeArrayAt (p + 32#64) rest) m =
        (UvHalfEdgeAt (p + BitVec.ofNat 64 (32 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((UvHalfEdgeAt p h ⋆ UvHalfEdgeArrayAt (p + 32#64) (rest.take i)) ⋆
          UvHalfEdgeArrayAt (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]; sep_perm!

private theorem uvHalfEdgeArrayAt_loads {p : BitVec 64} {hes : List UvHalfEdgeModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (UvHalfEdgeArrayAt p hes ⋆ R) m) (k : BitVec 64) (hk : k.toNat < hes.length) :
    let h := hes[k.toNat]'hk
    let q := p + k * (32 : BitVec 64)
    h.vFrom < 2 ^ 32 ∧ h.vTo < 2 ^ 32 ∧ h.twin < 2 ^ 32 ∧ h.next < 2 ^ 32 ∧
    h.prev < 2 ^ 32 ∧ h.loopId < 2 ^ 32 ∧ h.polyHandle < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 h.vFrom) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 h.vTo) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 h.twin) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 h.next) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 h.prev) ∧
    loadVal m i32 (q + 20#64) = some (BitVec.ofNat 32 h.loopId) ∧
    loadVal m i32 (q + 24#64) = some h.flags ∧
    loadVal m i32 (q + 28#64) = some (BitVec.ofNat 32 h.polyHandle) := by
  dsimp only
  have hptr : p + k * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * k.toNat) := by
    congr 1; wnf_omega
  rw [hptr]
  let q := p + BitVec.ofNat 64 (32 * k.toNat)
  have hsp := uvHalfEdgeArrayAt_split (p := p) hes k.toNat hk
  have hm1 : (UvHalfEdgeAt q (hes[k.toNat]'hk) ⋆
      (UvHalfEdgeArrayAt p (hes.take k.toNat) ⋆
       UvHalfEdgeArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (hes.drop (k.toNat + 1)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
  rcases sep_iff.mp hm1 with ⟨mE, mR, hd, hu, ⟨h0, h1, h2, h3, h4, h5, h6, hArr⟩, hmR⟩
  have harr : (array (t := i32) q
      [ BitVec.ofNat 32 (hes[k.toNat]'hk).vFrom, BitVec.ofNat 32 (hes[k.toNat]'hk).vTo
      , BitVec.ofNat 32 (hes[k.toNat]'hk).twin, BitVec.ofNat 32 (hes[k.toNat]'hk).next
      , BitVec.ofNat 32 (hes[k.toNat]'hk).prev, BitVec.ofNat 32 (hes[k.toNat]'hk).loopId
      , (hes[k.toNat]'hk).flags, BitVec.ofNat 32 (hes[k.toNat]'hk).polyHandle ] ⋆
      (UvHalfEdgeArrayAt p (hes.take k.toNat) ⋆
       UvHalfEdgeArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (hes.drop (k.toNat + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨mE, mR, hd, hu, hArr, hmR⟩
  refine ⟨h0, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 0) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 1) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 2) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 3) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 4) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 5) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 6) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 7) (by decide) (by simp) harr

/-! ## 1. `brep_key_widen_sat_wp` (`1`) -/

private theorem wp_join1_pure_uv {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

public theorem brep_key_widen_sat_wp (Γ : Env) :
    ∀ xs m Q X, brepKeyWidenSatSpec xs m Q X →
      Func.wp Γ brep_key_widen_sat.body xs m Q X := by
  dsimp [brep_key_widen_sat]
  rintro ⟨k, d, isUpper, ⟨⟩⟩ m Q X hQ
  dsimp only [brepKeyWidenSatSpec] at hQ
  unfold Func.wp brep_key_widen_sat_body
  sym =>
    fsteps_nogrp
    · -- `is_upper == 0`: `k <= lo_lim`
      tactic =>
        have h0 : isUpper = 0#64 := by assumption
        have hle : k ≤ keyNegDblMax := BitVec.le_def.mpr (by assumption)
        have hdb : decide (isUpper ≠ 0#64) = false := by simp [h0]
        rw [hdb] at hQ
        simp only [keyWidenSat, keySubSat, hle, ↓reduceIte, Bool.false_eq_true] at hQ
        exact hQ
    · -- `is_upper == 0`: `k > lo_lim`
      ftactic =>
        have h0 : isUpper = 0#64 := by assumption
        have hgt : ¬ k ≤ keyNegDblMax := fun h =>
          (by assumption : ¬ k.toNat ≤ (0x0010000000000000 : BitVec 64).toNat) (BitVec.le_def.mp h)
        let res0 : BitVec 64 := if d < k - keyNegDblMax then k - d else keyNegDblMax
        refine wp_join1_pure_uv res0 ?_ ?_; rotate_left
      · ftactic => intro Jres hJres
        fsteps
        · tactic =>
            have hlt : d < k - keyNegDblMax := BitVec.lt_def.mpr (by
              have h1 : d.toNat < (k - 0x0010000000000000#64).toNat := by
                rw [BitVec.toNat_sub]; exact hc
              exact h1)
            have heq : res0 = k - d := ite_eq_left hlt
            rw [heq] at hJres; exact hJres
        · tactic =>
            have hnlt : ¬ d < k - keyNegDblMax := fun h =>
              (by assumption : ¬ d.toNat < (2 ^ 64 - (0x0010000000000000 : BitVec 64).toNat +
                k.toNat) % 2 ^ 64)
                (by have := BitVec.lt_def.mp h; rw [BitVec.toNat_sub] at this; exact this)
            have heq : res0 = keyNegDblMax := ite_eq_right hnlt
            rw [heq] at hJres; exact hJres
      ftactic =>
        intro _
        have hdb : decide (isUpper ≠ 0#64) = false := by simp [h0]
        rw [hdb] at hQ
        simp only [keyWidenSat, keySubSat, hgt, ↓reduceIte, Bool.false_eq_true] at hQ
      fsteps
      · tactic =>
          have hkz : keyPosZero ≤ k := BitVec.le_def.mpr (by assumption)
          have hrz : res0 < keyPosZero := BitVec.lt_def.mpr (by assumption)
          have hrgt : keyNegDblMax < res0 := BitVec.lt_def.mpr (by assumption)
          simpa [res0, hkz, hrz, hrgt] using hQ
      · tactic =>
          have hkz : keyPosZero ≤ k := BitVec.le_def.mpr (by assumption)
          have hrz : res0 < keyPosZero := BitVec.lt_def.mpr (by assumption)
          have hrle : ¬ keyNegDblMax < res0 := fun h =>
            (by assumption : ¬ (0x0010000000000000 : BitVec 64).toNat < res0.toNat)
              (BitVec.lt_def.mp h)
          have hrEq : res0 = keyNegDblMax := by
            have hge : keyNegDblMax.toNat ≤ res0.toNat := by
              dsimp only [res0]; split
              · rename_i hlt; rw [BitVec.lt_def] at hlt
                have hkgt : keyNegDblMax.toNat < k.toNat := by
                  have := mt BitVec.le_def.mpr hgt; omega
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))] at hlt
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]; omega
              · exact Nat.le_refl _
            have hle := mt BitVec.lt_def.mpr hrle
            exact BitVec.eq_of_toNat_eq (by omega)
          simpa [res0, hkz, hrz, hrle, hrEq] using hQ
      · tactic =>
          have hnc : ¬ (keyPosZero ≤ k ∧ res0 < keyPosZero) := fun h =>
            (by assumption : ¬ res0.toNat < (0x8000000000000000 : BitVec 64).toNat)
              (BitVec.lt_def.mp h.2)
          simpa [res0, hnc] using hQ
      · tactic =>
          have hnc : ¬ (keyPosZero ≤ k ∧ res0 < keyPosZero) := fun h =>
            (by assumption : ¬ (0x8000000000000000 : BitVec 64).toNat ≤ k.toNat)
              (BitVec.le_def.mp h.1)
          simpa [res0, hnc] using hQ
    · -- `is_upper != 0`: `k >= hi_lim`
      tactic =>
        have hne : isUpper ≠ 0#64 := by assumption
        have hge : keyPosDblMax ≤ k := BitVec.le_def.mpr (by assumption)
        have hdb : decide (isUpper ≠ 0#64) = true := by simp [hne]
        rw [hdb] at hQ
        simp only [keyWidenSat, keyAddSat, hge, ↓reduceIte] at hQ
        exact hQ
    · -- `is_upper != 0`: `k < hi_lim`
      ftactic =>
        have hne : isUpper ≠ 0#64 := by assumption
        have hlt : ¬ keyPosDblMax ≤ k := fun h =>
          (by assumption : ¬ (0xFFEFFFFFFFFFFFFF : BitVec 64).toNat ≤ k.toNat) (BitVec.le_def.mp h)
        obtain ⟨res0, hres0⟩ : ∃ r : BitVec 64,
            r = (if d < keyPosDblMax - k then k + d else keyPosDblMax) := ⟨_, rfl⟩
        refine wp_join1_pure_uv res0 ?_ ?_; rotate_left
      · ftactic => intro Jres hJres
        fsteps
        · tactic =>
            have hdl : d < keyPosDblMax - k := BitVec.lt_def.mpr (by
              have h1 : d.toNat < (0xFFEFFFFFFFFFFFFF#64 - k).toNat := by
                rw [BitVec.toNat_sub]; exact hc
              exact h1)
            have heq : res0 = k + d := hres0.trans (ite_eq_left hdl)
            rw [heq] at hJres; exact hJres
        · tactic =>
            have hndl : ¬ d < keyPosDblMax - k := fun h =>
              (by assumption : ¬ d.toNat < (2 ^ 64 - k.toNat +
                (0xFFEFFFFFFFFFFFFF : BitVec 64).toNat) % 2 ^ 64)
                (by have := BitVec.lt_def.mp h; rw [BitVec.toNat_sub] at this; exact this)
            have heq : res0 = keyPosDblMax := hres0.trans (ite_eq_right hndl)
            rw [heq] at hJres; exact hJres
      ftactic =>
        intro _
        have hdb : decide (isUpper ≠ 0#64) = true := by simp [hne]
        rw [hdb] at hQ
        simp only [keyWidenSat, keyAddSat, hlt, ↓reduceIte] at hQ
      fsteps
      · tactic =>
          have hkn : k ≤ keyNegMin := BitVec.le_def.mpr (by assumption)
          have hrn : keyNegZero ≤ res0 := BitVec.le_def.mpr (by assumption)
          have hrlt : res0 < keyPosDblMax := BitVec.lt_def.mpr (by assumption)
          rw [← hres0] at hQ; simpa [hkn, hrn, hrlt] using hQ
      · tactic =>
          have hkn : k ≤ keyNegMin := BitVec.le_def.mpr (by assumption)
          have hrn : keyNegZero ≤ res0 := BitVec.le_def.mpr (by assumption)
          have hrge : ¬ res0 < keyPosDblMax := fun h =>
            (by assumption : ¬ res0.toNat < (0xFFEFFFFFFFFFFFFF : BitVec 64).toNat)
              (BitVec.lt_def.mp h)
          have hrEq : res0 = keyPosDblMax := by
            have hle : res0.toNat ≤ keyPosDblMax.toNat := by
              rw [hres0]; split
              · rename_i hdl; rw [BitVec.lt_def] at hdl
                have hklt : k.toNat < keyPosDblMax.toNat := by
                  have := mt BitVec.le_def.mpr hlt; omega
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))] at hdl
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
                  have hhiN : keyPosDblMax.toNat = 0xFFEFFFFFFFFFFFFF := rfl; omega)]
                omega
              · exact Nat.le_refl _
            have hge' := mt BitVec.lt_def.mpr hrge
            exact BitVec.eq_of_toNat_eq (by omega)
          rw [← hres0] at hQ; simpa [hkn, hrn, hrge, hrEq] using hQ
      · tactic =>
          have hnc : ¬ (k ≤ keyNegMin ∧ keyNegZero ≤ res0) := fun h =>
            (by assumption : ¬ (0x7FFFFFFFFFFFFFFF : BitVec 64).toNat ≤ res0.toNat)
              (BitVec.le_def.mp h.2)
          rw [← hres0] at hQ; simpa [hnc] using hQ
      · tactic =>
          have hnc : ¬ (k ≤ keyNegMin ∧ keyNegZero ≤ res0) := fun h =>
            (by assumption : ¬ k.toNat ≤ (0x7FFFFFFFFFFFFFFE : BitVec 64).toNat)
              (BitVec.le_def.mp h.1)
          rw [← hres0] at hQ; simpa [hnc] using hQ

#assert_std3 brep_key_widen_sat_wp

/-! ## 2. `brep_ivbox3_widen_ulp_wp` (`2`) -/

public theorem brep_ivbox3_widen_ulp_wp (Γ : Env)
    (hWid : Γ.Has "brep_key_widen_sat" brepKeyWidenSatSpec) :
    ∀ xs m Q X, brepIvBox3WidenUlpSpec xs m Q X →
      Func.wp Γ brep_ivbox3_widen_ulp.body xs m Q X := by
  dsimp [brep_ivbox3_widen_ulp]
  rintro ⟨dstPtr, srcPtr, delta, ⟨⟩⟩ m Q X
    ⟨b, R, hx0, hx1, hy0, hy1, hz0, hz1, hmSlot, hQ⟩
  let b' := b.widenUlp delta
  obtain ⟨hok0, hok1, hok2, hok3, hok4, hok5, hmB'⟩ := ivBox3OrderSlot_store b' hmSlot
  unfold Func.wp brep_ivbox3_widen_ulp_body
  fsteps_straight
  apply wp_load64_uv hx0; fsteps_straight
  apply wp_call_of_spec; apply hWid; dsimp only [vals, Arg.val, brepKeyWidenSatSpec]
  apply wp_load64_uv hx1; fsteps_straight
  apply wp_call_of_spec; apply hWid; dsimp only [vals, Arg.val, brepKeyWidenSatSpec]
  apply wp_load64_uv hy0; fsteps_straight
  apply wp_call_of_spec; apply hWid; dsimp only [vals, Arg.val, brepKeyWidenSatSpec]
  apply wp_load64_uv hy1; fsteps_straight
  apply wp_call_of_spec; apply hWid; dsimp only [vals, Arg.val, brepKeyWidenSatSpec]
  apply wp_load64_uv hz0; fsteps_straight
  apply wp_call_of_spec; apply hWid; dsimp only [vals, Arg.val, brepKeyWidenSatSpec]
  apply wp_load64_uv hz1; fsteps_straight
  apply wp_call_of_spec; apply hWid; dsimp only [vals, Arg.val, brepKeyWidenSatSpec]
  fsteps_straight
  have hwf : ∀ k, keyWidenSat k delta (decide (0#64 ≠ 0#64)) = keySubSat k delta := fun k => by
    unfold keyWidenSat; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte]
  have hwt : ∀ k, keyWidenSat k delta (decide (1#64 ≠ 0#64)) = keyAddSat k delta := fun k => by
    unfold keyWidenSat; simp only [show decide (1#64 ≠ 0#64) = true by decide, ↓reduceIte]
  change storeOk m i64 dstPtr ∧ _
  rw [show (0 : BitVec 64) = 0#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl,
    hwf, hwt, hwf, hwt, hwf, hwt]
  exact ⟨hok0, hok1, hok2, hok3, hok4, hok5,
    hQ _ (fun hf => ivBox3OrderKeys_widenUlp_allFinite hf delta)
      (fun hf => ivBox3OrderKeys_widenUlp_subBox hf delta)
      (fun hf ho => ivBox3OrderKeys_widenUlp_ordered hf ho delta)
      (fun hwf => ivBox3OrderKeys_widenUlp_wf hwf delta)
      (fun hf kx ky kz hc => ivBox3OrderKeys_widenUlp_containsKey hf hc delta)
      hmB'⟩

#assert_std3 brep_ivbox3_widen_ulp_wp

/-! ## 3. `brep_i64_mul_eq_i128_wp` (`3`) -/

public theorem brep_i64_mul_eq_i128_wp (Γ : Env) :
    ∀ xs m Q X, brepI64MulEqI128Spec xs m Q X →
      Func.wp Γ brep_i64_mul_eq_i128.body xs m Q X := by
  dsimp [brep_i64_mul_eq_i128]
  rintro ⟨a, b, c, d, ⟨⟩⟩ m Q X hQ
  have haS := bv64_branchless_abs_spec a; have hbS := bv64_branchless_abs_spec b
  have hcS := bv64_branchless_abs_spec c; have hdS := bv64_branchless_abs_spec d
  have hiff := int_mul_eq_iff_natAbs_sign a.toInt b.toInt c.toInt d.toInt
    (a >>> 63#64) (b >>> 63#64) (c >>> 63#64) (d >>> 63#64)
    ⟨haS.1, haS.2.1⟩ ⟨hbS.1, hbS.2.1⟩ ⟨hcS.1, hcS.2.1⟩ ⟨hdS.1, hdS.2.1⟩
  let aa := (a ^^^ (0#64 - (a >>> 63#64))) - (0#64 - (a >>> 63#64))
  let ab := (b ^^^ (0#64 - (b >>> 63#64))) - (0#64 - (b >>> 63#64))
  let ac := (c ^^^ (0#64 - (c >>> 63#64))) - (0#64 - (c >>> 63#64))
  let ad := (d ^^^ (0#64 - (d >>> 63#64))) - (0#64 - (d >>> 63#64))
  have hp1 := umul128_hi_lo_uv aa ab; have hp2 := umul128_hi_lo_uv ac ad
  have hFail : (a.toInt * b.toInt ≠ c.toInt * d.toInt) → Q (0#64, ()) m := fun hne =>
    hQ 0#64 (Or.inl rfl) ⟨fun hc => absurd hc (by decide), fun hm => absurd hm hne⟩
  have hOk : (a.toInt * b.toInt = c.toInt * d.toInt) → Q (1#64, ()) m := fun heq =>
    hQ 1#64 (Or.inr rfl) ⟨fun _ => heq, fun _ => rfl⟩
  unfold Func.wp brep_i64_mul_eq_i128_body
  fguard_split hneLo, heqLo =>
    exact hFail fun hmul => by
      have hmag := (hiff.mp hmul).1
      rw [← haS.2.2, ← hbS.2.2, ← hcS.2.2, ← hdS.2.2] at hmag
      exact hneLo (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_mul, BitVec.toNat_mul]; exact congrArg (· % 2 ^ 64) hmag))
  fguard_split hneHi, heqHi =>
    exact hFail fun hmul => by
      have hmag := (hiff.mp hmul).1
      rw [← haS.2.2, ← hbS.2.2, ← hcS.2.2, ← hdS.2.2] at hmag
      exact hneHi (congrArg (fun z => BitVec.ofNat 64 (z / 2 ^ 64)) hmag)
  change aa * ab = ac * ad at heqLo
  change BitVec.ofNat 64 (aa.toNat * ab.toNat / 2 ^ 64) =
      BitVec.ofNat 64 (ac.toNat * ad.toNat / 2 ^ 64) at heqHi
  have hmag : a.toInt.natAbs * b.toInt.natAbs = c.toInt.natAbs * d.toInt.natAbs := by
    rw [← haS.2.2, ← hbS.2.2, ← hcS.2.2, ← hdS.2.2, ← hp1, ← hp2, heqLo, heqHi]
  fguard_split hzOr, hnzOr =>
    change (aa * ab) ||| BitVec.ofNat 64 (aa.toNat * ab.toNat / 2 ^ 64) = 0#64 at hzOr
    obtain ⟨hzLo, hzHi⟩ := (bv64_or_eq_zero_iff _ _).mp hzOr
    have hz1 : a.toInt.natAbs * b.toInt.natAbs = 0 := by
      rw [← haS.2.2, ← hbS.2.2, ← hp1, hzLo, hzHi]; rfl
    exact hOk (hiff.mpr ⟨hmag, Or.inl hz1⟩)
  fguard_split heqS, hneS => exact hOk (hiff.mpr ⟨hmag, Or.inr heqS⟩)
  fsteps_straight
  change (aa * ab) ||| BitVec.ofNat 64 (aa.toNat * ab.toNat / 2 ^ 64) ≠ 0#64 at hnzOr
  exact hFail fun hmul => by
    rcases (hiff.mp hmul).2 with hz | heqS
    · rw [← haS.2.2, ← hbS.2.2, ← hp1] at hz
      apply hnzOr; rw [bv64_or_eq_zero_iff]
      exact ⟨BitVec.eq_of_toNat_eq (by change (aa * ab).toNat = 0; omega),
        BitVec.eq_of_toNat_eq
          (by change (BitVec.ofNat 64 (aa.toNat * ab.toNat / 2 ^ 64)).toNat = 0; omega)⟩
    · exact hneS heqS

#assert_std3 brep_i64_mul_eq_i128_wp

/-! ## 4. `brep_uv_dcel_check_twins_wp` (`4`) -/

private def DcelEdgeOk (hes : List UvHalfEdgeModel) (nVerts nLoops j : Nat)
    (hjL : j < hes.length) : Prop :=
  let h := hes[j]'hjL
  h.vFrom < nVerts ∧ h.vTo < nVerts ∧ h.vFrom ≠ h.vTo ∧ h.loopId < nLoops ∧
  h.isActive ∧
  ∃ (htw : h.twin < hes.length) (hnx : h.next < hes.length) (hpr : h.prev < hes.length),
    let tw := hes[h.twin]'htw
    let nx := hes[h.next]'hnx
    let pr := hes[h.prev]'hpr
    h.twin ≠ j ∧ tw.twin = j ∧ tw.vFrom = h.vTo ∧ tw.vTo = h.vFrom ∧
    (tw.flags &&& uvHePoleFlag) = (h.flags &&& uvHePoleFlag) ∧
    (tw.flags &&& uvHeLineFlag) = (h.flags &&& uvHeLineFlag) ∧
    h.next ≠ j ∧ h.prev ≠ j ∧ nx.prev = j ∧ pr.next = j ∧
    nx.loopId = h.loopId ∧ pr.loopId = h.loopId ∧ nx.vFrom = h.vTo

public theorem brep_uv_dcel_check_twins_wp (Γ : Env) :
    ∀ xs m Q X, brepUvDcelCheckTwinsSpec xs m Q X →
      Func.wp Γ brep_uv_dcel_check_twins.body xs m Q X := by
  dsimp [brep_uv_dcel_check_twins]
  rintro ⟨hesPtr, nHe, nVerts, nLoops, ⟨⟩⟩ m Q X ⟨hes, R, hLen, hLen56, hm, hQ⟩
  have hFail : (¬ DcelTwinsValid hes nVerts.toNat nLoops.toNat) → Q (6#64, ()) m := fun hnv =>
    hQ 6#64 (Or.inr rfl) ⟨fun h => absurd h (by decide), fun h => absurd h hnv⟩
  have hcMax : (0x0FFFFFFF#64 : BitVec 64).toNat = 0x0FFFFFFF := rfl
  unfold Func.wp brep_uv_dcel_check_twins_body
  fguard_split h0, hne0 =>
    exact hFail fun hV => by
      have := hV.1; have hz : hes.length = 0 := by rw [hLen, h0]; rfl
      omega
  fguard_split hgtHe, hleHe =>
    exact hFail fun hV => by have := hV.2.1; omega
  fguard_split hgtV, hleV =>
    exact hFail fun hV => by have := hV.2.2.1; omega
  fguard_split hgtL, hleL =>
    exact hFail fun hV => by have := hV.2.2.2.1; omega
  have hHePos : 0 < hes.length := by
    have : nHe.toNat ≠ 0 := fun h0 => hne0 (BitVec.eq_of_toNat_eq h0); omega
  have hHeLe : hes.length ≤ 0x0FFFFFFF := by omega
  have hVLe : nVerts.toNat ≤ 0x0FFFFFFF := by omega
  have hLLe : nLoops.toNat ≤ 0x0FFFFFFF := by omega
  fsteps_straight
  floop_inv
    (inv := fun (e, ()) ml =>
      ml = m ∧ e.toNat ≤ hes.length ∧
      ∀ (j : Nat) (hj : j < e.toNat) (hjL : j < hes.length),
        DcelEdgeOk hes nVerts.toNat nLoops.toNat j hjL)
    (μ := fun (e, ()) => hes.length - e.toNat)
  · fjump
    exact ⟨rfl, Nat.zero_le _, fun j hj _ => by change j < 0 at hj; omega⟩
  · rename_i ih heLe hOkCur
    fguard_split hltHe, hgeHe =>
      have heLt : e.toNat < hes.length := by omega
      rcases uvHalfEdgeArrayAt_loads hm e heLt with
        ⟨hVf32, hVt32, hTw32, hNx32, hPr32, hLp32, _,
         hLdVf, hLdVt, hLdTw, hLdNx, hLdPr, hLdLp, hLdFl, _⟩
      let h := hes[e.toNat]'heLt
      apply wp_load32_uv hLdVf; fsteps_straight
      apply wp_load32_uv hLdVt; fsteps_straight
      apply wp_load32_uv hLdTw; fsteps_straight
      apply wp_load32_uv hLdNx; fsteps_straight
      apply wp_load32_uv hLdPr; fsteps_straight
      apply wp_load32_uv hLdLp; fsteps_straight
      apply wp_load32_uv hLdFl; fsteps_straight
      fguard_split hgeVf, hltVf =>
        rw [bv32_zext64_toNat_uv _ hVf32] at hgeVf
        exact hFail fun hV => by have := (hV.2.2.2.2 e.toNat heLt).1; omega
      fguard_split hgeVt, hltVt =>
        rw [bv32_zext64_toNat_uv _ hVt32] at hgeVt
        exact hFail fun hV => by have := (hV.2.2.2.2 e.toNat heLt).2.1; omega
      fguard_split heqVfVt, hneVfVt =>
        exact hFail fun hV =>
          (hV.2.2.2.2 e.toNat heLt).2.2.1 ((bv32_zext64_eq_zext64_iff hVf32 hVt32).mp heqVfVt)
      fguard_split hgeTw, hltTw =>
        rw [bv32_zext64_toNat_uv _ hTw32] at hgeTw
        exact hFail fun hV => by obtain ⟨_, _, _, _, _, htw, _⟩ := hV.2.2.2.2 e.toNat heLt; omega
      fguard_split hgeNx, hltNx =>
        rw [bv32_zext64_toNat_uv _ hNx32] at hgeNx
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, hnx, _⟩ := hV.2.2.2.2 e.toNat heLt; omega
      fguard_split hgePr, hltPr =>
        rw [bv32_zext64_toNat_uv _ hPr32] at hgePr
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, hpr, _⟩ := hV.2.2.2.2 e.toNat heLt; omega
      fguard_split hgeLp, hltLp =>
        rw [bv32_zext64_toNat_uv _ hLp32] at hgeLp
        exact hFail fun hV => by have := (hV.2.2.2.2 e.toNat heLt).2.2.2.1; omega
      fguard_split hact0, hAct =>
        exact hFail fun hV => (hV.2.2.2.2 e.toNat heLt).2.2.2.2.1 hact0
      fguard_split htwEq, htwNeBv =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, hne, _⟩ := hV.2.2.2.2 e.toNat heLt
          exact hne ((bv32_zext64_eq_iff hTw32 e).mp htwEq)
      rw [bv32_zext64_toNat_uv _ hVf32] at hltVf
      rw [bv32_zext64_toNat_uv _ hVt32] at hltVt
      rw [bv32_zext64_toNat_uv _ hTw32] at hltTw
      rw [bv32_zext64_toNat_uv _ hNx32] at hltNx
      rw [bv32_zext64_toNat_uv _ hPr32] at hltPr
      rw [bv32_zext64_toNat_uv _ hLp32] at hltLp
      have hVfLt : h.vFrom < nVerts.toNat := by dsimp only [h]; omega
      have hVtLt : h.vTo < nVerts.toNat := by dsimp only [h]; omega
      have hVfNeVt : h.vFrom ≠ h.vTo := fun heq =>
        hneVfVt ((bv32_zext64_eq_zext64_iff hVf32 hVt32).mpr heq)
      have hTwLt : h.twin < hes.length := by dsimp only [h]; omega
      have hNxLt : h.next < hes.length := by dsimp only [h]; omega
      have hPrLt : h.prev < hes.length := by dsimp only [h]; omega
      have hLpLt : h.loopId < nLoops.toNat := by dsimp only [h]; omega
      have hTwNe : h.twin ≠ e.toNat := fun heq => htwNeBv ((bv32_zext64_eq_iff hTw32 e).mpr heq)
      let twK : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 h.twin)
      let nxK : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 h.next)
      let prK : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 h.prev)
      have hTwK : twK.toNat = h.twin := bv32_zext64_toNat_uv _ hTw32
      have hNxK : nxK.toNat = h.next := bv32_zext64_toNat_uv _ hNx32
      have hPrK : prK.toNat = h.prev := bv32_zext64_toNat_uv _ hPr32
      have hTwKLt : twK.toNat < hes.length := by omega
      have hNxKLt : nxK.toNat < hes.length := by omega
      have hPrKLt : prK.toNat < hes.length := by omega
      rcases uvHalfEdgeArrayAt_loads hm twK hTwKLt with
        ⟨hTwVf32, hTwVt32, hTwTw32, _, _, _, _, hLdTwVf, hLdTwVt, hLdTwTw, _, _, _, hLdTwFl, _⟩
      rcases uvHalfEdgeArrayAt_loads hm nxK hNxKLt with
        ⟨hNxVf32, _, _, _, hNxPr32, hNxLp32, _, hLdNxVf, _, _, _, hLdNxPr, hLdNxLp, _, _⟩
      rcases uvHalfEdgeArrayAt_loads hm prK hPrKLt with
        ⟨_, _, _, hPrNx32, _, hPrLp32, _, _, _, _, hLdPrNx, _, hLdPrLp, _, _⟩
      have hTwIdx : hes[twK.toNat]'hTwKLt = hes[h.twin]'hTwLt := by congr 1
      have hNxIdx : hes[nxK.toNat]'hNxKLt = hes[h.next]'hNxLt := by congr 1
      have hPrIdx : hes[prK.toNat]'hPrKLt = hes[h.prev]'hPrLt := by congr 1
      apply wp_load32_uv hLdTwTw
      fguard_split hneTwTw, heqTwTw =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, _, hinv, _⟩ := hV.2.2.2.2 e.toNat heLt
          apply hneTwTw; rw [hTwIdx]
          exact (bv32_zext64_eq_iff (by rw [← hTwIdx]; exact hTwTw32) e).mpr hinv
      apply wp_load32_uv hLdTwVf
      fguard_split hneTwVf, heqTwVf =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hvfeq, _⟩ := hV.2.2.2.2 e.toNat heLt
          apply hneTwVf; rw [hTwIdx]
          exact (bv32_zext64_eq_zext64_iff (by rw [← hTwIdx]; exact hTwVf32) hVt32).mpr hvfeq
      apply wp_load32_uv hLdTwVt
      fguard_split hneTwVt, heqTwVt =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvteq, _⟩ := hV.2.2.2.2 e.toNat heLt
          apply hneTwVt; rw [hTwIdx]
          exact (bv32_zext64_eq_zext64_iff (by rw [← hTwIdx]; exact hTwVt32) hVf32).mpr hvteq
      apply wp_load32_uv hLdTwFl
      fguard_split hnePole, heqPole =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpf, _⟩ := hV.2.2.2.2 e.toNat heLt
          apply hnePole; rw [hTwIdx]; exact hpf
      fguard_split hneLine, heqLine =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlf, _⟩ := hV.2.2.2.2 e.toNat heLt
          apply hneLine; rw [hTwIdx]; exact hlf
      fguard_split heqNxE, hneNxE =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hnxne, _⟩ := hV.2.2.2.2 e.toNat heLt
          exact hnxne ((bv32_zext64_eq_iff hNx32 e).mp heqNxE)
      fguard_split heqPrE, hnePrE =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hprne, _⟩ := hV.2.2.2.2 e.toNat heLt
          exact hprne ((bv32_zext64_eq_iff hPr32 e).mp heqPrE)
      apply wp_load32_uv hLdNxPr
      fguard_split hneNxPr, heqNxPr =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnxpr, _⟩ :=
            hV.2.2.2.2 e.toNat heLt
          apply hneNxPr; rw [hNxIdx]
          exact (bv32_zext64_eq_iff (by rw [← hNxIdx]; exact hNxPr32) e).mpr hnxpr
      apply wp_load32_uv hLdPrNx
      fguard_split hnePrNx, heqPrNx =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hprnx, _⟩ :=
            hV.2.2.2.2 e.toNat heLt
          apply hnePrNx; rw [hPrIdx]
          exact (bv32_zext64_eq_iff (by rw [← hPrIdx]; exact hPrNx32) e).mpr hprnx
      apply wp_load32_uv hLdNxLp
      fguard_split hneNxLp, heqNxLp =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnxlp, _⟩ :=
            hV.2.2.2.2 e.toNat heLt
          apply hneNxLp; rw [hNxIdx]
          exact (bv32_zext64_eq_zext64_iff (by rw [← hNxIdx]; exact hNxLp32) hLp32).mpr hnxlp
      apply wp_load32_uv hLdPrLp
      fguard_split hnePrLp, heqPrLp =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hprlp, _⟩ :=
            hV.2.2.2.2 e.toNat heLt
          apply hnePrLp; rw [hPrIdx]
          exact (bv32_zext64_eq_zext64_iff (by rw [← hPrIdx]; exact hPrLp32) hLp32).mpr hprlp
      apply wp_load32_uv hLdNxVf
      fguard_split hneNxVf, heqNxVf =>
        exact hFail fun hV => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnxvf⟩ :=
            hV.2.2.2.2 e.toNat heLt
          apply hneNxVf; rw [hNxIdx]
          exact (bv32_zext64_eq_zext64_iff (by rw [← hNxIdx]; exact hNxVf32) hVt32).mpr hnxvf
      fsteps_straight
      have he1 : (e + 1#64).toNat = e.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hTwInv : (hes[h.twin]'hTwLt).twin = e.toNat := by
        rw [← hTwIdx]; exact (bv32_zext64_eq_iff hTwTw32 e).mp heqTwTw
      have hTwVf : (hes[h.twin]'hTwLt).vFrom = h.vTo := by
        rw [← hTwIdx]; exact (bv32_zext64_eq_zext64_iff hTwVf32 hVt32).mp heqTwVf
      have hTwVt : (hes[h.twin]'hTwLt).vTo = h.vFrom := by
        rw [← hTwIdx]; exact (bv32_zext64_eq_zext64_iff hTwVt32 hVf32).mp heqTwVt
      have hTwPole : (hes[h.twin]'hTwLt).flags &&& uvHePoleFlag = h.flags &&& uvHePoleFlag := by
        rw [← hTwIdx]; exact heqPole
      have hTwLine : (hes[h.twin]'hTwLt).flags &&& uvHeLineFlag = h.flags &&& uvHeLineFlag := by
        rw [← hTwIdx]; exact heqLine
      have hNxNe : h.next ≠ e.toNat := fun heq => hneNxE ((bv32_zext64_eq_iff hNx32 e).mpr heq)
      have hPrNe : h.prev ≠ e.toNat := fun heq => hnePrE ((bv32_zext64_eq_iff hPr32 e).mpr heq)
      have hNxPr : (hes[h.next]'hNxLt).prev = e.toNat := by
        rw [← hNxIdx]; exact (bv32_zext64_eq_iff hNxPr32 e).mp heqNxPr
      have hPrNx : (hes[h.prev]'hPrLt).next = e.toNat := by
        rw [← hPrIdx]; exact (bv32_zext64_eq_iff hPrNx32 e).mp heqPrNx
      have hNxLp : (hes[h.next]'hNxLt).loopId = h.loopId := by
        rw [← hNxIdx]; exact (bv32_zext64_eq_zext64_iff hNxLp32 hLp32).mp heqNxLp
      have hPrLp : (hes[h.prev]'hPrLt).loopId = h.loopId := by
        rw [← hPrIdx]; exact (bv32_zext64_eq_zext64_iff hPrLp32 hLp32).mp heqPrLp
      have hNxVf : (hes[h.next]'hNxLt).vFrom = h.vTo := by
        rw [← hNxIdx]; exact (bv32_zext64_eq_zext64_iff hNxVf32 hVt32).mp heqNxVf
      refine ih (e + 1#64, ()) m (by change hes.length - (e + 1#64).toNat < _; omega)
        ⟨rfl, by dsimp only; omega, fun j hj hjL => ?_⟩
      change j < (e + 1#64).toNat at hj; rw [he1] at hj
      by_cases hjEq : j = e.toNat
      · subst hjEq
        exact ⟨hVfLt, hVtLt, hVfNeVt, hLpLt, hAct, hTwLt, hNxLt, hPrLt,
          hTwNe, hTwInv, hTwVf, hTwVt, hTwPole, hTwLine,
          hNxNe, hPrNe, hNxPr, hPrNx, hNxLp, hPrLp, hNxVf⟩
      · exact hOkCur j (by omega) hjL
    fsteps_straight
    exact hQ 1#64 (Or.inl rfl)
      ⟨fun _ => ⟨hHePos, hHeLe, hVLe, hLLe, fun j hj => hOkCur j (by omega) hj⟩, fun _ => rfl⟩

#assert_std3 brep_uv_dcel_check_twins_wp

end LeanQbe.T.Examples.BRep.Proofs
