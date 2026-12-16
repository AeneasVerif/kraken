/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.Cad2DCert
public import LeanQbe.T.Examples.BRep.Query.Spec.Cad2DCert
public import LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertMath
public import LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertCoreWp
public import LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertEvalWp
public import LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertFiberWp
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
# FrameCalc V2.10 Quadtree, Top-Level WP Proofs & Closed `QbeUnit`
  (`BRep/Query/Proofs/Cad2DCertWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats`, `100%` `#assert_std3`) WP proofs for the `4` quadtree and
top-level functions (`15`, `15b`, `16`, `17`) of `BRep/Query/Src/Cad2DCert.lean` (importing the
remaining `18` functions from `Cad2DCertCoreWp`, `Cad2DCertEvalWp`, and `Cad2DCertFiberWp`), plus
closed `bqCad2DCertEnv`, `bqCad2DCertSegCert`, `bqCad2DCertMod_ok`, and `bqCad2DCertUnit : QbeUnit`
(`22` pure-GPR functions) ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Query.Ref
open LeanQbe.T.Examples.BRep.Query.Src.Cad2DCert
open LeanQbe.T.Examples.BRep.Query.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Load, BitVec, Slice, & Prefix-Sum Helpers -/

private theorem wp_load64_cw {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem cad2dInI64Range_of_bounds_cw {v : Int}
    (hlo : -9223372036854775808 ≤ v) (hhi : v < 9223372036854775808) :
    cad2dInI64Range v := by
  unfold cad2dInI64Range
  have h63 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
  rw [h63]; exact ⟨hlo, hhi⟩

private theorem bv64_ofNat_toNat_cw {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_add1_toNat_cw {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem bv64_mul32_cw (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_mul64_cw (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_ofInt_toInt_cw {v : Int} (hv : cad2dInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  unfold cad2dInI64Range at hv; omega

private theorem bv64_slt_false_cw {a b : BitVec 64} (h : a.slt b = false) :
    b.toInt ≤ a.toInt := by
  have hlt := BitVec.slt_iff_toInt_lt (x := a) (y := b)
  rw [h] at hlt
  have hnot : ¬ (a.toInt < b.toInt) := fun hc => by cases hlt.mpr hc
  omega

private theorem bv64_sle_true_cw {a b : BitVec 64} (h : a.sle b = true) :
    a.toInt ≤ b.toInt :=
  BitVec.sle_iff_toInt_le.mp h

private theorem bv64_sle_false_cw {a b : BitVec 64} (h : a.sle b = false) :
    b.toInt < a.toInt := by
  have hle := BitVec.sle_iff_toInt_le (x := a) (y := b)
  rw [h] at hle
  have hnot : ¬ (a.toInt ≤ b.toInt) := fun hc => by cases hle.mpr hc
  omega

private theorem bv64_ofInt_eq_iff_cw {a b : Int}
    (ha : cad2dInI64Range a) (hb : cad2dInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h
    have hi := congrArg BitVec.toInt h
    rwa [bv64_ofInt_toInt_cw ha, bv64_ofInt_toInt_cw hb] at hi
  · intro h; subst h; rfl

private theorem bv64_ofNat_eq_iff_cw {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rwa [bv64_ofNat_toNat_cw ha, bv64_ofNat_toNat_cw hb] at hn
  · intro h; subst h; rfl

private theorem bv64_neg_ofInt_cw (v : Int) :
    -(BitVec.ofInt 64 v) = BitVec.ofInt 64 (-v) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_neg, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega

private theorem bv64_sub_toNat_of_le_int_cw {a b : Int}
    (ha : -cad2dMaxIv ≤ a) (hab : a ≤ b) (hb : b ≤ cad2dMaxIv) :
    (BitVec.ofInt 64 b - BitVec.ofInt 64 a).toNat = (b - a).toNat := by
  have hsub : BitVec.ofInt 64 b - BitVec.ofInt 64 a = BitVec.ofInt 64 (b - a) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    simp only [Int.bmod_def]; omega
  rw [hsub, BitVec.toNat_ofInt]
  have h64 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  unfold cad2dMaxIv at ha hb
  have h1 : (b - a) % ((2 ^ 64 : Nat) : Int) = b - a := by rw [h64]; omega
  rw [h1]

private theorem bv64_pack_lo_cw (n s : Nat) (hn : n < 2 ^ 32) (_hs : s < 2 ^ 32) :
    (((BitVec.ofNat 64 s <<< (32 % 64)) ||| BitVec.ofNat 64 n) &&&
      0xFFFFFFFF#64).toNat = n := by
  have h1 : (((BitVec.ofNat 64 s <<< (32 % 64)) ||| BitVec.ofNat 64 n) &&&
      0xFFFFFFFF#64) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_getLsbD_eq; intro k
    have hMask : (0xFFFFFFFF#64 : BitVec 64).getLsbD k = decide (k < 32) := by
      have hEq : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
      rw [hEq, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 32
      · simp [hk, show k < 64 by omega]
      · simp [hk]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, hMask]
    by_cases hk : k < 32
    · simp [hk, show k < 64 by omega]
    · have hnt : n.testBit k = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hk, hnt]
  rw [h1, bv64_ofNat_toNat_cw (by omega)]

private theorem bv64_pack_hi_cw (n s : Nat) (hn : n < 2 ^ 32) (hs : s < 2 ^ 32) :
    (((BitVec.ofNat 64 s <<< (32 % 64)) ||| BitVec.ofNat 64 n) >>> 32#64).toNat = s := by
  have hShift : (((BitVec.ofNat 64 s <<< (32 % 64)) ||| BitVec.ofNat 64 n) >>> 32#64) =
      (((BitVec.ofNat 64 s <<< 32) ||| BitVec.ofNat 64 n) >>> 32) := rfl
  rw [hShift]
  have h1 : (((BitVec.ofNat 64 s <<< 32) ||| BitVec.ofNat 64 n) >>> 32) =
      BitVec.ofNat 64 s := by
    apply BitVec.eq_of_getLsbD_eq; intro k
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat]
    by_cases hk : k < 32
    · have hnt : n.testBit (32 + k) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      have hsub : 32 + k - 32 = k := by omega
      simp [show 32 + k < 64 by omega, show 32 ≤ 32 + k by omega, hsub, hnt,
        show k < 64 by omega]
    · have hst : s.testBit k = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega)))
      by_cases hk64 : 32 + k < 64
      · have hsub : 32 + k - 32 = k := by omega
        have hnt : n.testBit (32 + k) = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hk64, hsub, hst, hnt]
      · simp [hk64, hst]
  rw [h1, bv64_ofNat_toNat_cw (by omega)]

private theorem fail6_iff_cw {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem leafArr_at_bv_cw {p : BitVec 64} {lfs : List Cad2DQuadLeafModel} {m : Mem 64}
    (hArr : Cad2DQuadLeafArrayAt p lfs m) (k : BitVec 64) (hk : k.toNat < lfs.length) :
    Cad2DQuadLeafAt (p + k * (64 : BitVec 64)) (lfs[k.toNat]'hk) m := by
  rw [bv64_mul64_cw]; exact hArr.2 k.toNat hk

private theorem termArr_slice_cw {p : BitVec 64} {pool : List Cad2DTermModel} {m : Mem 64}
    (hArr : Cad2DTermArrayAt p pool m) {off len : Nat}
    (hOff : off ≤ pool.length) (hLen : len ≤ pool.length - off) :
    Cad2DTermArrayAt (p + BitVec.ofNat 64 off * (32 : BitVec 64))
      (cad2dSliceTerms pool off len) m ∧
    (cad2dSliceTerms pool off len).length = len := by
  have hSlen : (cad2dSliceTerms pool off len).length = len := by
    unfold cad2dSliceTerms; rw [List.length_take, List.length_drop]; omega
  refine ⟨⟨by have := hArr.1; omega, fun i hi => ?_⟩, hSlen⟩
  have hIdx : off + i < pool.length := by omega
  have hGet : (cad2dSliceTerms pool off len)[i]'hi = pool[off + i]'hIdx := by
    simp only [cad2dSliceTerms, List.getElem_take, List.getElem_drop]
  rw [hGet]
  have hAddr : p + BitVec.ofNat 64 off * (32 : BitVec 64) + BitVec.ofNat 64 (32 * i) =
      p + BitVec.ofNat 64 (32 * (off + i)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    have hP := hArr.1
    rw [BitVec.toNat_add, BitVec.toNat_mul,
      bv64_ofNat_toNat_cw (by omega), show (32 : BitVec 64).toNat = 32 from rfl,
      bv64_ofNat_toNat_cw (by omega), bv64_ofNat_toNat_cw (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hAddr]; exact hArr.2 (off + i) hIdx

private theorem leavesAreaSum_foldl_shift_cw (init : Nat) (ls : List Cad2DQuadLeafModel) :
    ls.foldl (fun acc lf => acc + cad2dBoxAreaNat lf.box) init =
      init + cad2dLeavesAreaSum ls := by
  induction ls generalizing init with
  | nil => simp [cad2dLeavesAreaSum]
  | cons lf rest ih =>
    unfold cad2dLeavesAreaSum
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + cad2dBoxAreaNat lf.box), ih (cad2dBoxAreaNat lf.box), Nat.add_assoc]

private theorem leavesAreaSum_take_succ_cw (ls : List Cad2DQuadLeafModel)
    (i : Nat) (hi : i < ls.length) :
    cad2dLeavesAreaSum (ls.take (i + 1)) =
      cad2dLeavesAreaSum (ls.take i) + cad2dBoxAreaNat (ls[i]'hi).box := by
  rw [List.take_succ_eq_append_getElem hi]
  unfold cad2dLeavesAreaSum
  rw [List.foldl_append]; rfl

private theorem leavesAreaSum_take_le_cw (ls : List Cad2DQuadLeafModel) (k : Nat) :
    cad2dLeavesAreaSum (ls.take k) ≤ cad2dLeavesAreaSum ls := by
  have hsp : ls = ls.take k ++ ls.drop k := (List.take_append_drop k ls).symm
  conv => rhs; rw [hsp]
  have hApp : cad2dLeavesAreaSum (ls.take k ++ ls.drop k) =
      cad2dLeavesAreaSum (ls.take k) + cad2dLeavesAreaSum (ls.drop k) := by
    unfold cad2dLeavesAreaSum; rw [List.foldl_append, leavesAreaSum_foldl_shift_cw]; rfl
  rw [hApp]; omega

private theorem bv64_mode_bit0_cw {m : Nat} (hm : m ≤ 3) :
    (BitVec.ofNat 64 m &&& 1#64) = 0#64 ↔ m % 2 = 0 := by
  have h1 : (BitVec.ofNat 64 m &&& 1#64).toNat = m % 2 := by
    rw [BitVec.toNat_and, bv64_ofNat_toNat_cw (by omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  constructor
  · intro h; rw [← h1, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h1, h]; rfl

private theorem bv64_mode_bit1_cw {m : Nat} (hm : m ≤ 3) :
    (BitVec.ofNat 64 m &&& 2#64) = 0#64 ↔ m / 2 = 0 := by
  match m with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | _ + 4 => omega

private theorem evalRaw_in_i64_cw (terms : List Cad2DTermModel) (s : Nat)
    (xLo xHi yLo yHi : Int) :
    cad2dInI64Range (cad2dEvalBivIvRaw terms s xLo xHi yLo yHi) := by
  rcases evalBivIvRaw_cases terms s xLo xHi yLo yHi with h | h | h <;> rw [h] <;>
    exact cad2dInI64Range_of_bounds_cw (by decide) (by decide)

private theorem box_area_le_2p62_cw {b : Cad2DBoxModel}
    (hx0 : -cad2dMaxIv ≤ b.xLo) (hx : b.xLo < b.xHi) (hx1 : b.xHi ≤ cad2dMaxIv)
    (hy0 : -cad2dMaxIv ≤ b.yLo) (hy : b.yLo < b.yHi) (hy1 : b.yHi ≤ cad2dMaxIv) :
    cad2dBoxAreaNat b ≤ 4611686018427387904 := by
  unfold cad2dBoxAreaNat cad2dMaxIv at *
  have h1 : (b.xHi - b.xLo).toNat ≤ 2147483648 := by omega
  have h2 : (b.yHi - b.yLo).toNat ≤ 2147483648 := by omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : 2147483648 * 2147483648 = 4611686018427387904 := by decide
  omega

/-! ## 2. `bq_cad2d_check_leaves_disjoint_wp` (`15`) -/

public theorem bq_cad2d_check_leaves_disjoint_wp (Γ : Env) :
    ∀ xs m Q X, bqCad2dCheckLeavesDisjointSpec xs m Q X →
      Func.wp Γ bq_cad2d_check_leaves_disjoint.body xs m Q X := by
  dsimp [bq_cad2d_check_leaves_disjoint]
  rintro ⟨leavesPtr, nLeavesBv, ⟨⟩⟩ m Q X ⟨leaves, rfl, hArrL, hQ⟩
  have hLenL := bv64_ofNat_toNat_cw (n := leaves.length) (by have := hArrL.1; omega)
  have hMaxL : (256 : BitVec 64).toNat = cad2dMaxLeaves := rfl
  unfold Func.wp bq_cad2d_check_leaves_disjoint_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : leaves.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 leaves.length = 0)
          rwa [hLenL] at hn
        exact fail6_iff_cw fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cw fun hOk => by have := hOk.2.1; omega
    ftactic =>
      have hLpos : 1 ≤ leaves.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 leaves.length ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hLenL]; change leaves.length = 0; omega))
      have hLle : leaves.length ≤ cad2dMaxLeaves := by omega
      floop_inv
        (inv := fun (i, ()) ml =>
          ml = m ∧ i.toNat ≤ leaves.length ∧
          ∀ (a b : Nat) (ha : a < leaves.length) (hb : b < leaves.length),
            a < i.toNat → a < b → Cad2DBoxDisjoint (leaves[a]'ha).box (leaves[b]'hb).box)
        (μ := fun (i, ()) => leaves.length - i.toNat)
      · fjump
        have h0N : (0 : BitVec 64).toNat = 0 := rfl
        exact ⟨rfl, by rw [h0N]; omega, fun _ _ _ _ ha => by rw [h0N] at ha; omega⟩
      · rename_i ihI hiLe hPrevI
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < leaves.length := by omega
              let lfi := leaves[i.toNat]'hiLt
              have hLi : Cad2DQuadLeafAt (leavesPtr + i * (64 : BitVec 64)) lfi m :=
                leafArr_at_bv_cw hArrL i hiLt
              have hxi0 := bv64_ofInt_toInt_cw hLi.1.1
              have hxi1 := bv64_ofInt_toInt_cw hLi.1.2.1
              have hyi0 := bv64_ofInt_toInt_cw hLi.1.2.2.1
              have hyi1 := bv64_ofInt_toInt_cw hLi.1.2.2.2.1
              sym =>
                ftactic => apply wp_load64_cw hLi.1.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_cw hLi.1.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_cw hLi.1.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_cw hLi.1.2.2.2.2.2.2.2
                fsteps_nogrp
                ftactic =>
                  have hi1 := bv64_add1_toNat_cw (x := i)
                    (by unfold cad2dMaxLeaves at hLle; omega)
                  floop_inv
                    (inv := fun (j, ()) ml =>
                      ml = m ∧ i.toNat + 1 ≤ j.toNat ∧ j.toNat ≤ leaves.length ∧
                      ∀ (b : Nat) (hb : b < leaves.length), i.toNat < b → b < j.toNat →
                        Cad2DBoxDisjoint lfi.box (leaves[b]'hb).box)
                    (μ := fun (j, ()) => leaves.length - j.toNat)
                  · fjump
                    exact ⟨rfl, by rw [hi1]; exact Nat.le_refl _, by rw [hi1]; omega,
                      fun _ _ h1 h2 => by rw [hi1] at h2; omega⟩
                  · rename_i ihJ hjGe hjLe hPrevJ
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hjLt : j.toNat < leaves.length := by omega
                          let lfj := leaves[j.toNat]'hjLt
                          have hLj : Cad2DQuadLeafAt (leavesPtr + j * (64 : BitVec 64)) lfj m :=
                            leafArr_at_bv_cw hArrL j hjLt
                          have hxj0 := bv64_ofInt_toInt_cw hLj.1.1
                          have hxj1 := bv64_ofInt_toInt_cw hLj.1.2.1
                          have hyj0 := bv64_ofInt_toInt_cw hLj.1.2.2.1
                          have hyj1 := bv64_ofInt_toInt_cw hLj.1.2.2.2.1
                          sym =>
                            ftactic => apply wp_load64_cw hLj.1.2.2.2.2.1
                            fsteps_nogrp
                            ftactic => apply wp_load64_cw hLj.1.2.2.2.2.2.1
                            fsteps_nogrp
                            ftactic => apply wp_load64_cw hLj.1.2.2.2.2.2.2.1
                            fsteps_nogrp
                            ftactic => apply wp_load64_cw hLj.1.2.2.2.2.2.2.2
                            fsteps_nogrp
                            ftactic =>
                              apply wp_join_group (ts := [])
                                (P := fun _ ml => ml = m ∧ Cad2DBoxDisjoint lfi.box lfj.box)
                              · rintro _Jd ⟨⟩ ml ⟨rfl, hDisj⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hj1 := bv64_add1_toNat_cw (x := j)
                                        (by unfold cad2dMaxLeaves at hLle; omega)
                                      rw [hj1]; omega
                                  · ftactic =>
                                      have hj1 := bv64_add1_toNat_cw (x := j)
                                        (by unfold cad2dMaxLeaves at hLle; omega)
                                      refine ⟨rfl, by rw [hj1]; omega, by rw [hj1]; omega,
                                        fun b hb h1 h2 => ?_⟩
                                      rw [hj1] at h2
                                      by_cases hbj : b = j.toNat
                                      · subst hbj; exact hDisj
                                      · exact hPrevJ b hb h1 (by omega)
                              · intro Jd hJd
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact Or.inr rfl
                                  · ftactic =>
                                      have h1 := BitVec.slt_iff_toInt_lt.mp (by assumption :
                                        (BitVec.ofInt 64 lfj.box.xLo).slt
                                          (BitVec.ofInt 64 lfi.box.xHi) = true)
                                      have h2 := BitVec.slt_iff_toInt_lt.mp (by assumption :
                                        (BitVec.ofInt 64 lfi.box.xLo).slt
                                          (BitVec.ofInt 64 lfj.box.xHi) = true)
                                      have h3 := BitVec.slt_iff_toInt_lt.mp (by assumption :
                                        (BitVec.ofInt 64 lfj.box.yLo).slt
                                          (BitVec.ofInt 64 lfi.box.yHi) = true)
                                      have h4 := BitVec.slt_iff_toInt_lt.mp (by assumption :
                                        (BitVec.ofInt 64 lfi.box.yLo).slt
                                          (BitVec.ofInt 64 lfj.box.yHi) = true)
                                      rw [hxj0, hxi1] at h1; rw [hxi0, hxj1] at h2
                                      rw [hyj0, hyi1] at h3; rw [hyi0, hyj1] at h4
                                      exact fail6_iff_cw fun hOk => by
                                        have hD : Cad2DBoxDisjoint lfi.box lfj.box :=
                                          hOk.2.2 i.toNat j.toNat hiLt hjLt (by omega)
                                        rcases hD with hA | hB | hC | hE <;> omega
                                  · ftactic =>
                                      have h := bv64_slt_false_cw
                                        (a := BitVec.ofInt 64 lfi.box.yLo)
                                        (b := BitVec.ofInt 64 lfj.box.yHi) (by assumption)
                                      rw [hyi0, hyj1] at h
                                      exact ⟨rfl, Or.inr (Or.inr (Or.inr h))⟩
                                  · ftactic =>
                                      have h := bv64_slt_false_cw
                                        (a := BitVec.ofInt 64 lfj.box.yLo)
                                        (b := BitVec.ofInt 64 lfi.box.yHi) (by assumption)
                                      rw [hyj0, hyi1] at h
                                      exact ⟨rfl, Or.inr (Or.inr (Or.inl h))⟩
                                  · ftactic =>
                                      have h := bv64_slt_false_cw
                                        (a := BitVec.ofInt 64 lfi.box.xLo)
                                        (b := BitVec.ofInt 64 lfj.box.xHi) (by assumption)
                                      rw [hxi0, hxj1] at h; exact ⟨rfl, Or.inr (Or.inl h)⟩
                                  · ftactic =>
                                      have h := bv64_slt_false_cw
                                        (a := BitVec.ofInt 64 lfj.box.xLo)
                                        (b := BitVec.ofInt 64 lfi.box.xHi) (by assumption)
                                      rw [hxj0, hxi1] at h; exact ⟨rfl, Or.inl h⟩
                      · ftactic => rw [hi1]; omega
                      · ftactic =>
                          have hjEq : j.toNat = leaves.length := by omega
                          refine ⟨rfl, by rw [hi1]; omega, fun a b ha hb hai hab => ?_⟩
                          rw [hi1] at hai
                          by_cases hae : a = i.toNat
                          · subst hae; exact hPrevJ b hb hab (by omega)
                          · exact hPrevI a b ha hb (by omega) hab
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hiEq : i.toNat = leaves.length := by omega
              exact ⟨fun _ => ⟨hLpos, hLle,
                fun a b ha hb hab => hPrevI a b ha hb (by omega) hab⟩, fun _ => rfl⟩

#assert_std3 bq_cad2d_check_leaves_disjoint_wp

/-! ## 3. `bq_cad2d_check_invalid_leaf_wp` (`15b`) -/

public theorem bq_cad2d_check_invalid_leaf_wp (Γ : Env)
    (hCore : Γ.Has "bq_cad2d_eval_biv_iv_core" bqCad2dEvalBivIvCoreSpec)
    (hEv : Γ.Has "bq_cad2d_eval_biv_iv" bqCad2dEvalBivIvSpec) :
    ∀ xs m Q X, bqCad2dCheckInvalidLeafSpec xs m Q X →
      Func.wp Γ bq_cad2d_check_invalid_leaf.body xs m Q X := by
  dsimp [bq_cad2d_check_invalid_leaf]
  rintro ⟨poolPtr, nPoolBv, barPtr, nBarBv, hdrPtr, lfPtr, ⟨⟩⟩ m Q X
    ⟨pool, barriers, hdr, lf, rfl, rfl, hArrP, hArrB, hHdr, hLf, hQ⟩
  have hLenP := bv64_ofNat_toNat_cw (n := pool.length) (by have := hArrP.1; omega)
  have hLenB := bv64_ofNat_toNat_cw (n := barriers.length) (by have := hArrB.1; omega)
  have hShN := bv64_ofNat_toNat_cw hHdr.2.1
  have hlx0 := bv64_ofInt_toInt_cw hLf.1.1
  have hlx1 := bv64_ofInt_toInt_cw hLf.1.2.1
  have hly0 := bv64_ofInt_toInt_cw hLf.1.2.2.1
  have hly1 := bv64_ofInt_toInt_cw hLf.1.2.2.2.1
  have hWxI := bv64_ofInt_toInt_cw hLf.2.1
  have hWyI := bv64_ofInt_toInt_cw hLf.2.2.1
  have hStN := bv64_ofNat_toNat_cw hLf.2.2.2.1
  have hWbN := bv64_ofNat_toNat_cw hLf.2.2.2.2.1
  have hMaxP : (4096 : BitVec 64).toNat = cad2dMaxPool := rfl
  have hMaxB : (256 : BitVec 64).toNat = cad2dMaxBarriers := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hMaxT : (64 : BitVec 64).toNat = cad2dMaxTerms := rfl
  have h1R : cad2dInI64Range 1 := cad2dInI64Range_of_bounds_cw (by omega) (by omega)
  have hm1R : cad2dInI64Range (-1) := cad2dInI64Range_of_bounds_cw (by omega) (by omega)
  unfold Func.wp bq_cad2d_check_invalid_leaf_body
  sym =>
    ftactic => apply wp_load64_cw hHdr.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cw hLf.1.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cw hLf.1.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cw hLf.1.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cw hLf.1.2.2.2.2.2.2.2
    fsteps_nogrp
    ftactic => apply wp_load64_cw hLf.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cw hLf.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cw hLf.2.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cw hLf.2.2.2.2.2.2.2.2
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cw fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cw fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cw fun hOk => by have := hOk.2.2.1; omega
    ftactic =>
      have hPle : pool.length ≤ cad2dMaxPool := by omega
      have hBle : barriers.length ≤ cad2dMaxBarriers := by omega
      have hShLe : hdr.scaleShift ≤ cad2dMaxShift := by omega
      apply wp_join_group (ts := [])
        (P := fun _ ml => ml = m ∧
          (lf.status = cad2dLeafInvalid ∨ lf.status = cad2dLeafAllInvalid))
      rotate_left
      · intro Jst hJst
        sym =>
          fsteps_nogrp
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hNe0 : lf.status ≠ cad2dLeafInvalid := fun h0 =>
                (by assumption : BitVec.ofNat 64 lf.status ≠ 0)
                  ((bv64_ofNat_eq_iff_cw hLf.2.2.2.1 (by decide)).mpr h0)
              have hNe2 : lf.status ≠ cad2dLeafAllInvalid := fun h2 =>
                (by assumption : BitVec.ofNat 64 lf.status ≠ 2)
                  ((bv64_ofNat_eq_iff_cw hLf.2.2.2.1 (by decide)).mpr h2)
              exact fail6_iff_cw fun hOk => by rcases hOk.2.2.2.1 with h | h <;> contradiction
          · ftactic =>
              have h2 : lf.status = cad2dLeafAllInvalid :=
                (bv64_ofNat_eq_iff_cw hLf.2.2.2.1 (by decide)).mp (by assumption)
              exact ⟨rfl, Or.inr h2⟩
          · ftactic =>
              have h0 : lf.status = cad2dLeafInvalid :=
                (bv64_ofNat_eq_iff_cw hLf.2.2.2.1 (by decide)).mp (by assumption)
              exact ⟨rfl, Or.inl h0⟩
      rintro _Jst ⟨⟩ ml ⟨hml, hStInv⟩; subst ml
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (BitVec.ofInt 64 lf.witX).slt (BitVec.ofInt 64 lf.box.xLo) = true)
            rw [hWxI, hlx0] at h
            exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (BitVec.ofInt 64 lf.box.xHi).slt (BitVec.ofInt 64 lf.witX) = true)
            rw [hWxI, hlx1] at h
            exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (BitVec.ofInt 64 lf.witY).slt (BitVec.ofInt 64 lf.box.yLo) = true)
            rw [hWyI, hly0] at h
            exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (BitVec.ofInt 64 lf.box.yHi).slt (BitVec.ofInt 64 lf.witY) = true)
            rw [hWyI, hly1] at h
            exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            exact fail6_iff_cw fun hOk => by rcases hOk.2.2.2.2.2.2.2.2 with ⟨hb, _⟩; omega
        ftactic =>
          have hWIn : lf.box.xLo ≤ lf.witX ∧ lf.witX ≤ lf.box.xHi ∧
              lf.box.yLo ≤ lf.witY ∧ lf.witY ≤ lf.box.yHi := by
            have h1 := bv64_slt_false_cw (a := BitVec.ofInt 64 lf.witX)
              (b := BitVec.ofInt 64 lf.box.xLo) (by assumption)
            have h2 := bv64_slt_false_cw (a := BitVec.ofInt 64 lf.box.xHi)
              (b := BitVec.ofInt 64 lf.witX) (by assumption)
            have h3 := bv64_slt_false_cw (a := BitVec.ofInt 64 lf.witY)
              (b := BitVec.ofInt 64 lf.box.yLo) (by assumption)
            have h4 := bv64_slt_false_cw (a := BitVec.ofInt 64 lf.box.yHi)
              (b := BitVec.ofInt 64 lf.witY) (by assumption)
            rw [hWxI, hlx0] at h1; rw [hWxI, hlx1] at h2
            rw [hWyI, hly0] at h3; rw [hWyI, hly1] at h4; omega
          have hWbLt : lf.witBarrier < barriers.length := by omega
          let wb := barriers[lf.witBarrier]'hWbLt
          have hWB : Cad2DBarrierAt (barPtr + BitVec.ofNat 64 lf.witBarrier * (32 : BitVec 64))
              wb m := by
            rw [bv64_mul32_cw, hWbN]; exact hArrB.2 lf.witBarrier hWbLt
          have hWOffN := bv64_ofNat_toNat_cw hWB.1
          have hWLenN := bv64_ofNat_toNat_cw hWB.2.1
          sym =>
            ftactic => apply wp_load64_cw hWB.2.2.2.2.1
            fsteps_nogrp
            ftactic => apply wp_load64_cw hWB.2.2.2.2.2.1
            fsteps_nogrp
            ftactic => apply wp_load64_cw hWB.2.2.2.2.2.2.1
            fsteps_nogrp
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have h0 : wb.termLen = 0 := by
                  have hn := congrArg BitVec.toNat
                    (by assumption : BitVec.ofNat 64 wb.termLen = 0)
                  rwa [hWLenN] at hn
                exact fail6_iff_cw fun hOk => by
                  rcases hOk.2.2.2.2.2.2.2.2 with ⟨_, h1, _⟩
                  have : 1 ≤ wb.termLen := h1; omega
            · ftactic => exact Or.inr rfl
            · ftactic =>
                exact fail6_iff_cw fun hOk => by
                  rcases hOk.2.2.2.2.2.2.2.2 with ⟨_, _, h1, _⟩
                  have : wb.termLen ≤ cad2dMaxTerms := h1; omega
            · ftactic => exact Or.inr rfl
            · ftactic =>
                exact fail6_iff_cw fun hOk => by
                  rcases hOk.2.2.2.2.2.2.2.2 with ⟨_, _, _, h1, _⟩
                  have : wb.termOff ≤ pool.length := h1; omega
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have hWOffLe : wb.termOff ≤ pool.length := by omega
                have hWSubN : (BitVec.ofNat 64 pool.length - BitVec.ofNat 64 wb.termOff).toNat =
                    pool.length - wb.termOff := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                      (by rw [hLenP, hWOffN]; exact hWOffLe)), hLenP, hWOffN]
                exact fail6_iff_cw fun hOk => by
                  rcases hOk.2.2.2.2.2.2.2.2 with ⟨_, _, _, _, h1, _⟩
                  have : wb.termLen ≤ pool.length - wb.termOff := h1; omega
            ftactic =>
              have hWTLpos : 1 ≤ wb.termLen := Classical.byContradiction fun h0 =>
                (by assumption : BitVec.ofNat 64 wb.termLen ≠ 0)
                  (BitVec.eq_of_toNat_eq (by rw [hWLenN]; change wb.termLen = 0; omega))
              have hWTLle : wb.termLen ≤ cad2dMaxTerms := by omega
              have hWOffLe : wb.termOff ≤ pool.length := by omega
              have hWSubN : (BitVec.ofNat 64 pool.length - BitVec.ofNat 64 wb.termOff).toNat =
                  pool.length - wb.termOff := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                    (by rw [hLenP, hWOffN]; exact hWOffLe)), hLenP, hWOffN]
              have hWLenRem : wb.termLen ≤ pool.length - wb.termOff := by omega
              apply wp_join_group (ts := [])
                (P := fun _ ml => ml = m ∧ (wb.reqSign = 1 ∨ wb.reqSign = -1))
              rotate_left
              · intro Jreq hJreq
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hNe1 : wb.reqSign ≠ 1 := fun h1 =>
                        (by assumption : BitVec.ofInt 64 wb.reqSign ≠ 1)
                          ((bv64_ofInt_eq_iff_cw hWB.2.2.1 h1R).mpr h1)
                      have hNem1 : wb.reqSign ≠ -1 := fun hm1 =>
                        (by assumption : BitVec.ofInt 64 wb.reqSign ≠ -(1 : BitVec 64))
                          ((bv64_ofInt_eq_iff_cw hWB.2.2.1 hm1R).mpr hm1)
                      exact fail6_iff_cw fun hOk => by
                        rcases hOk.2.2.2.2.2.2.2.2 with ⟨_, _, _, _, _, hOr, _⟩
                        rcases hOr with h | h <;> contradiction
                  · ftactic =>
                      have hm1 : wb.reqSign = -1 :=
                        (bv64_ofInt_eq_iff_cw hWB.2.2.1 hm1R).mp (by assumption)
                      exact ⟨rfl, Or.inr hm1⟩
                  · ftactic =>
                      have h1 : wb.reqSign = 1 :=
                        (bv64_ofInt_eq_iff_cw hWB.2.2.1 h1R).mp (by assumption)
                      exact ⟨rfl, Or.inl h1⟩
              rintro _Jreq ⟨⟩ ml ⟨hml, hWReqOr⟩; subst ml
              have hNReqR : cad2dInI64Range (-wb.reqSign) :=
                cad2dInI64Range_of_bounds_cw (by rcases hWReqOr with h | h <;> omega)
                  (by rcases hWReqOr with h | h <;> omega)
              have hWSl := termArr_slice_cw hArrP hWOffLe hWLenRem
              have hWPLo := bv64_pack_lo_cw wb.termLen hdr.scaleShift
                (by unfold cad2dMaxTerms at hWTLle; omega)
                (by unfold cad2dMaxShift at hShLe; omega)
              have hWPHi := bv64_pack_hi_cw wb.termLen hdr.scaleShift
                (by unfold cad2dMaxTerms at hWTLle; omega)
                (by unfold cad2dMaxShift at hShLe; omega)
              apply wp_call_of_spec; apply hCore
              dsimp only [vals, Arg.val, bqCad2dEvalBivIvCoreSpec, lift2]
              refine ⟨cad2dSliceTerms pool wb.termOff wb.termLen,
                by rw [hWSl.2]; exact hWPLo, hWSl.1, ?_⟩
              have h32 : (32 : BitVec 64).toNat = 32 := rfl
              rw [h32, hWPHi, hWxI, hWyI]
              have hEvWR := evalRaw_in_i64_cw (cad2dSliceTerms pool wb.termOff wb.termLen)
                hdr.scaleShift lf.witX lf.witX lf.witY lf.witY
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hNe : cad2dEvalBivIvRaw (cad2dSliceTerms pool wb.termOff wb.termLen)
                        hdr.scaleShift lf.witX lf.witX lf.witY lf.witY ≠ -wb.reqSign :=
                      fun hEq => by
                        apply (by assumption : BitVec.ofInt 64 _ ≠ -(BitVec.ofInt 64 _))
                        rw [bv64_neg_ofInt_cw]
                        exact (bv64_ofInt_eq_iff_cw hEvWR hNReqR).mpr hEq
                    exact fail6_iff_cw fun hOk => by
                      rcases hOk.2.2.2.2.2.2.2.2 with ⟨_, _, _, _, _, _, hEv, _⟩
                      exact hNe hEv
                ftactic =>
                  have hEvWOk : cad2dEvalBivIvRaw (cad2dSliceTerms pool wb.termOff wb.termLen)
                      hdr.scaleShift lf.witX lf.witX lf.witY lf.witY = -wb.reqSign := by
                    have hBv : BitVec.ofInt 64 (cad2dEvalBivIvRaw
                        (cad2dSliceTerms pool wb.termOff wb.termLen)
                        hdr.scaleShift lf.witX lf.witX lf.witY lf.witY) =
                        -(BitVec.ofInt 64 wb.reqSign) := by assumption
                    rw [bv64_neg_ofInt_cw] at hBv
                    exact (bv64_ofInt_eq_iff_cw hEvWR hNReqR).mp hBv
                  apply wp_join_group (ts := [])
                    (P := fun _ ml => ml = m ∧
                      (lf.status = cad2dLeafAllInvalid →
                        cad2dEvalBivIv (cad2dSliceTerms pool wb.termOff wb.termLen)
                          lf.box hdr.scaleShift = -wb.reqSign))
                  · rintro _Ja ⟨⟩ ml ⟨rfl, hAllInv⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inl rfl
                      · ftactic =>
                          exact ⟨fun _ => ⟨hPle, hBle, hShLe, hStInv, hWIn.1, hWIn.2.1, hWIn.2.2.1,
                            hWIn.2.2.2, hWbLt, hWTLpos, hWTLle, hWOffLe, hWLenRem, hWReqOr,
                            hEvWOk, hAllInv⟩, fun _ => rfl⟩
                  · intro Ja hJa
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hSt2 : lf.status = cad2dLeafAllInvalid :=
                            (bv64_ofNat_eq_iff_cw hLf.2.2.2.1 (by decide)).mp (by assumption)
                          apply wp_call_of_spec; apply hEv
                          dsimp only [vals, Arg.val, bqCad2dEvalBivIvSpec]
                          refine ⟨cad2dSliceTerms pool wb.termOff wb.termLen, lf.box,
                            by rw [hWSl.2], hWSl.1, hLf.1, ?_⟩
                          rw [hShN]
                          have hEvBR := evalRaw_in_i64_cw
                            (cad2dSliceTerms pool wb.termOff wb.termLen)
                            hdr.scaleShift lf.box.xLo lf.box.xHi lf.box.yLo lf.box.yHi
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have hNe : cad2dEvalBivIv
                                    (cad2dSliceTerms pool wb.termOff wb.termLen)
                                    lf.box hdr.scaleShift ≠ -wb.reqSign := fun hEq => by
                                  apply (by assumption : BitVec.ofInt 64 _ ≠ -(BitVec.ofInt 64 _))
                                  rw [bv64_neg_ofInt_cw]
                                  exact (bv64_ofInt_eq_iff_cw hEvBR hNReqR).mpr hEq
                                exact fail6_iff_cw fun hOk => by
                                  rcases hOk.2.2.2.2.2.2.2.2 with ⟨_, _, _, _, _, _, _, hA⟩
                                  exact hNe (hA hSt2)
                            · ftactic =>
                                have hEvBOk : cad2dEvalBivIv
                                    (cad2dSliceTerms pool wb.termOff wb.termLen)
                                    lf.box hdr.scaleShift = -wb.reqSign := by
                                  have hBv : BitVec.ofInt 64 (cad2dEvalBivIv
                                      (cad2dSliceTerms pool wb.termOff wb.termLen)
                                      lf.box hdr.scaleShift) =
                                      -(BitVec.ofInt 64 wb.reqSign) := by assumption
                                  rw [bv64_neg_ofInt_cw] at hBv
                                  exact (bv64_ofInt_eq_iff_cw hEvBR hNReqR).mp hBv
                                exact ⟨rfl, fun _ => hEvBOk⟩
                      · ftactic =>
                          have hNe2 : lf.status ≠ cad2dLeafAllInvalid := fun h2 =>
                            (by assumption : BitVec.ofNat 64 lf.status ≠ 2)
                              ((bv64_ofNat_eq_iff_cw hLf.2.2.2.1 (by decide)).mpr h2)
                          exact ⟨rfl, fun h2 => absurd h2 hNe2⟩

#assert_std3 bq_cad2d_check_invalid_leaf_wp

/-! ## 4. `bq_cad2d_check_quadtree_cover_wp` (`16`) -/

private theorem lf_box_bounds_cw {t b : Cad2DBoxModel}
    (htx0 : (BitVec.ofInt 64 t.xLo).toInt = t.xLo)
    (htx1 : (BitVec.ofInt 64 t.xHi).toInt = t.xHi)
    (hty0 : (BitVec.ofInt 64 t.yLo).toInt = t.yLo)
    (hty1 : (BitVec.ofInt 64 t.yHi).toInt = t.yHi)
    (hbx0 : (BitVec.ofInt 64 b.xLo).toInt = b.xLo)
    (hbx1 : (BitVec.ofInt 64 b.xHi).toInt = b.xHi)
    (hby0 : (BitVec.ofInt 64 b.yLo).toInt = b.yLo)
    (hby1 : (BitVec.ofInt 64 b.yHi).toInt = b.yHi)
    (h1 : (BitVec.ofInt 64 b.xLo).slt (BitVec.ofInt 64 t.xLo) = false)
    (h2 : (BitVec.ofInt 64 b.xHi).sle (BitVec.ofInt 64 b.xLo) = false)
    (h3 : (BitVec.ofInt 64 t.xHi).slt (BitVec.ofInt 64 b.xHi) = false)
    (h4 : (BitVec.ofInt 64 b.yLo).slt (BitVec.ofInt 64 t.yLo) = false)
    (h5 : (BitVec.ofInt 64 b.yHi).sle (BitVec.ofInt 64 b.yLo) = false)
    (h6 : (BitVec.ofInt 64 t.yHi).slt (BitVec.ofInt 64 b.yHi) = false) :
    t.xLo ≤ b.xLo ∧ b.xLo < b.xHi ∧ b.xHi ≤ t.xHi ∧
    t.yLo ≤ b.yLo ∧ b.yLo < b.yHi ∧ b.yHi ≤ t.yHi := by
  have c1 := bv64_slt_false_cw h1; have c2 := bv64_sle_false_cw h2
  have c3 := bv64_slt_false_cw h3; have c4 := bv64_slt_false_cw h4
  have c5 := bv64_sle_false_cw h5; have c6 := bv64_slt_false_cw h6
  rw [hbx0, htx0] at c1; rw [hbx0, hbx1] at c2; rw [hbx1, htx1] at c3
  rw [hby0, hty0] at c4; rw [hby0, hby1] at c5; rw [hby1, hty1] at c6; omega

private theorem lf_area_toNat_cw {b : Cad2DBoxModel}
    (hx0 : -cad2dMaxIv ≤ b.xLo) (hx : b.xLo < b.xHi) (hx1 : b.xHi ≤ cad2dMaxIv)
    (hy0 : -cad2dMaxIv ≤ b.yLo) (hy : b.yLo < b.yHi) (hy1 : b.yHi ≤ cad2dMaxIv) :
    ((BitVec.ofInt 64 b.xHi - BitVec.ofInt 64 b.xLo) *
      (BitVec.ofInt 64 b.yHi - BitVec.ofInt 64 b.yLo)).toNat = cad2dBoxAreaNat b := by
  have hB := box_area_le_2p62_cw hx0 hx hx1 hy0 hy hy1
  rw [BitVec.toNat_mul,
    bv64_sub_toNat_of_le_int_cw hx0 (by omega) hx1,
    bv64_sub_toNat_of_le_int_cw hy0 (by omega) hy1]
  change cad2dBoxAreaNat b % 2 ^ 64 = cad2dBoxAreaNat b
  exact Nat.mod_eq_of_lt (by omega)

public theorem bq_cad2d_check_quadtree_cover_wp (Γ : Env)
    (hBoxInv : Γ.Has "bq_cad2d_check_box_sign_inv" bqCad2dCheckBoxSignInvSpec)
    (hDisj : Γ.Has "bq_cad2d_check_leaves_disjoint" bqCad2dCheckLeavesDisjointSpec)
    (hInvLeaf : Γ.Has "bq_cad2d_check_invalid_leaf" bqCad2dCheckInvalidLeafSpec) :
    ∀ xs m Q X, bqCad2dCheckQuadtreeCoverSpec xs m Q X →
      Func.wp Γ bq_cad2d_check_quadtree_cover.body xs m Q X := by
  dsimp [bq_cad2d_check_quadtree_cover]
  rintro ⟨poolPtr, nPoolBv, barPtr, nBarBv, hdrPtr, leavesPtr, ⟨⟩⟩ m Q X
    ⟨pool, barriers, hdr, leaves, rfl, rfl, hNlEq, hArrP, hArrB, hHdr, hArrL, hQ⟩
  have hLenP := bv64_ofNat_toNat_cw (n := pool.length) (by have := hArrP.1; omega)
  have hLenB := bv64_ofNat_toNat_cw (n := barriers.length) (by have := hArrB.1; omega)
  have hMaxP : (4096 : BitVec 64).toNat = cad2dMaxPool := rfl
  have hMaxB : (256 : BitVec 64).toNat = cad2dMaxBarriers := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hMaxL : (256 : BitVec 64).toNat = cad2dMaxLeaves := rfl
  have hNegIv : (-(1073741824 : BitVec 64)).toInt = -cad2dMaxIv := by decide
  have hPosIv : (1073741824 : BitVec 64).toInt = cad2dMaxIv := by decide
  have hTx0I := bv64_ofInt_toInt_cw hHdr.1.1
  have hTx1I := bv64_ofInt_toInt_cw hHdr.1.2.1
  have hTy0I := bv64_ofInt_toInt_cw hHdr.1.2.2.1
  have hTy1I := bv64_ofInt_toInt_cw hHdr.1.2.2.2.1
  have hShN := bv64_ofNat_toNat_cw hHdr.2.1
  have hNlN := bv64_ofNat_toNat_cw hHdr.2.2.1
  unfold Func.wp bq_cad2d_check_quadtree_cover_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : pool.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 pool.length = 0)
          rwa [hLenP] at hn
        exact fail6_iff_cw fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cw fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : barriers.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 barriers.length = 0)
          rwa [hLenB] at hn
        exact fail6_iff_cw fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.1; omega
    ftactic =>
      have hPpos : 1 ≤ pool.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 pool.length ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hLenP]; change pool.length = 0; omega))
      have hPle : pool.length ≤ cad2dMaxPool := by omega
      have hBpos : 1 ≤ barriers.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 barriers.length ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hLenB]; change barriers.length = 0; omega))
      have hBle : barriers.length ≤ cad2dMaxBarriers := by omega
      sym =>
        ftactic => apply wp_load64_cw hHdr.1.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cw hHdr.1.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cw hHdr.1.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cw hHdr.1.2.2.2.2.2.2.2
        fsteps_nogrp
        ftactic => apply wp_load64_cw hHdr.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_cw hHdr.2.2.2.2.2.2.1
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h0 : hdr.nLeaves = 0 := by
              have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 hdr.nLeaves = 0)
              rwa [hNlN] at hn
            exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (BitVec.ofInt 64 hdr.target.xLo).slt (-(1073741824 : BitVec 64)) = true)
            rw [hTx0I, hNegIv] at h
            exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := bv64_sle_true_cw (a := BitVec.ofInt 64 hdr.target.xHi)
              (b := BitVec.ofInt 64 hdr.target.xLo) (by assumption)
            rw [hTx0I, hTx1I] at h
            exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (1073741824 : BitVec 64).slt (BitVec.ofInt 64 hdr.target.xHi) = true)
            rw [hTx1I, hPosIv] at h
            exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (BitVec.ofInt 64 hdr.target.yLo).slt (-(1073741824 : BitVec 64)) = true)
            rw [hTy0I, hNegIv] at h
            exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := bv64_sle_true_cw (a := BitVec.ofInt 64 hdr.target.yHi)
              (b := BitVec.ofInt 64 hdr.target.yLo) (by assumption)
            rw [hTy0I, hTy1I] at h
            exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
              (1073741824 : BitVec 64).slt (BitVec.ofInt 64 hdr.target.yHi) = true)
            rw [hTy1I, hPosIv] at h
            exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
        ftactic =>
          have hShLe : hdr.scaleShift ≤ cad2dMaxShift := by omega
          have hLpos : 1 ≤ leaves.length := Classical.byContradiction fun h0 =>
            (by assumption : BitVec.ofNat 64 hdr.nLeaves ≠ 0)
              (BitVec.eq_of_toNat_eq (by rw [hNlN]; change hdr.nLeaves = 0; omega))
          have hLle : leaves.length ≤ cad2dMaxLeaves := by omega
          have hTB : -cad2dMaxIv ≤ hdr.target.xLo ∧ hdr.target.xLo < hdr.target.xHi ∧
              hdr.target.xHi ≤ cad2dMaxIv ∧ -cad2dMaxIv ≤ hdr.target.yLo ∧
              hdr.target.yLo < hdr.target.yHi ∧ hdr.target.yHi ≤ cad2dMaxIv := by
            have h1 := bv64_slt_false_cw (a := BitVec.ofInt 64 hdr.target.xLo)
              (b := -(1073741824 : BitVec 64)) (by assumption)
            have h2 := bv64_sle_false_cw (a := BitVec.ofInt 64 hdr.target.xHi)
              (b := BitVec.ofInt 64 hdr.target.xLo) (by assumption)
            have h3 := bv64_slt_false_cw (a := (1073741824 : BitVec 64))
              (b := BitVec.ofInt 64 hdr.target.xHi) (by assumption)
            have h4 := bv64_slt_false_cw (a := BitVec.ofInt 64 hdr.target.yLo)
              (b := -(1073741824 : BitVec 64)) (by assumption)
            have h5 := bv64_sle_false_cw (a := BitVec.ofInt 64 hdr.target.yHi)
              (b := BitVec.ofInt 64 hdr.target.yLo) (by assumption)
            have h6 := bv64_slt_false_cw (a := (1073741824 : BitVec 64))
              (b := BitVec.ofInt 64 hdr.target.yHi) (by assumption)
            rw [hTx0I, hNegIv] at h1; rw [hTx0I, hTx1I] at h2; rw [hTx1I, hPosIv] at h3
            rw [hTy0I, hNegIv] at h4; rw [hTy0I, hTy1I] at h5; rw [hTy1I, hPosIv] at h6; omega
          apply wp_call_of_spec; apply hDisj
          dsimp only [vals, Arg.val, bqCad2dCheckLeavesDisjointSpec]
          refine ⟨leaves, by rw [hNlEq], hArrL, ?_⟩
          intro rd hrd hiffd
          sym =>
            fsteps_nogrp
            · ftactic => exact Or.inr rfl
            · ftactic =>
                exact fail6_iff_cw fun hOk =>
                  (by assumption : rd ≠ 1#64)
                    (hiffd.mpr hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            ftactic =>
              have hDisjOk : Cad2DLeavesDisjointOk leaves := hiffd.mp (by assumption)
              have hTotBound := box_area_le_2p62_cw hTB.1 hTB.2.1 hTB.2.2.1
                hTB.2.2.2.1 hTB.2.2.2.2.1 hTB.2.2.2.2.2
              have hTotN : ((BitVec.ofInt 64 hdr.target.xHi - BitVec.ofInt 64 hdr.target.xLo) *
                  (BitVec.ofInt 64 hdr.target.yHi - BitVec.ofInt 64 hdr.target.yLo)).toNat =
                  cad2dBoxAreaNat hdr.target := by
                rw [BitVec.toNat_mul,
                  bv64_sub_toNat_of_le_int_cw hTB.1 (by omega) hTB.2.2.1,
                  bv64_sub_toNat_of_le_int_cw hTB.2.2.2.1 (by omega) hTB.2.2.2.2.2]
                change cad2dBoxAreaNat hdr.target % 2 ^ 64 = cad2dBoxAreaNat hdr.target
                exact Nat.mod_eq_of_lt (by omega)
              floop_inv
                (inv := fun (areaAcc, i, ()) ml =>
                  ml = m ∧ i.toNat ≤ leaves.length ∧
                  areaAcc.toNat = cad2dLeavesAreaSum (leaves.take i.toNat) ∧
                  areaAcc.toNat ≤ cad2dBoxAreaNat hdr.target ∧
                  ∀ (k : Nat) (hk : k < leaves.length), k < i.toNat →
                    Cad2DQuadLeafOk pool barriers hdr.target hdr.scaleShift (leaves[k]'hk))
                (μ := fun (_, i, ()) => leaves.length - i.toNat)
              · fjump
                have h0N : (0 : BitVec 64).toNat = 0 := rfl
                exact ⟨rfl, by rw [h0N]; omega, by rw [h0N]; rfl, by rw [h0N]; omega,
                  fun _ _ hk => by rw [h0N] at hk; omega⟩
              · rename_i ih hiLe hAreaEq hAreaLe hPrev
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hiLt : i.toNat < leaves.length := by omega
                      let lf := leaves[i.toNat]'hiLt
                      have hL : Cad2DQuadLeafAt (leavesPtr + i * (64 : BitVec 64)) lf m :=
                        leafArr_at_bv_cw hArrL i hiLt
                      have hlx0 := bv64_ofInt_toInt_cw hL.1.1
                      have hlx1 := bv64_ofInt_toInt_cw hL.1.2.1
                      have hly0 := bv64_ofInt_toInt_cw hL.1.2.2.1
                      have hly1 := bv64_ofInt_toInt_cw hL.1.2.2.2.1
                      sym =>
                        ftactic => apply wp_load64_cw hL.1.2.2.2.2.1
                        fsteps_nogrp
                        ftactic => apply wp_load64_cw hL.1.2.2.2.2.2.1
                        fsteps_nogrp
                        ftactic => apply wp_load64_cw hL.1.2.2.2.2.2.2.1
                        fsteps_nogrp
                        ftactic => apply wp_load64_cw hL.1.2.2.2.2.2.2.2
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                              (BitVec.ofInt 64 lf.box.xLo).slt
                                (BitVec.ofInt 64 hdr.target.xLo) = true)
                            rw [hlx0, hTx0I] at h
                            exact fail6_iff_cw fun hOk => by
                              have h1 : hdr.target.xLo ≤ lf.box.xLo :=
                                (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).1; omega
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have h := bv64_sle_true_cw (a := BitVec.ofInt 64 lf.box.xHi)
                              (b := BitVec.ofInt 64 lf.box.xLo) (by assumption)
                            rw [hlx0, hlx1] at h
                            exact fail6_iff_cw fun hOk => by
                              have h1 : lf.box.xLo < lf.box.xHi :=
                                (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).2.1; omega
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                              (BitVec.ofInt 64 hdr.target.xHi).slt
                                (BitVec.ofInt 64 lf.box.xHi) = true)
                            rw [hlx1, hTx1I] at h
                            exact fail6_iff_cw fun hOk => by
                              have h1 : lf.box.xHi ≤ hdr.target.xHi :=
                                (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.1; omega
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                              (BitVec.ofInt 64 lf.box.yLo).slt
                                (BitVec.ofInt 64 hdr.target.yLo) = true)
                            rw [hly0, hTy0I] at h
                            exact fail6_iff_cw fun hOk => by
                              have h1 : hdr.target.yLo ≤ lf.box.yLo :=
                                (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.1; omega
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have h := bv64_sle_true_cw (a := BitVec.ofInt 64 lf.box.yHi)
                              (b := BitVec.ofInt 64 lf.box.yLo) (by assumption)
                            rw [hly0, hly1] at h
                            exact fail6_iff_cw fun hOk => by
                              have h1 : lf.box.yLo < lf.box.yHi :=
                                (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.1; omega
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                              (BitVec.ofInt 64 hdr.target.yHi).slt
                                (BitVec.ofInt 64 lf.box.yHi) = true)
                            rw [hly1, hTy1I] at h
                            exact fail6_iff_cw fun hOk => by
                              have h1 : lf.box.yHi ≤ hdr.target.yHi :=
                                (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i.toNat hiLt).2.2.2.2.2.1
                              omega
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hLfB := lf_box_bounds_cw hTx0I hTx1I hTy0I hTy1I hlx0 hlx1 hly0
                              hly1 (by assumption) (by assumption) (by assumption) (by assumption)
                              (by assumption) (by assumption)
                            have hLAreaN := lf_area_toNat_cw (b := lf.box) (by omega) hLfB.2.1
                              (by omega) (by omega) hLfB.2.2.2.2.1 (by omega)
                            have hRemN : (((BitVec.ofInt 64 hdr.target.xHi -
                                BitVec.ofInt 64 hdr.target.xLo) *
                                (BitVec.ofInt 64 hdr.target.yHi -
                                  BitVec.ofInt 64 hdr.target.yLo)) -
                                areaAcc).toNat = cad2dBoxAreaNat hdr.target - areaAcc.toNat := by
                              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                                  (by rw [hTotN]; exact hAreaLe)), hTotN]
                            have hGt : cad2dBoxAreaNat hdr.target - areaAcc.toNat <
                                cad2dBoxAreaNat lf.box := by
                              rw [← hRemN, ← hLAreaN]
                              simp only [BitVec.toNat_sub, BitVec.toNat_mul, Nat.add_mod_mod]
                              assumption
                            exact fail6_iff_cw fun hOk => by
                              have hSumLe := leavesAreaSum_take_le_cw leaves (i.toNat + 1)
                              rw [leavesAreaSum_take_succ_cw leaves i.toNat hiLt,
                                ← hAreaEq, hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hSumLe
                              change areaAcc.toNat + cad2dBoxAreaNat lf.box ≤
                                cad2dBoxAreaNat hdr.target at hSumLe; omega
                        ftactic =>
                          have hLfB := lf_box_bounds_cw hTx0I hTx1I hTy0I hTy1I hlx0 hlx1 hly0
                            hly1 (by assumption) (by assumption) (by assumption) (by assumption)
                            (by assumption) (by assumption)
                          have hLAreaN := lf_area_toNat_cw (b := lf.box) (by omega) hLfB.2.1
                            (by omega) (by omega) hLfB.2.2.2.2.1 (by omega)
                          have hRemN : (((BitVec.ofInt 64 hdr.target.xHi -
                              BitVec.ofInt 64 hdr.target.xLo) *
                              (BitVec.ofInt 64 hdr.target.yHi - BitVec.ofInt 64 hdr.target.yLo)) -
                              areaAcc).toNat = cad2dBoxAreaNat hdr.target - areaAcc.toNat := by
                            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                                (by rw [hTotN]; exact hAreaLe)), hTotN]
                          have hLe : ¬ (cad2dBoxAreaNat hdr.target - areaAcc.toNat <
                              cad2dBoxAreaNat lf.box) := by
                            rw [← hRemN, ← hLAreaN]
                            simp only [BitVec.toNat_sub, BitVec.toNat_mul, Nat.add_mod_mod]
                            assumption
                          have hAreaNextLe : areaAcc.toNat + cad2dBoxAreaNat lf.box ≤
                              cad2dBoxAreaNat hdr.target := by omega
                          have hAreaNextN : (areaAcc +
                              (BitVec.ofInt 64 lf.box.xHi - BitVec.ofInt 64 lf.box.xLo) *
                              (BitVec.ofInt 64 lf.box.yHi - BitVec.ofInt 64 lf.box.yLo)).toNat =
                              cad2dLeavesAreaSum (leaves.take (i.toNat + 1)) := by
                            rw [BitVec.toNat_add, hLAreaN, Nat.mod_eq_of_lt (by omega),
                              hAreaEq, leavesAreaSum_take_succ_cw leaves i.toNat hiLt]
                          sym =>
                            ftactic => apply wp_load64_cw hL.2.2.2.2.2.2.2.1
                            fsteps_nogrp
                            ftactic =>
                              apply wp_join_group (ts := [])
                                (P := fun _ ml =>
                                  ml = m ∧ Cad2DQuadLeafOk pool barriers hdr.target
                                    hdr.scaleShift lf)
                              · rintro _Jl ⟨⟩ ml ⟨rfl, hLfOk⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hi1 := bv64_add1_toNat_cw (x := i)
                                        (by unfold cad2dMaxLeaves at hLle; omega)
                                      rw [hi1]; omega
                                  · ftactic =>
                                      have hi1 := bv64_add1_toNat_cw (x := i)
                                        (by unfold cad2dMaxLeaves at hLle; omega)
                                      refine ⟨rfl, by rw [hi1]; omega,
                                        by rw [hi1]; exact hAreaNextN,
                                        by rw [hAreaNextN, leavesAreaSum_take_succ_cw leaves
                                             i.toNat hiLt, ← hAreaEq]; exact hAreaNextLe,
                                        fun k hk hki => ?_⟩
                                      rw [hi1] at hki
                                      by_cases hke : k = i.toNat
                                      · subst hke; exact hLfOk
                                      · exact hPrev k hk (by omega)
                              · intro Jl hJl
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hSt1 : lf.status = cad2dLeafValid :=
                                        (bv64_ofNat_eq_iff_cw hL.2.2.2.1 (by decide)).mp
                                          (by assumption)
                                      apply wp_call_of_spec; apply hBoxInv
                                      dsimp only [vals, Arg.val, bqCad2dCheckBoxSignInvSpec]
                                      refine ⟨pool, barriers, lf.box, rfl, rfl,
                                        hArrP, hArrB, hL.1, ?_⟩
                                      intro rb hrb hiffb
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact Or.inr rfl
                                        · ftactic =>
                                            exact fail6_iff_cw fun hOk => by
                                              rcases (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                                  i.toNat hiLt).2.2.2.2.2.2 with
                                                  ⟨_, hSI⟩ | ⟨hInv, _⟩
                                              · exact (by assumption : rb ≠ 1#64)
                                                  (hiffb.mpr (by rw [hShN]; exact hSI))
                                              · rw [hSt1] at hInv
                                                rcases hInv with h | h <;> cases h
                                        · ftactic =>
                                            have hSI := hiffb.mp (by assumption)
                                            rw [hShN] at hSI
                                            exact ⟨rfl, hLfB.1, hLfB.2.1, hLfB.2.2.1,
                                              hLfB.2.2.2.1, hLfB.2.2.2.2.1, hLfB.2.2.2.2.2,
                                              Or.inl ⟨hSt1, hSI⟩⟩
                                  · ftactic =>
                                      apply wp_join_group (ts := [])
                                        (P := fun _ ml => ml = m ∧
                                          (lf.status = cad2dLeafInvalid ∨
                                            lf.status = cad2dLeafAllInvalid))
                                      · rintro _Ji ⟨⟩ ml ⟨hml, hStInv⟩; subst ml
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            apply wp_call_of_spec; apply hInvLeaf
                                            dsimp only [vals, Arg.val, bqCad2dCheckInvalidLeafSpec]
                                            refine ⟨pool, barriers, hdr, lf, rfl, rfl,
                                              hArrP, hArrB, hHdr, hL, ?_⟩
                                            intro ri hri hiffi
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact Or.inr rfl
                                              · ftactic =>
                                                  exact fail6_iff_cw fun hOk => by
                                                    rcases (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                                        i.toNat hiLt).2.2.2.2.2.2 with
                                                        ⟨h1, _⟩ | hInvPay
                                                    · rcases hStInv with h | h <;>
                                                        (rw [h1] at h; cases h)
                                                    · exact (by assumption : ri ≠ 1#64)
                                                        (hiffi.mpr ⟨hPle, hBle, hShLe, hInvPay⟩)
                                              · ftactic =>
                                                  have hInvOk := hiffi.mp (by assumption)
                                                  exact ⟨rfl, hLfB.1, hLfB.2.1, hLfB.2.2.1,
                                                    hLfB.2.2.2.1, hLfB.2.2.2.2.1, hLfB.2.2.2.2.2,
                                                    Or.inr hInvOk.2.2.2⟩
                                      · intro Ji hJi
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have h0 : lf.status = cad2dLeafInvalid :=
                                                (bv64_ofNat_eq_iff_cw hL.2.2.2.1 (by decide)).mp
                                                  (by assumption)
                                              exact ⟨rfl, Or.inl h0⟩
                                          · ftactic =>
                                              have h2 : lf.status = cad2dLeafAllInvalid :=
                                                (bv64_ofNat_eq_iff_cw hL.2.2.2.1 (by decide)).mp
                                                  (by assumption)
                                              exact ⟨rfl, Or.inr h2⟩
                                          · ftactic => exact Or.inr rfl
                                          · ftactic =>
                                              have hNe1 : lf.status ≠ cad2dLeafValid := fun h1 =>
                                                (by assumption : BitVec.ofNat 64 lf.status ≠ 1)
                                                  ((bv64_ofNat_eq_iff_cw hL.2.2.2.1
                                                    (by decide)).mpr h1)
                                              have hNe0 : lf.status ≠ cad2dLeafInvalid := fun h0 =>
                                                (by assumption : BitVec.ofNat 64 lf.status ≠ 0)
                                                  ((bv64_ofNat_eq_iff_cw hL.2.2.2.1
                                                    (by decide)).mpr h0)
                                              have hNe2 : lf.status ≠ cad2dLeafAllInvalid :=
                                                fun h2 =>
                                                  (by assumption : BitVec.ofNat 64 lf.status ≠ 2)
                                                    ((bv64_ofNat_eq_iff_cw hL.2.2.2.1
                                                      (by decide)).mpr h2)
                                              exact fail6_iff_cw fun hOk => by
                                                rcases (hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                                    i.toNat hiLt).2.2.2.2.2.2 with
                                                    ⟨h1, _⟩ | ⟨h0 | h2, _⟩
                                                · exact hNe1 h1
                                                · exact hNe0 h0
                                                · exact hNe2 h2
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hiEq : i.toNat = leaves.length := by omega
                      rw [hiEq, List.take_length] at hAreaEq
                      exact fail6_iff_cw fun hOk => by
                        apply (by assumption : areaAcc ≠ _)
                        apply BitVec.eq_of_toNat_eq
                        rw [hAreaEq, hTotN]; exact hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  · ftactic => exact Or.inl rfl
                  · ftactic =>
                      have hiEq : i.toNat = leaves.length := by omega
                      have hAreaTot : cad2dLeavesAreaSum leaves = cad2dBoxAreaNat hdr.target := by
                        have hBv : areaAcc = (BitVec.ofInt 64 hdr.target.xHi -
                            BitVec.ofInt 64 hdr.target.xLo) *
                            (BitVec.ofInt 64 hdr.target.yHi - BitVec.ofInt 64 hdr.target.yLo) := by
                          assumption
                        have hn := congrArg BitVec.toNat hBv
                        rw [hAreaEq, hiEq, List.take_length, hTotN] at hn; exact hn
                      exact ⟨fun _ => ⟨hPpos, hPle, hBpos, hBle, hShLe, hLpos, hLle, hNlEq,
                        hTB.1, hTB.2.1, hTB.2.2.1, hTB.2.2.2.1, hTB.2.2.2.2.1, hTB.2.2.2.2.2,
                        hDisjOk, hAreaTot, fun k hk => hPrev k hk (by omega)⟩, fun _ => rfl⟩

#assert_std3 bq_cad2d_check_quadtree_cover_wp

/-! ## 5. `bq_cad2d_check_all_wp` (`17`) -/

public theorem bq_cad2d_check_all_wp (Γ : Env)
    (hBar : Γ.Has "bq_cad2d_check_barriers" bqCad2dCheckBarriersSpec)
    (hFib : Γ.Has "bq_cad2d_check_fiber_lift" bqCad2dCheckFiberLiftSpec)
    (hQuad : Γ.Has "bq_cad2d_check_quadtree_cover" bqCad2dCheckQuadtreeCoverSpec) :
    ∀ xs m Q X, bqCad2dCheckAllSpec xs m Q X →
      Func.wp Γ bq_cad2d_check_all.body xs m Q X := by
  dsimp [bq_cad2d_check_all]
  rintro ⟨certPtr, poolPtr, barPtr, spansPtr, leavesPtr, ⟨⟩⟩ m Q X
    ⟨cert, pool, barriers, spans, leaves, hNpEq, hNbEq, hCert, hArrP, hArrB, hSpCond, hLfCond, hQ⟩
  have hShN := bv64_ofNat_toNat_cw hCert.2.2.1
  have hMdN := bv64_ofNat_toNat_cw hCert.2.2.2.1
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hMaxM : (3 : BitVec 64).toNat = cad2dModeAll := rfl
  unfold Func.wp bq_cad2d_check_all_body
  sym =>
    ftactic => apply wp_load64_cw hCert.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cw hCert.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cw hCert.2.2.2.2.2.2.1
    fsteps_nogrp
    ftactic => apply wp_load64_cw hCert.2.2.2.2.2.2.2.1
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cw fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : cert.modeFlags = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 cert.modeFlags = 0)
          rwa [hMdN] at hn
        exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_cw fun hOk => by have := hOk.2.2.2.2.1; omega
    ftactic =>
      have hShLe : cert.scaleShift ≤ cad2dMaxShift := by omega
      have hMdPos : 1 ≤ cert.modeFlags := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 cert.modeFlags ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hMdN]; change cert.modeFlags = 0; omega))
      have hMdLe : cert.modeFlags ≤ cad2dModeAll := by omega
      apply wp_call_of_spec; apply hBar
      dsimp only [vals, Arg.val, bqCad2dCheckBarriersSpec]
      refine ⟨pool, barriers, by rw [hNpEq], by rw [hNbEq], hArrP, hArrB, ?_⟩
      intro r1 hr1 hiff1
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic =>
            exact fail6_iff_cw fun hOk =>
              (by assumption : r1 ≠ 1#64) (hiff1.mpr hOk.2.2.2.2.2.1)
        ftactic =>
          have hBarOk : Cad2DBarriersOk pool barriers := hiff1.mp (by assumption)
          apply wp_join_group (ts := [])
            (P := fun _ ml =>
              ml = m ∧ (cert.modeFlags % 2 = 1 →
                cert.fiberHdr.scaleShift = cert.scaleShift ∧
                Cad2DFiberLiftOk pool barriers cert.fiberHdr spans))
          · rintro _J1 ⟨⟩ ml ⟨hml, hFibRes⟩; subst ml
            apply wp_join_group (ts := [])
              (P := fun _ ml =>
                ml = m ∧ (cert.modeFlags / 2 = 1 →
                  cert.quadHdr.scaleShift = cert.scaleShift ∧
                  Cad2DQuadCoverOk pool barriers cert.quadHdr leaves))
            · rintro _J2 ⟨⟩ ml ⟨hml, hQuadRes⟩; subst ml
              apply wp_join_group (ts := [])
                (P := fun _ ml =>
                  ml = m ∧ (cert.modeFlags = cad2dModeAll →
                    cert.quadHdr.target.xLo ≤ cert.fiberHdr.xSample ∧
                    cert.fiberHdr.xSample ≤ cert.quadHdr.target.xHi ∧
                    cert.fiberHdr.yDomLo = cert.quadHdr.target.yLo ∧
                    cert.fiberHdr.yDomHi = cert.quadHdr.target.yHi))
              · rintro _J3 ⟨⟩ ml ⟨hml, hLinkRes⟩; subst ml
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Or.inl rfl
                  · ftactic =>
                      exact ⟨fun _ => ⟨hNpEq, hNbEq, hShLe, hMdPos, hMdLe, hBarOk,
                        hFibRes, hQuadRes, hLinkRes⟩, fun _ => rfl⟩
              · intro J3 hJ3
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hMd3 : cert.modeFlags = cad2dModeAll :=
                        (bv64_ofNat_eq_iff_cw hCert.2.2.2.1 (by decide)).mp (by assumption)
                      have hFibH := hCert.2.2.2.2.2.2.2.2.1
                      have hQuadH := hCert.2.2.2.2.2.2.2.2.2
                      have hFxI := bv64_ofInt_toInt_cw hFibH.1
                      have hFy0I := bv64_ofInt_toInt_cw hFibH.2.1
                      have hFy1I := bv64_ofInt_toInt_cw hFibH.2.2.1
                      have hTx0I := bv64_ofInt_toInt_cw hQuadH.1.1
                      have hTx1I := bv64_ofInt_toInt_cw hQuadH.1.2.1
                      have hTy0I := bv64_ofInt_toInt_cw hQuadH.1.2.2.1
                      have hTy1I := bv64_ofInt_toInt_cw hQuadH.1.2.2.2.1
                      have hLdFx : loadVal m i64 (certPtr + 32#64) =
                          some (BitVec.ofInt 64 cert.fiberHdr.xSample) :=
                        hFibH.2.2.2.2.2.2.2.2.1
                      have hLdFy0 : loadVal m i64 (certPtr + 40#64) =
                          some (BitVec.ofInt 64 cert.fiberHdr.yDomLo) := by
                        have h := hFibH.2.2.2.2.2.2.2.2.2.1
                        have ha : certPtr + 32#64 + 8#64 = certPtr + 40#64 := by
                          rw [BitVec.add_assoc]; rfl
                        rwa [ha] at h
                      have hLdFy1 : loadVal m i64 (certPtr + 48#64) =
                          some (BitVec.ofInt 64 cert.fiberHdr.yDomHi) := by
                        have h := hFibH.2.2.2.2.2.2.2.2.2.2.1
                        have ha : certPtr + 32#64 + 16#64 = certPtr + 48#64 := by
                          rw [BitVec.add_assoc]; rfl
                        rwa [ha] at h
                      have hLdTx0 : loadVal m i64 (certPtr + 96#64) =
                          some (BitVec.ofInt 64 cert.quadHdr.target.xLo) :=
                        hQuadH.1.2.2.2.2.1
                      have hLdTx1 : loadVal m i64 (certPtr + 104#64) =
                          some (BitVec.ofInt 64 cert.quadHdr.target.xHi) := by
                        have h := hQuadH.1.2.2.2.2.2.1
                        have ha : certPtr + 96#64 + 8#64 = certPtr + 104#64 := by
                          rw [BitVec.add_assoc]; rfl
                        rwa [ha] at h
                      have hLdTy0 : loadVal m i64 (certPtr + 112#64) =
                          some (BitVec.ofInt 64 cert.quadHdr.target.yLo) := by
                        have h := hQuadH.1.2.2.2.2.2.2.1
                        have ha : certPtr + 96#64 + 16#64 = certPtr + 112#64 := by
                          rw [BitVec.add_assoc]; rfl
                        rwa [ha] at h
                      have hLdTy1 : loadVal m i64 (certPtr + 120#64) =
                          some (BitVec.ofInt 64 cert.quadHdr.target.yHi) := by
                        have h := hQuadH.1.2.2.2.2.2.2.2
                        have ha : certPtr + 96#64 + 24#64 = certPtr + 120#64 := by
                          rw [BitVec.add_assoc]; rfl
                        rwa [ha] at h
                      sym =>
                        ftactic => apply wp_load64_cw hLdFx
                        fsteps_nogrp
                        ftactic => apply wp_load64_cw hLdFy0
                        fsteps_nogrp
                        ftactic => apply wp_load64_cw hLdFy1
                        fsteps_nogrp
                        ftactic => apply wp_load64_cw hLdTx0
                        fsteps_nogrp
                        ftactic => apply wp_load64_cw hLdTx1
                        fsteps_nogrp
                        ftactic => apply wp_load64_cw hLdTy0
                        fsteps_nogrp
                        ftactic => apply wp_load64_cw hLdTy1
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                              (BitVec.ofInt 64 cert.fiberHdr.xSample).slt
                                (BitVec.ofInt 64 cert.quadHdr.target.xLo) = true)
                            rw [hFxI, hTx0I] at h
                            exact fail6_iff_cw fun hOk => by
                              have := (hOk.2.2.2.2.2.2.2.2 hMd3).1; omega
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                              (BitVec.ofInt 64 cert.quadHdr.target.xHi).slt
                                (BitVec.ofInt 64 cert.fiberHdr.xSample) = true)
                            rw [hFxI, hTx1I] at h
                            exact fail6_iff_cw fun hOk => by
                              have := (hOk.2.2.2.2.2.2.2.2 hMd3).2.1; omega
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hNe : cert.fiberHdr.yDomLo ≠ cert.quadHdr.target.yLo :=
                              fun hEq =>
                                (by assumption : BitVec.ofInt 64 _ ≠ BitVec.ofInt 64 _)
                                  ((bv64_ofInt_eq_iff_cw hFibH.2.1 hQuadH.1.2.2.1).mpr hEq)
                            exact fail6_iff_cw fun hOk =>
                              hNe (hOk.2.2.2.2.2.2.2.2 hMd3).2.2.1
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hNe : cert.fiberHdr.yDomHi ≠ cert.quadHdr.target.yHi :=
                              fun hEq =>
                                (by assumption : BitVec.ofInt 64 _ ≠ BitVec.ofInt 64 _)
                                  ((bv64_ofInt_eq_iff_cw hFibH.2.2.1 hQuadH.1.2.2.2.1).mpr hEq)
                            exact fail6_iff_cw fun hOk =>
                              hNe (hOk.2.2.2.2.2.2.2.2 hMd3).2.2.2
                        · ftactic =>
                            have h1 := bv64_slt_false_cw
                              (a := BitVec.ofInt 64 cert.fiberHdr.xSample)
                              (b := BitVec.ofInt 64 cert.quadHdr.target.xLo) (by assumption)
                            have h2 := bv64_slt_false_cw
                              (a := BitVec.ofInt 64 cert.quadHdr.target.xHi)
                              (b := BitVec.ofInt 64 cert.fiberHdr.xSample) (by assumption)
                            rw [hFxI, hTx0I] at h1; rw [hFxI, hTx1I] at h2
                            have h3 : cert.fiberHdr.yDomLo = cert.quadHdr.target.yLo :=
                              (bv64_ofInt_eq_iff_cw hFibH.2.1 hQuadH.1.2.2.1).mp (by assumption)
                            have h4 : cert.fiberHdr.yDomHi = cert.quadHdr.target.yHi :=
                              (bv64_ofInt_eq_iff_cw hFibH.2.2.1 hQuadH.1.2.2.2.1).mp
                                (by assumption)
                            exact ⟨rfl, fun _ => ⟨h1, h2, h3, h4⟩⟩
                  · ftactic =>
                      have hNe3 : cert.modeFlags ≠ cad2dModeAll := fun h3 =>
                        (by assumption : BitVec.ofNat 64 cert.modeFlags ≠ 3)
                          ((bv64_ofNat_eq_iff_cw hCert.2.2.2.1 (by decide)).mpr h3)
                      exact ⟨rfl, fun h3 => absurd h3 hNe3⟩
            · intro J2 hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hBit1 : cert.modeFlags / 2 = 1 := by
                      have hne : cert.modeFlags / 2 ≠ 0 := fun h0 =>
                        (by assumption : (BitVec.ofNat 64 cert.modeFlags &&& 2#64) ≠ 0)
                          ((bv64_mode_bit1_cw (by unfold cad2dModeAll at hMdLe; omega)).mpr h0)
                      unfold cad2dModeAll at hMdLe; omega
                    have hQuadH := hCert.2.2.2.2.2.2.2.2.2
                    have hLfArr := hLfCond hBit1
                    have hLoadQSh : loadVal m i64 (certPtr + 128#64) =
                        some (BitVec.ofNat 64 cert.quadHdr.scaleShift) := by
                      have h := hQuadH.2.2.2.2.2.1
                      have hAdd : certPtr + 96#64 + 32#64 = certPtr + 128#64 := by
                        rw [BitVec.add_assoc]; rfl
                      rwa [hAdd] at h
                    sym =>
                      ftactic => apply wp_load64_cw hLoadQSh
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hNe : cert.quadHdr.scaleShift ≠ cert.scaleShift := fun hEq =>
                            (by assumption : BitVec.ofNat 64 _ ≠ BitVec.ofNat 64 _)
                              ((bv64_ofNat_eq_iff_cw hQuadH.2.1 hCert.2.2.1).mpr hEq)
                          exact fail6_iff_cw fun hOk =>
                            hNe (hOk.2.2.2.2.2.2.2.1 hBit1).1
                      ftactic =>
                        have hQShEq : cert.quadHdr.scaleShift = cert.scaleShift :=
                          (bv64_ofNat_eq_iff_cw hQuadH.2.1 hCert.2.2.1).mp (by assumption)
                        apply wp_call_of_spec; apply hQuad
                        dsimp only [vals, Arg.val, bqCad2dCheckQuadtreeCoverSpec]
                        refine ⟨pool, barriers, cert.quadHdr, leaves,
                          by rw [hNpEq], by rw [hNbEq], hLfArr.1,
                          hArrP, hArrB, hQuadH, hLfArr.2, ?_⟩
                        intro r3 hr3 hiff3
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              exact fail6_iff_cw fun hOk =>
                                (by assumption : r3 ≠ 1#64)
                                  (hiff3.mpr (hOk.2.2.2.2.2.2.2.1 hBit1).2)
                          · ftactic =>
                              exact ⟨rfl, fun _ => ⟨hQShEq, hiff3.mp (by assumption)⟩⟩
                · ftactic =>
                    have hBit0 : cert.modeFlags / 2 = 0 :=
                      (bv64_mode_bit1_cw (by unfold cad2dModeAll at hMdLe; omega)).mp
                        (by assumption)
                    exact ⟨rfl, fun h1 => by omega⟩
          · intro J1 hJ1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hBit0 : cert.modeFlags % 2 = 1 := by
                    have hne : cert.modeFlags % 2 ≠ 0 := fun h0 =>
                      (by assumption : (BitVec.ofNat 64 cert.modeFlags &&& 1#64) ≠ 0)
                        ((bv64_mode_bit0_cw (by unfold cad2dModeAll at hMdLe; omega)).mpr h0)
                    omega
                  have hFibH := hCert.2.2.2.2.2.2.2.2.1
                  have hSpArr := hSpCond hBit0
                  have hLoadFSh : loadVal m i64 (certPtr + 56#64) =
                      some (BitVec.ofNat 64 cert.fiberHdr.scaleShift) := by
                    have h := hFibH.2.2.2.2.2.2.2.2.2.2.2.1
                    have hAdd : certPtr + 32#64 + 24#64 = certPtr + 56#64 := by
                      rw [BitVec.add_assoc]; rfl
                    rwa [hAdd] at h
                  sym =>
                    ftactic => apply wp_load64_cw hLoadFSh
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hNe : cert.fiberHdr.scaleShift ≠ cert.scaleShift := fun hEq =>
                          (by assumption : BitVec.ofNat 64 _ ≠ BitVec.ofNat 64 _)
                            ((bv64_ofNat_eq_iff_cw hFibH.2.2.2.1 hCert.2.2.1).mpr hEq)
                        exact fail6_iff_cw fun hOk =>
                          hNe (hOk.2.2.2.2.2.2.1 hBit0).1
                    ftactic =>
                      have hFShEq : cert.fiberHdr.scaleShift = cert.scaleShift :=
                        (bv64_ofNat_eq_iff_cw hFibH.2.2.2.1 hCert.2.2.1).mp (by assumption)
                      apply wp_call_of_spec; apply hFib
                      dsimp only [vals, Arg.val, bqCad2dCheckFiberLiftSpec]
                      refine ⟨pool, barriers, cert.fiberHdr, spans,
                        by rw [hNpEq], by rw [hNbEq], hSpArr.1,
                        hArrP, hArrB, hFibH, hSpArr.2, ?_⟩
                      intro r2 hr2 hiff2
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            exact fail6_iff_cw fun hOk =>
                              (by assumption : r2 ≠ 1#64)
                                (hiff2.mpr (hOk.2.2.2.2.2.2.1 hBit0).2)
                        · ftactic =>
                            exact ⟨rfl, fun _ => ⟨hFShEq, hiff2.mp (by assumption)⟩⟩
              · ftactic =>
                  have hBit0 : cert.modeFlags % 2 = 0 :=
                    (bv64_mode_bit0_cw (by unfold cad2dModeAll at hMdLe; omega)).mp (by assumption)
                  exact ⟨rfl, fun h1 => by omega⟩

#assert_std3 bq_cad2d_check_all_wp

/-! ## 6. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`bqCad2DCertUnit`, 22 Fns) -/

@[expose] public def bqCad2DCertEnv : Env :=
  Env.ofTable bqCad2DCertSpecs

public theorem bqCad2DCertSegCert :
    SegCert [] bqCad2DCert_fns bqCad2DCertSpecs := by
  intro Γ _ hOwn
  have hFl : Γ.Has "bq_cad2d_div_floor_2s" bqCad2dDivFloor2sSpec :=
    hOwn.has (e := ⟨"bq_cad2d_div_floor_2s", [i64, i64], [i64], bqCad2dDivFloor2sSpec, false⟩)
      (by simp [bqCad2DCertSpecs]) (by xfree)
  have hCl : Γ.Has "bq_cad2d_div_ceil_2s" bqCad2dDivCeil2sSpec :=
    hOwn.has (e := ⟨"bq_cad2d_div_ceil_2s", [i64, i64], [i64], bqCad2dDivCeil2sSpec, false⟩)
      (by simp [bqCad2DCertSpecs]) (by xfree)
  have hNnLo : Γ.Has "bq_cad2d_pow_nonneg_lo" bqCad2dPowNonnegLoSpec :=
    hOwn.has (e := ⟨"bq_cad2d_pow_nonneg_lo", [i64, i64, i64], [i64],
      bqCad2dPowNonnegLoSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hNnHi : Γ.Has "bq_cad2d_pow_nonneg_hi" bqCad2dPowNonnegHiSpec :=
    hOwn.has (e := ⟨"bq_cad2d_pow_nonneg_hi", [i64, i64, i64], [i64],
      bqCad2dPowNonnegHiSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hPLo : Γ.Has "bq_cad2d_pow_lo" bqCad2dPowLoSpec :=
    hOwn.has (e := ⟨"bq_cad2d_pow_lo", [i64, i64, i64, i64], [i64], bqCad2dPowLoSpec, false⟩)
      (by simp [bqCad2DCertSpecs]) (by xfree)
  have hPHi : Γ.Has "bq_cad2d_pow_hi" bqCad2dPowHiSpec :=
    hOwn.has (e := ⟨"bq_cad2d_pow_hi", [i64, i64, i64, i64], [i64], bqCad2dPowHiSpec, false⟩)
      (by simp [bqCad2DCertSpecs]) (by xfree)
  have hMLo : Γ.Has "bq_cad2d_iv_mul_lo" bqCad2dIvMulLoSpec :=
    hOwn.has (e := ⟨"bq_cad2d_iv_mul_lo", [i64, i64, i64, i64, i64], [i64],
      bqCad2dIvMulLoSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hMHi : Γ.Has "bq_cad2d_iv_mul_hi" bqCad2dIvMulHiSpec :=
    hOwn.has (e := ⟨"bq_cad2d_iv_mul_hi", [i64, i64, i64, i64, i64], [i64],
      bqCad2dIvMulHiSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hALo : Γ.Has "bq_cad2d_acc_lo_step" bqCad2dAccLoStepSpec :=
    hOwn.has (e := ⟨"bq_cad2d_acc_lo_step", [i64, i64, i64, i64], [i64],
      bqCad2dAccLoStepSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hAHi : Γ.Has "bq_cad2d_acc_hi_step" bqCad2dAccHiStepSpec :=
    hOwn.has (e := ⟨"bq_cad2d_acc_hi_step", [i64, i64, i64, i64], [i64],
      bqCad2dAccHiStepSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hCore : Γ.Has "bq_cad2d_eval_biv_iv_core" bqCad2dEvalBivIvCoreSpec :=
    hOwn.has (e := ⟨"bq_cad2d_eval_biv_iv_core", [i64, i64, i64, i64, i64, i64], [i64],
      bqCad2dEvalBivIvCoreSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hEv : Γ.Has "bq_cad2d_eval_biv_iv" bqCad2dEvalBivIvSpec :=
    hOwn.has (e := ⟨"bq_cad2d_eval_biv_iv", [i64, i64, i64, i64], [i64],
      bqCad2dEvalBivIvSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hBar : Γ.Has "bq_cad2d_check_barriers" bqCad2dCheckBarriersSpec :=
    hOwn.has (e := ⟨"bq_cad2d_check_barriers", [i64, i64, i64, i64], [i64],
      bqCad2dCheckBarriersSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hBox : Γ.Has "bq_cad2d_check_box_sign_inv" bqCad2dCheckBoxSignInvSpec :=
    hOwn.has (e := ⟨"bq_cad2d_check_box_sign_inv", [i64, i64, i64, i64, i64, i64], [i64],
      bqCad2dCheckBoxSignInvSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hBarNz : Γ.Has "bq_cad2d_check_one_barrier_nz" bqCad2dCheckOneBarrierNzSpec :=
    hOwn.has (e := ⟨"bq_cad2d_check_one_barrier_nz", [i64, i64, i64, i64, i64], [i64],
      bqCad2dCheckOneBarrierNzSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hRootSp : Γ.Has "bq_cad2d_check_root_span" bqCad2dCheckRootSpanSpec :=
    hOwn.has (e := ⟨"bq_cad2d_check_root_span", [i64, i64, i64, i64, i64, i64], [i64],
      bqCad2dCheckRootSpanSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hOne : Γ.Has "bq_cad2d_check_one_fiber_span" bqCad2dCheckOneFiberSpanSpec :=
    hOwn.has (e := ⟨"bq_cad2d_check_one_fiber_span", [i64, i64, i64, i64, i64, i64], [i64],
      bqCad2dCheckOneFiberSpanSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hFib : Γ.Has "bq_cad2d_check_fiber_lift" bqCad2dCheckFiberLiftSpec :=
    hOwn.has (e := ⟨"bq_cad2d_check_fiber_lift", [i64, i64, i64, i64, i64, i64], [i64],
      bqCad2dCheckFiberLiftSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hDisj : Γ.Has "bq_cad2d_check_leaves_disjoint" bqCad2dCheckLeavesDisjointSpec :=
    hOwn.has (e := ⟨"bq_cad2d_check_leaves_disjoint", [i64, i64], [i64],
      bqCad2dCheckLeavesDisjointSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hInvLeaf : Γ.Has "bq_cad2d_check_invalid_leaf" bqCad2dCheckInvalidLeafSpec :=
    hOwn.has (e := ⟨"bq_cad2d_check_invalid_leaf", [i64, i64, i64, i64, i64, i64], [i64],
      bqCad2dCheckInvalidLeafSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  have hQuad : Γ.Has "bq_cad2d_check_quadtree_cover" bqCad2dCheckQuadtreeCoverSpec :=
    hOwn.has (e := ⟨"bq_cad2d_check_quadtree_cover", [i64, i64, i64, i64, i64, i64], [i64],
      bqCad2dCheckQuadtreeCoverSpec, false⟩) (by simp [bqCad2DCertSpecs]) (by xfree)
  simp only [TableImpl, bqCad2DCert_fns, bqCad2DCertSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_div_floor_2s_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_div_ceil_2s_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_pow_nonneg_lo_wp Γ hFl⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_pow_nonneg_hi_wp Γ hCl⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_pow_lo_wp Γ hNnLo hNnHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_pow_hi_wp Γ hNnLo hNnHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_iv_mul_lo_wp Γ hFl⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_iv_mul_hi_wp Γ hCl⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_acc_lo_step_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_acc_hi_step_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_eval_biv_iv_core_wp Γ hPLo hPHi hMLo hMHi hALo hAHi⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_eval_biv_iv_wp Γ hCore⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_check_barriers_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_check_box_sign_inv_wp Γ hEv⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_check_one_barrier_nz_wp Γ hCore⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_check_root_span_wp Γ hCore hBarNz⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_check_one_fiber_span_wp Γ hBarNz hRootSp⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_check_fiber_lift_wp Γ hOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_check_leaves_disjoint_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_check_invalid_leaf_wp Γ hCore hEv⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_check_quadtree_cover_wp Γ hBox hDisj hInvLeaf⟩,
    ⟨⟨rfl, rfl, rfl⟩, bq_cad2d_check_all_wp Γ hBar hFib hQuad⟩,
    trivial⟩

public theorem bqCad2DCertMod_checkAcyclic : bqCad2DCertMod.checkAcyclic = true := by
  decide +kernel

public theorem bqCad2DCert_allFns_wf : AllFns Fn.Wf bqCad2DCertMod.fns := by
  simp only [AllFns, bqCad2DCertMod, bqCad2DCert_fns]
  exact ⟨bq_cad2d_div_floor_2s_wf, bq_cad2d_div_ceil_2s_wf,
    bq_cad2d_pow_nonneg_lo_wf, bq_cad2d_pow_nonneg_hi_wf,
    bq_cad2d_pow_lo_wf, bq_cad2d_pow_hi_wf,
    bq_cad2d_iv_mul_lo_wf, bq_cad2d_iv_mul_hi_wf,
    bq_cad2d_acc_lo_step_wf, bq_cad2d_acc_hi_step_wf,
    bq_cad2d_eval_biv_iv_core_wf, bq_cad2d_eval_biv_iv_wf,
    bq_cad2d_check_barriers_wf, bq_cad2d_check_box_sign_inv_wf,
    bq_cad2d_check_one_barrier_nz_wf, bq_cad2d_check_root_span_wf,
    bq_cad2d_check_one_fiber_span_wf,
    bq_cad2d_check_fiber_lift_wf, bq_cad2d_check_leaves_disjoint_wf,
    bq_cad2d_check_invalid_leaf_wf, bq_cad2d_check_quadtree_cover_wf,
    bq_cad2d_check_all_wf, trivial⟩

public theorem bqCad2DCertSpecs_sigs :
    bqCad2DCertSpecs.map SpecEntry.sig = bqCad2DCertMod.fns.map Fn.sig := by
  rfl

public theorem bqCad2DCertMod_ok :
    ModuleOk bqCad2DCertEnv bqCad2DCertMod :=
  ModuleOk.ofCanonicalSigs bqCad2DCertMod_checkAcyclic bqCad2DCert_allFns_wf
    bqCad2DCertSpecs_sigs fun Γ hSat => bqCad2DCertSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def bqCad2DCertUnit : QbeUnit :=
  ⟨bqCad2DCertMod, bqCad2DCertEnv, bqCad2DCertMod_ok⟩

#assert_std3 bqCad2DCertEnv
#assert_std3 bqCad2DCertSegCert
#assert_std3 bqCad2DCertMod_checkAcyclic
#assert_std3 bqCad2DCert_allFns_wf
#assert_std3 bqCad2DCertSpecs_sigs
#assert_std3 bqCad2DCertMod_ok
#assert_std3 bqCad2DCertUnit

end LeanQbe.T.Examples.BRep.Query.Proofs
