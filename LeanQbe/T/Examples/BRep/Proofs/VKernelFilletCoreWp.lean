/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelFillet
public import LeanQbe.T.Examples.BRep.Spec.VKernelFillet
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Core WP Proofs (`1`–`9`) for Stage V5b Rolling-Ball Fillet Producer
  (`BRep/Proofs/VKernelFilletCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `1`–`9`:
1. `vkFillet_check_plane_wp`
2. `vkFillet_check_box_wp`
3. `vkFillet_plane_plane_cyl_wp`
4. `vkFillet_plane_cyl_torus_wp`
5. `vkFillet_3plane_sphere_wp`
6. `vkFillet_check_cyl_g1_cert_wp`
7. `vkFillet_check_torus_g1_cert_wp`
8. `vkFillet_check_sphere_g1_cert_wp`
9. `vkFillet_eval_rounded_box_sdf_sign_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelFillet
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Reusable Load/Store, `array64` Sequential Store, & BitVec Helpers -/

public theorem vkFillet_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkFillet_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkFillet_wp_store64_eq {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v v' a : BitVec 64} {k : Expr Val Cont rs}
    (hv : v = v') (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := hv ▸ ⟨hok, hk⟩

public theorem vkFillet_wp_store64_arg {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i64} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v.val)) :
    wp Γ Q X (Expr.store (t := i64) v (Arg.var a) k) m := ⟨hok, hk⟩

/-- Sequential store memory update at `base + off`, `base + (off + 8)`, ... -/
@[expose] public def vkFilletStoreSeq (m : Mem 64) (base : BitVec 64) (off : Nat) :
    List (BitVec 64) → Mem 64
  | [] => m
  | v :: vs => vkFilletStoreSeq (storeMem m i64 (base + BitVec.ofNat 64 off) v) base (off + 8) vs

/-- Sequential store validity predicate matching `vkFilletStoreSeq`. -/
@[expose] public def vkFilletStoreSeqOk (m : Mem 64) (base : BitVec 64) (off : Nat) :
    List (BitVec 64) → Prop
  | [] => True
  | v :: vs =>
    storeOk m i64 (base + BitVec.ofNat 64 off) ∧
    vkFilletStoreSeqOk (storeMem m i64 (base + BitVec.ofNat 64 off) v) base (off + 8) vs

private theorem bv64_add_off8 (base : BitVec 64) (off : Nat) :
    base + BitVec.ofNat 64 off + (8 : BitVec 64) = base + BitVec.ofNat 64 (off + 8) := by
  rw [BitVec.add_assoc]; congr 1
  change BitVec.ofNat 64 off + BitVec.ofNat 64 8 = BitVec.ofNat 64 (off + 8)
  rw [← BitVec.ofNat_add]

public theorem vkFillet_array64_storeSeq {base : BitVec 64} {off : Nat}
    {ws vs : List (BitVec 64)} (hlen : ws.length = vs.length)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 (base + BitVec.ofNat 64 off) ws ⋆ R) m) :
    vkFilletStoreSeqOk m base off vs ∧
    (array64 (base + BitVec.ofNat 64 off) vs ⋆ R) (vkFilletStoreSeq m base off vs) := by
  induction ws generalizing off vs m R with
  | nil =>
    cases vs with
    | nil => exact ⟨trivial, hm⟩
    | cons _ _ => cases hlen
  | cons w ws ih =>
    cases vs with
    | nil => cases hlen
    | cons v vs =>
      simp only [array64] at hm
      obtain ⟨hok, hm1⟩ := store_cell64 v
        (fperm% hm : (cell64 (base + BitVec.ofNat 64 off) w ⋆
          (array64 (base + BitVec.ofNat 64 off + (8 : BitVec 64)) ws ⋆ R)) m)
      rw [bv64_add_off8] at hm1
      obtain ⟨hRestOk, hRestM⟩ := ih (off := off + 8) (Nat.succ.inj hlen)
        (fperm% hm1 : (array64 (base + BitVec.ofNat 64 (off + 8)) ws ⋆
          (cell64 (base + BitVec.ofNat 64 off) v ⋆ R)) _)
      refine ⟨⟨hok, hRestOk⟩, ?_⟩
      simp only [array64, vkFilletStoreSeq]; rw [bv64_add_off8]; fperm hRestM

public theorem vkFillet_array64_storeSeq0 {base : BitVec 64} {ws vs : List (BitVec 64)}
    (hlen : ws.length = vs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base ws ⋆ R) m) :
    vkFilletStoreSeqOk m base 0 vs ∧
    (array64 base vs ⋆ R) (vkFilletStoreSeq m base 0 vs) := by
  have hm' : (array64 (base + BitVec.ofNat 64 0) ws ⋆ R) m := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hm
  have h := vkFillet_array64_storeSeq hlen hm'
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h

public theorem vkFillet_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem vkFillet_bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem vkFillet_bv64_ofInt_toInt {v : Int} (hv : vkFilletInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem vkFillet_bv64_toInt_inRange (x : BitVec 64) : vkFilletInI64Range x.toInt :=
  ⟨x.le_toInt, x.toInt_lt⟩

public theorem vkFillet_bv64_in62 {v B : Int} (h : -B ≤ v ∧ v ≤ B) (hB : B ≤ 2 ^ 62) :
    vkFilletInI64Range v := by unfold vkFilletInI64Range; omega

public theorem vkFillet_bv64_ofInt_eq_iff {a b : Int}
    (ha : vkFilletInI64Range a) (hb : vkFilletInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h
               rwa [vkFillet_bv64_ofInt_toInt ha, vkFillet_bv64_ofInt_toInt hb] at hi,
   fun h => by subst h; rfl⟩

public theorem vkFillet_bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem vkFillet_bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem vkFillet_bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

public theorem vkFillet_bv64_zero_sub (a : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  change BitVec.ofInt 64 0 - BitVec.ofInt 64 a = _
  rw [vkFillet_bv64_ofInt_sub, Int.zero_sub]

public theorem vkFillet_bv64_slt_true {a b : BitVec 64} :
    a.slt b = true ↔ a.toInt < b.toInt := BitVec.slt_iff_toInt_lt

public theorem vkFillet_bv64_slt_false {a b : BitVec 64} :
    a.slt b = false ↔ b.toInt ≤ a.toInt := by
  rw [← Bool.not_eq_true, BitVec.slt_iff_toInt_lt, Int.not_lt]

public theorem vkFillet_bv64_sle_true {a b : BitVec 64} :
    a.sle b = true ↔ a.toInt ≤ b.toInt := BitVec.sle_iff_toInt_le

public theorem vkFillet_bv64_sle_false {a b : BitVec 64} :
    a.sle b = false ↔ b.toInt < a.toInt := by
  rw [← Bool.not_eq_true, BitVec.sle_iff_toInt_le, Int.not_le]

private theorem bv64_shift_le_iff_vkf {v : Int} (hv : vkFilletInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have htoInt : (BitVec.ofInt 64 v).toInt = v := vkFillet_bv64_ofInt_toInt hv
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  generalize hn : (BitVec.ofInt 64 v).toNat = n at htoInt ⊢
  have hlt64 : n < 2 ^ 64 := hn ▸ (BitVec.ofInt 64 v).isLt
  split at htoInt
  case isTrue h2 =>
    subst htoInt
    have hn63 : n < 2 ^ 63 :=
      Nat.lt_of_mul_lt_mul_left (a := 2) (by rw [show 2 * 2 ^ 63 = 2 ^ 64 from rfl]; exact h2)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add hn63 hB) (by decide)),
        Nat.two_mul, Nat.add_le_add_iff_right]
    exact ⟨fun h => ⟨by omega, Int.ofNat_le.mpr h⟩, fun h => Int.ofNat_le.mp h.2⟩
  case isFalse h2 =>
    subst htoInt
    have hn63 : 2 ^ 63 ≤ n :=
      Nat.le_of_mul_le_mul_left (c := 2)
        (by rw [show 2 * 2 ^ 63 = 2 ^ 64 from rfl]; exact Nat.le_of_not_lt h2) (by decide)
    let M : Int := ((2 ^ 64 : Nat) : Int)
    by_cases hwrap : n + B < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hwrap]
      have hgt : 2 * B < n + B := by omega
      refine ⟨fun hle => absurd hgt (Nat.not_lt.mpr hle), fun ⟨hlo, _⟩ => ?_⟩
      omega
    · have hwle : 2 ^ 64 ≤ n + B := Nat.le_of_not_lt hwrap
      have hsubLt : n + B - 2 ^ 64 < B := by omega
      rw [Nat.mod_eq_sub_mod hwle,
          Nat.mod_eq_of_lt (Nat.lt_trans hsubLt (Nat.lt_trans hB (by decide)))]
      exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

public theorem vkFillet_bv64_shift_ok {v : Int} (hv : vkFilletInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  have h1 : (BitVec.ofNat 64 (2 * B)).toNat = 2 * B :=
    vkFillet_bv64_ofNat_toNat (by omega)
  have h2 : (BitVec.ofNat 64 B).toNat = B :=
    vkFillet_bv64_ofNat_toNat (by omega)
  rw [h1, h2] at h
  exact (bv64_shift_le_iff_vkf hv hB).mp (Nat.le_of_not_lt h)

public theorem vkFillet_bv64_shift_fail {v : Int} (hv : vkFilletInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60)
    (h : BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have h1 : (BitVec.ofNat 64 (2 * B)).toNat = 2 * B :=
    vkFillet_bv64_ofNat_toNat (by omega)
  have h2 : (BitVec.ofNat 64 B).toNat = B :=
    vkFillet_bv64_ofNat_toNat (by omega)
  rw [h1, h2] at h
  exact fun hb => Nat.not_lt.mpr ((bv64_shift_le_iff_vkf hv hB).mpr hb) h

public theorem vkFillet_fail6_iff {P : Prop} (hN : ¬ P) : (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

public theorem vkFillet_fail5_iff {P : Prop} (hN : ¬ P) : (5#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

private theorem planeRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {pl : VkFilletPlaneModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkFilletPlaneRoAt p pl mR) :
    VkFilletPlaneRoAt p pl m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, l0, l1, l2, l3, l4⟩
  exact ⟨h0, h1, h2, h3, h4, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4⟩

private theorem torusInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {inp : VkFilletTorusInModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkFilletTorusInRoAt p inp mR) :
    VkFilletTorusInRoAt p inp m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7⟩

private theorem bv64_eq_sign_iff {x : BitVec 64} :
    (x = 1#64 ∨ x = (0#64 - 1#64)) ↔ vkFilletValidSign x.toInt := by
  unfold vkFilletValidSign
  have h1 : (1#64 : BitVec 64) = BitVec.ofInt 64 1 := rfl
  have hm1 : ((0#64 : BitVec 64) - 1#64) = BitVec.ofInt 64 (-1) := rfl
  conv =>
    lhs
    rw [← BitVec.ofInt_toInt (x := x), hm1, h1]
  rw [vkFillet_bv64_ofInt_eq_iff (vkFillet_bv64_toInt_inRange x) ⟨by decide, by decide⟩,
    vkFillet_bv64_ofInt_eq_iff (vkFillet_bv64_toInt_inRange x) ⟨by decide, by decide⟩]

private theorem bv64_ofInt_eq_sign_iff {v : Int} (hv : vkFilletInI64Range v) :
    (BitVec.ofInt 64 v = 1#64 ∨ BitVec.ofInt 64 v = (0#64 - 1#64)) ↔ vkFilletValidSign v := by
  have h := bv64_eq_sign_iff (x := BitVec.ofInt 64 v)
  rwa [vkFillet_bv64_ofInt_toInt hv] at h

private theorem bv64_validRadius_of_slt {x : BitVec 64}
    (hlo : x.slt 1#64 = false) (hhi : (65536#64 : BitVec 64).slt x = false) :
    vkFilletValidRadius x.toInt :=
  ⟨vkFillet_bv64_slt_false.mp hlo, vkFillet_bv64_slt_false.mp hhi⟩

private theorem wp_join_group_0_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_group (fun _ m' => m = m' ∧ P) (fun J _ _ ⟨hEq, hP⟩ => hEq ▸ hbody J hP)
    (fun J hJ => hentry J fun hP => hJ () m ⟨rfl, hP⟩)

local macro "fstep_sign_bv " v:term:arg " fail " hf:term:arg " get " gs:term:arg
    " as " hname:ident : tactic =>
  `(tactic| (
    apply wp_join_group_0_mem (vkFilletValidSign ($v).toInt)
    · intro _Js hJs
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact $hf fun h => by
            rcases bv64_eq_sign_iff.mpr ($gs h) with h1 | h1 <;>
              exact absurd h1 (by assumption)
      · ftactic => exact bv64_eq_sign_iff.mp (Or.inr (by assumption))
      · ftactic => exact bv64_eq_sign_iff.mp (Or.inl (by assumption))
    rintro _Js $hname))

private theorem bv64_sign_contra {v : Int} (hr : vkFilletInI64Range v)
    (h1 : BitVec.ofInt 64 v ≠ 1#64) (h2 : BitVec.ofInt 64 v ≠ BitVec.ofInt 64 (-1))
    (hs : vkFilletValidSign v) : False := by
  rcases (bv64_ofInt_eq_sign_iff hr).mpr hs with h | h
  · exact h1 h
  · exact h2 h

local macro "fstep_sign_int " v:term:arg " rng " hr:term:arg " fail " hf:term:arg
    " get " gs:term:arg " as " hn:ident : tactic =>
  `(tactic| (
    apply wp_join_group_0_mem (vkFilletValidSign ($v))
    · intro _Js hJs
      sym =>
      fsteps_nogrp
      · ftactic => exact $hf fun h => bv64_sign_contra $hr (by assumption) (by assumption) ($gs h)
      · ftactic => exact (bv64_ofInt_eq_sign_iff $hr).mp (Or.inr (by assumption))
      · ftactic => exact (bv64_ofInt_eq_sign_iff $hr).mp (Or.inl (by assumption))
    rintro _Js $hn))

private theorem bv64_slt_lo_contra (lo : BitVec 64) {x : BitVec 64} (h : x.slt lo = true)
    (hle : lo.toInt ≤ x.toInt) : False :=
  Int.not_lt.mpr hle (vkFillet_bv64_slt_true.mp h)

private theorem bv64_slt_hi_contra (hi : BitVec 64) {x : BitVec 64} (h : hi.slt x = true)
    (hle : x.toInt ≤ hi.toInt) : False :=
  Int.not_lt.mpr hle (vkFillet_bv64_slt_true.mp h)

private theorem bv64_ofInt_slt_lo_contra (lo : BitVec 64) {v : Int} (hv : vkFilletInI64Range v)
    (h : (BitVec.ofInt 64 v).slt lo = true) (hle : lo.toInt ≤ v) : False :=
  bv64_slt_lo_contra lo h (by rwa [vkFillet_bv64_ofInt_toInt hv])

private theorem bv64_ofInt_slt_hi_contra (hi : BitVec 64) {v : Int} (hv : vkFilletInI64Range v)
    (h : hi.slt (BitVec.ofInt 64 v) = true) (hle : v ≤ hi.toInt) : False :=
  bv64_slt_hi_contra hi h (by rwa [vkFillet_bv64_ofInt_toInt hv])

private theorem vkFillet_wp_load_ne_ret6 {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {P : Prop} {v r : Int} {e a : BitVec 64} {k : Expr Val Cont [i64]}
    (hFail : ¬ P → Q (6#64, ()) m)
    (hld : loadVal m i64 a = some (BitVec.ofInt 64 v)) (he : e = BitVec.ofInt 64 r)
    (hvr : vkFilletInI64Range v) (hrr : vkFilletInI64Range r) (hP : P → v = r)
    (hk : v = r → wp Γ Q X k m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) fun x =>
      Expr.let_ (Op.mk (rs := [Ty.bool]) (sig := [i64, i64])
        (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var x, Arg.var e, ())) fun p =>
      Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm 6#64, ())) k) m := by
  refine ⟨BitVec.ofInt 64 v, hld, ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact fun h => (by assumption : BitVec.ofInt 64 v ≠ e) (by rw [he, hP h])
  ftactic =>
  exact hk ((vkFillet_bv64_ofInt_eq_iff hvr hrr).mp (by rw [← he]; assumption))

/-! ## 2. Function 1: `vkFillet_check_plane_wp` -/

public theorem vkFillet_check_plane_wp (Γ : Env) :
    ∀ xs m Q X, vkFilletCheckPlaneSpec xs m Q X →
      Func.wp Γ brep_vkfillet_check_plane.body xs m Q X := by
  dsimp only [brep_vkfillet_check_plane]
  rintro ⟨plPtr, ⟨⟩⟩ m Q X ⟨pl, ⟨hxR, hyR, hzR, hsR, hdR, lx, ly, lz, ls, ld⟩, hQ⟩
  have hFail : ¬ pl.Valid → Q (6#64, ()) m :=
    fun hN => hQ 6#64 (Or.inr rfl) (vkFillet_fail6_iff hN)
  have hOk : pl.Valid → Q (1#64, ()) m :=
    fun hV => hQ 1#64 (Or.inl rfl) ⟨fun _ => hV, fun _ => rfl⟩
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_check_plane_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ly
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ls
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ld
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hxR (B := 128) (by decide) (by assumption) ⟨h.1, h.2.1⟩
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hyR (B := 128) (by decide) (by assumption) ⟨h.2.2.1, h.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hzR (B := 128) (by decide) (by assumption)
          ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · ftactic =>
      exact hFail fun h => bv64_ofInt_slt_lo_contra 1#64 hsR (by assumption) h.2.2.2.2.2.2.1
  · ftactic =>
      exact hFail fun h => bv64_ofInt_slt_hi_contra 128#64 hsR (by assumption) h.2.2.2.2.2.2.2.1
  · ftactic =>
      rename_i hgx hgy hgz hsl hsh
      have hxB := vkFillet_bv64_shift_ok hxR (B := 128) (by decide) hgx
      have hyB := vkFillet_bv64_shift_ok hyR (B := 128) (by decide) hgy
      have hzB := vkFillet_bv64_shift_ok hzR (B := 128) (by decide) hgz
      have hsLo : 1 ≤ pl.normS := by
        have := vkFillet_bv64_slt_false.mp hsl; rwa [vkFillet_bv64_ofInt_toInt hsR] at this
      have hsHi : pl.normS ≤ 128 := by
        have := vkFillet_bv64_slt_false.mp hsh; rwa [vkFillet_bv64_ofInt_toInt hsR] at this
      have hSqB := vkFillet_plane_normSq_in_i64 hxB hyB hzB ⟨hsLo, hsHi⟩
      exact hFail fun h => hc (by
        rw [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add, vkFillet_bv64_ofInt_add,
          h.2.2.2.2.2.2.2.2.1])
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hdR (B := 16777216) (by decide) (by assumption)
          ⟨h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  ftactic =>
  rename_i hgx hgy hgz hsl hsh heq
  have hxB := vkFillet_bv64_shift_ok hxR (B := 128) (by decide) hgx
  have hyB := vkFillet_bv64_shift_ok hyR (B := 128) (by decide) hgy
  have hzB := vkFillet_bv64_shift_ok hzR (B := 128) (by decide) hgz
  have hsLo : 1 ≤ pl.normS := by
    have := vkFillet_bv64_slt_false.mp hsl; rwa [vkFillet_bv64_ofInt_toInt hsR] at this
  have hsHi : pl.normS ≤ 128 := by
    have := vkFillet_bv64_slt_false.mp hsh; rwa [vkFillet_bv64_ofInt_toInt hsR] at this
  have hSqB := vkFillet_plane_normSq_in_i64 hxB hyB hzB ⟨hsLo, hsHi⟩
  have hSq : pl.nx * pl.nx + pl.ny * pl.ny + pl.nz * pl.nz = pl.normS * pl.normS := by
    rw [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul,
      vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add, vkFillet_bv64_ofInt_add] at heq
    exact (vkFillet_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp heq
  have hdB := vkFillet_bv64_shift_ok hdR (B := 16777216) (by decide) hc
  exact hOk ⟨hxB.1, hxB.2, hyB.1, hyB.2, hzB.1, hzB.2, hsLo, hsHi, hSq, hdB.1, hdB.2⟩

/-! ## 3. Function 2: `vkFillet_check_box_wp` -/

public theorem vkFillet_check_box_wp (Γ : Env) :
    ∀ xs m Q X, vkFilletCheckBoxSpec xs m Q X →
      Func.wp Γ brep_vkfillet_check_box.body xs m Q X := by
  dsimp only [brep_vkfillet_check_box]
  rintro ⟨boxPtr, ⟨⟩⟩ m Q X ⟨b, ⟨hx0R, hx1R, hy0R, hy1R, hz0R, hz1R, hrR, hmd64,
    lx0, lx1, ly0, ly1, lz0, lz1, lr, lmd⟩, hQ⟩
  have hFail : ¬ b.Valid → Q (6#64, ()) m :=
    fun hN => hQ 6#64 (Or.inr rfl) (vkFillet_fail6_iff hN)
  have hOk : b.Valid → Q (1#64, ()) m :=
    fun hV => hQ 1#64 (Or.inl rfl) ⟨fun _ => hV, fun _ => rfl⟩
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_check_box_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lx0
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lx1
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ly0
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ly1
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lz0
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lz1
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lr
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lmd
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => vkFillet_bv64_shift_fail hx0R (B := 65536) (by decide)
        (by assumption) h.1
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hx1R (B := 65536) (by decide) (by assumption) h.2.1
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hy0R (B := 65536) (by decide) (by assumption) h.2.2.1
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hy1R (B := 65536) (by decide) (by assumption) h.2.2.2.1
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hz0R (B := 65536) (by decide) (by assumption) h.2.2.2.2.1
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hz1R (B := 65536) (by decide) (by assumption) h.2.2.2.2.2.1
  · ftactic =>
      exact hFail fun h => by
        have := vkFillet_bv64_sle_true.mp (by assumption)
        rw [vkFillet_bv64_ofInt_toInt hx1R, vkFillet_bv64_ofInt_toInt hx0R] at this
        have := h.2.2.2.2.2.2.1; omega
  · ftactic =>
      exact hFail fun h => by
        have := vkFillet_bv64_sle_true.mp (by assumption)
        rw [vkFillet_bv64_ofInt_toInt hy1R, vkFillet_bv64_ofInt_toInt hy0R] at this
        have := h.2.2.2.2.2.2.2.1; omega
  · ftactic =>
      exact hFail fun h => by
        have := vkFillet_bv64_sle_true.mp (by assumption)
        rw [vkFillet_bv64_ofInt_toInt hz1R, vkFillet_bv64_ofInt_toInt hz0R] at this
        have := h.2.2.2.2.2.2.2.2.1; omega
  · ftactic =>
      exact hFail fun h => bv64_ofInt_slt_lo_contra 1#64 hrR (by assumption) h.2.2.2.2.2.2.2.2.2.1.1
  · ftactic =>
      exact hFail fun h =>
        bv64_ofInt_slt_hi_contra 65536#64 hrR (by assumption) h.2.2.2.2.2.2.2.2.2.1.2
  · ftactic =>
      exact hFail fun h => by
        have hmd := h.2.2.2.2.2.2.2.2.2.2.1
        have hlt : 2 < b.mode := by
          have : 2 < b.mode % 2 ^ 64 := by assumption
          rwa [Nat.mod_eq_of_lt hmd64] at this
        omega
  ftactic =>
  rename_i hgx0 hgx1 hgy0 hgy1 hgz0 hgz1 hsx hsy hsz hrl hrh
  have hx0B := vkFillet_bv64_shift_ok hx0R (B := 65536) (by decide) hgx0
  have hx1B := vkFillet_bv64_shift_ok hx1R (B := 65536) (by decide) hgx1
  have hy0B := vkFillet_bv64_shift_ok hy0R (B := 65536) (by decide) hgy0
  have hy1B := vkFillet_bv64_shift_ok hy1R (B := 65536) (by decide) hgy1
  have hz0B := vkFillet_bv64_shift_ok hz0R (B := 65536) (by decide) hgz0
  have hz1B := vkFillet_bv64_shift_ok hz1R (B := 65536) (by decide) hgz1
  have hxLt : b.x0 < b.x1 := by
    have := vkFillet_bv64_sle_false.mp hsx
    rwa [vkFillet_bv64_ofInt_toInt hx1R, vkFillet_bv64_ofInt_toInt hx0R] at this
  have hyLt : b.y0 < b.y1 := by
    have := vkFillet_bv64_sle_false.mp hsy
    rwa [vkFillet_bv64_ofInt_toInt hy1R, vkFillet_bv64_ofInt_toInt hy0R] at this
  have hzLt : b.z0 < b.z1 := by
    have := vkFillet_bv64_sle_false.mp hsz
    rwa [vkFillet_bv64_ofInt_toInt hz1R, vkFillet_bv64_ofInt_toInt hz0R] at this
  have hrLo : 1 ≤ b.r := by
    have := vkFillet_bv64_slt_false.mp hrl; rwa [vkFillet_bv64_ofInt_toInt hrR] at this
  have hrHi : b.r ≤ 65536 := by
    have := vkFillet_bv64_slt_false.mp hrh; rwa [vkFillet_bv64_ofInt_toInt hrR] at this
  have hmdLe : b.mode ≤ 2 := by
    have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
    rw [h2, Nat.mod_eq_of_lt hmd64] at hc; omega
  have hr2Eq : BitVec.ofInt 64 b.r + BitVec.ofInt 64 b.r = BitVec.ofInt 64 (2 * b.r) := by
    rw [vkFillet_bv64_ofInt_add]; congr 1; omega
  have hdxEq : BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.x0 = BitVec.ofInt 64 (b.x1 - b.x0) :=
    vkFillet_bv64_ofInt_sub _ _
  have hdyEq : BitVec.ofInt 64 b.y1 - BitVec.ofInt 64 b.y0 = BitVec.ofInt 64 (b.y1 - b.y0) :=
    vkFillet_bv64_ofInt_sub _ _
  have hdzEq : BitVec.ofInt 64 b.z1 - BitVec.ofInt 64 b.z0 = BitVec.ofInt 64 (b.z1 - b.z0) :=
    vkFillet_bv64_ofInt_sub _ _
  have hR2 : vkFilletInI64Range (2 * b.r) := ⟨by omega, by omega⟩
  have hDx : vkFilletInI64Range (b.x1 - b.x0) := ⟨by omega, by omega⟩
  have hDy : vkFilletInI64Range (b.y1 - b.y0) := ⟨by omega, by omega⟩
  have hDz : vkFilletInI64Range (b.z1 - b.z0) := ⟨by omega, by omega⟩
  apply wp_join_group (ts := []) (P := fun () m1 => m = m1 ∧ b.Valid)
  · rintro _J ⟨⟩ m1 ⟨rfl, hV⟩
    sym => fsteps_nogrp; ftactic => exact hOk hV
  · intro J hJ
    sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hne0
        have hmdNe : b.mode ≠ 0 := fun h0 => hne0 (h0 ▸ rfl)
        exact hFail fun h => by
          have := vkFillet_bv64_sle_true.mp hc
          rw [hr2Eq, hdxEq, vkFillet_bv64_ofInt_toInt hR2, vkFillet_bv64_ofInt_toInt hDx] at this
          have := (h.2.2.2.2.2.2.2.2.2.2.2 hmdNe).1; omega
    · ftactic =>
        rename_i hne0 _
        have hmdNe : b.mode ≠ 0 := fun h0 => hne0 (h0 ▸ rfl)
        exact hFail fun h => by
          have := vkFillet_bv64_sle_true.mp hc
          rw [hr2Eq, hdyEq, vkFillet_bv64_ofInt_toInt hR2, vkFillet_bv64_ofInt_toInt hDy] at this
          have := (h.2.2.2.2.2.2.2.2.2.2.2 hmdNe).2.1; omega
    · ftactic =>
        rename_i hne0 _ _
        have hmdNe : b.mode ≠ 0 := fun h0 => hne0 (h0 ▸ rfl)
        exact hFail fun h => by
          have := vkFillet_bv64_sle_true.mp hc
          rw [hr2Eq, hdzEq, vkFillet_bv64_ofInt_toInt hR2, vkFillet_bv64_ofInt_toInt hDz] at this
          have := (h.2.2.2.2.2.2.2.2.2.2.2 hmdNe).2.2; omega
    · ftactic =>
        rename_i _ hrxF hryF
        have hrx : 2 * b.r < b.x1 - b.x0 := by
          have := vkFillet_bv64_sle_false.mp hrxF
          rwa [hr2Eq, hdxEq, vkFillet_bv64_ofInt_toInt hR2, vkFillet_bv64_ofInt_toInt hDx] at this
        have hry : 2 * b.r < b.y1 - b.y0 := by
          have := vkFillet_bv64_sle_false.mp hryF
          rwa [hr2Eq, hdyEq, vkFillet_bv64_ofInt_toInt hR2, vkFillet_bv64_ofInt_toInt hDy] at this
        have hrz : 2 * b.r < b.z1 - b.z0 := by
          have := vkFillet_bv64_sle_false.mp hc
          rwa [hr2Eq, hdzEq, vkFillet_bv64_ofInt_toInt hR2, vkFillet_bv64_ofInt_toInt hDz] at this
        exact ⟨rfl, hx0B, hx1B, hy0B, hy1B, hz0B, hz1B, hxLt, hyLt, hzLt, ⟨hrLo, hrHi⟩,
          hmdLe, fun _ => ⟨hrx, hry, hrz⟩⟩
    ftactic =>
    have hmd0 : b.mode = 0 := by
      have h1 := congrArg BitVec.toNat (hc : BitVec.ofNat 64 b.mode = 0#64)
      rwa [vkFillet_bv64_ofNat_toNat hmd64] at h1
    exact ⟨rfl, hx0B, hx1B, hy0B, hy1B, hz0B, hz1B, hxLt, hyLt, hzLt, ⟨hrLo, hrHi⟩,
      hmdLe, fun h => absurd hmd0 h⟩

/-! ## 4. Function 3: `vkFillet_plane_plane_cyl_wp` -/

public theorem vkFillet_plane_plane_cyl_wp (Γ : Env)
    (hPl : Γ.Has "brep_vkfillet_check_plane" vkFilletCheckPlaneSpec) :
    ∀ xs m Q X, vkFilletPlanePlaneCylSpec xs m Q X →
      Func.wp Γ brep_vkfillet_plane_plane_cyl.body xs m Q X := by
  dsimp only [brep_vkfillet_plane_plane_cyl]
  rintro ⟨p1Ptr, p2Ptr, rBv, cvxBv, outPtr, ⟨⟩⟩ m Q X ⟨p1, p2, R, hm0, hRro, hQ⟩
  have hp1Ro := planeRoAt_frame hm0 (fun mR h => (hRro mR h).1)
  have hp2Ro := planeRoAt_frame hm0 (fun mR h => (hRro mR h).2)
  let P := VkFilletPlanePlaneCylValid p1 p2 rBv.toInt cvxBv.toInt
  have hFail : ¬ P → Q (6#64, ()) m := fun hN =>
    hQ 6#64 m (Or.inr rfl) (vkFillet_fail6_iff hN) (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOk : ∀ m', P →
      (VkFilletCylOutAt outPtr (vkFilletComputePlanePlaneCyl p1 p2 rBv.toInt cvxBv.toInt) ⋆ R) m' →
      Q (1#64, ()) m' := fun m' hP hm' =>
    hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩ (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_plane_plane_cyl_body]
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hPl; dsimp only [vals, Arg.val, vkFilletCheckPlaneSpec]
  refine ⟨p1, hp1Ro, fun rc1 _ hIff1 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc1 ≠ 1#64) (hIff1.mpr h.1)
  ftactic =>
  have hp1V : p1.Valid := hIff1.mp (by assumption)
  apply wp_call_of_spec; apply hPl; dsimp only [vals, Arg.val, vkFilletCheckPlaneSpec]
  refine ⟨p2, hp2Ro, fun rc2 _ hIff2 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc2 ≠ 1#64) (hIff2.mpr h.2.1)
  · ftactic => exact hFail fun h => bv64_slt_lo_contra 1#64 (by assumption) h.2.2.1.1
  · ftactic => exact hFail fun h => bv64_slt_hi_contra 65536#64 (by assumption) h.2.2.1.2
  ftactic =>
  rename_i _ hrc2 hrl
  have hp2V : p2.Valid := hIff2.mp hrc2
  have hrOk : vkFilletValidRadius rBv.toInt := bv64_validRadius_of_slt hrl hc
  fstep_sign_bv cvxBv fail hFail get (fun h => h.2.2.2.1) as hcvxOk
  rcases hp1Ro with ⟨_, _, _, _, _, l1x, l1y, l1z, l1s, l1d⟩
  rcases hp2Ro with ⟨_, _, _, _, _, l2x, l2y, l2z, l2s, l2d⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1s
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1d
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2s
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2d
  ftactic =>
  let axI := p1.ny * p2.nz - p1.nz * p2.ny
  let ayI := p1.nz * p2.nx - p1.nx * p2.nz
  let azI := p1.nx * p2.ny - p1.ny * p2.nx
  let denI := axI * axI + ayI * ayI + azI * azI
  have hDenBv :
      (BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nz -
        BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.ny) *
      (BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nz -
        BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.ny) +
      (BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.nx -
        BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.nz) *
      (BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.nx -
        BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.nz) +
      (BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.ny -
        BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nx) *
      (BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.ny -
        BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nx) = BitVec.ofInt 64 denI := by
    simp only [denI, axI, ayI, azI, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub,
      vkFillet_bv64_ofInt_add]
  have hDenR : vkFilletInI64Range denI := by
    rcases hp1V with ⟨h1x1, h1x2, h1y1, h1y2, h1z1, h1z2, _, _, _, _, _⟩
    rcases hp2V with ⟨h2x1, h2x2, h2y1, h2y2, h2z1, h2z2, _, _, _, _, _⟩
    unfold vkFilletNormBound at *
    have hab : ∀ a b : Int, -128 ≤ a → a ≤ 128 → -128 ≤ b → b ≤ 128 →
        -16384 ≤ a * b ∧ a * b ≤ 16384 := by
      intro a b ha1 ha2 hb1 hb2
      have h1 := Int.mul_nonneg (show 0 ≤ 128 - a by omega) (show 0 ≤ 128 - b by omega)
      have h2 := Int.mul_nonneg (show 0 ≤ 128 + a by omega) (show 0 ≤ 128 + b by omega)
      have h3 := Int.mul_nonneg (show 0 ≤ 128 - a by omega) (show 0 ≤ 128 + b by omega)
      have h4 := Int.mul_nonneg (show 0 ≤ 128 + a by omega) (show 0 ≤ 128 - b by omega)
      constructor <;> grind
    have hsq32 : ∀ a : Int, -32768 ≤ a → a ≤ 32768 → 0 ≤ a * a ∧ a * a ≤ 1073741824 := by
      intro a ha1 ha2
      have h1 := Int.mul_nonneg (show 0 ≤ 32768 - a by omega) (show 0 ≤ 32768 + a by omega)
      have h2 : 0 ≤ a * a := by
        rcases Int.le_total 0 a with h | h
        · exact Int.mul_nonneg h h
        · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h); grind
      grind
    have := hab p1.ny p2.nz h1y1 h1y2 h2z1 h2z2; have := hab p1.nz p2.ny h1z1 h1z2 h2y1 h2y2
    have := hab p1.nz p2.nx h1z1 h1z2 h2x1 h2x2; have := hab p1.nx p2.nz h1x1 h1x2 h2z1 h2z2
    have := hab p1.nx p2.ny h1x1 h1x2 h2y1 h2y2; have := hab p1.ny p2.nx h1y1 h1y2 h2x1 h2x2
    have := hsq32 axI (by omega) (by omega); have := hsq32 ayI (by omega) (by omega)
    have := hsq32 azI (by omega) (by omega)
    unfold vkFilletInI64Range; dsimp [denI]; omega
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => by
        have hle := vkFillet_bv64_sle_true.mp (by assumption)
        have h0 : (0 : BitVec 64).toInt = 0 := rfl
        rw [hDenBv, vkFillet_bv64_ofInt_toInt hDenR, h0] at hle
        have hpos : 0 < denI := h.2.2.2.2; omega
  ftactic =>
  have hDenPos : 0 < denI := by
    have hgt := vkFillet_bv64_sle_false.mp (by assumption)
    have h0 : (0 : BitVec 64).toInt = 0 := rfl
    rwa [hDenBv, vkFillet_bv64_ofInt_toInt hDenR, h0] at hgt
  have hP : P := ⟨hp1V, hp2V, hrOk, hcvxOk, hDenPos⟩
  let outM := vkFilletComputePlanePlaneCyl p1 p2 rBv.toInt cvxBv.toInt
  have hOutB := vkFillet_planePlaneCyl_in_i64 hP
  obtain ⟨mA, mB, hu, hdj, ⟨ws, hwsLen, hArr⟩, hR⟩ := sep_iff.mp hm0
  have hmArr : (array64 outPtr ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, hArr, hR⟩
  let vs : List (BitVec 64) :=
    [ BitVec.ofNat 64 outM.surfKind, BitVec.ofInt 64 outM.orient, BitVec.ofInt 64 outM.radius
    , BitVec.ofInt 64 outM.denom, BitVec.ofInt 64 outM.c0x, BitVec.ofInt 64 outM.c0y
    , BitVec.ofInt 64 outM.c0z, BitVec.ofInt 64 outM.ax, BitVec.ofInt 64 outM.ay
    , BitVec.ofInt 64 outM.az, BitVec.ofInt 64 outM.t1x, BitVec.ofInt 64 outM.t1y
    , BitVec.ofInt 64 outM.t1z, BitVec.ofInt 64 outM.t1Denom, BitVec.ofInt 64 outM.t2x
    , BitVec.ofInt 64 outM.t2y, BitVec.ofInt 64 outM.t2z, BitVec.ofInt 64 outM.t2Denom ]
  obtain ⟨hStOk, hmFin⟩ := vkFillet_array64_storeSeq0 (vs := vs) (by simp [vs, hwsLen]) hmArr
  clear hmArr hArr hm0 l1x l1y l1z l1s l1d l2x l2y l2z l2s l2d
  simp only [vs, vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at hStOk hmFin
  rcases hStOk with ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10,
    o11, o12, o13, o14, o15, o16, o17, _⟩
  have hArith : ∀ v : BitVec 64, BitVec.ofInt 64 v.toInt = v := fun v => BitVec.ofInt_toInt (x := v)
  have hEqs :
      cvxBv = BitVec.ofInt 64 outM.orient ∧
      rBv = BitVec.ofInt 64 outM.radius ∧
      BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nz -
        BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.ny =
        BitVec.ofInt 64 outM.ax ∧
      BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.nx -
        BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.nz =
        BitVec.ofInt 64 outM.ay ∧
      BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.ny -
        BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nx =
        BitVec.ofInt 64 outM.az := by
    refine ⟨(hArith cvxBv).symm, (hArith rBv).symm, ?_, ?_, ?_⟩ <;>
      simp only [outM, vkFilletComputePlanePlaneCyl, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_sub]
  have hE1 : BitVec.ofInt 64 p1.d - cvxBv * rBv * BitVec.ofInt 64 p1.normS =
      BitVec.ofInt 64 (p1.d - cvxBv.toInt * rBv.toInt * p1.normS) := by
    conv => lhs; rw [← hArith cvxBv, ← hArith rBv]
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  have hE2 : BitVec.ofInt 64 p2.d - cvxBv * rBv * BitVec.ofInt 64 p2.normS =
      BitVec.ofInt 64 (p2.d - cvxBv.toInt * rBv.toInt * p2.normS) := by
    conv => lhs; rw [← hArith cvxBv, ← hArith rBv]
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  have hC0x : ((BitVec.ofInt 64 p1.d - cvxBv * rBv * BitVec.ofInt 64 p1.normS) *
        BitVec.ofInt 64 p2.ny -
        (BitVec.ofInt 64 p2.d - cvxBv * rBv * BitVec.ofInt 64 p2.normS) * BitVec.ofInt 64 p1.ny) *
        (BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.ny -
          BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nx) -
      ((BitVec.ofInt 64 p1.d - cvxBv * rBv * BitVec.ofInt 64 p1.normS) * BitVec.ofInt 64 p2.nz -
        (BitVec.ofInt 64 p2.d - cvxBv * rBv * BitVec.ofInt 64 p2.normS) * BitVec.ofInt 64 p1.nz) *
        (BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.nx -
          BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.nz) = BitVec.ofInt 64 outM.c0x := by
    rw [hE1, hE2, hEqs.2.2.2.1, hEqs.2.2.2.2]
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]; rfl
  have hC0y : ((BitVec.ofInt 64 p1.d - cvxBv * rBv * BitVec.ofInt 64 p1.normS) *
        BitVec.ofInt 64 p2.nz -
        (BitVec.ofInt 64 p2.d - cvxBv * rBv * BitVec.ofInt 64 p2.normS) * BitVec.ofInt 64 p1.nz) *
        (BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nz -
          BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.ny) -
      ((BitVec.ofInt 64 p1.d - cvxBv * rBv * BitVec.ofInt 64 p1.normS) * BitVec.ofInt 64 p2.nx -
        (BitVec.ofInt 64 p2.d - cvxBv * rBv * BitVec.ofInt 64 p2.normS) * BitVec.ofInt 64 p1.nx) *
        (BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.ny -
          BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nx) = BitVec.ofInt 64 outM.c0y := by
    rw [hE1, hE2, hEqs.2.2.1, hEqs.2.2.2.2]
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]; rfl
  have hC0z : ((BitVec.ofInt 64 p1.d - cvxBv * rBv * BitVec.ofInt 64 p1.normS) *
        BitVec.ofInt 64 p2.nx -
        (BitVec.ofInt 64 p2.d - cvxBv * rBv * BitVec.ofInt 64 p2.normS) * BitVec.ofInt 64 p1.nx) *
        (BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.nx -
          BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.nz) -
      ((BitVec.ofInt 64 p1.d - cvxBv * rBv * BitVec.ofInt 64 p1.normS) * BitVec.ofInt 64 p2.ny -
        (BitVec.ofInt 64 p2.d - cvxBv * rBv * BitVec.ofInt 64 p2.normS) * BitVec.ofInt 64 p1.ny) *
        (BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nz -
          BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.ny) = BitVec.ofInt 64 outM.c0z := by
    rw [hE1, hE2, hEqs.2.2.1, hEqs.2.2.2.1]
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]; rfl
  have hK1 : cvxBv * rBv * BitVec.ofInt 64 denI =
      BitVec.ofInt 64 (cvxBv.toInt * rBv.toInt * outM.denom) := by
    conv => lhs; rw [← hArith cvxBv, ← hArith rBv]
    simp only [vkFillet_bv64_ofInt_mul]; rfl
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o0
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hEqs.1 o1
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hEqs.2.1 o2
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hDenBv o3
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hC0x o4
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hC0y o5
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hC0z o6
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hEqs.2.2.1 o7
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hEqs.2.2.2.1 o8
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hEqs.2.2.2.2 o9
  fsteps_nogrp; ftactic =>
    apply vkFillet_wp_store64_eq (by
      rw [hC0x, hDenBv, hK1, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_add]) o10
  fsteps_nogrp; ftactic =>
    apply vkFillet_wp_store64_eq (by
      rw [hC0y, hDenBv, hK1, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_add]) o11
  fsteps_nogrp; ftactic =>
    apply vkFillet_wp_store64_eq (by
      rw [hC0z, hDenBv, hK1, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_add]) o12
  fsteps_nogrp; ftactic =>
    apply vkFillet_wp_store64_eq (by rw [hDenBv, vkFillet_bv64_ofInt_mul]) o13
  fsteps_nogrp; ftactic =>
    apply vkFillet_wp_store64_eq (by
      rw [hC0x, hDenBv, hK1, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_add]) o14
  fsteps_nogrp; ftactic =>
    apply vkFillet_wp_store64_eq (by
      rw [hC0y, hDenBv, hK1, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_add]) o15
  fsteps_nogrp; ftactic =>
    apply vkFillet_wp_store64_eq (by
      rw [hC0z, hDenBv, hK1, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul,
        vkFillet_bv64_ofInt_add]) o16
  fsteps_nogrp; ftactic =>
    apply vkFillet_wp_store64_eq (by rw [hDenBv, vkFillet_bv64_ofInt_mul]) o17
  fsteps_nogrp; ftactic =>
  apply hOk _ hP
  obtain ⟨mA', mB', hu', hdj', hA', hB'⟩ := sep_iff.mp hmFin
  refine sep_iff.mpr ⟨mA', mB', hu', hdj', ?_, hB'⟩
  refine ⟨show 2 < 2 ^ 64 from by decide, vkFillet_bv64_toInt_inRange cvxBv,
    vkFillet_bv64_toInt_inRange rBv,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hA'⟩

/-! ## 5. Function 4: `vkFillet_plane_cyl_torus_wp` -/

public theorem vkFillet_plane_cyl_torus_wp (Γ : Env) :
    ∀ xs m Q X, vkFilletPlaneCylTorusSpec xs m Q X →
      Func.wp Γ brep_vkfillet_plane_cyl_torus.body xs m Q X := by
  dsimp only [brep_vkfillet_plane_cyl_torus]
  rintro ⟨inPtr, outPtr, ⟨⟩⟩ m Q X ⟨inp, R, hm0, hRro, hQ⟩
  have hInRo := torusInRoAt_frame hm0 hRro
  rcases hInRo with ⟨hz0R, hpnzR, hcxR, hcyR, hrcR, hcoutR, hrR, hcvxR,
    lz0, lpnz, lcx, lcy, lrc, lcout, lr, lcvx⟩
  let P := VkFilletTorusInValid inp
  have hFail : ¬ P → Q (6#64, ()) m := fun hN =>
    hQ 6#64 m (Or.inr rfl) (vkFillet_fail6_iff hN) (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOk : ∀ m', P →
      (VkFilletTorusOutAt outPtr (vkFilletComputePlaneCylTorus inp) ⋆ R) m' →
      Q (1#64, ()) m' := fun m' hP hm' =>
    hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩ (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_plane_cyl_torus_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lz0
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lpnz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lrc
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcout
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lr
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcvx
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hz0R (B := 65536) (by decide) (by assumption) h.1
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hcxR (B := 65536) (by decide) (by assumption) h.2.1
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hcyR (B := 65536) (by decide) (by assumption) h.2.2.1
  · ftactic => exact hFail fun h => bv64_ofInt_slt_lo_contra 1#64 hrcR (by assumption) h.2.2.2.1.1
  · ftactic =>
      exact hFail fun h => bv64_ofInt_slt_hi_contra 65536#64 hrcR (by assumption) h.2.2.2.1.2
  · ftactic => exact hFail fun h => bv64_ofInt_slt_lo_contra 1#64 hrR (by assumption) h.2.2.2.2.1.1
  · ftactic =>
      exact hFail fun h => bv64_ofInt_slt_hi_contra 65536#64 hrR (by assumption) h.2.2.2.2.1.2
  ftactic =>
  rename_i hgz0 hgcx hgcy hrcl hrch hrl
  have hz0B := vkFillet_bv64_shift_ok hz0R (B := 65536) (by decide) hgz0
  have hcxB := vkFillet_bv64_shift_ok hcxR (B := 65536) (by decide) hgcx
  have hcyB := vkFillet_bv64_shift_ok hcyR (B := 65536) (by decide) hgcy
  have hrcLo : 1 ≤ inp.rCyl := by
    have := vkFillet_bv64_slt_false.mp hrcl; rwa [vkFillet_bv64_ofInt_toInt hrcR] at this
  have hrcHi : inp.rCyl ≤ 65536 := by
    have := vkFillet_bv64_slt_false.mp hrch; rwa [vkFillet_bv64_ofInt_toInt hrcR] at this
  have hrLo : 1 ≤ inp.radius := by
    have := vkFillet_bv64_slt_false.mp hrl; rwa [vkFillet_bv64_ofInt_toInt hrR] at this
  have hrHi : inp.radius ≤ 65536 := by
    have := vkFillet_bv64_slt_false.mp hc; rwa [vkFillet_bv64_ofInt_toInt hrR] at this
  fstep_sign_int inp.planeNz rng hpnzR fail hFail get (fun h => h.2.2.2.2.2.1) as hpnzOk
  fstep_sign_int inp.cylOut rng hcoutR fail hFail get (fun h => h.2.2.2.2.2.2.1) as hcoutOk
  fstep_sign_int inp.convex rng hcvxR fail hFail get (fun h => h.2.2.2.2.2.2.2.1) as hcvxOk
  let rmajI := inp.rCyl - inp.convex * inp.cylOut * inp.radius
  have hRmajBv : BitVec.ofInt 64 inp.rCyl -
      BitVec.ofInt 64 inp.convex * BitVec.ofInt 64 inp.cylOut * BitVec.ofInt 64 inp.radius =
      BitVec.ofInt 64 rmajI := by
    simp only [rmajI, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  have hRmajR : vkFilletInI64Range rmajI := by
    unfold vkFilletValidSign at hcvxOk hcoutOk; unfold vkFilletInI64Range
    rcases hcvxOk with h1 | h1 <;> rcases hcoutOk with h2 | h2 <;>
      simp only [rmajI, h1, h2] <;> omega
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => by
        have hle := vkFillet_bv64_sle_true.mp (by assumption)
        rw [hRmajBv, vkFillet_bv64_ofInt_toInt hRmajR, vkFillet_bv64_ofInt_toInt hrR] at hle
        have := h.2.2.2.2.2.2.2.2; omega
  ftactic =>
  have hNs : inp.radius < rmajI := by
    have hgt := vkFillet_bv64_sle_false.mp (by assumption)
    rwa [hRmajBv, vkFillet_bv64_ofInt_toInt hRmajR, vkFillet_bv64_ofInt_toInt hrR] at hgt
  have hP : P := ⟨hz0B, hcxB, hcyB, ⟨hrcLo, hrcHi⟩, ⟨hrLo, hrHi⟩, hpnzOk, hcoutOk, hcvxOk, hNs⟩
  let outM := vkFilletComputePlaneCylTorus inp
  have hOutB := vkFillet_planeCylTorus_in_i64 hP
  obtain ⟨mA, mB, hu, hdj, ⟨ws, hwsLen, hArr⟩, hR⟩ := sep_iff.mp hm0
  have hmArr : (array64 outPtr ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, hArr, hR⟩
  let vs : List (BitVec 64) :=
    [ BitVec.ofNat 64 outM.surfKind, BitVec.ofInt 64 outM.orient, BitVec.ofInt 64 outM.cx
    , BitVec.ofInt 64 outM.cy, BitVec.ofInt 64 outM.cz, BitVec.ofInt 64 outM.rMaj
    , BitVec.ofInt 64 outM.rMin, BitVec.ofInt 64 outM.ring1Z, BitVec.ofInt 64 outM.ring1Rho
    , BitVec.ofInt 64 outM.ring2Z, BitVec.ofInt 64 outM.ring2Rho, BitVec.ofInt 64 outM.planeNz
    , BitVec.ofInt 64 outM.cylOut, BitVec.ofNat 64 outM.nonSpindle
    , BitVec.ofNat 64 outM.pad0, BitVec.ofNat 64 outM.pad1 ]
  obtain ⟨hStOk, hmFin⟩ := vkFillet_array64_storeSeq0 (vs := vs) (by simp [vs, hwsLen]) hmArr
  clear hmArr hArr hm0 lz0 lpnz lcx lcy lrc lcout lr lcvx
  simp only [vs, vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at hStOk hmFin
  rcases hStOk with ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, _⟩
  have hCzBv : BitVec.ofInt 64 inp.z0 -
      BitVec.ofInt 64 inp.convex * BitVec.ofInt 64 inp.planeNz * BitVec.ofInt 64 inp.radius =
      BitVec.ofInt 64 outM.cz := by
    simp only [outM, vkFilletComputePlaneCylTorus, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o0
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o1
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o2
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o3
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hCzBv o4
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hRmajBv o5
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o6
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o7
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hRmajBv o8
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hCzBv o9
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o10
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o11
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o12
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o13
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o14
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o15
  fsteps_nogrp; ftactic =>
  apply hOk _ hP
  obtain ⟨mA', mB', hu', hdj', hA', hB'⟩ := sep_iff.mp hmFin
  refine sep_iff.mpr ⟨mA', mB', hu', hdj', ?_, hB'⟩
  have hCzRng : vkFilletInI64Range outM.cz :=
    vkFillet_bv64_in62 ⟨hOutB.1, hOutB.2.1⟩ (by decide)
  have hRmRng : vkFilletInI64Range outM.rMaj :=
    vkFillet_bv64_in62 ⟨Int.le_trans (by decide) (Int.le_of_lt hOutB.2.2.1), hOutB.2.2.2.1⟩
      (by decide)
  exact ⟨show 5 < 2 ^ 64 from by decide, hcvxR, hcxR, hcyR, hCzRng, hRmRng, hrR,
    hz0R, hRmRng, hCzRng, hrcR, hpnzR, hcoutR,
    show 1 < 2 ^ 64 from by decide, show 0 < 2 ^ 64 from by decide,
    show 0 < 2 ^ 64 from by decide, hA'⟩

/-! ## 6. Function 5: `vkFillet_3plane_sphere_wp` -/

private theorem det3_in_i64_of_valid {p1 p2 p3 : VkFilletPlaneModel}
    (hp1 : p1.Valid) (hp2 : p2.Valid) (hp3 : p3.Valid) :
    vkFilletInI64Range (vkFillet3PlaneDet p1 p2 p3) := by
  rcases hp1 with ⟨h1x1, h1x2, h1y1, h1y2, h1z1, h1z2, _, _, _, _, _⟩
  rcases hp2 with ⟨h2x1, h2x2, h2y1, h2y2, h2z1, h2z2, _, _, _, _, _⟩
  rcases hp3 with ⟨h3x1, h3x2, h3y1, h3y2, h3z1, h3z2, _, _, _, _, _⟩
  unfold vkFilletNormBound at *
  have hmul : ∀ a b A B : Int, -A ≤ a → a ≤ A → -B ≤ b → b ≤ B →
      -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
    intro a b A B ha1 ha2 hb1 hb2
    have h1 := Int.mul_nonneg (show 0 ≤ A - a by omega) (show 0 ≤ B - b by omega)
    have h2 := Int.mul_nonneg (show 0 ≤ A + a by omega) (show 0 ≤ B + b by omega)
    have h3 := Int.mul_nonneg (show 0 ≤ A - a by omega) (show 0 ≤ B + b by omega)
    have h4 := Int.mul_nonneg (show 0 ≤ A + a by omega) (show 0 ≤ B - b by omega)
    constructor <;> grind
  have := hmul p2.ny p3.nz 128 128 h2y1 h2y2 h3z1 h3z2
  have := hmul p2.nz p3.ny 128 128 h2z1 h2z2 h3y1 h3y2
  have := hmul p2.nz p3.nx 128 128 h2z1 h2z2 h3x1 h3x2
  have := hmul p2.nx p3.nz 128 128 h2x1 h2x2 h3z1 h3z2
  have := hmul p2.nx p3.ny 128 128 h2x1 h2x2 h3y1 h3y2
  have := hmul p2.ny p3.nx 128 128 h2y1 h2y2 h3x1 h3x2
  have := hmul p1.nx (p2.ny * p3.nz - p2.nz * p3.ny) 128 32768 h1x1 h1x2 (by omega) (by omega)
  have := hmul p1.ny (p2.nz * p3.nx - p2.nx * p3.nz) 128 32768 h1y1 h1y2 (by omega) (by omega)
  have := hmul p1.nz (p2.nx * p3.ny - p2.ny * p3.nx) 128 32768 h1z1 h1z2 (by omega) (by omega)
  unfold vkFilletInI64Range vkFillet3PlaneDet; omega

public theorem vkFillet_3plane_sphere_wp (Γ : Env)
    (hPl : Γ.Has "brep_vkfillet_check_plane" vkFilletCheckPlaneSpec) :
    ∀ xs m Q X, vkFillet3PlaneSphereSpec xs m Q X →
      Func.wp Γ brep_vkfillet_3plane_sphere.body xs m Q X := by
  dsimp only [brep_vkfillet_3plane_sphere]
  rintro ⟨p1Ptr, p2Ptr, p3Ptr, rBv, cvxBv, outPtr, ⟨⟩⟩ m Q X ⟨p1, p2, p3, R, hm0, hRro, hQ⟩
  have hp1Ro := planeRoAt_frame hm0 (fun mR h => (hRro mR h).1)
  have hp2Ro := planeRoAt_frame hm0 (fun mR h => (hRro mR h).2.1)
  have hp3Ro := planeRoAt_frame hm0 (fun mR h => (hRro mR h).2.2)
  let P := VkFillet3PlaneSphereValid p1 p2 p3 rBv.toInt cvxBv.toInt
  have hFail : ¬ P → Q (6#64, ()) m := fun hN =>
    hQ 6#64 m (Or.inr rfl) (vkFillet_fail6_iff hN) (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOk : ∀ m', P →
      (VkFilletSphereOutAt outPtr
        (vkFilletCompute3PlaneSphere p1 p2 p3 rBv.toInt cvxBv.toInt) ⋆ R) m' →
      Q (1#64, ()) m' := fun m' hP hm' =>
    hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩ (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_3plane_sphere_body]
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hPl; dsimp only [vals, Arg.val, vkFilletCheckPlaneSpec]
  refine ⟨p1, hp1Ro, fun rc1 _ hIff1 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc1 ≠ 1#64) (hIff1.mpr h.1)
  ftactic =>
  have hp1V : p1.Valid := hIff1.mp (by assumption)
  apply wp_call_of_spec; apply hPl; dsimp only [vals, Arg.val, vkFilletCheckPlaneSpec]
  refine ⟨p2, hp2Ro, fun rc2 _ hIff2 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc2 ≠ 1#64) (hIff2.mpr h.2.1)
  ftactic =>
  have hp2V : p2.Valid := hIff2.mp (by assumption)
  apply wp_call_of_spec; apply hPl; dsimp only [vals, Arg.val, vkFilletCheckPlaneSpec]
  refine ⟨p3, hp3Ro, fun rc3 _ hIff3 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc3 ≠ 1#64) (hIff3.mpr h.2.2.1)
  · ftactic => exact hFail fun h => bv64_slt_lo_contra 1#64 (by assumption) h.2.2.2.1.1
  · ftactic => exact hFail fun h => bv64_slt_hi_contra 65536#64 (by assumption) h.2.2.2.1.2
  ftactic =>
  rename_i _ hrc3 hrl
  have hp3V : p3.Valid := hIff3.mp hrc3
  have hrOk : vkFilletValidRadius rBv.toInt := bv64_validRadius_of_slt hrl hc
  fstep_sign_bv cvxBv fail hFail get (fun h => h.2.2.2.2.1) as hcvxOk
  rcases hp1Ro with ⟨_, _, _, _, _, l1x, l1y, l1z, l1s, l1d⟩
  rcases hp2Ro with ⟨_, _, _, _, _, l2x, l2y, l2z, l2s, l2d⟩
  rcases hp3Ro with ⟨_, _, _, _, _, l3x, l3y, l3z, l3s, l3d⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1s
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1d
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2s
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2d
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l3x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l3y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l3z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l3s
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l3d
  ftactic =>
  let detI := vkFillet3PlaneDet p1 p2 p3
  have hDetR : vkFilletInI64Range detI := det3_in_i64_of_valid hp1V hp2V hp3V
  have hDetBv :
      BitVec.ofInt 64 p1.nx *
        (BitVec.ofInt 64 p2.ny * BitVec.ofInt 64 p3.nz -
         BitVec.ofInt 64 p2.nz * BitVec.ofInt 64 p3.ny) +
      BitVec.ofInt 64 p1.ny *
        (BitVec.ofInt 64 p2.nz * BitVec.ofInt 64 p3.nx -
         BitVec.ofInt 64 p2.nx * BitVec.ofInt 64 p3.nz) +
      BitVec.ofInt 64 p1.nz *
        (BitVec.ofInt 64 p2.nx * BitVec.ofInt 64 p3.ny -
         BitVec.ofInt 64 p2.ny * BitVec.ofInt 64 p3.nx) = BitVec.ofInt 64 detI := by
    simp only [detI, vkFillet3PlaneDet, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub,
      vkFillet_bv64_ofInt_add]
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => by
        have h0 : BitVec.ofInt 64 detI = BitVec.ofInt 64 0 := by rw [← hDetBv]; assumption
        exact h.2.2.2.2.2 ((vkFillet_bv64_ofInt_eq_iff hDetR ⟨by decide, by decide⟩).mp h0)
  ftactic =>
  have hDetNe : detI ≠ 0 := fun h0 => by
    have : BitVec.ofInt 64 detI = 0#64 := h0 ▸ rfl
    rw [← hDetBv] at this; exact absurd this (by assumption)
  have hP : P := ⟨hp1V, hp2V, hp3V, hrOk, hcvxOk, hDetNe⟩
  let outM := vkFilletCompute3PlaneSphere p1 p2 p3 rBv.toInt cvxBv.toInt
  have hOutB := vkFillet_3planeSphere_in_i64 hP
  obtain ⟨mA, mB, hu, hdj, ⟨ws, hwsLen, hArr⟩, hR⟩ := sep_iff.mp hm0
  have hmArr : (array64 outPtr ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, hArr, hR⟩
  let vs : List (BitVec 64) :=
    [ BitVec.ofNat 64 outM.surfKind, BitVec.ofInt 64 outM.orient, BitVec.ofInt 64 outM.radius
    , BitVec.ofInt 64 outM.denom, BitVec.ofInt 64 outM.cx, BitVec.ofInt 64 outM.cy
    , BitVec.ofInt 64 outM.cz, BitVec.ofInt 64 outM.p1x, BitVec.ofInt 64 outM.p1y
    , BitVec.ofInt 64 outM.p1z, BitVec.ofInt 64 outM.p1Denom, BitVec.ofInt 64 outM.p2x
    , BitVec.ofInt 64 outM.p2y, BitVec.ofInt 64 outM.p2z, BitVec.ofInt 64 outM.p2Denom
    , BitVec.ofInt 64 outM.p3x, BitVec.ofInt 64 outM.p3y, BitVec.ofInt 64 outM.p3z
    , BitVec.ofInt 64 outM.p3Denom, BitVec.ofInt 64 outM.detRaw
    , BitVec.ofNat 64 outM.pad0, BitVec.ofNat 64 outM.pad1
    , BitVec.ofNat 64 outM.pad2, BitVec.ofNat 64 outM.pad3 ]
  obtain ⟨hStOk, hmFin⟩ := vkFillet_array64_storeSeq0 (vs := vs) (by simp [vs, hwsLen]) hmArr
  clear hmArr hArr hm0 l1x l1y l1z l1s l1d l2x l2y l2z l2s l2d l3x l3y l3z l3s l3d
  simp only [vs, vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at hStOk hmFin
  rcases hStOk with ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11,
    o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, _⟩
  have hArith : ∀ v : BitVec 64, BitVec.ofInt 64 v.toInt = v := fun v => BitVec.ofInt_toInt (x := v)
  have hK : cvxBv * rBv * BitVec.ofInt 64 outM.denom =
      BitVec.ofInt 64 (cvxBv.toInt * rBv.toInt * outM.denom) := by
    conv => lhs; rw [← hArith cvxBv, ← hArith rBv]
    simp only [vkFillet_bv64_ofInt_mul]
  have hC : ∀ sI cI nI : Int,
      BitVec.ofInt 64 sI * BitVec.ofInt 64 cI +
        cvxBv * rBv * BitVec.ofInt 64 outM.denom * BitVec.ofInt 64 nI =
      BitVec.ofInt 64 (sI * cI + cvxBv.toInt * rBv.toInt * outM.denom * nI) := fun sI cI nI => by
    rw [hK, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := [i64, i64, i64, i64])
    (P := fun (dBv, cxBv, cyBv, czBv, ()) m1 => m = m1 ∧
      dBv = BitVec.ofInt 64 outM.denom ∧ cxBv = BitVec.ofInt 64 outM.cx ∧
      cyBv = BitVec.ofInt 64 outM.cy ∧ czBv = BitVec.ofInt 64 outM.cz)
  · rintro _J ⟨dBv, cxBv, cyBv, czBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl, rfl⟩
    sym =>
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o0
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (hArith cvxBv).symm o1
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (hArith rBv).symm o2
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o3
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o4
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o5
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64 o6
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (hC p1.normS outM.cx p1.nx) o7
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (hC p1.normS outM.cy p1.ny) o8
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (hC p1.normS outM.cz p1.nz) o9
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (vkFillet_bv64_ofInt_mul _ _) o10
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (hC p2.normS outM.cx p2.nx) o11
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (hC p2.normS outM.cy p2.ny) o12
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (hC p2.normS outM.cz p2.nz) o13
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (vkFillet_bv64_ofInt_mul _ _) o14
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (hC p3.normS outM.cx p3.nx) o15
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (hC p3.normS outM.cy p3.ny) o16
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (hC p3.normS outM.cz p3.nz) o17
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq (vkFillet_bv64_ofInt_mul _ _) o18
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_eq hDetBv o19
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o20
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o21
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o22
    fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg o23
    fsteps_nogrp; ftactic =>
    apply hOk _ hP
    obtain ⟨mA', mB', hu', hdj', hA', hB'⟩ := sep_iff.mp hmFin
    refine sep_iff.mpr ⟨mA', mB', hu', hdj', ?_, hB'⟩
    exact ⟨show 4 < 2 ^ 64 from by decide, vkFillet_bv64_toInt_inRange cvxBv,
      vkFillet_bv64_toInt_inRange rBv,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, show 0 < 2 ^ 64 from by decide, show 0 < 2 ^ 64 from by decide,
      show 0 < 2 ^ 64 from by decide, show 0 < 2 ^ 64 from by decide, hA'⟩
  · intro J hJ
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hNeg : detI < 0 := by
          have := vkFillet_bv64_slt_true.mp (by assumption)
          have h0 : (0 : BitVec 64).toInt = 0 := rfl
          rwa [hDetBv, vkFillet_bv64_ofInt_toInt hDetR, h0] at this
        dsimp only [detI, vkFillet3PlaneDet] at hNeg
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · rw [hDetBv, vkFillet_bv64_zero_sub]; dsimp only [outM, vkFilletCompute3PlaneSphere, detI,
            vkFillet3PlaneDet]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hNeg)]
        · conv => lhs; rw [← hArith cvxBv, ← hArith rBv]
          simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
            vkFillet_bv64_zero_sub, outM, vkFilletCompute3PlaneSphere]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hNeg)]
        · conv => lhs; rw [← hArith cvxBv, ← hArith rBv]
          simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
            vkFillet_bv64_zero_sub, outM, vkFilletCompute3PlaneSphere]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hNeg)]
        · conv => lhs; rw [← hArith cvxBv, ← hArith rBv]
          simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
            vkFillet_bv64_zero_sub, outM, vkFilletCompute3PlaneSphere]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hNeg)]
    ftactic =>
    have hNonNeg : ¬ detI < 0 := by
      have := vkFillet_bv64_slt_false.mp (by assumption)
      have h0 : (0 : BitVec 64).toInt = 0 := rfl
      rw [hDetBv, vkFillet_bv64_ofInt_toInt hDetR, h0] at this; omega
    dsimp only [detI, vkFillet3PlaneDet] at hNonNeg
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · rw [hDetBv]; dsimp only [outM, vkFilletCompute3PlaneSphere, detI, vkFillet3PlaneDet]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hNonNeg)]
    · conv => lhs; rw [← hArith cvxBv, ← hArith rBv]
      simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
        outM, vkFilletCompute3PlaneSphere]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hNonNeg)]
    · conv => lhs; rw [← hArith cvxBv, ← hArith rBv]
      simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
        outM, vkFilletCompute3PlaneSphere]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hNonNeg)]
    · conv => lhs; rw [← hArith cvxBv, ← hArith rBv]
      simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
        outM, vkFilletCompute3PlaneSphere]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hNonNeg)]

/-! ## 7. Functions 6–8: Independent `G^1` Certificate Checkers -/

public theorem vkFillet_check_cyl_g1_cert_wp (Γ : Env)
    (hPl : Γ.Has "brep_vkfillet_check_plane" vkFilletCheckPlaneSpec) :
    ∀ xs m Q X, vkFilletCheckCylG1CertSpec xs m Q X →
      Func.wp Γ brep_vkfillet_check_cyl_g1_cert.body xs m Q X := by
  dsimp only [brep_vkfillet_check_cyl_g1_cert]
  rintro ⟨p1Ptr, p2Ptr, cylPtr, ⟨⟩⟩ m Q X ⟨p1, p2, cyl, hp1Ro, hp2Ro, hCylRo, hQ⟩
  let P := VkFilletCylG1CertOk p1 p2 cyl
  have hFail : ¬ P → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (vkFillet_fail6_iff hN)
  have hOk : P → Q (1#64, ()) m := fun hV => hQ 1#64 (Or.inl rfl) ⟨fun _ => hV, fun _ => rfl⟩
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_check_cyl_g1_cert_body]
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hPl; dsimp only [vals, Arg.val, vkFilletCheckPlaneSpec]
  refine ⟨p1, hp1Ro, fun rc1 _ hIff1 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc1 ≠ 1#64) (hIff1.mpr h.1.1)
  ftactic =>
  have hp1V : p1.Valid := hIff1.mp (by assumption)
  apply wp_call_of_spec; apply hPl; dsimp only [vals, Arg.val, vkFilletCheckPlaneSpec]
  refine ⟨p2, hp2Ro, fun rc2 _ hIff2 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc2 ≠ 1#64) (hIff2.mpr h.1.2.1)
  ftactic =>
  have hp2V : p2.Valid := hIff2.mp (by assumption)
  rcases hCylRo with ⟨hsk64, horR, hrR, hdenR, hc0xR, hc0yR, hc0zR, haxR, hayR, hazR,
    ht1xR, ht1yR, ht1zR, ht1dR, ht2xR, ht2yR, ht2zR, ht2dR,
    lsk, lor, lr, lden, lc0x, lc0y, lc0z, lax, lay, laz,
    lt1x, lt1y, lt1z, lt1d, lt2x, lt2y, lt2z, lt2d⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lsk
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h =>
        (by assumption : BitVec.ofNat 64 cyl.surfKind ≠ 2#64) (by rw [h.2]; rfl)
  ftactic =>
  have hskEq : cyl.surfKind = vkFilletSurfCyl := by
    have h1 := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 cyl.surfKind = 2#64)
    rwa [vkFillet_bv64_ofNat_toNat hsk64] at h1
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lor
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lr
  fsteps_nogrp; ftactic =>
  fstep_sign_int cyl.orient rng horR fail hFail get (fun h => h.1.2.2.2.1) as hcvxOk
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => bv64_ofInt_slt_lo_contra 1#64 hrR (by assumption) h.1.2.2.1.1
  · ftactic =>
      exact hFail fun h => bv64_ofInt_slt_hi_contra 65536#64 hrR (by assumption) h.1.2.2.1.2
  ftactic =>
  rename_i hrl
  have hrOk : vkFilletValidRadius cyl.radius := by
    refine ⟨?_, ?_⟩
    · have := vkFillet_bv64_slt_false.mp hrl; rwa [vkFillet_bv64_ofInt_toInt hrR] at this
    · have := vkFillet_bv64_slt_false.mp hc; rwa [vkFillet_bv64_ofInt_toInt hrR] at this
  rcases hp1Ro with ⟨_, _, _, _, _, l1x, l1y, l1z, l1s, l1d⟩
  rcases hp2Ro with ⟨_, _, _, _, _, l2x, l2y, l2z, l2s, l2d⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1s
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1d
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2s
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2d
  ftactic =>
  let ref := vkFilletComputePlanePlaneCyl p1 p2 cyl.radius cyl.orient
  have hDenBv :
      (BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nz -
        BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.ny) *
      (BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nz -
        BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.ny) +
      (BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.nx -
        BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.nz) *
      (BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.nx -
        BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.nz) +
      (BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.ny -
        BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nx) *
      (BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.ny -
        BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nx) = BitVec.ofInt 64 ref.denom := by
    simp only [ref, vkFilletComputePlanePlaneCyl, vkFillet_bv64_ofInt_mul,
      vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add]
  have hDenR' : vkFilletInI64Range ref.denom := by
    rcases hp1V with ⟨h1x1, h1x2, h1y1, h1y2, h1z1, h1z2, _, _, _, _, _⟩
    rcases hp2V with ⟨h2x1, h2x2, h2y1, h2y2, h2z1, h2z2, _, _, _, _, _⟩
    unfold vkFilletNormBound at *
    have hab : ∀ a b : Int, -128 ≤ a → a ≤ 128 → -128 ≤ b → b ≤ 128 →
        -16384 ≤ a * b ∧ a * b ≤ 16384 := fun a b ha1 ha2 hb1 hb2 => by
      have := Int.mul_nonneg (show 0 ≤ 128 - a by omega) (show 0 ≤ 128 - b by omega)
      have := Int.mul_nonneg (show 0 ≤ 128 + a by omega) (show 0 ≤ 128 + b by omega)
      have := Int.mul_nonneg (show 0 ≤ 128 - a by omega) (show 0 ≤ 128 + b by omega)
      have := Int.mul_nonneg (show 0 ≤ 128 + a by omega) (show 0 ≤ 128 - b by omega)
      constructor <;> grind
    have hsq : ∀ a : Int, -32768 ≤ a → a ≤ 32768 → 0 ≤ a * a ∧ a * a ≤ 1073741824 :=
      fun a h1 h2 => by
      have := Int.mul_nonneg (show 0 ≤ 32768 - a by omega) (show 0 ≤ 32768 + a by omega)
      have : 0 ≤ a * a := by
        rcases Int.le_total 0 a with h | h
        · exact Int.mul_nonneg h h
        · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h); grind
      grind
    have := hab p1.ny p2.nz h1y1 h1y2 h2z1 h2z2; have := hab p1.nz p2.ny h1z1 h1z2 h2y1 h2y2
    have := hab p1.nz p2.nx h1z1 h1z2 h2x1 h2x2; have := hab p1.nx p2.nz h1x1 h1x2 h2z1 h2z2
    have := hab p1.nx p2.ny h1x1 h1x2 h2y1 h2y2; have := hab p1.ny p2.nx h1y1 h1y2 h2x1 h2x2
    have := hsq (p1.ny * p2.nz - p1.nz * p2.ny) (by omega) (by omega)
    have := hsq (p1.nz * p2.nx - p1.nx * p2.nz) (by omega) (by omega)
    have := hsq (p1.nx * p2.ny - p1.ny * p2.nx) (by omega) (by omega)
    unfold vkFilletInI64Range; dsimp [ref, vkFilletComputePlanePlaneCyl]; omega
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => by
        have hle := vkFillet_bv64_sle_true.mp (by assumption)
        have h0 : (0 : BitVec 64).toInt = 0 := rfl
        rw [hDenBv, vkFillet_bv64_ofInt_toInt hDenR', h0] at hle
        have hpos : 0 < ref.denom := h.1.2.2.2.2; omega
  ftactic =>
  have hDenPos : 0 < ref.denom := by
    have hgt := vkFillet_bv64_sle_false.mp (by assumption)
    have h0 : (0 : BitVec 64).toInt = 0 := rfl
    rwa [hDenBv, vkFillet_bv64_ofInt_toInt hDenR', h0] at hgt
  have hVal : VkFilletPlanePlaneCylValid p1 p2 cyl.radius cyl.orient :=
    ⟨hp1V, hp2V, hrOk, hcvxOk, hDenPos⟩
  have hRefB := vkFillet_planePlaneCyl_in_i64 hVal
  have hAxR' : vkFilletInI64Range ref.ax :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.1, hRefB.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hAyR' : vkFilletInI64Range ref.ay :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.1, hRefB.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hAzR' : vkFilletInI64Range ref.az :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hC0xR' : vkFilletInI64Range ref.c0x :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.1, hRefB.2.2.2.1⟩ (by decide)
  have hC0yR' : vkFilletInI64Range ref.c0y :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.1, hRefB.2.2.2.2.2.1⟩ (by decide)
  have hC0zR' : vkFilletInI64Range ref.c0z :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.1, hRefB.2.2.2.2.2.2.2.1⟩ (by decide)
  have hT1xR' : vkFilletInI64Range ref.t1x :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hT1yR' : vkFilletInI64Range ref.t1y :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hT1zR' : vkFilletInI64Range ref.t1z :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hT1dR' : vkFilletInI64Range ref.t1Denom :=
    vkFillet_bv64_in62 ⟨Int.le_trans (by decide)
      (Int.le_of_lt hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hT2xR' : vkFilletInI64Range ref.t2x :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hT2yR' : vkFilletInI64Range ref.t2y :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hT2zR' : vkFilletInI64Range ref.t2z :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hT2dR' : vkFilletInI64Range ref.t2Denom :=
    vkFillet_bv64_in62 ⟨Int.le_trans (by decide)
      (Int.le_of_lt hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ (by decide)
  clear hRefB l1x l1y l1z l1s l1d l2x l2y l2z l2s l2d lsk lor lr
  have hAxBv : BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nz -
      BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.ny = BitVec.ofInt 64 ref.ax := by
    simp only [ref, vkFilletComputePlanePlaneCyl, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  have hAyBv : BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.nx -
      BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.nz = BitVec.ofInt 64 ref.ay := by
    simp only [ref, vkFilletComputePlanePlaneCyl, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  have hAzBv : BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.ny -
      BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nx = BitVec.ofInt 64 ref.az := by
    simp only [ref, vkFilletComputePlanePlaneCyl, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  have hE1 : BitVec.ofInt 64 p1.d -
      BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius * BitVec.ofInt 64 p1.normS =
      BitVec.ofInt 64 (p1.d - cyl.orient * cyl.radius * p1.normS) := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  have hE2 : BitVec.ofInt 64 p2.d -
      BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius * BitVec.ofInt 64 p2.normS =
      BitVec.ofInt 64 (p2.d - cyl.orient * cyl.radius * p2.normS) := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  have hC0xBv : ((BitVec.ofInt 64 p1.d - BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius *
        BitVec.ofInt 64 p1.normS) * BitVec.ofInt 64 p2.ny -
      (BitVec.ofInt 64 p2.d - BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius *
        BitVec.ofInt 64 p2.normS) * BitVec.ofInt 64 p1.ny) *
      (BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.ny -
        BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nx) -
    ((BitVec.ofInt 64 p1.d - BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius *
        BitVec.ofInt 64 p1.normS) * BitVec.ofInt 64 p2.nz -
      (BitVec.ofInt 64 p2.d - BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius *
        BitVec.ofInt 64 p2.normS) * BitVec.ofInt 64 p1.nz) *
      (BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.nx -
        BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.nz) =
      BitVec.ofInt 64 ref.c0x := by
    rw [hE1, hE2, hAyBv, hAzBv]; simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]; rfl
  have hC0yBv : ((BitVec.ofInt 64 p1.d - BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius *
        BitVec.ofInt 64 p1.normS) * BitVec.ofInt 64 p2.nz -
      (BitVec.ofInt 64 p2.d - BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius *
        BitVec.ofInt 64 p2.normS) * BitVec.ofInt 64 p1.nz) *
      (BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nz -
        BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.ny) -
    ((BitVec.ofInt 64 p1.d - BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius *
        BitVec.ofInt 64 p1.normS) * BitVec.ofInt 64 p2.nx -
      (BitVec.ofInt 64 p2.d - BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius *
        BitVec.ofInt 64 p2.normS) * BitVec.ofInt 64 p1.nx) *
      (BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.ny -
        BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nx) =
      BitVec.ofInt 64 ref.c0y := by
    rw [hE1, hE2, hAxBv, hAzBv]; simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]; rfl
  have hC0zBv : ((BitVec.ofInt 64 p1.d - BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius *
        BitVec.ofInt 64 p1.normS) * BitVec.ofInt 64 p2.nx -
      (BitVec.ofInt 64 p2.d - BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius *
        BitVec.ofInt 64 p2.normS) * BitVec.ofInt 64 p1.nx) *
      (BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.nx -
        BitVec.ofInt 64 p1.nx * BitVec.ofInt 64 p2.nz) -
    ((BitVec.ofInt 64 p1.d - BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius *
        BitVec.ofInt 64 p1.normS) * BitVec.ofInt 64 p2.ny -
      (BitVec.ofInt 64 p2.d - BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius *
        BitVec.ofInt 64 p2.normS) * BitVec.ofInt 64 p1.ny) *
      (BitVec.ofInt 64 p1.ny * BitVec.ofInt 64 p2.nz -
        BitVec.ofInt 64 p1.nz * BitVec.ofInt 64 p2.ny) =
      BitVec.ofInt 64 ref.c0z := by
    rw [hE1, hE2, hAxBv, hAyBv]; simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]; rfl
  have hK1Bv : BitVec.ofInt 64 cyl.orient * BitVec.ofInt 64 cyl.radius * BitVec.ofInt 64 ref.denom =
      BitVec.ofInt 64 (cyl.orient * cyl.radius * ref.denom) := by
    simp only [vkFillet_bv64_ofInt_mul]
  have hStep := @vkFillet_wp_load_ne_ret6 Γ Q X m P
  sym =>
  fsteps_nogrp; ftactic =>
  apply hStep hFail lden hDenBv hdenR hDenR' (fun h => congrArg VkFilletCylOutModel.denom h.2)
  intro eDen
  clear lden
  sym => fsteps_nogrp; ftactic =>
  apply hStep hFail lax hAxBv haxR hAxR' (fun h => congrArg VkFilletCylOutModel.ax h.2); intro eAx
  clear lax
  sym => fsteps_nogrp; ftactic =>
  apply hStep hFail lay hAyBv hayR hAyR' (fun h => congrArg VkFilletCylOutModel.ay h.2); intro eAy
  clear lay
  sym => fsteps_nogrp; ftactic =>
  apply hStep hFail laz hAzBv hazR hAzR' (fun h => congrArg VkFilletCylOutModel.az h.2); intro eAz
  clear laz
  sym => fsteps_nogrp; ftactic =>
  apply hStep hFail lc0x hC0xBv hc0xR hC0xR' (fun h => congrArg VkFilletCylOutModel.c0x h.2)
  intro eC0x
  clear lc0x
  sym => fsteps_nogrp; ftactic =>
  apply hStep hFail lc0y hC0yBv hc0yR hC0yR' (fun h => congrArg VkFilletCylOutModel.c0y h.2)
  intro eC0y
  clear lc0y
  sym => fsteps_nogrp; ftactic =>
  apply hStep hFail lc0z hC0zBv hc0zR hC0zR' (fun h => congrArg VkFilletCylOutModel.c0z h.2)
  intro eC0z
  clear lc0z
  have hT1xBv : BitVec.ofInt 64 p1.normS * BitVec.ofInt 64 ref.c0x +
      BitVec.ofInt 64 (cyl.orient * cyl.radius * ref.denom) * BitVec.ofInt 64 p1.nx =
      BitVec.ofInt 64 ref.t1x := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]; rfl
  have hT1yBv : BitVec.ofInt 64 p1.normS * BitVec.ofInt 64 ref.c0y +
      BitVec.ofInt 64 (cyl.orient * cyl.radius * ref.denom) * BitVec.ofInt 64 p1.ny =
      BitVec.ofInt 64 ref.t1y := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]; rfl
  have hT1zBv : BitVec.ofInt 64 p1.normS * BitVec.ofInt 64 ref.c0z +
      BitVec.ofInt 64 (cyl.orient * cyl.radius * ref.denom) * BitVec.ofInt 64 p1.nz =
      BitVec.ofInt 64 ref.t1z := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]; rfl
  have hT2xBv : BitVec.ofInt 64 p2.normS * BitVec.ofInt 64 ref.c0x +
      BitVec.ofInt 64 (cyl.orient * cyl.radius * ref.denom) * BitVec.ofInt 64 p2.nx =
      BitVec.ofInt 64 ref.t2x := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]; rfl
  have hT2yBv : BitVec.ofInt 64 p2.normS * BitVec.ofInt 64 ref.c0y +
      BitVec.ofInt 64 (cyl.orient * cyl.radius * ref.denom) * BitVec.ofInt 64 p2.ny =
      BitVec.ofInt 64 ref.t2y := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]; rfl
  have hT2zBv : BitVec.ofInt 64 p2.normS * BitVec.ofInt 64 ref.c0z +
      BitVec.ofInt 64 (cyl.orient * cyl.radius * ref.denom) * BitVec.ofInt 64 p2.nz =
      BitVec.ofInt 64 ref.t2z := by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]; rfl
  rw [hC0xBv, hC0yBv, hC0zBv, hDenBv]
  clear hAxBv hAyBv hAzBv hE1 hE2 hC0xBv hC0yBv hC0zBv hDenBv
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lt1x; clear lt1x)
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => (by assumption : BitVec.ofInt 64 cyl.t1x ≠ _)
        (by rw [hK1Bv, hT1xBv, h.2])
  ftactic =>
  have eT1x : cyl.t1x = ref.t1x :=
    (vkFillet_bv64_ofInt_eq_iff ht1xR hT1xR').mp (by rw [hK1Bv, hT1xBv] at hc; exact hc)
  clear hc
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lt1y; clear lt1y)
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => (by assumption : BitVec.ofInt 64 cyl.t1y ≠ _)
        (by rw [hK1Bv, hT1yBv, h.2])
  ftactic =>
  have eT1y : cyl.t1y = ref.t1y :=
    (vkFillet_bv64_ofInt_eq_iff ht1yR hT1yR').mp (by rw [hK1Bv, hT1yBv] at hc; exact hc)
  clear hc
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lt1z; clear lt1z)
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => (by assumption : BitVec.ofInt 64 cyl.t1z ≠ _)
        (by rw [hK1Bv, hT1zBv, h.2])
  ftactic =>
  have eT1z : cyl.t1z = ref.t1z :=
    (vkFillet_bv64_ofInt_eq_iff ht1zR hT1zR').mp (by rw [hK1Bv, hT1zBv] at hc; exact hc)
  clear hc
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lt1d; clear lt1d)
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => (by assumption : BitVec.ofInt 64 cyl.t1Denom ≠ _)
        (by rw [vkFillet_bv64_ofInt_mul, h.2]; rfl)
  ftactic =>
  have eT1d : cyl.t1Denom = ref.t1Denom :=
    (vkFillet_bv64_ofInt_eq_iff ht1dR hT1dR').mp (by rw [vkFillet_bv64_ofInt_mul] at hc; exact hc)
  clear hc
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lt2x; clear lt2x)
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => (by assumption : BitVec.ofInt 64 cyl.t2x ≠ _)
        (by rw [hK1Bv, hT2xBv, h.2])
  ftactic =>
  have eT2x : cyl.t2x = ref.t2x :=
    (vkFillet_bv64_ofInt_eq_iff ht2xR hT2xR').mp (by rw [hK1Bv, hT2xBv] at hc; exact hc)
  clear hc
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lt2y; clear lt2y)
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => (by assumption : BitVec.ofInt 64 cyl.t2y ≠ _)
        (by rw [hK1Bv, hT2yBv, h.2])
  ftactic =>
  have eT2y : cyl.t2y = ref.t2y :=
    (vkFillet_bv64_ofInt_eq_iff ht2yR hT2yR').mp (by rw [hK1Bv, hT2yBv] at hc; exact hc)
  clear hc
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lt2z; clear lt2z)
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => (by assumption : BitVec.ofInt 64 cyl.t2z ≠ _)
        (by rw [hK1Bv, hT2zBv, h.2])
  ftactic =>
  have eT2z : cyl.t2z = ref.t2z :=
    (vkFillet_bv64_ofInt_eq_iff ht2zR hT2zR').mp (by rw [hK1Bv, hT2zBv] at hc; exact hc)
  clear hc
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lt2d; clear lt2d)
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => (by assumption : BitVec.ofInt 64 cyl.t2Denom ≠ _)
        (by rw [vkFillet_bv64_ofInt_mul, h.2]; rfl)
  ftactic =>
  have eT2d : cyl.t2Denom = ref.t2Denom :=
    (vkFillet_bv64_ofInt_eq_iff ht2dR hT2dR').mp (by rw [vkFillet_bv64_ofInt_mul] at hc; exact hc)
  clear hc
  apply hOk; refine ⟨hVal, ?_⟩
  cases cyl
  simp only at hskEq eDen eAx eAy eAz eC0x eC0y eC0z eT1x eT1y eT1z eT1d eT2x eT2y eT2z eT2d
  dsimp only [ref, vkFilletComputePlanePlaneCyl] at eDen eAx eAy eAz eC0x eC0y eC0z
  dsimp only [ref, vkFilletComputePlanePlaneCyl] at eT1x eT1y eT1z eT1d eT2x eT2y eT2z eT2d ⊢
  congr

public theorem vkFillet_check_torus_g1_cert_wp (Γ : Env) :
    ∀ xs m Q X, vkFilletCheckTorusG1CertSpec xs m Q X →
      Func.wp Γ brep_vkfillet_check_torus_g1_cert.body xs m Q X := by
  dsimp only [brep_vkfillet_check_torus_g1_cert]
  rintro ⟨inPtr, torPtr, ⟨⟩⟩ m Q X ⟨inp, tor,
    ⟨hz0R, hpnzR, hcxR, hcyR, hrcR, hcoutR, hrR, hcvxR,
      lz0, lpnz, lcx, lcy, lrc, lcout, lr, lcvx⟩,
    ⟨tsk64, torR, tcxR, tcyR, tczR, trmR, trnR, tr1zR, tr1rR, tr2zR, tr2rR,
      tpnzR, tcoR, tns64, ltsk, ltor, ltcx, ltcy, ltcz, ltrm, ltrn, ltr1z, ltr1r,
      ltr2z, ltr2r, ltpnz, ltco, ltns⟩, hQ⟩
  let P := VkFilletTorusG1CertOk inp tor
  have hFail : ¬ P → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (vkFillet_fail6_iff hN)
  have hOk : P → Q (1#64, ()) m := fun hV => hQ 1#64 (Or.inl rfl) ⟨fun _ => hV, fun _ => rfl⟩
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_check_torus_g1_cert_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lz0
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lpnz
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcx
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcy
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lrc
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcout
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lr
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lcvx
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hz0R (B := 65536) (by decide) (by assumption) h.1.1
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hcxR (B := 65536) (by decide) (by assumption) h.1.2.1
  · ftactic =>
      exact hFail fun h =>
        vkFillet_bv64_shift_fail hcyR (B := 65536) (by decide) (by assumption) h.1.2.2.1
  · ftactic =>
      exact hFail fun h => bv64_ofInt_slt_lo_contra 1#64 hrcR (by assumption) h.1.2.2.2.1.1
  · ftactic =>
      exact hFail fun h => bv64_ofInt_slt_hi_contra 65536#64 hrcR (by assumption) h.1.2.2.2.1.2
  · ftactic =>
      exact hFail fun h => bv64_ofInt_slt_lo_contra 1#64 hrR (by assumption) h.1.2.2.2.2.1.1
  · ftactic =>
      exact hFail fun h => bv64_ofInt_slt_hi_contra 65536#64 hrR (by assumption) h.1.2.2.2.2.1.2
  ftactic =>
  rename_i hgz0 hgcx hgcy hrcl hrch hrl
  have hz0B := vkFillet_bv64_shift_ok hz0R (B := 65536) (by decide) hgz0
  have hcxB := vkFillet_bv64_shift_ok hcxR (B := 65536) (by decide) hgcx
  have hcyB := vkFillet_bv64_shift_ok hcyR (B := 65536) (by decide) hgcy
  have hrcLo : 1 ≤ inp.rCyl := by
    have := vkFillet_bv64_slt_false.mp hrcl; rwa [vkFillet_bv64_ofInt_toInt hrcR] at this
  have hrcHi : inp.rCyl ≤ 65536 := by
    have := vkFillet_bv64_slt_false.mp hrch; rwa [vkFillet_bv64_ofInt_toInt hrcR] at this
  have hrLo : 1 ≤ inp.radius := by
    have := vkFillet_bv64_slt_false.mp hrl; rwa [vkFillet_bv64_ofInt_toInt hrR] at this
  have hrHi : inp.radius ≤ 65536 := by
    have := vkFillet_bv64_slt_false.mp hc; rwa [vkFillet_bv64_ofInt_toInt hrR] at this
  fstep_sign_int inp.planeNz rng hpnzR fail hFail get (fun h => h.1.2.2.2.2.2.1) as hpnzOk
  fstep_sign_int inp.cylOut rng hcoutR fail hFail get (fun h => h.1.2.2.2.2.2.2.1) as hcoutOk
  fstep_sign_int inp.convex rng hcvxR fail hFail get (fun h => h.1.2.2.2.2.2.2.2.1) as hcvxOk
  let rmajI := inp.rCyl - inp.convex * inp.cylOut * inp.radius
  let czI := inp.z0 - inp.convex * inp.planeNz * inp.radius
  have hRmajBv : BitVec.ofInt 64 inp.rCyl -
      BitVec.ofInt 64 inp.convex * BitVec.ofInt 64 inp.cylOut * BitVec.ofInt 64 inp.radius =
      BitVec.ofInt 64 rmajI := by
    simp only [rmajI, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  have hCzBv : BitVec.ofInt 64 inp.z0 -
      BitVec.ofInt 64 inp.convex * BitVec.ofInt 64 inp.planeNz * BitVec.ofInt 64 inp.radius =
      BitVec.ofInt 64 czI := by
    simp only [czI, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub]
  have hRmajR : vkFilletInI64Range rmajI := by
    unfold vkFilletValidSign at hcvxOk hcoutOk; unfold vkFilletInI64Range
    rcases hcvxOk with h1 | h1 <;> rcases hcoutOk with h2 | h2 <;>
      simp only [rmajI, h1, h2] <;> omega
  have hCzR : vkFilletInI64Range czI := by
    unfold vkFilletValidSign at hcvxOk hpnzOk; unfold vkFilletInI64Range
    rcases hcvxOk with h1 | h1 <;> rcases hpnzOk with h2 | h2 <;>
      simp only [czI, h1, h2] <;> omega
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => by
        have hle := vkFillet_bv64_sle_true.mp (by assumption)
        rw [hRmajBv, vkFillet_bv64_ofInt_toInt hRmajR, vkFillet_bv64_ofInt_toInt hrR] at hle
        have := h.1.2.2.2.2.2.2.2.2; omega
  ftactic =>
  have hNs : inp.radius < rmajI := by
    have hgt := vkFillet_bv64_sle_false.mp (by assumption)
    rwa [hRmajBv, vkFillet_bv64_ofInt_toInt hRmajR, vkFillet_bv64_ofInt_toInt hrR] at hgt
  have hInV : VkFilletTorusInValid inp :=
    ⟨hz0B, hcxB, hcyB, ⟨hrcLo, hrcHi⟩, ⟨hrLo, hrHi⟩, hpnzOk, hcoutOk, hcvxOk, hNs⟩
  clear lz0 lpnz lcx lcy lrc lcout lr lcvx
  have hStepI := @vkFillet_wp_load_ne_ret6 Γ Q X m P
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ltsk; clear ltsk
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => (by assumption : BitVec.ofNat 64 tor.surfKind ≠ 5#64)
        (by rw [h.2.1]; rfl)
  ftactic =>
  have hSk : tor.surfKind = vkFilletSurfTorus := by
    have h1 := congrArg BitVec.toNat (hc : BitVec.ofNat 64 tor.surfKind = 5#64)
    rwa [vkFillet_bv64_ofNat_toNat tsk64] at h1
  clear hc
  sym => fsteps_nogrp; ftactic =>
  apply hStepI hFail ltor rfl torR hcvxR (fun h => h.2.2.1); intro eOr; clear ltor
  sym => fsteps_nogrp; ftactic =>
  apply hStepI hFail ltcx rfl tcxR hcxR (fun h => h.2.2.2.1); intro eCx; clear ltcx
  sym => fsteps_nogrp; ftactic =>
  apply hStepI hFail ltcy rfl tcyR hcyR (fun h => h.2.2.2.2.1); intro eCy; clear ltcy
  sym => fsteps_nogrp; ftactic =>
  apply hStepI hFail ltcz hCzBv tczR hCzR (fun h => h.2.2.2.2.2.1); intro eCz; clear ltcz
  sym => fsteps_nogrp; ftactic =>
  apply hStepI hFail ltrm hRmajBv trmR hRmajR (fun h => h.2.2.2.2.2.2.1); intro eRm; clear ltrm
  sym => fsteps_nogrp; ftactic =>
  apply hStepI hFail ltrn rfl trnR hrR (fun h => h.2.2.2.2.2.2.2.1); intro eRn; clear ltrn
  sym => fsteps_nogrp; ftactic =>
  apply hStepI hFail ltr1z rfl tr1zR hz0R (fun h => h.2.2.2.2.2.2.2.2.1); intro eR1z; clear ltr1z
  sym => fsteps_nogrp; ftactic =>
  apply hStepI hFail ltr1r hRmajBv tr1rR hRmajR
    (fun h => h.2.2.2.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.1); intro eR1r; clear ltr1r
  sym => fsteps_nogrp; ftactic =>
  apply hStepI hFail ltr2z hCzBv tr2zR hCzR
    (fun h => h.2.2.2.2.2.2.2.2.2.2.1.trans h.2.2.2.2.2.1); intro eR2z; clear ltr2z
  sym => fsteps_nogrp; ftactic =>
  apply hStepI hFail ltr2r rfl tr2rR hrcR (fun h => h.2.2.2.2.2.2.2.2.2.2.2.1)
  intro eR2r; clear ltr2r
  sym => fsteps_nogrp; ftactic =>
  apply hStepI hFail ltpnz rfl tpnzR hpnzR (fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.1)
  intro ePnz; clear ltpnz
  sym => fsteps_nogrp; ftactic =>
  apply hStepI hFail ltco rfl tcoR hcoutR (fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  intro eCo; clear ltco
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ltns; clear ltns
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h =>
        (by assumption : BitVec.ofNat 64 tor.nonSpindle ≠ 1#64)
          (by rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
  ftactic =>
  have hNs1 : tor.nonSpindle = 1 := by
    have h1 := congrArg BitVec.toNat (hc : BitVec.ofNat 64 tor.nonSpindle = 1#64)
    rwa [vkFillet_bv64_ofNat_toNat tns64] at h1
  exact hOk ⟨hInV, hSk, eOr, eCx, eCy, eCz, eRm, eRn, eR1z,
    eR1r.trans eRm.symm, eR2z.trans eCz.symm, eR2r, ePnz, eCo, hNs1⟩

public theorem vkFillet_check_sphere_g1_cert_wp (Γ : Env)
    (hPl : Γ.Has "brep_vkfillet_check_plane" vkFilletCheckPlaneSpec) :
    ∀ xs m Q X, vkFilletCheckSphereG1CertSpec xs m Q X →
      Func.wp Γ brep_vkfillet_check_sphere_g1_cert.body xs m Q X := by
  dsimp only [brep_vkfillet_check_sphere_g1_cert]
  rintro ⟨p1Ptr, p2Ptr, p3Ptr, sphPtr, ⟨⟩⟩ m Q X ⟨p1, p2, p3, sph, hp1Ro, hp2Ro, hp3Ro, hSphRo, hQ⟩
  let P := VkFilletSphereG1CertOk p1 p2 p3 sph
  have hFail : ¬ P → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (vkFillet_fail6_iff hN)
  have hOk : P → Q (1#64, ()) m := fun hV => hQ 1#64 (Or.inl rfl) ⟨fun _ => hV, fun _ => rfl⟩
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_check_sphere_g1_cert_body]
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hPl; dsimp only [vals, Arg.val, vkFilletCheckPlaneSpec]
  refine ⟨p1, hp1Ro, fun rc1 _ hIff1 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc1 ≠ 1#64) (hIff1.mpr h.1.1)
  ftactic =>
  have hp1V : p1.Valid := hIff1.mp (by assumption)
  apply wp_call_of_spec; apply hPl; dsimp only [vals, Arg.val, vkFilletCheckPlaneSpec]
  refine ⟨p2, hp2Ro, fun rc2 _ hIff2 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc2 ≠ 1#64) (hIff2.mpr h.1.2.1)
  ftactic =>
  have hp2V : p2.Valid := hIff2.mp (by assumption)
  apply wp_call_of_spec; apply hPl; dsimp only [vals, Arg.val, vkFilletCheckPlaneSpec]
  refine ⟨p3, hp3Ro, fun rc3 _ hIff3 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc3 ≠ 1#64) (hIff3.mpr h.1.2.2.1)
  ftactic =>
  have hp3V : p3.Valid := hIff3.mp (by assumption)
  rcases hSphRo with ⟨hsk64, horR, hrR, hdenR, hcxR, hcyR, hczR,
    hp1xR, hp1yR, hp1zR, hp1dR, hp2xR, hp2yR, hp2zR, hp2dR,
    hp3xR, hp3yR, hp3zR, hp3dR, hdetR,
    lsk, lor, lr, lden, lcx, lcy, lcz,
    lp1x, lp1y, lp1z, lp1d, lp2x, lp2y, lp2z, lp2d, lp3x, lp3y, lp3z, lp3d, ldet⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lsk
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h =>
        (by assumption : BitVec.ofNat 64 sph.surfKind ≠ 4#64) (by rw [h.2.1]; rfl)
  ftactic =>
  have hskEq : sph.surfKind = vkFilletSurfSphere := by
    have h1 := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 sph.surfKind = 4#64)
    rwa [vkFillet_bv64_ofNat_toNat hsk64] at h1
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lor
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lr
  fsteps_nogrp; ftactic =>
  fstep_sign_int sph.orient rng horR fail hFail get (fun h => h.1.2.2.2.2.1) as hcvxOk
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => bv64_ofInt_slt_lo_contra 1#64 hrR (by assumption) h.1.2.2.2.1.1
  · ftactic =>
      exact hFail fun h => bv64_ofInt_slt_hi_contra 65536#64 hrR (by assumption) h.1.2.2.2.1.2
  ftactic =>
  rename_i hrl
  have hrOk : vkFilletValidRadius sph.radius := by
    refine ⟨?_, ?_⟩
    · have := vkFillet_bv64_slt_false.mp hrl; rwa [vkFillet_bv64_ofInt_toInt hrR] at this
    · have := vkFillet_bv64_slt_false.mp hc; rwa [vkFillet_bv64_ofInt_toInt hrR] at this
  rcases hp1Ro with ⟨_, _, _, _, _, l1x, l1y, l1z, l1s, l1d⟩
  rcases hp2Ro with ⟨_, _, _, _, _, l2x, l2y, l2z, l2s, l2d⟩
  rcases hp3Ro with ⟨_, _, _, _, _, l3x, l3y, l3z, l3s, l3d⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1s
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l1d
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2s
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l2d
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l3x
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l3y
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l3z
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l3s
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 l3d
  ftactic =>
  let detI := vkFillet3PlaneDet p1 p2 p3
  have hDetR' : vkFilletInI64Range detI := det3_in_i64_of_valid hp1V hp2V hp3V
  have hDetBv :
      BitVec.ofInt 64 p1.nx *
        (BitVec.ofInt 64 p2.ny * BitVec.ofInt 64 p3.nz -
         BitVec.ofInt 64 p2.nz * BitVec.ofInt 64 p3.ny) +
      BitVec.ofInt 64 p1.ny *
        (BitVec.ofInt 64 p2.nz * BitVec.ofInt 64 p3.nx -
         BitVec.ofInt 64 p2.nx * BitVec.ofInt 64 p3.nz) +
      BitVec.ofInt 64 p1.nz *
        (BitVec.ofInt 64 p2.nx * BitVec.ofInt 64 p3.ny -
         BitVec.ofInt 64 p2.ny * BitVec.ofInt 64 p3.nx) = BitVec.ofInt 64 detI := by
    simp only [detI, vkFillet3PlaneDet, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub,
      vkFillet_bv64_ofInt_add]
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail fun h => by
        have h0 : BitVec.ofInt 64 detI = BitVec.ofInt 64 0 := by rw [← hDetBv]; assumption
        exact h.1.2.2.2.2.2 ((vkFillet_bv64_ofInt_eq_iff hDetR' ⟨by decide, by decide⟩).mp h0)
  ftactic =>
  have hDetNe : detI ≠ 0 := fun h0 => by
    have : BitVec.ofInt 64 detI = 0#64 := h0 ▸ rfl
    rw [← hDetBv] at this; exact absurd this (by assumption)
  have hVal : VkFillet3PlaneSphereValid p1 p2 p3 sph.radius sph.orient :=
    ⟨hp1V, hp2V, hp3V, hrOk, hcvxOk, hDetNe⟩
  let ref := vkFilletCompute3PlaneSphere p1 p2 p3 sph.radius sph.orient
  have hRefB := vkFillet_3planeSphere_in_i64 hVal
  have hSdenR' : vkFilletInI64Range ref.denom :=
    vkFillet_bv64_in62 ⟨Int.le_trans (by decide) (Int.le_of_lt hRefB.1), hRefB.2.1⟩ (by decide)
  have hScxR' : vkFilletInI64Range ref.cx :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.1, hRefB.2.2.2.2.2.1⟩ (by decide)
  have hScyR' : vkFilletInI64Range ref.cy :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.1, hRefB.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSczR' : vkFilletInI64Range ref.cz :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.1, hRefB.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSp1xR' : vkFilletInI64Range ref.p1x :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.1, hRefB.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSp1yR' : vkFilletInI64Range ref.p1y :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSp1zR' : vkFilletInI64Range ref.p1z :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSp1dR' : vkFilletInI64Range ref.p1Denom :=
    vkFillet_bv64_in62 ⟨Int.le_trans (by decide)
      (Int.le_of_lt hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSp2xR' : vkFilletInI64Range ref.p2x :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSp2yR' : vkFilletInI64Range ref.p2y :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSp2zR' : vkFilletInI64Range ref.p2z :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSp2dR' : vkFilletInI64Range ref.p2Denom :=
    vkFillet_bv64_in62 ⟨Int.le_trans (by decide)
      (Int.le_of_lt hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSp3xR' : vkFilletInI64Range ref.p3x :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSp3yR' : vkFilletInI64Range ref.p3y :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSp3zR' : vkFilletInI64Range ref.p3z :=
    vkFillet_bv64_in62 ⟨hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ (by decide)
  have hSp3dR' : vkFilletInI64Range ref.p3Denom :=
    vkFillet_bv64_in62 ⟨Int.le_trans (by decide)
      (Int.le_of_lt hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      hRefB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ (by decide)
  clear hRefB
  have hC : ∀ sI cI nI : Int,
      BitVec.ofInt 64 sI * BitVec.ofInt 64 cI +
        BitVec.ofInt 64 sph.orient * BitVec.ofInt 64 sph.radius * BitVec.ofInt 64 ref.denom *
          BitVec.ofInt 64 nI =
      BitVec.ofInt 64 (sI * cI + sph.orient * sph.radius * ref.denom * nI) := fun sI cI nI => by
    simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]
  clear l1x l1y l1z l1s l1d l2x l2y l2z l2s l2d l3x l3y l3z l3s l3d lsk lor lr
  have hStep := @vkFillet_wp_load_ne_ret6 Γ Q X m P
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := [i64, i64, i64, i64])
    (P := fun (dBv, cxBv, cyBv, czBv, ()) m1 => m = m1 ∧
      dBv = BitVec.ofInt 64 ref.denom ∧ cxBv = BitVec.ofInt 64 ref.cx ∧
      cyBv = BitVec.ofInt 64 ref.cy ∧ czBv = BitVec.ofInt 64 ref.cz)
  · rintro _J ⟨dBv, cxBv, cyBv, czBv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl, rfl⟩
    sym => fsteps_nogrp; ftactic =>
    apply hStep hFail lden rfl hdenR hSdenR' (fun h => h.2.2.1); intro eDen; clear lden
    sym => fsteps_nogrp; ftactic =>
    apply hStep hFail ldet hDetBv hdetR hDetR' (fun h => h.2.2.2.1); intro eDet; clear ldet
    sym => fsteps_nogrp; ftactic =>
    apply hStep hFail lcx rfl hcxR hScxR' (fun h => h.2.2.2.2.1); intro eCx; clear lcx
    sym => fsteps_nogrp; ftactic =>
    apply hStep hFail lcy rfl hcyR hScyR' (fun h => h.2.2.2.2.2.1); intro eCy; clear lcy
    sym => fsteps_nogrp; ftactic =>
    apply hStep hFail lcz rfl hczR hSczR' (fun h => h.2.2.2.2.2.2.1); intro eCz; clear lcz
    sym =>
    fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lp1x; clear lp1x)
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => (by assumption : BitVec.ofInt 64 sph.p1x ≠ _)
          (by rw [hC p1.normS ref.cx p1.nx]; exact congrArg _ h.2.2.2.2.2.2.2.1)
    ftactic =>
    have eP1x : sph.p1x = ref.p1x :=
      (vkFillet_bv64_ofInt_eq_iff hp1xR hSp1xR').mp
        (by rw [hC p1.normS ref.cx p1.nx] at hc; exact hc)
    clear hc
    sym =>
    fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lp1y; clear lp1y)
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => (by assumption : BitVec.ofInt 64 sph.p1y ≠ _)
          (by rw [hC p1.normS ref.cy p1.ny]; exact congrArg _ h.2.2.2.2.2.2.2.2.1)
    ftactic =>
    have eP1y : sph.p1y = ref.p1y :=
      (vkFillet_bv64_ofInt_eq_iff hp1yR hSp1yR').mp
        (by rw [hC p1.normS ref.cy p1.ny] at hc; exact hc)
    clear hc
    sym =>
    fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lp1z; clear lp1z)
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => (by assumption : BitVec.ofInt 64 sph.p1z ≠ _)
          (by rw [hC p1.normS ref.cz p1.nz]; exact congrArg _ h.2.2.2.2.2.2.2.2.2.1)
    ftactic =>
    have eP1z : sph.p1z = ref.p1z :=
      (vkFillet_bv64_ofInt_eq_iff hp1zR hSp1zR').mp
        (by rw [hC p1.normS ref.cz p1.nz] at hc; exact hc)
    clear hc
    sym =>
    fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lp1d; clear lp1d)
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => (by assumption : BitVec.ofInt 64 sph.p1Denom ≠ _)
          (by rw [vkFillet_bv64_ofInt_mul]; exact congrArg _ h.2.2.2.2.2.2.2.2.2.2.1)
    ftactic =>
    have eP1d : sph.p1Denom = ref.p1Denom :=
      (vkFillet_bv64_ofInt_eq_iff hp1dR hSp1dR').mp
        (by rw [vkFillet_bv64_ofInt_mul] at hc; exact hc)
    clear hc
    sym =>
    fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lp2x; clear lp2x)
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => (by assumption : BitVec.ofInt 64 sph.p2x ≠ _)
          (by rw [hC p2.normS ref.cx p2.nx]; exact congrArg _ h.2.2.2.2.2.2.2.2.2.2.2.1)
    ftactic =>
    have eP2x : sph.p2x = ref.p2x :=
      (vkFillet_bv64_ofInt_eq_iff hp2xR hSp2xR').mp
        (by rw [hC p2.normS ref.cx p2.nx] at hc; exact hc)
    clear hc
    sym =>
    fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lp2y; clear lp2y)
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => (by assumption : BitVec.ofInt 64 sph.p2y ≠ _)
          (by rw [hC p2.normS ref.cy p2.ny]; exact congrArg _ h.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ftactic =>
    have eP2y : sph.p2y = ref.p2y :=
      (vkFillet_bv64_ofInt_eq_iff hp2yR hSp2yR').mp
        (by rw [hC p2.normS ref.cy p2.ny] at hc; exact hc)
    clear hc
    sym =>
    fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lp2z; clear lp2z)
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => (by assumption : BitVec.ofInt 64 sph.p2z ≠ _)
          (by rw [hC p2.normS ref.cz p2.nz]; exact congrArg _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ftactic =>
    have eP2z : sph.p2z = ref.p2z :=
      (vkFillet_bv64_ofInt_eq_iff hp2zR hSp2zR').mp
        (by rw [hC p2.normS ref.cz p2.nz] at hc; exact hc)
    clear hc
    sym =>
    fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lp2d; clear lp2d)
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => (by assumption : BitVec.ofInt 64 sph.p2Denom ≠ _)
          (by rw [vkFillet_bv64_ofInt_mul]; exact congrArg _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ftactic =>
    have eP2d : sph.p2Denom = ref.p2Denom :=
      (vkFillet_bv64_ofInt_eq_iff hp2dR hSp2dR').mp
        (by rw [vkFillet_bv64_ofInt_mul] at hc; exact hc)
    clear hc
    sym =>
    fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lp3x; clear lp3x)
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => (by assumption : BitVec.ofInt 64 sph.p3x ≠ _)
          (by rw [hC p3.normS ref.cx p3.nx]; exact congrArg _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ftactic =>
    have eP3x : sph.p3x = ref.p3x :=
      (vkFillet_bv64_ofInt_eq_iff hp3xR hSp3xR').mp
        (by rw [hC p3.normS ref.cx p3.nx] at hc; exact hc)
    clear hc
    sym =>
    fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lp3y; clear lp3y)
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => (by assumption : BitVec.ofInt 64 sph.p3y ≠ _)
          (by rw [hC p3.normS ref.cy p3.ny]; exact congrArg _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ftactic =>
    have eP3y : sph.p3y = ref.p3y :=
      (vkFillet_bv64_ofInt_eq_iff hp3yR hSp3yR').mp
        (by rw [hC p3.normS ref.cy p3.ny] at hc; exact hc)
    clear hc
    sym =>
    fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lp3z; clear lp3z)
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => (by assumption : BitVec.ofInt 64 sph.p3z ≠ _)
          (by rw [hC p3.normS ref.cz p3.nz]; exact congrArg _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ftactic =>
    have eP3z : sph.p3z = ref.p3z :=
      (vkFillet_bv64_ofInt_eq_iff hp3zR hSp3zR').mp
        (by rw [hC p3.normS ref.cz p3.nz] at hc; exact hc)
    clear hc
    sym =>
    fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lp3d; clear lp3d)
    fsteps_nogrp
    · ftactic =>
        exact hFail fun h => (by assumption : BitVec.ofInt 64 sph.p3Denom ≠ _)
          (by rw [vkFillet_bv64_ofInt_mul]; exact congrArg _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    ftactic =>
    have eP3d : sph.p3Denom = ref.p3Denom :=
      (vkFillet_bv64_ofInt_eq_iff hp3dR hSp3dR').mp
        (by rw [vkFillet_bv64_ofInt_mul] at hc; exact hc)
    clear hc
    exact hOk ⟨hVal, hskEq, eDen, eDet, eCx, eCy, eCz, eP1x, eP1y, eP1z, eP1d,
      eP2x, eP2y, eP2z, eP2d, eP3x, eP3y, eP3z, eP3d⟩
  · intro J hJ
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hNeg : detI < 0 := by
          have := vkFillet_bv64_slt_true.mp (by assumption)
          have h0 : (0 : BitVec 64).toInt = 0 := rfl
          rwa [hDetBv, vkFillet_bv64_ofInt_toInt hDetR', h0] at this
        dsimp only [detI, vkFillet3PlaneDet] at hNeg
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · rw [hDetBv, vkFillet_bv64_zero_sub]; dsimp only [ref, vkFilletCompute3PlaneSphere, detI,
            vkFillet3PlaneDet]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hNeg)]
        · simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
            vkFillet_bv64_zero_sub, ref, vkFilletCompute3PlaneSphere]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hNeg)]
        · simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
            vkFillet_bv64_zero_sub, ref, vkFilletCompute3PlaneSphere]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hNeg)]
        · simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
            vkFillet_bv64_zero_sub, ref, vkFilletCompute3PlaneSphere]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hNeg)]
    ftactic =>
    have hNonNeg : ¬ detI < 0 := by
      have := vkFillet_bv64_slt_false.mp (by assumption)
      have h0 : (0 : BitVec 64).toInt = 0 := rfl
      rw [hDetBv, vkFillet_bv64_ofInt_toInt hDetR', h0] at this; omega
    dsimp only [detI, vkFillet3PlaneDet] at hNonNeg
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · rw [hDetBv]; dsimp only [ref, vkFilletCompute3PlaneSphere, detI, vkFillet3PlaneDet]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hNonNeg)]
    · simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
        ref, vkFilletCompute3PlaneSphere]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hNonNeg)]
    · simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
        ref, vkFilletCompute3PlaneSphere]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hNonNeg)]
    · simp only [vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
        ref, vkFilletCompute3PlaneSphere]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hNonNeg)]

/-! ## 8. Function 9: `vkFillet_eval_rounded_box_sdf_sign_wp` -/

public theorem vkFillet_eval_rounded_box_sdf_sign_wp (Γ : Env)
    (hBox : Γ.Has "brep_vkfillet_check_box" vkFilletCheckBoxSpec) :
    ∀ xs m Q X, vkFilletEvalRoundedBoxSdfSignSpec xs m Q X →
      Func.wp Γ brep_vkfillet_eval_rounded_box_sdf_sign.body xs m Q X := by
  dsimp only [brep_vkfillet_eval_rounded_box_sdf_sign]
  rintro ⟨boxPtr, pxBv, pyBv, pzBv, ⟨⟩⟩ m Q X ⟨b, hBoxRo, hQ⟩
  let ok := b.Valid ∧ vkFilletInExtCoord pxBv.toInt ∧
    vkFilletInExtCoord pyBv.toInt ∧ vkFilletInExtCoord pzBv.toInt
  have hErr : ¬ ok → Q (2#64, ()) m := fun hN =>
    hQ 2#64 (fun h => absurd h hN) (fun _ => rfl)
  have hRet : ok → Q (BitVec.ofInt 64
      (vkFilletEvalRoundedBoxSdfSign b pxBv.toInt pyBv.toInt pzBv.toInt), ()) m := fun hV =>
    hQ _ (fun _ => rfl) (fun h => absurd hV h)
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_eval_rounded_box_sdf_sign_body]
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, vkFilletCheckBoxSpec]
  refine ⟨b, hBoxRo, fun rc _ hIff => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hErr fun h => (by assumption : rc ≠ 1#64) (hIff.mpr h.1)
  · ftactic =>
      exact hErr fun h => by
        have := vkFillet_bv64_shift_fail (vkFillet_bv64_toInt_inRange pxBv) (B := 131072)
          (by decide)
        rw [BitVec.ofInt_toInt] at this; exact this (by assumption) h.2.1
  · ftactic =>
      exact hErr fun h => by
        have := vkFillet_bv64_shift_fail (vkFillet_bv64_toInt_inRange pyBv) (B := 131072)
          (by decide)
        rw [BitVec.ofInt_toInt] at this; exact this (by assumption) h.2.2.1
  · ftactic =>
      exact hErr fun h => by
        have := vkFillet_bv64_shift_fail (vkFillet_bv64_toInt_inRange pzBv) (B := 131072)
          (by decide)
        rw [BitVec.ofInt_toInt] at this; exact this (by assumption) h.2.2.2
  ftactic =>
  rename_i _ hrc1 hgx hgy
  have hbV : b.Valid := hIff.mp hrc1
  have hpxB : vkFilletInExtCoord pxBv.toInt := by
    have := vkFillet_bv64_shift_ok (vkFillet_bv64_toInt_inRange pxBv) (B := 131072) (by decide)
    rw [BitVec.ofInt_toInt] at this; exact this hgx
  have hpyB : vkFilletInExtCoord pyBv.toInt := by
    have := vkFillet_bv64_shift_ok (vkFillet_bv64_toInt_inRange pyBv) (B := 131072) (by decide)
    rw [BitVec.ofInt_toInt] at this; exact this hgy
  have hpzB : vkFilletInExtCoord pzBv.toInt := by
    have := vkFillet_bv64_shift_ok (vkFillet_bv64_toInt_inRange pzBv) (B := 131072) (by decide)
    rw [BitVec.ofInt_toInt] at this; exact this hc
  have hOk : ok := ⟨hbV, hpxB, hpyB, hpzB⟩
  have hSdfB := vkFillet_sdf_in_i64 hbV hpxB hpyB hpzB
  rcases hBoxRo with ⟨hx0R, hx1R, hy0R, hy1R, hz0R, hz1R, hrR, _,
    lx0, lx1, ly0, ly1, lz0, lz1, lr, _⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lx0
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lx1
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ly0
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 ly1
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lz0
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lz1
  fsteps_nogrp; ftactic => apply vkFillet_wp_load64 lr
  fsteps_nogrp; ftactic =>
  let d2I := (pxBv.toInt - vkFilletClampInt pxBv.toInt b.x0 b.x1) *
      (pxBv.toInt - vkFilletClampInt pxBv.toInt b.x0 b.x1) +
    (pyBv.toInt - vkFilletClampInt pyBv.toInt b.y0 b.y1) *
      (pyBv.toInt - vkFilletClampInt pyBv.toInt b.y0 b.y1) +
    (pzBv.toInt - vkFilletClampInt pzBv.toInt b.z0 b.z1) *
      (pzBv.toInt - vkFilletClampInt pzBv.toInt b.z0 b.z1)
  let r2I := b.r * b.r
  have hd2R : vkFilletInI64Range d2I := ⟨by omega, by omega⟩
  have hr2R : vkFilletInI64Range r2I := ⟨by omega, by omega⟩
  have hArith : ∀ v : BitVec 64, BitVec.ofInt 64 v.toInt = v := fun v => BitVec.ofInt_toInt (x := v)
  have hD2Eq : (pxBv - BitVec.ofInt 64 (vkFilletClampInt pxBv.toInt b.x0 b.x1)) *
      (pxBv - BitVec.ofInt 64 (vkFilletClampInt pxBv.toInt b.x0 b.x1)) +
      (pyBv - BitVec.ofInt 64 (vkFilletClampInt pyBv.toInt b.y0 b.y1)) *
      (pyBv - BitVec.ofInt 64 (vkFilletClampInt pyBv.toInt b.y0 b.y1)) +
      (pzBv - BitVec.ofInt 64 (vkFilletClampInt pzBv.toInt b.z0 b.z1)) *
      (pzBv - BitVec.ofInt 64 (vkFilletClampInt pzBv.toInt b.z0 b.z1)) =
      BitVec.ofInt 64 d2I := by
    have hsub : ∀ (v : BitVec 64) (c : Int),
        v - BitVec.ofInt 64 c = BitVec.ofInt 64 (v.toInt - c) := fun v c => by
      conv => lhs; arg 1; rw [← hArith v]
      exact vkFillet_bv64_ofInt_sub _ _
    rw [hsub pxBv, hsub pyBv, hsub pzBv]
    simp only [d2I, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]
  have hR2Eq : BitVec.ofInt 64 b.r * BitVec.ofInt 64 b.r = BitVec.ofInt 64 r2I :=
    vkFillet_bv64_ofInt_mul _ _
  have hClampBranch : ∀ (pBv : BitVec 64) {lo hi : Int}
      (hlo : vkFilletInI64Range lo) (hhi : vkFilletInI64Range hi) (qv : BitVec 64),
      (pBv.slt (BitVec.ofInt 64 lo) = true → qv = BitVec.ofInt 64 lo) →
      (pBv.slt (BitVec.ofInt 64 lo) = false → (BitVec.ofInt 64 hi).slt pBv = true →
        qv = BitVec.ofInt 64 hi) →
      (pBv.slt (BitVec.ofInt 64 lo) = false → (BitVec.ofInt 64 hi).slt pBv = false →
        qv = pBv) →
      qv = BitVec.ofInt 64 (vkFilletClampInt pBv.toInt lo hi) := by
    intro pBv lo hi hlo hhi qv h1 h2 h3; unfold vkFilletClampInt
    by_cases a : pBv.slt (BitVec.ofInt 64 lo) = true
    · have ai : pBv.toInt < lo := by
        have := vkFillet_bv64_slt_true.mp a; rwa [vkFillet_bv64_ofInt_toInt hlo] at this
      rw [ite_eq_left_of_eq_true _ _ (eq_true ai)]; exact h1 a
    · have af : pBv.slt (BitVec.ofInt 64 lo) = false := Bool.eq_false_iff.mpr a
      have ai : ¬ pBv.toInt < lo := by
        have := vkFillet_bv64_slt_false.mp af; rw [vkFillet_bv64_ofInt_toInt hlo] at this; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false ai)]
      by_cases c : (BitVec.ofInt 64 hi).slt pBv = true
      · have ci : hi < pBv.toInt := by
          have := vkFillet_bv64_slt_true.mp c; rwa [vkFillet_bv64_ofInt_toInt hhi] at this
        rw [ite_eq_left_of_eq_true _ _ (eq_true ci)]; exact h2 af c
      · have cf : (BitVec.ofInt 64 hi).slt pBv = false := Bool.eq_false_iff.mpr c
        have ci : ¬ hi < pBv.toInt := by
          have := vkFillet_bv64_slt_false.mp cf; rw [vkFillet_bv64_ofInt_toInt hhi] at this; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false ci), hArith]; exact h3 af cf
  apply wp_join_group (ts := [i64])
    (P := fun (qx, ()) m1 => m = m1 ∧ qx = BitVec.ofInt 64 (vkFilletClampInt pxBv.toInt b.x0 b.x1))
  · rintro _J1 ⟨qx, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
    apply wp_join_group (ts := [i64])
      (P := fun (qy, ()) m2 => m = m2 ∧
        qy = BitVec.ofInt 64 (vkFilletClampInt pyBv.toInt b.y0 b.y1))
    · rintro _J2 ⟨qy, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
      apply wp_join_group (ts := [i64])
        (P := fun (qz, ()) m3 => m = m3 ∧
          qz = BitVec.ofInt 64 (vkFilletClampInt pzBv.toInt b.z0 b.z1))
      · rintro _J3 ⟨qz, ⟨⟩⟩ m3 ⟨rfl, rfl⟩
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hltI : d2I < r2I := by
              have := vkFillet_bv64_slt_true.mp (by assumption)
              rwa [hD2Eq, hR2Eq, vkFillet_bv64_ofInt_toInt hd2R,
                vkFillet_bv64_ofInt_toInt hr2R] at this
            have hR := hRet hOk; dsimp only [vkFilletEvalRoundedBoxSdfSign] at hR
            rw [ite_eq_left_of_eq_true _ _ (eq_true hltI)] at hR; exact hR
        · ftactic =>
            have hltI : ¬ d2I < r2I := by
              have := vkFillet_bv64_slt_false.mp (by assumption)
              rw [hD2Eq, hR2Eq, vkFillet_bv64_ofInt_toInt hd2R,
                vkFillet_bv64_ofInt_toInt hr2R] at this; omega
            have heqI : d2I = r2I := by
              have hbv : BitVec.ofInt 64 d2I = BitVec.ofInt 64 r2I := by
                rw [← hD2Eq, ← hR2Eq]; assumption
              exact (vkFillet_bv64_ofInt_eq_iff hd2R hr2R).mp hbv
            have hbeq : (d2I == r2I) = true := beq_iff_eq.mpr heqI
            have hR := hRet hOk; dsimp only [vkFilletEvalRoundedBoxSdfSign] at hR
            rw [ite_eq_right_of_eq_false _ _ (eq_false hltI),
              ite_eq_left_of_eq_true _ _ (eq_true hbeq)] at hR; exact hR
        ftactic =>
        have hltI : ¬ d2I < r2I := by
          have := vkFillet_bv64_slt_false.mp (by assumption)
          rw [hD2Eq, hR2Eq, vkFillet_bv64_ofInt_toInt hd2R,
            vkFillet_bv64_ofInt_toInt hr2R] at this; omega
        have hneI : d2I ≠ r2I := fun h => by
          have hbv : BitVec.ofInt 64 d2I = BitVec.ofInt 64 r2I := congrArg _ h
          rw [← hD2Eq, ← hR2Eq] at hbv; exact absurd hbv (by assumption)
        have hbeq : (d2I == r2I) = false := beq_false_of_ne hneI
        have hR := hRet hOk; dsimp only [vkFilletEvalRoundedBoxSdfSign] at hR
        rw [ite_eq_right_of_eq_false _ _ (eq_false hltI),
          ite_eq_right_of_eq_false _ _ (eq_false (by rw [hbeq]; decide))] at hR; exact hR
      · intro J3 hJ3
        sym =>
        fsteps_nogrp
        · ftactic =>
            exact ⟨rfl, hClampBranch pzBv hz0R hz1R _ (fun _ => rfl)
              (fun h => absurd h (by rw [hc]; decide)) (fun h => absurd h (by rw [hc]; decide))⟩
        ftactic =>
        have hloF : pzBv.slt (BitVec.ofInt 64 b.z0) = false := hc
        apply wp_join_group (ts := [i64]) (P := fun (qz, ()) m3 => m = m3 ∧
          qz = BitVec.ofInt 64 (vkFilletClampInt pzBv.toInt b.z0 b.z1))
        · rintro _J3i ⟨qz, ⟨⟩⟩ m3 hInv; exact hJ3 (qz, ()) m3 hInv
        · intro J3i hJ3i
          sym =>
          fsteps_nogrp
          · ftactic =>
              exact ⟨rfl, hClampBranch pzBv hz0R hz1R _
                (fun h => absurd h (by rw [hloF]; decide)) (fun _ _ => rfl)
                (fun _ h => absurd h (by rw [hc]; decide))⟩
          ftactic =>
          exact ⟨rfl, hClampBranch pzBv hz0R hz1R _
            (fun h => absurd h (by rw [hloF]; decide))
            (fun _ h => absurd h (by rw [hc]; decide)) (fun _ _ => rfl)⟩
    · intro J2 hJ2
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact ⟨rfl, hClampBranch pyBv hy0R hy1R _ (fun _ => rfl)
            (fun h => absurd h (by rw [hc]; decide)) (fun h => absurd h (by rw [hc]; decide))⟩
      ftactic =>
      have hloF : pyBv.slt (BitVec.ofInt 64 b.y0) = false := hc
      apply wp_join_group (ts := [i64]) (P := fun (qy, ()) m2 => m = m2 ∧
        qy = BitVec.ofInt 64 (vkFilletClampInt pyBv.toInt b.y0 b.y1))
      · rintro _J2i ⟨qy, ⟨⟩⟩ m2 hInv; exact hJ2 (qy, ()) m2 hInv
      · intro J2i hJ2i
        sym =>
        fsteps_nogrp
        · ftactic =>
            exact ⟨rfl, hClampBranch pyBv hy0R hy1R _
              (fun h => absurd h (by rw [hloF]; decide)) (fun _ _ => rfl)
              (fun _ h => absurd h (by rw [hc]; decide))⟩
        ftactic =>
        exact ⟨rfl, hClampBranch pyBv hy0R hy1R _
          (fun h => absurd h (by rw [hloF]; decide))
          (fun _ h => absurd h (by rw [hc]; decide)) (fun _ _ => rfl)⟩
  · intro J1 hJ1
    sym =>
    fsteps_nogrp
    · ftactic =>
        exact ⟨rfl, hClampBranch pxBv hx0R hx1R _ (fun _ => rfl)
          (fun h => absurd h (by rw [hc]; decide)) (fun h => absurd h (by rw [hc]; decide))⟩
    ftactic =>
    have hloF : pxBv.slt (BitVec.ofInt 64 b.x0) = false := hc
    apply wp_join_group (ts := [i64]) (P := fun (qx, ()) m1 => m = m1 ∧
      qx = BitVec.ofInt 64 (vkFilletClampInt pxBv.toInt b.x0 b.x1))
    · rintro _J1i ⟨qx, ⟨⟩⟩ m1 hInv; exact hJ1 (qx, ()) m1 hInv
    · intro J1i hJ1i
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact ⟨rfl, hClampBranch pxBv hx0R hx1R _
            (fun h => absurd h (by rw [hloF]; decide)) (fun _ _ => rfl)
            (fun _ h => absurd h (by rw [hc]; decide))⟩
      ftactic =>
      exact ⟨rfl, hClampBranch pxBv hx0R hx1R _
        (fun h => absurd h (by rw [hloF]; decide))
        (fun _ h => absurd h (by rw [hc]; decide)) (fun _ _ => rfl)⟩

#assert_std3 vkFillet_wp_load64
#assert_std3 vkFillet_wp_store64
#assert_std3 vkFillet_wp_store64_eq
#assert_std3 vkFillet_wp_store64_arg
#assert_std3 vkFilletStoreSeq
#assert_std3 vkFilletStoreSeqOk
#assert_std3 vkFillet_array64_storeSeq
#assert_std3 vkFillet_array64_storeSeq0
#assert_std3 vkFillet_bv64_ofNat_toNat
#assert_std3 vkFillet_bv64_add1_toNat
#assert_std3 vkFillet_bv64_ofInt_toInt
#assert_std3 vkFillet_bv64_toInt_inRange
#assert_std3 vkFillet_bv64_in62
#assert_std3 vkFillet_bv64_ofInt_eq_iff
#assert_std3 vkFillet_bv64_ofInt_mul
#assert_std3 vkFillet_bv64_ofInt_add
#assert_std3 vkFillet_bv64_ofInt_sub
#assert_std3 vkFillet_bv64_zero_sub
#assert_std3 vkFillet_bv64_slt_true
#assert_std3 vkFillet_bv64_slt_false
#assert_std3 vkFillet_bv64_sle_true
#assert_std3 vkFillet_bv64_sle_false
#assert_std3 vkFillet_bv64_shift_ok
#assert_std3 vkFillet_bv64_shift_fail
#assert_std3 vkFillet_fail6_iff
#assert_std3 vkFillet_fail5_iff
#assert_std3 vkFillet_check_plane_wp
#assert_std3 vkFillet_check_box_wp
#assert_std3 vkFillet_plane_plane_cyl_wp
#assert_std3 vkFillet_plane_cyl_torus_wp
#assert_std3 vkFillet_3plane_sphere_wp
#assert_std3 vkFillet_check_cyl_g1_cert_wp
#assert_std3 vkFillet_check_torus_g1_cert_wp
#assert_std3 vkFillet_check_sphere_g1_cert_wp
#assert_std3 vkFillet_eval_rounded_box_sdf_sign_wp

end LeanQbe.T.Examples.BRep.Proofs
