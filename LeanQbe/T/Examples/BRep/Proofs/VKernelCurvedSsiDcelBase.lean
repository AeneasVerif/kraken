/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

/-!
# Stage V3 Layer 4 Typed DCEL Heap Algebra & Combinatorial Helpers (`VKernelCurvedSsiDcelBase`)

Shared O(1) typed array load/store/lifting WP steppers and pure Stage-1..4 combinatorial bridge
lemmas supporting 100% Tier-1 full functional `byteSem` proofs for all `8` DCEL arrangement
producer functions (`dcel_init_twins`, `dcel_build_twins_stars`, `dcel_sort_wire_stars`,
`dcel_cycle_is_ccw`, `dcel_extract_cycles`, `dcel_ray_climb_cw`, `dcel_bind_holes`,
`arrange_uv_dcel`).
-/

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.Examples.BRep.Ref
open Std.ExtHashMap
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open Std.ExtHashMap
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Bitwise, Arithmetic, Comparison, & Call WP Steppers -/

public theorem vkSsi_wp_and64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.and i64, args := (a, b, ()) } k) m := hk

public theorem vkSsi_wp_or32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i32, i32], code := OpCode.or i32, args := (a, b, ()) } k) m := hk

public theorem vkSsi_wp_and32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i32, i32], code := OpCode.and i32, args := (a, b, ()) } k) m := hk

public theorem vkSsi_dcel_mul2_toNat {a : BitVec 64} (ha : a.toNat < vkSsiMaxArcs) :
    (a * (2 : BitVec 64)).toNat = 2 * a.toNat ∧
    (a * (2 : BitVec 64) + (1 : BitVec 64)).toNat = 2 * a.toNat + 1 := by
  unfold vkSsiMaxArcs at *
  have h1 : (a * (2 : BitVec 64)).toNat = 2 * a.toNat := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨h1, ?_⟩
  rw [BitVec.toNat_add, h1, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

public theorem vkSsi_dcel_shr1_toNat (x : BitVec 64) :
    (x >>> ((1 : BitVec 64).toNat % 64)).toNat = x.toNat / 2 := by
  have h1 : (1 : BitVec 64).toNat % 64 = 1 := by decide
  rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem vkSsi_dcel_and1_eq0_iff (x : BitVec 64) :
    (x &&& (1 : BitVec 64)) = 0#64 ↔ x.toNat % 2 = 0 := by
  have hm : (x &&& (1 : BitVec 64)).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 2 ^ 1 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1
  constructor
  · intro h; rw [← hm, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [hm, h]; rfl

public theorem vkSsi_dcel_ofInt_toInt {z : Int} (h : vkSsiInI64 z) :
    (BitVec.ofInt 64 z).toInt = z := by
  unfold vkSsiInI64 at h
  rw [BitVec.toInt_ofInt]
  have h1 : (2 ^ (64 - 1) : Int) = 2 ^ 63 := by decide
  have h2 : (2 ^ 64 : Int) = 2 * 2 ^ 63 := by decide
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

public theorem vkSsi_dcel_coord_ok {z : Int} (hz : vkSsiInI64 z)
    (hOk : CmpOp.evalBits CmpOp.ugt (BitVec.ofInt 64 z + (65536 : BitVec 64))
      (131072 : BitVec 64) = false) : vkSsiCoordOk z := by
  have hle := vkSsi_ugt_false hOk
  rw [show (131072 : BitVec 64).toNat = 131072 from rfl] at hle
  unfold vkSsiInI64 at hz; unfold vkSsiCoordOk vkSsiMaxCoord
  have hAdd : (BitVec.ofInt 64 z + (65536 : BitVec 64)).toNat =
      ((z + 65536) % (2 ^ 64 : Int)).toNat := by
    have h64 : (65536 : BitVec 64) = BitVec.ofInt 64 65536 := by decide
    rw [h64, ← BitVec.ofInt_add, BitVec.toNat_ofInt]; rfl
  rw [hAdd] at hle; omega

public theorem vkSsi_dcel_tan_ok {z : Int} (hz : vkSsiInI64 z)
    (hOk : CmpOp.evalBits CmpOp.ugt (BitVec.ofInt 64 z + (1048576 : BitVec 64))
      (2097152 : BitVec 64) = false) : vkSsiTanOk z := by
  have hle := vkSsi_ugt_false hOk
  rw [show (2097152 : BitVec 64).toNat = 2097152 from rfl] at hle
  unfold vkSsiInI64 at hz; unfold vkSsiTanOk vkSsiMaxTan
  have hAdd : (BitVec.ofInt 64 z + (1048576 : BitVec 64)).toNat =
      ((z + 1048576) % (2 ^ 64 : Int)).toNat := by
    have h64 : (1048576 : BitVec 64) = BitVec.ofInt 64 1048576 := by decide
    rw [h64, ← BitVec.ofInt_add, BitVec.toNat_ofInt]; rfl
  rw [hAdd] at hle; omega

public theorem vkSsi_dcel_or_ne0 {x y : Int} (hx : vkSsiInI64 x) (hy : vkSsiInI64 y)
    (hNe : CmpOp.evalBits CmpOp.eq (BitVec.ofInt 64 x ||| BitVec.ofInt 64 y) (0 : BitVec 64) =
      false) : x ≠ 0 ∨ y ≠ 0 := by
  have hne : (BitVec.ofInt 64 x ||| BitVec.ofInt 64 y) ≠ 0#64 := of_decide_eq_false hNe
  by_cases hx0 : x = 0
  · right; intro hy0; subst hx0; subst hy0; exact hne rfl
  · exact Or.inl hx0

public theorem vkSsi_dcel_prod_eq_iff {a c : Int} {b d : Nat}
    (ha : vkSsiCoordOk a) (hc : vkSsiCoordOk c)
    (hb : b ≤ vkSsiMaxCoordNat) (hd : d ≤ vkSsiMaxCoordNat) :
    (BitVec.ofInt 64 a * BitVec.ofNat 64 d = BitVec.ofInt 64 c * BitVec.ofNat 64 b) ↔
      a * (d : Int) = c * (b : Int) := by
  unfold vkSsiCoordOk vkSsiMaxCoord vkSsiMaxCoordNat at *
  have hDb : BitVec.ofNat 64 d = BitVec.ofInt 64 (d : Int) := by
    apply BitVec.eq_of_toNat_eq; simp
  have hBb : BitVec.ofNat 64 b = BitVec.ofInt 64 (b : Int) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hDb, hBb, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul]
  have hBnd1 : vkSsiInI64 (a * (d : Int)) := by
    unfold vkSsiInI64
    have h1 : -65536 * (d : Int) ≤ a * (d : Int) := Int.mul_le_mul_of_nonneg_right ha.1 (by omega)
    have h2 : a * (d : Int) ≤ 65536 * (d : Int) := Int.mul_le_mul_of_nonneg_right ha.2 (by omega)
    omega
  have hBnd2 : vkSsiInI64 (c * (b : Int)) := by
    unfold vkSsiInI64
    have h1 : -65536 * (b : Int) ≤ c * (b : Int) := Int.mul_le_mul_of_nonneg_right hc.1 (by omega)
    have h2 : c * (b : Int) ≤ 65536 * (b : Int) := Int.mul_le_mul_of_nonneg_right hc.2 (by omega)
    omega
  constructor
  · intro h
    have h' := congrArg BitVec.toInt h
    rwa [vkSsi_dcel_ofInt_toInt hBnd1, vkSsi_dcel_ofInt_toInt hBnd2] at h'
  · intro h; rw [h]

public theorem vkSsi_dcel_zext_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem vkSsi_dcel_trunc_ofNat64 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 (n % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.mod_lt n (by decide))]

public theorem vkSsi_dcel_trunc_ofNat64_small {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  rw [vkSsi_dcel_trunc_ofNat64 (by omega), Nat.mod_eq_of_lt hn]

public theorem vkSsi_wp_call_rat_lt_exact {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {n1 n2 : Int} {d1 d2 : Nat} {k : Tup Val [i64] → Expr Val Cont rs}
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec)
    (hn1 : vkSsiCoordOk n1) (hd1 : d1 ≤ vkSsiMaxCoordNat)
    (hn2 : vkSsiCoordOk n2) (hd2 : d2 ≤ vkSsiMaxCoordNat)
    (hk : ∀ ret : BitVec 64, (ret = 0#64 ∨ ret = 1#64) →
      (ret = 1#64 ↔ vkSsiRatLt n1 d1 n2 d2) →
      (ret = 1#64 ↔ vkSsiRatLtB n1 d1 n2 d2 = true) →
      wp Γ Q X (k (ret, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_rat_lt_i64"
        (Arg.var (BitVec.ofInt 64 n1), Arg.var (BitVec.ofNat 64 d1),
         Arg.var (BitVec.ofInt 64 n2), Arg.var (BitVec.ofNat 64 d2), ()) k) m := by
  apply wp_call_of_spec; apply hRat
  dsimp only [vals, Arg.val, brepVkSsiRatLtI64Spec]
  intro hBridge
  unfold vkSsiCoordOk vkSsiMaxCoord vkSsiMaxCoordNat at *
  have h1 : (BitVec.ofInt 64 n1).toInt = n1 := vkSsi_dcel_ofInt_toInt ⟨by omega, by omega⟩
  have h2 : (BitVec.ofInt 64 n2).toInt = n2 := vkSsi_dcel_ofInt_toInt ⟨by omega, by omega⟩
  have hd1' : (BitVec.ofNat 64 d1).toNat = d1 := vkSsi_bv64_ofNat_toNat (by omega)
  have hd2' : (BitVec.ofNat 64 d2).toNat = d2 := vkSsi_bv64_ofNat_toNat (by omega)
  have hIff := hBridge ⟨by rw [h1]; unfold vkSsiTanOk vkSsiMaxTan; omega,
    by rw [hd1']; omega, by rw [h2]; unfold vkSsiTanOk vkSsiMaxTan; omega, by rw [hd2']; omega⟩
  rw [h1, h2, hd1', hd2'] at hIff
  refine hk _ (by split <;> simp) hIff (hIff.trans (vkSsiRatLtB_iff n1 d1 n2 d2).symm)

public theorem vkSsi_wp_call_angle_lt_exact {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {tx1 ty1 k1 tx2 ty2 k2 : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (hAng : Γ.Has "brep_vkssi_angle_lt" brepVkSsiAngleLtSpec)
    (h1 : dcel2dTangentBounded tx1 ty1 k1) (h2 : dcel2dTangentBounded tx2 ty2 k2)
    (hk : ∀ ret : BitVec 64, (ret = 0#64 ∨ ret = 1#64) →
      (ret = 1#64 ↔ vkSsiAngleLt tx1 ty1 k1 tx2 ty2 k2) →
      wp Γ Q X (k (ret, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_angle_lt"
        (Arg.var (BitVec.ofInt 64 tx1), Arg.var (BitVec.ofInt 64 ty1),
         Arg.var (BitVec.ofInt 64 k1), Arg.var (BitVec.ofInt 64 tx2),
         Arg.var (BitVec.ofInt 64 ty2), Arg.var (BitVec.ofInt 64 k2), ()) k) m := by
  apply wp_call_of_spec; apply hAng
  dsimp only [vals, Arg.val, brepVkSsiAngleLtSpec]
  intro ret hret hIff
  unfold dcel2dTangentBounded dcel2dTangentBound at h1 h2
  have hx1 := vkSsi_dcel_ofInt_toInt (z := tx1) ⟨by omega, by omega⟩
  have hy1 := vkSsi_dcel_ofInt_toInt (z := ty1) ⟨by omega, by omega⟩
  have hk1 := vkSsi_dcel_ofInt_toInt (z := k1) ⟨by omega, by omega⟩
  have hx2 := vkSsi_dcel_ofInt_toInt (z := tx2) ⟨by omega, by omega⟩
  have hy2 := vkSsi_dcel_ofInt_toInt (z := ty2) ⟨by omega, by omega⟩
  have hk2 := vkSsi_dcel_ofInt_toInt (z := k2) ⟨by omega, by omega⟩
  have hRes := hIff ⟨by rw [hx1]; exact ⟨h1.1, h1.2.1⟩, by rw [hy1]; exact ⟨h1.2.2.1, h1.2.2.2.1⟩,
    by rw [hk1]; exact h1.2.2.2.2.2, by rw [hx2]; exact ⟨h2.1, h2.2.1⟩,
    by rw [hy2]; exact ⟨h2.2.2.1, h2.2.2.2.1⟩, by rw [hk2]; exact h2.2.2.2.2.2⟩
  rw [hx1, hy1, hk1, hx2, hy2, hk2] at hRes
  refine hk ret hret ⟨fun h => ?_, fun h => ?_⟩
  · rcases hRes with ⟨_, hlt⟩ | ⟨h0, _⟩
    · exact hlt
    · rw [h] at h0; cases h0
  · rcases hRes with ⟨h1', _⟩ | ⟨_, hnot⟩
    · exact h1'
    · exact absurd h hnot

public theorem vkSsi_wp_call_right_angle_lt_exact {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : XPost} {m : Mem 64} {tx1 ty1 k1 tx2 ty2 k2 : Int}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hRAng : Γ.Has "brep_vkssi_right_angle_lt" brepVkSsiRightAngleLtSpec)
    (h1 : dcel2dTangentBounded tx1 ty1 k1) (h2 : dcel2dTangentBounded tx2 ty2 k2)
    (hk : ∀ ret : BitVec 64, (ret = 0#64 ∨ ret = 1#64) →
      (ret = 1#64 ↔ vkSsiRightAngleLtB tx1 ty1 k1 tx2 ty2 k2 = true) →
      wp Γ Q X (k (ret, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_right_angle_lt"
        (Arg.var (BitVec.ofInt 64 tx1), Arg.var (BitVec.ofInt 64 ty1),
         Arg.var (BitVec.ofInt 64 k1), Arg.var (BitVec.ofInt 64 tx2),
         Arg.var (BitVec.ofInt 64 ty2), Arg.var (BitVec.ofInt 64 k2), ()) k) m := by
  apply wp_call_of_spec; apply hRAng
  dsimp only [vals, Arg.val, brepVkSsiRightAngleLtSpec]
  intro ret hret hIff
  unfold dcel2dTangentBounded dcel2dTangentBound at h1 h2
  have hx1 := vkSsi_dcel_ofInt_toInt (z := tx1) ⟨by omega, by omega⟩
  have hy1 := vkSsi_dcel_ofInt_toInt (z := ty1) ⟨by omega, by omega⟩
  have hk1 := vkSsi_dcel_ofInt_toInt (z := k1) ⟨by omega, by omega⟩
  have hx2 := vkSsi_dcel_ofInt_toInt (z := tx2) ⟨by omega, by omega⟩
  have hy2 := vkSsi_dcel_ofInt_toInt (z := ty2) ⟨by omega, by omega⟩
  have hk2 := vkSsi_dcel_ofInt_toInt (z := k2) ⟨by omega, by omega⟩
  have hRes := hIff ⟨by rw [hx1]; exact ⟨h1.1, h1.2.1⟩, by rw [hy1]; exact ⟨h1.2.2.1, h1.2.2.2.1⟩,
    by rw [hk1]; exact h1.2.2.2.2.2, by rw [hx2]; exact ⟨h2.1, h2.2.1⟩,
    by rw [hy2]; exact ⟨h2.2.2.1, h2.2.2.2.1⟩, by rw [hk2]; exact h2.2.2.2.2.2⟩
  rw [hx1, hy1, hk1, hx2, hy2, hk2] at hRes
  refine hk ret hret ?_
  rw [vkSsiRightAngleLtB_iff]
  constructor
  · intro h; rcases hRes with ⟨_, hlt⟩ | ⟨h0, _⟩
    · exact hlt
    · rw [h] at h0; cases h0
  · intro h; rcases hRes with ⟨h1', _⟩ | ⟨_, hnot⟩
    · exact h1'
    · exact absurd h hnot

/-! ## 2. Header Loads & Read-Only Typed `Vert2` / `Arc` Load Steppers -/

public theorem vkSsi_dcel_outHdr_loads
    {outPtr euPtr hesPtr cycPtr starsPtr facPtr : BitVec 64}
    {heCap cycCap faceCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiArrangeOutHdrAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
      heCap cycCap faceCap ⋆ F) m) :
    heCap ≤ vkAlgMaxCount ∧ cycCap ≤ vkAlgMaxCount ∧ faceCap ≤ vkAlgMaxCount ∧
    loadVal m i64 outPtr = some euPtr ∧
    loadVal m i64 (outPtr + (8 : BitVec 64)) = some hesPtr ∧
    loadVal m i64 (outPtr + (16 : BitVec 64)) = some cycPtr ∧
    loadVal m i64 (outPtr + (24 : BitVec 64)) = some starsPtr ∧
    loadVal m i64 (outPtr + (32 : BitVec 64)) = some facPtr ∧
    loadVal m i64 (outPtr + (40 : BitVec 64)) = some (BitVec.ofNat 64 heCap) ∧
    loadVal m i64 (outPtr + (48 : BitVec 64)) = some (BitVec.ofNat 64 cycCap) ∧
    loadVal m i64 (outPtr + (56 : BitVec 64)) = some (BitVec.ofNat 64 faceCap) := by
  obtain ⟨m1, m2, hu, hdj, ⟨h1, h2, h3, ha⟩, hF⟩ := sep_iff.mp hm
  have hA : (array64 outPtr [euPtr, hesPtr, cycPtr, starsPtr, facPtr,
      BitVec.ofNat 64 heCap, BitVec.ofNat 64 cycCap, BitVec.ofNat 64 faceCap] ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩
  exact ⟨h1, h2, h3,
    by simpa using loadVal_array64 (i := 0) (by simp) hA,
    loadVal_array64 (i := 1) (by simp) hA, loadVal_array64 (i := 2) (by simp) hA,
    loadVal_array64 (i := 3) (by simp) hA, loadVal_array64 (i := 4) (by simp) hA,
    loadVal_array64 (i := 5) (by simp) hA, loadVal_array64 (i := 6) (by simp) hA,
    loadVal_array64 (i := 7) (by simp) hA⟩

public theorem vkSsi_dcel_scrHdr_loads
    {scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64}
    {vCap hCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ F) m) :
    vCap ≤ vkAlgMaxCount ∧ hCap ≤ vkAlgMaxCount ∧
    loadVal m i64 scrPtr = some degPtr ∧
    loadVal m i64 (scrPtr + (8 : BitVec 64)) = some offPtr ∧
    loadVal m i64 (scrPtr + (16 : BitVec 64)) = some hcPtr ∧
    loadVal m i64 (scrPtr + (24 : BitVec 64)) = some ufPtr ∧
    loadVal m i64 (scrPtr + (32 : BitVec 64)) = some cmPtr ∧
    loadVal m i64 (scrPtr + (40 : BitVec 64)) = some (BitVec.ofNat 64 vCap) ∧
    loadVal m i64 (scrPtr + (48 : BitVec 64)) = some (BitVec.ofNat 64 hCap) ∧
    loadVal m i64 (scrPtr + (56 : BitVec 64)) = some surfBv := by
  obtain ⟨m1, m2, hu, hdj, ⟨h1, h2, ha⟩, hF⟩ := sep_iff.mp hm
  have hA : (array64 scrPtr [degPtr, offPtr, hcPtr, ufPtr, cmPtr,
      BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv] ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩
  exact ⟨h1, h2,
    by simpa using loadVal_array64 (i := 0) (by simp) hA,
    loadVal_array64 (i := 1) (by simp) hA, loadVal_array64 (i := 2) (by simp) hA,
    loadVal_array64 (i := 3) (by simp) hA, loadVal_array64 (i := 4) (by simp) hA,
    loadVal_array64 (i := 5) (by simp) hA, loadVal_array64 (i := 6) (by simp) hA,
    loadVal_array64 (i := 7) (by simp) hA⟩

public theorem vkSsi_dcel_scrPtrs_to_hdr
    {scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64}
    {vCap hCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ F) m) :
    (VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
     VkSsiWordSlots degPtr vCap ⋆ VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots hcPtr hCap ⋆
     VkSsiWordSlots ufPtr vCap ⋆ VkSsiWordSlots cmPtr vCap ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨h1, h2, ha⟩, hF⟩ := sep_iff.mp hm
  have hAll : (array64 scrPtr [degPtr, offPtr, hcPtr, ufPtr, cmPtr,
      BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv] ⋆
      (VkSsiWordSlots degPtr vCap ⋆ VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots hcPtr hCap ⋆
       VkSsiWordSlots ufPtr vCap ⋆ VkSsiWordSlots cmPtr vCap ⋆ F)) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hAll
  exact fperm% (sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨h1, h2, haa⟩, hba⟩ :
    (VkSsiArrangeScrHdrAt _ _ _ _ _ _ _ _ _ ⋆ _) m)

public theorem vkSsi_dcel_scrPtrs_of_hdr
    {scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv : BitVec 64}
    {vCap hCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
     VkSsiWordSlots degPtr vCap ⋆ VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots hcPtr hCap ⋆
     VkSsiWordSlots ufPtr vCap ⋆ VkSsiWordSlots cmPtr vCap ⋆ F) m) :
    (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ F) m := by
  have hm' : (VkSsiArrangeScrHdrAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
      (VkSsiWordSlots degPtr vCap ⋆ VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots hcPtr hCap ⋆
       VkSsiWordSlots ufPtr vCap ⋆ VkSsiWordSlots cmPtr vCap ⋆ F)) m := fperm% hm
  obtain ⟨m1, m2, hu, hdj, ⟨h1, h2, ha⟩, hF⟩ := sep_iff.mp hm'
  have hAll : ((array64 scrPtr [degPtr, offPtr, hcPtr, ufPtr, cmPtr,
      BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv] ⋆
      VkSsiWordSlots degPtr vCap ⋆ VkSsiWordSlots offPtr vCap ⋆ VkSsiWordSlots hcPtr hCap ⋆
      VkSsiWordSlots ufPtr vCap ⋆ VkSsiWordSlots cmPtr vCap) ⋆ F) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (array64 scrPtr _ ⋆ _) m)
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hAll
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨h1, h2, haa⟩, hba⟩

public theorem vkSsi_dcel_vert2_addr (base iBv : BitVec 64) {nv : Nat}
    (hi : iBv.toNat < nv) (hnv : nv < 2 ^ 57) :
    base + iBv * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * iBv.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (64 : BitVec 64).toNat = 64 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

public theorem vkSsi_dcel_arc_addr (base iBv : BitVec 64) {na : Nat}
    (hi : iBv.toNat < na) (hna : na < 2 ^ 56) :
    base + iBv * (128 : BitVec 64) = base + BitVec.ofNat 64 (128 * iBv.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (128 : BitVec 64).toNat = 128 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

public theorem vkSsi_wp_load_vert2_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m mR : Mem 64} {base iBv : BitVec 64} {verts : List VkSsiVert2Model}
    {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hi : iBv.toNat < verts.length)
    (hRo : VkSsiVert2RoArrayAt base verts mR) (hEq : (Eq mR ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (verts[iBv.toNat]'hi).vertId)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.load i64 (Arg.var p2.fst) k) m := by
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; dsimp only [Arg.val]
  rw [vkSsi_dcel_vert2_addr base iBv hi hRo.1]
  exact vkSsi_wp_load64 (loadVal_frame hEq (hRo.2 iBv.toNat hi).2.2.2.2.2.2.2.2.1) hk

public theorem vkSsi_wp_load_vert2_fld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m mR : Mem 64} {base off iBv val : BitVec 64} {verts : List VkSsiVert2Model}
    {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hi : iBv.toNat < verts.length) (hRo : VkSsiVert2RoArrayAt base verts mR)
    (hEq : (Eq mR ⋆ F) m)
    (hLd : loadVal mR i64 (base + BitVec.ofNat 64 (64 * iBv.toNat) + off) = some val)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) k) m := by
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64; dsimp only [Arg.val]
  rw [vkSsi_dcel_vert2_addr base iBv hi hRo.1]
  exact vkSsi_wp_load64 (loadVal_frame hEq hLd) hk

public theorem vkSsi_wp_load_arc_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m mR : Mem 64} {base iBv : BitVec 64} {arcs : List VkSsiArcModel}
    {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hi : iBv.toNat < arcs.length)
    (hRo : VkSsiArcRoArrayAt base arcs mR) (hEq : (Eq mR ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (arcs[iBv.toNat]'hi).curveId)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 128, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.load i64 (Arg.var p2.fst) k) m := by
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; dsimp only [Arg.val]
  rw [vkSsi_dcel_arc_addr base iBv hi hRo.1]
  exact vkSsi_wp_load64
    (loadVal_frame hEq (hRo.2 iBv.toNat hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hk

public theorem vkSsi_wp_load_arc_fld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m mR : Mem 64} {base off iBv val : BitVec 64} {arcs : List VkSsiArcModel}
    {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hi : iBv.toNat < arcs.length) (hRo : VkSsiArcRoArrayAt base arcs mR)
    (hEq : (Eq mR ⋆ F) m)
    (hLd : loadVal mR i64 (base + BitVec.ofNat 64 (128 * iBv.toNat) + off) = some val)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 128, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) k) m := by
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64; dsimp only [Arg.val]
  rw [vkSsi_dcel_arc_addr base iBv hi hRo.1]
  exact vkSsi_wp_load64 (loadVal_frame hEq hLd) hk

/-! ## 3. `VkSsiU64CapArrayAt` Typed Load/Store/Lift Algebra & `uf_find` Call -/

public theorem vkSsiU64CapArray_of_slots {base : BitVec 64} {n cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hn : n ≤ cap) (hcap : cap ≤ vkAlgMaxCount)
    (hm : (VkSsiWordSlots base cap ⋆ F) m) :
    ∃ xs : List Nat, xs.length = n ∧ (VkSsiU64CapArrayAt base xs cap ⋆ F) m := by
  have hm' : (VkSsiWordSlots base (n + (cap - n)) ⋆ F) m := by rwa [Nat.add_sub_of_le hn]
  have hSp : (VkSsiWordSlots base n ⋆
      (VkSsiWordSlots (base + BitVec.ofNat 64 (8 * n)) (cap - n) ⋆ F)) m :=
    fperm% (vkSsiWordSlots_split_sep hm')
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, ha⟩, hF⟩ := sep_iff.mp hSp
  let xs := ws.map BitVec.toNat
  have hxsLen : xs.length = n := by simp [xs, hlen]
  have hMap : xs.map (BitVec.ofNat 64) = ws := by
    simp only [xs, List.map_map]
    exact List.map_id'' (fun w => by simp) ws
  have hBnd : ∀ x ∈ xs, x < 2 ^ 64 := by
    intro x hx; simp only [xs, List.mem_map] at hx
    rcases hx with ⟨w, _, rfl⟩; exact w.isLt
  have hU64 : (VkSsiU64ArrayAt base xs ⋆
      (VkSsiWordSlots (base + BitVec.ofNat 64 (8 * xs.length)) (cap - xs.length) ⋆ F)) m := by
    rw [hxsLen]; exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨hBnd, by rwa [hMap]⟩, hF⟩
  have hAll : ((VkSsiU64ArrayAt base xs ⋆
      VkSsiWordSlots (base + BitVec.ofNat 64 (8 * xs.length)) (cap - xs.length)) ⋆ F) m :=
    fperm% hU64
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hAll
  exact ⟨xs, hxsLen, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨by omega, hcap, haa⟩, hba⟩⟩

public theorem vkSsiU64CapArray_to_slots {base : BitVec 64} {xs : List Nat} {cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiU64CapArrayAt base xs cap ⋆ F) m) :
    (VkSsiWordSlots base cap ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hlen, _, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (VkSsiU64ArrayAt base xs ⋆
      (VkSsiWordSlots (base + BitVec.ofNat 64 (8 * xs.length)) (cap - xs.length) ⋆ F)) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  obtain ⟨ma, mb, hua, hdja, ⟨_, haa⟩, hba⟩ := sep_iff.mp h1
  have h2 : (VkSsiWordSlots base xs.length ⋆
      VkSsiWordSlots (base + BitVec.ofNat 64 (8 * xs.length)) (cap - xs.length) ⋆ F) m :=
    fperm% (sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨xs.map (BitVec.ofNat 64), by simp, haa⟩, hba⟩ :
      (VkSsiWordSlots base xs.length ⋆ (_ ⋆ F)) m)
  have h3 := vkSsiWordSlots_join_sep h2
  rwa [Nat.add_sub_of_le hlen] at h3

public theorem vkSsi_wp_addr_slot64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {base iBv : BitVec 64} {cap : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (8 * iBv.toNat), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var iBv, Arg.imm 8, ()) }
        fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } k) m := by
  have haddr : base + iBv * (8 : BitVec 64) = base + BitVec.ofNat 64 (8 * iBv.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; dsimp only [Arg.val]; rw [haddr]; exact hk

public theorem vkSsiU64CapArray_load {base : BitVec 64} {xs : List Nat} {cap i : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (VkSsiU64CapArrayAt base xs cap ⋆ F) m) :
    xs.getD i 0 < 2 ^ 64 ∧
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (BitVec.ofNat 64 (xs.getD i 0)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (VkSsiU64ArrayAt base xs ⋆
      (VkSsiWordSlots (base + BitVec.ofNat 64 (8 * xs.length)) (cap - xs.length) ⋆ F)) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  obtain ⟨_, _, _, _, ⟨hBnd, _⟩, _⟩ := sep_iff.mp h1
  have hl := vkSsiU64ArrayAt_load hi h1
  have hgd : xs.getD i 0 = xs[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hgd]; exact ⟨hBnd _ (List.getElem_mem hi), hl⟩

public theorem vkSsiU64CapArray_store {base : BitVec 64} {xs : List Nat} {cap i v : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (hv : v < 2 ^ 64)
    (hm : (VkSsiU64CapArrayAt base xs cap ⋆ F) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * i)) ∧
    (VkSsiU64CapArrayAt base (xs.set i v) cap ⋆ F)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hlen, hcap, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (VkSsiU64ArrayAt base xs ⋆
      (VkSsiWordSlots (base + BitVec.ofNat 64 (8 * xs.length)) (cap - xs.length) ⋆ F)) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  obtain ⟨hok, hm'⟩ := vkSsiU64ArrayAt_store (i := i) (v := v) hi hv h1
  have hAll : ((VkSsiU64ArrayAt base (xs.set i v) ⋆
      VkSsiWordSlots (base + BitVec.ofNat 64 (8 * (xs.set i v).length))
        (cap - (xs.set i v).length)) ⋆ F)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v)) := by
    simp only [List.length_set]; exact fperm% hm'
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hAll
  exact ⟨hok, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨by simp [hlen], hcap, haa⟩, hba⟩⟩

public theorem vkSsi_wp_load_u64cap_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {xs : List Nat} {cap : Nat}
    {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hi : iBv.toNat < xs.length) (hm : (VkSsiU64CapArrayAt base xs cap ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (xs.getD iBv.toNat 0))) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var iBv, Arg.imm 8, ()) }
        fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.load i64 (Arg.var p2.fst) k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, _⟩, _⟩ := sep_iff.mp hm
  apply vkSsi_wp_addr_slot64 (by omega) hcap
  exact vkSsi_wp_load64 (vkSsiU64CapArray_load hi hm).2 hk

public theorem vkSsi_wp_store_u64cap_at {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {i cap : Nat} {vArg : Arg Val i64} {xs : List Nat}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : i < xs.length) (hm : (VkSsiU64CapArrayAt base xs cap ⋆ F) m)
    (hk : ∀ m', (VkSsiU64CapArrayAt base (xs.set i vArg.val.toNat) cap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var (base + BitVec.ofNat 64 (8 * i))) k) m := by
  obtain ⟨ok, hm'⟩ := vkSsiU64CapArray_store (v := vArg.val.toNat) hi vArg.val.isLt hm
  rw [BitVec.ofNat_toNat] at hm'
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_store_u64cap_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {vArg : Arg Val i64}
    {xs : List Nat} {cap : Nat} {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : iBv.toNat < xs.length) (hm : (VkSsiU64CapArrayAt base xs cap ⋆ F) m)
    (hk : ∀ m', (VkSsiU64CapArrayAt base (xs.set iBv.toNat vArg.val.toNat) cap ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var iBv, Arg.imm 8, ()) }
        fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.store vArg (Arg.var p2.fst) k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, _⟩, _⟩ := sep_iff.mp hm
  apply vkSsi_wp_addr_slot64 (by omega) hcap
  exact vkSsi_wp_store_u64cap_at base hi hm hk

public theorem vkSsi_wp_call_uf_find_exact {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (ufPtr : BitVec 64) {xArg : Arg Val i64} {nvBv : BitVec 64}
    {uf : List Nat} {vCap : Nat} {F : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hUf : Γ.Has "brep_vkssi_uf_find" brepVkSsiUfFindSpec)
    (hnvPos : 0 < nvBv.toNat) (hnvHi : nvBv.toNat ≤ vkSsiMaxVerts) (hnvLe : nvBv.toNat ≤ uf.length)
    (hm : (VkSsiU64CapArrayAt ufPtr uf vCap ⋆ F) m)
    (hk : let r := vkSsiUfRoot uf nvBv.toNat xArg.val.toNat
      r < nvBv.toNat →
      (VkSsiUfForest uf nvBv.toNat → xArg.val.toNat < nvBv.toNat →
        uf.getD r nvBv.toNat = r ∧ vkSsiUfRoot uf nvBv.toNat r = r) →
      wp Γ Q X (k (BitVec.ofNat 64 r, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkssi_uf_find"
        (Arg.var ufPtr, xArg, Arg.var nvBv, ()) k) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (VkSsiU64ArrayAt ufPtr uf ⋆ _) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  apply wp_call_of_spec; apply hUf
  dsimp only [vals, Arg.val, brepVkSsiUfFindSpec]
  exact ⟨uf, _, hnvPos, hnvHi, hnvLe, h1, fun ⟨hr, hfix⟩ => hk hr hfix⟩

/-! ## 4. Generic 8-Word FlatMap Array Algebra (`He`, `Cyc`, `Star`, `Face`, `Euler`) -/

private theorem vkSsi_flatMap8_length {α β : Type} (f : α → List β)
    (hf : ∀ x, (f x).length = 8) (xs : List α) :
    (xs.flatMap f).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, hf a, ih]; omega

private theorem vkSsi_flatMap8_getElem {α β : Type} (f : α → List β)
    (hf : ∀ x, (f x).length = 8) (xs : List α) {i fld : Nat}
    (hi : i < xs.length) (hfld : fld < 8) :
    (xs.flatMap f)[8 * i + fld]'(by rw [vkSsi_flatMap8_length f hf xs]; omega) =
      (f (xs[i]'hi))[fld]'(by rw [hf]; exact hfld) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact List.getElem_append_left (by rw [hf]; exact hfld)
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hf]; omega)]
      have heq : 8 * (i' + 1) + fld - (f a).length = 8 * i' + fld := by rw [hf]; omega
      simp only [heq]
      exact ih (by simp at hi; omega)

private theorem vkSsi_list_set_append {β : Type} (l1 l2 : List β) (k : Nat) (v : β) :
    (l1 ++ l2).set k v =
      if k < l1.length then l1.set k v ++ l2 else l1 ++ l2.set (k - l1.length) v := by
  induction l1 generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.cons_append, List.set_cons_succ, List.length_cons, ih]
      by_cases h : k' < t.length
      · have h1 : k' + 1 < t.length + 1 := by omega
        simp [h, h1]
      · have h1 : ¬ k' + 1 < t.length + 1 := by omega
        have h2 : k' + 1 - (t.length + 1) = k' - t.length := by omega
        simp [h, h1, h2]

private theorem vkSsi_flatMap8_set {α β : Type} (f : α → List β)
    (hf : ∀ x, (f x).length = 8) (xs : List α) {i fld : Nat} (y : α) (v : β)
    (hi : i < xs.length) (hfld : fld < 8) (hset : (f (xs[i]'hi)).set fld v = f y) :
    (xs.flatMap f).set (8 * i + fld) v = (xs.set i y).flatMap f := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, List.set_cons_zero, Nat.mul_zero, Nat.zero_add]
      rw [vkSsi_list_set_append]
      simp only [show fld < (f a).length by rw [hf]; exact hfld, ↓reduceIte]
      simp only [List.getElem_cons_zero] at hset
      rw [hset]
    | succ i' =>
      simp only [List.flatMap_cons, List.set_cons_succ]
      rw [vkSsi_list_set_append]
      simp only [show ¬ 8 * (i' + 1) + fld < (f a).length by rw [hf]; omega, ↓reduceIte]
      have hsub : 8 * (i' + 1) + fld - (f a).length = 8 * i' + fld := by rw [hf]; omega
      rw [hsub]
      simp only [List.getElem_cons_succ] at hset
      rw [ih (by simp at hi; omega) hset]

public theorem vkSsiU32Slots_split {p : BitVec 64} {a b : Nat} {m : Mem 64}
    (h : VkSsiU32Slots p (a + b) m) :
    (VkSsiU32Slots p a ⋆ VkSsiU32Slots (p + BitVec.ofNat 64 (4 * a)) b) m := by
  rcases h with ⟨ws, hlen, ha⟩
  have hsp : ws = ws.take a ++ ws.drop a := (List.take_append_drop a ws).symm
  rw [hsp, array_append (t := i32)] at ha
  have hta : (ws.take a).length = a := by rw [List.length_take, hlen]; omega
  have hda : (ws.drop a).length = b := by rw [List.length_drop, hlen]; omega
  rw [hta, show i32.bytes = 4 from rfl] at ha
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp ha
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨ws.take a, hta, h1⟩, ⟨ws.drop a, hda, h2⟩⟩

public theorem vkSsiU32Slots_join {p : BitVec 64} {a b : Nat} {m : Mem 64}
    (h : (VkSsiU32Slots p a ⋆ VkSsiU32Slots (p + BitVec.ofNat 64 (4 * a)) b) m) :
    VkSsiU32Slots p (a + b) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨w1, hl1, ha1⟩, ⟨w2, hl2, ha2⟩⟩ := sep_iff.mp h
  refine ⟨w1 ++ w2, by simp [hl1, hl2], ?_⟩
  rw [array_append (t := i32), hl1, show i32.bytes = 4 from rfl]
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ha1, ha2⟩

public theorem vkSsiU32Slots_split_sep {p : BitVec 64} {a b : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (VkSsiU32Slots p (a + b) ⋆ F) m) :
    (VkSsiU32Slots p a ⋆ VkSsiU32Slots (p + BitVec.ofNat 64 (4 * a)) b ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
  exact fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, vkSsiU32Slots_split h1, h2⟩ : ((_ ⋆ _) ⋆ F) m)

public theorem vkSsiU32Slots_join_sep {p : BitVec 64} {a b : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (VkSsiU32Slots p a ⋆ VkSsiU32Slots (p + BitVec.ofNat 64 (4 * a)) b ⋆ F) m) :
    (VkSsiU32Slots p (a + b) ⋆ F) m := by
  have h' : ((VkSsiU32Slots p a ⋆ VkSsiU32Slots (p + BitVec.ofNat 64 (4 * a)) b) ⋆ F) m :=
    fperm% h
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h'
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, vkSsiU32Slots_join h1, h2⟩

private def vkSsiChunk8 {α : Type} : List α → List (List α)
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
    [a0, a1, a2, a3, a4, a5, a6, a7] :: vkSsiChunk8 rest
  | _ => []

private theorem vkSsiChunk8_props {α : Type} :
    ∀ (n : Nat) (ws : List α), ws.length = 8 * n →
      (vkSsiChunk8 ws).length = n ∧
      (∀ c ∈ vkSsiChunk8 ws, c.length = 8) ∧
      (vkSsiChunk8 ws).flatMap id = ws
  | 0, [], _ => ⟨rfl, (fun _ h => by cases h), rfl⟩
  | 0, _ :: _, h => by simp at h
  | k + 1, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, h => by
    have hrest : rest.length = 8 * k := by simp at h; omega
    obtain ⟨hl, hall, hfl⟩ := vkSsiChunk8_props k rest hrest
    refine ⟨by simp [vkSsiChunk8, hl], fun c hc => ?_, by simp [vkSsiChunk8, hfl]⟩
    simp only [vkSsiChunk8, List.mem_cons] at hc
    rcases hc with rfl | ht
    · rfl
    · exact hall c ht
  | k + 1, [], h => by simp at h
  | k + 1, [_], h => by simp at h; omega
  | k + 1, [_, _], h => by simp at h; omega
  | k + 1, [_, _, _], h => by simp at h; omega
  | k + 1, [_, _, _, _], h => by simp at h; omega
  | k + 1, [_, _, _, _, _], h => by simp at h; omega
  | k + 1, [_, _, _, _, _, _], h => by simp at h; omega
  | k + 1, [_, _, _, _, _, _, _], h => by simp at h; omega

/-! ### 4a. `VkSsiDcelHeArrayAt` Steppers -/

public theorem vkSsiDcelHeArray_of_slots {base : BitVec 64} {n heCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hn : n ≤ heCap) (hcap : heCap ≤ vkAlgMaxCount)
    (hm : (VkSsiU32Slots base (8 * heCap) ⋆ F) m) :
    ∃ hes : List Dcel2DHeModel, hes.length = n ∧ (VkSsiDcelHeArrayAt base hes heCap ⋆ F) m := by
  have hm' : (VkSsiU32Slots base (8 * n + 8 * (heCap - n)) ⋆ F) m := by
    rwa [show 8 * n + 8 * (heCap - n) = 8 * heCap by omega]
  have hSp : (VkSsiU32Slots base (8 * n) ⋆
      (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * n)) (8 * (heCap - n)) ⋆ F)) m := by
    have h0 := vkSsiU32Slots_split_sep hm'
    rw [show 4 * (8 * n) = 32 * n by omega] at h0; exact fperm% h0
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, ha⟩, hF⟩ := sep_iff.mp hSp
  obtain ⟨hCLen, hCAll, hCFlat⟩ := vkSsiChunk8_props n ws hlen
  let dec : List (BitVec 32) → Dcel2DHeModel
    | [w0, w1, w2, w3, w4, w5, w6, w7] =>
      ⟨w0.toNat, w1.toNat, w2.toNat, w3.toNat, w4.toNat, w5.toNat, w6.toNat, w7⟩
    | _ => default
  let hes := (vkSsiChunk8 ws).map dec
  have hLen : hes.length = n := by simp [hes, hCLen]
  have hIn : ∀ h ∈ hes, vkSsiDcelHeInU32 h := by
    intro h hh; simp only [hes, List.mem_map] at hh
    rcases hh with ⟨c, hc, rfl⟩
    have hc8 := hCAll c hc
    match c, hc8 with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
      exact ⟨w0.isLt, w1.isLt, w2.isLt, w3.isLt, w4.isLt, w5.isLt, w6.isLt⟩
  have hFlat : hes.flatMap vkSsiDcelHeU32s = ws := by
    have h1 : ∀ cs : List (List (BitVec 32)), (∀ c ∈ cs, c.length = 8) →
        (cs.map dec).flatMap vkSsiDcelHeU32s = cs.flatMap id := by
      intro cs; induction cs with
      | nil => intro _; rfl
      | cons c t ih =>
        intro hall
        have hc8 := hall c (List.mem_cons_self ..)
        rw [List.map_cons, List.flatMap_cons, List.flatMap_cons,
          ih (fun x hx => hall x (List.mem_cons_of_mem c hx))]
        congr 1
        match c, hc8 with
        | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
          simp [dec, vkSsiDcelHeU32s]
    rw [h1 _ hCAll, hCFlat]
  have hAll : ((array (t := i32) base (hes.flatMap vkSsiDcelHeU32s) ⋆
      VkSsiU32Slots (base + BitVec.ofNat 64 (32 * hes.length)) (8 * (heCap - hes.length))) ⋆ F)
      m := by
    rw [hFlat, hLen]; exact fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ _) m)
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hAll
  exact ⟨hes, hLen, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨by omega, hcap, hIn, haa⟩, hba⟩⟩

public theorem vkSsiDcelHeArray_to_slots {base : BitVec 64} {hes : List Dcel2DHeModel}
    {heCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiDcelHeArrayAt base hes heCap ⋆ F) m) :
    (VkSsiU32Slots base (8 * heCap) ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hlen, _, _, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (array (t := i32) base (hes.flatMap vkSsiDcelHeU32s) ⋆
      (VkSsiU32Slots (base + BitVec.ofNat 64 (4 * (8 * hes.length)))
        (8 * (heCap - hes.length)) ⋆ F)) m := by
    rw [show 4 * (8 * hes.length) = 32 * hes.length by omega]
    exact fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp h1
  have h2 : (VkSsiU32Slots base (8 * hes.length) ⋆
      VkSsiU32Slots (base + BitVec.ofNat 64 (4 * (8 * hes.length)))
        (8 * (heCap - hes.length)) ⋆ F) m :=
    fperm% (sep_iff.mpr ⟨ma, mb, hua, hdja,
      ⟨hes.flatMap vkSsiDcelHeU32s, vkSsi_flatMap8_length _ (fun _ => rfl) hes, haa⟩, hba⟩ :
      (VkSsiU32Slots base (8 * hes.length) ⋆ (_ ⋆ F)) m)
  have h3 := vkSsiU32Slots_join_sep h2
  rwa [show 8 * hes.length + 8 * (heCap - hes.length) = 8 * heCap by omega] at h3

public theorem vkSsi_wp_addr_rec32_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {base iBv : BitVec 64} {cap : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (4 * (8 * iBv.toNat)), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } k) m := by
  have haddr : base + iBv * (32 : BitVec 64) =
      base + BitVec.ofNat 64 (4 * (8 * iBv.toNat)) := by
    congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; dsimp only [Arg.val]; rw [haddr]; exact hk

public theorem vkSsi_wp_addr_rec32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {base off iBv : BitVec 64} {cap fld : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (4 * (8 * iBv.toNat + fld)), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } k) m := by
  subst hoff
  have haddr : base + iBv * (32 : BitVec 64) + BitVec.ofNat 64 (4 * fld) =
      base + BitVec.ofNat 64 (4 * (8 * iBv.toNat + fld)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega : iBv.toNat * 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 * fld < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [haddr]; exact hk

public theorem vkSsiDcelHeArray_load_fld {base : BitVec 64} {hes : List Dcel2DHeModel}
    {heCap i fld : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < hes.length) (hfld : fld < 8)
    (hm : (VkSsiDcelHeArrayAt base hes heCap ⋆ F) m) :
    vkSsiDcelHeInU32 (hes[i]'hi) ∧
    loadVal m i32 (base + BitVec.ofNat 64 (4 * (8 * i + fld))) =
      some ((vkSsiDcelHeU32s (hes[i]'hi))[fld]'(by simp [vkSsiDcelHeU32s]; exact hfld)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, hIn, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (array (t := i32) base (hes.flatMap vkSsiDcelHeU32s) ⋆ _) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  have hlt : 8 * i + fld < (hes.flatMap vkSsiDcelHeU32s).length := by
    rw [vkSsi_flatMap8_length _ (fun _ => rfl)]; omega
  have hLd := loadVal_array (t := i32) (i := 8 * i + fld) (by decide) hlt h1
  rw [vkSsi_flatMap8_getElem _ (fun _ => rfl) hes hi hfld] at hLd
  exact ⟨hIn _ (List.getElem_mem hi), hLd⟩

public theorem vkSsiDcelHeArray_store_fld {base : BitVec 64} {hes : List Dcel2DHeModel}
    {heCap i fld : Nat} (h' : Dcel2DHeModel) (v : BitVec 32)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < hes.length) (hfld : fld < 8) (hIn' : vkSsiDcelHeInU32 h')
    (hSet : (vkSsiDcelHeU32s (hes[i]'hi)).set fld v = vkSsiDcelHeU32s h')
    (hm : (VkSsiDcelHeArrayAt base hes heCap ⋆ F) m) :
    storeOk m i32 (base + BitVec.ofNat 64 (4 * (8 * i + fld))) ∧
    (VkSsiDcelHeArrayAt base (hes.set i h') heCap ⋆ F)
      (storeMem m i32 (base + BitVec.ofNat 64 (4 * (8 * i + fld))) v) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hlen, hcap, hIn, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (array (t := i32) base (hes.flatMap vkSsiDcelHeU32s) ⋆
      (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * hes.length)) (8 * (heCap - hes.length)) ⋆ F))
      m := fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  have hlt : 8 * i + fld < (hes.flatMap vkSsiDcelHeU32s).length := by
    rw [vkSsi_flatMap8_length _ (fun _ => rfl)]; omega
  obtain ⟨hok, hm'⟩ := store_array (t := i32) v (by decide) hlt h1
  rw [vkSsi_flatMap8_set _ (fun _ => rfl) hes h' v hi hfld hSet] at hm'
  have hInNew : ∀ x ∈ hes.set i h', vkSsiDcelHeInU32 x := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    by_cases hki : k = i
    · subst hki; rw [List.getElem_set_self]; exact hIn'
    · rw [List.getElem_set_ne (Ne.symm hki)]
      exact hIn _ (List.getElem_mem (by simp at hk; exact hk))
  have hAll : ((array (t := i32) base ((hes.set i h').flatMap vkSsiDcelHeU32s) ⋆
      VkSsiU32Slots (base + BitVec.ofNat 64 (32 * (hes.set i h').length))
        (8 * (heCap - (hes.set i h').length))) ⋆ F)
      (storeMem m i32 (base + BitVec.ofNat 64 (4 * (8 * i + fld))) v) := by
    simp only [List.length_set]; exact fperm% hm'
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hAll
  exact ⟨hok, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨by simp [hlen], hcap, hInNew, haa⟩, hba⟩⟩

public theorem vkSsi_wp_load_he_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {hes : List Dcel2DHeModel} {heCap : Nat}
    {F : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hi : iBv.toNat < hes.length) (hm : (VkSsiDcelHeArrayAt base hes heCap ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (hes[iBv.toNat]'hi).vFrom)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.load i32 (Arg.var p2.fst) k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, _, _⟩, _⟩ := sep_iff.mp hm
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap
  have hLd := (vkSsiDcelHeArray_load_fld (fld := 0) hi (by decide) hm).2
  simpa using vkSsi_wp_load32 hLd hk

public theorem vkSsi_wp_load_he_fld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off iBv : BitVec 64} {hes : List Dcel2DHeModel}
    {heCap fld : Nat} {F : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < hes.length) (hm : (VkSsiDcelHeArrayAt base hes heCap ⋆ F) m)
    (hk : wp Γ Q X (k ((vkSsiDcelHeU32s (hes[iBv.toNat]'hi))[fld]'(by
      simp [vkSsiDcelHeU32s]; exact hfld))) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.load i32 (Arg.var p3.fst) k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, _, _⟩, _⟩ := sep_iff.mp hm
  apply vkSsi_wp_addr_rec32 hoff hfld (by omega) hcap
  exact vkSsi_wp_load32 (vkSsiDcelHeArray_load_fld hi hfld hm).2 hk

public theorem vkSsi_wp_store_he_fld0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {idx heCap : Nat} {vArg : Arg Val i32}
    {hes : List Dcel2DHeModel} (h' : Dcel2DHeModel) {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : idx < hes.length) (hIn' : vkSsiDcelHeInU32 h')
    (hSet : (vkSsiDcelHeU32s (hes[idx]'hi)).set 0 vArg.val = vkSsiDcelHeU32s h')
    (hm : (VkSsiDcelHeArrayAt base hes heCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelHeArrayAt base (hes.set idx h') heCap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var (base + BitVec.ofNat 64 (4 * (8 * idx)))) k) m := by
  obtain ⟨ok, hm'⟩ := vkSsiDcelHeArray_store_fld (fld := 0) h' vArg.val hi (by decide) hIn' hSet hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_store_he_fld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off : BitVec 64} {idx heCap fld : Nat} {vArg : Arg Val i32}
    {hes : List Dcel2DHeModel} (h' : Dcel2DHeModel) {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : idx < hes.length) (hIn' : vkSsiDcelHeInU32 h')
    (hSet : (vkSsiDcelHeU32s (hes[idx]'hi)).set fld vArg.val = vkSsiDcelHeU32s h')
    (hm : (VkSsiDcelHeArrayAt base hes heCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelHeArrayAt base (hes.set idx h') heCap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (base + BitVec.ofNat 64 (4 * (8 * idx))),
                            Arg.imm off, ()) } fun p =>
       Expr.store vArg (Arg.var p.fst) k) m := by
  subst hoff; apply vkSsi_wp_add64; dsimp only [Arg.val]
  rw [vkSsi_bv64_add_ofNat, show 4 * (8 * idx) + 4 * fld = 4 * (8 * idx + fld) by omega]
  obtain ⟨ok, hm'⟩ := vkSsiDcelHeArray_store_fld h' vArg.val hi hfld hIn' hSet hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_store_he_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off iBv : BitVec 64} {heCap fld : Nat} {vArg : Arg Val i32}
    {hes : List Dcel2DHeModel} (h' : Dcel2DHeModel) {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < hes.length) (hIn' : vkSsiDcelHeInU32 h')
    (hSet : (vkSsiDcelHeU32s (hes[iBv.toNat]'hi)).set fld vArg.val = vkSsiDcelHeU32s h')
    (hm : (VkSsiDcelHeArrayAt base hes heCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelHeArrayAt base (hes.set iBv.toNat h') heCap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.store vArg (Arg.var p3.fst) k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, _, _⟩, _⟩ := sep_iff.mp hm
  apply vkSsi_wp_addr_rec32 hoff hfld (by omega) hcap
  obtain ⟨ok, hm'⟩ := vkSsiDcelHeArray_store_fld h' vArg.val hi hfld hIn' hSet hm
  exact ⟨ok, hk _ hm'⟩

/-! ### 4b. `VkSsiDcelStarArrayAt` Steppers -/

public theorem vkSsi_wp_addr_rec64_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {base iBv : BitVec 64} {cap : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (8 * (8 * iBv.toNat)), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } k) m := by
  have haddr : base + iBv * (64 : BitVec 64) =
      base + BitVec.ofNat 64 (8 * (8 * iBv.toNat)) := by
    congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; dsimp only [Arg.val]; rw [haddr]; exact hk

public theorem vkSsi_wp_addr_rec64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {base off iBv : BitVec 64} {cap fld : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (8 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < cap) (hcap : cap ≤ vkAlgMaxCount)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (8 * (8 * iBv.toNat + fld)), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } k) m := by
  subst hoff
  have haddr : base + iBv * (64 : BitVec 64) + BitVec.ofNat 64 (8 * fld) =
      base + BitVec.ofNat 64 (8 * (8 * iBv.toNat + fld)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (by omega : iBv.toNat * 64 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * fld < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [haddr]; exact hk

public theorem vkSsiDcelStarArray_of_slots {base : BitVec 64} {n heCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hn : n ≤ heCap) (hcap : heCap ≤ vkAlgMaxCount)
    (hm : (VkSsiWordSlots base (8 * heCap) ⋆ F) m) :
    ∃ stars : List Dcel2DStarEntryModel, stars.length = n ∧
      (VkSsiDcelStarArrayAt base stars heCap ⋆ F) m := by
  have hm' : (VkSsiWordSlots base (8 * n + 8 * (heCap - n)) ⋆ F) m := by
    rwa [show 8 * n + 8 * (heCap - n) = 8 * heCap by omega]
  have hSp : (VkSsiWordSlots base (8 * n) ⋆
      (VkSsiWordSlots (base + BitVec.ofNat 64 (64 * n)) (8 * (heCap - n)) ⋆ F)) m := by
    have h0 := vkSsiWordSlots_split_sep hm'
    rw [show 8 * (8 * n) = 64 * n by omega] at h0; exact fperm% h0
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, ha⟩, hF⟩ := sep_iff.mp hSp
  obtain ⟨hCLen, hCAll, hCFlat⟩ := vkSsiChunk8_props n ws hlen
  let dec : List (BitVec 64) → Dcel2DStarEntryModel
    | [w0, w1, w2, w3, w4, w5, w6, w7] =>
      ⟨w0.toNat, w1.toNat, w2.toNat, w3.toNat, w4.toInt, w5.toInt, w6.toInt, w7.toNat⟩
    | _ => default
  let stars := (vkSsiChunk8 ws).map dec
  have hLen : stars.length = n := by simp [stars, hCLen]
  have hIn : ∀ s ∈ stars, vkSsiDcelStarInI64 s := by
    intro s hs; simp only [stars, List.mem_map] at hs
    rcases hs with ⟨c, hc, rfl⟩
    have hc8 := hCAll c hc
    match c, hc8 with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
      have hI : ∀ w : BitVec 64, vkSsiInI64 w.toInt := fun w => ⟨w.le_toInt, w.toInt_lt⟩
      exact ⟨w0.isLt, w1.isLt, w2.isLt, w3.isLt, hI w4, hI w5, hI w6, w7.isLt⟩
  have hFlat : stars.flatMap vkSsiDcelStarWords = ws := by
    have h1 : ∀ cs : List (List (BitVec 64)), (∀ c ∈ cs, c.length = 8) →
        (cs.map dec).flatMap vkSsiDcelStarWords = cs.flatMap id := by
      intro cs; induction cs with
      | nil => intro _; rfl
      | cons c t ih =>
        intro hall
        have hc8 := hall c (List.mem_cons_self ..)
        rw [List.map_cons, List.flatMap_cons, List.flatMap_cons,
          ih (fun x hx => hall x (List.mem_cons_of_mem c hx))]
        congr 1
        match c, hc8 with
        | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
          simp [dec, vkSsiDcelStarWords]
    rw [h1 _ hCAll, hCFlat]
  have hAll : ((array64 base (stars.flatMap vkSsiDcelStarWords) ⋆
      VkSsiWordSlots (base + BitVec.ofNat 64 (64 * stars.length)) (8 * (heCap - stars.length))) ⋆
      F) m := by
    rw [hFlat, hLen]; exact fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ _) m)
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hAll
  exact ⟨stars, hLen, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨by omega, hcap, hIn, haa⟩, hba⟩⟩

public theorem vkSsiDcelStarArray_to_slots {base : BitVec 64} {stars : List Dcel2DStarEntryModel}
    {heCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiDcelStarArrayAt base stars heCap ⋆ F) m) :
    (VkSsiWordSlots base (8 * heCap) ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hlen, _, _, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (array64 base (stars.flatMap vkSsiDcelStarWords) ⋆
      (VkSsiWordSlots (base + BitVec.ofNat 64 (8 * (8 * stars.length)))
        (8 * (heCap - stars.length)) ⋆ F)) m := by
    rw [show 8 * (8 * stars.length) = 64 * stars.length by omega]
    exact fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp h1
  have h2 : (VkSsiWordSlots base (8 * stars.length) ⋆
      VkSsiWordSlots (base + BitVec.ofNat 64 (8 * (8 * stars.length)))
        (8 * (heCap - stars.length)) ⋆ F) m :=
    fperm% (sep_iff.mpr ⟨ma, mb, hua, hdja,
      ⟨stars.flatMap vkSsiDcelStarWords, vkSsi_flatMap8_length _ (fun _ => rfl) stars, haa⟩,
      hba⟩ : (VkSsiWordSlots base (8 * stars.length) ⋆ (_ ⋆ F)) m)
  have h3 := vkSsiWordSlots_join_sep h2
  rwa [show 8 * stars.length + 8 * (heCap - stars.length) = 8 * heCap by omega] at h3

public theorem vkSsiDcelStarArray_load_fld {base : BitVec 64} {stars : List Dcel2DStarEntryModel}
    {heCap i fld : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < stars.length) (hfld : fld < 8)
    (hm : (VkSsiDcelStarArrayAt base stars heCap ⋆ F) m) :
    vkSsiDcelStarInI64 (stars[i]'hi) ∧
    loadVal m i64 (base + BitVec.ofNat 64 (8 * (8 * i + fld))) =
      some ((vkSsiDcelStarWords (stars[i]'hi))[fld]'(by
        simp [vkSsiDcelStarWords]; exact hfld)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, hIn, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (array64 base (stars.flatMap vkSsiDcelStarWords) ⋆ _) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  have hlt : 8 * i + fld < (stars.flatMap vkSsiDcelStarWords).length := by
    rw [vkSsi_flatMap8_length _ (fun _ => rfl)]; omega
  have hLd := loadVal_array64 (i := 8 * i + fld) hlt h1
  rw [vkSsi_flatMap8_getElem _ (fun _ => rfl) stars hi hfld] at hLd
  exact ⟨hIn _ (List.getElem_mem hi), hLd⟩

public theorem vkSsiDcelStarArray_store_fld {base : BitVec 64} {stars : List Dcel2DStarEntryModel}
    {heCap i fld : Nat} (s' : Dcel2DStarEntryModel) (v : BitVec 64)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < stars.length) (hfld : fld < 8) (hIn' : vkSsiDcelStarInI64 s')
    (hSet : (vkSsiDcelStarWords (stars[i]'hi)).set fld v = vkSsiDcelStarWords s')
    (hm : (VkSsiDcelStarArrayAt base stars heCap ⋆ F) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * (8 * i + fld))) ∧
    (VkSsiDcelStarArrayAt base (stars.set i s') heCap ⋆ F)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * (8 * i + fld))) v) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hlen, hcap, hIn, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (array64 base (stars.flatMap vkSsiDcelStarWords) ⋆
      (VkSsiWordSlots (base + BitVec.ofNat 64 (64 * stars.length)) (8 * (heCap - stars.length)) ⋆
       F)) m := fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  have hlt : 8 * i + fld < (stars.flatMap vkSsiDcelStarWords).length := by
    rw [vkSsi_flatMap8_length _ (fun _ => rfl)]; omega
  obtain ⟨hok, hm'⟩ := store_array64 v hlt h1
  rw [vkSsi_flatMap8_set _ (fun _ => rfl) stars s' v hi hfld hSet] at hm'
  have hInNew : ∀ x ∈ stars.set i s', vkSsiDcelStarInI64 x := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    by_cases hki : k = i
    · subst hki; rw [List.getElem_set_self]; exact hIn'
    · rw [List.getElem_set_ne (Ne.symm hki)]
      exact hIn _ (List.getElem_mem (by simp at hk; exact hk))
  have hAll : ((array64 base ((stars.set i s').flatMap vkSsiDcelStarWords) ⋆
      VkSsiWordSlots (base + BitVec.ofNat 64 (64 * (stars.set i s').length))
        (8 * (heCap - (stars.set i s').length))) ⋆ F)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * (8 * i + fld))) v) := by
    simp only [List.length_set]; exact fperm% hm'
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hAll
  exact ⟨hok, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨by simp [hlen], hcap, hInNew, haa⟩, hba⟩⟩

public theorem vkSsi_wp_load_star_fld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off iBv : BitVec 64} {stars : List Dcel2DStarEntryModel}
    {heCap fld : Nat} {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (8 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < stars.length) (hm : (VkSsiDcelStarArrayAt base stars heCap ⋆ F) m)
    (hk : wp Γ Q X (k ((vkSsiDcelStarWords (stars[iBv.toNat]'hi))[fld]'(by
      simp [vkSsiDcelStarWords]; exact hfld))) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, _, _⟩, _⟩ := sep_iff.mp hm
  apply vkSsi_wp_addr_rec64 hoff hfld (by omega) hcap
  exact vkSsi_wp_load64 (vkSsiDcelStarArray_load_fld hi hfld hm).2 hk

public theorem vkSsi_wp_store_star_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {vArg : Arg Val i64}
    {stars : List Dcel2DStarEntryModel} {heCap : Nat} (s' : Dcel2DStarEntryModel)
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : iBv.toNat < stars.length) (hIn' : vkSsiDcelStarInI64 s')
    (hSet : (vkSsiDcelStarWords (stars[iBv.toNat]'hi)).set 0 vArg.val = vkSsiDcelStarWords s')
    (hm : (VkSsiDcelStarArrayAt base stars heCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelStarArrayAt base (stars.set iBv.toNat s') heCap ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.store vArg (Arg.var p2.fst) k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, _, _⟩, _⟩ := sep_iff.mp hm
  apply vkSsi_wp_addr_rec64_0 (by omega) hcap
  obtain ⟨ok, hm'⟩ :=
    vkSsiDcelStarArray_store_fld (fld := 0) s' vArg.val hi (by decide) hIn' hSet hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_store_star_fld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off : BitVec 64} {idx heCap fld : Nat} {vArg : Arg Val i64}
    {stars : List Dcel2DStarEntryModel} (s' : Dcel2DStarEntryModel)
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (8 * fld)) (hfld : fld < 8)
    (hi : idx < stars.length) (hIn' : vkSsiDcelStarInI64 s')
    (hSet : (vkSsiDcelStarWords (stars[idx]'hi)).set fld vArg.val = vkSsiDcelStarWords s')
    (hm : (VkSsiDcelStarArrayAt base stars heCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelStarArrayAt base (stars.set idx s') heCap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (base + BitVec.ofNat 64 (8 * (8 * idx))),
                            Arg.imm off, ()) } fun p =>
       Expr.store vArg (Arg.var p.fst) k) m := by
  subst hoff; apply vkSsi_wp_add64; dsimp only [Arg.val]
  rw [vkSsi_bv64_add_ofNat, show 8 * (8 * idx) + 8 * fld = 8 * (8 * idx + fld) by omega]
  obtain ⟨ok, hm'⟩ := vkSsiDcelStarArray_store_fld s' vArg.val hi hfld hIn' hSet hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_store_star_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off iBv : BitVec 64} {heCap fld : Nat} {vArg : Arg Val i64}
    {stars : List Dcel2DStarEntryModel} (s' : Dcel2DStarEntryModel)
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (8 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < stars.length) (hIn' : vkSsiDcelStarInI64 s')
    (hSet : (vkSsiDcelStarWords (stars[iBv.toNat]'hi)).set fld vArg.val = vkSsiDcelStarWords s')
    (hm : (VkSsiDcelStarArrayAt base stars heCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelStarArrayAt base (stars.set iBv.toNat s') heCap ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.store vArg (Arg.var p3.fst) k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, _, _⟩, _⟩ := sep_iff.mp hm
  apply vkSsi_wp_addr_rec64 hoff hfld (by omega) hcap
  obtain ⟨ok, hm'⟩ := vkSsiDcelStarArray_store_fld s' vArg.val hi hfld hIn' hSet hm
  exact ⟨ok, hk _ hm'⟩

/-! ### 4c. `VkSsiDcelCycArrayAt`, `VkSsiDcelFaceArrayAt`, & `VkSsiDcelEulerAt` Steppers -/

public theorem vkSsiDcelCycArray_init_nil {base : BitVec 64} {cycCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hcap : cycCap ≤ vkAlgMaxCount)
    (hm : (VkSsiU32Slots base (8 * cycCap) ⋆ F) m) :
    (VkSsiDcelCycArrayAt base [] cycCap ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hm
  have hA : (array (t := i32) base ([] : List (BitVec 32)) ⋆
      VkSsiU32Slots (base + BitVec.ofNat 64 (32 * 0)) (8 * (cycCap - 0))) m1 := by
    rw [array_nil]
    have h0 : (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * 0)) (8 * (cycCap - 0)) ⋆ emp) m1 := by
      rw [sep_emp]; simpa using h1
    exact fperm% h0
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨Nat.zero_le _, hcap, (fun _ h => by cases h), hA⟩, h2⟩

public theorem vkSsiDcelCycArray_to_slots {base : BitVec 64} {cycles : List Dcel2DCycleModel}
    {cycCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiDcelCycArrayAt base cycles cycCap ⋆ F) m) :
    (VkSsiU32Slots base (8 * cycCap) ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hlen, _, _, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (array (t := i32) base (cycles.flatMap vkSsiDcelCycU32s) ⋆
      (VkSsiU32Slots (base + BitVec.ofNat 64 (4 * (8 * cycles.length)))
        (8 * (cycCap - cycles.length)) ⋆ F)) m := by
    rw [show 4 * (8 * cycles.length) = 32 * cycles.length by omega]
    exact fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp h1
  have h2 : (VkSsiU32Slots base (8 * cycles.length) ⋆
      VkSsiU32Slots (base + BitVec.ofNat 64 (4 * (8 * cycles.length)))
        (8 * (cycCap - cycles.length)) ⋆ F) m :=
    fperm% (sep_iff.mpr ⟨ma, mb, hua, hdja,
      ⟨cycles.flatMap vkSsiDcelCycU32s, vkSsi_flatMap8_length _ (fun _ => rfl) cycles, haa⟩, hba⟩ :
      (VkSsiU32Slots base (8 * cycles.length) ⋆ (_ ⋆ F)) m)
  have h3 := vkSsiU32Slots_join_sep h2
  rwa [show 8 * cycles.length + 8 * (cycCap - cycles.length) = 8 * cycCap by omega] at h3

public theorem vkSsiDcelCycArray_append_slot {base : BitVec 64} {cycles : List Dcel2DCycleModel}
    {cycCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hlt : cycles.length < cycCap) (hm : (VkSsiDcelCycArrayAt base cycles cycCap ⋆ F) m) :
    ∃ c0 : Dcel2DCycleModel,
      (VkSsiDcelCycArrayAt base (cycles ++ [c0]) cycCap ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hlen, hcap, hIn, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * cycles.length))
      (8 + 8 * (cycCap - (cycles.length + 1))) ⋆
      (array (t := i32) base (cycles.flatMap vkSsiDcelCycU32s) ⋆ F)) m := by
    rw [show 8 + 8 * (cycCap - (cycles.length + 1)) = 8 * (cycCap - cycles.length) by omega]
    exact fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  have hSp : (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * cycles.length)) 8 ⋆
      (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * (cycles.length + 1)))
        (8 * (cycCap - (cycles.length + 1))) ⋆
       (array (t := i32) base (cycles.flatMap vkSsiDcelCycU32s) ⋆ F))) m := by
    have h0 := vkSsiU32Slots_split_sep h1
    rw [vkSsi_bv64_add_ofNat, show 32 * cycles.length + 4 * 8 = 32 * (cycles.length + 1) by omega]
      at h0
    exact fperm% h0
  obtain ⟨ma, mb, hua, hdja, ⟨ws, hws, haa⟩, hba⟩ := sep_iff.mp hSp
  match ws, hws, haa with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, haa =>
    let c0 : Dcel2DCycleModel :=
      ⟨w0.toNat, w1.toNat, w2.toNat, w3.toNat, w4.toNat, w5, w6.toNat, w7.toNat⟩
    have hEqC : vkSsiDcelCycU32s c0 = [w0, w1, w2, w3, w4, w5, w6, w7] := by
      simp [c0, vkSsiDcelCycU32s]
    have hIn0 : vkSsiDcelCycInU32 c0 :=
      ⟨w0.isLt, w1.isLt, w2.isLt, w3.isLt, w4.isLt, w6.isLt, w7.isLt⟩
    have hApp : (array (t := i32) base ((cycles ++ [c0]).flatMap vkSsiDcelCycU32s) ⋆
        (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * (cycles.length + 1)))
          (8 * (cycCap - (cycles.length + 1))) ⋆ F)) m := by
      rw [List.flatMap_append, List.flatMap_singleton, hEqC, array_append (t := i32),
        vkSsi_flatMap8_length _ (fun _ => rfl), show i32.bytes = 4 from rfl,
        show 4 * (8 * cycles.length) = 32 * cycles.length by omega]
      exact fperm% (sep_iff.mpr ⟨ma, mb, hua, hdja, haa, hba⟩ : (array (t := i32) _ _ ⋆ _) m)
    have hAll : ((array (t := i32) base ((cycles ++ [c0]).flatMap vkSsiDcelCycU32s) ⋆
        VkSsiU32Slots (base + BitVec.ofNat 64 (32 * (cycles ++ [c0]).length))
          (8 * (cycCap - (cycles ++ [c0]).length))) ⋆ F) m := by
      simp only [List.length_append, List.length_singleton]; exact fperm% hApp
    obtain ⟨mA, mB, huA, hdjA, hAA, hBB⟩ := sep_iff.mp hAll
    have hInAll : ∀ x ∈ cycles ++ [c0], vkSsiDcelCycInU32 x := by
      intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hmem | rfl
      · exact hIn x hmem
      · exact hIn0
    exact ⟨c0, sep_iff.mpr ⟨mA, mB, huA, hdjA,
      ⟨by simp; omega, hcap, hInAll, hAA⟩, hBB⟩⟩

public theorem vkSsiDcelCycArray_load_fld {base : BitVec 64} {cycles : List Dcel2DCycleModel}
    {cycCap i fld : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < cycles.length) (hfld : fld < 8)
    (hm : (VkSsiDcelCycArrayAt base cycles cycCap ⋆ F) m) :
    vkSsiDcelCycInU32 (cycles[i]'hi) ∧
    loadVal m i32 (base + BitVec.ofNat 64 (4 * (8 * i + fld))) =
      some ((vkSsiDcelCycU32s (cycles[i]'hi))[fld]'(by simp [vkSsiDcelCycU32s]; exact hfld)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, hIn, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (array (t := i32) base (cycles.flatMap vkSsiDcelCycU32s) ⋆ _) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  have hlt : 8 * i + fld < (cycles.flatMap vkSsiDcelCycU32s).length := by
    rw [vkSsi_flatMap8_length _ (fun _ => rfl)]; omega
  have hLd := loadVal_array (t := i32) (i := 8 * i + fld) (by decide) hlt h1
  rw [vkSsi_flatMap8_getElem _ (fun _ => rfl) cycles hi hfld] at hLd
  exact ⟨hIn _ (List.getElem_mem hi), hLd⟩

public theorem vkSsiDcelCycArray_store_fld {base : BitVec 64} {cycles : List Dcel2DCycleModel}
    {cycCap i fld : Nat} (c' : Dcel2DCycleModel) (v : BitVec 32)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < cycles.length) (hfld : fld < 8) (hIn' : vkSsiDcelCycInU32 c')
    (hSet : (vkSsiDcelCycU32s (cycles[i]'hi)).set fld v = vkSsiDcelCycU32s c')
    (hm : (VkSsiDcelCycArrayAt base cycles cycCap ⋆ F) m) :
    storeOk m i32 (base + BitVec.ofNat 64 (4 * (8 * i + fld))) ∧
    (VkSsiDcelCycArrayAt base (cycles.set i c') cycCap ⋆ F)
      (storeMem m i32 (base + BitVec.ofNat 64 (4 * (8 * i + fld))) v) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hlen, hcap, hIn, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (array (t := i32) base (cycles.flatMap vkSsiDcelCycU32s) ⋆
      (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * cycles.length))
        (8 * (cycCap - cycles.length)) ⋆ F)) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  have hlt : 8 * i + fld < (cycles.flatMap vkSsiDcelCycU32s).length := by
    rw [vkSsi_flatMap8_length _ (fun _ => rfl)]; omega
  obtain ⟨hok, hm'⟩ := store_array (t := i32) v (by decide) hlt h1
  rw [vkSsi_flatMap8_set _ (fun _ => rfl) cycles c' v hi hfld hSet] at hm'
  have hInNew : ∀ x ∈ cycles.set i c', vkSsiDcelCycInU32 x := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    by_cases hki : k = i
    · subst hki; rw [List.getElem_set_self]; exact hIn'
    · rw [List.getElem_set_ne (Ne.symm hki)]
      exact hIn _ (List.getElem_mem (by simp at hk; exact hk))
  have hAll : ((array (t := i32) base ((cycles.set i c').flatMap vkSsiDcelCycU32s) ⋆
      VkSsiU32Slots (base + BitVec.ofNat 64 (32 * (cycles.set i c').length))
        (8 * (cycCap - (cycles.set i c').length))) ⋆ F)
      (storeMem m i32 (base + BitVec.ofNat 64 (4 * (8 * i + fld))) v) := by
    simp only [List.length_set]; exact fperm% hm'
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hAll
  exact ⟨hok, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨by simp [hlen], hcap, hInNew, haa⟩, hba⟩⟩

public theorem vkSsi_wp_load_cyc_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {cycles : List Dcel2DCycleModel}
    {cycCap : Nat} {F : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hi : iBv.toNat < cycles.length) (hm : (VkSsiDcelCycArrayAt base cycles cycCap ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (cycles[iBv.toNat]'hi).faceId)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.load i32 (Arg.var p2.fst) k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, _, _⟩, _⟩ := sep_iff.mp hm
  apply vkSsi_wp_addr_rec32_0 (by omega) hcap
  have hLd := (vkSsiDcelCycArray_load_fld (fld := 0) hi (by decide) hm).2
  simpa using vkSsi_wp_load32 hLd hk

public theorem vkSsi_wp_load_cyc_fld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off iBv : BitVec 64} {cycles : List Dcel2DCycleModel}
    {cycCap fld : Nat} {F : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < cycles.length) (hm : (VkSsiDcelCycArrayAt base cycles cycCap ⋆ F) m)
    (hk : wp Γ Q X (k ((vkSsiDcelCycU32s (cycles[iBv.toNat]'hi))[fld]'(by
      simp [vkSsiDcelCycU32s]; exact hfld))) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.load i32 (Arg.var p3.fst) k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, _, _⟩, _⟩ := sep_iff.mp hm
  apply vkSsi_wp_addr_rec32 hoff hfld (by omega) hcap
  exact vkSsi_wp_load32 (vkSsiDcelCycArray_load_fld hi hfld hm).2 hk

public theorem vkSsi_wp_store_cyc_fld0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {idx cycCap : Nat} {vArg : Arg Val i32}
    {cycles : List Dcel2DCycleModel} (c' : Dcel2DCycleModel)
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : idx < cycles.length) (hIn' : vkSsiDcelCycInU32 c')
    (hSet : (vkSsiDcelCycU32s (cycles[idx]'hi)).set 0 vArg.val = vkSsiDcelCycU32s c')
    (hm : (VkSsiDcelCycArrayAt base cycles cycCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelCycArrayAt base (cycles.set idx c') cycCap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var (base + BitVec.ofNat 64 (4 * (8 * idx)))) k) m := by
  obtain ⟨ok, hm'⟩ :=
    vkSsiDcelCycArray_store_fld (fld := 0) c' vArg.val hi (by decide) hIn' hSet hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_store_cyc_fld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off : BitVec 64} {idx cycCap fld : Nat} {vArg : Arg Val i32}
    {cycles : List Dcel2DCycleModel} (c' : Dcel2DCycleModel)
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : idx < cycles.length) (hIn' : vkSsiDcelCycInU32 c')
    (hSet : (vkSsiDcelCycU32s (cycles[idx]'hi)).set fld vArg.val = vkSsiDcelCycU32s c')
    (hm : (VkSsiDcelCycArrayAt base cycles cycCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelCycArrayAt base (cycles.set idx c') cycCap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (base + BitVec.ofNat 64 (4 * (8 * idx))),
                            Arg.imm off, ()) } fun p =>
       Expr.store vArg (Arg.var p.fst) k) m := by
  subst hoff; apply vkSsi_wp_add64; dsimp only [Arg.val]
  rw [vkSsi_bv64_add_ofNat, show 4 * (8 * idx) + 4 * fld = 4 * (8 * idx + fld) by omega]
  obtain ⟨ok, hm'⟩ := vkSsiDcelCycArray_store_fld c' vArg.val hi hfld hIn' hSet hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_store_cyc_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off iBv : BitVec 64} {cycCap fld : Nat} {vArg : Arg Val i32}
    {cycles : List Dcel2DCycleModel} (c' : Dcel2DCycleModel)
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < cycles.length) (hIn' : vkSsiDcelCycInU32 c')
    (hSet : (vkSsiDcelCycU32s (cycles[iBv.toNat]'hi)).set fld vArg.val = vkSsiDcelCycU32s c')
    (hm : (VkSsiDcelCycArrayAt base cycles cycCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelCycArrayAt base (cycles.set iBv.toNat c') cycCap ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.store vArg (Arg.var p3.fst) k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, _, _⟩, _⟩ := sep_iff.mp hm
  apply vkSsi_wp_addr_rec32 hoff hfld (by omega) hcap
  obtain ⟨ok, hm'⟩ := vkSsiDcelCycArray_store_fld c' vArg.val hi hfld hIn' hSet hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsiDcelFaceArray_init_nil {base : BitVec 64} {faceCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hcap : faceCap ≤ vkAlgMaxCount)
    (hm : (VkSsiU32Slots base (8 * faceCap) ⋆ F) m) :
    (VkSsiDcelFaceArrayAt base [] faceCap ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hm
  have hA : (array (t := i32) base ([] : List (BitVec 32)) ⋆
      VkSsiU32Slots (base + BitVec.ofNat 64 (32 * 0)) (8 * (faceCap - 0))) m1 := by
    rw [array_nil]
    have h0 : (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * 0)) (8 * (faceCap - 0)) ⋆ emp) m1 := by
      rw [sep_emp]; simpa using h1
    exact fperm% h0
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨Nat.zero_le _, hcap, (fun _ h => by cases h), hA⟩, h2⟩

public theorem vkSsiDcelFaceArray_append_slot {base : BitVec 64}
    {faces : List Dcel2DMergeEntryModel} {faceCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hlt : faces.length < faceCap) (hm : (VkSsiDcelFaceArrayAt base faces faceCap ⋆ F) m) :
    ∃ f0 : Dcel2DMergeEntryModel,
      (VkSsiDcelFaceArrayAt base (faces ++ [f0]) faceCap ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hlen, hcap, hIn, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * faces.length))
      (8 + 8 * (faceCap - (faces.length + 1))) ⋆
      (array (t := i32) base (faces.flatMap vkSsiDcelFaceU32s) ⋆ F)) m := by
    rw [show 8 + 8 * (faceCap - (faces.length + 1)) = 8 * (faceCap - faces.length) by omega]
    exact fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  have hSp : (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * faces.length)) 8 ⋆
      (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * (faces.length + 1)))
        (8 * (faceCap - (faces.length + 1))) ⋆
       (array (t := i32) base (faces.flatMap vkSsiDcelFaceU32s) ⋆ F))) m := by
    have h0 := vkSsiU32Slots_split_sep h1
    rw [vkSsi_bv64_add_ofNat, show 32 * faces.length + 4 * 8 = 32 * (faces.length + 1) by omega]
      at h0
    exact fperm% h0
  obtain ⟨ma, mb, hua, hdja, ⟨ws, hws, haa⟩, hba⟩ := sep_iff.mp hSp
  match ws, hws, haa with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, haa =>
    let f0 : Dcel2DMergeEntryModel :=
      ⟨w0.toNat, w1.toNat, w2.toNat, w3.toNat, w4.toNat, w5.toNat, w6.toNat, w7.toNat⟩
    have hEqF : vkSsiDcelFaceU32s f0 = [w0, w1, w2, w3, w4, w5, w6, w7] := by
      simp [f0, vkSsiDcelFaceU32s]
    have hIn0 : vkSsiDcelFaceInU32 f0 :=
      ⟨w0.isLt, w1.isLt, w2.isLt, w3.isLt, w4.isLt, w5.isLt, w6.isLt, w7.isLt⟩
    have hApp : (array (t := i32) base ((faces ++ [f0]).flatMap vkSsiDcelFaceU32s) ⋆
        (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * (faces.length + 1)))
          (8 * (faceCap - (faces.length + 1))) ⋆ F)) m := by
      rw [List.flatMap_append, List.flatMap_singleton, hEqF, array_append (t := i32),
        vkSsi_flatMap8_length _ (fun _ => rfl), show i32.bytes = 4 from rfl,
        show 4 * (8 * faces.length) = 32 * faces.length by omega]
      exact fperm% (sep_iff.mpr ⟨ma, mb, hua, hdja, haa, hba⟩ : (array (t := i32) _ _ ⋆ _) m)
    have hAll : ((array (t := i32) base ((faces ++ [f0]).flatMap vkSsiDcelFaceU32s) ⋆
        VkSsiU32Slots (base + BitVec.ofNat 64 (32 * (faces ++ [f0]).length))
          (8 * (faceCap - (faces ++ [f0]).length))) ⋆ F) m := by
      simp only [List.length_append, List.length_singleton]; exact fperm% hApp
    obtain ⟨mA, mB, huA, hdjA, hAA, hBB⟩ := sep_iff.mp hAll
    have hInAll : ∀ x ∈ faces ++ [f0], vkSsiDcelFaceInU32 x := by
      intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hmem | rfl
      · exact hIn x hmem
      · exact hIn0
    exact ⟨f0, sep_iff.mpr ⟨mA, mB, huA, hdjA,
      ⟨by simp; omega, hcap, hInAll, hAA⟩, hBB⟩⟩

public theorem vkSsiDcelFaceArray_store_fld {base : BitVec 64}
    {faces : List Dcel2DMergeEntryModel} {faceCap i fld : Nat}
    (f' : Dcel2DMergeEntryModel) (v : BitVec 32) {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < faces.length) (hfld : fld < 8) (hIn' : vkSsiDcelFaceInU32 f')
    (hSet : (vkSsiDcelFaceU32s (faces[i]'hi)).set fld v = vkSsiDcelFaceU32s f')
    (hm : (VkSsiDcelFaceArrayAt base faces faceCap ⋆ F) m) :
    storeOk m i32 (base + BitVec.ofNat 64 (4 * (8 * i + fld))) ∧
    (VkSsiDcelFaceArrayAt base (faces.set i f') faceCap ⋆ F)
      (storeMem m i32 (base + BitVec.ofNat 64 (4 * (8 * i + fld))) v) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hlen, hcap, hIn, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (array (t := i32) base (faces.flatMap vkSsiDcelFaceU32s) ⋆
      (VkSsiU32Slots (base + BitVec.ofNat 64 (32 * faces.length))
        (8 * (faceCap - faces.length)) ⋆ F)) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : (_ ⋆ F) m)
  have hlt : 8 * i + fld < (faces.flatMap vkSsiDcelFaceU32s).length := by
    rw [vkSsi_flatMap8_length _ (fun _ => rfl)]; omega
  obtain ⟨hok, hm'⟩ := store_array (t := i32) v (by decide) hlt h1
  rw [vkSsi_flatMap8_set _ (fun _ => rfl) faces f' v hi hfld hSet] at hm'
  have hInNew : ∀ x ∈ faces.set i f', vkSsiDcelFaceInU32 x := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    by_cases hki : k = i
    · subst hki; rw [List.getElem_set_self]; exact hIn'
    · rw [List.getElem_set_ne (Ne.symm hki)]
      exact hIn _ (List.getElem_mem (by simp at hk; exact hk))
  have hAll : ((array (t := i32) base ((faces.set i f').flatMap vkSsiDcelFaceU32s) ⋆
      VkSsiU32Slots (base + BitVec.ofNat 64 (32 * (faces.set i f').length))
        (8 * (faceCap - (faces.set i f').length))) ⋆ F)
      (storeMem m i32 (base + BitVec.ofNat 64 (4 * (8 * i + fld))) v) := by
    simp only [List.length_set]; exact fperm% hm'
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hAll
  exact ⟨hok, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨by simp [hlen], hcap, hInNew, haa⟩, hba⟩⟩

public theorem vkSsi_wp_store_face_fld0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {idx faceCap : Nat} {vArg : Arg Val i32}
    {faces : List Dcel2DMergeEntryModel} (f' : Dcel2DMergeEntryModel)
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : idx < faces.length) (hIn' : vkSsiDcelFaceInU32 f')
    (hSet : (vkSsiDcelFaceU32s (faces[idx]'hi)).set 0 vArg.val = vkSsiDcelFaceU32s f')
    (hm : (VkSsiDcelFaceArrayAt base faces faceCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelFaceArrayAt base (faces.set idx f') faceCap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var (base + BitVec.ofNat 64 (4 * (8 * idx)))) k) m := by
  obtain ⟨ok, hm'⟩ :=
    vkSsiDcelFaceArray_store_fld (fld := 0) f' vArg.val hi (by decide) hIn' hSet hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_store_face_fld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off : BitVec 64} {idx faceCap fld : Nat} {vArg : Arg Val i32}
    {faces : List Dcel2DMergeEntryModel} (f' : Dcel2DMergeEntryModel)
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : idx < faces.length) (hIn' : vkSsiDcelFaceInU32 f')
    (hSet : (vkSsiDcelFaceU32s (faces[idx]'hi)).set fld vArg.val = vkSsiDcelFaceU32s f')
    (hm : (VkSsiDcelFaceArrayAt base faces faceCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelFaceArrayAt base (faces.set idx f') faceCap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (base + BitVec.ofNat 64 (4 * (8 * idx))),
                            Arg.imm off, ()) } fun p =>
       Expr.store vArg (Arg.var p.fst) k) m := by
  subst hoff; apply vkSsi_wp_add64; dsimp only [Arg.val]
  rw [vkSsi_bv64_add_ofNat, show 4 * (8 * idx) + 4 * fld = 4 * (8 * idx + fld) by omega]
  obtain ⟨ok, hm'⟩ := vkSsiDcelFaceArray_store_fld f' vArg.val hi hfld hIn' hSet hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsi_wp_store_face_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {off iBv : BitVec 64} {faceCap fld : Nat} {vArg : Arg Val i32}
    {faces : List Dcel2DMergeEntryModel} (f' : Dcel2DMergeEntryModel)
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hoff : off = BitVec.ofNat 64 (4 * fld)) (hfld : fld < 8)
    (hi : iBv.toNat < faces.length) (hIn' : vkSsiDcelFaceInU32 f')
    (hSet : (vkSsiDcelFaceU32s (faces[iBv.toNat]'hi)).set fld vArg.val = vkSsiDcelFaceU32s f')
    (hm : (VkSsiDcelFaceArrayAt base faces faceCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelFaceArrayAt base (faces.set iBv.toNat f') faceCap ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
       Expr.store vArg (Arg.var p3.fst) k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, _, _⟩, _⟩ := sep_iff.mp hm
  apply vkSsi_wp_addr_rec32 hoff hfld (by omega) hcap
  obtain ⟨ok, hm'⟩ := vkSsiDcelFaceArray_store_fld f' vArg.val hi hfld hIn' hSet hm
  exact ⟨ok, hk _ hm'⟩

public theorem vkSsiDcelEulerAt_of_slots {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiWordSlots p 8 ⋆ F) m) :
    ∃ eu : Dcel2DEulerModel, (VkSsiDcelEulerAt p eu ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, ha⟩, hF⟩ := sep_iff.mp hm
  match ws, hlen, ha with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, ha =>
    let eu : Dcel2DEulerModel :=
      ⟨w0.toNat, w1.toNat, w2.toNat, w3.toNat, w4.toNat, w5.toNat, w6.toNat, w7.toNat⟩
    have hIn : vkSsiDcelEulerInU64 eu :=
      ⟨w0.isLt, w1.isLt, w2.isLt, w3.isLt, w4.isLt, w5.isLt, w6.isLt, w7.isLt⟩
    have hW : vkSsiDcelEulerWords eu = [w0, w1, w2, w3, w4, w5, w6, w7] := by
      simp [eu, vkSsiDcelEulerWords]
    exact ⟨eu, sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨hIn, by rwa [hW]⟩, hF⟩⟩

public theorem vkSsiDcelEulerAt_to_slots {p : BitVec 64} {eu : Dcel2DEulerModel}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (VkSsiDcelEulerAt p eu ⋆ F) m) :
    (VkSsiWordSlots p 8 ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, ha⟩, hF⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨vkSsiDcelEulerWords eu, rfl, ha⟩, hF⟩

public theorem vkSsiDcelEulerAt_loads {p : BitVec 64} {eu : Dcel2DEulerModel}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (VkSsiDcelEulerAt p eu ⋆ F) m) :
    vkSsiDcelEulerInU64 eu ∧
    loadVal m i64 p = some (BitVec.ofNat 64 eu.nVerts) ∧
    loadVal m i64 (p + (8 : BitVec 64)) = some (BitVec.ofNat 64 eu.nHe) ∧
    loadVal m i64 (p + (16 : BitVec 64)) = some (BitVec.ofNat 64 eu.nFaces) ∧
    loadVal m i64 (p + (24 : BitVec 64)) = some (BitVec.ofNat 64 eu.nCycles) ∧
    loadVal m i64 (p + (32 : BitVec 64)) = some (BitVec.ofNat 64 eu.nComponents) ∧
    loadVal m i64 (p + (40 : BitVec 64)) = some (BitVec.ofNat 64 eu.pad0) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hIn, ha⟩, hF⟩ := sep_iff.mp hm
  have hA : (array64 p (vkSsiDcelEulerWords eu) ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩
  exact ⟨hIn,
    by simpa [vkSsiDcelEulerWords] using
      loadVal_array64 (i := 0) (by simp [vkSsiDcelEulerWords]) hA,
    loadVal_array64 (i := 1) (by simp [vkSsiDcelEulerWords]) hA,
    loadVal_array64 (i := 2) (by simp [vkSsiDcelEulerWords]) hA,
    loadVal_array64 (i := 3) (by simp [vkSsiDcelEulerWords]) hA,
    loadVal_array64 (i := 4) (by simp [vkSsiDcelEulerWords]) hA,
    loadVal_array64 (i := 5) (by simp [vkSsiDcelEulerWords]) hA⟩

public theorem vkSsi_wp_store_euler_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (p : BitVec 64) {vArg : Arg Val i64} {eu : Dcel2DEulerModel}
    (eu' : Dcel2DEulerModel) {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hIn' : vkSsiDcelEulerInU64 eu')
    (hSet : (vkSsiDcelEulerWords eu).set 0 vArg.val = vkSsiDcelEulerWords eu')
    (hm : (VkSsiDcelEulerAt p eu ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelEulerAt p eu' ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var p) k) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, ha⟩, hF⟩ := sep_iff.mp hm
  have hA : (array64 p (vkSsiDcelEulerWords eu) ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩
  obtain ⟨ok, hm'⟩ := store_array64 vArg.val (i := 0) (by simp [vkSsiDcelEulerWords]) hA
  simp only [Nat.mul_zero, BitVec.add_zero, hSet] at ok hm'
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hm'
  exact ⟨ok, hk _ (sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hIn', haa⟩, hba⟩)⟩

public theorem vkSsi_wp_store_euler_fld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (p : BitVec 64) {off : BitVec 64} {i : Nat} {vArg : Arg Val i64}
    {eu : Dcel2DEulerModel} (eu' : Dcel2DEulerModel) {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : i < 8) (hoff : off = BitVec.ofNat 64 (8 * i)) (hIn' : vkSsiDcelEulerInU64 eu')
    (hSet : (vkSsiDcelEulerWords eu).set i vArg.val = vkSsiDcelEulerWords eu')
    (hm : (VkSsiDcelEulerAt p eu ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelEulerAt p eu' ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var (p + off)) k) m := by
  subst hoff
  obtain ⟨m1, m2, hu, hdj, ⟨_, ha⟩, hF⟩ := sep_iff.mp hm
  have hA : (array64 p (vkSsiDcelEulerWords eu) ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩
  obtain ⟨ok, hm'⟩ := store_array64 vArg.val (i := i) (by simp [vkSsiDcelEulerWords]; exact hi) hA
  rw [hSet] at hm'
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hm'
  exact ⟨ok, hk _ (sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hIn', haa⟩, hba⟩)⟩

/-! ## 5. Pure Stage-1..4 Combinatorial Bridge Lemmas -/

public theorem vkSsiInitHes_length (arcs : List VkSsiArcModel) :
    (vkSsiInitHes arcs).length = 2 * arcs.length := by
  unfold vkSsiInitHes
  have hlen : ∀ n (f : Nat → List Dcel2DHeModel),
      (∀ k, (f k).length = 2) → ((List.range n).flatMap f).length = 2 * n := by
    intro n f hf; induction n with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
        hf m]; omega
  exact hlen arcs.length _ (fun _ => rfl)

public theorem vkSsiInitHes_getElem (arcs : List VkSsiArcModel) {e : Nat}
    (he : e < (vkSsiInitHes arcs).length) :
    (vkSsiInitHes arcs)[e]'he =
      if e % 2 = 0 then vkSsiInitHeFwd (arcs.getD (e / 2) default) (e / 2)
      else vkSsiInitHeBwd (arcs.getD (e / 2) default) (e / 2) := by
  have haux : ∀ (n : Nat) (f : Nat → List Dcel2DHeModel) (hf : ∀ k, (f k).length = 2)
      (idx : Nat) (hidx : idx < ((List.range n).flatMap f).length),
      ((List.range n).flatMap f)[idx]'hidx = (f (idx / 2))[idx % 2]'(by rw [hf]; omega) := by
    intro n f hf; induction n with
    | zero => intro idx hidx; simp at hidx
    | succ m ih =>
      intro idx hidx
      have hlenM : ((List.range m).flatMap f).length = 2 * m := by
        clear hidx idx ih; induction m with
        | zero => rfl
        | succ k ihk =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ihk,
            List.flatMap_singleton, hf k]; omega
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hlt : idx < 2 * m
      · rw [List.getElem_append_left (by omega)]
        exact ih idx (by omega)
      · rw [List.getElem_append_right (by omega)]
        have hlenAll : ((List.range m).flatMap f ++ f m).length = 2 * m + 2 := by
          rw [List.length_append, hlenM, hf m]
        have hlt2 : idx < 2 * m + 2 := by
          simpa [List.range_succ, List.flatMap_append, List.flatMap_singleton, hlenAll] using hidx
        have hdiv : idx / 2 = m := by omega
        have hsub : idx - ((List.range m).flatMap f).length = idx % 2 := by rw [hlenM]; omega
        simp only [hdiv, hsub]
  unfold vkSsiInitHes
  rw [haux arcs.length _ (fun _ => rfl) e he]
  by_cases h0 : e % 2 = 0
  · simp [h0]
  · have h1 : e % 2 = 1 := by omega
    simp [h1]

public theorem vkSsiInitHes_unwired {verts : List VkSsiVert2Model} {arcs : List VkSsiArcModel}
    (hnvLo : 2 ≤ verts.length) (hnvHi : verts.length ≤ vkSsiMaxVerts)
    (hnaLo : 2 ≤ arcs.length) (hnaHi : arcs.length ≤ vkSsiMaxArcs)
    (hArcs : ∀ (a : Nat) (ha : a < arcs.length), VkSsiArcGeomValid verts (arcs[a]'ha)) :
    VkSsiUnwiredTwinsOk (vkSsiInitHes arcs) verts.length := by
  have hLen := vkSsiInitHes_length arcs
  refine ⟨by omega, by omega, by omega, hnvLo, hnvHi, fun e he => ?_⟩
  have ha : e / 2 < arcs.length := by omega
  have hAG := hArcs (e / 2) ha
  have hGet : arcs.getD (e / 2) default = arcs[e / 2]'ha := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
  have hFlAct : ∀ a, (vkSsiInitHeFlags a &&& dcel2dHeActiveFlag) ≠ 0#32 := by
    intro a; unfold vkSsiInitHeFlags dcel2dHeActiveFlag dcel2dHeConicFlag; split <;> decide
  have hFl12 : ∀ a, (vkSsiInitHeFlags a &&& 12#32) = 0#32 := by
    intro a; unfold vkSsiInitHeFlags dcel2dHeActiveFlag dcel2dHeConicFlag; split <;> decide
  have heEq := vkSsiInitHes_getElem arcs he
  rw [hGet] at heEq
  by_cases h0 : e % 2 = 0
  · simp only [h0, ↓reduceIte] at heEq
    have htw : ((vkSsiInitHes arcs)[e]'he).twin < (vkSsiInitHes arcs).length := by
      rw [heEq]; dsimp only [vkSsiInitHeFwd]; omega
    have htwEq : (vkSsiInitHes arcs)[((vkSsiInitHes arcs)[e]'he).twin]'htw =
        vkSsiInitHeBwd (arcs[e / 2]'ha) (e / 2) := by
      have hidx : ((vkSsiInitHes arcs)[e]'he).twin = 2 * (e / 2) + 1 := by
        rw [heEq]; rfl
      rw [vkSsiInitHes_getElem arcs htw, hidx, show (2 * (e / 2) + 1) % 2 = 1 by omega,
        show (2 * (e / 2) + 1) / 2 = e / 2 by omega, hGet]
      rfl
    refine ⟨by rw [heEq]; exact hAG.1, by rw [heEq]; exact hAG.2.1,
      by rw [heEq]; exact hAG.2.2.1, by rw [heEq]; rfl,
      by rw [heEq]; exact hFlAct _, by rw [heEq]; exact hFl12 _, htw,
      by rw [heEq]; dsimp only [vkSsiInitHeFwd]; omega,
      by rw [htwEq]; dsimp only [vkSsiInitHeBwd]; omega,
      by rw [htwEq, heEq]; rfl, by rw [htwEq, heEq]; rfl,
      by rw [htwEq, heEq]; rfl, by rw [htwEq, heEq]; rfl⟩
  · simp only [h0, ↓reduceIte] at heEq
    have htw : ((vkSsiInitHes arcs)[e]'he).twin < (vkSsiInitHes arcs).length := by
      rw [heEq]; dsimp only [vkSsiInitHeBwd]; omega
    have htwEq : (vkSsiInitHes arcs)[((vkSsiInitHes arcs)[e]'he).twin]'htw =
        vkSsiInitHeFwd (arcs[e / 2]'ha) (e / 2) := by
      have hidx : ((vkSsiInitHes arcs)[e]'he).twin = 2 * (e / 2) := by
        rw [heEq]; rfl
      rw [vkSsiInitHes_getElem arcs htw, hidx, show (2 * (e / 2)) % 2 = 0 by omega,
        show (2 * (e / 2)) / 2 = e / 2 by omega, hGet]
      rfl
    refine ⟨by rw [heEq]; exact hAG.2.1, by rw [heEq]; exact hAG.1,
      by rw [heEq]; exact Ne.symm hAG.2.2.1, by rw [heEq]; rfl,
      by rw [heEq]; exact hFlAct _, by rw [heEq]; exact hFl12 _, htw,
      by rw [heEq]; dsimp only [vkSsiInitHeBwd]; omega,
      by rw [htwEq]; dsimp only [vkSsiInitHeFwd]; omega,
      by rw [htwEq, heEq]; rfl, by rw [htwEq, heEq]; rfl,
      by rw [htwEq, heEq]; rfl, by rw [htwEq, heEq]; rfl⟩

public theorem vkSsi_starPartition_preserve {hes1 hes2 : List Dcel2DHeModel}
    {stars : List Dcel2DStarEntryModel} {nv : Nat}
    (hlen : hes2.length = hes1.length)
    (hEq : ∀ (e : Nat) (he1 : e < hes1.length) (he2 : e < hes2.length),
      (hes2[e]'he2).vFrom = (hes1[e]'he1).vFrom ∧
      (hes2[e]'he2).twin = (hes1[e]'he1).twin ∧
      (hes2[e]'he2).prev = (hes1[e]'he1).prev) :
    ∀ fuel pos v, VkSsiStarPartitionFrom hes1 stars nv fuel pos v →
      VkSsiStarPartitionFrom hes2 stars nv fuel pos v := by
  have hV : ∀ e, e < hes1.length → (hes2.getD e default).vFrom = (hes1.getD e default).vFrom ∧
      (hes2.getD e default).twin = (hes1.getD e default).twin ∧
      (hes2.getD e default).prev = (hes1.getD e default).prev := by
    intro e he1
    have he2 : e < hes2.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he2, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he1, Option.getD_some]
    exact hEq e he1 he2
  intro fuel; induction fuel with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro pos v h
    unfold VkSsiStarPartitionFrom at h ⊢
    split at h
    · rename_i hpos
      simp only [hpos, ↓reduceDIte]
      rcases h with ⟨hv, hOk, hRest⟩
      refine ⟨hv, ?_, ih _ _ hRest⟩
      rcases hOk with ⟨hdeg, hpd, hFor⟩
      refine ⟨hdeg, hpd, fun j hj => ?_⟩
      rcases hFor j hj with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
      refine ⟨a1, a2, a3, a4, by omega, ?_, a7, by omega, ?_⟩
      · rw [(hV _ a5).1]; exact a6
      · rw [(hV _ a5).2.2, (hV _ a8).2.1]; exact a9
    · rename_i hnot; simp only [hnot, ↓reduceDIte]; exact h

public theorem vkSsi_stage4_ray_climb_invar {arcs : List VkSsiArcModel}
    {cycles1 cycles2 : List Dcel2DCycleModel} {heCyc : List Nat}
    (hlen : cycles2.length = cycles1.length)
    (hSame : ∀ (i : Nat) (h1 : i < cycles1.length) (h2 : i < cycles2.length),
      (cycles2[i]'h2).orient = (cycles1[i]'h1).orient ∧
      ((cycles1[i]'h1).orient = 1 → (cycles2[i]'h2).faceId = (cycles1[i]'h1).faceId))
    (c : Nat) :
    vkSsiRayClimbCwRef arcs c cycles2 heCyc = vkSsiRayClimbCwRef arcs c cycles1 heCyc := by
  have hStep : ∀ slab minA fuel curA,
      vkSsiRayClimbStep arcs cycles2 heCyc slab minA fuel curA =
        vkSsiRayClimbStep arcs cycles1 heCyc slab minA fuel curA := by
    intro slab minA fuel; induction fuel with
    | zero => intro _; rfl
    | succ k ih =>
      intro curA
      unfold vkSsiRayClimbStep
      cases vkSsiRayNextAboveAux arcs slab curA minA arcs.length with
      | none => rfl
      | some opt =>
        cases opt with
        | none => rfl
        | some bestA =>
          dsimp only
          have hUpIff : heCyc.getD (2 * bestA + 1) cycles2.length < cycles2.length ↔
              heCyc.getD (2 * bestA + 1) cycles1.length < cycles1.length := by rw [hlen]
          by_cases h1 : heCyc.getD (2 * bestA + 1) cycles1.length < cycles1.length
          · have h2 : heCyc.getD (2 * bestA + 1) cycles2.length < cycles2.length := hUpIff.mpr h1
            simp only [h1, h2, ↓reduceDIte]
            have heqIdx : heCyc.getD (2 * bestA + 1) cycles2.length =
                heCyc.getD (2 * bestA + 1) cycles1.length := by rw [hlen]
            have hS := hSame _ h1 (by rwa [← heqIdx])
            simp only [heqIdx] at hS ⊢
            rw [hS.1]
            by_cases hor : (cycles1[heCyc.getD (2 * bestA + 1) cycles1.length]'h1).orient = 1
            · simp only [hor, ↓reduceIte, hS.2 hor]
            · simp only [hor, ↓reduceIte]; exact ih _
          · have h2 : ¬ heCyc.getD (2 * bestA + 1) cycles2.length < cycles2.length :=
              fun hc => h1 (hUpIff.mp hc)
            simp only [h1, h2, ↓reduceDIte]
  unfold vkSsiRayClimbCwRef
  cases vkSsiRayFindSeedAux arcs heCyc c arcs.length with
  | none => rfl
  | some seedA => dsimp only; exact hStep _ _ _ _

#assert_std3 vkSsi_wp_and64
#assert_std3 vkSsi_wp_or32
#assert_std3 vkSsi_wp_and32
#assert_std3 vkSsi_dcel_mul2_toNat
#assert_std3 vkSsi_dcel_shr1_toNat
#assert_std3 vkSsi_dcel_and1_eq0_iff
#assert_std3 vkSsi_dcel_ofInt_toInt
#assert_std3 vkSsi_dcel_coord_ok
#assert_std3 vkSsi_dcel_tan_ok
#assert_std3 vkSsi_dcel_or_ne0
#assert_std3 vkSsi_dcel_prod_eq_iff
#assert_std3 vkSsi_dcel_zext_ofNat32
#assert_std3 vkSsi_dcel_trunc_ofNat64
#assert_std3 vkSsi_dcel_trunc_ofNat64_small
#assert_std3 vkSsi_wp_call_rat_lt_exact
#assert_std3 vkSsi_wp_call_angle_lt_exact
#assert_std3 vkSsi_wp_call_right_angle_lt_exact
#assert_std3 vkSsi_dcel_outHdr_loads
#assert_std3 vkSsi_dcel_scrHdr_loads
#assert_std3 vkSsi_dcel_scrPtrs_to_hdr
#assert_std3 vkSsi_dcel_scrPtrs_of_hdr
#assert_std3 vkSsi_dcel_vert2_addr
#assert_std3 vkSsi_dcel_arc_addr
#assert_std3 vkSsi_wp_load_vert2_0
#assert_std3 vkSsi_wp_load_vert2_fld
#assert_std3 vkSsi_wp_load_arc_0
#assert_std3 vkSsi_wp_load_arc_fld
#assert_std3 vkSsiU64CapArray_of_slots
#assert_std3 vkSsiU64CapArray_to_slots
#assert_std3 vkSsi_wp_addr_slot64
#assert_std3 vkSsiU64CapArray_load
#assert_std3 vkSsiU64CapArray_store
#assert_std3 vkSsi_wp_load_u64cap_idx
#assert_std3 vkSsi_wp_store_u64cap_at
#assert_std3 vkSsi_wp_store_u64cap_idx
#assert_std3 vkSsi_wp_call_uf_find_exact
#assert_std3 vkSsiU32Slots_split
#assert_std3 vkSsiU32Slots_join
#assert_std3 vkSsiU32Slots_split_sep
#assert_std3 vkSsiU32Slots_join_sep
#assert_std3 vkSsiDcelHeArray_of_slots
#assert_std3 vkSsiDcelHeArray_to_slots
#assert_std3 vkSsi_wp_addr_rec32_0
#assert_std3 vkSsi_wp_addr_rec32
#assert_std3 vkSsiDcelHeArray_load_fld
#assert_std3 vkSsiDcelHeArray_store_fld
#assert_std3 vkSsi_wp_load_he_0
#assert_std3 vkSsi_wp_load_he_fld
#assert_std3 vkSsi_wp_store_he_fld0
#assert_std3 vkSsi_wp_store_he_fld
#assert_std3 vkSsi_wp_store_he_idx
#assert_std3 vkSsi_wp_addr_rec64_0
#assert_std3 vkSsi_wp_addr_rec64
#assert_std3 vkSsiDcelStarArray_of_slots
#assert_std3 vkSsiDcelStarArray_to_slots
#assert_std3 vkSsiDcelStarArray_load_fld
#assert_std3 vkSsiDcelStarArray_store_fld
#assert_std3 vkSsi_wp_load_star_fld
#assert_std3 vkSsi_wp_store_star_0
#assert_std3 vkSsi_wp_store_star_fld
#assert_std3 vkSsi_wp_store_star_idx
#assert_std3 vkSsiDcelCycArray_init_nil
#assert_std3 vkSsiDcelCycArray_to_slots
#assert_std3 vkSsiDcelCycArray_append_slot
#assert_std3 vkSsiDcelCycArray_load_fld
#assert_std3 vkSsiDcelCycArray_store_fld
#assert_std3 vkSsi_wp_load_cyc_0
#assert_std3 vkSsi_wp_load_cyc_fld
#assert_std3 vkSsi_wp_store_cyc_fld0
#assert_std3 vkSsi_wp_store_cyc_fld
#assert_std3 vkSsi_wp_store_cyc_idx
#assert_std3 vkSsiDcelFaceArray_init_nil
#assert_std3 vkSsiDcelFaceArray_append_slot
#assert_std3 vkSsiDcelFaceArray_store_fld
#assert_std3 vkSsi_wp_store_face_fld0
#assert_std3 vkSsi_wp_store_face_fld
#assert_std3 vkSsi_wp_store_face_idx
#assert_std3 vkSsiDcelEulerAt_of_slots
#assert_std3 vkSsiDcelEulerAt_to_slots
#assert_std3 vkSsiDcelEulerAt_loads
#assert_std3 vkSsi_wp_store_euler_0
#assert_std3 vkSsi_wp_store_euler_fld
#assert_std3 vkSsiInitHes_length
#assert_std3 vkSsiInitHes_getElem
#assert_std3 vkSsiInitHes_unwired
#assert_std3 vkSsi_starPartition_preserve
#assert_std3 vkSsi_stage4_ray_climb_invar

end LeanQbe.T.Examples.BRep.Proofs
