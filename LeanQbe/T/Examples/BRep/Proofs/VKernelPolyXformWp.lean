/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelPoly
public import LeanQbe.T.Examples.BRep.Spec.VKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyWfWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyFrameKit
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
# FrameCalc V2.10 XformProd Marshaling WP Proofs (`17`–`20`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `17`–`20`:
* `17`: `brep_vk_to_xform_in_wp`
* `18`: `brep_vk_xform_copy_vp_wp`
* `19`: `brep_vk_xform_copy_topo_wp`
* `20`: `brep_vk_from_xform_out_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Local Pure-GPR Step & Framing Helpers -/

private theorem xf_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem xf_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem xf_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem xf_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem xf_udiv_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b ≠ 0#64) (h : wp Γ Q X (k (a / b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.var a, Arg.var b, ())) k) m :=
  ⟨hb, h⟩

private theorem xf_copy_v {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.copy i64) (Arg.var a, ())) k) m := h

private theorem xf_copy_i {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.copy i64) (Arg.imm a, ())) k) m := h

private theorem xf_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem xf_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem xf_bound_ok {v : Int} (hv : vkPolyInI64 v)
    (h : ¬ BitVec.toNat (524288 : BitVec 64) <
      (BitVec.ofInt 64 v + (262144 : BitVec 64)).toNat) :
    -vkPolyCoordBound ≤ v ∧ v ≤ vkPolyCoordBound := by
  rw [BitVec.toNat_add] at h
  exact vkPoly_bv64_bound_ok hv (B := 262144) (by decide) h

private theorem xf_ld_xout_w0 {A : Mem 64 → Prop} {mR m : Mem 64} {base i : BitVec 64}
    {stride n : Nat} (hs : 8 * stride < 2 ^ 64) (hi : stride * i.toNat < n)
    (hm : (A ⋆ Eq mR) m)
    (hArr : ∀ j, j < n → ∃ w, loadVal mR i64 (base + BitVec.ofNat 64 (8 * j)) = some w) :
    ∃ w, loadVal m i64 (base + i * BitVec.ofNat 64 (8 * stride)) = some w := by
  obtain ⟨w, hw⟩ := hArr (stride * i.toNat) hi
  refine ⟨w, ?_⟩
  rw [vkPoly_bv64_mul_stride base i (8 * stride) hs, Nat.mul_assoc]
  exact vkPoly_load_eq hm hw

private theorem xf_ld_xout_woff {A : Mem 64 → Prop} {mR m : Mem 64} {base i : BitVec 64}
    {stride off n : Nat} (hs : 8 * stride < 2 ^ 64) (hi : stride * i.toNat + off < n)
    (hm : (A ⋆ Eq mR) m)
    (hArr : ∀ j, j < n → ∃ w, loadVal mR i64 (base + BitVec.ofNat 64 (8 * j)) = some w) :
    ∃ w, loadVal m i64
      (base + i * BitVec.ofNat 64 (8 * stride) + BitVec.ofNat 64 (8 * off)) = some w := by
  obtain ⟨w, hw⟩ := hArr (stride * i.toNat + off) hi
  refine ⟨w, ?_⟩
  have hAddr : base + i * BitVec.ofNat 64 (8 * stride) + BitVec.ofNat 64 (8 * off) =
      base + BitVec.ofNat 64 (8 * (stride * i.toNat + off)) := by
    rw [vkPoly_bv64_mul_stride base i (8 * stride) hs, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hE : 8 * stride * i.toNat + 8 * off = 8 * (stride * i.toNat + off) := by
      rw [Nat.mul_assoc, ← Nat.mul_add]
    rw [← Nat.add_mod, hE]
  rw [hAddr]
  exact vkPoly_load_eq hm hw

private theorem xf_pack_reframe {xbufsPtr xinPtr xvPtr xpPtr xhPtr hdrPtr bufsPtr : BitVec 64}
    {vCap pCap hCap : Nat} {sh : VkPolyShellModel} {caps : VkPolyCaps}
    {xiWs xvWs xpWs xhWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hV56 : vCap < 2 ^ 56) (hP56 : pCap < 2 ^ 56) (hH56 : hCap < 2 ^ 56)
    (hxiL : xiWs.length = 8) (hxvL : xvWs.length = 4 * vCap)
    (hxpL : xpWs.length = 8 * pCap) (hxhL : xhWs.length = 8 * hCap)
    (hm : (array64 xbufsPtr
        [ xvPtr, BitVec.ofNat 64 vCap, xpPtr, BitVec.ofNat 64 pCap
        , xhPtr, BitVec.ofNat 64 hCap ] ⋆
       array64 xinPtr xiWs ⋆ array64 xvPtr xvWs ⋆ array64 xpPtr xpWs ⋆
       array64 xhPtr xhWs ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) :
    (VkPolyXformPackSlots xbufsPtr xinPtr vCap pCap hCap ⋆ R) m ∧
    (∃ mR, (array64 xvPtr xvWs ⋆ Eq mR) m ∧
      loadVal mR i64 xbufsPtr = some xvPtr ∧
      VkPolyShellRoAt hdrPtr bufsPtr sh caps mR ∧
      ∀ xvWs' m', (array64 xvPtr xvWs' ⋆ Eq mR) m' →
        (array64 xbufsPtr
          [ xvPtr, BitVec.ofNat 64 vCap, xpPtr, BitVec.ofNat 64 pCap
          , xhPtr, BitVec.ofNat 64 hCap ] ⋆
         array64 xinPtr xiWs ⋆ array64 xvPtr xvWs' ⋆ array64 xpPtr xpWs ⋆
         array64 xhPtr xhWs ⋆ R) m') ∧
    (∃ mR, (array64 xpPtr xpWs ⋆ Eq mR) m ∧
      loadVal mR i64 (xbufsPtr + 16#64) = some xpPtr ∧
      VkPolyShellRoAt hdrPtr bufsPtr sh caps mR ∧
      ∀ xpWs' m', (array64 xpPtr xpWs' ⋆ Eq mR) m' →
        (array64 xbufsPtr
          [ xvPtr, BitVec.ofNat 64 vCap, xpPtr, BitVec.ofNat 64 pCap
          , xhPtr, BitVec.ofNat 64 hCap ] ⋆
         array64 xinPtr xiWs ⋆ array64 xvPtr xvWs ⋆ array64 xpPtr xpWs' ⋆
         array64 xhPtr xhWs ⋆ R) m') ∧
    (∃ mR, (array64 xhPtr xhWs ⋆ Eq mR) m ∧
      loadVal mR i64 (xbufsPtr + 32#64) = some xhPtr ∧
      VkPolyShellRoAt hdrPtr bufsPtr sh caps mR ∧
      ∀ xhWs' m', (array64 xhPtr xhWs' ⋆ Eq mR) m' →
        (array64 xbufsPtr
          [ xvPtr, BitVec.ofNat 64 vCap, xpPtr, BitVec.ofNat 64 pCap
          , xhPtr, BitVec.ofNat 64 hCap ] ⋆
         array64 xinPtr xiWs ⋆ array64 xvPtr xvWs ⋆ array64 xpPtr xpWs ⋆
         array64 xhPtr xhWs' ⋆ R) m') ∧
    (∃ mR, (array64 xinPtr xiWs ⋆ Eq mR) m ∧
      loadVal mR i64 xbufsPtr = some xvPtr ∧
      loadVal mR i64 (xbufsPtr + 16#64) = some xpPtr ∧
      loadVal mR i64 (xbufsPtr + 32#64) = some xhPtr ∧
      ∀ xiWs' m', xiWs'.length = 8 → (array64 xinPtr xiWs' ⋆ Eq mR) m' →
        (VkPolyXformPackSlots xbufsPtr xinPtr vCap pCap hCap ⋆ R) m') := by
  let xb := array64 xbufsPtr
    [ xvPtr, BitVec.ofNat 64 vCap, xpPtr, BitVec.ofNat 64 pCap
    , xhPtr, BitVec.ofNat 64 hCap ]
  have hPack : ∀ (xi' xv' xp' xh' : List (BitVec 64)) (m' : Mem 64),
      xi'.length = 8 → xv'.length = 4 * vCap → xp'.length = 8 * pCap → xh'.length = 8 * hCap →
      (xb ⋆ array64 xinPtr xi' ⋆ array64 xvPtr xv' ⋆ array64 xpPtr xp' ⋆
        array64 xhPtr xh' ⋆ R) m' →
      (VkPolyXformPackSlots xbufsPtr xinPtr vCap pCap hCap ⋆ R) m' := by
    intro xi' xv' xp' xh' m' h1 h2 h3 h4 hM
    obtain ⟨mB, mR, hu, hdj, hB, hR⟩ := sep_iff.mp (by fperm hM :
      ((xb ⋆ array64 xinPtr xi' ⋆ array64 xvPtr xv' ⋆ array64 xpPtr xp' ⋆
        array64 xhPtr xh') ⋆ R) m')
    refine sep_iff.mpr ⟨mB, mR, hu, hdj, ⟨xvPtr, xpPtr, xhPtr, hV56, hP56, hH56, ?_⟩, hR⟩
    obtain ⟨m1, m2, u1, d1, h1a, h1b⟩ := sep_iff.mp hB
    obtain ⟨m1a, m1b, u2, d2, h2a, h2b⟩ := sep_iff.mp h1a
    obtain ⟨m2a, m2b, u3, d3, h3a, h3b⟩ := sep_iff.mp h2a
    obtain ⟨m3a, m3b, u4, d4, h4a, h4b⟩ := sep_iff.mp h3a
    exact sep_iff.mpr ⟨m1, m2, u1, d1,
      sep_iff.mpr ⟨m1a, m1b, u2, d2,
        sep_iff.mpr ⟨m2a, m2b, u3, d3,
          sep_iff.mpr ⟨m3a, m3b, u4, d4, h4a, ⟨xi', h1, h4b⟩⟩,
          ⟨xv', h2, h3b⟩⟩,
        ⟨xp', h3, h2b⟩⟩,
      ⟨xh', h4, h1b⟩⟩
  refine ⟨hPack xiWs xvWs xpWs xhWs m hxiL hxvL hxpL hxhL hm, ?_, ?_, ?_, ?_⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 xvPtr xvWs ⋆ (xb ⋆ array64 xinPtr xiWs ⋆ array64 xpPtr xpWs ⋆
        array64 xhPtr xhWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((xb ⋆ array64 xinPtr xiWs ⋆ array64 xpPtr xpWs ⋆ array64 xhPtr xhWs) ⋆ R) mR)
    have hxb : (xb ⋆ (array64 xinPtr xiWs ⋆ array64 xpPtr xpWs ⋆ array64 xhPtr xhWs ⋆ R)) mR := by
      fperm hR
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by simpa [BitVec.add_zero] using vkPoly_array64_load hxb (idx := 0) (by simp),
      vkPoly_shellRo_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0),
      fun _ _ h' => by have := vkPoly_sep_eq_weaken hR h'; fperm this⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 xpPtr xpWs ⋆ (xb ⋆ array64 xinPtr xiWs ⋆ array64 xvPtr xvWs ⋆
        array64 xhPtr xhWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((xb ⋆ array64 xinPtr xiWs ⋆ array64 xvPtr xvWs ⋆ array64 xhPtr xhWs) ⋆ R) mR)
    have hxb : (xb ⋆ (array64 xinPtr xiWs ⋆ array64 xvPtr xvWs ⋆ array64 xhPtr xhWs ⋆ R)) mR := by
      fperm hR
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by simpa using vkPoly_array64_load hxb (idx := 2) (by simp),
      vkPoly_shellRo_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0),
      fun _ _ h' => by have := vkPoly_sep_eq_weaken hR h'; fperm this⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 xhPtr xhWs ⋆ (xb ⋆ array64 xinPtr xiWs ⋆ array64 xvPtr xvWs ⋆
        array64 xpPtr xpWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((xb ⋆ array64 xinPtr xiWs ⋆ array64 xvPtr xvWs ⋆ array64 xpPtr xpWs) ⋆ R) mR)
    have hxb : (xb ⋆ (array64 xinPtr xiWs ⋆ array64 xvPtr xvWs ⋆ array64 xpPtr xpWs ⋆ R)) mR := by
      fperm hR
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by simpa using vkPoly_array64_load hxb (idx := 4) (by simp),
      vkPoly_shellRo_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0),
      fun _ _ h' => by have := vkPoly_sep_eq_weaken hR h'; fperm this⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 xinPtr xiWs ⋆ (xb ⋆ array64 xvPtr xvWs ⋆ array64 xpPtr xpWs ⋆
        array64 xhPtr xhWs ⋆ R)) m)
    have hxb : (xb ⋆ (array64 xvPtr xvWs ⋆ array64 xpPtr xpWs ⋆ array64 xhPtr xhWs ⋆ R)) mR := by
      fperm hR
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by simpa [BitVec.add_zero] using vkPoly_array64_load hxb (idx := 0) (by simp),
      by simpa using vkPoly_array64_load hxb (idx := 2) (by simp),
      by simpa using vkPoly_array64_load hxb (idx := 4) (by simp),
      fun xi' m' hxi' h' =>
        hPack xi' xvWs xpWs xhWs m' hxi' hxvL hxpL hxhL
          (by have := vkPoly_sep_eq_weaken hR h'; fperm this)⟩

/-! ## 2. `17`: `brep_vk_to_xform_in_wp` -/

public theorem brep_vk_to_xform_in_wp (Γ : Env)
    (hWf : Γ.Has "brep_vk_check_shell_wf" brepVkCheckShellWfSpec) :
    ∀ xs m Q X, brepVkToXformInSpec xs m Q X →
      Func.wp Γ brep_vk_to_xform_in.body xs m Q X := by
  dsimp only [brep_vk_to_xform_in]
  rintro ⟨hdrPtr, bufsPtr, xbufsPtr, xinPtr, ⟨⟩⟩ m Q X
    ⟨sh, caps, vCap, pCap, hCap, R, hmSlots, hRoR, hQ⟩
  obtain ⟨mSl, mR0, hu0, hdj0, hSl, hRm0⟩ := sep_iff.mp hmSlots
  have hRoM : VkPolyShellRoAt hdrPtr bufsPtr sh caps m :=
    vkPoly_shellRo_frame (A := Eq mSl) (sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, rfl, rfl⟩)
      (hRoR mR0 hRm0)
  have hFail6 : Q (6#64, ()) m :=
    hQ 6#64 m (Or.inr (Or.inr (Or.inr rfl))) hmSlots (fun h => absurd h (by decide))
  have hFail5 : Q (5#64, ()) m :=
    hQ 5#64 m (Or.inr (Or.inr (Or.inl rfl))) hmSlots (fun h => absurd h (by decide))
  rcases hSl with ⟨xvPtr, xpPtr, xhPtr, hV56, hP56, hH56, hSlSep⟩
  obtain ⟨m1, m2, u1, d1, h1a, ⟨xhWs0, hxhL0, h1b⟩⟩ := sep_iff.mp hSlSep
  obtain ⟨m1a, m1b, u2, d2, h2a, ⟨xpWs0, hxpL0, h2b⟩⟩ := sep_iff.mp h1a
  obtain ⟨m2a, m2b, u3, d3, h3a, ⟨xvWs0, hxvL0, h3b⟩⟩ := sep_iff.mp h2a
  obtain ⟨m3a, m3b, u4, d4, h4a, ⟨xiWs0, hxiL0, h4b⟩⟩ := sep_iff.mp h3a
  let xb := array64 xbufsPtr
    [ xvPtr, BitVec.ofNat 64 vCap, xpPtr, BitVec.ofNat 64 pCap
    , xhPtr, BitVec.ofNat 64 hCap ]
  have hmFlat : (xb ⋆ array64 xinPtr xiWs0 ⋆ array64 xvPtr xvWs0 ⋆
      array64 xpPtr xpWs0 ⋆ array64 xhPtr xhWs0 ⋆ R) m := by
    have hB : (xb ⋆ array64 xinPtr xiWs0 ⋆ array64 xvPtr xvWs0 ⋆
        array64 xpPtr xpWs0 ⋆ array64 xhPtr xhWs0) mSl :=
      sep_iff.mpr ⟨m1, m2, u1, d1,
        sep_iff.mpr ⟨m1a, m1b, u2, d2,
          sep_iff.mpr ⟨m2a, m2b, u3, d3,
            sep_iff.mpr ⟨m3a, m3b, u4, d4, h4a, h4b⟩, h3b⟩, h2b⟩, h1b⟩
    have hAll : ((xb ⋆ array64 xinPtr xiWs0 ⋆ array64 xvPtr xvWs0 ⋆
        array64 xpPtr xpWs0 ⋆ array64 xhPtr xhWs0) ⋆ R) m :=
      sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, hB, hRm0⟩
    fperm hAll
  have hXbAt : (xb ⋆ (array64 xinPtr xiWs0 ⋆ array64 xvPtr xvWs0 ⋆
      array64 xpPtr xpWs0 ⋆ array64 xhPtr xhWs0 ⋆ R)) m := by fperm hmFlat
  have hLvCap : loadVal m i64 (xbufsPtr + 8#64) = some (BitVec.ofNat 64 vCap) := by
    simpa using vkPoly_array64_load hXbAt (idx := 1) (by simp)
  have hLpCap : loadVal m i64 (xbufsPtr + 24#64) = some (BitVec.ofNat 64 pCap) := by
    simpa using vkPoly_array64_load hXbAt (idx := 3) (by simp)
  have hLhCap : loadVal m i64 (xbufsPtr + 40#64) = some (BitVec.ofNat 64 hCap) := by
    simpa using vkPoly_array64_load hXbAt (idx := 5) (by simp)
  clear hXbAt hSlSep h1a h1b h2a h2b h3a h3b h4a h4b
  dsimp only [Func.wp, brep_vk_to_xform_in_body]
  -- 1. Call `brep_vk_check_shell_wf(hdr, bufs)`
  apply wp_call_of_spec; apply hWf; dsimp only [vals, Arg.val]
  refine ⟨sh, caps, hRoM, fun rcWf hrcWf hWfIff => ?_⟩
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcWfEq
  have hShWf : VkPolyShellWf sh := (hWfIff.mp (vkPoly_ne_false hcWfEq)).1
  have hnvLen : sh.verts.length = sh.hdr.nVerts := hShWf.1
  have hnsLen : sh.surfs.length = sh.hdr.nSurfs := hShWf.2.1
  have hnfLen : sh.faces.length = sh.hdr.nFaces := hShWf.2.2.1
  have hnlLen : sh.loops.length = sh.hdr.nLoops := hShWf.2.2.2.1
  have hnhLen : sh.hes.length = sh.hdr.nHes := hShWf.2.2.2.2.1
  have hnv64 : sh.hdr.nVerts < 2 ^ 64 := by
    have := hShWf.2.2.2.2.2.2.1; unfold vkPolyMaxCount at this; omega
  have hnf64 : sh.hdr.nFaces < 2 ^ 64 := by
    have := hShWf.2.2.2.2.2.2.2.2.2.2.1; unfold vkPolyMaxCount at this; omega
  have hnh64 : sh.hdr.nHes < 2 ^ 64 := by
    have := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkPolyMaxHes at this; omega
  -- Load nv, nf, nh & check capacities
  rcases hRoM with ⟨_, _, _, _, _, hHdrRo, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩
  rcases hHdrRo with ⟨_, _, _, _, _, _, _, _, lnv, _, lnf, _, lnh, _, _, _⟩
  apply vkPoly_wp_load64 lnv
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 lnf
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 lnh
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 hLvCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcVCap
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 hLpCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcPCap
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 hLhCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcHCap
  have hVCapOk : sh.hdr.nVerts ≤ vCap := by
    have h := vkPoly_ult_false hcVCap
    rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat hnv64] at h; omega
  have hPCapOk : sh.hdr.nFaces ≤ pCap := by
    have h := vkPoly_ult_false hcPCap
    rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat hnf64] at h; omega
  have hHCapOk : sh.hdr.nHes ≤ hCap := by
    have h := vkPoly_ult_false hcHCap
    rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat hnh64] at h; omega
  -- Loop 1 (`i < nv`): validate int-grid verts & copy to `xbufs->verts`
  obtain ⟨mR1, hmV1, hXv1, hRo1, hBack1⟩ :=
    (xf_pack_reframe hV56 hP56 hH56 hxiL0 hxvL0 hxpL0 hxhL0 hmFlat hRoR).2.1
  rcases hRo1 with ⟨svPtr, _, _, _, _, _, _, _, _, _, _, lsv, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hVRo1, _, _, _, _⟩
  clear hmSlots hmFlat hLvCap hLpCap hLhCap lnv lnf lnh
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sh.hdr.nVerts ∧
      ∃ xvWs : List (BitVec 64), xvWs.length = 4 * vCap ∧
        (array64 xvPtr xvWs ⋆ Eq mR1) ml ∧
        ∀ k (hk : k < sh.verts.length), k < i.toNat → (sh.verts[k]'hk).IsIntGrid)
    (μ := fun (i, ()) => sh.hdr.nVerts - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, xvWs0, hxvL0, hmV1, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i mlV ihV hiLeV xvWs hxvLen hmlV hVPrev
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hiLt : i.toNat < sh.hdr.nVerts := by
      have := vkPoly_ult_true hcLt; rw [vkPoly_bv64_ofNat_toNat hnv64] at this; exact this
    have hiVL : i.toNat < sh.verts.length := by omega
    have ⟨vxI, vyI, vzI, vwI, lx, ly, lz, lw⟩ := hVRo1 i.toNat hiVL
    have hFailV6 : Q (6#64, ()) mlV :=
      hQ 6#64 mlV (Or.inr (Or.inr (Or.inr rfl)))
        (xf_pack_reframe hV56 hP56 hH56 hxiL0 hxvLen hxpL0 hxhL0 (hBack1 xvWs mlV hmlV) hRoR).1
        (fun h => absurd h (by decide))
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have ⟨hO1, hm1⟩ := vkPoly_st0 i 4 (BitVec.ofInt 64 (sh.verts[i.toNat]'hiVL).x)
      (by decide) (by omega) hmlV
    have ⟨hO2, hm2⟩ := vkPoly_stOff i 4 1 (BitVec.ofInt 64 (sh.verts[i.toNat]'hiVL).y)
      (by decide) (by simp; omega) hm1
    have ⟨hO3, hm3⟩ := vkPoly_stOff i 4 2 (BitVec.ofInt 64 (sh.verts[i.toNat]'hiVL).z)
      (by decide) (by simp; omega) hm2
    have ⟨hO4, hm4⟩ := vkPoly_stOff i 4 3 1#64 (by decide) (by simp; omega) hm3
    refine ⟨_, vkPoly_load_eq hmlV lsv, _, vkPoly_load_eq0 (by decide) hmlV lx,
      _, vkPoly_load_eq hmlV lsv, _, vkPoly_load_eq_off (by decide) hmlV ly,
      _, vkPoly_load_eq hmlV lsv, _, vkPoly_load_eq_off (by decide) hmlV lz,
      _, vkPoly_load_eq hmlV lsv, _, vkPoly_load_eq_off (by decide) hmlV lw,
      fun _ => hFailV6, fun hcW =>
      ⟨fun _ => hFailV6, fun hcX => ⟨fun _ => hFailV6, fun hcY =>
        ⟨fun _ => hFailV6, fun hcZ =>
          ⟨_, vkPoly_load_eq hmlV hXv1, hO1, _, vkPoly_load_eq hm1 hXv1, hO2,
           _, vkPoly_load_eq hm2 hXv1, hO3, _, vkPoly_load_eq hm3 hXv1, hO4, ?_⟩⟩⟩⟩⟩
    apply ihV (i + 1, ()) _ (xf_inc_dec hiLt (by omega))
    dsimp only
    have hwEq : (sh.verts[i.toNat]'hiVL).w = 1 :=
      (vkPoly_bv64_int_eq_iff vwI ⟨by decide, by decide⟩).mp (vkPoly_ne_false hcW)
    have hxOk := xf_bound_ok vxI (vkPoly_ugt_false hcX)
    have hyOk := xf_bound_ok vyI (vkPoly_ugt_false hcY)
    have hzOk := xf_bound_ok vzI (vkPoly_ugt_false hcZ)
    have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
    refine ⟨xf_inc_le hiLt (by omega), _, by simp [hxvLen], hm4, fun k hk hlt1 => ?_⟩
    by_cases hlt : k < i.toNat
    · exact hVPrev k hk hlt
    · have hkEq : k = i.toNat := by omega
      subst hkEq; exact ⟨hwEq, hxOk.1, hxOk.2, hyOk.1, hyOk.2, hzOk.1, hzOk.2⟩
  intro hcGe
  dsimp only [Arg.val] at hcGe
  have hiEqV : i.toNat = sh.hdr.nVerts := by
    have := vkPoly_ult_false hcGe; rw [vkPoly_bv64_ofNat_toNat hnv64] at this; omega
  have hVertsGrid : ∀ k (hk : k < sh.verts.length), (sh.verts[k]'hk).IsIntGrid :=
    fun k hk => hVPrev k hk (by omega)
  -- Loop 2 (`i < nf`): validate planar faces & copy to `xbufs->planes`
  obtain ⟨mR2, hmP1, hXp2, hRo2, hBack2⟩ :=
    (xf_pack_reframe hV56 hP56 hH56 hxiL0 hxvLen hxpL0 hxhL0 (hBack1 xvWs mlV hmlV) hRoR).2.2.1
  rcases hRo2 with ⟨_, ssPtr2, sfPtr2, _, _, _, _, _, _, _, _, _, _, lss2, _, lsf2, _, _, _, _, _,
    _, _, _, _, _, _, hSRo2, hFRo2, _, _⟩
  clear ihV hiLeV hVPrev hmlV hmV1 hXv1 hBack1 hVRo1 lsv
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sh.hdr.nFaces ∧
      ∃ xpWs : List (BitVec 64), xpWs.length = 8 * pCap ∧
        (array64 xpPtr xpWs ⋆ Eq mR2) ml ∧
        ∀ k (hk : k < sh.faces.length), k < i.toNat →
          (sh.surfs.getD (sh.faces[k]'hk).surfId default).kind = vkPolySurfPlane)
    (μ := fun (i, ()) => sh.hdr.nFaces - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, xpWs0, hxpL0, hmP1, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i mlP ihP hiLeP xpWs hxpLen hmlP hPPrev
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hiLt : i.toNat < sh.hdr.nFaces := by
      have := vkPoly_ult_true hcLt; rw [vkPoly_bv64_ofNat_toNat hnf64] at this; exact this
    have hiFL : i.toNat < sh.faces.length := by omega
    have ⟨sid64, _, _, _, lsid, _, _, _⟩ := hFRo2 i.toNat hiFL
    have hSidLt : (sh.faces[i.toNat]'hiFL).surfId < sh.surfs.length := by
      have := (hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i.toNat hiFL).1; omega
    have ⟨sk64, p0I, p1I, p2I, p3I, oriI, _, _, lsk, lp0, lp1, lp2, lp3, lori, _, _⟩ :=
      hSRo2 (sh.faces[i.toNat]'hiFL).surfId hSidLt
    have hFailP4 : Q (4#64, ()) mlP :=
      hQ 4#64 mlP (Or.inr (Or.inl rfl))
        (xf_pack_reframe hV56 hP56 hH56 hxiL0 hxvLen hxpLen hxhL0 (hBack2 xpWs mlP hmlP) hRoR).1
        (fun h => absurd h (by decide))
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlP lss2
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlP lsf2
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    apply vkPoly_ld_sep0 (by decide) hmlP lsid
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    have hSurfBase : ssPtr2 + BitVec.ofNat 64 (sh.faces[i.toNat]'hiFL).surfId * 64#64 =
        ssPtr2 + BitVec.ofNat 64 (64 * (sh.faces[i.toNat]'hiFL).surfId) := by
      rw [vkPoly_bv64_mul_stride ssPtr2 _ 64 (by decide), vkPoly_bv64_ofNat_toNat sid64]
    have lsk' : loadVal mR2 i64
        (ssPtr2 + BitVec.ofNat 64 (sh.faces[i.toNat]'hiFL).surfId * 64) =
        some (BitVec.ofNat 64 (sh.surfs[(sh.faces[i.toNat]'hiFL).surfId]'hSidLt).kind) := by
      change loadVal mR2 i64 (ssPtr2 + _ * 64#64) = _; rw [hSurfBase]; exact lsk
    apply vkPoly_ld_sep hmlP lsk'
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz; · (intro _; exact hFailP4)
    intro hcKind
    have hKind0 : (sh.surfs[(sh.faces[i.toNat]'hiFL).surfId]'hSidLt).kind = vkPolySurfPlane :=
      (vkPoly_bv64_nat_eq_iff sk64 (by decide)).mp (vkPoly_ne_false hcKind)
    have lp0' : loadVal mR2 i64
        (ssPtr2 + BitVec.ofNat 64 (sh.faces[i.toNat]'hiFL).surfId * 64 + 8) =
        some (BitVec.ofInt 64 (sh.surfs[(sh.faces[i.toNat]'hiFL).surfId]'hSidLt).p0) := by
      change loadVal mR2 i64 (ssPtr2 + _ * 64#64 + 8#64) = _; rw [hSurfBase]; exact lp0
    have lp1' : loadVal mR2 i64
        (ssPtr2 + BitVec.ofNat 64 (sh.faces[i.toNat]'hiFL).surfId * 64 + 16) =
        some (BitVec.ofInt 64 (sh.surfs[(sh.faces[i.toNat]'hiFL).surfId]'hSidLt).p1) := by
      change loadVal mR2 i64 (ssPtr2 + _ * 64#64 + 16#64) = _; rw [hSurfBase]; exact lp1
    have lp2' : loadVal mR2 i64
        (ssPtr2 + BitVec.ofNat 64 (sh.faces[i.toNat]'hiFL).surfId * 64 + 24) =
        some (BitVec.ofInt 64 (sh.surfs[(sh.faces[i.toNat]'hiFL).surfId]'hSidLt).p2) := by
      change loadVal mR2 i64 (ssPtr2 + _ * 64#64 + 24#64) = _; rw [hSurfBase]; exact lp2
    have lp3' : loadVal mR2 i64
        (ssPtr2 + BitVec.ofNat 64 (sh.faces[i.toNat]'hiFL).surfId * 64 + 32) =
        some (BitVec.ofInt 64 (sh.surfs[(sh.faces[i.toNat]'hiFL).surfId]'hSidLt).p3) := by
      change loadVal mR2 i64 (ssPtr2 + _ * 64#64 + 32#64) = _; rw [hSurfBase]; exact lp3
    have lori' : loadVal mR2 i64
        (ssPtr2 + BitVec.ofNat 64 (sh.faces[i.toNat]'hiFL).surfId * 64 + 40) =
        some (BitVec.ofInt 64 (sh.surfs[(sh.faces[i.toNat]'hiFL).surfId]'hSidLt).orient) := by
      change loadVal mR2 i64 (ssPtr2 + _ * 64#64 + 40#64) = _; rw [hSurfBase]; exact lori
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlP lp0'
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlP lp1'
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlP lp2'
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlP lp3'
    apply wp_join_group (ts := [i64, i64, i64, i64]) (P := fun _ ml' => ml' = mlP)
    · rintro _Jp ⟨pa, pb, pc, pd, ⟨⟩⟩ ml' rfl
      simp only [Blocks.get]
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have ⟨hO1, hm1⟩ := vkPoly_st0 i 8 pa (by decide) (by omega) hmlP
      have ⟨hO2, hm2⟩ := vkPoly_stOff i 8 1 pb (by decide) (by simp; omega) hm1
      have ⟨hO3, hm3⟩ := vkPoly_stOff i 8 2 pc (by decide) (by simp; omega) hm2
      have ⟨hO4, hm4⟩ := vkPoly_stOff i 8 3 pd (by decide) (by simp; omega) hm3
      have ⟨hO5, hm5⟩ := vkPoly_stOff i 8 4 1#64 (by decide) (by simp; omega) hm4
      have ⟨hO6, hm6⟩ := vkPoly_stOff i 8 5 0#64 (by decide) (by simp; omega) hm5
      have ⟨hO7, hm7⟩ := vkPoly_stOff i 8 6 i (by decide) (by simp; omega) hm6
      have ⟨hO8, hm8⟩ := vkPoly_stOff i 8 7 0#64 (by decide) (by simp; omega) hm7
      refine ⟨_, vkPoly_load_eq hmlP hXp2, hO1, _, vkPoly_load_eq hm1 hXp2, hO2,
        _, vkPoly_load_eq hm2 hXp2, hO3, _, vkPoly_load_eq hm3 hXp2, hO4,
        _, vkPoly_load_eq hm4 hXp2, hO5, _, vkPoly_load_eq hm5 hXp2, hO6,
        _, vkPoly_load_eq hm6 hXp2, hO7, _, vkPoly_load_eq hm7 hXp2, hO8, ?_⟩
      apply ihP (i + 1, ()) _ (xf_inc_dec hiLt (by omega))
      dsimp only
      have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
      refine ⟨xf_inc_le hiLt (by omega), _, by simp [hxpLen], hm8, fun k hk hlt1 => ?_⟩
      by_cases hlt : k < i.toNat
      · exact hPPrev k hk hlt
      · have hkEq : k = i.toNat := by omega
        subst hkEq; rw [vkPoly_getD_eq sh.surfs hSidLt]; exact hKind0
    · intro Jp hJp
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      refine ⟨_, vkPoly_load_eq hmlP lori', fun _ => hJp _ mlP rfl, fun _ => hJp _ mlP rfl⟩
  intro hcGe
  dsimp only [Arg.val] at hcGe
  have hiEqP : i.toNat = sh.hdr.nFaces := by
    have := vkPoly_ult_false hcGe; rw [vkPoly_bv64_ofNat_toNat hnf64] at this; omega
  have hFacesPlanar : ∀ k (hk : k < sh.faces.length),
      (sh.surfs.getD (sh.faces[k]'hk).surfId default).kind = vkPolySurfPlane :=
    fun k hk => hPPrev k hk (by omega)
  -- Loop 3 (`i < nh`): copy half-edges & assign undirected edge IDs
  obtain ⟨mR3, hmH1, hXh3, hRo3, hBack3⟩ :=
    (xf_pack_reframe hV56 hP56 hH56 hxiL0 hxvLen hxpLen hxhL0 (hBack2 xpWs mlP hmlP) hRoR).2.2.2.1
  rcases hRo3 with ⟨_, _, _, slPtr3, shPtr3, _, _, _, _, _, _, _, _, _, _, _, _, lsl3, _, lsh3, _,
    _, _, _, _, _, _, _, _, hLRo3, hHRo3⟩
  clear ihP hiLeP hPPrev hmlP hmP1 hXp2 hBack2 hSRo2 hFRo2 lss2 lsf2
  floop_inv
    (inv := fun (i, _ne, ()) ml =>
      i.toNat ≤ sh.hdr.nHes ∧
      ∃ xhWs : List (BitVec 64), xhWs.length = 8 * hCap ∧ (array64 xhPtr xhWs ⋆ Eq mR3) ml)
    (μ := fun (i, _, ()) => sh.hdr.nHes - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, xhWs0, hxhL0, hmH1⟩
  rename_i mlH ihH hiLeH xhWs hxhLen hmlH
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hiLt : i.toNat < sh.hdr.nHes := by
      have := vkPoly_ult_true hcLt; rw [vkPoly_bv64_ofNat_toNat hnh64] at this; exact this
    have hiHL : i.toNat < sh.hes.length := by omega
    have ⟨v064, v164, tw64, nx64, pv64, lid64, lv0, lv1, ltw, lnx, lpv, llid⟩ :=
      hHRo3 i.toNat hiHL
    have hHeWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i.toNat hiHL
    have hTwLt : (sh.hes[i.toNat]'hiHL).twin < sh.hdr.nHes := hHeWf.2.2.2.2.1
    have hLidLt : (sh.hes[i.toNat]'hiHL).loopId < sh.loops.length := by
      have := hHeWf.2.2.2.1; omega
    have ⟨fid64, _, _, _, lfid, _, _, _⟩ := hLRo3 (sh.hes[i.toNat]'hiHL).loopId hLidLt
    have lfid' : loadVal mR3 i64
        (slPtr3 + BitVec.ofNat 64 (sh.hes[i.toNat]'hiHL).loopId * 32) =
        some (BitVec.ofNat 64 (sh.loops[(sh.hes[i.toNat]'hiHL).loopId]'hLidLt).faceId) := by
      change loadVal mR3 i64 (slPtr3 + _ * 32#64) = _
      rw [vkPoly_bv64_mul_stride slPtr3 _ 32 (by decide), vkPoly_bv64_ofNat_toNat lid64]
      exact lfid
    have ⟨hO1, hm1⟩ := vkPoly_st0 i 8 (BitVec.ofNat 64 (sh.hes[i.toNat]'hiHL).v0)
      (by decide) (by omega) hmlH
    have ⟨hO2, hm2⟩ := vkPoly_stOff i 8 1 (BitVec.ofNat 64 (sh.hes[i.toNat]'hiHL).v1)
      (by decide) (by simp; omega) hm1
    have ⟨hO3, hm3⟩ := vkPoly_stOff i 8 2 (BitVec.ofNat 64 (sh.hes[i.toNat]'hiHL).twin)
      (by decide) (by simp; omega) hm2
    have ⟨hO4, hm4⟩ := vkPoly_stOff i 8 3 (BitVec.ofNat 64 (sh.hes[i.toNat]'hiHL).next)
      (by decide) (by simp; omega) hm3
    have ⟨hO5, hm5⟩ := vkPoly_stOff i 8 4 (BitVec.ofNat 64 (sh.hes[i.toNat]'hiHL).prev)
      (by decide) (by simp; omega) hm4
    have ⟨hO6, hm6⟩ := vkPoly_stOff i 8 5
      (BitVec.ofNat 64 (sh.loops[(sh.hes[i.toNat]'hiHL).loopId]'hLidLt).faceId)
      (by decide) (by simp; omega) hm5
    have ⟨hO7, hm7⟩ := vkPoly_stOff i 8 7 0#64 (by decide) (by simp; omega) hm6
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlH lsh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only; apply xf_add_vi; dsimp only
    apply vkPoly_ld_sep_off (by decide) hmlH ltw
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlH hXh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlH lsh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    apply vkPoly_ld_sep0 (by decide) hmlH lv0; apply vkPoly_wp_st hO1
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hm1 hXh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hm1 lsh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only; apply xf_add_vi; dsimp only
    apply vkPoly_ld_sep_off (by decide) hm1 lv1
    apply xf_add_vi; dsimp only; apply vkPoly_wp_st hO2
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hm2 hXh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only; apply xf_add_vi; dsimp only
    apply vkPoly_wp_st hO3
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hm3 hXh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hm3 lsh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only; apply xf_add_vi; dsimp only
    apply vkPoly_ld_sep_off (by decide) hm3 lnx
    apply xf_add_vi; dsimp only; apply vkPoly_wp_st hO4
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hm4 hXh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hm4 lsh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only; apply xf_add_vi; dsimp only
    apply vkPoly_ld_sep_off (by decide) hm4 lpv
    apply xf_add_vi; dsimp only; apply vkPoly_wp_st hO5
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hm5 hXh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hm5 lsl3
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hm5 lsh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only; apply xf_add_vi; dsimp only
    apply vkPoly_ld_sep_off (by decide) hm5 llid
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    apply vkPoly_ld_sep hm5 lfid'
    apply xf_add_vi; dsimp only; apply vkPoly_wp_st hO6
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hm6 hXh3
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only; apply xf_add_vi; dsimp only
    apply vkPoly_wp_st hO7
    apply wp_join_group (ts := [i64])
      (P := fun _ ml' => ∃ xhWs', xhWs'.length = 8 * hCap ∧ (array64 xhPtr xhWs' ⋆ Eq mR3) ml')
    · rintro _Jne ⟨ne', ⟨⟩⟩ ml' ⟨xhWs', hxhL', hml'⟩
      simp only [Blocks.get]
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply ihH (i + 1, ne', ()) ml' (xf_inc_dec hiLt (by omega))
      dsimp only; exact ⟨xf_inc_le hiLt (by omega), xhWs', hxhL', hml'⟩
    · intro Jne hJne
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      constructor
      · intro _
        have ⟨hO8, hm8⟩ := vkPoly_stOff i 8 6 _ne (by decide) (by simp; omega) hm7
        have ⟨hO9, hm9⟩ := vkPoly_stOff (BitVec.ofNat 64 (sh.hes[i.toNat]'hiHL).twin) 8 6 _ne
          (by decide) (by simp [vkPoly_bv64_ofNat_toNat tw64]; omega) hm8
        exact ⟨_, vkPoly_load_eq hm7 hXh3, hO8, _, vkPoly_load_eq hm8 hXh3, hO9,
          hJne _ _ ⟨_, by simp [hxhLen], hm9⟩⟩
      · intro _; exact hJne _ _ ⟨_, by simp [hxhLen], hm7⟩
  intro hcGe
  -- Write `xin` (8 words) and return `BREP_OK`
  obtain ⟨mR4, hmXi0, hXv4, hXp4, hXh4, hPackDone⟩ :=
    (xf_pack_reframe hV56 hP56 hH56 hxiL0 hxvLen hxpLen hxhLen
      (hBack3 xhWs mlH hmlH) hRoR).2.2.2.2
  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  have ⟨hX0, hmX1⟩ := vkPoly_stBase xvPtr (by omega) hmXi0
  have ⟨hX1, hmX2⟩ := vkPoly_stIdx 1 (BitVec.ofNat 64 sh.hdr.nVerts) (by simp; omega) hmX1
  have ⟨hX2, hmX3⟩ := vkPoly_stIdx 2 xpPtr (by simp; omega) hmX2
  have ⟨hX3, hmX4⟩ := vkPoly_stIdx 3 (BitVec.ofNat 64 sh.hdr.nFaces) (by simp; omega) hmX3
  have ⟨hX4, hmX5⟩ := vkPoly_stIdx 4 xhPtr (by simp; omega) hmX4
  have ⟨hX5, hmX6⟩ := vkPoly_stIdx 5 (BitVec.ofNat 64 sh.hdr.nHes) (by simp; omega) hmX5
  have ⟨hX6, hmX7⟩ := vkPoly_stIdx 6 _ne (by simp; omega) hmX6
  have ⟨hX7, hmX8⟩ := vkPoly_stIdx 7 0#64 (by simp; omega) hmX7
  exact ⟨_, vkPoly_load_eq hmXi0 hXv4, hX0, hX1,
    _, vkPoly_load_eq hmX2 hXp4, hX2, hX3,
    _, vkPoly_load_eq hmX4 hXh4, hX4, hX5, hX6, hX7,
    hQ 1#64 _ (Or.inl rfl) (hPackDone _ _ (by simp only [List.length_set, hxiL0]) hmX8)
      (fun _ => ⟨hShWf, hVertsGrid, hFacesPlanar⟩)⟩

/-! ## 3. `18`: `brep_vk_xform_copy_vp_wp` -/

private theorem xf_vp_reframe {outBufsPtr xoutPtr vPtr sPtr fPtr lPtr hPtr : BitVec 64}
    {onv xnf xnh : Nat} {caps : VkPolyCaps} {vWs sWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 vPtr vWs ⋆ array64 sPtr sWs ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkPolyXformOutRoAt xoutPtr onv xnf xnh mR) :
    (∃ mR, (array64 vPtr vWs ⋆ Eq mR) m ∧
      loadVal mR i64 outBufsPtr = some vPtr ∧
      VkPolyXformOutRoAt xoutPtr onv xnf xnh mR ∧
      ∀ vWs' m', (array64 vPtr vWs' ⋆ Eq mR) m' →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 vPtr vWs' ⋆ array64 sPtr sWs ⋆ R) m') ∧
    (∃ mR, (array64 sPtr sWs ⋆ Eq mR) m ∧
      loadVal mR i64 (outBufsPtr + 16#64) = some sPtr ∧
      VkPolyXformOutRoAt xoutPtr onv xnf xnh mR ∧
      ∀ sWs' m', (array64 sPtr sWs' ⋆ Eq mR) m' →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 vPtr vWs ⋆ array64 sPtr sWs' ⋆ R) m') := by
  let ob := array64 outBufsPtr
    [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
    , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
    , hPtr, BitVec.ofNat 64 caps.heCap ]
  refine ⟨?_, ?_⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 vPtr vWs ⋆ (ob ⋆ array64 sPtr sWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((ob ⋆ array64 sPtr sWs) ⋆ R) mR)
    have hob : (ob ⋆ (array64 sPtr sWs ⋆ R)) mR := by fperm hR
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by simpa [BitVec.add_zero] using vkPoly_array64_load hob (idx := 0) (by simp),
      vkPoly_xformOut_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0),
      fun _ _ h' => by have := vkPoly_sep_eq_weaken hR h'; fperm this⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 sPtr sWs ⋆ (ob ⋆ array64 vPtr vWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((ob ⋆ array64 vPtr vWs) ⋆ R) mR)
    have hob : (ob ⋆ (array64 vPtr vWs ⋆ R)) mR := by fperm hR
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by simpa using vkPoly_array64_load hob (idx := 2) (by simp),
      vkPoly_xformOut_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0),
      fun _ _ h' => by have := vkPoly_sep_eq_weaken hR h'; fperm this⟩

public theorem brep_vk_xform_copy_vp_wp (Γ : Env)
    (hGcd : Γ.Has "brep_vk_gcd_u64" brepVkGcdU64Spec) :
    ∀ xs m Q X, brepVkXformCopyVpSpec xs m Q X →
      Func.wp Γ brep_vk_xform_copy_vp.body xs m Q X := by
  dsimp only [brep_vk_xform_copy_vp]
  rintro ⟨xoutPtr, outBufsPtr, onvBv, xnfBv, outShBv, ⟨⟩⟩ m Q X
    ⟨xnh, vPtr, sPtr, fPtr, lPtr, hPtr, caps, vWs0, sWs0, R,
     honvCap, hxnfCap, hVC, hSC, hFC, hLC, hHC, hvL0, hsL0, hm0, hRoR, hQ⟩
  obtain ⟨mR1, hmV1, hOutV1, hRo1, hBack1⟩ := (xf_vp_reframe hm0 hRoR).1
  rcases hRo1 with ⟨xvPtr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    lxvPtr, _, _, _, _, _, _, _, _, hXvRo, _, _⟩
  clear hm0
  dsimp only [Func.wp, brep_vk_xform_copy_vp_body]
  -- Loop 1 (`i < onv`): GCD-reduce and copy vertices
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ onvBv.toNat ∧
      ∃ vWs : List (BitVec 64), vWs.length = 4 * caps.vCap ∧ (array64 vPtr vWs ⋆ Eq mR1) ml)
    (μ := fun (i, ()) => onvBv.toNat - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, vWs0, hvL0, hmV1⟩
  rename_i mlV ihV hiLeV vWs hvLen hmlV
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hiLt : i.toNat < onvBv.toNat := vkPoly_ult_true hcLt
    have ⟨vx, lvx⟩ := xf_ld_xout_w0 (i := i) (stride := 4) (by decide) (by omega) hmlV hXvRo
    have ⟨vy, lvy⟩ := xf_ld_xout_woff (i := i) (stride := 4) (off := 1) (by decide)
      (by omega) hmlV hXvRo
    have ⟨vz, lvz⟩ := xf_ld_xout_woff (i := i) (stride := 4) (off := 2) (by decide)
      (by omega) hmlV hXvRo
    have ⟨vw, lvw⟩ := xf_ld_xout_woff (i := i) (stride := 4) (off := 3) (by decide)
      (by omega) hmlV hXvRo
    have hFailV6 : Q (6#64, ()) mlV :=
      hQ 6#64 vWs sWs0 mlV (Or.inr rfl) hvLen hsL0 (hBack1 vWs mlV hmlV)
    apply vkPoly_ld_sep hmlV lxvPtr; apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    apply vkPoly_wp_load64 lvx
    apply vkPoly_ld_sep hmlV lxvPtr; apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 lvy
    apply vkPoly_ld_sep hmlV lxvPtr; apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 lvz
    apply vkPoly_ld_sep hmlV lxvPtr; apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only
    apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 lvw
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz; · (intro _; exact hFailV6)
    intro _
    -- 3 `abs` join groups (`ax`, `ay`, `az`)
    apply wp_join_group (ts := [i64]) (P := fun _ ml' => mlV = ml')
    · rintro _Jax ⟨ax, ⟨⟩⟩ ml' rfl
      simp only [Blocks.get]
      apply wp_join_group (ts := [i64]) (P := fun _ ml' => mlV = ml')
      · rintro _Jay ⟨ay, ⟨⟩⟩ ml' rfl
        simp only [Blocks.get]
        apply wp_join_group (ts := [i64]) (P := fun _ ml' => mlV = ml')
        · rintro _Jaz ⟨az, ⟨⟩⟩ ml' rfl
          simp only [Blocks.get]
          -- 3 `brep_vk_gcd_u64` calls
          apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
          apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
          apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
          apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64])
            (P := fun _ ml' => mlV = ml')
          · rintro _Jg ⟨vx', vy', vz', vw', _, _, _, ⟨⟩⟩ ml' rfl
            simp only [Blocks.get]
            dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            have ⟨hO1, hm1⟩ := vkPoly_st0 i 4 vx' (by decide) (by omega) hmlV
            have ⟨hO2, hm2⟩ := vkPoly_stOff i 4 1 vy' (by decide) (by simp; omega) hm1
            have ⟨hO3, hm3⟩ := vkPoly_stOff i 4 2 vz' (by decide) (by simp; omega) hm2
            have ⟨hO4, hm4⟩ := vkPoly_stOff i 4 3 vw' (by decide) (by simp; omega) hm3
            refine ⟨_, vkPoly_load_eq hmlV hOutV1, hO1, _, vkPoly_load_eq hm1 hOutV1, hO2,
              _, vkPoly_load_eq hm2 hOutV1, hO3, _, vkPoly_load_eq hm3 hOutV1, hO4, ?_⟩
            apply ihV (i + 1, ()) _ (xf_inc_dec hiLt (by omega))
            exact ⟨xf_inc_le hiLt (by omega), _, by simp [hvLen], hm4⟩
          · intro Jg hJg
            dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            constructor
            · intro hcGt1
              have hgt := vkPoly_ugt_true hcGt1
              have hgNe0 : BitVec.ofNat 64 (vkPolyGcdNat
                  (BitVec.ofNat 64 (vkPolyGcdNat ax.toNat ay.toNat)).toNat
                  (BitVec.ofNat 64 (vkPolyGcdNat az.toNat vw.toNat)).toNat) ≠ 0#64 := fun hz => by
                rw [hz] at hgt; simp at hgt
              refine ⟨hgNe0, hgNe0, hgNe0, hgNe0, ?_⟩
              intro Js1 ⟨hJs1, _⟩; constructor <;>
                (intro _; apply hJs1 _ mlV;
                 dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val];
                 intro Js2 ⟨hJs2, _⟩; constructor <;>
                  (intro _; apply hJs2 _ mlV;
                   dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val];
                   intro Js3 ⟨hJs3, _⟩; constructor <;>
                    (intro _; apply hJs3 _ mlV; exact hJg _ mlV rfl)))
            · intro _; exact hJg _ mlV rfl
        · intro Jaz hJaz
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          exact ⟨fun _ => hJaz _ mlV rfl, fun _ => hJaz _ mlV rfl⟩
      · intro Jay hJay
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        exact ⟨fun _ => hJay _ mlV rfl, fun _ => hJay _ mlV rfl⟩
    · intro Jax hJax
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      exact ⟨fun _ => hJax _ mlV rfl, fun _ => hJax _ mlV rfl⟩
  intro hcGe
  -- Reframe to Loop 2 (`i < xnf`)
  obtain ⟨mR2, hmS1, hOutS2, hRo2, hBack2⟩ := (xf_vp_reframe (hBack1 vWs mlV hmlV) hRoR).2
  rcases hRo2 with ⟨_, xpPtr2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, lxpPtr2, _, _, _, _, _, _, hXpRo2, _⟩
  clear ihV hiLeV hmlV hmV1 hOutV1 hBack1 hXvRo lxvPtr
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ xnfBv.toNat ∧
      ∃ sWs : List (BitVec 64), sWs.length = 8 * caps.sCap ∧ (array64 sPtr sWs ⋆ Eq mR2) ml)
    (μ := fun (i, ()) => xnfBv.toNat - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, sWs0, hsL0, hmS1⟩
  rename_i mlS ihS hiLeS sWs hsLen hmlS
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hiLt : i.toNat < xnfBv.toNat := vkPoly_ult_true hcLt
    have ⟨pa, lpa⟩ := xf_ld_xout_w0 (i := i) (stride := 8) (by decide) (by omega) hmlS hXpRo2
    have ⟨pb, lpb⟩ := xf_ld_xout_woff (i := i) (stride := 8) (off := 1) (by decide)
      (by omega) hmlS hXpRo2
    have ⟨pc, lpc⟩ := xf_ld_xout_woff (i := i) (stride := 8) (off := 2) (by decide)
      (by omega) hmlS hXpRo2
    have ⟨pd, lpd⟩ := xf_ld_xout_woff (i := i) (stride := 8) (off := 3) (by decide)
      (by omega) hmlS hXpRo2
    have ⟨sc, lsc⟩ := xf_ld_xout_woff (i := i) (stride := 8) (off := 4) (by decide)
      (by omega) hmlS hXpRo2
    have ⟨iid, liid⟩ := xf_ld_xout_woff (i := i) (stride := 8) (off := 5) (by decide)
      (by omega) hmlS hXpRo2
    have ⟨sfid, lsfid⟩ := xf_ld_xout_woff (i := i) (stride := 8) (off := 6) (by decide)
      (by omega) hmlS hXpRo2
    have hFailS6 : Q (6#64, ()) mlS :=
      hQ 6#64 vWs sWs mlS (Or.inr rfl) hvLen hsLen (hBack2 sWs mlS hmlS)
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlS lxpPtr2
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only; apply xf_add_vi; dsimp only
    apply vkPoly_wp_load64 lsc
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz; · (intro _; exact hFailS6)
    intro _
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz; · (intro _; exact hFailS6)
    intro _
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlS lxpPtr2
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only; apply vkPoly_wp_load64 lpa
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlS lxpPtr2
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only; apply xf_add_vi; dsimp only
    apply vkPoly_wp_load64 lpb
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlS lxpPtr2
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only; apply xf_add_vi; dsimp only
    apply vkPoly_wp_load64 lpc
    apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmlS lxpPtr2
    apply xf_mul_vi; dsimp only; apply xf_add_vv; dsimp only; apply xf_add_vi; dsimp only
    apply vkPoly_wp_load64 lpd
    apply xf_add_vi; dsimp only
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz; · (intro _; exact hFailS6)
    intro _
    apply xf_add_vi; dsimp only
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz; · (intro _; exact hFailS6)
    intro _
    apply xf_add_vi; dsimp only
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz; · (intro _; exact hFailS6)
    intro _
    apply xf_mul_vv; dsimp only; apply xf_mul_vv; dsimp only; apply xf_mul_vv; dsimp only
    -- 4 `abs` join groups (`aa`, `ab`, `ac`, `ad`)
    apply wp_join_group (ts := [i64]) (P := fun _ ml' => mlS = ml')
    · rintro _Jaa ⟨aa, ⟨⟩⟩ ml' rfl
      simp only [Blocks.get]
      apply wp_join_group (ts := [i64]) (P := fun _ ml' => mlS = ml')
      · rintro _Jab ⟨ab, ⟨⟩⟩ ml' rfl
        simp only [Blocks.get]
        apply wp_join_group (ts := [i64]) (P := fun _ ml' => mlS = ml')
        · rintro _Jac ⟨ac, ⟨⟩⟩ ml' rfl
          simp only [Blocks.get]
          apply wp_join_group (ts := [i64]) (P := fun _ ml' => mlS = ml')
          · rintro _Jad ⟨ad, ⟨⟩⟩ ml' rfl
            simp only [Blocks.get]
            apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
            apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
            apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
            apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i64])
              (P := fun _ ml' => mlS = ml')
            · rintro _Jg ⟨pa', pb', pc', pd', _, _, _, _, ⟨⟩⟩ ml' rfl
              simp only [Blocks.get]
              apply wp_join_group (ts := [i64]) (P := fun _ ml' => mlS = ml')
              · rintro _Jsh ⟨shTag, ⟨⟩⟩ ml' rfl
                simp only [Blocks.get]
                dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                have ⟨hO1, hm1⟩ := vkPoly_st0 i 8 0#64 (by decide) (by omega) hmlS
                have ⟨hO2, hm2⟩ := vkPoly_stOff i 8 1 pa' (by decide) (by simp; omega) hm1
                have ⟨hO3, hm3⟩ := vkPoly_stOff i 8 2 pb' (by decide) (by simp; omega) hm2
                have ⟨hO4, hm4⟩ := vkPoly_stOff i 8 3 pc' (by decide) (by simp; omega) hm3
                have ⟨hO5, hm5⟩ := vkPoly_stOff i 8 4 pd' (by decide) (by simp; omega) hm4
                have ⟨hO6, hm6⟩ := vkPoly_stOff i 8 5 1#64 (by decide) (by simp; omega) hm5
                have ⟨hO7, hm7⟩ := vkPoly_stOff i 8 6 shTag (by decide) (by simp; omega) hm6
                have ⟨wSfid, lsfid7⟩ := xf_ld_xout_woff (i := i) (stride := 8) (off := 6)
                  (by decide) (by omega) hm7 hXpRo2
                have ⟨hO8, hm8⟩ := vkPoly_stOff i 8 7 wSfid (by decide) (by simp; omega) hm7
                refine ⟨_, vkPoly_load_eq hmlS hOutS2, hO1, _, vkPoly_load_eq hm1 hOutS2, hO2,
                  _, vkPoly_load_eq hm2 hOutS2, hO3, _, vkPoly_load_eq hm3 hOutS2, hO4,
                  _, vkPoly_load_eq hm4 hOutS2, hO5, _, vkPoly_load_eq hm5 hOutS2, hO6,
                  _, vkPoly_load_eq hm6 hOutS2, hO7,
                  _, vkPoly_load_eq hm7 hOutS2, _, vkPoly_load_eq hm7 lxpPtr2,
                  _, lsfid7, hO8, ?_⟩
                apply ihS (i + 1, ()) _ (xf_inc_dec hiLt (by omega))
                exact ⟨xf_inc_le hiLt (by omega), _, by simp [hsLen], hm8⟩
              · intro Jsh hJsh
                dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                exact ⟨fun _ => ⟨_, vkPoly_load_eq hmlS lxpPtr2, _, liid, hJsh _ mlS rfl⟩,
                  fun _ => hJsh _ mlS rfl⟩
            · intro Jg hJg
              dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              constructor
              · intro hcGt1
                have hgt := vkPoly_ugt_true hcGt1
                have hgNe0 : BitVec.ofNat 64 (vkPolyGcdNat
                    (BitVec.ofNat 64 (vkPolyGcdNat aa.toNat ab.toNat)).toNat
                    (BitVec.ofNat 64 (vkPolyGcdNat ac.toNat ad.toNat)).toNat) ≠ 0#64 := fun hz => by
                  rw [hz] at hgt; simp at hgt
                refine ⟨hgNe0, hgNe0, hgNe0, hgNe0, ?_⟩
                intro Js1 ⟨hJs1, _⟩; constructor <;>
                  (intro _; apply hJs1 _ mlS;
                   dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val];
                   intro Js2 ⟨hJs2, _⟩; constructor <;>
                    (intro _; apply hJs2 _ mlS;
                     dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val];
                     intro Js3 ⟨hJs3, _⟩; constructor <;>
                      (intro _; apply hJs3 _ mlS;
                       dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val];
                       intro Js4 ⟨hJs4, _⟩; constructor <;>
                        (intro _; apply hJs4 _ mlS; exact hJg _ mlS rfl))))
              · intro _; exact hJg _ mlS rfl
          · intro Jad hJad
            dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            exact ⟨fun _ => hJad _ mlS rfl, fun _ => hJad _ mlS rfl⟩
        · intro Jac hJac
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          exact ⟨fun _ => hJac _ mlS rfl, fun _ => hJac _ mlS rfl⟩
      · intro Jab hJab
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        exact ⟨fun _ => hJab _ mlS rfl, fun _ => hJab _ mlS rfl⟩
    · intro Jaa hJaa
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      exact ⟨fun _ => hJaa _ mlS rfl, fun _ => hJaa _ mlS rfl⟩
  intro _
  exact hQ 1#64 vWs sWs mlS (Or.inl rfl) hvLen hsLen (hBack2 sWs mlS hmlS)

/-! ## 4. `19`: `brep_vk_xform_copy_topo_wp` -/

private theorem xf_topo_reframe {outBufsPtr xoutPtr tplHdrPtr tplBufsPtr
    vPtr sPtr fPtr lPtr hPtr : BitVec 64}
    {xnv xnf xnh : Nat} {tpl : VkPolyShellModel} {tplCaps caps : VkPolyCaps}
    {fWs lWs heWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R) m)
    (hRoR : ∀ mR, R mR →
      VkPolyXformOutRoAt xoutPtr xnv xnf xnh mR ∧
      VkPolyShellRoAt tplHdrPtr tplBufsPtr tpl tplCaps mR) :
    (VkPolyShellRoAt tplHdrPtr tplBufsPtr tpl tplCaps m) ∧
    (∃ mR, (array64 fPtr fWs ⋆ Eq mR) m ∧
      loadVal mR i64 (outBufsPtr + 32#64) = some fPtr ∧
      VkPolyShellRoAt tplHdrPtr tplBufsPtr tpl tplCaps mR ∧
      ∀ fWs' m', (array64 fPtr fWs' ⋆ Eq mR) m' →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 fPtr fWs' ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R) m') ∧
    (∃ mR, (array64 lPtr lWs ⋆ Eq mR) m ∧
      loadVal mR i64 (outBufsPtr + 48#64) = some lPtr ∧
      VkPolyShellRoAt tplHdrPtr tplBufsPtr tpl tplCaps mR ∧
      ∀ lWs' m', (array64 lPtr lWs' ⋆ Eq mR) m' →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 fPtr fWs ⋆ array64 lPtr lWs' ⋆ array64 hPtr heWs ⋆ R) m') ∧
    (∃ mR, (array64 hPtr heWs ⋆ Eq mR) m ∧
      loadVal mR i64 (outBufsPtr + 64#64) = some hPtr ∧
      VkPolyXformOutRoAt xoutPtr xnv xnf xnh mR ∧
      VkPolyShellRoAt tplHdrPtr tplBufsPtr tpl tplCaps mR ∧
      ∀ heWs' m', (array64 hPtr heWs' ⋆ Eq mR) m' →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs' ⋆ R) m') := by
  let ob := array64 outBufsPtr
    [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
    , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
    , hPtr, BitVec.ofNat 64 caps.heCap ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨mB, mR0, hu, hdj, hB, hRm0⟩ := sep_iff.mp (by fperm hm :
      ((ob ⋆ array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R) m)
    exact vkPoly_shellRo_frame (sep_iff.mpr ⟨mB, mR0, hu, hdj, hB, rfl⟩) (hRoR mR0 hRm0).2
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 fPtr fWs ⋆ (ob ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((ob ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R) mR)
    have hob : (ob ⋆ (array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R)) mR := by fperm hR
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by simpa using vkPoly_array64_load hob (idx := 4) (by simp),
      vkPoly_shellRo_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0).2,
      fun _ _ h' => by have := vkPoly_sep_eq_weaken hR h'; fperm this⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 lPtr lWs ⋆ (ob ⋆ array64 fPtr fWs ⋆ array64 hPtr heWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((ob ⋆ array64 fPtr fWs ⋆ array64 hPtr heWs) ⋆ R) mR)
    have hob : (ob ⋆ (array64 fPtr fWs ⋆ array64 hPtr heWs ⋆ R)) mR := by fperm hR
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by simpa using vkPoly_array64_load hob (idx := 6) (by simp),
      vkPoly_shellRo_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0).2,
      fun _ _ h' => by have := vkPoly_sep_eq_weaken hR h'; fperm this⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 hPtr heWs ⋆ (ob ⋆ array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((ob ⋆ array64 fPtr fWs ⋆ array64 lPtr lWs) ⋆ R) mR)
    have hob : (ob ⋆ (array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ R)) mR := by fperm hR
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by simpa using vkPoly_array64_load hob (idx := 8) (by simp),
      vkPoly_xformOut_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0).1,
      vkPoly_shellRo_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0).2,
      fun _ _ h' => by have := vkPoly_sep_eq_weaken hR h'; fperm this⟩

private theorem xf_copy_idx_lt {cp nc t k cap : Nat}
    (hcp : cp < nc) (hk : k < t) (hCap : nc * t ≤ cap) :
    cp * t + k < cap := by
  have h1 : (cp + 1) * t ≤ nc * t := Nat.mul_le_mul_right t (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

public theorem brep_vk_xform_copy_topo_wp (Γ : Env) :
    ∀ xs m Q X, brepVkXformCopyTopoSpec xs m Q X →
      Func.wp Γ brep_vk_xform_copy_topo.body xs m Q X := by
  dsimp only [brep_vk_xform_copy_topo]
  rintro ⟨xoutPtr, tplHdrPtr, tplBufsPtr, outBufsPtr, ncBv, ⟨⟩⟩ m Q X
    ⟨xnv, tpl, tplCaps, caps, vPtr, sPtr, fPtr, lPtr, hPtr, fWs0, lWs0, heWs0, R,
     hTplWf, hFCap, hLCap, hHeCap, hVC, hSC, hFC, hLC, hHC, hfL0, hlL0, hheL0, hm0, hRoR, hQ⟩
  have hnfLen : tpl.faces.length = tpl.hdr.nFaces := hTplWf.2.2.1
  have hnlLen : tpl.loops.length = tpl.hdr.nLoops := hTplWf.2.2.2.1
  have hnhLen : tpl.hes.length = tpl.hdr.nHes := hTplWf.2.2.2.2.1
  have hnf64 : tpl.hdr.nFaces < 2 ^ 64 := by
    have := hTplWf.2.2.2.2.2.2.2.2.2.2.1; unfold vkPolyMaxCount at this; omega
  have hnl64 : tpl.hdr.nLoops < 2 ^ 64 := by
    have := hTplWf.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkPolyMaxCount at this; omega
  have hnh64 : tpl.hdr.nHes < 2 ^ 64 := by
    have := hTplWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkPolyMaxHes at this; omega
  have hTplRoM := (xf_topo_reframe hm0 hRoR).1
  rcases hTplRoM with ⟨_, _, _, _, _, hHdrRo, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩
  rcases hHdrRo with ⟨_, _, _, _, _, _, _, _, _, _, ltnf, ltnl, ltnh, _, _, _⟩
  dsimp only [Func.wp, brep_vk_xform_copy_topo_body]
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 ltnf
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 ltnl
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 ltnh
  clear ltnf ltnl ltnh
  floop_inv
    (inv := fun (cp, ()) ml =>
      cp.toNat ≤ ncBv.toNat ∧
      ∃ (fWs lWs heWs : List (BitVec 64)),
        fWs.length = 4 * caps.fCap ∧ lWs.length = 4 * caps.lCap ∧ heWs.length = 6 * caps.heCap ∧
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R) ml)
    (μ := fun (cp, ()) => ncBv.toNat - cp.toNat)
  · fjump; exact ⟨Nat.zero_le _, fWs0, lWs0, heWs0, hfL0, hlL0, hheL0, hm0⟩
  rename_i mlC ihC hcpLe fWs lWs heWs hfL hlL hheL hmlC
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hcpLt : cp.toNat < ncBv.toNat := vkPoly_ult_true hcLt
    apply xf_mul_vv; dsimp only; apply xf_mul_vv; dsimp only; apply xf_mul_vv; dsimp only
    have hfOffN : (cp * BitVec.ofNat 64 tpl.hdr.nFaces).toNat = cp.toNat * tpl.hdr.nFaces := by
      have hB : cp.toNat * tpl.hdr.nFaces < caps.fCap := by
        simpa using xf_copy_idx_lt hcpLt (k := 0)
          (by have := hTplWf.2.2.2.2.2.2.2.2.2.1; omega) hFCap
      rw [vkPoly_bv64_mul_toNat (by rw [vkPoly_bv64_ofNat_toNat hnf64]; omega),
        vkPoly_bv64_ofNat_toNat hnf64]
    have hlOffN : (cp * BitVec.ofNat 64 tpl.hdr.nLoops).toNat = cp.toNat * tpl.hdr.nLoops := by
      have hB : cp.toNat * tpl.hdr.nLoops < caps.lCap := by
        simpa using xf_copy_idx_lt hcpLt (k := 0)
          (by have := hTplWf.2.2.2.2.2.2.2.2.2.2.2.1; omega) hLCap
      rw [vkPoly_bv64_mul_toNat (by rw [vkPoly_bv64_ofNat_toNat hnl64]; omega),
        vkPoly_bv64_ofNat_toNat hnl64]
    have hhOffN : (cp * BitVec.ofNat 64 tpl.hdr.nHes).toNat = cp.toNat * tpl.hdr.nHes := by
      have hB : cp.toNat * tpl.hdr.nHes < caps.heCap := by
        simpa using xf_copy_idx_lt hcpLt (k := 0)
          (by have := hTplWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega) hHeCap
      rw [vkPoly_bv64_mul_toNat (by rw [vkPoly_bv64_ofNat_toNat hnh64]; omega),
        vkPoly_bv64_ofNat_toNat hnh64]
    -- Inner loop 1 (`f < tnf`)
    obtain ⟨mR1, hmF1, hOutF1, hRo1, hBack1⟩ := (xf_topo_reframe hmlC hRoR).2.1
    rcases hRo1 with ⟨_, _, tfPtr1, _, _, _, _, _, _, _, _, _, _, _, _, ltf1, _, _, _, _, _,
      _, _, _, _, _, _, _, hFRo1, _, _⟩
    floop_inv
      (inv := fun (f, ()) ml =>
        f.toNat ≤ tpl.hdr.nFaces ∧
        ∃ fWs' : List (BitVec 64), fWs'.length = 4 * caps.fCap ∧ (array64 fPtr fWs' ⋆ Eq mR1) ml)
      (μ := fun (f, ()) => tpl.hdr.nFaces - f.toNat)
    · fjump; exact ⟨Nat.zero_le _, fWs, hfL, hmF1⟩
    rename_i mlF ihF hfLe fWs' hfL' hmlF
    constructor
    · intro hcFLt
      dsimp only [Arg.val] at hcFLt
      have hfLt : f.toNat < tpl.hdr.nFaces := by
        have := vkPoly_ult_true hcFLt; rw [vkPoly_bv64_ofNat_toNat hnf64] at this; exact this
      have hfIdxLt : cp.toNat * tpl.hdr.nFaces + f.toNat < caps.fCap :=
        xf_copy_idx_lt hcpLt hfLt hFCap
      have hFiN : (cp * BitVec.ofNat 64 tpl.hdr.nFaces + f).toNat =
          cp.toNat * tpl.hdr.nFaces + f.toNat := by
        rw [vkPoly_bv64_add_toNat (by rw [hfOffN]; omega), hfOffN]
      have ⟨_, fl64, nl64, tg64, _, lfl, lnl, ltg⟩ := hFRo1 f.toNat (by omega)
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have ⟨hO1, hm1⟩ := vkPoly_st0 (cp * BitVec.ofNat 64 tpl.hdr.nFaces + f) 4
        (cp * BitVec.ofNat 64 tpl.hdr.nFaces + f) (by decide) (by omega) hmlF
      have ⟨hO2, hm2⟩ := vkPoly_stOff (cp * BitVec.ofNat 64 tpl.hdr.nFaces + f) 4 1
        (cp * BitVec.ofNat 64 tpl.hdr.nLoops +
          BitVec.ofNat 64 (tpl.faces[f.toNat]'(by omega)).firstLoop)
        (by decide) (by simp; omega) hm1
      have ⟨hO3, hm3⟩ := vkPoly_stOff (cp * BitVec.ofNat 64 tpl.hdr.nFaces + f) 4 2
        (BitVec.ofNat 64 (tpl.faces[f.toNat]'(by omega)).nLoops)
        (by decide) (by simp; omega) hm2
      have ⟨hO4, hm4⟩ := vkPoly_stOff (cp * BitVec.ofNat 64 tpl.hdr.nFaces + f) 4 3
        (BitVec.ofNat 64 (tpl.faces[f.toNat]'(by omega)).topoTag)
        (by decide) (by simp; omega) hm3
      refine ⟨_, vkPoly_load_eq hmlF hOutF1, hO1,
        _, vkPoly_load_eq hm1 hOutF1, _, vkPoly_load_eq hm1 ltf1,
        _, vkPoly_load_eq_off (by decide) hm1 lfl, hO2,
        _, vkPoly_load_eq hm2 hOutF1, _, vkPoly_load_eq hm2 ltf1,
        _, vkPoly_load_eq_off (by decide) hm2 lnl, hO3,
        _, vkPoly_load_eq hm3 hOutF1, _, vkPoly_load_eq hm3 ltf1,
        _, vkPoly_load_eq_off (by decide) hm3 ltg, hO4, ?_⟩
      apply ihF (f + 1, ()) _ (xf_inc_dec hfLt (by omega))
      exact ⟨xf_inc_le hfLt (by omega), _, by simp [hfL'], hm4⟩
    intro _
    -- Inner loop 2 (`l < tnl`)
    obtain ⟨mR2, hmL1, hOutL2, hRo2, hBack2⟩ :=
      (xf_topo_reframe (hBack1 fWs' mlF hmlF) hRoR).2.2.1
    rcases hRo2 with ⟨_, _, _, tlPtr2, _, _, _, _, _, _, _, _, _, _, _, _, _, ltl2, _, _, _,
      _, _, _, _, _, _, _, _, hLRo2, _⟩
    clear ihF hfLe hmlF hmF1 hOutF1 hBack1 hFRo1 ltf1
    floop_inv
      (inv := fun (l, ()) ml =>
        l.toNat ≤ tpl.hdr.nLoops ∧
        ∃ lWs' : List (BitVec 64), lWs'.length = 4 * caps.lCap ∧ (array64 lPtr lWs' ⋆ Eq mR2) ml)
      (μ := fun (l, ()) => tpl.hdr.nLoops - l.toNat)
    · fjump; exact ⟨Nat.zero_le _, lWs, hlL, hmL1⟩
    rename_i mlL ihL hlLe lWs' hlL' hmlL
    constructor
    · intro hcLLt
      dsimp only [Arg.val] at hcLLt
      have hlLt : l.toNat < tpl.hdr.nLoops := by
        have := vkPoly_ult_true hcLLt; rw [vkPoly_bv64_ofNat_toNat hnl64] at this; exact this
      have hlIdxLt : cp.toNat * tpl.hdr.nLoops + l.toNat < caps.lCap :=
        xf_copy_idx_lt hcpLt hlLt hLCap
      have hLiN : (cp * BitVec.ofNat 64 tpl.hdr.nLoops + l).toNat =
          cp.toNat * tpl.hdr.nLoops + l.toNat := by
        rw [vkPoly_bv64_add_toNat (by rw [hlOffN]; omega), hlOffN]
      have ⟨_, _, _, _, lfid, lfhe, lnhe, lish⟩ := hLRo2 l.toNat (by omega)
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have ⟨hO1, hm1⟩ := vkPoly_st0 (cp * BitVec.ofNat 64 tpl.hdr.nLoops + l) 4
        (cp * BitVec.ofNat 64 tpl.hdr.nFaces +
          BitVec.ofNat 64 (tpl.loops[l.toNat]'(by omega)).faceId)
        (by decide) (by omega) hmlL
      have ⟨hO2, hm2⟩ := vkPoly_stOff (cp * BitVec.ofNat 64 tpl.hdr.nLoops + l) 4 1
        (cp * BitVec.ofNat 64 tpl.hdr.nHes +
          BitVec.ofNat 64 (tpl.loops[l.toNat]'(by omega)).firstHe)
        (by decide) (by simp; omega) hm1
      have ⟨hO3, hm3⟩ := vkPoly_stOff (cp * BitVec.ofNat 64 tpl.hdr.nLoops + l) 4 2
        (BitVec.ofNat 64 (tpl.loops[l.toNat]'(by omega)).nHes)
        (by decide) (by simp; omega) hm2
      have ⟨hO4, hm4⟩ := vkPoly_stOff (cp * BitVec.ofNat 64 tpl.hdr.nLoops + l) 4 3
        (BitVec.ofNat 64 (tpl.loops[l.toNat]'(by omega)).isHole)
        (by decide) (by simp; omega) hm3
      refine ⟨_, vkPoly_load_eq hmlL hOutL2, _, vkPoly_load_eq hmlL ltl2,
        _, vkPoly_load_eq0 (by decide) hmlL lfid, hO1,
        _, vkPoly_load_eq hm1 hOutL2, _, vkPoly_load_eq hm1 ltl2,
        _, vkPoly_load_eq_off (by decide) hm1 lfhe, hO2,
        _, vkPoly_load_eq hm2 hOutL2, _, vkPoly_load_eq hm2 ltl2,
        _, vkPoly_load_eq_off (by decide) hm2 lnhe, hO3,
        _, vkPoly_load_eq hm3 hOutL2, _, vkPoly_load_eq hm3 ltl2,
        _, vkPoly_load_eq_off (by decide) hm3 lish, hO4, ?_⟩
      apply ihL (l + 1, ()) _ (xf_inc_dec hlLt (by omega))
      exact ⟨xf_inc_le hlLt (by omega), _, by simp [hlL'], hm4⟩
    intro _
    -- Inner loop 3 (`h < tnh`)
    obtain ⟨mR3, hmH1, hOutH3, hXRo3, hTRo3, hBack3⟩ :=
      (xf_topo_reframe (hBack2 lWs' mlL hmlL) hRoR).2.2.2
    rcases hXRo3 with ⟨_, _, xhPtr3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, lxhPtr3, _, _, _, _, hXhRo3⟩
    rcases hTRo3 with ⟨_, _, _, _, thPtr3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lth3, _,
      _, _, _, _, _, _, _, _, _, hHRo3⟩
    clear ihL hlLe hmlL hmL1 hOutL2 hBack2 hLRo2 ltl2
    floop_inv
      (inv := fun (h, ()) ml =>
        h.toNat ≤ tpl.hdr.nHes ∧
        ∃ heWs' : List (BitVec 64), heWs'.length = 6 * caps.heCap ∧
          (array64 hPtr heWs' ⋆ Eq mR3) ml)
      (μ := fun (h, ()) => tpl.hdr.nHes - h.toNat)
    · fjump; exact ⟨Nat.zero_le _, heWs, hheL, hmH1⟩
    rename_i mlH ihH hhLe heWs' hheL' hmlH
    constructor
    · intro hcHLt
      dsimp only [Arg.val] at hcHLt
      have hhLt : h.toNat < tpl.hdr.nHes := by
        have := vkPoly_ult_true hcHLt; rw [vkPoly_bv64_ofNat_toNat hnh64] at this; exact this
      have hhIdxLt : cp.toNat * tpl.hdr.nHes + h.toNat < ncBv.toNat * tpl.hdr.nHes :=
        xf_copy_idx_lt hcpLt hhLt (Nat.le_refl _)
      have hGhN : (cp * BitVec.ofNat 64 tpl.hdr.nHes + h).toNat =
          cp.toNat * tpl.hdr.nHes + h.toNat := by
        rw [vkPoly_bv64_add_toNat (by rw [hhOffN]; omega), hhOffN]
      have ⟨_, _, _, _, _, _, _, _, _, _, _, llid⟩ := hHRo3 h.toNat (by omega)
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have ⟨wv0, lv0⟩ := xf_ld_xout_w0 (i := cp * BitVec.ofNat 64 tpl.hdr.nHes + h)
        (stride := 8) (by decide) (by omega) hmlH hXhRo3
      have ⟨hO1, hm1⟩ := vkPoly_st0 (cp * BitVec.ofNat 64 tpl.hdr.nHes + h) 6 wv0
        (by decide) (by omega) hmlH
      have ⟨wv1, lv1⟩ := xf_ld_xout_woff (i := cp * BitVec.ofNat 64 tpl.hdr.nHes + h)
        (stride := 8) (off := 1) (by decide) (by omega) hm1 hXhRo3
      have ⟨hO2, hm2⟩ := vkPoly_stOff (cp * BitVec.ofNat 64 tpl.hdr.nHes + h) 6 1 wv1
        (by decide) (by simp; omega) hm1
      have ⟨wtw, ltw⟩ := xf_ld_xout_woff (i := cp * BitVec.ofNat 64 tpl.hdr.nHes + h)
        (stride := 8) (off := 2) (by decide) (by omega) hm2 hXhRo3
      have ⟨hO3, hm3⟩ := vkPoly_stOff (cp * BitVec.ofNat 64 tpl.hdr.nHes + h) 6 2 wtw
        (by decide) (by simp; omega) hm2
      have ⟨wnx, lnx⟩ := xf_ld_xout_woff (i := cp * BitVec.ofNat 64 tpl.hdr.nHes + h)
        (stride := 8) (off := 3) (by decide) (by omega) hm3 hXhRo3
      have ⟨hO4, hm4⟩ := vkPoly_stOff (cp * BitVec.ofNat 64 tpl.hdr.nHes + h) 6 3 wnx
        (by decide) (by simp; omega) hm3
      have ⟨wpv, lpv⟩ := xf_ld_xout_woff (i := cp * BitVec.ofNat 64 tpl.hdr.nHes + h)
        (stride := 8) (off := 4) (by decide) (by omega) hm4 hXhRo3
      have ⟨hO5, hm5⟩ := vkPoly_stOff (cp * BitVec.ofNat 64 tpl.hdr.nHes + h) 6 4 wpv
        (by decide) (by simp; omega) hm4
      have ⟨hO6, hm6⟩ := vkPoly_stOff (cp * BitVec.ofNat 64 tpl.hdr.nHes + h) 6 5
        (cp * BitVec.ofNat 64 tpl.hdr.nLoops +
          BitVec.ofNat 64 (tpl.hes[h.toNat]'(by omega)).loopId)
        (by decide) (by simp; omega) hm5
      refine ⟨_, vkPoly_load_eq hmlH hOutH3, _, vkPoly_load_eq hmlH lxhPtr3, _, lv0, hO1,
        _, vkPoly_load_eq hm1 hOutH3, _, vkPoly_load_eq hm1 lxhPtr3, _, lv1, hO2,
        _, vkPoly_load_eq hm2 hOutH3, _, vkPoly_load_eq hm2 lxhPtr3, _, ltw, hO3,
        _, vkPoly_load_eq hm3 hOutH3, _, vkPoly_load_eq hm3 lxhPtr3, _, lnx, hO4,
        _, vkPoly_load_eq hm4 hOutH3, _, vkPoly_load_eq hm4 lxhPtr3, _, lpv, hO5,
        _, vkPoly_load_eq hm5 hOutH3, _, vkPoly_load_eq hm5 lth3,
        _, vkPoly_load_eq_off (by decide) hm5 llid, hO6, ?_⟩
      apply ihH (h + 1, ()) _ (xf_inc_dec hhLt (by omega))
      exact ⟨xf_inc_le hhLt (by omega), _, by simp [hheL'], hm6⟩
    intro _
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply ihC (cp + 1, ()) mlH (xf_inc_dec hcpLt (by omega))
    exact ⟨xf_inc_le hcpLt (by omega), fWs', lWs', heWs', hfL', hlL', hheL',
      hBack3 heWs' mlH hmlH⟩
  intro _
  exact hQ fWs lWs heWs mlC hfL hlL hheL hmlC

/-! ## 5. `20`: `brep_vk_from_xform_out_wp` -/

private theorem xf_out_pack {outBufsPtr outHdrPtr vPtr sPtr fPtr lPtr hPtr : BitVec 64}
    {caps : VkPolyCaps} {hWs vWs sWs fWs lWs heWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hVC : caps.vCap < 2 ^ 56) (hSC : caps.sCap < 2 ^ 56) (hFC : caps.fCap < 2 ^ 56)
    (hLC : caps.lCap < 2 ^ 56) (hHC : caps.heCap < 2 ^ 56)
    (hhL : hWs.length = 8) (hvL : vWs.length = 4 * caps.vCap) (hsL : sWs.length = 8 * caps.sCap)
    (hfL : fWs.length = 4 * caps.fCap) (hlL : lWs.length = 4 * caps.lCap)
    (hheL : heWs.length = 6 * caps.heCap)
    (hm : (array64 outBufsPtr
      [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
      , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
      , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
      array64 outHdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆
      array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R) m) :
    (VkPolyShellOutAt outBufsPtr outHdrPtr caps
      (vkPolyDecShell hWs vWs sWs fWs lWs heWs) ⋆ R) m := by
  obtain ⟨mS, mR, hu, hdj, hS, hR⟩ := sep_iff.mp (by fperm hm :
    ((array64 outBufsPtr
      [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
      , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
      , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
      array64 outHdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆
      array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R) m)
  exact sep_iff.mpr ⟨mS, mR, hu, hdj,
    ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hWs, vWs, sWs, fWs, lWs, heWs,
     hVC, hSC, hFC, hLC, hHC, hhL, hvL, hsL, hfL, hlL, hheL, rfl, hS⟩, hR⟩

public theorem brep_vk_from_xform_out_wp (Γ : Env)
    (hWf : Γ.Has "brep_vk_check_shell_wf" brepVkCheckShellWfSpec)
    (hVp : Γ.Has "brep_vk_xform_copy_vp" brepVkXformCopyVpSpec)
    (hTopo : Γ.Has "brep_vk_xform_copy_topo" brepVkXformCopyTopoSpec) :
    ∀ xs m Q X, brepVkFromXformOutSpec xs m Q X →
      Func.wp Γ brep_vk_from_xform_out.body xs m Q X := by
  dsimp only [brep_vk_from_xform_out]
  rintro ⟨xoutPtr, tplHdrPtr, tplBufsPtr, outBufsPtr, outHdrPtr, ⟨⟩⟩ m Q X
    ⟨xnv, xnf, xnh, tpl, tplCaps, outCaps, R, hmSlots, hRoR, hQ⟩
  obtain ⟨mSl, mR0, hu0, hdj0, ⟨sh0, hOut0⟩, hRm0⟩ := sep_iff.mp hmSlots
  have hXRoM : VkPolyXformOutRoAt xoutPtr xnv xnf xnh m :=
    vkPoly_xformOut_frame (A := Eq mSl) (sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, rfl, rfl⟩)
      (hRoR mR0 hRm0).1
  have hTRoM : VkPolyShellRoAt tplHdrPtr tplBufsPtr tpl tplCaps m :=
    vkPoly_shellRo_frame (A := Eq mSl) (sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, rfl, rfl⟩)
      (hRoR mR0 hRm0).2
  have hFail6 : Q (6#64, ()) m :=
    hQ 6#64 sh0 m (Or.inr (Or.inr rfl)) (sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, hOut0, hRm0⟩)
      (fun h => absurd h (by decide))
  have hFail5 : Q (5#64, ()) m :=
    hQ 5#64 sh0 m (Or.inr (Or.inl rfl)) (sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, hOut0, hRm0⟩)
      (fun h => absurd h (by decide))
  rcases hOut0 with ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hWs0, vWs0, sWs0, fWs0, lWs0, heWs0,
    hVC, hSC, hFC, hLC, hHC, hhL0, hvL0, hsL0, hfL0, hlL0, hheL0, _, hOutSep0⟩
  let ob := array64 outBufsPtr
    [ vPtr, BitVec.ofNat 64 outCaps.vCap, sPtr, BitVec.ofNat 64 outCaps.sCap
    , fPtr, BitVec.ofNat 64 outCaps.fCap, lPtr, BitVec.ofNat 64 outCaps.lCap
    , hPtr, BitVec.ofNat 64 outCaps.heCap ]
  have hmFlat : (ob ⋆ array64 outHdrPtr hWs0 ⋆ array64 vPtr vWs0 ⋆ array64 sPtr sWs0 ⋆
      array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆ array64 hPtr heWs0 ⋆ R) m := by
    have h1 : ((ob ⋆ array64 outHdrPtr hWs0 ⋆ array64 vPtr vWs0 ⋆ array64 sPtr sWs0 ⋆
        array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆ array64 hPtr heWs0) ⋆ R) m :=
      sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, hOutSep0, hRm0⟩
    fperm h1
  have hObAt : (ob ⋆ (array64 outHdrPtr hWs0 ⋆ array64 vPtr vWs0 ⋆ array64 sPtr sWs0 ⋆
      array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆ array64 hPtr heWs0 ⋆ R)) m := by fperm hmFlat
  have hLvCap : loadVal m i64 (outBufsPtr + 8#64) = some (BitVec.ofNat 64 outCaps.vCap) := by
    simpa using vkPoly_array64_load hObAt (idx := 1) (by simp)
  have hLsCap : loadVal m i64 (outBufsPtr + 24#64) = some (BitVec.ofNat 64 outCaps.sCap) := by
    simpa using vkPoly_array64_load hObAt (idx := 3) (by simp)
  have hLfCap : loadVal m i64 (outBufsPtr + 40#64) = some (BitVec.ofNat 64 outCaps.fCap) := by
    simpa using vkPoly_array64_load hObAt (idx := 5) (by simp)
  have hLlCap : loadVal m i64 (outBufsPtr + 56#64) = some (BitVec.ofNat 64 outCaps.lCap) := by
    simpa using vkPoly_array64_load hObAt (idx := 7) (by simp)
  have hLhCap : loadVal m i64 (outBufsPtr + 72#64) = some (BitVec.ofNat 64 outCaps.heCap) := by
    simpa using vkPoly_array64_load hObAt (idx := 9) (by simp)
  clear hObAt hmSlots hOutSep0
  dsimp only [Func.wp, brep_vk_from_xform_out_body]
  -- 1. Call `brep_vk_check_shell_wf(tpl_hdr, tpl_bufs)`
  apply wp_call_of_spec; apply hWf; dsimp only [vals, Arg.val]
  refine ⟨tpl, tplCaps, hTRoM, fun rcWf _ hWfIff => ?_⟩
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcWfEq
  have hTplWf : VkPolyShellWf tpl := (hWfIff.mp (vkPoly_ne_false hcWfEq)).1
  rcases hTRoM with ⟨_, _, _, _, _, hHdrRo, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩
  rcases hHdrRo with ⟨_, _, _, _, _, scI, sh64, _, ltnv, _, ltnf, ltnl, ltnh, ltsd, ltsh, _⟩
  rcases hXRoM with ⟨_, _, _, _, _, _, _, _, _, hxnv56, hxnf56, hxnh56, _, _, _, _, _, _,
    _, _, lxnv, _, _, lxnf, _, _, lxnh, _, _, _⟩
  have htnv64 : tpl.hdr.nVerts < 2 ^ 64 := by
    have := hTplWf.2.2.2.2.2.2.1; unfold vkPolyMaxCount at this; omega
  have htnfPos : 1 ≤ tpl.hdr.nFaces := hTplWf.2.2.2.2.2.2.2.2.2.1
  have htnf64 : tpl.hdr.nFaces < 2 ^ 64 := by
    have := hTplWf.2.2.2.2.2.2.2.2.2.2.1; unfold vkPolyMaxCount at this; omega
  have htnl64 : tpl.hdr.nLoops < 2 ^ 64 := by
    have := hTplWf.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkPolyMaxCount at this; omega
  have htnh64 : tpl.hdr.nHes < 2 ^ 64 := by
    have := hTplWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkPolyMaxHes at this; omega
  have htnfNe0 : BitVec.ofNat 64 tpl.hdr.nFaces ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [vkPoly_bv64_ofNat_toNat htnf64] at this; simp at this; omega
  -- Load counts & compute n_copies = xnf / tnf
  apply vkPoly_wp_load64 ltnv
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 ltnf
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 ltnl
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 ltnh
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 lxnf
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro _
  apply xf_udiv_vv htnfNe0; dsimp only
  -- Check `n_copies == 0 || n_copies > MAX_COPIES || n_copies * tnf != xnf`
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro _
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcNcLe
  apply xf_mul_vv; dsimp only
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcNcMul
  have hNcLe : (BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces).toNat ≤ 4096 := by
    have h := vkPoly_ugt_false hcNcLe
    rw [show (4096 : BitVec 64).toNat = 4096 from rfl] at h; omega
  have hNcMulEq : (BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces).toNat *
      tpl.hdr.nFaces = xnf := by
    have hMax : tpl.hdr.nFaces ≤ 65536 := hTplWf.2.2.2.2.2.2.2.2.2.2.1
    have hProd := Nat.mul_le_mul hNcLe hMax
    have h := congrArg BitVec.toNat (vkPoly_ne_false hcNcMul)
    rw [vkPoly_bv64_mul_toNat (by rw [vkPoly_bv64_ofNat_toNat htnf64]; omega),
      vkPoly_bv64_ofNat_toNat htnf64, vkPoly_bv64_ofNat_toNat (by omega)] at h
    exact h
  -- Compute onv, onl, onh
  apply xf_mul_vv; dsimp only; apply xf_mul_vv; dsimp only; apply xf_mul_vv; dsimp only
  have honvN : ((BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces) *
      BitVec.ofNat 64 tpl.hdr.nVerts).toNat =
      (BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces).toNat * tpl.hdr.nVerts := by
    have hMax : tpl.hdr.nVerts ≤ 65536 := hTplWf.2.2.2.2.2.2.1
    have hProd := Nat.mul_le_mul hNcLe hMax
    rw [vkPoly_bv64_mul_toNat (by rw [vkPoly_bv64_ofNat_toNat htnv64]; omega),
      vkPoly_bv64_ofNat_toNat htnv64]
  have honlN : ((BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces) *
      BitVec.ofNat 64 tpl.hdr.nLoops).toNat =
      (BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces).toNat * tpl.hdr.nLoops := by
    have hMax : tpl.hdr.nLoops ≤ 65536 := hTplWf.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hProd := Nat.mul_le_mul hNcLe hMax
    rw [vkPoly_bv64_mul_toNat (by rw [vkPoly_bv64_ofNat_toNat htnl64]; omega),
      vkPoly_bv64_ofNat_toNat htnl64]
  have honhN : ((BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces) *
      BitVec.ofNat 64 tpl.hdr.nHes).toNat =
      (BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces).toNat * tpl.hdr.nHes := by
    have hMax : tpl.hdr.nHes ≤ vkPolyMaxHes := hTplWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold vkPolyMaxHes at hMax
    have hProd := Nat.mul_le_mul hNcLe hMax
    rw [vkPoly_bv64_mul_toNat (by rw [vkPoly_bv64_ofNat_toNat htnh64]; omega),
      vkPoly_bv64_ofNat_toNat htnh64]
  -- Check `xout->n_verts != onv || xout->n_he != onh`
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 lxnv
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcXnv
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 lxnh
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcXnh
  have hXnvEq : xnv = (BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces).toNat *
      tpl.hdr.nVerts := by
    have := congrArg BitVec.toNat (vkPoly_ne_false hcXnv)
    rw [vkPoly_bv64_ofNat_toNat (by omega), honvN] at this; exact this
  have hXnhEq : xnh = (BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces).toNat *
      tpl.hdr.nHes := by
    have := congrArg BitVec.toNat (vkPoly_ne_false hcXnh)
    rw [vkPoly_bv64_ofNat_toNat (by omega), honhN] at this; exact this
  -- Check bounds `onv, xnf, onl, onh`
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro _
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro _
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro _
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro _
  -- Check output buffer capacities
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 hLvCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcVCap
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 hLsCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcSCap
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 hLfCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcFCap
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 hLlCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcLCap
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 hLhCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcHCap
  have hVCapOk : xnv ≤ outCaps.vCap := by
    have h := vkPoly_ult_false hcVCap
    rw [vkPoly_bv64_ofNat_toNat (by omega), honvN] at h; omega
  have hSCapOk : xnf ≤ outCaps.sCap := by
    have h := vkPoly_ult_false hcSCap
    rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at h; omega
  have hFCapOk : xnf ≤ outCaps.fCap := by
    have h := vkPoly_ult_false hcFCap
    rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at h; omega
  have hLCapOk : (BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces).toNat *
      tpl.hdr.nLoops ≤ outCaps.lCap := by
    have h := vkPoly_ult_false hcLCap
    rw [vkPoly_bv64_ofNat_toNat (by omega), honlN] at h; omega
  have hHCapOk : xnh ≤ outCaps.heCap := by
    have h := vkPoly_ult_false hcHCap
    rw [vkPoly_bv64_ofNat_toNat (by omega), honhN] at h; omega
  -- Load `tpl_hdr->n_shells` & check `out_shells > xnf`
  apply xf_add_vi; dsimp only; apply vkPoly_wp_load64 ltsh
  apply xf_mul_vv; dsimp only
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro _
  -- Call `brep_vk_xform_copy_vp(xout, out_bufs, onv, xnf, out_shells)`
  apply wp_call_of_spec; apply hVp; dsimp only [vals, Arg.val]
  refine ⟨xnh, vPtr, sPtr, fPtr, lPtr, hPtr, outCaps, vWs0, sWs0,
    (array64 outHdrPtr hWs0 ⋆ array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆ array64 hPtr heWs0 ⋆ R),
    by rw [honvN]; omega, by rw [vkPoly_bv64_ofNat_toNat (by omega)]; exact hSCapOk,
    hVC, hSC, hFC, hLC, hHC, hvL0, hsL0, by fperm hmFlat, ?_,
    fun rc1 vWs1 sWs1 m1 _ hvL1 hsL1 hm1 => ?_⟩
  · intro mR hRm
    obtain ⟨mB, mR', hu, hdj, hB, hR'⟩ := sep_iff.mp (by fperm hRm :
      ((array64 outHdrPtr hWs0 ⋆ array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆
        array64 hPtr heWs0) ⋆ R) mR)
    rw [honvN, ← hXnvEq, vkPoly_bv64_ofNat_toNat (by omega)]
    exact vkPoly_xformOut_frame (sep_iff.mpr ⟨mB, mR', hu, hdj, hB, rfl⟩) (hRoR mR' hR').1
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro _
    exact hQ 6#64 (vkPolyDecShell hWs0 vWs1 sWs1 fWs0 lWs0 heWs0) m1 (Or.inr (Or.inr rfl))
      (xf_out_pack hVC hSC hFC hLC hHC hhL0 hvL1 hsL1 hfL0 hlL0 hheL0 (by fperm hm1))
      (fun h => absurd h (by decide))
  intro _
  -- Call `brep_vk_xform_copy_topo(xout, tpl_hdr, tpl_bufs, out_bufs, n_copies)`
  apply wp_call_of_spec; apply hTopo; dsimp only [vals, Arg.val]
  refine ⟨xnv, tpl, tplCaps, outCaps, vPtr, sPtr, fPtr, lPtr, hPtr, fWs0, lWs0, heWs0,
    (array64 outHdrPtr hWs0 ⋆ array64 vPtr vWs1 ⋆ array64 sPtr sWs1 ⋆ R),
    hTplWf, by rw [hNcMulEq]; exact hFCapOk, hLCapOk, by rw [← hXnhEq]; exact hHCapOk,
    hVC, hSC, hFC, hLC, hHC, hfL0, hlL0, hheL0, by fperm hm1, ?_,
    fun fWs1 lWs1 heWs1 m2 hfL1 hlL1 hheL1 hm2 => ?_⟩
  · intro mR hRm
    obtain ⟨mB, mR', hu, hdj, hB, hR'⟩ := sep_iff.mp (by fperm hRm :
      ((array64 outHdrPtr hWs0 ⋆ array64 vPtr vWs1 ⋆ array64 sPtr sWs1) ⋆ R) mR)
    rw [hNcMulEq, ← hXnhEq]
    exact ⟨vkPoly_xformOut_frame (sep_iff.mpr ⟨mB, mR', hu, hdj, hB, rfl⟩) (hRoR mR' hR').1,
      vkPoly_shellRo_frame (sep_iff.mpr ⟨mB, mR', hu, hdj, hB, rfl⟩) (hRoR mR' hR').2⟩
  -- Write `out_hdr` (8 words) + optional `flags = 1`
  obtain ⟨mH0, mRH, huH, hdjH, hH0a, hRH⟩ := sep_iff.mp (by fperm hm2 :
    (array64 outHdrPtr hWs0 ⋆ (ob ⋆ array64 vPtr vWs1 ⋆ array64 sPtr sWs1 ⋆
      array64 fPtr fWs1 ⋆ array64 lPtr lWs1 ⋆ array64 hPtr heWs1 ⋆ R)) m2)
  have hmHdr0 : (array64 outHdrPtr hWs0 ⋆ Eq mRH) m2 := sep_iff.mpr ⟨mH0, mRH, huH, hdjH, hH0a, rfl⟩
  have hTRoH : VkPolyShellRoAt tplHdrPtr tplBufsPtr tpl tplCaps mRH := by
    obtain ⟨mB, mR', hu, hdj, hB, hR'⟩ := sep_iff.mp (by fperm hRH :
      ((ob ⋆ array64 vPtr vWs1 ⋆ array64 sPtr sWs1 ⋆ array64 fPtr fWs1 ⋆
        array64 lPtr lWs1 ⋆ array64 hPtr heWs1) ⋆ R) mRH)
    exact vkPoly_shellRo_frame (sep_iff.mpr ⟨mB, mR', hu, hdj, hB, rfl⟩) (hRoR mR' hR').2
  rcases hTRoH with ⟨_, _, _, _, _, hHdrH, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩
  rcases hHdrH with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ltsdH, _, _⟩
  have ⟨hH0, hmH1⟩ := vkPoly_stBase ((BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces) *
    BitVec.ofNat 64 tpl.hdr.nVerts) (by omega) hmHdr0
  have ⟨hH1, hmH2⟩ := vkPoly_stIdx 1 (BitVec.ofNat 64 xnf) (by simp; omega) hmH1
  have ⟨hH2, hmH3⟩ := vkPoly_stIdx 2 (BitVec.ofNat 64 xnf) (by simp; omega) hmH2
  have ⟨hH3, hmH4⟩ := vkPoly_stIdx 3 ((BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces) *
    BitVec.ofNat 64 tpl.hdr.nLoops) (by simp; omega) hmH3
  have ⟨hH4, hmH5⟩ := vkPoly_stIdx 4 ((BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces) *
    BitVec.ofNat 64 tpl.hdr.nHes) (by simp; omega) hmH4
  have ⟨hH5, hmH6⟩ := vkPoly_stIdx 5 (BitVec.ofInt 64 tpl.hdr.scaleDen) (by simp; omega) hmH5
  have ⟨hH6, hmH7⟩ := vkPoly_stIdx 6 ((BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces) *
    BitVec.ofNat 64 tpl.hdr.nShells) (by simp; omega) hmH6
  have ⟨hH7, hmH8⟩ := vkPoly_stIdx 7 0#64 (by simp; omega) hmH7
  apply vkPoly_wp_st hH0
  apply xf_add_vi; dsimp only; apply vkPoly_wp_st hH1
  apply xf_add_vi; dsimp only; apply vkPoly_wp_st hH2
  apply xf_add_vi; dsimp only; apply vkPoly_wp_st hH3
  apply xf_add_vi; dsimp only; apply vkPoly_wp_st hH4
  apply xf_add_vi; dsimp only; apply vkPoly_ld_sep hmH5 ltsdH
  apply xf_add_vi; dsimp only; apply vkPoly_wp_st hH5
  apply xf_add_vi; dsimp only; apply vkPoly_wp_st hH6
  apply xf_add_vi; dsimp only; apply vkPoly_wp_st hH7
  let hWsMid := ((((((((hWs0.set 0 ((BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces) *
    BitVec.ofNat 64 tpl.hdr.nVerts)).set 1 (BitVec.ofNat 64 xnf)).set
    2 (BitVec.ofNat 64 xnf)).set 3 ((BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces) *
    BitVec.ofNat 64 tpl.hdr.nLoops)).set 4 ((BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces) *
    BitVec.ofNat 64 tpl.hdr.nHes)).set 5 (BitVec.ofInt 64 tpl.hdr.scaleDen)).set
    6 ((BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces) *
    BitVec.ofNat 64 tpl.hdr.nShells)).set 7 0#64)
  have hDec0 : (vkPolyDecHdr hWsMid).nVerts = xnv ∧ (vkPolyDecHdr hWsMid).nSurfs = xnf ∧
      (vkPolyDecHdr hWsMid).nFaces = xnf ∧
      (vkPolyDecHdr hWsMid).nLoops =
        (BitVec.ofNat 64 xnf / BitVec.ofNat 64 tpl.hdr.nFaces).toNat * tpl.hdr.nLoops ∧
      (vkPolyDecHdr hWsMid).nHes = xnh := by
    dsimp only [hWsMid]; rw [vkPoly_decHdr_set8 hWs0 hhL0]
    exact ⟨by rw [honvN, ← hXnvEq], vkPoly_bv64_ofNat_toNat (by omega),
      vkPoly_bv64_ofNat_toNat (by omega), honlN, by rw [honhN, ← hXnhEq]⟩
  change (array64 outHdrPtr hWsMid ⋆ Eq mRH) _ at hmH8
  have hMidLen : hWsMid.length = 8 := by simp only [hWsMid, List.length_set, hhL0]
  apply wp_join_group (ts := [])
    (P := fun _ ml' => ∃ hWs', hWs'.length = 8 ∧ (array64 outHdrPtr hWs' ⋆ Eq mRH) ml' ∧
      (vkPolyDecHdr hWs').nVerts ≤ outCaps.vCap ∧ (vkPolyDecHdr hWs').nSurfs ≤ outCaps.sCap ∧
      (vkPolyDecHdr hWs').nFaces ≤ outCaps.fCap ∧ (vkPolyDecHdr hWs').nLoops ≤ outCaps.lCap ∧
      (vkPolyDecHdr hWs').nHes ≤ outCaps.heCap)
  · rintro _Jf ⟨⟩ ml' ⟨hWs1, hhL1, hmH', hV1, hS1, hF1, hL1, hHe1⟩
    simp only [Blocks.get]
    have hOutAt : (VkPolyShellOutAt outBufsPtr outHdrPtr outCaps
        (vkPolyDecShell hWs1 vWs1 sWs1 fWs1 lWs1 heWs1) ⋆ R) ml' :=
      xf_out_pack hVC hSC hFC hLC hHC hhL1 hvL1 hsL1 hfL1 hlL1 hheL1
        (by have := vkPoly_sep_eq_weaken hRH hmH'; fperm this)
    have hShRo : VkPolyShellRoAt outHdrPtr outBufsPtr
        (vkPolyDecShell hWs1 vWs1 sWs1 fWs1 lWs1 heWs1) outCaps ml' :=
      vkPoly_shellOutAt_to_ro hOutAt hV1 hS1 hF1 hL1 hHe1
    apply wp_call_of_spec; apply hWf; dsimp only [vals, Arg.val]
    refine ⟨vkPolyDecShell hWs1 vWs1 sWs1 fWs1 lWs1 heWs1, outCaps, hShRo, fun rc hrc hIff => ?_⟩
    exact hQ rc _ _ (by rcases hrc with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      hOutAt (fun h1 => (hIff.mp h1).1)
  · intro Jf hJf
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    constructor
    · intro _
      have ⟨hH8, hmH9⟩ := vkPoly_stIdx 7 1#64 (by omega) hmH8
      refine ⟨hH8, hJf () _ ⟨_, by simp only [List.length_set, hMidLen], hmH9, ?_⟩⟩
      simp only [vkPolyDecHdr, vkPoly_getD_set_ne, show (7 : Nat) ≠ 0 by omega,
        show (7 : Nat) ≠ 1 by omega, show (7 : Nat) ≠ 2 by omega, show (7 : Nat) ≠ 3 by omega,
        show (7 : Nat) ≠ 4 by omega, ne_eq, not_false_eq_true]
      exact ⟨by change (vkPolyDecHdr hWsMid).nVerts ≤ _; rw [hDec0.1]; exact hVCapOk,
        by change (vkPolyDecHdr hWsMid).nSurfs ≤ _; rw [hDec0.2.1]; exact hSCapOk,
        by change (vkPolyDecHdr hWsMid).nFaces ≤ _; rw [hDec0.2.2.1]; exact hFCapOk,
        by change (vkPolyDecHdr hWsMid).nLoops ≤ _; rw [hDec0.2.2.2.1]; exact hLCapOk,
        by change (vkPolyDecHdr hWsMid).nHes ≤ _; rw [hDec0.2.2.2.2]; exact hHCapOk⟩
    · intro _
      exact hJf () _ ⟨_, hMidLen, hmH8, hDec0.1 ▸ hVCapOk, hDec0.2.1 ▸ hSCapOk,
        hDec0.2.2.1 ▸ hFCapOk, hDec0.2.2.2.1 ▸ hLCapOk, hDec0.2.2.2.2 ▸ hHCapOk⟩

#assert_std3 brep_vk_to_xform_in_wp
#assert_std3 brep_vk_xform_copy_vp_wp
#assert_std3 brep_vk_xform_copy_topo_wp
#assert_std3 brep_vk_from_xform_out_wp

end LeanQbe.T.Examples.BRep.Proofs
